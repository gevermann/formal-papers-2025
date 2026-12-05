module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Auffarth, Jorge Duque Franco, "On
   the Picard number and the extension degree of period matrices of complex tori",
   arXiv:2503.21642, https://arxiv.org/abs/2503.21642, DOI:
   https://doi.org/10.1016/j.jpaa.2025.108097. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.Basic
public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.Isogeny
public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.PeriodMatrix
public import Mathlib.Data.ENat.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.SetTheory.Cardinal.ENat

import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.LinearMap

/-!
# Period Matrix Extension Fields, Functoriality, and Quadratic Sum Inequalities

This module formalizes the period extension field `F_X = ℚ({τ_{i,j}})` and extension degree
`d_X = [F_X : ℚ] ∈ ℕ∞` of a complex torus `X`, their functoriality under finite-kernel,
surjective, isogeny, dual, product, power, and subtorus morphisms, and the quadratic sum
inequality for Poincaré decompositions, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_21642.periodMatrixEntries`, `Papers.arxiv_2503_21642.periodMatrixField`,
  `Papers.arxiv_2503_21642.periodMatrixDegree`, `Papers.arxiv_2503_21642.toENat_rank_le_of_le`.
- `Papers.arxiv_2503_21642.periodMatrixField_le_of_finite_ker`,
  `Papers.arxiv_2503_21642.periodMatrixField_le_of_surjective`,
  `Papers.arxiv_2503_21642.periodMatrixField_eq_of_isIsogeny`.
- `Papers.arxiv_2503_21642.periodField`, `Papers.arxiv_2503_21642.periodDegree`,
  `Papers.arxiv_2503_21642.HasPeriodMatrix.periodField_eq`,
  `Papers.arxiv_2503_21642.HasPeriodMatrix.periodDegree_eq`,
  `Papers.arxiv_2503_21642.periodField_dual`, `Papers.arxiv_2503_21642.periodField_prod`,
  `Papers.arxiv_2503_21642.periodField_finPi`, `Papers.arxiv_2503_21642.periodField_finPi_one`,
  `Papers.arxiv_2503_21642.periodField_pow_pos`,
  `Papers.arxiv_2503_21642.two_le_periodDegree_of_pos_dim`,
  `Papers.arxiv_2503_21642.IsEllipticCurve.hasComplexMultiplication_iff_periodDegree_eq_two`.
- `Papers.arxiv_2503_21642.periodField_subtorus_le`,
  `Papers.arxiv_2503_21642.periodField_le_of_areIsogenous_subtorus`.
- `Papers.arxiv_2503_21642.two_mul_sum_sq_add_sum_sq_le`,
  `Papers.arxiv_2503_21642.two_mul_sum_sq_add_sum_sq_eq_iff`,
  `Papers.arxiv_2503_21642.fin_two_mul_sum_sq_add_sum_sq_le`,
  `Papers.arxiv_2503_21642.fin_two_mul_sum_sq_add_sum_sq_eq_iff`,
  `Papers.arxiv_2503_21642.lemma_1202_erratum_r_eq_one_counterexample`,
  `Papers.arxiv_2503_21642.lemma_1202_erratum_g_eq_two_k1_counterexample`.

## Source correspondence

- `arXiv:2503.21642`, `s2.tex`:
  - Lines 93–97 (Definition of `F_X`, `d_X`): `periodMatrixEntries`, `periodMatrixField`,
    `periodMatrixDegree`, `periodField`, `periodDegree`.
  - Lines 101–131: `periodMatrixField_le_of_finite_ker`,
    `periodMatrixDegree_le_of_finite_ker`, `periodMatrixField_le_of_surjective`,
    `periodMatrixDegree_le_of_surjective`, `periodMatrixField_eq_of_isIsogeny`,
    `periodMatrixDegree_eq_of_isIsogeny`, `HasPeriodMatrix.periodField_eq`,
    `HasPeriodMatrix.periodDegree_eq`, `periodField_dual`, `periodField_eq_periodField_dual`,
    `periodDegree_dual`.
  - Lines 133–136: `periodField_subtorus_le`, `periodDegree_subtorus_le`,
    `periodField_le_of_areIsogenous_subtorus`, `periodDegree_le_of_areIsogenous_subtorus`.
  - Lines 173–197: `two_mul_sum_sq_add_sum_sq_le`,
    `two_mul_sum_sq_add_sum_sq_eq_iff`, `two_mul_sum_sq_add_sum_sq_eq_iff_of_le`,
    `fin_two_mul_sum_sq_add_sum_sq_le`, `fin_two_mul_sum_sq_add_sum_sq_eq_iff`.

## Formalization Notes

- In `\label{lemma:1202}` (`s2.tex`, lines 181–183), the equality
  condition for `2 * ∑_{j=1}^l n_j k_j^2 + ∑_{j=l+1}^r k_j^2 ≤ g^2` is written as
  `(l = 1 ∧ n_1 = 2 ∧ r = 0) ∨ (l = 0 ∧ r = 1)`, `"that is, if and only if g = 2 k_1 or g = k_1"`.
  Because `r` is the upper index of `∑_{j=l+1}^r k_j`, the single-surface case with zero elliptic
  factors has `l = 1, r = 1` (`Icc 2 1 = ∅`, where equality holds:
  `lemma_1202_erratum_r_eq_one_counterexample`), so the sharp condition for `1 ≤ g` is
  `(l = 1 ∧ n_1 = 2 ∧ r ≤ 1) ∨ (l = 0 ∧ r = 1)` (`two_mul_sum_sq_add_sum_sq_eq_iff`), reducing
  under `l ≤ r ∧ 1 ≤ r` to `(l = 1 ∧ n_1 = 2 ∧ r = 1) ∨ (l = 0 ∧ r = 1)`. Moreover,
  `g = 2 k_1 ∨ g = k_1` holds at `l = 0, r = 2, k_1 = k_2 = 1` (`g = 2 = 2 k_1`), where `2 ≠ 4`
  (`lemma_1202_erratum_g_eq_two_k1_counterexample`).
-/

public section
noncomputable section

universe u

namespace Papers.arxiv_2503_21642

open PaperLib.AlgebraicGeometry PaperLib.AlgebraicGeometry.ComplexTorus Function
open scoped IntermediateField

/-! ### 1. Period extension field and degree of a period matrix (`s2.tex:93-97`) -/

/-- The set of complex entries `{τ i j | i, j : Fin g}` of a `g × g` complex matrix `τ`. -/
def periodMatrixEntries {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) : Set ℂ :=
  {z : ℂ | ∃ i j : Fin g, τ i j = z}

theorem periodMatrixEntries_def {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    periodMatrixEntries τ = {z : ℂ | ∃ i j : Fin g, τ i j = z} := by rfl

@[simp, grind =] theorem mem_periodMatrixEntries_iff {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    {z : ℂ} : z ∈ periodMatrixEntries τ ↔ ∃ i j : Fin g, τ i j = z := by
  rw [periodMatrixEntries_def]; rfl

/-- Every entry `τ i j` belongs to `periodMatrixEntries τ`. -/
theorem entry_mem_periodMatrixEntries {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (i j : Fin g) :
    τ i j ∈ periodMatrixEntries τ := by rw [mem_periodMatrixEntries_iff]; exact ⟨i, j, rfl⟩

@[simp] theorem periodMatrixEntries_transpose {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    periodMatrixEntries τ.transpose = periodMatrixEntries τ := by
  ext z; simp only [mem_periodMatrixEntries_iff, Matrix.transpose_apply]
  exact ⟨fun ⟨i, j, h⟩ ↦ ⟨j, i, h⟩, fun ⟨i, j, h⟩ ↦ ⟨j, i, h⟩⟩

/-- The intermediate field `ℚ({τ_{i,j}})` of `ℂ / ℚ` generated by the entries of `τ`. -/
def periodMatrixField {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (periodMatrixEntries τ)

theorem periodMatrixField_def {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    periodMatrixField τ = IntermediateField.adjoin ℚ (periodMatrixEntries τ) := by rfl

/-- Every entry `τ i j` belongs to `periodMatrixField τ`. -/
theorem entry_mem_periodMatrixField {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (i j : Fin g) :
    τ i j ∈ periodMatrixField τ := by
  rw [periodMatrixField_def]
  exact IntermediateField.subset_adjoin ℚ _ (entry_mem_periodMatrixEntries τ i j)

@[simp] theorem periodMatrixField_transpose {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    periodMatrixField τ.transpose = periodMatrixField τ := by
  rw [periodMatrixField_def, periodMatrixField_def, periodMatrixEntries_transpose]

/-- The period extension degree `[ℚ({τ_{i,j}}) : ℚ] ∈ ℕ∞` of a `g × g` matrix `τ`. -/
def periodMatrixDegree {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) : ℕ∞ :=
  Cardinal.toENat (Module.rank ℚ (periodMatrixField τ))

theorem periodMatrixDegree_def {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    periodMatrixDegree τ = Cardinal.toENat (Module.rank ℚ (periodMatrixField τ)) := by rfl

@[simp] theorem periodMatrixDegree_transpose {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    periodMatrixDegree τ.transpose = periodMatrixDegree τ := by
  rw [periodMatrixDegree_def, periodMatrixDegree_def, periodMatrixField_transpose]

/-- Monotonicity of `ℕ∞`-valued `ℚ`-dimension along inclusions of intermediate fields of `ℂ / ℚ`. -/
theorem toENat_rank_le_of_le {K₁ K₂ : IntermediateField ℚ ℂ} (h : K₁ ≤ K₂) :
    Cardinal.toENat (Module.rank ℚ K₁) ≤ Cardinal.toENat (Module.rank ℚ K₂) :=
  OrderHomClass.mono Cardinal.toENat (LinearMap.rank_le_of_injective
    (IntermediateField.inclusion h).toLinearMap (IntermediateField.inclusion_injective h))

/-- For every `g × g` matrix `τ`, `1 ≤ periodMatrixDegree τ`. -/
theorem one_le_periodMatrixDegree {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    (1 : ℕ∞) ≤ periodMatrixDegree τ := by
  rw [periodMatrixDegree_def, ← map_one Cardinal.toENat]
  exact OrderHomClass.mono Cardinal.toENat (Cardinal.one_le_iff_pos.mpr rank_pos)

/-- `periodMatrixField τ` is finite-dimensional over `ℚ` iff `periodMatrixDegree τ ≠ ⊤`. -/
theorem finiteDimensional_iff_periodMatrixDegree_ne_top {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    FiniteDimensional ℚ (periodMatrixField τ) ↔ periodMatrixDegree τ ≠ ⊤ := by
  rw [periodMatrixDegree_def, Ne, Cardinal.toENat_eq_top, not_le, Module.rank_lt_aleph0_iff]

/-- When `periodMatrixField τ` is finite-dimensional over `ℚ`, `periodMatrixDegree τ` equals
`(Module.finrank ℚ (periodMatrixField τ) : ℕ∞)`. -/
theorem periodMatrixDegree_eq_finrank {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    [FiniteDimensional ℚ (periodMatrixField τ)] :
    periodMatrixDegree τ = (Module.finrank ℚ (periodMatrixField τ) : ℕ∞) := by
  rw [periodMatrixDegree_def, ← Module.finrank_eq_rank, map_natCast]

/-- Characterization of `periodMatrixDegree τ = (d : ℕ∞)` via `1 ≤ d`, finite dimensionality, and
`Module.finrank ℚ (periodMatrixField τ) = d`. -/
theorem periodMatrixDegree_eq_natCast_iff {g d : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    periodMatrixDegree τ = (d : ℕ∞) ↔
      1 ≤ d ∧ FiniteDimensional ℚ (periodMatrixField τ) ∧
        Module.finrank ℚ (periodMatrixField τ) = d := by
  refine ⟨fun hd ↦ ?_, fun ⟨_, hfd, hfr⟩ ↦ by rw [periodMatrixDegree_eq_finrank τ, hfr]⟩
  have hfd : FiniteDimensional ℚ (periodMatrixField τ) :=
    (finiteDimensional_iff_periodMatrixDegree_ne_top τ).mpr (hd ▸ ENat.natCast_ne_top d)
  exact ⟨Nat.cast_le.mp (hd ▸ one_le_periodMatrixDegree τ), hfd,
    Nat.cast_injective ((periodMatrixDegree_eq_finrank τ).symm.trans hd)⟩

/-! ### 2. Functoriality and intrinsic torus invariants (`\label{prop:2302}`, `s2.tex:101-131`) -/

private lemma entry_affine_int_mem {gY gX : ℕ} (σ : Matrix (Fin gY) (Fin gY) ℂ)
    (M₁ M₂ : Matrix (Fin gY) (Fin gX) ℤ) (i : Fin gY) (j : Fin gX) :
    (σ * M₁.map (Int.cast : ℤ → ℂ) + M₂.map (Int.cast : ℤ → ℂ)) i j ∈ periodMatrixField σ := by
  let F := periodMatrixField σ
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply]
  exact F.add_mem
    (F.sum_mem fun k _ ↦ F.mul_mem (entry_mem_periodMatrixField σ i k) (F.intCast_mem (M₁ k j)))
    (F.intCast_mem (M₂ i j))

/-- If `f : X.Hom Y` has finite kernel and `X, Y` have normalized period matrices `τ, σ`, then
`periodMatrixField τ ≤ periodMatrixField σ`. -/
theorem periodMatrixField_le_of_finite_ker {X Y : ComplexTorus.{u}} {gX gY : ℕ}
    {τ : Matrix (Fin gX) (Fin gX) ℂ} {σ : Matrix (Fin gY) (Fin gY) ℂ}
    (hX : X.HasPeriodMatrix gX τ) (hY : Y.HasPeriodMatrix gY σ) (f : X.Hom Y)
    (hker : Finite (AddMonoidHom.ker f.toAddMonoidHom)) :
    periodMatrixField τ ≤ periodMatrixField σ := by
  obtain ⟨P, A, B, C, D, hP, hPτ, hinj_iff, _⟩ := Hom.exists_periodMatrix_representation hX hY f
  have hPinj : Injective P.mulVecLin :=
    hinj_iff.mp ((Hom.finite_ker_iff_injective_analyticRep f).mp hker)
  let F : IntermediateField ℚ ℂ := periodMatrixField σ
  have hP_mem : ∀ i j, P i j ∈ F := fun i j ↦ hP ▸ entry_affine_int_mem σ B D i j
  have hPτ_mem : ∀ i j, (P * τ) i j ∈ F := fun i j ↦ hPτ ▸ entry_affine_int_mem σ A C i j
  let PF : Matrix (Fin gY) (Fin gX) F := fun i j ↦ ⟨P i j, hP_mem i j⟩
  have hPF_ker : LinearMap.ker PF.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr fun v₁ v₂ hv ↦ by
    have hvC : P.mulVecLin (fun j ↦ (v₁ j : ℂ)) = P.mulVecLin (fun j ↦ (v₂ j : ℂ)) := by
      ext i
      have hi := congrArg (fun w : Fin gY → F ↦ F.val (w i)) hv
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.mulVec,
        dotProduct, dotProduct, map_sum, map_sum] at hi
      simpa [Matrix.mulVec, dotProduct, map_mul, PF] using hi
    ext j; exact congrFun (hPinj hvC) j
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective PF.mulVecLin hPF_ker
  let M : Matrix (Fin gX) (Fin gY) ℂ := fun i k ↦ F.val (L (Pi.single k 1) i)
  have hMP : M * P = 1 := by
    ext i j
    let ej : Fin gX → F := Pi.single j 1
    have hcol : PF.mulVecLin ej = ∑ k : Fin gY, PF k j • Pi.single k 1 := by
      ext k; simp [ej, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hLj : L (PF.mulVecLin ej) = ej := LinearMap.congr_fun hL ej
    rw [hcol, map_sum] at hLj
    have hi := congrArg (fun w : Fin gX → F ↦ F.val (w i)) hLj
    simp only [Finset.sum_apply, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul, map_sum,
      map_mul] at hi
    have hi' : ∑ k : Fin gY, P k j * M i k = F.val (ej i) := hi
    calc (M * P) i j = ∑ k : Fin gY, P k j * M i k := by
            rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      _ = F.val (ej i) := hi'
      _ = (1 : Matrix (Fin gX) (Fin gX) ℂ) i j := by
            by_cases hij : i = j <;> simp [ej, hij, Matrix.one_apply]
  have hτ_eq : τ = M * (P * τ) := by rw [← Matrix.mul_assoc, hMP, Matrix.one_mul]
  rw [periodMatrixField_def, IntermediateField.adjoin_le_iff]
  rintro z ⟨i, j, rfl⟩; rw [hτ_eq, Matrix.mul_apply]
  exact F.sum_mem fun k _ ↦ F.mul_mem (L (Pi.single k 1) i).2 (hPτ_mem k j)

/-- If `f : X.Hom Y` has finite kernel, then `periodMatrixDegree τ ≤ periodMatrixDegree σ`. -/
theorem periodMatrixDegree_le_of_finite_ker {X Y : ComplexTorus.{u}} {gX gY : ℕ}
    {τ : Matrix (Fin gX) (Fin gX) ℂ} {σ : Matrix (Fin gY) (Fin gY) ℂ}
    (hX : X.HasPeriodMatrix gX τ) (hY : Y.HasPeriodMatrix gY σ) (f : X.Hom Y)
    (hker : Finite (AddMonoidHom.ker f.toAddMonoidHom)) :
    periodMatrixDegree τ ≤ periodMatrixDegree σ := by
  rw [periodMatrixDegree_def, periodMatrixDegree_def]
  exact toENat_rank_le_of_le (periodMatrixField_le_of_finite_ker hX hY f hker)

/-- If `f : X.Hom Y` is surjective and `X, Y` have normalized period matrices `τ, σ`, then
`periodMatrixField σ ≤ periodMatrixField τ`. -/
theorem periodMatrixField_le_of_surjective {X Y : ComplexTorus.{u}} {gX gY : ℕ}
    {τ : Matrix (Fin gX) (Fin gX) ℂ} {σ : Matrix (Fin gY) (Fin gY) ℂ}
    (hX : X.HasPeriodMatrix gX τ) (hY : Y.HasPeriodMatrix gY σ) (f : X.Hom Y)
    (hsurj : Surjective f) : periodMatrixField σ ≤ periodMatrixField τ := by
  have hle := periodMatrixField_le_of_finite_ker hY.dual hX.dual f.dual
    (Hom.finite_ker_dual_of_surjective hsurj)
  rwa [periodMatrixField_transpose, periodMatrixField_transpose] at hle

/-- If `f : X.Hom Y` is surjective, then `periodMatrixDegree σ ≤ periodMatrixDegree τ`. -/
theorem periodMatrixDegree_le_of_surjective {X Y : ComplexTorus.{u}} {gX gY : ℕ}
    {τ : Matrix (Fin gX) (Fin gX) ℂ} {σ : Matrix (Fin gY) (Fin gY) ℂ}
    (hX : X.HasPeriodMatrix gX τ) (hY : Y.HasPeriodMatrix gY σ) (f : X.Hom Y)
    (hsurj : Surjective f) : periodMatrixDegree σ ≤ periodMatrixDegree τ := by
  rw [periodMatrixDegree_def, periodMatrixDegree_def]
  exact toENat_rank_le_of_le (periodMatrixField_le_of_surjective hX hY f hsurj)

/-- Any isogeny `f : X.Hom Y` identifies `periodMatrixField τ` and `periodMatrixField σ`. -/
theorem periodMatrixField_eq_of_isIsogeny {X Y : ComplexTorus.{u}} {gX gY : ℕ}
    {τ : Matrix (Fin gX) (Fin gX) ℂ} {σ : Matrix (Fin gY) (Fin gY) ℂ}
    (hX : X.HasPeriodMatrix gX τ) (hY : Y.HasPeriodMatrix gY σ) (f : X.Hom Y) (hf : f.IsIsogeny) :
    periodMatrixField τ = periodMatrixField σ := by
  obtain ⟨hsurj, hker⟩ := (Hom.isIsogeny_iff f).mp hf
  exact le_antisymm (periodMatrixField_le_of_finite_ker hX hY f hker)
    (periodMatrixField_le_of_surjective hX hY f hsurj)

/-- Any isogeny `f : X.Hom Y` preserves the period extension degree. -/
theorem periodMatrixDegree_eq_of_isIsogeny {X Y : ComplexTorus.{u}} {gX gY : ℕ}
    {τ : Matrix (Fin gX) (Fin gX) ℂ} {σ : Matrix (Fin gY) (Fin gY) ℂ}
    (hX : X.HasPeriodMatrix gX τ) (hY : Y.HasPeriodMatrix gY σ) (f : X.Hom Y) (hf : f.IsIsogeny) :
    periodMatrixDegree τ = periodMatrixDegree σ := by
  rw [periodMatrixDegree_def, periodMatrixDegree_def,
    periodMatrixField_eq_of_isIsogeny hX hY f hf]

/-- The intrinsic period extension field `F_X` of a complex torus `X`. -/
def periodField (X : ComplexTorus.{u}) : IntermediateField ℚ ℂ :=
  periodMatrixField X.exists_hasPeriodMatrix.choose
theorem periodField_def (X : ComplexTorus.{u}) :
    periodField X = periodMatrixField X.exists_hasPeriodMatrix.choose := by rfl

/-- The intrinsic period extension degree `d_X = [F_X : ℚ] ∈ ℕ∞` of a complex torus `X`. -/
def periodDegree (X : ComplexTorus.{u}) : ℕ∞ :=
  periodMatrixDegree X.exists_hasPeriodMatrix.choose
theorem periodDegree_def (X : ComplexTorus.{u}) :
    periodDegree X = periodMatrixDegree X.exists_hasPeriodMatrix.choose := by rfl

/-- `periodDegree X` equals the `ℕ∞`-valued `ℚ`-rank of `periodField X`. -/
theorem periodDegree_eq_rank (X : ComplexTorus.{u}) :
    periodDegree X = Cardinal.toENat (Module.rank ℚ (periodField X)) := by rfl

/-- **Period-matrix independence of `F_X`**: `periodField X = periodMatrixField τ`. -/
theorem HasPeriodMatrix.periodField_eq {X : ComplexTorus.{u}} {g : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (h : X.HasPeriodMatrix g τ) :
    periodField X = periodMatrixField τ := by
  rw [periodField_def]
  exact periodMatrixField_eq_of_isIsogeny X.exists_hasPeriodMatrix.choose_spec h (Hom.id X)
    (Hom.isIsogeny_id X)

/-- **Period-matrix independence of `d_X`**: `periodDegree X = periodMatrixDegree τ`. -/
theorem HasPeriodMatrix.periodDegree_eq {X : ComplexTorus.{u}} {g : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (h : X.HasPeriodMatrix g τ) :
    periodDegree X = periodMatrixDegree τ := by
  rw [periodDegree_eq_rank, HasPeriodMatrix.periodField_eq h, periodMatrixDegree_def]

/-- Every entry `τ i j` of any normalized period matrix `τ` of `X` lies in `periodField X`. -/
theorem HasPeriodMatrix.entry_mem_periodField {X : ComplexTorus.{u}} {g : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (h : X.HasPeriodMatrix g τ) (i j : Fin g) :
    τ i j ∈ periodField X := by
  rw [HasPeriodMatrix.periodField_eq h]; exact entry_mem_periodMatrixField τ i j

/-- For every complex torus `X`, `1 ≤ periodDegree X`. -/
theorem one_le_periodDegree (X : ComplexTorus.{u}) : (1 : ℕ∞) ≤ periodDegree X := by
  rw [periodDegree_def]; exact one_le_periodMatrixDegree _

/-- `periodField X` is finite-dimensional over `ℚ` iff `periodDegree X ≠ ⊤`. -/
theorem finiteDimensional_periodField_iff_periodDegree_ne_top (X : ComplexTorus.{u}) :
    FiniteDimensional ℚ (periodField X) ↔ periodDegree X ≠ ⊤ := by
  rw [periodField_def, periodDegree_def]; exact finiteDimensional_iff_periodMatrixDegree_ne_top _

/-- When `periodField X` is finite-dimensional over `ℚ`,
`periodDegree X = (Module.finrank ℚ (periodField X) : ℕ∞)`. -/
theorem periodDegree_eq_finrank (X : ComplexTorus.{u}) [FiniteDimensional ℚ (periodField X)] :
    periodDegree X = (Module.finrank ℚ (periodField X) : ℕ∞) := by
  rw [periodDegree_eq_rank, ← Module.finrank_eq_rank, map_natCast]

/-- Characterization of `periodDegree X = (d : ℕ∞)` via `1 ≤ d`, finite dimensionality, and
`Module.finrank ℚ (periodField X) = d`. -/
theorem periodDegree_eq_natCast_iff {d : ℕ} (X : ComplexTorus.{u}) :
    periodDegree X = (d : ℕ∞) ↔
      1 ≤ d ∧ FiniteDimensional ℚ (periodField X) ∧ Module.finrank ℚ (periodField X) = d := by
  rw [periodField_def, periodDegree_def]; exact periodMatrixDegree_eq_natCast_iff _

/-- Intrinsic functoriality of `periodField` along a homomorphism with finite kernel. -/
theorem Hom.periodField_le_of_finite_ker {X Y : ComplexTorus.{u}} (f : X.Hom Y)
    (hker : Finite (AddMonoidHom.ker f.toAddMonoidHom)) : periodField X ≤ periodField Y := by
  rw [periodField_def, periodField_def]
  exact periodMatrixField_le_of_finite_ker X.exists_hasPeriodMatrix.choose_spec
    Y.exists_hasPeriodMatrix.choose_spec f hker

/-- Intrinsic functoriality of `periodDegree` along a homomorphism with finite kernel. -/
theorem Hom.periodDegree_le_of_finite_ker {X Y : ComplexTorus.{u}} (f : X.Hom Y)
    (hker : Finite (AddMonoidHom.ker f.toAddMonoidHom)) : periodDegree X ≤ periodDegree Y := by
  rw [periodDegree_eq_rank, periodDegree_eq_rank]
  exact toENat_rank_le_of_le (Hom.periodField_le_of_finite_ker f hker)

/-- Intrinsic functoriality of `periodField` along a surjective homomorphism. -/
theorem Hom.periodField_le_of_surjective {X Y : ComplexTorus.{u}} (f : X.Hom Y)
    (hsurj : Surjective f) : periodField Y ≤ periodField X := by
  rw [periodField_def, periodField_def]
  exact periodMatrixField_le_of_surjective X.exists_hasPeriodMatrix.choose_spec
    Y.exists_hasPeriodMatrix.choose_spec f hsurj

/-- Intrinsic functoriality of `periodDegree` along a surjective homomorphism. -/
theorem Hom.periodDegree_le_of_surjective {X Y : ComplexTorus.{u}} (f : X.Hom Y)
    (hsurj : Surjective f) : periodDegree Y ≤ periodDegree X := by
  rw [periodDegree_eq_rank, periodDegree_eq_rank]
  exact toENat_rank_le_of_le (Hom.periodField_le_of_surjective f hsurj)

/-- Isogenies preserve `periodField`. -/
theorem Hom.IsIsogeny.periodField_eq {X Y : ComplexTorus.{u}} {f : X.Hom Y} (hf : f.IsIsogeny) :
    periodField X = periodField Y := by
  obtain ⟨hs, hk⟩ := (Hom.isIsogeny_iff f).mp hf
  exact le_antisymm (Hom.periodField_le_of_finite_ker f hk) (Hom.periodField_le_of_surjective f hs)

/-- Isogenies preserve `periodDegree`. -/
theorem Hom.IsIsogeny.periodDegree_eq {X Y : ComplexTorus.{u}} {f : X.Hom Y} (hf : f.IsIsogeny) :
    periodDegree X = periodDegree Y := by
  rw [periodDegree_eq_rank, Hom.IsIsogeny.periodField_eq hf, ← periodDegree_eq_rank]

/-- Isogenous complex tori have equal period extension fields. -/
theorem AreIsogenous.periodField_eq {X Y : ComplexTorus.{u}} (h : X.AreIsogenous Y) :
    periodField X = periodField Y := let ⟨_, hf⟩ := h; Hom.IsIsogeny.periodField_eq hf

/-- Isogenous complex tori have equal period extension degrees. -/
theorem AreIsogenous.periodDegree_eq {X Y : ComplexTorus.{u}} (h : X.AreIsogenous Y) :
    periodDegree X = periodDegree Y := let ⟨_, hf⟩ := h; Hom.IsIsogeny.periodDegree_eq hf

/-- Isomorphic complex tori have equal period extension fields. -/
theorem Iso.periodField_eq {X Y : ComplexTorus.{u}} (e : X.Iso Y) : periodField X = periodField Y :=
  AreIsogenous.periodField_eq e.areIsogenous

/-- Isomorphic complex tori have equal period extension degrees. -/
theorem Iso.periodDegree_eq {X Y : ComplexTorus.{u}} (e : X.Iso Y) :
    periodDegree X = periodDegree Y := AreIsogenous.periodDegree_eq e.areIsogenous

/-- The dual complex torus `X.dual` has the same period extension field as `X`. -/
@[simp] theorem periodField_dual (X : ComplexTorus.{u}) : periodField X.dual = periodField X := by
  rw [HasPeriodMatrix.periodField_eq X.exists_hasPeriodMatrix.choose_spec.dual,
    periodMatrixField_transpose, ← periodField_def]

/-- Equality `F_X = F_{X^∨}` between the period extension fields of `X` and `X.dual`. -/
theorem periodField_eq_periodField_dual (X : ComplexTorus.{u}) :
    periodField X = periodField X.dual := (periodField_dual X).symm

/-- The dual complex torus `X.dual` has the same period extension degree as `X`. -/
@[simp] theorem periodDegree_dual (X : ComplexTorus.{u}) :
    periodDegree X.dual = periodDegree X := by
  rw [periodDegree_eq_rank, periodField_dual, ← periodDegree_eq_rank]

/-! ### 3. Products, powers, elliptic curves, and subtori (`\label{rem:2703}`, `s2.tex:133-136`) -/

/-- The period extension field of a `0`-dimensional complex torus is `⊥` (`ℚ`). -/
theorem periodField_of_dim_eq_zero {X : ComplexTorus.{u}} (hX : X.dim = 0) : periodField X = ⊥ := by
  have h0 : X.HasPeriodMatrix 0 0 := hasPeriodMatrix_zero_iff.mpr hX
  rw [HasPeriodMatrix.periodField_eq h0, periodMatrixField_def]
  have hemp : periodMatrixEntries (0 : Matrix (Fin 0) (Fin 0) ℂ) = ∅ := by
    ext z; simp [mem_periodMatrixEntries_iff]
  rw [hemp, IntermediateField.adjoin_empty]

/-- The period extension field of `X₁ × X₂` is the compositum `periodField X₁ ⊔ periodField X₂`. -/
theorem periodField_prod (X₁ X₂ : ComplexTorus.{u}) :
    periodField (X₁.prod X₂) = periodField X₁ ⊔ periodField X₂ := by
  let h₁ := X₁.exists_hasPeriodMatrix.choose_spec
  let h₂ := X₂.exists_hasPeriodMatrix.choose_spec
  rw [HasPeriodMatrix.periodField_eq (h₁.prod h₂), HasPeriodMatrix.periodField_eq h₁,
    HasPeriodMatrix.periodField_eq h₂]
  apply le_antisymm
  · rw [periodMatrixField_def, IntermediateField.adjoin_le_iff]
    rintro z ⟨i, j, rfl⟩
    obtain ⟨s₁, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨s₂, rfl⟩ := finSumFinEquiv.surjective j
    cases s₁ <;> cases s₂
    · simpa using (le_sup_left : periodMatrixField _ ≤ _) (entry_mem_periodMatrixField _ _ _)
    · simp
    · simp
    · simpa using (le_sup_right : periodMatrixField _ ≤ _) (entry_mem_periodMatrixField _ _ _)
  · refine sup_le ?_ ?_ <;> rw [periodMatrixField_def, IntermediateField.adjoin_le_iff] <;>
      rintro z ⟨i, j, rfl⟩
    · simpa using entry_mem_periodMatrixField
        ((Matrix.fromBlocks X₁.exists_hasPeriodMatrix.choose 0 0
          X₂.exists_hasPeriodMatrix.choose).reindex finSumFinEquiv finSumFinEquiv)
        (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j))
    · simpa using entry_mem_periodMatrixField
        ((Matrix.fromBlocks X₁.exists_hasPeriodMatrix.choose 0 0
          X₂.exists_hasPeriodMatrix.choose).reindex finSumFinEquiv finSumFinEquiv)
        (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j))

private def finPiSuccIso {g : ℕ} (Y : Fin (g + 1) → ComplexTorus.{u}) :
    (finPi Y).Iso ((Y 0).prod (finPi fun j : Fin g ↦ Y j.succ)) :=
  Iso.ofAnalyticEquiv
    { toFun f := (f 0, fun j ↦ f j.succ), invFun p := Fin.cases p.1 p.2
      left_inv _ := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
      right_inv _ := Prod.ext rfl (funext fun _ ↦ rfl), map_add' _ _ := rfl, map_smul' _ _ := rfl }
    (fun _ hv ↦ ⟨hv 0 trivial, fun j _ ↦ hv j.succ trivial⟩)
    (fun _ hw i _ ↦ Fin.cases hw.1 (fun j ↦ hw.2 j trivial) i)

/-- The period extension field of a finite product `∏_{i : Fin g} Y_i` equals
`⨆ i, periodField (Y i)`. -/
theorem periodField_finPi {g : ℕ} (Y : Fin g → ComplexTorus.{u}) :
    periodField (finPi Y) = ⨆ i : Fin g, periodField (Y i) := by
  induction g with
  | zero => rw [periodField_of_dim_eq_zero (by simp [dim_finPi]), iSup_of_empty]
  | succ g ih =>
    rw [Iso.periodField_eq (finPiSuccIso Y), periodField_prod, ih]
    let fam : Fin (g + 1) → IntermediateField ℚ ℂ := fun i ↦ periodField (Y i)
    let tail : Fin g → IntermediateField ℚ ℂ := fun j ↦ periodField (Y j.succ)
    change fam 0 ⊔ ⨆ j : Fin g, tail j = ⨆ i : Fin (g + 1), fam i
    refine le_antisymm (sup_le (le_iSup fam 0) (iSup_le fun j ↦ le_iSup fam j.succ)) ?_
    refine iSup_le fun i ↦ ?_
    cases i using Fin.cases with
    | zero => exact le_sup_left
    | succ j => exact le_sup_of_le_right (le_iSup tail j)

/-- The period extension field of a product of `1`-dimensional complex tori with `1 × 1` period
matrices `(σ_i)` equals `ℚ(range σ)`. -/
theorem periodField_finPi_one {g : ℕ} {E : Fin g → ComplexTorus.{u}} {σ : Fin g → ℂ}
    (hE : ∀ i : Fin g, (E i).HasPeriodMatrix 1 (Matrix.of fun _ _ ↦ σ i)) :
    periodField (finPi E) = IntermediateField.adjoin ℚ (Set.range σ) := by
  rw [HasPeriodMatrix.periodField_eq (HasPeriodMatrix.finPi_one hE)]
  apply le_antisymm
  · rw [periodMatrixField_def, IntermediateField.adjoin_le_iff]
    rintro z ⟨i, j, rfl⟩
    by_cases hij : i = j
    · subst hij; simpa using IntermediateField.subset_adjoin ℚ (Set.range σ) ⟨i, rfl⟩
    · rw [Matrix.diagonal_apply_ne _ hij]; exact zero_mem _
  · rw [IntermediateField.adjoin_le_iff]
    rintro z ⟨i, rfl⟩; simpa using entry_mem_periodMatrixField (Matrix.diagonal σ) i i

/-- For `1 ≤ k`, the `k`-fold power `X.pow k` has the same period extension field as `X`. -/
theorem periodField_pow_pos (X : ComplexTorus.{u}) {k : ℕ} (hk : 1 ≤ k) :
    periodField (X.pow k) = periodField X := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  change periodField (finPi fun _ : Fin k ↦ X) = periodField X
  rw [periodField_finPi, ciSup_const]

/-- For `1 ≤ k`, the `k`-fold power `X.pow k` has the same period extension degree as `X`. -/
theorem periodDegree_pow_pos (X : ComplexTorus.{u}) {k : ℕ} (hk : 1 ≤ k) :
    periodDegree (X.pow k) = periodDegree X := by
  rw [periodDegree_eq_rank, periodField_pow_pos X hk, ← periodDegree_eq_rank]

/-- The period extension field of any `1 × 1` matrix `τ` is the simple extension `ℚ⟮τ 0 0⟯`. -/
theorem periodMatrixField_fin_one (τ : Matrix (Fin 1) (Fin 1) ℂ) :
    periodMatrixField τ = ℚ⟮τ 0 0⟯ := by
  rw [periodMatrixField_def]; congr 1; ext z
  simp only [mem_periodMatrixEntries_iff, Fin.exists_fin_one, Set.mem_singleton_iff, eq_comm]

/-- For `τ ∈ ℂ` with `τ.im ≠ 0`, `periodField (ofUpperHalfPlane τ hτ) = ℚ⟮τ⟯`. -/
@[simp] theorem periodField_ofUpperHalfPlane (τ : ℂ) (hτ : τ.im ≠ 0) :
    periodField (ofUpperHalfPlane τ hτ) = ℚ⟮τ⟯ := by
  rw [HasPeriodMatrix.periodField_eq (hasPeriodMatrix_ofUpperHalfPlane τ hτ),
    periodMatrixField_fin_one]
  rfl

/-- Every normalized period matrix `τ` of size `1 ≤ g` has an entry with nonzero imaginary part. -/
theorem IsPeriodMatrix.exists_entry_im_ne_zero {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : IsPeriodMatrix τ) (hg : 1 ≤ g) : ∃ i j : Fin g, (τ i j).im ≠ 0 := by
  by_contra! hall
  have him0 : imMatrix τ = 0 := by ext i j; simp [imMatrix_apply, hall i j]
  have : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
  exact (isPeriodMatrix_iff τ).mp hτ (by rw [him0, Matrix.det_zero])

/-- Every complex torus `X` of positive dimension `1 ≤ X.dim` has `2 ≤ periodDegree X`. -/
theorem two_le_periodDegree_of_pos_dim {X : ComplexTorus.{u}} (hX : 1 ≤ X.dim) :
    (2 : ℕ∞) ≤ periodDegree X := by
  let τ := X.exists_hasPeriodMatrix.choose
  have hτ : X.HasPeriodMatrix X.dim τ := X.exists_hasPeriodMatrix.choose_spec
  obtain ⟨i, j, hij⟩ := IsPeriodMatrix.exists_entry_im_ne_zero hτ.isPeriodMatrix hX
  let F := periodMatrixField τ
  let v : Fin 2 → F := ![(1 : F), ⟨τ i j, entry_mem_periodMatrixField τ i j⟩]
  have hli : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hcC : (c 0 : ℂ) + (c 1 : ℂ) * τ i j = 0 := by
      simpa [Fin.sum_univ_two, v, Algebra.smul_def] using congrArg (Subtype.val : F → ℂ) hc
    have him : (c 1 : ℝ) * (τ i j).im = 0 := by simpa using congrArg Complex.im hcC
    have hc1 : c 1 = 0 := (mul_eq_zero.mp him).elim
      (fun h0 ↦ Rat.cast_injective (α := ℝ) (by simpa using h0)) (fun h0 ↦ absurd h0 hij)
    have hc0 : c 0 = 0 := by
      rw [hc1, Rat.cast_zero, zero_mul, add_zero] at hcC
      exact Rat.cast_injective (α := ℂ) (by simpa using hcC)
    intro k; fin_cases k <;> assumption
  have hcard : (2 : Cardinal) ≤ Module.rank ℚ F := by simpa using hli.cardinal_le_rank
  rw [periodDegree_def, periodMatrixDegree_def]
  simpa using OrderHomClass.mono Cardinal.toENat hcard

/-- An elliptic curve `E` has complex multiplication if and only if `periodDegree E = 2`. -/
theorem IsEllipticCurve.hasComplexMultiplication_iff_periodDegree_eq_two {E : ComplexTorus.{u}}
    (hE : E.IsEllipticCurve) : E.HasComplexMultiplication ↔ periodDegree E = 2 := by
  have hdim : E.dim = 1 := (E.isEllipticCurve_iff).mp hE
  obtain ⟨τ, hτ⟩ : ∃ τ : Matrix (Fin 1) (Fin 1) ℂ, E.HasPeriodMatrix 1 τ :=
    hdim ▸ E.exists_hasPeriodMatrix
  rw [hasComplexMultiplication_iff_degree_two hτ, HasPeriodMatrix.periodDegree_eq hτ,
    show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, periodMatrixDegree_eq_natCast_iff,
    periodMatrixField_fin_one]
  refine ⟨fun hfr ↦ ⟨by decide, ?_, hfr⟩, fun ⟨_, _, hfr⟩ ↦ hfr⟩
  by_contra hnot
  exact absurd (hfr.symm.trans (Module.finrank_of_not_finite hnot)) (by decide)

/-- **Subtorus period field inclusion**: `periodField (X.subtorus W hW) ≤ periodField X`. -/
theorem periodField_subtorus_le (X : ComplexTorus.{u}) (W : Submodule ℂ X.space)
    (hW : X.IsSubtorusSubspace W) : periodField (X.subtorus W hW) ≤ periodField X := by
  have hsub : Subsingleton (AddMonoidHom.ker (X.subtorusIncl W hW).toAddMonoidHom) :=
    ⟨fun a b ↦ Subtype.ext (X.subtorusIncl_injective W hW (a.2.trans b.2.symm))⟩
  exact Hom.periodField_le_of_finite_ker (X.subtorusIncl W hW) Finite.of_subsingleton

/-- Subtorus period degree monotonicity: `periodDegree (X.subtorus W hW) ≤ periodDegree X`. -/
theorem periodDegree_subtorus_le (X : ComplexTorus.{u}) (W : Submodule ℂ X.space)
    (hW : X.IsSubtorusSubspace W) : periodDegree (X.subtorus W hW) ≤ periodDegree X := by
  rw [periodDegree_eq_rank, periodDegree_eq_rank]
  exact toENat_rank_le_of_le (periodField_subtorus_le X W hW)

/-- Isogeny-class form of subtorus period field inclusion. -/
theorem periodField_le_of_areIsogenous_subtorus {X X' Y : ComplexTorus.{u}}
    {W : Submodule ℂ X.space} (hW : X.IsSubtorusSubspace W)
    (hY : Y.AreIsogenous (X.subtorus W hW)) (hX : X'.AreIsogenous X) :
    periodField Y ≤ periodField X' := by
  rw [AreIsogenous.periodField_eq hY, AreIsogenous.periodField_eq hX]
  exact periodField_subtorus_le X W hW

/-- Isogeny-class form of subtorus period degree monotonicity. -/
theorem periodDegree_le_of_areIsogenous_subtorus {X X' Y : ComplexTorus.{u}}
    {W : Submodule ℂ X.space} (hW : X.IsSubtorusSubspace W)
    (hY : Y.AreIsogenous (X.subtorus W hW)) (hX : X'.AreIsogenous X) :
    periodDegree Y ≤ periodDegree X' := by
  rw [periodDegree_eq_rank, periodDegree_eq_rank]
  exact toENat_rank_le_of_le (periodField_le_of_areIsogenous_subtorus hW hY hX)

/-! ### 4. Quadratic sum inequality and sharp equality characterization -/

private lemma sum_sq_le_sq_sum {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ i ∈ s, f i ^ 2) ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]; omega

private lemma sum_sq_eq_sq_sum_iff_card_le_one {α : Type*} {s : Finset α} {f : α → ℕ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : (∑ i ∈ s, f i ^ 2) = (∑ i ∈ s, f i) ^ 2 ↔ s.card ≤ 1 := by
  classical
  refine ⟨fun heq ↦ ?_, fun hcard ↦ ?_⟩
  · by_contra hgt
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge hgt)
    have hfa : 1 ≤ f a := hf a ha
    have hfb : 1 ≤ ∑ i ∈ s.erase a, f i :=
      (hf b hb).trans (Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hab.symm, hb⟩))
    have hsq := sum_sq_le_sq_sum (s.erase a) f
    rw [← Finset.sum_erase_add s (fun i ↦ f i ^ 2) ha,
      ← Finset.sum_erase_add s (fun i ↦ f i) ha, add_sq] at heq
    nlinarith
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
    · rw [Finset.card_eq_zero.mp h0]; simp
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1; simp

private lemma finset_two_mul_sum_sq_add_sum_sq_le {α β : Type*} (s₁ : Finset α) (s₂ : Finset β)
    (n k₁ : α → ℕ) (k₂ : β → ℕ) (hn : ∀ i ∈ s₁, 2 ≤ n i) :
    2 * (∑ i ∈ s₁, n i * k₁ i ^ 2) + (∑ j ∈ s₂, k₂ j ^ 2) ≤
      ((∑ i ∈ s₁, n i * k₁ i) + (∑ j ∈ s₂, k₂ j)) ^ 2 := by
  have h1 : 2 * (∑ i ∈ s₁, n i * k₁ i ^ 2) ≤ ∑ i ∈ s₁, (n i * k₁ i) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi ↦ by nlinarith [hn i hi]
  have h2 := sum_sq_le_sq_sum s₁ (fun i ↦ n i * k₁ i)
  have h3 := sum_sq_le_sq_sum s₂ k₂
  rw [add_sq]; omega

private lemma finset_two_mul_sum_sq_add_sum_sq_eq_iff {α β : Type*} {s₁ : Finset α}
    {s₂ : Finset β} {n k₁ : α → ℕ} {k₂ : β → ℕ} (hn : ∀ i ∈ s₁, 2 ≤ n i)
    (hk₁ : ∀ i ∈ s₁, 1 ≤ k₁ i) (hk₂ : ∀ j ∈ s₂, 1 ≤ k₂ j) (hne : 1 ≤ s₁.card + s₂.card) :
    2 * (∑ i ∈ s₁, n i * k₁ i ^ 2) + (∑ j ∈ s₂, k₂ j ^ 2) =
        ((∑ i ∈ s₁, n i * k₁ i) + (∑ j ∈ s₂, k₂ j)) ^ 2 ↔
      (s₁.card = 1 ∧ s₂.card = 0 ∧ ∀ i ∈ s₁, n i = 2) ∨ (s₁.card = 0 ∧ s₂.card = 1) := by
  let A := ∑ i ∈ s₁, n i * k₁ i
  let B := ∑ j ∈ s₂, k₂ j
  have h1_le : ∀ i ∈ s₁, 2 * (n i * k₁ i ^ 2) ≤ (n i * k₁ i) ^ 2 :=
    fun i hi ↦ by nlinarith [hn i hi]
  have hS1_mid : 2 * (∑ i ∈ s₁, n i * k₁ i ^ 2) ≤ ∑ i ∈ s₁, (n i * k₁ i) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum h1_le
  have hS1_top : (∑ i ∈ s₁, (n i * k₁ i) ^ 2) ≤ A ^ 2 := sum_sq_le_sq_sum s₁ _
  have hS2_top : (∑ j ∈ s₂, k₂ j ^ 2) ≤ B ^ 2 := sum_sq_le_sq_sum s₂ k₂
  have hnk_pos : ∀ i ∈ s₁, 1 ≤ n i * k₁ i := fun i hi ↦ by nlinarith [hn i hi, hk₁ i hi]
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hexp : (A + B) ^ 2 = A ^ 2 + 2 * (A * B) + B ^ 2 := by ring
    change 2 * (∑ i ∈ s₁, n i * k₁ i ^ 2) + (∑ j ∈ s₂, k₂ j ^ 2) = (A + B) ^ 2 at heq
    rw [hexp] at heq
    have hAB0 : A * B = 0 := by omega
    have heq1_mid : ∑ i ∈ s₁, 2 * (n i * k₁ i ^ 2) = ∑ i ∈ s₁, (n i * k₁ i) ^ 2 := by
      rw [← Finset.mul_sum]; omega
    have heq1_top : (∑ i ∈ s₁, (n i * k₁ i) ^ 2) = A ^ 2 := by omega
    have heq2_top : (∑ j ∈ s₂, k₂ j ^ 2) = B ^ 2 := by omega
    have hc1 : s₁.card ≤ 1 := (sum_sq_eq_sq_sum_iff_card_le_one hnk_pos).mp heq1_top
    have hc2 : s₂.card ≤ 1 := (sum_sq_eq_sq_sum_iff_card_le_one hk₂).mp heq2_top
    have hn_eq : ∀ i ∈ s₁, n i = 2 := fun i hi ↦ by
      have hi_eq := (Finset.sum_eq_sum_iff_of_le h1_le).mp heq1_mid i hi
      have hki_sq : 1 ≤ k₁ i ^ 2 := by nlinarith [hk₁ i hi]
      nlinarith [hn i hi]
    rcases mul_eq_zero.mp hAB0 with hA0 | hB0
    · have hs1_empty : s₁ = ∅ := by
        by_contra hne1; obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne1
        have := (hnk_pos i hi).trans
          (Finset.single_le_sum (f := fun i ↦ n i * k₁ i) (fun _ _ ↦ Nat.zero_le _) hi)
        omega
      have hc1_0 : s₁.card = 0 := Finset.card_eq_zero.mpr hs1_empty
      exact Or.inr ⟨hc1_0, by omega⟩
    · have hs2_empty : s₂ = ∅ := by
        by_contra hne2; obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne2
        have := (hk₂ j hj).trans (Finset.single_le_sum (f := k₂) (fun _ _ ↦ Nat.zero_le _) hj)
        omega
      have hc2_0 : s₂.card = 0 := Finset.card_eq_zero.mpr hs2_empty
      exact Or.inl ⟨by omega, hc2_0, hn_eq⟩
  · rintro (⟨hc1, hc2, hn2⟩ | ⟨hc1, hc2⟩)
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
      have hs2 := Finset.card_eq_zero.mp hc2; subst ha hs2
      simp only [Finset.sum_singleton, Finset.sum_empty, hn2 a (Finset.mem_singleton_self a)]; ring
    · have hs1 := Finset.card_eq_zero.mp hc1
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc2; subst hs1 hb
      simp only [Finset.sum_empty, Finset.sum_singleton]; ring

/-- **Quadratic sum inequality** (`Icc` indexing): for `n_j ≥ 2` (`1 ≤ j ≤ l`),
`2 * ∑_{j=1}^l n_j k_j^2 + ∑_{j=l+1}^r k_j^2 ≤ (∑_{j=1}^l n_j k_j + ∑_{j=l+1}^r k_j)^2`. -/
theorem two_mul_sum_sq_add_sum_sq_le {l r : ℕ} {n k : ℕ → ℕ}
    (hn : ∀ j ∈ Finset.Icc 1 l, 2 ≤ n j) :
    2 * (∑ j ∈ Finset.Icc 1 l, n j * k j ^ 2) + (∑ j ∈ Finset.Icc (l + 1) r, k j ^ 2) ≤
      ((∑ j ∈ Finset.Icc 1 l, n j * k j) + (∑ j ∈ Finset.Icc (l + 1) r, k j)) ^ 2 :=
  finset_two_mul_sum_sq_add_sum_sq_le (Finset.Icc 1 l) (Finset.Icc (l + 1) r) n k k hn

/-- **Sharp repaired equality characterization** (`Icc` indexing): for `n_j ≥ 2` (`1 ≤ j ≤ l`),
`k_j ≥ 1`, and `1 ≤ g`, equality `2 * ∑_{j=1}^l n_j k_j^2 + ∑_{j=l+1}^r k_j^2 = g^2` holds iff
`(l = 1 ∧ n 1 = 2 ∧ r ≤ 1) ∨ (l = 0 ∧ r = 1)`. -/
theorem two_mul_sum_sq_add_sum_sq_eq_iff {l r : ℕ} {n k : ℕ → ℕ}
    (hn : ∀ j ∈ Finset.Icc 1 l, 2 ≤ n j) (hk₁ : ∀ j ∈ Finset.Icc 1 l, 1 ≤ k j)
    (hk₂ : ∀ j ∈ Finset.Icc (l + 1) r, 1 ≤ k j)
    (hg : 1 ≤ (∑ j ∈ Finset.Icc 1 l, n j * k j) + (∑ j ∈ Finset.Icc (l + 1) r, k j)) :
    2 * (∑ j ∈ Finset.Icc 1 l, n j * k j ^ 2) + (∑ j ∈ Finset.Icc (l + 1) r, k j ^ 2) =
        ((∑ j ∈ Finset.Icc 1 l, n j * k j) + (∑ j ∈ Finset.Icc (l + 1) r, k j)) ^ 2 ↔
      (l = 1 ∧ n 1 = 2 ∧ r ≤ 1) ∨ (l = 0 ∧ r = 1) := by
  have hc1 : (Finset.Icc 1 l).card = l := by simp
  have hc2 : (Finset.Icc (l + 1) r).card = r - l := by simp
  have hcard_pos : 1 ≤ (Finset.Icc 1 l).card + (Finset.Icc (l + 1) r).card := by
    by_contra h0
    have hl0 : l = 0 := by omega
    have hrl : r = 0 := by omega
    subst hl0 hrl; simp at hg
  rw [finset_two_mul_sum_sq_add_sum_sq_eq_iff hn hk₁ hk₂ hcard_pos, hc1, hc2]
  refine ⟨?_, ?_⟩
  · rintro (⟨rfl, hr0, hn2⟩ | ⟨rfl, hr1⟩)
    · exact Or.inl ⟨rfl, hn2 1 (by simp), by omega⟩
    · exact Or.inr ⟨rfl, by omega⟩
  · rintro (⟨rfl, hn1, hr1⟩ | ⟨rfl, rfl⟩)
    · refine Or.inl ⟨rfl, by omega, fun j hj ↦ ?_⟩
      obtain ⟨hj_ge, hj_le⟩ := Finset.mem_Icc.mp hj
      exact (show j = 1 by omega) ▸ hn1
    · exact Or.inr ⟨rfl, rfl⟩

/-- Specialization of `two_mul_sum_sq_add_sum_sq_eq_iff` under `l ≤ r` and `1 ≤ r`. -/
theorem two_mul_sum_sq_add_sum_sq_eq_iff_of_le {l r : ℕ} {n k : ℕ → ℕ}
    (hn : ∀ j ∈ Finset.Icc 1 l, 2 ≤ n j) (hk₁ : ∀ j ∈ Finset.Icc 1 l, 1 ≤ k j)
    (hk₂ : ∀ j ∈ Finset.Icc (l + 1) r, 1 ≤ k j) (hlr : l ≤ r) (hr : 1 ≤ r) :
    2 * (∑ j ∈ Finset.Icc 1 l, n j * k j ^ 2) + (∑ j ∈ Finset.Icc (l + 1) r, k j ^ 2) =
        ((∑ j ∈ Finset.Icc 1 l, n j * k j) + (∑ j ∈ Finset.Icc (l + 1) r, k j)) ^ 2 ↔
      (l = 1 ∧ n 1 = 2 ∧ r = 1) ∨ (l = 0 ∧ r = 1) := by
  have hg : 1 ≤ (∑ j ∈ Finset.Icc 1 l, n j * k j) + (∑ j ∈ Finset.Icc (l + 1) r, k j) := by
    by_cases hl : l = 0
    · subst hl; simp only [zero_add]
      have h1 : 1 ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨le_rfl, hr⟩
      have := (hk₂ 1 h1).trans (Finset.single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _) h1); omega
    · have h1 : 1 ∈ Finset.Icc 1 l := Finset.mem_Icc.mpr ⟨le_rfl, Nat.pos_of_ne_zero hl⟩
      have hnk : 1 ≤ n 1 * k 1 := by nlinarith [hn 1 h1, hk₁ 1 h1]
      have := hnk.trans
        (Finset.single_le_sum (f := fun j ↦ n j * k j) (fun _ _ ↦ Nat.zero_le _) h1)
      omega
  rw [two_mul_sum_sq_add_sum_sq_eq_iff hn hk₁ hk₂ hg]; omega

/-- **Quadratic sum inequality** (`Fin l` / `Fin m` indexing): for `n_i ≥ 2`,
`2 * ∑_{i : Fin l} n_i kA_i^2 + ∑_{j : Fin m} kE_j^2 ≤ (∑_i n_i kA_i + ∑_j kE_j)^2`. -/
theorem fin_two_mul_sum_sq_add_sum_sq_le {l m : ℕ} {n kA : Fin l → ℕ} {kE : Fin m → ℕ}
    (hn : ∀ i : Fin l, 2 ≤ n i) :
    2 * (∑ i : Fin l, n i * kA i ^ 2) + (∑ j : Fin m, kE j ^ 2) ≤
      ((∑ i : Fin l, n i * kA i) + (∑ j : Fin m, kE j)) ^ 2 :=
  finset_two_mul_sum_sq_add_sum_sq_le Finset.univ Finset.univ n kA kE fun i _ ↦ hn i

/-- **Sharp equality characterization** (`Fin l` / `Fin m` indexing): when `2 ≤ n i`,
`1 ≤ kA i`, `1 ≤ kE j`, and `1 ≤ l + m`, equality holds iff
`(l = 1 ∧ m = 0 ∧ ∀ i : Fin l, n i = 2) ∨ (l = 0 ∧ m = 1)`. -/
theorem fin_two_mul_sum_sq_add_sum_sq_eq_iff {l m : ℕ} {n kA : Fin l → ℕ} {kE : Fin m → ℕ}
    (hn : ∀ i : Fin l, 2 ≤ n i) (hkA : ∀ i : Fin l, 1 ≤ kA i) (hkE : ∀ j : Fin m, 1 ≤ kE j)
    (hlm : 1 ≤ l + m) :
    2 * (∑ i : Fin l, n i * kA i ^ 2) + (∑ j : Fin m, kE j ^ 2) =
        ((∑ i : Fin l, n i * kA i) + (∑ j : Fin m, kE j)) ^ 2 ↔
      (l = 1 ∧ m = 0 ∧ ∀ i : Fin l, n i = 2) ∨ (l = 0 ∧ m = 1) := by
  have hcard : 1 ≤ (Finset.univ : Finset (Fin l)).card + (Finset.univ : Finset (Fin m)).card := by
    simpa using hlm
  rw [finset_two_mul_sum_sq_add_sum_sq_eq_iff (fun i _ ↦ hn i) (fun i _ ↦ hkA i)
    (fun j _ ↦ hkE j) hcard]
  simp

/-- **Counterexample to the unamended `r = 0` condition**: at `l = 1, r = 1, n = 2, k = 1`, all
hypotheses `l ≤ r`, `1 ≤ g`, `2 ≤ n_j`, `1 ≤ k_j` and equality `4 = 2^2` hold, yet
`¬ ((l = 1 ∧ n 1 = 2 ∧ r = 0) ∨ (l = 0 ∧ r = 1))`. -/
theorem lemma_1202_erratum_r_eq_one_counterexample :
    ∃ (l r : ℕ) (n k : ℕ → ℕ), l ≤ r ∧ (∀ j ∈ Finset.Icc 1 l, 2 ≤ n j) ∧
      (∀ j ∈ Finset.Icc 1 l, 1 ≤ k j) ∧ (∀ j ∈ Finset.Icc (l + 1) r, 1 ≤ k j) ∧
      1 ≤ (∑ j ∈ Finset.Icc 1 l, n j * k j) + (∑ j ∈ Finset.Icc (l + 1) r, k j) ∧
      2 * (∑ j ∈ Finset.Icc 1 l, n j * k j ^ 2) + (∑ j ∈ Finset.Icc (l + 1) r, k j ^ 2) =
        ((∑ j ∈ Finset.Icc 1 l, n j * k j) + (∑ j ∈ Finset.Icc (l + 1) r, k j)) ^ 2 ∧
      ¬ ((l = 1 ∧ n 1 = 2 ∧ r = 0) ∨ (l = 0 ∧ r = 1)) :=
  ⟨1, 1, fun _ ↦ 2, fun _ ↦ 1, le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
    by decide, by decide, by decide⟩

/-- **Counterexample to the unamended `g = 2 k_1 ∨ g = k_1` condition**: at
`l = 0, r = 2, n = 2, k = 1`, all hypotheses `l ≤ r`, `2 ≤ g`, `2 ≤ n_j`, `1 ≤ k_j` and
`g = 2 * k 1` hold (`2 = 2 * 1`), yet `2 * ∑_{j=1}^l n_j k_j^2 + ∑_{j=l+1}^r k_j^2 ≠ g^2`. -/
theorem lemma_1202_erratum_g_eq_two_k1_counterexample :
    ∃ (l r : ℕ) (n k : ℕ → ℕ), l ≤ r ∧ (∀ j ∈ Finset.Icc 1 l, 2 ≤ n j) ∧
      (∀ j ∈ Finset.Icc 1 l, 1 ≤ k j) ∧ (∀ j ∈ Finset.Icc (l + 1) r, 1 ≤ k j) ∧
      2 ≤ (∑ j ∈ Finset.Icc 1 l, n j * k j) + (∑ j ∈ Finset.Icc (l + 1) r, k j) ∧
      (((∑ j ∈ Finset.Icc 1 l, n j * k j) + (∑ j ∈ Finset.Icc (l + 1) r, k j) = 2 * k 1) ∨
        ((∑ j ∈ Finset.Icc 1 l, n j * k j) + (∑ j ∈ Finset.Icc (l + 1) r, k j) = k 1)) ∧
      2 * (∑ j ∈ Finset.Icc 1 l, n j * k j ^ 2) + (∑ j ∈ Finset.Icc (l + 1) r, k j ^ 2) ≠
        ((∑ j ∈ Finset.Icc 1 l, n j * k j) + (∑ j ∈ Finset.Icc (l + 1) r, k j)) ^ 2 :=
  ⟨0, 2, fun _ ↦ 2, fun _ ↦ 1, by decide, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
    fun _ _ ↦ le_rfl, by decide, Or.inl (by decide), by decide⟩

end Papers.arxiv_2503_21642
