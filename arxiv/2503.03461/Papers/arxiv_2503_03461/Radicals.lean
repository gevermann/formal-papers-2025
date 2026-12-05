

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
public import PaperLib.FieldTheory.IntermediateField.FinGenExtension
public import PaperLib.NumberTheory.NumberField.RadicalFinGen

import Mathlib.Tactic.Positivity

/-!
# Trace Fields and Radicals in Finitely Generated Extensions of $\mathbb{Q}$

Formalization of Sections 2 and 3 of Peterzil and Sapire,
*Irrationality of the Length Spectrum* (`Main.tex`):

1. **Trace fields and finite generation (Definition 2.1, Lemma 2.2)**: bridges
   `Matrix.GeneralLinearGroup.traceField` and `Matrix.ProjectiveSpecialLinearGroup.traceField` to
   `ℚ`-adjunction `IntermediateField.adjoin ℚ {tr γ | γ ∈ Γ}` in characteristic zero, and
   formalizes finite generation of the trace field for any finitely generated matrix group.
2. **Real radical finiteness (Propositions 2.3, 3.1, and 3.3)**: finiteness of `n : ℕ` with
   `r ^ (1 / n) ∈ K`, finiteness of `n : ℕ` with `[K(r ^ (1 / n)) : K] = t`, and finiteness of
   `q ∈ ℚ ∩ (0, 1)` such that `r ^ q` has finite degree at most `t` over `K` (and at most `2` over
   a finitely generated extension of `traceField Γ`), with explicit `FiniteDimensional` guards
   against totalized `Module.finrank = 0`.
3. **Implicit positivity convention in Lemma 3.2**: the source paper implicitly uses
   `ℕ = ℤ_{≥ 1}` (writing `r ^ (1 / n)` and `1 ≤ k_i ≤ n`). Because Lean's `ℕ` includes `0`, we
   state Lemma 3.2 with explicit `0 < n` and also record the `n = 0` boundary example
   (`K = ⊥`, `t = 2`, `α = 1 + √2`).

## Main declarations

- `Papers.arxiv_2503_03461.Matrix.GeneralLinearGroup.traceField_eq_adjoin_rat`,
  `Papers.arxiv_2503_03461.Matrix.GeneralLinearGroup.traceField_essFiniteType_of_fg`,
  `Papers.arxiv_2503_03461.Matrix.ProjectiveSpecialLinearGroup.traceField_eq_adjoin_rat`,
  `Papers.arxiv_2503_03461.Matrix.ProjectiveSpecialLinearGroup.traceField_essFiniteType_of_fg`
- `Papers.arxiv_2503_03461.Real.finite_inv_nat_rpow_mem_of_fg`,
  `Papers.arxiv_2503_03461.Real.finite_inv_nat_rpow_mem_of_essFiniteType_rat`
- `Papers.arxiv_2503_03461.Real.counterexample_degree_of_radical_at_zero`,
  `Papers.arxiv_2503_03461.Real.not_lemma_degree_of_radical_unguarded`,
  `Papers.arxiv_2503_03461.Real.lemma_degree_of_radical_repaired`
- `Papers.arxiv_2503_03461.Real.finite_inv_nat_rpow_finrank_eq_of_fg`,
  `Papers.arxiv_2503_03461.Real.finite_rpow_rat_finrank_le_of_fg`,
  `Papers.arxiv_2503_03461.Real.finite_inv_nat_rpow_finrank_eq_of_essFiniteType_rat`,
  `Papers.arxiv_2503_03461.Real.finite_rpow_rat_finrank_le_of_essFiniteType_rat`,
  `Papers.arxiv_2503_03461.Real.finiteDimensional_adjoin_inv_nat_rpow`,
  `Papers.arxiv_2503_03461.Real.finiteDimensional_adjoin_rat_rpow`
- `Papers.arxiv_2503_03461.Fuchsian.finite_rpow_rat_finrank_le_two_of_traceField_essFiniteType`,
  `Fuchsian.finite_rpow_rat_finrank_le_two_of_traceField_essFiniteType_complex`

## Source correspondence

- `Main.tex`:
  - Definition 2.1 (`Main.tex:121-124`):
    `Papers.arxiv_2503_03461.Matrix.GeneralLinearGroup.traceField_eq_adjoin_rat`,
    `Papers.arxiv_2503_03461.Matrix.ProjectiveSpecialLinearGroup.traceField_eq_adjoin_rat`.
  - Lemma 2.2 (`Main.tex:128-131`):
    `Papers.arxiv_2503_03461.Matrix.GeneralLinearGroup.traceField_essFiniteType_of_fg`,
    `Papers.arxiv_2503_03461.Matrix.ProjectiveSpecialLinearGroup.traceField_essFiniteType_of_fg`.
  - Proposition 2.3 (`Main.tex:139-143`):
    `Papers.arxiv_2503_03461.Fuchsian.finite_rpow_rat_finrank_le_two_of_traceField_essFiniteType`,
    `Fuchsian.finite_rpow_rat_finrank_le_two_of_traceField_essFiniteType_complex`.
  - Proposition 3.1 (`Main.tex:159-162`):
    `Papers.arxiv_2503_03461.Real.finite_inv_nat_rpow_mem_of_fg`,
    `Papers.arxiv_2503_03461.Real.finite_inv_nat_rpow_mem_of_essFiniteType_rat`.
  - Lemma 3.2 (`Main.tex:183-186`):
    `Papers.arxiv_2503_03461.Real.lemma_degree_of_radical_repaired`,
    `Papers.arxiv_2503_03461.Real.counterexample_degree_of_radical_at_zero`,
    `Papers.arxiv_2503_03461.Real.not_lemma_degree_of_radical_unguarded`.
  - Proposition 3.3 (`Main.tex:194-197`):
    `Papers.arxiv_2503_03461.Real.finite_inv_nat_rpow_finrank_eq_of_fg`,
    `Papers.arxiv_2503_03461.Real.finite_rpow_rat_finrank_le_of_fg`,
    `Papers.arxiv_2503_03461.Real.finite_inv_nat_rpow_finrank_eq_of_essFiniteType_rat`,
    `Papers.arxiv_2503_03461.Real.finite_rpow_rat_finrank_le_of_essFiniteType_rat`.

## Formalization notes

See `README.md#formalization-notes` for the explicit `0 < n` positivity hypothesis in
Lemma 3.2 (`Main.tex:183-186`), clarifying the source paper's implicit `ℕ = ℤ_{≥ 1}` convention
under Lean's `0 ∈ ℕ`.
-/

@[expose] public section

open scoped IntermediateField MatrixGroups

/-! ### 1. Trace fields and finite generation -/

namespace Papers.arxiv_2503_03461

section Helpers

private lemma subfield_closure_eq_adjoin_rat {F : Type*} [Field F] [CharZero F] (S : Set F) :
    Subfield.closure S = (IntermediateField.adjoin ℚ S).toSubfield := by
  refine le_antisymm ?_ ?_
  · refine Subfield.closure_le.mpr fun x hx ↦ ?_
    exact IntermediateField.subset_adjoin ℚ S hx
  · let L : IntermediateField ℚ F :=
      { Subfield.closure S with
        algebraMap_mem' := fun q ↦ by
          change (q : F) ∈ Subfield.closure S
          exact SubfieldClass.ratCast_mem (Subfield.closure S) q }
    have hle : IntermediateField.adjoin ℚ S ≤ L :=
      IntermediateField.adjoin_le_iff.mpr (Subfield.subset_closure)
    exact hle

private lemma isIntegral_inv_nat_rpow {K : Type*} [Field K] [Algebra K ℝ] {r : ℝ}
    (hr_pos : 0 < r) (hrK : r ∈ Set.range (algebraMap K ℝ)) (n : ℕ) :
    IsIntegral K (r ^ ((n : ℝ)⁻¹)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [isIntegral_one]
  · obtain ⟨c, hc⟩ := hrK
    refine ⟨Polynomial.X ^ n - Polynomial.C c, Polynomial.monic_X_pow_sub_C c hn_pos.ne', ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hc,
      ← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn_pos.ne'), Real.rpow_one, sub_self]

private lemma isIntegral_rat_rpow {K : Type*} [Field K] [Algebra K ℝ] {r : ℝ}
    (hr_pos : 0 < r) (hrK : r ∈ Set.range (algebraMap K ℝ)) {q : ℚ} (hq : 0 < q) :
    IsIntegral K (r ^ (q : ℝ)) := by
  obtain ⟨c, hc⟩ := hrK
  have hden_pos : 0 < q.den := q.pos
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
  have ha_eq : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hnum_pos.le
  have hq_real : (q : ℝ) = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
    conv_lhs => rw [Rat.cast_def, ← ha_eq, Int.cast_natCast]
  refine ⟨Polynomial.X ^ q.den - Polynomial.C (c ^ q.num.natAbs),
    Polynomial.monic_X_pow_sub_C _ hden_pos.ne', ?_⟩
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_pow, hc,
    ← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le, hq_real,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hden_pos.ne'), Real.rpow_natCast, sub_self]

private lemma field_fg_range_of_essFiniteType {K : Type*} [Field K] [Algebra ℚ K] [Algebra K ℝ]
    [Algebra.EssFiniteType ℚ K] :
    Field.FG ((algebraMap K ℝ).fieldRange : Subfield ℝ) := by
  classical
  have hfgK : Field.FG K := (Field.fg_iff_essFiniteType_rat K).mpr inferInstance
  obtain ⟨S, hS⟩ := (Field.fg_iff K).mp hfgK
  let e : K ≃+* (algebraMap K ℝ).fieldRange := (algebraMap K ℝ).rangeRestrictFieldEquiv
  refine (Field.fg_iff (algebraMap K ℝ).fieldRange).mpr ⟨S.image e, eq_top_iff.mpr fun y _ ↦ ?_⟩
  have hle : (⊤ : Subfield K) ≤
      (Subfield.closure ((S.image e : Finset _) : Set _)).comap e.toRingHom := by
    rw [← hS, Subfield.closure_le]
    intro x hx
    exact Subfield.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem e hx))
  simpa using hle (show e.symm y ∈ (⊤ : Subfield K) from trivial)

private lemma finrank_adjoin_range_eq {K : Type*} [Field K] [Algebra K ℝ] (α : ℝ) :
    Module.finrank K K⟮α⟯ =
      Module.finrank ((algebraMap K ℝ).fieldRange : Subfield ℝ)
        ((algebraMap K ℝ).fieldRange : Subfield ℝ)⟮α⟯ := by
  let K₀ : Subfield ℝ := (algebraMap K ℝ).fieldRange
  let e : K ≃+* K₀ := (algebraMap K ℝ).rangeRestrictFieldEquiv
  have he_comm : (algebraMap K₀ ℝ).comp e.toRingHom = algebraMap K ℝ := by
    ext x
    rfl
  have he_inv : (algebraMap K ℝ).comp e.symm.toRingHom = algebraMap K₀ ℝ := by
    ext x
    change algebraMap K ℝ (e.symm x) = x.1
    exact congrArg Subtype.val (e.apply_symm_apply x)
  have hint_iff : IsIntegral K α ↔ IsIntegral K₀ α := by
    constructor
    · rintro ⟨p, hp, hpa⟩
      refine ⟨p.map e.toRingHom, hp.map e.toRingHom, ?_⟩
      rwa [Polynomial.eval₂_map, he_comm]
    · rintro ⟨q, hq, hqa⟩
      refine ⟨q.map e.symm.toRingHom, hq.map e.symm.toRingHom, ?_⟩
      rwa [Polynomial.eval₂_map, he_inv]
  by_cases hα : IsIntegral K α
  · have hα' : IsIntegral K₀ α := hint_iff.mp hα
    have hirr : Irreducible ((minpoly K α).map e.toRingHom) :=
      (minpoly.irreducible hα).map (Polynomial.mapEquiv e).toMulEquiv
    have hmon : ((minpoly K α).map e.toRingHom).Monic := (minpoly.monic hα).map e.toRingHom
    have hroot : Polynomial.aeval α ((minpoly K α).map e.toRingHom) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, he_comm, ← Polynomial.aeval_def,
        minpoly.aeval K α]
    have hmin : minpoly K₀ α = (minpoly K α).map e.toRingHom :=
      (minpoly.eq_of_irreducible_of_monic hirr hroot hmon).symm
    rw [IntermediateField.adjoin.finrank hα, IntermediateField.adjoin.finrank hα', hmin,
      Polynomial.natDegree_map]
  · have hα' : ¬ IsIntegral K₀ α := mt hint_iff.mpr hα
    have h1 : Module.finrank K K⟮α⟯ = 0 := Module.finrank_of_infinite_dimensional fun _ ↦
      hα ((IntermediateField.AdjoinSimple.isIntegral_gen K α).1 (IsIntegral.of_finite K _))
    have h2 : Module.finrank K₀ K₀⟮α⟯ = 0 := Module.finrank_of_infinite_dimensional fun _ ↦
      hα' ((IntermediateField.AdjoinSimple.isIntegral_gen K₀ α).1 (IsIntegral.of_finite K₀ _))
    rw [h1, h2]

end Helpers

end Papers.arxiv_2503_03461

section
open Matrix.GeneralLinearGroup

namespace Papers.arxiv_2503_03461
namespace Matrix.GeneralLinearGroup

/-- In characteristic zero, the trace field `Matrix.GeneralLinearGroup.traceField Γ` coincides
with the intermediate field `ℚ({tr γ : γ ∈ Γ})` over `ℚ` (Definition 2.1). -/
theorem traceField_eq_adjoin_rat {n F : Type*} [Fintype n] [DecidableEq n] [Field F] [CharZero F]
    (Γ : Subgroup (GL n F)) :
    traceField Γ =
      (IntermediateField.adjoin ℚ
        { t : F | ∃ γ ∈ Γ, Matrix.trace (γ : Matrix n n F) = t }).toSubfield := by
  rw [traceField_def, subfield_closure_eq_adjoin_rat]
  have hset : (Set.range fun γ : Γ ↦ Matrix.trace (γ.1 : Matrix n n F)) =
      { t : F | ∃ γ ∈ Γ, Matrix.trace (γ : Matrix n n F) = t } := by
    ext t
    exact ⟨fun ⟨⟨γ, hγ⟩, h⟩ ↦ ⟨γ, hγ, h⟩, fun ⟨γ, hγ, h⟩ ↦ ⟨⟨γ, hγ⟩, h⟩⟩
  rw [hset]

/-- **Lemma 2.2**: a finitely generated matrix group `Γ ≤ GL n F` (`[CharZero F]`) has a trace
field finitely generated (essentially of finite type) over `ℚ`. -/
theorem traceField_essFiniteType_of_fg {n F : Type*} [Fintype n] [DecidableEq n]
    [Field F] [CharZero F] (Γ : Subgroup (GL n F)) [Group.FG Γ] :
    Algebra.EssFiniteType ℚ (traceField Γ) ∧ Field.FG (traceField Γ) :=
  ⟨essFiniteType_rat_traceField_of_fg Γ, field_fg_traceField_of_fg Γ⟩

end Matrix.GeneralLinearGroup
end Papers.arxiv_2503_03461
end

section
open Matrix.ProjectiveSpecialLinearGroup

namespace Papers.arxiv_2503_03461
namespace Matrix.ProjectiveSpecialLinearGroup

/-- In characteristic zero, the projective trace field `traceField Γ` coincides with the
`ℚ`-adjunction of traces of `SL(2, F)` lifts of elements of `Γ` (Definition 2.1). -/
theorem traceField_eq_adjoin_rat {F : Type*} [Field F] [CharZero F] (Γ : Subgroup PSL(2, F)) :
    traceField Γ =
      (IntermediateField.adjoin ℚ
        { t : F | ∃ A : SL(2, F), (A : PSL(2, F)) ∈ Γ ∧
          Matrix.trace (A : Matrix (Fin 2) (Fin 2) F) = t }).toSubfield := by
  rw [traceField_def, subfield_closure_eq_adjoin_rat]

/-- **Lemma 2.2**: a finitely generated subgroup `Γ ≤ PSL(2, F)` (`[CharZero F]`) has a projective
trace field finitely generated (essentially of finite type) over `ℚ`. -/
theorem traceField_essFiniteType_of_fg {F : Type*} [Field F] [CharZero F]
    (Γ : Subgroup PSL(2, F)) [Group.FG Γ] :
    Algebra.EssFiniteType ℚ (traceField Γ) ∧ Field.FG (traceField Γ) :=
  ⟨essFiniteType_rat_traceField_of_fg Γ, field_fg_traceField_of_fg Γ⟩

end Matrix.ProjectiveSpecialLinearGroup
end Papers.arxiv_2503_03461
end

/-! ### 2. Real radical finiteness and Lemma 3.2 (`0 < n` convention) -/

namespace Papers.arxiv_2503_03461
namespace Real

/-- **Proposition 3.1**: for a finitely generated subfield `K : Subfield ℝ` and positive `r ∈ K`
with `r ≠ 1`, only finitely many `n : ℕ` satisfy `r ^ ((n : ℝ)⁻¹) ∈ K`. -/
theorem finite_inv_nat_rpow_mem_of_fg {K : Subfield ℝ} [Field.FG K] {r : ℝ}
    (hr_pos : 0 < r) (hr_ne : r ≠ 1) (hrK : r ∈ K) :
    {n : ℕ | r ^ ((n : ℝ)⁻¹) ∈ K}.Finite :=
  Real.finite_root_mem_of_field_fg hr_pos hr_ne hrK

/-- Generalization of `finite_inv_nat_rpow_mem_of_fg` (Proposition 3.1) to any field extension
`K / ℚ` essentially of finite type embedded in `ℝ`. -/
theorem finite_inv_nat_rpow_mem_of_essFiniteType_rat {K : Type*} [Field K] [Algebra ℚ K]
    [Algebra K ℝ] [Algebra.EssFiniteType ℚ K] {r : ℝ} (hr_pos : 0 < r) (hr_ne : r ≠ 1)
    (hrK : r ∈ Set.range (algebraMap K ℝ)) :
    {n : ℕ | r ^ ((n : ℝ)⁻¹) ∈ Set.range (algebraMap K ℝ)}.Finite := by
  have : Field.FG ((algebraMap K ℝ).fieldRange : Subfield ℝ) := field_fg_range_of_essFiniteType
  exact Real.finite_root_mem_of_field_fg (K := (algebraMap K ℝ).fieldRange) hr_pos hr_ne hrK

/-- Explicit `n = 0` boundary example for Lemma 3.2 (`Main.tex:183-186`) under Lean's `0 ∈ ℕ`
convention: with `K = (⊥ : Subfield ℝ)`, `t = 2`, `n = 0`, and `α = 1 + √2 ∈ ℝˣ`, `α ^ 0 ∈ K` and
`[K(α) : K] = 2` both hold, yet `α ^ 2 ∉ K`. This documents why the source paper's implicit
`ℕ = ℤ_{≥ 1}` convention is made explicit as `0 < n`. -/
theorem counterexample_degree_of_radical_at_zero :
    ∃ (K : Subfield ℝ) (t n : ℕ) (α : ℝˣ),
      (α : ℝ) ^ n ∈ K ∧ Module.finrank K K⟮(α : ℝ)⟯ = t ∧ (α : ℝ) ^ t ∉ K := by
  classical
  have hdis := Real.not_pow_mem_of_finrank_adjoin_eq_untyped_zero
  push Not at hdis
  exact hdis

/-- Shows that Lemma 3.2 (`Main.tex:183-186`) requires the positivity condition `0 < n` under
Lean's `0 ∈ ℕ` convention (unguarded quantification over `n : ℕ` fails at `n = 0`). -/
theorem not_lemma_degree_of_radical_unguarded :
    ¬ ∀ (K : Subfield ℝ) (t n : ℕ) (α : ℝˣ),
      (α : ℝ) ^ n ∈ K → Module.finrank K K⟮(α : ℝ)⟯ = t → (α : ℝ) ^ t ∈ K :=
  Real.not_pow_mem_of_finrank_adjoin_eq_untyped_zero

/-- **Lemma 3.2**: with the source paper's implicit `ℕ = ℤ_{≥ 1}` convention made explicit as
`0 < n`, `(α : ℝ) ^ t ∈ K` holds for all `K : Subfield ℝ`, `t n : ℕ`, and `α : ℝˣ` with
`(α : ℝ) ^ n ∈ K` and `[K(α) : K] = t`. -/
theorem lemma_degree_of_radical_repaired {K : Subfield ℝ} {t n : ℕ} {α : ℝˣ}
    (hn : 0 < n) (hpow : (α : ℝ) ^ n ∈ K) (hdeg : Module.finrank K K⟮(α : ℝ)⟯ = t) :
    (α : ℝ) ^ t ∈ K :=
  Real.pow_mem_of_finrank_adjoin_eq hn hpow hdeg

/-- First part of Proposition 3.3 (`Main.tex:194-197`) for `K : Subfield ℝ`:
only finitely many `n : ℕ` satisfy `FiniteDimensional K K⟮r ^ ((n : ℝ)⁻¹)⟯` and
`Module.finrank K K⟮r ^ ((n : ℝ)⁻¹)⟯ = t`. -/
theorem finite_inv_nat_rpow_finrank_eq_of_fg {K : Subfield ℝ} [Field.FG K] {r : ℝ}
    (hr_pos : 0 < r) (hr_ne : r ≠ 1) (hrK : r ∈ K) (t : ℕ) :
    {n : ℕ | FiniteDimensional K K⟮r ^ ((n : ℝ)⁻¹)⟯ ∧
      Module.finrank K K⟮r ^ ((n : ℝ)⁻¹)⟯ = t}.Finite :=
  (Real.finite_root_finrank_eq_of_field_fg hr_pos hr_ne hrK t).subset fun _ hn ↦ hn.2

/-- Second part of Proposition 3.3 (`Main.tex:194-197`) for
`K : Subfield ℝ`: only finitely many `q : ℚ` with `0 < q < 1` satisfy
`FiniteDimensional K K⟮r ^ (q : ℝ)⟯` and `Module.finrank K K⟮r ^ (q : ℝ)⟯ ≤ t`. -/
theorem finite_rpow_rat_finrank_le_of_fg {K : Subfield ℝ} [Field.FG K] {r : ℝ}
    (hr_pos : 0 < r) (hr_ne : r ≠ 1) (hrK : r ∈ K) (t : ℕ) :
    {q : ℚ | 0 < q ∧ q < 1 ∧ FiniteDimensional K K⟮r ^ (q : ℝ)⟯ ∧
      Module.finrank K K⟮r ^ (q : ℝ)⟯ ≤ t}.Finite :=
  (Real.finite_rpow_rat_finrank_le_of_field_fg hr_pos hr_ne hrK t).subset fun _ ⟨h0, h1, _, hd⟩ ↦
    ⟨h0, h1, hd⟩

/-- Extension of `finite_inv_nat_rpow_finrank_eq_of_fg` (Proposition 3.3) to `[Field K] [Algebra
ℚ K]
[Algebra K ℝ] [Algebra.EssFiniteType ℚ K]`, guarding against totalized `finrank = 0`. -/
theorem finite_inv_nat_rpow_finrank_eq_of_essFiniteType_rat {K : Type*} [Field K] [Algebra ℚ K]
    [Algebra K ℝ] [Algebra.EssFiniteType ℚ K] {r : ℝ} (hr_pos : 0 < r) (hr_ne : r ≠ 1)
    (hrK : r ∈ Set.range (algebraMap K ℝ)) (t : ℕ) :
    {n : ℕ | FiniteDimensional K K⟮r ^ ((n : ℝ)⁻¹)⟯ ∧
      Module.finrank K K⟮r ^ ((n : ℝ)⁻¹)⟯ = t}.Finite := by
  have : Field.FG ((algebraMap K ℝ).fieldRange : Subfield ℝ) := field_fg_range_of_essFiniteType
  refine (Real.finite_root_finrank_eq_of_field_fg
    (K := (algebraMap K ℝ).fieldRange) hr_pos hr_ne hrK t).subset fun n hn ↦ ?_
  exact (finrank_adjoin_range_eq (r ^ ((n : ℝ)⁻¹))).symm.trans hn.2

/-- Extension of `finite_rpow_rat_finrank_le_of_fg` (Proposition 3.3) to `[Field K] [Algebra ℚ K]
[Algebra K ℝ] [Algebra.EssFiniteType ℚ K]`, guarding against totalized `finrank = 0`. -/
theorem finite_rpow_rat_finrank_le_of_essFiniteType_rat {K : Type*} [Field K] [Algebra ℚ K]
    [Algebra K ℝ] [Algebra.EssFiniteType ℚ K] {r : ℝ} (hr_pos : 0 < r) (hr_ne : r ≠ 1)
    (hrK : r ∈ Set.range (algebraMap K ℝ)) (t : ℕ) :
    {q : ℚ | 0 < q ∧ q < 1 ∧ FiniteDimensional K K⟮r ^ (q : ℝ)⟯ ∧
      Module.finrank K K⟮r ^ (q : ℝ)⟯ ≤ t}.Finite := by
  have : Field.FG ((algebraMap K ℝ).fieldRange : Subfield ℝ) := field_fg_range_of_essFiniteType
  refine (Real.finite_rpow_rat_finrank_le_of_field_fg
    (K := (algebraMap K ℝ).fieldRange) hr_pos hr_ne hrK t).subset ?_
  rintro q ⟨hq0, hq1, _, hqdeg⟩
  exact ⟨hq0, hq1, (finrank_adjoin_range_eq (r ^ (q : ℝ))).symm.trans_le hqdeg⟩

/-- Over `[Field K] [Algebra K ℝ]` with `r ∈ range (algebraMap K ℝ)`, every `r ^ (1 / n)` is
automatically integral, so `FiniteDimensional K K⟮r ^ (1 / n)⟯` holds without extra hypotheses. -/
theorem finiteDimensional_adjoin_inv_nat_rpow {K : Type*} [Field K] [Algebra K ℝ] {r : ℝ}
    (hr_pos : 0 < r) (hrK : r ∈ Set.range (algebraMap K ℝ)) (n : ℕ) :
    FiniteDimensional K K⟮r ^ ((n : ℝ)⁻¹)⟯ :=
  IntermediateField.adjoin.finiteDimensional (isIntegral_inv_nat_rpow hr_pos hrK n)

/-- Over `[Field K] [Algebra K ℝ]` with `r ∈ range (algebraMap K ℝ)` and `0 < q`, `r ^ q` is
automatically integral, so `FiniteDimensional K K⟮r ^ (q : ℝ)⟯` holds unconditionally. -/
theorem finiteDimensional_adjoin_rat_rpow {K : Type*} [Field K] [Algebra K ℝ] {r : ℝ}
    (hr_pos : 0 < r) (hrK : r ∈ Set.range (algebraMap K ℝ)) {q : ℚ} (hq : 0 < q) :
    FiniteDimensional K K⟮r ^ (q : ℝ)⟯ :=
  IntermediateField.adjoin.finiteDimensional (isIntegral_rat_rpow hr_pos hrK hq)

end Real
end Papers.arxiv_2503_03461

/-! ### 3. Finitely many rational powers of degree at most two over trace-field extensions -/

section
open Matrix.ProjectiveSpecialLinearGroup

namespace Papers.arxiv_2503_03461
namespace Fuchsian

/-- **Real form of Proposition 2.3** (`Main.tex:139-143`): for any finitely generated subgroup
`Γ ≤ PSL(2, ℝ)`, any positive `r ∈ traceField Γ` with `r ≠ 1`, and any real finitely generated
extension `K / traceField Γ`, only finitely many `q ∈ ℚ ∩ (0, 1)` make `r ^ q` finite-dimensional
of degree at most `2` over `K`. Generalizes the source hypothesis by not requiring discreteness
of `Γ`. -/
theorem finite_rpow_rat_finrank_le_two_of_traceField_essFiniteType (Γ : Subgroup PSL(2, ℝ))
    [Group.FG Γ] {r : ℝ} (hr_pos : 0 < r) (hr_ne : r ≠ 1) (hr_mem : r ∈ traceField Γ)
    (K : Type*) [Field K] [Algebra (traceField Γ) K] [Algebra K ℝ]
    [IsScalarTower (traceField Γ) K ℝ] [Algebra.EssFiniteType (traceField Γ) K] :
    {q : ℚ | 0 < q ∧ q < 1 ∧ FiniteDimensional K K⟮r ^ (q : ℝ)⟯ ∧
      Module.finrank K K⟮r ^ (q : ℝ)⟯ ≤ 2}.Finite := by
  have : Field.FG (traceField Γ) := field_fg_traceField_of_fg Γ
  have hfin := Real.finite_rpow_rat_finrank_le_of_essFiniteType
    (F := traceField Γ) (K := K) hr_pos hr_ne ⟨⟨r, hr_mem⟩, rfl⟩ 2
  exact hfin.subset fun _ ⟨hq0, hq1, _, hdeg⟩ ↦ ⟨hq0, hq1, hdeg⟩

/-- **Complex form of Proposition 2.3** (`Main.tex:139-143`): extends to arbitrary finitely
generated extensions `K / traceField Γ` embedded in `ℂ` compatibly with `traceField Γ ↪ ℝ ↪ ℂ`.
Generalizes the source hypothesis by not requiring discreteness of `Γ`. -/
theorem finite_rpow_rat_finrank_le_two_of_traceField_essFiniteType_complex
    (Γ : Subgroup PSL(2, ℝ)) [Group.FG Γ] {r : ℝ} (hr_pos : 0 < r) (hr_ne : r ≠ 1)
    (hr_mem : r ∈ traceField Γ) (K : Type*) [Field K] [Algebra (traceField Γ) K] [Algebra K ℂ]
    [Algebra.EssFiniteType (traceField Γ) K]
    (hcompat : ∀ x : traceField Γ, algebraMap K ℂ (algebraMap (traceField Γ) K x) = (x : ℝ)) :
    {q : ℚ | 0 < q ∧ q < 1 ∧ FiniteDimensional K K⟮((r ^ (q : ℝ) : ℝ) : ℂ)⟯ ∧
      Module.finrank K K⟮((r ^ (q : ℝ) : ℝ) : ℂ)⟯ ≤ 2}.Finite := by
  have hfg : Field.FG (traceField Γ) := field_fg_traceField_of_fg Γ
  let : Algebra (traceField Γ) ℂ := ((algebraMap ℝ ℂ).comp (traceField Γ).subtype).toAlgebra
  have htower : IsScalarTower (traceField Γ) K ℂ :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (hcompat x).symm
  have hfin := @Complex.finite_rpow_rat_finrank_le_of_essFiniteType (traceField Γ) K _ _ hfg _ _ _
    htower _ _ hr_pos hr_ne ⟨⟨r, hr_mem⟩, rfl⟩ 2
  exact hfin.subset fun _ ⟨hq0, hq1, _, hdeg⟩ ↦ ⟨hq0, hq1, hdeg⟩

end Fuchsian
end Papers.arxiv_2503_03461
end
