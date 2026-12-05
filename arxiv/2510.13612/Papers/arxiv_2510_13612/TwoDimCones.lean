module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. I. Farrán, J. C. Rosales, R.
   Tapia-Ramos, A. Vigneron-Tenorio, "On some affine semigroups characterized by a finite-state
   automata", arXiv:2510.13612 (v1), https://arxiv.org/abs/2510.13612. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13612.MonomialInvariants

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Two-Dimensional Rational Integer Cones and Graded Lexicographic Order

This module provides explicit coordinate constructors, `MonomialOrder.degLex` comparisons,
full-dimensionality criteria, and linear-inequality characterizations for the two-dimensional
integer cones `integerCone V` appearing in the counterexamples and worked examples of
J. I. Farrán, J. C. Rosales, R. Tapia-Ramos, and A. Vigneron-Tenorio, *On some affine semigroups
characterized by a finite-state automata* (`arXiv:2510.13612v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_13612.vec2`: canonical `Fin 2 →₀ ℕ` lattice vector constructor.
- `Papers.arxiv_2510_13612.degLex_lt_iff_fin2`: explicit coordinate form of `degLex` on $\N^2$.
- `Papers.arxiv_2510_13612.hasFullDimCone_top_fin2`,
  `Papers.arxiv_2510_13612.hasFullDimCone_of_vecs`: full-dimensionality criteria in $\N^2$.
- `Papers.arxiv_2510_13612.mem_integerCone_one_k_iff`,
  `Papers.arxiv_2510_13612.mem_integerCone_ex2_iff`,
  `Papers.arxiv_2510_13612.mem_integerCone_five_three_iff`: exact inequality characterizations for
  the 2D cones used in the counterexamples and worked examples.

## Source correspondence

- Section 1, Example 2 (`\label{ej:P-smgp}`, lines 127–130): `mem_integerCone_ex2_iff`.
- Section 2, Remark 5, Lemma 7, Theorem 8 counterexamples: `vec2`, `degLex_lt_iff_fin2`,
  `hasFullDimCone_top_fin2`, `hasFullDimCone_of_vecs`, `mem_integerCone_one_k_iff`.
- Sections 3–5, Examples 12, 15, 19:
  `mem_integerCone_five_three_iff`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_13612

open scoped MonomialOrder

/-- Construct a 2-dimensional lattice vector `(a, b) : Fin 2 →₀ ℕ`. -/
def vec2 (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![a, b]

lemma vec2_def (a b : ℕ) : vec2 a b = Finsupp.equivFunOnFinite.symm ![a, b] := by rfl

@[simp]
theorem vec2_zero (a b : ℕ) : vec2 a b 0 = a := by
  simp [vec2]

@[simp]
theorem vec2_one (a b : ℕ) : vec2 a b 1 = b := by
  simp [vec2]

theorem vec2_eta (x : Fin 2 →₀ ℕ) : x = vec2 (x 0) (x 1) := by
  ext i; fin_cases i <;> simp

@[simp]
theorem vec2_eq_zero_iff (a b : ℕ) : vec2 a b = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ ↦ by subst ha hb; ext i; fin_cases i <;> simp⟩
  · simpa using DFunLike.congr_fun h 0
  · simpa using DFunLike.congr_fun h 1

theorem vec2_add (a₁ b₁ a₂ b₂ : ℕ) :
    vec2 a₁ b₁ + vec2 a₂ b₂ = vec2 (a₁ + a₂) (b₁ + b₂) := by
  ext i; fin_cases i <;> simp

theorem vec2_inj {a₁ b₁ a₂ b₂ : ℕ} :
    vec2 a₁ b₁ = vec2 a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ ↦ by subst ha hb; rfl⟩
  · simpa using DFunLike.congr_fun h 0
  · simpa using DFunLike.congr_fun h 1

theorem totalDeg_eq_fin2 (x : Fin 2 →₀ ℕ) : totalDeg x = x 0 + x 1 := by
  rw [totalDeg_def, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]

theorem degree_eq_fin2 (x : Fin 2 →₀ ℕ) : x.degree = x 0 + x 1 := by
  rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _)]
  · exact Fin.sum_univ_two _
  · intro i _ hi; exact Finsupp.notMem_support_iff.mp hi

/-- Explicit coordinate comparison for `MonomialOrder.degLex` on `Fin 2 →₀ ℕ`. -/
theorem degLex_lt_iff_fin2 {x y : Fin 2 →₀ ℕ} :
    x ≺[MonomialOrder.degLex] y ↔
      x 0 + x 1 < y 0 + y 1 ∨ (x 0 + x 1 = y 0 + y 1 ∧ x 0 < y 0) := by
  rw [MonomialOrder.degLex_lt_iff, Finsupp.DegLex.lt_iff]
  simp only [ofDegLex_toDegLex, degree_eq_fin2]
  refine or_congr_right (and_congr_right fun hdeg ↦ ?_)
  constructor
  · intro hlt
    obtain ⟨i, hi_eq, hi_lt⟩ := Finsupp.Lex.lt_iff.mp hlt
    fin_cases i
    · simpa using hi_lt
    · have h0 : x 0 = y 0 := by simpa using hi_eq 0 (by decide)
      have h1 : x 1 < y 1 := by simpa using hi_lt
      omega
  · intro hx0
    rw [Finsupp.Lex.lt_iff]
    exact ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), hx0⟩

/-- The full ambient cone `⊤ : AddSubmonoid (Fin 2 →₀ ℕ)` is full-dimensional. -/
theorem hasFullDimCone_top_fin2 : HasFullDimCone (⊤ : AddSubmonoid (Fin 2 →₀ ℕ)) := by
  rw [hasFullDimCone_iff]
  have hspan : Submodule.span ℚ (natConeCast 2 '' ((⊤ : AddSubmonoid (Fin 2 →₀ ℕ)) :
      Set (Fin 2 →₀ ℕ))) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v
    have he0 : (![1, 0] : Fin 2 → ℚ) ∈
        Submodule.span ℚ (natConeCast 2 '' ((⊤ : AddSubmonoid (Fin 2 →₀ ℕ)) :
          Set (Fin 2 →₀ ℕ))) := by
      refine Submodule.subset_span ⟨vec2 1 0, trivial, ?_⟩
      ext i; fin_cases i <;> simp
    have he1 : (![0, 1] : Fin 2 → ℚ) ∈
        Submodule.span ℚ (natConeCast 2 '' ((⊤ : AddSubmonoid (Fin 2 →₀ ℕ)) :
          Set (Fin 2 →₀ ℕ))) := by
      refine Submodule.subset_span ⟨vec2 0 1, trivial, ?_⟩
      ext i; fin_cases i <;> simp
    have hv : v = v 0 • (![1, 0] : Fin 2 → ℚ) + v 1 • (![0, 1] : Fin 2 → ℚ) := by
      ext i; fin_cases i <;> simp
    rw [hv]
    exact add_mem (Submodule.smul_mem _ _ he0) (Submodule.smul_mem _ _ he1)
  rw [hspan, finrank_top, Module.finrank_fin_fun]

/-- Any 2D submonoid containing `(1, 1)` and `(1, 2)` is full-dimensional. -/
theorem hasFullDimCone_of_vecs {C : AddSubmonoid (Fin 2 →₀ ℕ)}
    (hu : vec2 1 1 ∈ C) (hv : vec2 1 2 ∈ C) : HasFullDimCone C := by
  rw [hasFullDimCone_iff]
  have hspan : Submodule.span ℚ (natConeCast 2 '' (C : Set (Fin 2 →₀ ℕ))) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro w
    have hu_sp : natConeCast 2 (vec2 1 1) ∈
        Submodule.span ℚ (natConeCast 2 '' (C : Set (Fin 2 →₀ ℕ))) :=
      Submodule.subset_span ⟨vec2 1 1, hu, rfl⟩
    have hv_sp : natConeCast 2 (vec2 1 2) ∈
        Submodule.span ℚ (natConeCast 2 '' (C : Set (Fin 2 →₀ ℕ))) :=
      Submodule.subset_span ⟨vec2 1 2, hv, rfl⟩
    have he1 : (![0, 1] : Fin 2 → ℚ) ∈
        Submodule.span ℚ (natConeCast 2 '' (C : Set (Fin 2 →₀ ℕ))) := by
      have heq : natConeCast 2 (vec2 1 2) - natConeCast 2 (vec2 1 1) = (![0, 1] : Fin 2 → ℚ) := by
        ext i; fin_cases i <;> norm_num
      exact heq ▸ sub_mem hv_sp hu_sp
    have he0 : (![1, 0] : Fin 2 → ℚ) ∈
        Submodule.span ℚ (natConeCast 2 '' (C : Set (Fin 2 →₀ ℕ))) := by
      have heq : natConeCast 2 (vec2 1 1) - (![0, 1] : Fin 2 → ℚ) = (![1, 0] : Fin 2 → ℚ) := by
        ext i; fin_cases i <;> norm_num
      exact heq ▸ sub_mem hu_sp he1
    have hw : w = w 0 • (![1, 0] : Fin 2 → ℚ) + w 1 • (![0, 1] : Fin 2 → ℚ) := by
      ext i; fin_cases i <;> simp
    rw [hw]
    exact add_mem (Submodule.smul_mem _ _ he0) (Submodule.smul_mem _ _ he1)
  rw [hspan, finrank_top, Module.finrank_fin_fun]

/-- Membership characterization for the integer cone spanned by `(1, 1)` and `(1, k)` (`1 < k`). -/
theorem mem_integerCone_one_k_iff (k : ℕ) (hk : 1 < k) {x : Fin 2 →₀ ℕ} :
    x ∈ integerCone ({![1, 1], ![1, (k : ℚ)]} : Finset (Fin 2 → ℚ)) ↔
      x 0 ≤ x 1 ∧ x 1 ≤ k * x 0 := by
  rw [mem_integerCone_iff]
  have hk_rat : (1 : ℚ) < (k : ℚ) := by exact_mod_cast hk
  constructor
  · intro hx
    let K : PointedCone ℚ (Fin 2 → ℚ) := PointedCone.ofConeComb
      {w : Fin 2 → ℚ | w 0 ≤ w 1 ∧ w 1 ≤ (k : ℚ) * w 0}
      ⟨0, by simp⟩
      (fun u hu v hv c hc d hd ↦ by
        simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
        exact ⟨by nlinarith, by nlinarith⟩)
    have hle : PointedCone.hull ℚ (({![1, 1], ![1, (k : ℚ)]} : Finset (Fin 2 → ℚ)) :
        Set (Fin 2 → ℚ)) ≤ K := by
      rw [PointedCone.hull, Submodule.span_le]
      intro w hw
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · exact ⟨by norm_num, by change (1 : ℚ) ≤ (k : ℚ) * 1; linarith⟩
      · exact ⟨by change (1 : ℚ) ≤ (k : ℚ); linarith,
          by change (k : ℚ) ≤ (k : ℚ) * 1; linarith⟩
    have hxK := hle hx
    change natConeCast 2 x 0 ≤ natConeCast 2 x 1 ∧
      natConeCast 2 x 1 ≤ (k : ℚ) * natConeCast 2 x 0 at hxK
    rw [natConeCast_apply, natConeCast_apply] at hxK
    exact ⟨by exact_mod_cast hxK.1, by exact_mod_cast hxK.2⟩
  · rintro ⟨hx01, hx1k⟩
    let a : ℚ := ((k : ℚ) * (x 0 : ℚ) - (x 1 : ℚ)) / ((k : ℚ) - 1)
    let b : ℚ := ((x 1 : ℚ) - (x 0 : ℚ)) / ((k : ℚ) - 1)
    have hden : 0 < (k : ℚ) - 1 := sub_pos.mpr hk_rat
    have hx1k' : (x 1 : ℚ) ≤ (k : ℚ) * (x 0 : ℚ) := by exact_mod_cast hx1k
    have hx01' : (x 0 : ℚ) ≤ (x 1 : ℚ) := by exact_mod_cast hx01
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hx1k') hden.le
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hx01') hden.le
    have hu : (![1, 1] : Fin 2 → ℚ) ∈
        PointedCone.hull ℚ (({![1, 1], ![1, (k : ℚ)]} : Finset (Fin 2 → ℚ)) :
          Set (Fin 2 → ℚ)) :=
      PointedCone.subset_hull (by simp)
    have hv : (![1, (k : ℚ)] : Fin 2 → ℚ) ∈
        PointedCone.hull ℚ (({![1, 1], ![1, (k : ℚ)]} : Finset (Fin 2 → ℚ)) :
          Set (Fin 2 → ℚ)) :=
      PointedCone.subset_hull (by simp)
    have hcomb := add_mem (PointedCone.smul_mem _ ha hu) (PointedCone.smul_mem _ hb hv)
    have hne : (k : ℚ) - 1 ≠ 0 := hden.ne'
    have heq : a • (![1, 1] : Fin 2 → ℚ) + b • (![1, (k : ℚ)] : Fin 2 → ℚ) =
        natConeCast 2 x := by
      ext i
      fin_cases i
      · simp only [a, b, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta,
          Matrix.cons_val_zero, natConeCast_apply]
        field_simp
        ring
      · simp only [a, b, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.mk_one,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, natConeCast_apply]
        field_simp
        ring
    exact heq ▸ hcomb

/-- Membership characterization for the integer cone of Examples 2 and 6, spanned by
`{(1, 1), (1, 2), (1, 3), (2, 1)}`. -/
theorem mem_integerCone_ex2_iff {x : Fin 2 →₀ ℕ} :
    x ∈ integerCone ({![1, 1], ![1, 2], ![1, 3], ![2, 1]} : Finset (Fin 2 → ℚ)) ↔
      x 0 ≤ 2 * x 1 ∧ x 1 ≤ 3 * x 0 := by
  rw [mem_integerCone_iff]
  constructor
  · intro hx
    let K : PointedCone ℚ (Fin 2 → ℚ) := PointedCone.ofConeComb
      {w : Fin 2 → ℚ | w 0 ≤ 2 * w 1 ∧ w 1 ≤ 3 * w 0}
      ⟨0, by simp⟩
      (fun u hu v hv c hc d hd ↦ by
        simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
        exact ⟨by nlinarith, by nlinarith⟩)
    have hle : PointedCone.hull ℚ
        (({![1, 1], ![1, 2], ![1, 3], ![2, 1]} : Finset (Fin 2 → ℚ)) :
          Set (Fin 2 → ℚ)) ≤ K := by
      rw [PointedCone.hull, Submodule.span_le]
      intro w hw
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
    have hxK := hle hx
    change natConeCast 2 x 0 ≤ 2 * natConeCast 2 x 1 ∧
      natConeCast 2 x 1 ≤ 3 * natConeCast 2 x 0 at hxK
    rw [natConeCast_apply, natConeCast_apply] at hxK
    exact ⟨by exact_mod_cast hxK.1, by exact_mod_cast hxK.2⟩
  · rintro ⟨hx01, hx10⟩
    let a : ℚ := (3 * (x 0 : ℚ) - (x 1 : ℚ)) / 5
    let b : ℚ := (2 * (x 1 : ℚ) - (x 0 : ℚ)) / 5
    have ha : 0 ≤ a := by
      have : (x 1 : ℚ) ≤ 3 * (x 0 : ℚ) := by exact_mod_cast hx10
      exact div_nonneg (sub_nonneg.mpr this) (by norm_num)
    have hb : 0 ≤ b := by
      have : (x 0 : ℚ) ≤ 2 * (x 1 : ℚ) := by exact_mod_cast hx01
      exact div_nonneg (sub_nonneg.mpr this) (by norm_num)
    have hu : (![2, 1] : Fin 2 → ℚ) ∈
        PointedCone.hull ℚ (({![1, 1], ![1, 2], ![1, 3], ![2, 1]} : Finset (Fin 2 → ℚ)) :
          Set (Fin 2 → ℚ)) :=
      PointedCone.subset_hull (by simp)
    have hv : (![1, 3] : Fin 2 → ℚ) ∈
        PointedCone.hull ℚ (({![1, 1], ![1, 2], ![1, 3], ![2, 1]} : Finset (Fin 2 → ℚ)) :
          Set (Fin 2 → ℚ)) :=
      PointedCone.subset_hull (by simp)
    have hcomb := add_mem (PointedCone.smul_mem _ ha hu) (PointedCone.smul_mem _ hb hv)
    have heq : a • (![2, 1] : Fin 2 → ℚ) + b • (![1, 3] : Fin 2 → ℚ) = natConeCast 2 x := by
      ext i
      fin_cases i
      · simp only [a, b, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta,
          Matrix.cons_val_zero, natConeCast_apply]
        ring
      · simp only [a, b, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.mk_one,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, natConeCast_apply]
        ring
    exact heq ▸ hcomb

/-- Membership characterization for the integer cone of Examples 12, 15, and 19, spanned by
`{(5, 1), (3, 1)}`. -/
theorem mem_integerCone_five_three_iff {x : Fin 2 →₀ ℕ} :
    x ∈ integerCone ({![5, 1], ![3, 1]} : Finset (Fin 2 → ℚ)) ↔
      3 * x 1 ≤ x 0 ∧ x 0 ≤ 5 * x 1 := by
  rw [mem_integerCone_iff]
  constructor
  · intro hx
    let K : PointedCone ℚ (Fin 2 → ℚ) := PointedCone.ofConeComb
      {w : Fin 2 → ℚ | 3 * w 1 ≤ w 0 ∧ w 0 ≤ 5 * w 1}
      ⟨0, by simp⟩
      (fun u hu v hv c hc d hd ↦ by
        simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
        exact ⟨by nlinarith, by nlinarith⟩)
    have hle : PointedCone.hull ℚ
        (({![5, 1], ![3, 1]} : Finset (Fin 2 → ℚ)) : Set (Fin 2 → ℚ)) ≤ K := by
      rw [PointedCone.hull, Submodule.span_le]
      intro w hw
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
    have hxK := hle hx
    change 3 * natConeCast 2 x 1 ≤ natConeCast 2 x 0 ∧
      natConeCast 2 x 0 ≤ 5 * natConeCast 2 x 1 at hxK
    rw [natConeCast_apply, natConeCast_apply] at hxK
    exact ⟨by exact_mod_cast hxK.1, by exact_mod_cast hxK.2⟩
  · rintro ⟨hx10, hx01⟩
    let a : ℚ := ((x 0 : ℚ) - 3 * (x 1 : ℚ)) / 2
    let b : ℚ := (5 * (x 1 : ℚ) - (x 0 : ℚ)) / 2
    have ha : 0 ≤ a := by
      have : 3 * (x 1 : ℚ) ≤ (x 0 : ℚ) := by exact_mod_cast hx10
      exact div_nonneg (sub_nonneg.mpr this) (by norm_num)
    have hb : 0 ≤ b := by
      have : (x 0 : ℚ) ≤ 5 * (x 1 : ℚ) := by exact_mod_cast hx01
      exact div_nonneg (sub_nonneg.mpr this) (by norm_num)
    have hu : (![5, 1] : Fin 2 → ℚ) ∈
        PointedCone.hull ℚ (({![5, 1], ![3, 1]} : Finset (Fin 2 → ℚ)) : Set (Fin 2 → ℚ)) :=
      PointedCone.subset_hull (by simp)
    have hv : (![3, 1] : Fin 2 → ℚ) ∈
        PointedCone.hull ℚ (({![5, 1], ![3, 1]} : Finset (Fin 2 → ℚ)) : Set (Fin 2 → ℚ)) :=
      PointedCone.subset_hull (by simp)
    have hcomb := add_mem (PointedCone.smul_mem _ ha hu) (PointedCone.smul_mem _ hb hv)
    have heq : a • (![5, 1] : Fin 2 → ℚ) + b • (![3, 1] : Fin 2 → ℚ) = natConeCast 2 x := by
      ext i
      fin_cases i
      · simp only [a, b, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta,
          Matrix.cons_val_zero, natConeCast_apply]
        ring
      · simp only [a, b, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.mk_one,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, natConeCast_apply]
        ring
    exact heq ▸ hcomb

end Papers.arxiv_2510_13612
