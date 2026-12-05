module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Guyot, Samuel Jaques, "On the
   Addressability Problem on CSS Codes", arXiv:2502.13889, https://arxiv.org/abs/2502.13889,
   DOI: https://doi.org/10.22331/q-2026-06-30-2145. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_13889.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Splitting CSS Codes (Section 3)

This module formalizes Section 3 (*Splitting Codes*) of Jérôme Guyot and Samuel Jaques,
*On the Addressability Problem on CSS Codes* (`arXiv:2502.13889`), including coordinate masking,
direct-sum and Euclidean-duality invariance of code splitting, CSS code restriction, rate and
distance parameter relations (Proposition `prop:split-code-params`, bullets 1 and 2), and the
Section 3 worked example (`main.tex:350-427`).

## Main definitions

* `restrictVec`: coordinate masking `a ∩ h` on a subset `h : Finset ι`.
* `LinearCodeSplitsOn`, `supportedSubcode`: splitting of classical linear codes.
* `CSSCodeSplitsOn`, `IsSplittingCSS`, `IsNonSplittingCSS`: splitting of CSS codes.
* `extendByZero`, `restrictCSSCode`: zero-extension and restriction of a splitting CSS code to a
  split component `h`.

## Main results

* `linearCodeSplitsOn_iff_directSum`, `linearCodeSplitsOn_euclideanDual_iff`: direct-sum
  equivalence and invariance of splitting under Euclidean duality.
* `logicalDim_split`: additivity of logical dimension across any CSS split.
* `split_code_rate_le_max`, `split_code_minDistance_eq_min`: Proposition `prop:split-code-params`,
  bullets 1 and 2 (`main.tex:448-457`).
* `exampleSplitA_splits`, `exampleSplitB_splits`, `exampleSplit_common`, `exampleSplit_not_comm`:
  verification of the Section 3 worked example (`main.tex:350-427`), noting that the published
  matrices `A` and `B` exhibit the claimed classical and common splits while `A * Bᵀ ≠ 0`.
-/

public section

namespace Papers.arxiv_2502_13889

open scoped Matrix BigOperators
open InformationTheory Coding TauCeti

/-! ### 1. Coordinate masking and splitting definitions (Section 3) -/

section MaskingAndSplitting

variable {F ι : Type*} [Field F] [DecidableEq ι]

/-- Coordinate masking `a ∩ h`: keeps entries of `a` on `h` and zeros outside `h`. -/
@[expose] def restrictVec (h : Finset ι) (a : ι → F) : ι → F :=
  fun i ↦ if i ∈ h then a i else 0

@[simp]
theorem restrictVec_apply (h : Finset ι) (a : ι → F) (i : ι) :
    restrictVec h a i = if i ∈ h then a i else 0 := by rfl

@[simp]
theorem restrictVec_zero (h : Finset ι) : restrictVec h (0 : ι → F) = 0 := by
  ext i; simp

theorem restrictVec_add (h : Finset ι) (a b : ι → F) :
    restrictVec h (a + b) = restrictVec h a + restrictVec h b := by
  ext i; by_cases hi : i ∈ h <;> simp [hi]

theorem restrictVec_sub (h : Finset ι) (a b : ι → F) :
    restrictVec h (a - b) = restrictVec h a - restrictVec h b := by
  ext i; by_cases hi : i ∈ h <;> simp [hi]

theorem restrictVec_smul (h : Finset ι) (c : F) (a : ι → F) :
    restrictVec h (c • a) = c • restrictVec h a := by
  ext i; by_cases hi : i ∈ h <;> simp [hi]

@[simp]
theorem restrictVec_empty (a : ι → F) : restrictVec (∅ : Finset ι) a = 0 := by
  ext i; simp

@[simp]
theorem restrictVec_univ [Fintype ι] (a : ι → F) : restrictVec (Finset.univ : Finset ι) a = a := by
  ext i; simp

theorem restrictVec_inter (h₁ h₂ : Finset ι) (a : ι → F) :
    restrictVec h₂ (restrictVec h₁ a) = restrictVec (h₁ ∩ h₂) a := by
  ext i
  by_cases h1 : i ∈ h₁ <;> by_cases h2 : i ∈ h₂ <;> simp [h1, h2]

theorem restrictVec_add_compl [Fintype ι] (h : Finset ι) (a : ι → F) :
    restrictVec h a + restrictVec hᶜ a = a := by
  ext i; by_cases hi : i ∈ h <;> simp [hi]

theorem restrictVec_compl_eq_sub [Fintype ι] (h : Finset ι) (a : ι → F) :
    restrictVec hᶜ a = a - restrictVec h a :=
  eq_sub_of_add_eq' (restrictVec_add_compl h a)

theorem restrictVec_dot_eq [Fintype ι] (h : Finset ι) (a b : ι → F) :
    restrictVec h a ⬝ᵥ b = a ⬝ᵥ restrictVec h b := by
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ h <;> simp [hi]

theorem restrictVec_eq_vecMul_diagonal [Fintype ι] (h : Finset ι) (a : ι → F) :
    restrictVec h a = a ᵥ* Matrix.diagonal (fun i ↦ if i ∈ h then (1 : F) else 0) := by
  ext i
  by_cases hi : i ∈ h <;> simp [Matrix.vecMul_diagonal, hi]

/-- A classical linear code `C` *splits on* a coordinate subset `h` if `a ∩ h ∈ C` for every
`a ∈ C`. -/
@[expose] def LinearCodeSplitsOn (C : LinearCode F ι) (h : Finset ι) : Prop :=
  ∀ a ∈ C, restrictVec h a ∈ C

/-- Submodule of vectors in `C` supported inside `h`. -/
@[expose] def supportedSubcode (C : LinearCode F ι) (h : Finset ι) : LinearCode F ι where
  carrier := {a ∈ C | ∀ i ∉ h, a i = 0}
  add_mem' := fun {a b} ha hb ↦ ⟨C.add_mem ha.1 hb.1, fun i hi ↦ by simp [ha.2 i hi, hb.2 i hi]⟩
  zero_mem' := ⟨C.zero_mem, fun _ _ ↦ rfl⟩
  smul_mem' := fun c {a} ha ↦ ⟨C.smul_mem c ha.1, fun i hi ↦ by simp [ha.2 i hi]⟩

/-- **Section 3 Definition (direct-sum equivalence)**: `C` splits on `h` iff `C` is the internal
direct sum of its `h`-supported and `hᶜ`-supported subcodes. -/
theorem linearCodeSplitsOn_iff_directSum [Fintype ι] (C : LinearCode F ι) (h : Finset ι) :
    LinearCodeSplitsOn C h ↔
      C = supportedSubcode C h ⊔ supportedSubcode C hᶜ ∧
      Disjoint (supportedSubcode C h) (supportedSubcode C hᶜ) := by
  have hdisj : Disjoint (supportedSubcode C h) (supportedSubcode C hᶜ) := by
    rw [Submodule.disjoint_def]
    intro a ha₁ ha₂
    ext i
    by_cases hi : i ∈ h
    · exact ha₂.2 i (by simpa using hi)
    · exact ha₁.2 i hi
  constructor
  · intro hsplit
    refine ⟨le_antisymm ?_ (sup_le (fun a ha ↦ ha.1) (fun a ha ↦ ha.1)), hdisj⟩
    intro a ha
    have h1 : restrictVec h a ∈ supportedSubcode C h :=
      ⟨hsplit a ha, fun i hi ↦ by simp [hi]⟩
    have h2 : restrictVec hᶜ a ∈ supportedSubcode C hᶜ := by
      refine ⟨?_, fun i hi ↦ by simp [hi]⟩
      rw [restrictVec_compl_eq_sub]
      exact C.sub_mem ha (hsplit a ha)
    rw [← restrictVec_add_compl h a]
    exact Submodule.add_mem_sup h1 h2
  · rintro ⟨heq, -⟩ a ha
    rw [heq] at ha
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp ha
    have hres : restrictVec h (u + v) = u := by
      ext i
      by_cases hi : i ∈ h
      · have hvi : v i = 0 := hv.2 i (by simpa using hi)
        simp [hi, hvi]
      · have hui : u i = 0 := hu.2 i hi
        simp [hi, hui]
    rw [hres]
    exact hu.1

theorem LinearCodeSplitsOn.compl [Fintype ι] {C : LinearCode F ι} {h : Finset ι}
    (hs : LinearCodeSplitsOn C h) : LinearCodeSplitsOn C hᶜ := by
  intro a ha
  rw [restrictVec_compl_eq_sub]
  exact C.sub_mem ha (hs a ha)

theorem LinearCodeSplitsOn.inter {C : LinearCode F ι} {h₁ h₂ : Finset ι}
    (h1 : LinearCodeSplitsOn C h₁) (h2 : LinearCodeSplitsOn C h₂) :
    LinearCodeSplitsOn C (h₁ ∩ h₂) := by
  intro a ha
  rw [← restrictVec_inter]
  exact h2 _ (h1 a ha)

theorem LinearCodeSplitsOn.union {C : LinearCode F ι} {h₁ h₂ : Finset ι}
    (h1 : LinearCodeSplitsOn C h₁) (h2 : LinearCodeSplitsOn C h₂) :
    LinearCodeSplitsOn C (h₁ ∪ h₂) := by
  intro a ha
  have heq : restrictVec (h₁ ∪ h₂) a =
      restrictVec h₁ a + restrictVec h₂ a - restrictVec (h₁ ∩ h₂) a := by
    ext i
    by_cases hi1 : i ∈ h₁ <;> by_cases hi2 : i ∈ h₂ <;> simp [hi1, hi2]
  rw [heq]
  exact C.sub_mem (C.add_mem (h1 a ha) (h2 a ha)) ((h1.inter h2) a ha)

/-- Splitting is invariant under Euclidean duality: `C⊥` splits on `h` iff `C` splits on `h`. -/
theorem linearCodeSplitsOn_euclideanDual_iff [Fintype ι] (C : LinearCode F ι) (h : Finset ι) :
    LinearCodeSplitsOn C.euclideanDual h ↔ LinearCodeSplitsOn C h := by
  have hfwd : ∀ D : LinearCode F ι, LinearCodeSplitsOn D h → LinearCodeSplitsOn D.euclideanDual h :=
    fun D hD x hx ↦ by
      rw [Submodule.mem_euclideanDual'] at hx ⊢
      intro a ha
      rw [restrictVec_dot_eq]
      exact hx _ (hD a ha)
  exact ⟨fun hdual ↦ by simpa [Submodule.euclideanDual_euclideanDual] using hfwd _ hdual, hfwd C⟩

/-- If every row of `M` is either supported on `h` or disjoint from `h`, then `M.generatedBy`
splits on `h`. -/
theorem generatedBy_splits_of_rows {m : Type*} [Fintype m]
    (M : Matrix m ι F) (h : Finset ι)
    (hrows : ∀ r : m, restrictVec h (M.row r) = M.row r ∨ restrictVec h (M.row r) = 0) :
    LinearCodeSplitsOn M.generatedBy h := by
  classical
  intro a ha
  rw [Matrix.mem_generatedBy_iff] at ha
  obtain ⟨c, rfl⟩ := ha
  have hvec : c ᵥ* M = ∑ r : m, c r • M.row r := by
    ext j; simp [Matrix.vecMul, dotProduct]
  rw [hvec]
  have hres : restrictVec h (∑ r : m, c r • M.row r) =
      ∑ r : m, c r • restrictVec h (M.row r) := by
    ext j
    simp only [restrictVec_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j ∈ h <;> simp [hj]
  rw [hres]
  refine Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ ?_
  rcases hrows r with hr | hr
  · rw [hr]; exact Matrix.row_mem_generatedBy M r
  · rw [hr]; exact Submodule.zero_mem _

/-- A CSS code `Q` splits on `h` if both its `X`- and `Z`-stabilizer codes split on `h`. -/
@[expose] def CSSCodeSplitsOn {mX mZ : Type*} [Fintype ι] [Fintype mX] [Fintype mZ]
    (Q : CSSCode F mX mZ ι) (h : Finset ι) : Prop :=
  LinearCodeSplitsOn Q.xStabilizer h ∧ LinearCodeSplitsOn Q.zStabilizer h

theorem CSSCodeSplitsOn.compl {mX mZ : Type*} [Fintype ι] [Fintype mX] [Fintype mZ]
    {Q : CSSCode F mX mZ ι} {h : Finset ι} (hs : CSSCodeSplitsOn Q h) :
    CSSCodeSplitsOn Q hᶜ :=
  ⟨hs.1.compl, hs.2.compl⟩

theorem CSSCodeSplitsOn.xCode {mX mZ : Type*} [Fintype ι] [Fintype mX] [Fintype mZ]
    {Q : CSSCode F mX mZ ι} {h : Finset ι} (hs : CSSCodeSplitsOn Q h) :
    LinearCodeSplitsOn Q.xCode h := by
  rw [← Q.euclideanDual_xStabilizer, linearCodeSplitsOn_euclideanDual_iff]
  exact hs.1

theorem CSSCodeSplitsOn.zCode {mX mZ : Type*} [Fintype ι] [Fintype mX] [Fintype mZ]
    {Q : CSSCode F mX mZ ι} {h : Finset ι} (hs : CSSCodeSplitsOn Q h) :
    LinearCodeSplitsOn Q.zCode h := by
  rw [← Q.euclideanDual_zStabilizer, linearCodeSplitsOn_euclideanDual_iff]
  exact hs.2

/-- **Definition (Splitting)** (`main.tex:341-345`):
A CSS code `Q` is *splitting* if it splits on some non-empty proper subset `h ⊂neq ι`. -/
@[expose] def IsSplittingCSS {mX mZ : Type*} [Fintype ι] [Fintype mX] [Fintype mZ]
    (Q : CSSCode F mX mZ ι) : Prop :=
  ∃ h : Finset ι, h.Nonempty ∧ h ≠ Finset.univ ∧ CSSCodeSplitsOn Q h

/-- A CSS code `Q` is *non-splitting* if it admits no non-empty proper split. -/
@[expose] def IsNonSplittingCSS {mX mZ : Type*} [Fintype ι] [Fintype mX] [Fintype mZ]
    (Q : CSSCode F mX mZ ι) : Prop :=
  ¬ IsSplittingCSS Q

theorem isNonSplittingCSS_iff {mX mZ : Type*} [Fintype ι] [Fintype mX] [Fintype mZ]
    (Q : CSSCode F mX mZ ι) :
    IsNonSplittingCSS Q ↔ ∀ h : Finset ι, CSSCodeSplitsOn Q h → h = ∅ ∨ h = Finset.univ := by
  unfold IsNonSplittingCSS IsSplittingCSS
  constructor
  · intro hns h hs
    by_contra hne
    push Not at hne
    exact hns ⟨h, hne.1, hne.2, hs⟩
  · rintro hall ⟨h, hne, hnu, hs⟩
    rcases hall h hs with rfl | rfl
    · exact Finset.not_nonempty_empty hne
    · exact hnu rfl

end MaskingAndSplitting

/-! ### 2. Zero-extension, CSS restriction, and Proposition `prop:split-code-params` -/

section ExtendByZero

variable {F ι : Type*} [Field F] [DecidableEq ι]

/-- Extend a vector on `{i : ι // i ∈ h}` to `ι → F` by zero outside `h`. -/
@[expose] def extendByZero (h : Finset ι) (v : {i : ι // i ∈ h} → F) : ι → F :=
  fun i ↦ if hi : i ∈ h then v ⟨i, hi⟩ else 0

theorem extendByZero_apply (h : Finset ι) (v : {i : ι // i ∈ h} → F) (i : ι) :
    extendByZero h v i = if hi : i ∈ h then v ⟨i, hi⟩ else 0 := rfl

@[simp]
theorem extendByZero_apply_mem (h : Finset ι) (v : {i : ι // i ∈ h} → F) {i : ι} (hi : i ∈ h) :
    extendByZero h v i = v ⟨i, hi⟩ := by
  simp [extendByZero, hi]

@[simp]
theorem extendByZero_apply_not_mem (h : Finset ι) (v : {i : ι // i ∈ h} → F) {i : ι}
    (hi : i ∉ h) : extendByZero h v i = 0 := by
  simp [extendByZero, hi]

theorem extendByZero_add (h : Finset ι) (u v : {i : ι // i ∈ h} → F) :
    extendByZero h (u + v) = extendByZero h u + extendByZero h v := by
  ext i; by_cases hi : i ∈ h <;> simp [hi]

theorem extendByZero_smul (h : Finset ι) (c : F) (v : {i : ι // i ∈ h} → F) :
    extendByZero h (c • v) = c • extendByZero h v := by
  ext i; by_cases hi : i ∈ h <;> simp [hi]

theorem hammingNorm_extendByZero [Fintype ι] [DecidableEq F] (h : Finset ι)
    (v : {i : ι // i ∈ h} → F) : hammingNorm (extendByZero h v) = hammingNorm v := by
  simp only [hammingNorm]
  refine Finset.card_bij (fun i hi ↦ ⟨i, by
    by_contra hni
    simp [hni] at hi⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_cases hmem : i ∈ h
    · simpa [hmem] using hi
    · simp [hmem] at hi
  · intro i₁ _ i₂ _ heq
    exact congrArg Subtype.val heq
  · intro j hj
    refine ⟨j.1, ?_, by ext; rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simpa [j.2] using hj

/-- Dimension additivity of a classical linear code across a split `h` and `hᶜ`. -/
theorem finrank_split_linearCode [Fintype ι] {C : LinearCode F ι} {h : Finset ι}
    (hs : LinearCodeSplitsOn C h)
    {C₁ : LinearCode F {i : ι // i ∈ h}} {C₂ : LinearCode F {i : ι // i ∈ hᶜ}}
    (h1 : ∀ v, v ∈ C₁ ↔ extendByZero h v ∈ C)
    (h2 : ∀ v, v ∈ C₂ ↔ extendByZero hᶜ v ∈ C) :
    Module.finrank F C = Module.finrank F C₁ + Module.finrank F C₂ := by
  let e : C ≃ₗ[F] C₁ × C₂ :=
    { toFun := fun a ↦
        (⟨fun j ↦ a.1 j.1, (h1 _).mpr (by
            have heq : extendByZero h (fun j : {i : ι // i ∈ h} ↦ a.1 j.1) = restrictVec h a.1 := by
              ext i; by_cases hi : i ∈ h <;> simp [hi]
            rw [heq]; exact hs a.1 a.2)⟩,
         ⟨fun j ↦ a.1 j.1, (h2 _).mpr (by
            have heq : extendByZero hᶜ (fun j : {i : ι // i ∈ hᶜ} ↦ a.1 j.1) =
                restrictVec hᶜ a.1 := by
              ext i; by_cases hi : i ∈ hᶜ <;> simp [hi]
            rw [heq]; exact hs.compl a.1 a.2)⟩)
      invFun := fun p ↦
        ⟨extendByZero h p.1.1 + extendByZero hᶜ p.2.1,
          C.add_mem ((h1 _).mp p.1.2) ((h2 _).mp p.2.2)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun a ↦ by
        ext i
        by_cases hi : i ∈ h
        · have hni : i ∉ hᶜ := by simpa using hi
          simp [hi, hni]
        · have hci : i ∈ hᶜ := by simpa using hi
          simp [hi, hci]
      right_inv := fun ⟨a₁, a₂⟩ ↦ by
        ext ⟨i, hi⟩
        · have hni : i ∉ hᶜ := by simpa using hi
          simp [hi, hni]
        · have hni : i ∉ h := by simpa using hi
          simp [hi, hni] }
  rw [e.finrank_eq, Module.finrank_prod]

end ExtendByZero

section SplitParams

variable {F mX mZ ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] [Fintype mX] [Fintype mZ]

/-- Restrict a splitting CSS code `Q` to a split coordinate subset `h`. -/
@[expose] def restrictCSSCode (Q : CSSCode F mX mZ ι) (h : Finset ι) (hs : CSSCodeSplitsOn Q h) :
    CSSCode F mX mZ {i : ι // i ∈ h} where
  hX := Q.hX.submatrix id Subtype.val
  hZ := Q.hZ.submatrix id Subtype.val
  comm := by
    classical
    ext r₁ r₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.zero_apply]
    have hrowX : Q.hX.row r₁ ∈ Q.xStabilizer := by
      rw [Q.xStabilizer_def]; exact Matrix.row_mem_generatedBy Q.hX r₁
    have hrowZ : Q.hZ.row r₂ ∈ Q.zStabilizer := by
      rw [Q.zStabilizer_def]; exact Matrix.row_mem_generatedBy Q.hZ r₂
    have hresX : restrictVec h (Q.hX.row r₁) ∈ Q.xStabilizer := hs.1 _ hrowX
    have hzDual : Q.hZ.row r₂ ∈ Q.xStabilizer.euclideanDual := by
      rw [Q.euclideanDual_xStabilizer]; exact Q.zStabilizer_le_xCode hrowZ
    have hdot := (Submodule.mem_euclideanDual.mp hzDual) _ hresX
    rw [dotProduct] at hdot
    rw [← hdot]
    symm
    calc
      ∑ i : ι, restrictVec h (Q.hX.row r₁) i * Q.hZ.row r₂ i
          = ∑ i ∈ h, Q.hX r₁ i * Q.hZ r₂ i := by
              rw [← Finset.sum_subset (Finset.subset_univ h)]
              · exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
              · intro i _ hi; simp [hi]
      _ = ∑ i : {i : ι // i ∈ h}, Q.hX r₁ i.1 * Q.hZ r₂ i.1 := by
            exact (Finset.sum_coe_sort h (fun i ↦ Q.hX r₁ i * Q.hZ r₂ i)).symm

theorem mem_restrictCSSCode_xStabilizer_iff (Q : CSSCode F mX mZ ι) (h : Finset ι)
    (hs : CSSCodeSplitsOn Q h) (v : {i : ι // i ∈ h} → F) :
    v ∈ (restrictCSSCode Q h hs).xStabilizer ↔ extendByZero h v ∈ Q.xStabilizer := by
  constructor
  · intro hv
    rw [CSSCode.mem_xStabilizer_iff] at hv
    obtain ⟨a, ha⟩ := hv
    have haX : a ᵥ* Q.hX ∈ Q.xStabilizer := Q.mem_xStabilizer_iff.mpr ⟨a, rfl⟩
    have heq : extendByZero h v = restrictVec h (a ᵥ* Q.hX) := by
      ext i
      by_cases hi : i ∈ h
      · simp only [extendByZero_apply_mem h v hi, restrictVec_apply, hi, ↓reduceIte]
        have := congrFun ha ⟨i, hi⟩
        simpa [restrictCSSCode, Matrix.vecMul, dotProduct] using this.symm
      · simp [hi]
    rw [heq]
    exact hs.1 _ haX
  · intro hv
    rw [CSSCode.mem_xStabilizer_iff] at hv ⊢
    obtain ⟨a, ha⟩ := hv
    refine ⟨a, ?_⟩
    ext ⟨i, hi⟩
    have := congrFun ha i
    simpa [restrictCSSCode, Matrix.vecMul, dotProduct, hi] using this

theorem mem_restrictCSSCode_zStabilizer_iff (Q : CSSCode F mX mZ ι) (h : Finset ι)
    (hs : CSSCodeSplitsOn Q h) (v : {i : ι // i ∈ h} → F) :
    v ∈ (restrictCSSCode Q h hs).zStabilizer ↔ extendByZero h v ∈ Q.zStabilizer := by
  constructor
  · intro hv
    rw [CSSCode.mem_zStabilizer_iff] at hv
    obtain ⟨a, ha⟩ := hv
    have haZ : a ᵥ* Q.hZ ∈ Q.zStabilizer := Q.mem_zStabilizer_iff.mpr ⟨a, rfl⟩
    have heq : extendByZero h v = restrictVec h (a ᵥ* Q.hZ) := by
      ext i
      by_cases hi : i ∈ h
      · simp only [extendByZero_apply_mem h v hi, restrictVec_apply, hi, ↓reduceIte]
        have := congrFun ha ⟨i, hi⟩
        simpa [restrictCSSCode, Matrix.vecMul, dotProduct] using this.symm
      · simp [hi]
    rw [heq]
    exact hs.2 _ haZ
  · intro hv
    rw [CSSCode.mem_zStabilizer_iff] at hv ⊢
    obtain ⟨a, ha⟩ := hv
    refine ⟨a, ?_⟩
    ext ⟨i, hi⟩
    have := congrFun ha i
    simpa [restrictCSSCode, Matrix.vecMul, dotProduct, hi] using this

theorem mem_restrictCSSCode_xCode_iff (Q : CSSCode F mX mZ ι) (h : Finset ι)
    (hs : CSSCodeSplitsOn Q h) (v : {i : ι // i ∈ h} → F) :
    v ∈ (restrictCSSCode Q h hs).xCode ↔ extendByZero h v ∈ Q.xCode := by
  rw [← (restrictCSSCode Q h hs).euclideanDual_xStabilizer, ← Q.euclideanDual_xStabilizer,
    Submodule.mem_euclideanDual, Submodule.mem_euclideanDual]
  constructor
  · intro hv a ha
    have ha' : (fun j : {i : ι // i ∈ h} ↦ a j.1) ∈ (restrictCSSCode Q h hs).xStabilizer := by
      rw [mem_restrictCSSCode_xStabilizer_iff]
      have heq : extendByZero h (fun j : {i : ι // i ∈ h} ↦ a j.1) = restrictVec h a := by
        ext i; by_cases hi : i ∈ h <;> simp [hi]
      rw [heq]; exact hs.1 a ha
    have h0 := hv _ ha'
    rw [dotProduct] at h0 ⊢
    calc
      ∑ i : ι, a i * extendByZero h v i
          = ∑ i ∈ h, a i * extendByZero h v i := by
              rw [← Finset.sum_subset (Finset.subset_univ h)]
              intro i _ hi; simp [hi]
      _ = ∑ i : {i : ι // i ∈ h}, a i.1 * v i := by
            rw [← Finset.sum_coe_sort h]
            exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
      _ = 0 := h0
  · intro hv a ha
    rw [mem_restrictCSSCode_xStabilizer_iff] at ha
    have h0 := hv _ ha
    rw [dotProduct] at h0 ⊢
    rw [← h0]
    symm
    calc
      ∑ i : ι, extendByZero h a i * extendByZero h v i
          = ∑ i ∈ h, extendByZero h a i * extendByZero h v i := by
              rw [← Finset.sum_subset (Finset.subset_univ h)]
              intro i _ hi; simp [hi]
      _ = ∑ i : {i : ι // i ∈ h}, a i * v i := by
            rw [← Finset.sum_coe_sort h]
            exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]

theorem mem_restrictCSSCode_zCode_iff (Q : CSSCode F mX mZ ι) (h : Finset ι)
    (hs : CSSCodeSplitsOn Q h) (v : {i : ι // i ∈ h} → F) :
    v ∈ (restrictCSSCode Q h hs).zCode ↔ extendByZero h v ∈ Q.zCode := by
  rw [← (restrictCSSCode Q h hs).euclideanDual_zStabilizer, ← Q.euclideanDual_zStabilizer,
    Submodule.mem_euclideanDual, Submodule.mem_euclideanDual]
  constructor
  · intro hv b hb
    have hb' : (fun j : {i : ι // i ∈ h} ↦ b j.1) ∈ (restrictCSSCode Q h hs).zStabilizer := by
      rw [mem_restrictCSSCode_zStabilizer_iff]
      have heq : extendByZero h (fun j : {i : ι // i ∈ h} ↦ b j.1) = restrictVec h b := by
        ext i; by_cases hi : i ∈ h <;> simp [hi]
      rw [heq]; exact hs.2 b hb
    have h0 := hv _ hb'
    rw [dotProduct] at h0 ⊢
    calc
      ∑ i : ι, b i * extendByZero h v i
          = ∑ i ∈ h, b i * extendByZero h v i := by
              rw [← Finset.sum_subset (Finset.subset_univ h)]
              intro i _ hi; simp [hi]
      _ = ∑ i : {i : ι // i ∈ h}, b i.1 * v i := by
            rw [← Finset.sum_coe_sort h]
            exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
      _ = 0 := h0
  · intro hv b hb
    rw [mem_restrictCSSCode_zStabilizer_iff] at hb
    have h0 := hv _ hb
    rw [dotProduct] at h0 ⊢
    rw [← h0]
    symm
    calc
      ∑ i : ι, extendByZero h b i * extendByZero h v i
          = ∑ i ∈ h, extendByZero h b i * extendByZero h v i := by
              rw [← Finset.sum_subset (Finset.subset_univ h)]
              intro i _ hi; simp [hi]
      _ = ∑ i : {i : ι // i ∈ h}, b i * v i := by
            rw [← Finset.sum_coe_sort h]
            exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]

/-- Logical dimension is additive across any CSS code split. -/
theorem logicalDim_split (Q : CSSCode F mX mZ ι) (h : Finset ι) (hs : CSSCodeSplitsOn Q h) :
    Q.logicalDim =
      (restrictCSSCode Q h hs).logicalDim + (restrictCSSCode Q hᶜ hs.compl).logicalDim := by
  have hz := finrank_split_linearCode hs.zCode
    (mem_restrictCSSCode_zCode_iff Q h hs) (mem_restrictCSSCode_zCode_iff Q hᶜ hs.compl)
  have hx := finrank_split_linearCode hs.1
    (mem_restrictCSSCode_xStabilizer_iff Q h hs) (mem_restrictCSSCode_xStabilizer_iff Q hᶜ hs.compl)
  have h1 := (restrictCSSCode Q h hs).finrank_xStabilizer_le_finrank_zCode
  have h2 := (restrictCSSCode Q hᶜ hs.compl).finrank_xStabilizer_le_finrank_zCode
  rw [Q.logicalDim_def, (restrictCSSCode Q h hs).logicalDim_def,
    (restrictCSSCode Q hᶜ hs.compl).logicalDim_def]
  omega

/-- **Proposition `prop:split-code-params`, bullet 1** (`main.tex:448-457`):
If `Q` splits on a proper nonempty subset `h` into `Q₁` and `Q₂`, then
`k / n = (k₁ + k₂) / (n₁ + n₂) ≤ max (k₁ / n₁) (k₂ / n₂)`. -/
theorem split_code_rate_le_max (Q : CSSCode F mX mZ ι) (h : Finset ι)
    (hne : h.Nonempty) (hnu : h ≠ Finset.univ) (hs : CSSCodeSplitsOn Q h) :
    codeRate Q =
      (((restrictCSSCode Q h hs).logicalDim + (restrictCSSCode Q hᶜ hs.compl).logicalDim : ℕ) : ℝ) /
      (((Fintype.card {i : ι // i ∈ h} + Fintype.card {i : ι // i ∈ hᶜ} : ℕ)) : ℝ) ∧
    codeRate Q ≤ max (codeRate (restrictCSSCode Q h hs))
      (codeRate (restrictCSSCode Q hᶜ hs.compl)) := by
  have hcard : Fintype.card {i : ι // i ∈ h} + Fintype.card {i : ι // i ∈ hᶜ} = Fintype.card ι := by
    simp only [Fintype.card_coe]
    exact Finset.card_add_card_compl h
  have hdim := logicalDim_split Q h hs
  have heq : codeRate Q =
      (((restrictCSSCode Q h hs).logicalDim + (restrictCSSCode Q hᶜ hs.compl).logicalDim : ℕ) : ℝ) /
      (((Fintype.card {i : ι // i ∈ h} + Fintype.card {i : ι // i ∈ hᶜ} : ℕ)) : ℝ) := by
    rw [codeRate_eq_div, hdim, hcard]
  refine ⟨heq, ?_⟩
  have hn1 : (0 : ℝ) < (Fintype.card {i : ι // i ∈ h} : ℝ) := by
    rw [Fintype.card_coe]; exact Nat.cast_pos.mpr hne.card_pos
  have hcne : hᶜ.Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty] at hc
    apply hnu
    ext i
    simp only [Finset.mem_univ, iff_true]
    by_contra hi
    have hmem : i ∈ hᶜ := Finset.mem_compl.mpr hi
    rw [hc] at hmem
    exact Finset.notMem_empty i hmem
  have hn2 : (0 : ℝ) < (Fintype.card {i : ι // i ∈ hᶜ} : ℝ) := by
    rw [Fintype.card_coe]; exact Nat.cast_pos.mpr hcne.card_pos
  let M := max (codeRate (restrictCSSCode Q h hs)) (codeRate (restrictCSSCode Q hᶜ hs.compl))
  have h1 : ((restrictCSSCode Q h hs).logicalDim : ℝ) ≤
      M * (Fintype.card {i : ι // i ∈ h} : ℝ) := by
    have hle : codeRate (restrictCSSCode Q h hs) ≤ M := le_max_left _ _
    rw [codeRate_eq_div, div_le_iff₀ hn1] at hle; exact hle
  have h2 : ((restrictCSSCode Q hᶜ hs.compl).logicalDim : ℝ) ≤
      M * (Fintype.card {i : ι // i ∈ hᶜ} : ℝ) := by
    have hle : codeRate (restrictCSSCode Q hᶜ hs.compl) ≤ M := le_max_right _ _
    rw [codeRate_eq_div, div_le_iff₀ hn2] at hle; exact hle
  rw [heq, Nat.cast_add, Nat.cast_add, div_le_iff₀ (by linarith : (0 : ℝ) < _)]
  linarith

/-- Any split component `Q₁` with `k₁ > 0` has distance at least `Q.minDistance`. -/
theorem minDistance_le_restrictCSSCode [DecidableEq F] (Q : CSSCode F mX mZ ι) (h : Finset ι)
    (hs : CSSCodeSplitsOn Q h) (hk : 0 < (restrictCSSCode Q h hs).logicalDim) :
    Q.minDistance ≤ (restrictCSSCode Q h hs).minDistance := by
  obtain ⟨v, hv_mem, hv_norm⟩ := (restrictCSSCode Q h hs).exists_hammingNorm_eq_minDistance hk
  rw [← hv_norm, ← hammingNorm_extendByZero h v]
  apply Q.minDistance_le
  rcases hv_mem with ⟨hvZ, hvX⟩ | ⟨hvX, hvZ⟩
  · left
    exact ⟨(mem_restrictCSSCode_zCode_iff Q h hs v).mp hvZ,
      fun hmem ↦ hvX ((mem_restrictCSSCode_xStabilizer_iff Q h hs v).mpr hmem)⟩
  · right
    exact ⟨(mem_restrictCSSCode_xCode_iff Q h hs v).mp hvX,
      fun hmem ↦ hvZ ((mem_restrictCSSCode_zStabilizer_iff Q h hs v).mpr hmem)⟩

/-- **Proposition `prop:split-code-params`, bullet 2** (`main.tex:448-457`):
If `Q` splits into `Q₁` and `Q₂` with positive logical dimensions `k₁, k₂ > 0`, then
`d = min d₁ d₂`. -/
theorem split_code_minDistance_eq_min [DecidableEq F] (Q : CSSCode F mX mZ ι) (h : Finset ι)
    (hs : CSSCodeSplitsOn Q h)
    (hk₁ : 0 < (restrictCSSCode Q h hs).logicalDim)
    (hk₂ : 0 < (restrictCSSCode Q hᶜ hs.compl).logicalDim) :
    Q.minDistance =
      min (restrictCSSCode Q h hs).minDistance (restrictCSSCode Q hᶜ hs.compl).minDistance := by
  apply le_antisymm
  · exact le_min (minDistance_le_restrictCSSCode Q h hs hk₁)
      (minDistance_le_restrictCSSCode Q hᶜ hs.compl hk₂)
  · have hk : 0 < Q.logicalDim := by rw [logicalDim_split Q h hs]; omega
    obtain ⟨v, hv_mem, hv_norm⟩ := Q.exists_hammingNorm_eq_minDistance hk
    rw [← hv_norm]
    let v₁ : {i : ι // i ∈ h} → F := fun j ↦ v j.1
    let v₂ : {i : ι // i ∈ hᶜ} → F := fun j ↦ v j.1
    have hv_eq : v = extendByZero h v₁ + extendByZero hᶜ v₂ := by
      ext i
      by_cases hi : i ∈ h
      · have hni : i ∉ hᶜ := by simpa using hi
        simp [v₁, hi, hni]
      · have hci : i ∈ hᶜ := by simpa using hi
        simp [v₂, hi, hci]
    have hv₁_res : extendByZero h v₁ = restrictVec h v := by
      ext i; by_cases hi : i ∈ h <;> simp [v₁, hi]
    have hv₂_res : extendByZero hᶜ v₂ = restrictVec hᶜ v := by
      ext i; by_cases hi : i ∈ hᶜ <;> simp [v₂, hi]
    have hnorm_le₁ : hammingNorm v₁ ≤ hammingNorm v := by
      rw [← hammingNorm_extendByZero h v₁, hv₁_res]
      refine Finset.card_le_card fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, restrictVec_apply] at hi ⊢
      by_cases hmem : i ∈ h
      · simpa [hmem] using hi
      · simp [hmem] at hi
    have hnorm_le₂ : hammingNorm v₂ ≤ hammingNorm v := by
      rw [← hammingNorm_extendByZero hᶜ v₂, hv₂_res]
      refine Finset.card_le_card fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, restrictVec_apply] at hi ⊢
      by_cases hmem : i ∈ hᶜ
      · simpa [hmem] using hi
      · simp [hmem] at hi
    rcases hv_mem with ⟨hvZ, hvX⟩ | ⟨hvX, hvZ⟩
    · have hv₁Z : v₁ ∈ (restrictCSSCode Q h hs).zCode := by
        rw [mem_restrictCSSCode_zCode_iff, hv₁_res]; exact hs.zCode v hvZ
      have hv₂Z : v₂ ∈ (restrictCSSCode Q hᶜ hs.compl).zCode := by
        rw [mem_restrictCSSCode_zCode_iff, hv₂_res]; exact hs.compl.zCode v hvZ
      by_cases h1 : v₁ ∈ (restrictCSSCode Q h hs).xStabilizer
      · have h2 : v₂ ∉ (restrictCSSCode Q hᶜ hs.compl).xStabilizer := by
          intro h2
          rw [mem_restrictCSSCode_xStabilizer_iff] at h1 h2
          exact hvX (by rw [hv_eq]; exact Q.xStabilizer.add_mem h1 h2)
        exact le_trans (min_le_right _ _)
          (((restrictCSSCode Q hᶜ hs.compl).minDistance_le (Or.inl ⟨hv₂Z, h2⟩)).trans hnorm_le₂)
      · exact le_trans (min_le_left _ _)
          (((restrictCSSCode Q h hs).minDistance_le (Or.inl ⟨hv₁Z, h1⟩)).trans hnorm_le₁)
    · have hv₁X : v₁ ∈ (restrictCSSCode Q h hs).xCode := by
        rw [mem_restrictCSSCode_xCode_iff, hv₁_res]; exact hs.xCode v hvX
      have hv₂X : v₂ ∈ (restrictCSSCode Q hᶜ hs.compl).xCode := by
        rw [mem_restrictCSSCode_xCode_iff, hv₂_res]; exact hs.compl.xCode v hvX
      by_cases h1 : v₁ ∈ (restrictCSSCode Q h hs).zStabilizer
      · have h2 : v₂ ∉ (restrictCSSCode Q hᶜ hs.compl).zStabilizer := by
          intro h2
          rw [mem_restrictCSSCode_zStabilizer_iff] at h1 h2
          exact hvZ (by rw [hv_eq]; exact Q.zStabilizer.add_mem h1 h2)
        exact le_trans (min_le_right _ _)
          (((restrictCSSCode Q hᶜ hs.compl).minDistance_le (Or.inr ⟨hv₂X, h2⟩)).trans hnorm_le₂)
      · exact le_trans (min_le_left _ _)
          (((restrictCSSCode Q h hs).minDistance_le (Or.inr ⟨hv₁X, h1⟩)).trans hnorm_le₁)

end SplitParams

/-! ### 3. Worked example from Section 3 (`main.tex:350-427`) -/

section Section3Example

/-- Matrix `A` from the Section 3 splitting example (`main.tex:359-364`). -/
def exampleSplitA : Matrix (Fin 4) (Fin 7) (ZMod 2) :=
  !![1, 1, 0, 0, 0, 0, 0;
     0, 0, 1, 1, 0, 0, 0;
     0, 0, 0, 1, 1, 0, 0;
     0, 0, 0, 0, 0, 1, 1]

/-- Matrix `B` from the Section 3 splitting example (`main.tex:367-372`). -/
def exampleSplitB : Matrix (Fin 4) (Fin 7) (ZMod 2) :=
  !![1, 1, 0, 0, 0, 0, 0;
     0, 0, 1, 1, 0, 0, 0;
     0, 0, 0, 0, 1, 1, 0;
     0, 0, 0, 0, 0, 1, 1]

/-- Note on the Section 3 illustrative matrices (`main.tex:359-372`): the published pair `(A, B)`
does not satisfy CSS orthogonality `A * Bᵀ = 0` (row 2 of `A` and row 1 of `B` have inner product
`1` mod `2`), though both row spaces exhibit the exact classical and common splits shown in the
example. -/
theorem exampleSplit_not_comm : exampleSplitA * exampleSplitBᵀ ≠ 0 := by
  intro h
  have h21 : (exampleSplitA * exampleSplitBᵀ) 2 1 = 0 := congrFun (congrFun h 2) 1
  revert h21; decide

/-- `A` splits on `{0, 1}`, `{2, 3, 4}`, and `{5, 6}` (red boxes in `main.tex:375-377`). -/
theorem exampleSplitA_splits :
    LinearCodeSplitsOn exampleSplitA.generatedBy ({0, 1} : Finset (Fin 7)) ∧
    LinearCodeSplitsOn exampleSplitA.generatedBy ({2, 3, 4} : Finset (Fin 7)) ∧
    LinearCodeSplitsOn exampleSplitA.generatedBy ({5, 6} : Finset (Fin 7)) := by
  refine ⟨generatedBy_splits_of_rows _ _ ?_, generatedBy_splits_of_rows _ _ ?_,
    generatedBy_splits_of_rows _ _ ?_⟩
  · intro r; fin_cases r
    · left; ext j; fin_cases j <;> decide
    · right; ext j; fin_cases j <;> decide
    · right; ext j; fin_cases j <;> decide
    · right; ext j; fin_cases j <;> decide
  · intro r; fin_cases r
    · right; ext j; fin_cases j <;> decide
    · left; ext j; fin_cases j <;> decide
    · left; ext j; fin_cases j <;> decide
    · right; ext j; fin_cases j <;> decide
  · intro r; fin_cases r
    · right; ext j; fin_cases j <;> decide
    · right; ext j; fin_cases j <;> decide
    · right; ext j; fin_cases j <;> decide
    · left; ext j; fin_cases j <;> decide

/-- `B` splits on `{0, 1}`, `{2, 3}`, and `{4, 5, 6}` (red boxes in `main.tex:380-382`). -/
theorem exampleSplitB_splits :
    LinearCodeSplitsOn exampleSplitB.generatedBy ({0, 1} : Finset (Fin 7)) ∧
    LinearCodeSplitsOn exampleSplitB.generatedBy ({2, 3} : Finset (Fin 7)) ∧
    LinearCodeSplitsOn exampleSplitB.generatedBy ({4, 5, 6} : Finset (Fin 7)) := by
  refine ⟨generatedBy_splits_of_rows _ _ ?_, generatedBy_splits_of_rows _ _ ?_,
    generatedBy_splits_of_rows _ _ ?_⟩
  · intro r; fin_cases r
    · left; ext j; fin_cases j <;> decide
    · right; ext j; fin_cases j <;> decide
    · right; ext j; fin_cases j <;> decide
    · right; ext j; fin_cases j <;> decide
  · intro r; fin_cases r
    · right; ext j; fin_cases j <;> decide
    · left; ext j; fin_cases j <;> decide
    · right; ext j; fin_cases j <;> decide
    · right; ext j; fin_cases j <;> decide
  · intro r; fin_cases r
    · right; ext j; fin_cases j <;> decide
    · right; ext j; fin_cases j <;> decide
    · left; ext j; fin_cases j <;> decide
    · left; ext j; fin_cases j <;> decide

/-- Both row spaces `A` and `B` share the common green-box split `{0, 1}` and `{2, 3, 4, 5, 6}`
(`main.tex:419-424`). -/
theorem exampleSplit_common :
    LinearCodeSplitsOn exampleSplitA.generatedBy ({0, 1} : Finset (Fin 7)) ∧
    LinearCodeSplitsOn exampleSplitB.generatedBy ({0, 1} : Finset (Fin 7)) ∧
    LinearCodeSplitsOn exampleSplitA.generatedBy ({2, 3, 4, 5, 6} : Finset (Fin 7)) ∧
    LinearCodeSplitsOn exampleSplitB.generatedBy ({2, 3, 4, 5, 6} : Finset (Fin 7)) := by
  have hc : ({0, 1} : Finset (Fin 7))ᶜ = ({2, 3, 4, 5, 6} : Finset (Fin 7)) := by decide
  refine ⟨exampleSplitA_splits.1, exampleSplitB_splits.1, ?_, ?_⟩
  · rw [← hc]; exact exampleSplitA_splits.1.compl
  · rw [← hc]; exact exampleSplitB_splits.1.compl

end Section3Example

end Papers.arxiv_2502_13889
