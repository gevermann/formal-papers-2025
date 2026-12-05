module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zach Hunter, Matthew Kwan, Lisa Sauermann,
   "Exponential anticoncentration of the permanent", arXiv:2509.22577,
   https://arxiv.org/abs/2509.22577. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.AntiConcentration.LeastCommonDenom
public import Mathlib.LinearAlgebra.Matrix.Permanent

import PaperLib.Algebra.Semiring.SupertropicalMatrix
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Random Matrix Ensemble, Minor Expansion, and `f_p(n)`

Formalizes the hybrid fixed/random matrix ensemble `concatMat`, column-complement minors
`minorMat` (`A[-S]`) and `minorMat_colSubset`, the permanent minor expansion
(`fact:minor-expansion`), the extremal concentration function `permMaxConc` (`def:A`) with its
trailing-nonzero-permanent reduction, and the limiting constant `tau` (`eq:def:tau-p`) from
`arXiv:2509.22577`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_22577

/-! ### 1. Row Concatenation and Submatrix Indexing on `Fin (n + T)` -/

section ConcatMat

/-- Concatenate a `T × (n + T)` fixed matrix `Afix` above an `n × (n + T)` random matrix `Arand`
to form an `(n + T) × (n + T)` square matrix. -/
def concatMat {n T : ℕ} (Afix : Matrix (Fin T) (Fin (n + T)) ℝ)
    (Arand : Matrix (Fin n) (Fin (n + T)) ℝ) : Matrix (Fin (n + T)) (Fin (n + T)) ℝ :=
  Matrix.of fun i j ↦
    if h : i.1 < T then Afix ⟨i.1, h⟩ j else Arand ⟨i.1 - T, by omega⟩ j

/-- Definitional unfolding of `concatMat`. -/
theorem concatMat_def {n T : ℕ} (Afix : Matrix (Fin T) (Fin (n + T)) ℝ)
    (Arand : Matrix (Fin n) (Fin (n + T)) ℝ) :
    concatMat Afix Arand = Matrix.of fun i j ↦
      if h : i.1 < T then Afix ⟨i.1, h⟩ j else Arand ⟨i.1 - T, by omega⟩ j := by rfl

/-- Indexing `concatMat Afix Arand` in the first `T` rows returns `Afix`. -/
@[simp]
theorem concatMat_fixRow {n T : ℕ} (Afix : Matrix (Fin T) (Fin (n + T)) ℝ)
    (Arand : Matrix (Fin n) (Fin (n + T)) ℝ) (i : Fin T) (j : Fin (n + T)) :
    concatMat Afix Arand (Fin.castLE (Nat.le_add_left T n) i) j = Afix i j := by
  simp [concatMat, i.isLt]

/-- Indexing `concatMat Afix Arand` in the last `n` rows returns `Arand`. -/
@[simp]
theorem concatMat_randRow {n T : ℕ} (Afix : Matrix (Fin T) (Fin (n + T)) ℝ)
    (Arand : Matrix (Fin n) (Fin (n + T)) ℝ) (i : Fin n) (j : Fin (n + T)) :
    concatMat Afix Arand ⟨T + i.1, by omega⟩ j = Arand i j := by
  have hnot : ¬ T + i.1 < T := by omega
  simp [concatMat, hnot]

/-- Column reindexing commutes with row concatenation. -/
theorem concatMat_submatrix_id {n T : ℕ} (Afix : Matrix (Fin T) (Fin (n + T)) ℝ)
    (Arand : Matrix (Fin n) (Fin (n + T)) ℝ) (f : Fin (n + T) → Fin (n + T)) :
    concatMat (Afix.submatrix id f) (Arand.submatrix id f) =
      (concatMat Afix Arand).submatrix id f := by
  ext i j; by_cases h : i.1 < T <;> simp [concatMat, h]

/-- Updating a row of `Arand` updates the shifted row of `concatMat Afix Arand`. -/
theorem concatMat_updateRow_rand {n T : ℕ} (Afix : Matrix (Fin T) (Fin (n + T)) ℝ)
    (Arand : Matrix (Fin n) (Fin (n + T)) ℝ) (i : Fin n) (v : Fin (n + T) → ℝ) :
    concatMat Afix (Arand.updateRow i v) =
      (concatMat Afix Arand).updateRow ⟨T + i.1, by omega⟩ v := by
  ext r c
  by_cases hr : r.1 < T
  · have hne : r ≠ ⟨T + i.1, by omega⟩ := fun h ↦ by
      have : r.1 = T + i.1 := congr_arg Fin.val h; omega
    simp [concatMat, hr, Matrix.updateRow_ne hne]
  · by_cases hri : r.1 = T + i.1
    · have hreq : r = ⟨T + i.1, by omega⟩ := Fin.ext hri
      simp [concatMat, hreq, Matrix.updateRow_self]
    · have hne : r ≠ ⟨T + i.1, by omega⟩ := fun h ↦ hri (congr_arg Fin.val h)
      have hne' : (⟨r.1 - T, by omega⟩ : Fin n) ≠ i := fun h ↦
        hri (by have h' : r.1 - T = i.1 := congr_arg Fin.val h; omega)
      simp [concatMat, hr, Matrix.updateRow_ne hne, Matrix.updateRow_ne hne']

/-- The permanent of `concatMat Afix (Matrix.of Arand)` is continuous in `Arand`. -/
theorem continuous_concatMat_permanent {n T : ℕ} (Afix : Matrix (Fin T) (Fin (n + T)) ℝ) :
    Continuous (fun Arand : Fin n → Fin (n + T) → ℝ ↦
      (concatMat Afix (Matrix.of Arand)).permanent) := by
  have hentry (i j : Fin (n + T)) :
      Continuous (fun Arand : Fin n → Fin (n + T) → ℝ ↦
        concatMat Afix (Matrix.of Arand) i j) := by
    simp only [concatMat, Matrix.of_apply]; split_ifs
    · exact continuous_const
    · exact (continuous_apply j).comp (continuous_apply (⟨i.1 - T, by omega⟩ : Fin n))
  simp only [Matrix.permanent]
  refine continuous_finsetSum _ fun σ _ ↦ continuous_finsetProd _ fun i _ ↦ hentry (σ i) i

/-- The permanent of `concatMat Afix (Matrix.of Arand)` is measurable in `Arand`. -/
theorem measurable_concatMat_permanent {n T : ℕ} (Afix : Matrix (Fin T) (Fin (n + T)) ℝ) :
    Measurable (fun Arand : Fin n → Fin (n + T) → ℝ ↦
      (concatMat Afix (Matrix.of Arand)).permanent) :=
  (continuous_concatMat_permanent Afix).measurable

/-- Measurability of `(concatMat Afix (Arand ω)).permanent` from entrywise measurability. -/
theorem measurable_concatMat_permanent_comp {n T : ℕ}
    (Afix : Matrix (Fin T) (Fin (n + T)) ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {Arand : Ω → Matrix (Fin n) (Fin (n + T)) ℝ}
    (hmeas : ∀ i j, Measurable (fun ω ↦ Arand ω i j)) :
    Measurable (fun ω ↦ (concatMat Afix (Arand ω)).permanent) :=
  (measurable_concatMat_permanent Afix).comp
    (Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ hmeas i j)

/-- `Afix` contains at least one `T × T` submatrix with nonzero permanent. -/
def hasNonzeroPermSubmatrix {n T : ℕ} (Afix : Matrix (Fin T) (Fin (n + T)) ℝ) : Prop :=
  ∃ cols : Fin T ↪ Fin (n + T), (Afix.submatrix id cols).permanent ≠ 0

/-- Definitional equality for `hasNonzeroPermSubmatrix`. -/
theorem hasNonzeroPermSubmatrix_def {n T : ℕ} (Afix : Matrix (Fin T) (Fin (n + T)) ℝ) :
    hasNonzeroPermSubmatrix Afix =
      ∃ cols : Fin T ↪ Fin (n + T), (Afix.submatrix id cols).permanent ≠ 0 := by rfl

/-- Characterization of `hasNonzeroPermSubmatrix`. -/
theorem hasNonzeroPermSubmatrix_iff {n T : ℕ} (Afix : Matrix (Fin T) (Fin (n + T)) ℝ) :
    hasNonzeroPermSubmatrix Afix ↔
      ∃ cols : Fin T ↪ Fin (n + T), (Afix.submatrix id cols).permanent ≠ 0 := by rfl

/-- The trailing `T` columns (`n .. n + T - 1`) of `Afix` induce a `T × T` submatrix with nonzero
permanent. -/
def hasTrailingNonzeroPerm {n T : ℕ} (Afix : Matrix (Fin T) (Fin (n + T)) ℝ) : Prop :=
  (Afix.submatrix id (Fin.natAdd n : Fin T → Fin (n + T))).permanent ≠ 0

/-- Definitional equality for `hasTrailingNonzeroPerm`. -/
theorem hasTrailingNonzeroPerm_def {n T : ℕ} (Afix : Matrix (Fin T) (Fin (n + T)) ℝ) :
    hasTrailingNonzeroPerm Afix =
      ((Afix.submatrix id (Fin.natAdd n : Fin T → Fin (n + T))).permanent ≠ 0) := by rfl

/-- Characterization of `hasTrailingNonzeroPerm`. -/
theorem hasTrailingNonzeroPerm_iff {n T : ℕ} (Afix : Matrix (Fin T) (Fin (n + T)) ℝ) :
    hasTrailingNonzeroPerm Afix ↔
      (Afix.submatrix id (Fin.natAdd n : Fin T → Fin (n + T))).permanent ≠ 0 := by rfl

/-- Trailing nonzero permanent implies existence of a `T × T` submatrix with nonzero permanent. -/
theorem hasTrailingNonzeroPerm.hasNonzeroPermSubmatrix {n T : ℕ}
    {Afix : Matrix (Fin T) (Fin (n + T)) ℝ} (h : hasTrailingNonzeroPerm Afix) :
    hasNonzeroPermSubmatrix Afix := ⟨Fin.natAddEmb n, h⟩

/-- WLOG column permutation: if `Afix` has some `T × T` submatrix with nonzero permanent, a column
permutation `σ` moves those `T` columns to the trailing `T` positions while preserving the
permanent of `concatMat Afix Arand` for every `Arand`. -/
theorem exists_perm_trailing_nonzero {n T : ℕ}
    {Afix : Matrix (Fin T) (Fin (n + T)) ℝ} (h : hasNonzeroPermSubmatrix Afix) :
    ∃ σ : Equiv.Perm (Fin (n + T)),
      hasTrailingNonzeroPerm (Afix.submatrix id σ) ∧
      ∀ Arand : Matrix (Fin n) (Fin (n + T)) ℝ,
        (concatMat (Afix.submatrix id σ) (Arand.submatrix id σ)).permanent =
          (concatMat Afix Arand).permanent := by
  classical
  obtain ⟨cols, hcols⟩ := h
  let S : Finset (Fin (n + T)) := Finset.univ.map cols
  have hcompl_card : (Finset.univ \ S).card = n := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    simp [S]
  let rem : Fin n ↪o Fin (n + T) := (Finset.univ \ S).orderEmbOfFin hcompl_card
  let f : Fin (n + T) → Fin (n + T) := fun j ↦
    if hj : j.1 < n then rem ⟨j.1, hj⟩ else cols ⟨j.1 - n, by omega⟩
  have hne_rc (a : Fin n) (b : Fin T) : rem a ≠ cols b := fun heq ↦
    (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem _ _ a)).2
      (by rw [heq]; exact Finset.mem_map_of_mem cols (Finset.mem_univ b))
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ hj
    by_cases h₁ : j₁.1 < n <;> by_cases h₂ : j₂.1 < n <;>
      simp only [f, h₁, h₂, ↓reduceDIte] at hj
    · exact Fin.ext (Fin.mk.inj (rem.injective hj))
    · exact absurd hj (hne_rc _ _)
    · exact absurd hj.symm (hne_rc _ _)
    · have hj' : (⟨j₁.1 - n, by omega⟩ : Fin T) = ⟨j₂.1 - n, by omega⟩ := cols.injective hj
      exact Fin.ext (by have : j₁.1 - n = j₂.1 - n := Fin.mk.inj hj'; omega)
  let σ : Equiv.Perm (Fin (n + T)) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  refine ⟨σ, ?_, fun Arand ↦ ?_⟩
  · rw [hasTrailingNonzeroPerm_iff]
    have hsub : (Afix.submatrix id σ).submatrix id (Fin.natAdd n) = Afix.submatrix id cols := by
      ext r c
      have hσ : σ (Fin.natAdd n c) = cols c := by change f (Fin.natAdd n c) = cols c; simp [f]
      simp [Matrix.submatrix_apply, hσ]
    rwa [hsub]
  · rw [concatMat_submatrix_id]; exact Matrix.permanent_permute_rows σ (concatMat Afix Arand)

end ConcatMat

/-! ### 2. Minor Matrix `A[-S]` and Laplace Expansion -/

section MinorMat

private lemma permanent_submatrix_equiv {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommSemiring R] (M : Matrix β β R) (e : α ≃ β) :
    (M.submatrix e e).permanent = M.permanent := by
  simp only [Matrix.permanent]
  refine Finset.sum_bijective (fun σ : Equiv.Perm α ↦ e.symm.trans (σ.trans e))
    ⟨fun σ₁ σ₂ h ↦ ?_, fun τ ↦ ⟨e.trans (τ.trans e.symm), ?_⟩⟩ (fun _ ↦ by simp)
    fun σ _ ↦ Fintype.prod_equiv e _ _ fun a ↦ by simp
  · ext a; have := Equiv.congr_fun h (e a); simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      at this; exact e.injective this
  · ext b; simp only [Equiv.trans_apply, Equiv.apply_symm_apply]

/-- The `(n + T - S.card) × (n + T - S.card)` submatrix `A[-S]` using the first `n + T - S.card`
rows of `A` and the ordered complement of `S` in the columns. -/
def minorMat {n T : ℕ} (A : Matrix (Fin (n + T)) (Fin (n + T)) ℝ)
    (S : Finset (Fin (n + T))) :
    Matrix (Fin (n + T - S.card)) (Fin (n + T - S.card)) ℝ :=
  A.submatrix (Fin.castLE (Nat.sub_le _ _))
    ((Finset.univ \ S).orderEmbOfFin
      (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]))

/-- Definitional unfolding of `minorMat`. -/
theorem minorMat_def {n T : ℕ} (A : Matrix (Fin (n + T)) (Fin (n + T)) ℝ)
    (S : Finset (Fin (n + T))) :
    minorMat A S = A.submatrix (Fin.castLE (Nat.sub_le _ _))
      ((Finset.univ \ S).orderEmbOfFin
        (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin])) := by rfl

/-- Entrywise evaluation of `minorMat`. -/
@[simp]
theorem minorMat_apply {n T : ℕ} (A : Matrix (Fin (n + T)) (Fin (n + T)) ℝ)
    (S : Finset (Fin (n + T))) (i j : Fin (n + T - S.card)) :
    minorMat A S i j = A (Fin.castLE (Nat.sub_le _ _) i)
      ((Finset.univ \ S).orderEmbOfFin
        (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin]) j) := by rfl

/-- Deleting no columns leaves the permanent unchanged. -/
theorem minorMat_empty_permanent {n T : ℕ} (A : Matrix (Fin (n + T)) (Fin (n + T)) ℝ) :
    (minorMat A ∅).permanent = A.permanent := by
  have heq : n + T - (∅ : Finset (Fin (n + T))).card = n + T := by simp
  let e : Fin (n + T - (∅ : Finset (Fin (n + T))).card) ≃ Fin (n + T) :=
    (Fin.castOrderIso heq).toEquiv
  have hcard : (Finset.univ \ (∅ : Finset (Fin (n + T)))).card =
      n + T - (∅ : Finset (Fin (n + T))).card := by simp
  have hcol :
      ((Finset.univ \ (∅ : Finset (Fin (n + T)))).orderEmbOfFin hcard :
        Fin (n + T - (∅ : Finset (Fin (n + T))).card) → Fin (n + T)) = e :=
    (Finset.orderEmbOfFin_unique hcard (fun _ ↦ by simp) (Fin.castOrderIso heq).strictMono).symm
  have hmat : minorMat A ∅ = A.submatrix e e := by
    ext i j; rw [minorMat_apply, congr_fun hcol j]; rfl
  rw [hmat]; exact permanent_submatrix_equiv A e

/-- `minorMat A S` depends only on the first `n + T - S.card` rows of `A`. -/
theorem minorMat_eq_of_rows_lt {n T : ℕ} {A B : Matrix (Fin (n + T)) (Fin (n + T)) ℝ}
    {S : Finset (Fin (n + T))}
    (h : ∀ r c : Fin (n + T), r.1 < n + T - S.card → A r c = B r c) :
    minorMat A S = minorMat B S := by ext i j; exact h _ _ i.isLt

/-- Updating a row at index `≥ n + T - S.card` does not change `minorMat A S`. -/
theorem minorMat_updateRow_eq_of_ge {n T : ℕ} (A : Matrix (Fin (n + T)) (Fin (n + T)) ℝ)
    {S : Finset (Fin (n + T))} {r : Fin (n + T)} (hr : n + T - S.card ≤ r.1)
    (v : Fin (n + T) → ℝ) : minorMat (A.updateRow r v) S = minorMat A S :=
  minorMat_eq_of_rows_lt fun r' c hr' ↦
    congr_fun (Matrix.updateRow_ne (Fin.ne_of_val_ne (by omega))) c

/-- Deleting the first `n` columns from `concatMat Afix Arand` leaves the trailing `T × T`
submatrix of `Afix` (up to index cast). -/
theorem minorMat_leftCols_eq_Afix {n T : ℕ}
    (Afix : Matrix (Fin T) (Fin (n + T)) ℝ) (Arand : Matrix (Fin n) (Fin (n + T)) ℝ) :
    (minorMat (concatMat Afix Arand) (Finset.univ.image (Fin.castAddEmb T))).permanent =
      (Afix.submatrix id (Fin.natAdd n : Fin T → Fin (n + T))).permanent := by
  let S : Finset (Fin (n + T)) := Finset.univ.image (Fin.castAddEmb T)
  have hS_card : S.card = n := by dsimp only [S]; rw [← Finset.map_eq_image]; simp
  have heq : n + T - S.card = T := by omega
  let e : Fin (n + T - S.card) ≃ Fin T := (Fin.castOrderIso heq).toEquiv
  have hcol_fun : ((Finset.univ \ S).orderEmbOfFin
      (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]) : Fin (n + T - S.card) → Fin (n + T)) =
      fun i ↦ Fin.natAdd n (e i) := by
    symm; refine Finset.orderEmbOfFin_unique _ (fun i ↦ ?_) fun i j hij ↦ by
      change (Fin.natAdd n (e i)).1 < (Fin.natAdd n (e j)).1; simpa [e] using hij
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩
    rcases Finset.mem_image.mp hmem with ⟨r, _, hr⟩
    have hval : (Fin.castAddEmb T r).1 = (Fin.natAdd n (e i)).1 := congr_arg Fin.val hr
    simp only [Fin.castAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at hval; omega
  have hmat : minorMat (concatMat Afix Arand) S =
      (Afix.submatrix id (Fin.natAdd n : Fin T → Fin (n + T))).submatrix e e := by
    ext i j; rw [minorMat_apply, hcol_fun]
    have hrow : Fin.castLE (Nat.sub_le (n + T) S.card) i =
        Fin.castLE (Nat.le_add_left T n) (e i) := Fin.ext rfl
    rw [hrow, concatMat_fixRow]; rfl
  rw [show Finset.univ.image (Fin.castAddEmb T) = S from rfl, hmat]
  exact permanent_submatrix_equiv _ e

/-- Permanent minor expansion (`fact:minor-expansion`): for `S.card < n + T`, expanding
`(minorMat A S).permanent` along its last row `n + T - S.card - 1` expresses it as the weighted
sum over `i ∈ Finset.univ \ S` of
`A ⟨n + T - S.card - 1, _⟩ i * (minorMat A (insert i S)).permanent`. -/
theorem minor_expansion {n T : ℕ} (A : Matrix (Fin (n + T)) (Fin (n + T)) ℝ)
    {S : Finset (Fin (n + T))} (hS : S.card < n + T) :
    (minorMat A S).permanent = ∑ i ∈ Finset.univ \ S,
      A ⟨n + T - S.card - 1, by omega⟩ i * (minorMat A (insert i S)).permanent := by
  let m : ℕ := n + T - S.card - 1
  have heq : m + 1 = n + T - S.card := by omega
  let e : Fin (m + 1) ≃ Fin (n + T - S.card) := (Fin.castOrderIso heq).toEquiv
  let M₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := (minorMat A S).submatrix e e
  have hexp : M₁.permanent =
      ∑ j : Fin (m + 1), M₁ (Fin.last m) j * M₁.permAdj j (Fin.last m) := by
    rw [← Matrix.mul_permAdj_diag M₁ (Fin.last m), Matrix.mul_apply]
  rw [← permanent_submatrix_equiv (minorMat A S) e, hexp]
  let hScard : (Finset.univ \ S).card = n + T - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  let colS := (Finset.univ \ S).orderEmbOfFin hScard
  have hbij : Finset.univ \ S = Finset.univ.image (fun j : Fin (m + 1) ↦ colS (e j)) := by
    ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun hi ↦ ?_, fun ⟨j, hj⟩ ↦ hj ▸ Finset.orderEmbOfFin_mem _ _ _⟩
    have himg : i ∈ Finset.image colS Finset.univ := by
      rw [Finset.image_orderEmbOfFin_univ]; exact hi
    rcases Finset.mem_image.mp himg with ⟨k, _, rfl⟩; exact ⟨e.symm k, by simp⟩
  rw [hbij, Finset.sum_image (fun j₁ _ j₂ _ hj ↦ e.injective (colS.injective hj))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hrow : Fin.castLE (Nat.sub_le (n + T) S.card) (e (Fin.last m)) =
      ⟨n + T - S.card - 1, by omega⟩ := Fin.ext (by simp [e, m])
  have hentry : M₁ (Fin.last m) j = A ⟨n + T - S.card - 1, by omega⟩ (colS (e j)) := by
    simp [M₁, minorMat_apply, hrow, colS]
  rw [hentry, Matrix.permAdj_fin_succ_apply M₁ j (Fin.last m)]; congr 1
  let i : Fin (n + T) := colS (e j)
  have hi_not : i ∉ S := (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem _ _ _)).2
  have hcard_ins : (insert i S).card = S.card + 1 := Finset.card_insert_of_notMem hi_not
  have heq' : m = n + T - (insert i S).card := by omega
  let e' : Fin m ≃ Fin (n + T - (insert i S).card) := (Fin.castOrderIso heq').toEquiv
  have hins_card : (Finset.univ \ insert i S).card = n + T - (insert i S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hcol_ins : (fun r : Fin m ↦ colS (e (j.succAbove r))) =
      fun r : Fin m ↦ (Finset.univ \ insert i S).orderEmbOfFin hins_card (e' r) := by
    have h1 : (fun r : Fin (n + T - (insert i S).card) ↦ colS (e (j.succAbove (e'.symm r)))) =
        (Finset.univ \ insert i S).orderEmbOfFin hins_card := by
      refine Finset.orderEmbOfFin_unique _ (fun r ↦ ?_) fun r₁ r₂ hr₁₂ ↦
        colS.strictMono ((Fin.castOrderIso heq).strictMono ((Fin.strictMono_succAbove j)
          ((Fin.castOrderIso heq').symm.strictMono hr₁₂)))
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hr ↦ ?_⟩
      rcases Finset.mem_insert.mp hr with hr_eq | hr_S
      · exact j.succAbove_ne (e'.symm r) (e.injective (colS.injective hr_eq))
      · exact (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem _ _ _)).2 hr_S
    funext r; simpa using congr_fun h1 (e' r)
  have hsub : M₁.submatrix (Fin.last m).succAbove j.succAbove =
      (minorMat A (insert i S)).submatrix e' e' := by
    ext r c
    have hrow_r : Fin.castLE (Nat.sub_le (n + T) S.card) (e ((Fin.last m).succAbove r)) =
        Fin.castLE (Nat.sub_le (n + T) (insert i S).card) (e' r) :=
      Fin.ext (by simp [Fin.succAbove_last, e, e'])
    simp only [Matrix.submatrix_apply, M₁, minorMat_apply]; rw [hrow_r]
    exact congr_arg (A _) (congr_fun hcol_ins c)
  rw [hsub, permanent_submatrix_equiv]

/-- Specialization of `minorMat` to subsets `J : Finset (Fin n)` of the first `n` columns. -/
def minorMat_colSubset {n T : ℕ} (A : Matrix (Fin (n + T)) (Fin (n + T)) ℝ) (J : Finset (Fin n)) :
    Matrix (Fin (n + T - (J.map (Fin.castAddEmb T)).card))
      (Fin (n + T - (J.map (Fin.castAddEmb T)).card)) ℝ :=
  minorMat A (J.map (Fin.castAddEmb T))

/-- Definitional unfolding of `minorMat_colSubset`. -/
theorem minorMat_colSubset_def {n T : ℕ} (A : Matrix (Fin (n + T)) (Fin (n + T)) ℝ)
    (J : Finset (Fin n)) :
    minorMat_colSubset A J = minorMat A (J.map (Fin.castAddEmb T)) := by rfl

/-- `minorMat_colSubset A ∅` has the same permanent as `A`. -/
theorem minorMat_colSubset_empty_permanent {n T : ℕ}
    (A : Matrix (Fin (n + T)) (Fin (n + T)) ℝ) :
    (minorMat_colSubset A ∅).permanent = A.permanent := by
  rw [minorMat_colSubset_def, Finset.map_empty, minorMat_empty_permanent]

/-- `minorMat_colSubset (concatMat Afix Arand) Finset.univ` has permanent equal to that of the
trailing `T × T` submatrix of `Afix`. -/
theorem minorMat_colSubset_univ_permanent {n T : ℕ}
    (Afix : Matrix (Fin T) (Fin (n + T)) ℝ) (Arand : Matrix (Fin n) (Fin (n + T)) ℝ) :
    (minorMat_colSubset (concatMat Afix Arand) Finset.univ).permanent =
      (Afix.submatrix id (Fin.natAdd n : Fin T → Fin (n + T))).permanent := by
  rw [minorMat_colSubset_def, Finset.map_eq_image]; exact minorMat_leftCols_eq_Afix Afix Arand

/-- Minor expansion for `minorMat_colSubset A J` when `J.card < n`, expanding along row
`T + (n - J.card - 1)`. -/
theorem minorMat_colSubset_expansion {n T : ℕ} (A : Matrix (Fin (n + T)) (Fin (n + T)) ℝ)
    {J : Finset (Fin n)} (hJ : J.card < n) :
    (minorMat_colSubset A J).permanent = ∑ i ∈ Finset.univ \ (J.map (Fin.castAddEmb T)),
      A ⟨T + (n - J.card - 1), by omega⟩ i *
        (minorMat A (insert i (J.map (Fin.castAddEmb T)))).permanent := by
  have hS : (J.map (Fin.castAddEmb T)).card < n + T := by rw [Finset.card_map]; omega
  rw [minorMat_colSubset_def, minor_expansion A hS]
  have hidx : (⟨n + T - (J.map (Fin.castAddEmb T)).card - 1, by omega⟩ : Fin (n + T)) =
      ⟨T + (n - J.card - 1), by omega⟩ := Fin.ext (by simp [Finset.card_map]; omega)
  simp_rw [hidx]

/-- Splitting `minorMat_colSubset` expansion into remaining random columns `Finset.univ \ J`
and trailing `T` fixed columns `Fin.natAdd n`. -/
theorem minorMat_colSubset_expansion_split {n T : ℕ}
    (A : Matrix (Fin (n + T)) (Fin (n + T)) ℝ) {J : Finset (Fin n)} (hJ : J.card < n) :
    (minorMat_colSubset A J).permanent =
      (∑ r ∈ Finset.univ \ J, A ⟨T + (n - J.card - 1), by omega⟩ (Fin.castAddEmb T r) *
        (minorMat_colSubset A (insert r J)).permanent) +
      (∑ k : Fin T, A ⟨T + (n - J.card - 1), by omega⟩ (Fin.natAdd n k) *
        (minorMat A (insert (Fin.natAdd n k) (J.map (Fin.castAddEmb T)))).permanent) := by
  classical
  rw [minorMat_colSubset_expansion A hJ]
  let S := Finset.univ \ J.map (Fin.castAddEmb T)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun i : Fin (n + T) ↦ i.1 < n)]
  congr 1
  · symm
    refine Finset.sum_bij (fun (r : Fin n) _ ↦ Fin.castAddEmb T r) ?_
      (fun _ _ _ _ h ↦ (Fin.castAddEmb T).injective h) ?_
      (fun r _ ↦ by rw [minorMat_colSubset_def, Finset.map_insert])
    · intro r hr
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm ↦ ?_⟩, r.isLt⟩
      rcases Finset.mem_map.mp hm with ⟨r', hr', heq⟩
      exact (Finset.mem_sdiff.mp hr).2 ((Fin.castAddEmb T).injective heq ▸ hr')
    · intro i hi; rcases Finset.mem_filter.mp hi with ⟨hiS, hilt⟩
      refine ⟨⟨i.1, hilt⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hr ↦ ?_⟩, Fin.ext rfl⟩
      exact (Finset.mem_sdiff.mp hiS).2 (Finset.mem_map.mpr ⟨⟨i.1, hilt⟩, hr, Fin.ext rfl⟩)
  · refine Finset.sum_bij' (fun (i : Fin (n + T)) hi ↦ ⟨i.1 - n, by
        have := (Finset.mem_filter.mp hi).2; omega⟩)
      (fun (k : Fin T) _ ↦ Fin.natAdd n k) (fun _ _ ↦ Finset.mem_univ _) ?_
      (fun i hi ↦ by have := (Finset.mem_filter.mp hi).2; exact Fin.ext (by dsimp; omega))
      (fun _ _ ↦ Fin.ext (by simp)) fun i hi ↦ by
        have := (Finset.mem_filter.mp hi).2
        rw [show (Fin.natAdd n ⟨i.1 - n, by omega⟩ : Fin (n + T)) = i from
          Fin.ext (by dsimp; omega)]
    intro k _
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm ↦ ?_⟩, by simp⟩
    rcases Finset.mem_map.mp hm with ⟨r, _, hr⟩
    have hval : (Fin.castAddEmb T r).1 = (Fin.natAdd n k).1 := congr_arg Fin.val hr
    simp only [Fin.castAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at hval; omega

/-- Updating row `T + (n - J.card - 1)` of `A` expands linearly in `v` for
`minorMat_colSubset`. -/
theorem minorMat_colSubset_updateRow_permanent {n T : ℕ}
    (A : Matrix (Fin (n + T)) (Fin (n + T)) ℝ) {J : Finset (Fin n)} (hJ : J.card < n)
    (v : Fin (n + T) → ℝ) :
    (minorMat_colSubset (A.updateRow ⟨T + (n - J.card - 1), by omega⟩ v) J).permanent =
      ∑ i ∈ Finset.univ \ (J.map (Fin.castAddEmb T)),
        v i * (minorMat A (insert i (J.map (Fin.castAddEmb T)))).permanent := by
  rw [minorMat_colSubset_expansion _ hJ]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Matrix.updateRow_self]
  have hi_not : i ∉ J.map (Fin.castAddEmb T) := (Finset.mem_sdiff.mp hi).2
  have hge : n + T - (insert i (J.map (Fin.castAddEmb T))).card ≤
      (⟨T + (n - J.card - 1), by omega⟩ : Fin (n + T)).1 := by
    rw [Finset.card_insert_of_notMem hi_not, Finset.card_map]; dsimp; omega
  rw [minorMat_updateRow_eq_of_ge A hge v]

/-- Additivity of `(minorMat_colSubset A J).permanent` in row `T + (n - J.card - 1)`. -/
theorem minorMat_colSubset_updateRow_add {n T : ℕ}
    (A : Matrix (Fin (n + T)) (Fin (n + T)) ℝ) {J : Finset (Fin n)} (hJ : J.card < n)
    (u v : Fin (n + T) → ℝ) :
    (minorMat_colSubset (A.updateRow ⟨T + (n - J.card - 1), by omega⟩ (u + v)) J).permanent =
      (minorMat_colSubset (A.updateRow ⟨T + (n - J.card - 1), by omega⟩ u) J).permanent +
      (minorMat_colSubset (A.updateRow ⟨T + (n - J.card - 1), by omega⟩ v) J).permanent := by
  simp_rw [minorMat_colSubset_updateRow_permanent A hJ, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]

/-- Scalar homogeneity of `(minorMat_colSubset A J).permanent` in row `T + (n - J.card - 1)`. -/
theorem minorMat_colSubset_updateRow_smul {n T : ℕ}
    (A : Matrix (Fin (n + T)) (Fin (n + T)) ℝ) {J : Finset (Fin n)} (hJ : J.card < n)
    (c : ℝ) (u : Fin (n + T) → ℝ) :
    (minorMat_colSubset (A.updateRow ⟨T + (n - J.card - 1), by omega⟩ (c • u)) J).permanent =
      c * (minorMat_colSubset (A.updateRow ⟨T + (n - J.card - 1), by omega⟩ u) J).permanent := by
  simp_rw [minorMat_colSubset_updateRow_permanent A hJ, Pi.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum]

end MinorMat

/-! ### 3. Random Matrix Ensemble, `permMaxConc` (`def:A`), and `tau` (`eq:def:tau-p`) -/

section Ensemble

/-- Entry distributions `μ i j` are probability measures with point concentration at most `p`. -/
def IsValidEntryLaws (p : ℝ) {n T : ℕ} (μ : Fin n → Fin (n + T) → Measure ℝ) : Prop :=
  (∀ i j, IsProbabilityMeasure (μ i j)) ∧ (∀ i j, ProbabilityTheory.levyConc id (μ i j) 0 ≤ p)

/-- Definitional equality for `IsValidEntryLaws`. -/
theorem isValidEntryLaws_def (p : ℝ) {n T : ℕ} (μ : Fin n → Fin (n + T) → Measure ℝ) :
    IsValidEntryLaws p μ = ((∀ i j, IsProbabilityMeasure (μ i j)) ∧
      (∀ i j, ProbabilityTheory.levyConc id (μ i j) 0 ≤ p)) := by rfl

/-- Characterization of `IsValidEntryLaws`. -/
theorem isValidEntryLaws_iff (p : ℝ) {n T : ℕ} (μ : Fin n → Fin (n + T) → Measure ℝ) :
    IsValidEntryLaws p μ ↔ ((∀ i j, IsProbabilityMeasure (μ i j)) ∧
      (∀ i j, ProbabilityTheory.levyConc id (μ i j) 0 ≤ p)) := by rfl

/-- Canonical product law on `Fin n → Fin (n + T) → ℝ` with independent entries `μ i j`. -/
def matLaw {n T : ℕ} (μ : Fin n → Fin (n + T) → Measure ℝ) :
    Measure (Fin n → Fin (n + T) → ℝ) := Measure.pi fun i ↦ Measure.pi fun j ↦ μ i j

/-- Definitional unfolding of `matLaw`. -/
theorem matLaw_def {n T : ℕ} (μ : Fin n → Fin (n + T) → Measure ℝ) :
    matLaw μ = Measure.pi fun i ↦ Measure.pi fun j ↦ μ i j := by rfl

/-- `matLaw μ` is a probability measure whenever every entry law `μ i j` is a probability
measure. -/
theorem isProbabilityMeasure_matLaw_of_forall {n T : ℕ} {μ : Fin n → Fin (n + T) → Measure ℝ}
    (hμ : ∀ i j, IsProbabilityMeasure (μ i j)) : IsProbabilityMeasure (matLaw μ) := by
  have (i : Fin n) (j : Fin (n + T)) : IsProbabilityMeasure (μ i j) := hμ i j
  rw [matLaw_def]; infer_instance

/-- `matLaw μ` is a probability measure under `IsValidEntryLaws p μ`. -/
theorem isProbabilityMeasure_matLaw {p : ℝ} {n T : ℕ} {μ : Fin n → Fin (n + T) → Measure ℝ}
    (hμ : IsValidEntryLaws p μ) : IsProbabilityMeasure (matLaw μ) :=
  isProbabilityMeasure_matLaw_of_forall hμ.1

/-- The supremum point concentration `f_p(n)` (`def:A`) of `(concatMat Afix Arand).permanent`
over all `T : ℕ`, fixed `T × (n + T)` matrices `Afix` with a nonzero `T × T` permanent submatrix,
and independent entry laws `μ` with `levyConc id (μ i j) 0 ≤ p`. -/
def permMaxConc (p : ℝ) (n : ℕ) : ℝ :=
  sSup {q : ℝ | ∃ (T : ℕ) (Afix : Matrix (Fin T) (Fin (n + T)) ℝ)
    (μ : Fin n → Fin (n + T) → Measure ℝ), hasNonzeroPermSubmatrix Afix ∧ IsValidEntryLaws p μ ∧
    q = ProbabilityTheory.levyConc
      (fun Arand ↦ (concatMat Afix (Matrix.of Arand)).permanent) (matLaw μ) 0}

/-- Definitional unfolding of `permMaxConc`. -/
theorem permMaxConc_def (p : ℝ) (n : ℕ) :
    permMaxConc p n = sSup {q : ℝ | ∃ (T : ℕ) (Afix : Matrix (Fin T) (Fin (n + T)) ℝ)
      (μ : Fin n → Fin (n + T) → Measure ℝ), hasNonzeroPermSubmatrix Afix ∧ IsValidEntryLaws p μ ∧
      q = ProbabilityTheory.levyConc
        (fun Arand ↦ (concatMat Afix (Matrix.of Arand)).permanent) (matLaw μ) 0} := by rfl

private lemma permMaxConc_bddAbove (p : ℝ) (n : ℕ) :
    BddAbove {q : ℝ | ∃ (T : ℕ) (Afix : Matrix (Fin T) (Fin (n + T)) ℝ)
      (μ : Fin n → Fin (n + T) → Measure ℝ), hasNonzeroPermSubmatrix Afix ∧ IsValidEntryLaws p μ ∧
      q = ProbabilityTheory.levyConc
        (fun Arand ↦ (concatMat Afix (Matrix.of Arand)).permanent) (matLaw μ) 0} := by
  refine ⟨1, ?_⟩; rintro q ⟨T, Afix, μ, _, hμ, rfl⟩
  have := isProbabilityMeasure_matLaw hμ; exact ProbabilityTheory.levyConc_le_one _ _ _

/-- `permMaxConc p n` is bounded above by `1`. -/
theorem permMaxConc_le_one (p : ℝ) (n : ℕ) : permMaxConc p n ≤ 1 := by
  rw [permMaxConc_def]; refine Real.sSup_le ?_ zero_le_one
  rintro q ⟨T, Afix, μ, _, hμ, rfl⟩
  have := isProbabilityMeasure_matLaw hμ; exact ProbabilityTheory.levyConc_le_one _ _ _

/-- `permMaxConc p n` is always nonnegative. -/
theorem permMaxConc_nonneg (p : ℝ) (n : ℕ) : 0 ≤ permMaxConc p n := by
  rw [permMaxConc_def]; refine Real.sSup_nonneg ?_
  rintro q ⟨T, Afix, μ, _, _, rfl⟩; exact ProbabilityTheory.levyConc_nonneg _ _ _

/-- Any ensemble `(T, Afix, μ)` with `hasNonzeroPermSubmatrix Afix` and `IsValidEntryLaws p μ`
has permanent concentration bounded by `permMaxConc p n`. -/
theorem le_permMaxConc {p : ℝ} {n T : ℕ}
    {Afix : Matrix (Fin T) (Fin (n + T)) ℝ} {μ : Fin n → Fin (n + T) → Measure ℝ}
    (hA : hasNonzeroPermSubmatrix Afix) (hμ : IsValidEntryLaws p μ) :
    ProbabilityTheory.levyConc (fun Arand ↦ (concatMat Afix (Matrix.of Arand)).permanent)
      (matLaw μ) 0 ≤ permMaxConc p n := by
  rw [permMaxConc_def]; exact le_csSup (permMaxConc_bddAbove p n) ⟨T, Afix, μ, hA, hμ, rfl⟩

private lemma levyConc_comp_eq_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {f : Ω → Ω'} (hf : Measurable f) {g : Ω' → ℝ} (hg : Measurable g) (r : ℝ) :
    ProbabilityTheory.levyConc (fun ω ↦ g (f ω)) P r =
      ProbabilityTheory.levyConc g (P.map f) r := by
  simp only [ProbabilityTheory.levyConc_def]; refine iSup_congr fun x ↦ ?_
  have hS : MeasurableSet {y : Ω' | |g y - x| ≤ r} :=
    measurableSet_le (continuous_abs.measurable.comp (hg.sub_const x)) measurable_const
  rw [measureReal_def, measureReal_def, Measure.map_apply hf hS]; rfl

private lemma map_curry_pi_eq_matLaw {n T : ℕ} (μ : Fin n → Fin (n + T) → Measure ℝ)
    (hμ : ∀ i j, IsProbabilityMeasure (μ i j)) :
    (Measure.pi (fun idx : Fin n × Fin (n + T) ↦ μ idx.1 idx.2)).map
      (fun (f : Fin n × Fin (n + T) → ℝ) i j ↦ f (i, j)) = matLaw μ := by
  have (i : Fin n) (j : Fin (n + T)) : IsProbabilityMeasure (μ i j) := hμ i j
  have : IsProbabilityMeasure (matLaw μ) := isProbabilityMeasure_matLaw_of_forall hμ
  let e : (Fin n × Fin (n + T) → ℝ) ≃ᵐ (Fin n → Fin (n + T) → ℝ) :=
    { toEquiv := Equiv.curry (Fin n) (Fin (n + T)) ℝ
      measurable_toFun := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
        measurable_pi_apply (i, j)
      measurable_invFun := Measurable.of_eval fun idx ↦
        (measurable_pi_apply idx.2).comp (measurable_pi_apply idx.1) }
  have hsymm :
      (matLaw μ).map e.symm = Measure.pi fun idx : Fin n × Fin (n + T) ↦ μ idx.1 idx.2 := by
    refine (Measure.pi_eq fun s _ ↦ ?_).symm
    rw [MeasurableEquiv.map_apply, show e.symm ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun i : Fin n ↦ Set.univ.pi (fun j : Fin (n + T) ↦ s (i, j))) from by
      ext g; simp [e, Equiv.curry], matLaw_def, Measure.pi_pi]
    simp_rw [fun i : Fin n ↦ Measure.pi_pi (fun j : Fin (n + T) ↦ μ i j) (fun j ↦ s (i, j))]
    exact (Fintype.prod_prod_type (fun idx : Fin n × Fin (n + T) ↦ μ idx.1 idx.2 (s idx))).symm
  change (Measure.pi fun idx : Fin n × Fin (n + T) ↦ μ idx.1 idx.2).map e = matLaw μ
  rw [← hsymm, Measure.map_map e.measurable e.symm.measurable,
    show (e ∘ e.symm : (Fin n → Fin (n + T) → ℝ) → (Fin n → Fin (n + T) → ℝ)) = id from by
      ext x i j; simp, Measure.map_id]

/-- Universal probability-space bound: any random matrix
`A_rand : Ω → Matrix (Fin n) (Fin (n + T)) ℝ` with mutually independent measurable entries
satisfying `levyConc (A_rand · i j) P 0 ≤ p` has permanent concentration at most
`permMaxConc p n`. -/
theorem le_permMaxConc_of_iIndepFun {p : ℝ} {n T : ℕ}
    {Afix : Matrix (Fin T) (Fin (n + T)) ℝ} (hAfix : hasNonzeroPermSubmatrix Afix)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A_rand : Ω → Matrix (Fin n) (Fin (n + T)) ℝ}
    (hind : ProbabilityTheory.iIndepFun
      (fun (idx : Fin n × Fin (n + T)) ω ↦ A_rand ω idx.1 idx.2) P)
    (hmeas : ∀ i j, Measurable (fun ω ↦ A_rand ω i j))
    (hconc : ∀ i j, ProbabilityTheory.levyConc (fun ω ↦ A_rand ω i j) P 0 ≤ p) :
    ProbabilityTheory.levyConc
      (fun ω ↦ (concatMat Afix (A_rand ω)).permanent) P 0 ≤ permMaxConc p n := by
  let μ : Fin n → Fin (n + T) → Measure ℝ := fun i j ↦ P.map (fun ω ↦ A_rand ω i j)
  have hprob : ∀ i j, IsProbabilityMeasure (μ i j) := fun i j ↦ inferInstance
  have hvalid : IsValidEntryLaws p μ := ⟨hprob, fun i j ↦ by
    rw [← levyConc_comp_eq_map (hmeas i j) measurable_id 0]; exact hconc i j⟩
  have hpi : P.map (fun ω (idx : Fin n × Fin (n + T)) ↦ A_rand ω idx.1 idx.2) =
      Measure.pi fun idx : Fin n × Fin (n + T) ↦ μ idx.1 idx.2 :=
    hind.map_fun_eq_pi_map fun idx ↦ (hmeas idx.1 idx.2).aemeasurable
  have hlaw : P.map (fun ω i j ↦ A_rand ω i j) = matLaw μ := by
    have hf₁ : Measurable (fun ω (idx : Fin n × Fin (n + T)) ↦ A_rand ω idx.1 idx.2) :=
      Measurable.of_eval fun idx ↦ hmeas idx.1 idx.2
    have hf₂ : Measurable (fun (f : Fin n × Fin (n + T) → ℝ) i j ↦ f (i, j)) :=
      Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ measurable_pi_apply (i, j)
    rw [show (fun ω i j ↦ A_rand ω i j) = (fun (f : Fin n × Fin (n + T) → ℝ) i j ↦ f (i, j)) ∘
      (fun ω idx ↦ A_rand ω idx.1 idx.2) from rfl, ← Measure.map_map hf₂ hf₁, hpi]
    exact map_curry_pi_eq_matLaw μ hprob
  have hmap_meas : Measurable (fun ω i j ↦ A_rand ω i j) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ hmeas i j
  let g : (Fin n → Fin (n + T) → ℝ) → ℝ :=
    fun Arand ↦ (concatMat Afix (Matrix.of Arand)).permanent
  rw [show (fun ω ↦ (concatMat Afix (A_rand ω)).permanent) = fun ω ↦ g (fun i j ↦ A_rand ω i j)
    from rfl, levyConc_comp_eq_map hmap_meas (measurable_concatMat_permanent Afix) 0, hlaw]
  exact le_permMaxConc hAfix hvalid

/-- Base value at `n = 0`: `permMaxConc p 0 = 1` for every `p`. -/
theorem permMaxConc_zero (p : ℝ) : permMaxConc p 0 = 1 := by
  refine le_antisymm (permMaxConc_le_one p 0) ?_
  let Afix : Matrix (Fin 0) (Fin (0 + 0)) ℝ := 0
  let μ : Fin 0 → Fin (0 + 0) → Measure ℝ := fun i ↦ Fin.elim0 i
  have hA : hasNonzeroPermSubmatrix Afix := ⟨Embedding.refl _, by simp [Matrix.permanent_isEmpty]⟩
  have hμ : IsValidEntryLaws p μ := ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  have := isProbabilityMeasure_matLaw hμ
  have hpt := ProbabilityTheory.measureReal_abs_sub_le_levyConc
    (fun Arand : Fin 0 → Fin (0 + 0) → ℝ ↦ (concatMat Afix (Matrix.of Arand)).permanent)
    (matLaw μ) 0 1
  have huniv : {Arand : Fin 0 → Fin (0 + 0) → ℝ |
      |(concatMat Afix (Matrix.of Arand)).permanent - 1| ≤ 0} = Set.univ := by
    ext Arand; simp [Matrix.permanent_isEmpty]
  rw [huniv, MeasureTheory.probReal_univ] at hpt
  exact hpt.trans (le_permMaxConc hA hμ)

/-- `permMaxConc p n` equals the supremum restricted to `Afix` with `hasTrailingNonzeroPerm Afix`.
-/
theorem permMaxConc_eq_sSup_trailing (p : ℝ) (n : ℕ) :
    permMaxConc p n = sSup {q : ℝ | ∃ (T : ℕ) (Afix : Matrix (Fin T) (Fin (n + T)) ℝ)
      (μ : Fin n → Fin (n + T) → Measure ℝ),
      hasTrailingNonzeroPerm Afix ∧ IsValidEntryLaws p μ ∧
      q = ProbabilityTheory.levyConc
        (fun Arand ↦ (concatMat Afix (Matrix.of Arand)).permanent) (matLaw μ) 0} := by
  rw [permMaxConc_def]; congr 1; ext q; constructor
  · rintro ⟨T, Afix, μ, hA, hμ, rfl⟩
    obtain ⟨σ, hσ_trail, hσ_perm⟩ := exists_perm_trailing_nonzero hA
    let μ' : Fin n → Fin (n + T) → Measure ℝ := fun i j ↦ μ i (σ j)
    have hμ' : IsValidEntryLaws p μ' := ⟨fun i j ↦ hμ.1 i (σ j), fun i j ↦ hμ.2 i (σ j)⟩
    refine ⟨T, Afix.submatrix id σ, μ', hσ_trail, hμ', ?_⟩
    have (i : Fin n) (j : Fin (n + T)) : IsProbabilityMeasure (μ i j) := hμ.1 i j
    have (i : Fin n) (j : Fin (n + T)) : IsProbabilityMeasure (μ' i j) := hμ'.1 i j
    let ψ : (Fin (n + T) → ℝ) ≃ᵐ (Fin (n + T) → ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ : Fin (n + T) ↦ ℝ) σ
    let Φ : (Fin n → Fin (n + T) → ℝ) → (Fin n → Fin (n + T) → ℝ) := fun Arand i ↦ ψ (Arand i)
    have hΦ_meas : Measurable Φ :=
      Measurable.of_eval fun i ↦ ψ.measurable.comp (measurable_pi_apply i)
    have hmap : (matLaw μ').map Φ = matLaw μ := by
      rw [matLaw_def, matLaw_def, Measure.pi_map_pi fun i ↦ ψ.measurable.aemeasurable]
      congr 1; funext i; exact Measure.pi_map_piCongrLeft σ (fun j ↦ μ i j)
    have hperm_fun : (fun Arand : Fin n → Fin (n + T) → ℝ ↦
        (concatMat (Afix.submatrix id σ) (Matrix.of Arand)).permanent) =
        fun Arand : Fin n → Fin (n + T) → ℝ ↦
          (concatMat Afix (Matrix.of (Φ Arand))).permanent := by
      ext Arand
      have hsub : (Matrix.of (Φ Arand)).submatrix id σ = Matrix.of Arand := by
        ext i j; simp only [Φ, ψ, Matrix.submatrix_apply, Matrix.of_apply, id_eq,
          MeasurableEquiv.coe_piCongrLeft]
        exact Equiv.piCongrLeft_apply_apply (fun _ : Fin (n + T) ↦ ℝ) σ (Arand i) j
      rw [← hσ_perm (Matrix.of (Φ Arand)), hsub]
    rw [hperm_fun, levyConc_comp_eq_map hΦ_meas (measurable_concatMat_permanent Afix) 0, hmap]
  · rintro ⟨T, Afix, μ, hA, hμ, rfl⟩; exact ⟨T, Afix, μ, hA.hasNonzeroPermSubmatrix, hμ, rfl⟩

/-- Any ensemble with `hasTrailingNonzeroPerm Afix` has permanent concentration at most
`permMaxConc p n`. -/
theorem le_permMaxConc_of_trailing {p : ℝ} {n T : ℕ}
    {Afix : Matrix (Fin T) (Fin (n + T)) ℝ} {μ : Fin n → Fin (n + T) → Measure ℝ}
    (hA : hasTrailingNonzeroPerm Afix) (hμ : IsValidEntryLaws p μ) :
    ProbabilityTheory.levyConc (fun Arand ↦ (concatMat Afix (Matrix.of Arand)).permanent)
      (matLaw μ) 0 ≤ permMaxConc p n := le_permMaxConc hA.hasNonzeroPermSubmatrix hμ

/-- `permMaxConc p n` is bounded by `b ≥ 0` if every trailing-nonzero-permanent ensemble has
concentration at most `b`. -/
theorem permMaxConc_le_of_forall_trailing {p : ℝ} {n : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ (T : ℕ) (Afix : Matrix (Fin T) (Fin (n + T)) ℝ)
      (μ : Fin n → Fin (n + T) → Measure ℝ),
      hasTrailingNonzeroPerm Afix → IsValidEntryLaws p μ →
      ProbabilityTheory.levyConc
        (fun Arand ↦ (concatMat Afix (Matrix.of Arand)).permanent) (matLaw μ) 0 ≤ b) :
    permMaxConc p n ≤ b := by
  rw [permMaxConc_eq_sSup_trailing]; refine Real.sSup_le ?_ hb
  rintro q ⟨T, Afix, μ, hA, hμ, rfl⟩; exact h T Afix μ hA hμ

/-- Any `0 ≤ q < permMaxConc p n` is exceeded by some trailing-nonzero-permanent ensemble. -/
theorem exists_trailing_of_lt_permMaxConc {p : ℝ} {n : ℕ} {q : ℝ}
    (hq₀ : 0 ≤ q) (hq : q < permMaxConc p n) :
    ∃ (T : ℕ) (Afix : Matrix (Fin T) (Fin (n + T)) ℝ) (μ : Fin n → Fin (n + T) → Measure ℝ),
      hasTrailingNonzeroPerm Afix ∧ IsValidEntryLaws p μ ∧ q < ProbabilityTheory.levyConc
        (fun Arand ↦ (concatMat Afix (Matrix.of Arand)).permanent) (matLaw μ) 0 := by
  by_contra hnot; push Not at hnot; linarith [permMaxConc_le_of_forall_trailing hq₀ hnot]

/-- Limiting probability constant `τ_p = 1 - ∏_{s=1}^∞ (1 - p^s)` (`eq:def:tau-p`). -/
def tau (p : ℝ) : ℝ := 1 - ∏' s : ℕ, (1 - p ^ (s + 1))

/-- Definitional unfolding of `tau`. -/
theorem tau_def (p : ℝ) : tau p = 1 - ∏' s : ℕ, (1 - p ^ (s + 1)) := by rfl

private lemma one_sub_pow_pos {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (s : ℕ) :
    0 < 1 - p ^ (s + 1) := by
  have hpow : p ^ (s + 1) < 1 := pow_lt_one₀ hp₀.le hp₁ (Nat.succ_ne_zero s); linarith

private lemma summable_log_one_sub_pow {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    Summable fun s : ℕ ↦ Real.log (1 - p ^ (s + 1)) := by
  have hsum_neg : Summable fun s : ℕ ↦ -(p ^ (s + 1)) :=
    ((summable_geometric_of_lt_one hp₀.le hp₁).mul_left p).congr
      (fun s ↦ by rw [pow_succ']) |>.neg
  simpa [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hsum_neg

/-- The sequence `s ↦ 1 - p ^ (s + 1)` is multipliable for `0 < p < 1`. -/
theorem multipliable_one_sub_pow {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    Multipliable fun s : ℕ ↦ 1 - p ^ (s + 1) := by
  have hnorm : (fun s : ℕ ↦ ‖p ^ (s + 1)‖) = fun s : ℕ ↦ p * p ^ s := by
    ext s; rw [Real.norm_of_nonneg (pow_nonneg hp₀.le _), pow_succ']
  exact multipliable_one_sub_of_summable
    (hnorm ▸ (summable_geometric_of_lt_one hp₀.le hp₁).mul_left p)

/-- The infinite product `∏' s, (1 - p ^ (s + 1))` is strictly positive for `0 < p < 1`. -/
theorem tprod_one_sub_pow_pos {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    0 < ∏' s : ℕ, (1 - p ^ (s + 1)) := by
  rw [← Real.rexp_tsum_eq_tprod (one_sub_pow_pos hp₀ hp₁) (summable_log_one_sub_pow hp₀ hp₁)]
  exact Real.exp_pos _

/-- For `0 < p < 1` and every `n : ℕ`, `1 - ∏_{s=0}^{n-1} (1 - p^(s+1)) ≤ tau p`. -/
theorem one_sub_prod_le_tau {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (n : ℕ) :
    1 - ∏ s ∈ Finset.range n, (1 - p ^ (s + 1)) ≤ tau p := by
  rw [tau_def]; refine sub_le_sub_left ?_ 1
  have hsum_log := summable_log_one_sub_pow hp₀ hp₁
  have hle_tsum : ∑' s : ℕ, Real.log (1 - p ^ (s + 1)) ≤
      ∑ s ∈ Finset.range n, Real.log (1 - p ^ (s + 1)) := by
    have hneg := hsum_log.neg.sum_le_tsum (Finset.range n) fun s _ ↦ neg_nonneg.mpr
      (Real.log_nonpos (one_sub_pow_pos hp₀ hp₁ s).le (sub_le_self 1 (pow_nonneg hp₀.le (s + 1))))
    rw [Finset.sum_neg_distrib, tsum_neg] at hneg; linarith
  calc ∏' s : ℕ, (1 - p ^ (s + 1))
      = Real.exp (∑' s : ℕ, Real.log (1 - p ^ (s + 1))) :=
        (Real.rexp_tsum_eq_tprod (one_sub_pow_pos hp₀ hp₁) hsum_log).symm
    _ ≤ Real.exp (∑ s ∈ Finset.range n, Real.log (1 - p ^ (s + 1))) :=
        Real.exp_le_exp.mpr hle_tsum
    _ = ∏ s ∈ Finset.range n, Real.exp (Real.log (1 - p ^ (s + 1))) := Real.exp_sum _ _
    _ = ∏ s ∈ Finset.range n, (1 - p ^ (s + 1)) :=
        Finset.prod_congr rfl fun s _ ↦ Real.exp_log (one_sub_pow_pos hp₀ hp₁ s)

/-- `0 ≤ tau p` for `0 < p < 1`. -/
theorem tau_nonneg {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) : 0 ≤ tau p := by
  simpa using one_sub_prod_le_tau hp₀ hp₁ 0

/-- `tau p < 1` for `0 < p < 1`. -/
theorem tau_lt_one {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) : tau p < 1 := by
  rw [tau_def]; linarith [tprod_one_sub_pow_pos hp₀ hp₁]

/-- `p ≤ tau p` for `0 < p < 1`. -/
theorem le_tau {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) : p ≤ tau p := by
  simpa using one_sub_prod_le_tau hp₀ hp₁ 1

/-- `0 < tau p` for `0 < p < 1`. -/
theorem tau_pos {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) : 0 < tau p :=
  hp₀.trans_le (le_tau hp₀ hp₁)

end Ensemble

end Papers.arxiv_2509_22577
