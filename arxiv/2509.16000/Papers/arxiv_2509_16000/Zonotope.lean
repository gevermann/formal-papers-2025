module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chi Xu, Zhenhua Wang, Nacim Meslem,
Tarek Raïssi, and Yacine Chitour, "Interval Estimation for Bounded Jacobian Nonlinear Systems by
Zonotope Analysis", arXiv:2509.16000, https://arxiv.org/abs/2509.16000. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2509.16000/README.md.
-/

public import Papers.arxiv_2509_16000.Defs

/-!
# Generator-Matrix Zonotopes, Combastel Size Reduction, and Interval Matrix Hulls

Zonotope calculus (`\label{zonotope}`, `\label{Pro1}`, `\label{eq6}`, `\label{eq15}`), Combastel
size reduction (`\downarrow_q`, Appendix A.1), and interval-matrix outer enclosures
(`\label{lemma2}`, `\label{eq10}`, `\label{eq39}`) for Chi Xu, Zhenhua Wang, Nacim Meslem,
Tarek Raïssi, and Yacine Chitour, *Interval Estimation for Bounded Jacobian Nonlinear Systems by
Zonotope Analysis* (`arXiv:2509.16000`), built on `Convex.CenteredZonotope` and
`NumericalAnalysis.IntervalMatrix` in `PaperLib`.

- **Key bridge lemmas**: `rowL1Norm_real_eq_sum_abs` (real row `ℓ¹` norm as `∑ j, |M i j|`) and
  `abs_le_iff_mem_centeredZonotope_zero_diagonal` (`|w| ≤ wBar ↔ w ∈ ⟨0, diag(wBar)⟩`).
- **Formalization notes**: (1) Appendix A.1 (lines 120–121, 634–637) omits `|·|` in the reduced
  diagonal tail (`zonotopeReduceRaw`, refuted by
  `not_subset_centeredZonotope_zonotopeReduceRaw_fin2`); Combastel's `zonotopeReduce`
  (`card_col_zonotopeReduce`) restores outer inclusion. (2) In `\label{Pro1}` (line 116),
  `L p + z` requires `z : EuclideanSpace ℝ l`.
-/

@[expose] public section

open Function Set Finset
open scoped Pointwise Matrix

namespace Papers.arxiv_2509_16000

private lemma euclidean_le_iff {n : Type*} {x y : EuclideanSpace ℝ n} :
    x ≤ y ↔ ∀ i : n, x.ofLp i ≤ y.ofLp i := Iff.rfl

private lemma euclidean_abs_le_iff {n : Type*} {x y : EuclideanSpace ℝ n} :
    |x| ≤ y ↔ ∀ i : n, |x.ofLp i| ≤ y.ofLp i := Iff.rfl

/-! ### 1. Matrix–Vector Multiplication and Row/Column Norm Bridges -/

section MulVecAndNorms

variable {l n m : Type*}

@[simp, grind =] theorem ofLp_mulVecEuclidean [Fintype m] (M : Matrix n m ℝ)
    (ξ : EuclideanSpace ℝ m) (i : n) : (mulVecEuclidean M ξ).ofLp i = (M *ᵥ ξ.ofLp) i := rfl

theorem toEuclideanLin_eq_mulVecEuclidean [Fintype m] [DecidableEq m] (M : Matrix n m ℝ) :
    (M.toEuclideanLin : EuclideanSpace ℝ m →ₗ[ℝ] EuclideanSpace ℝ n) = mulVecEuclidean M := rfl

@[simp, grind =] theorem mulVecEuclidean_zero [Fintype m] :
    mulVecEuclidean (0 : Matrix n m ℝ) = 0 := by ext ξ i; simp

@[simp, grind =] theorem mulVecEuclidean_one [Fintype n] [DecidableEq n] :
    mulVecEuclidean (1 : Matrix n n ℝ) = LinearMap.id := by ext ξ i; simp

@[simp, grind =] theorem mulVecEuclidean_add [Fintype m] (M₁ M₂ : Matrix n m ℝ) :
    mulVecEuclidean (M₁ + M₂) = mulVecEuclidean M₁ + mulVecEuclidean M₂ := by
  ext ξ i; simp [Matrix.add_mulVec]

@[simp, grind =] theorem mulVecEuclidean_neg [Fintype m] (M : Matrix n m ℝ) :
    mulVecEuclidean (-M) = -mulVecEuclidean M := by ext ξ i; simp [Matrix.neg_mulVec]

@[simp, grind =] theorem mulVecEuclidean_smul [Fintype m] (c : ℝ) (M : Matrix n m ℝ) :
    mulVecEuclidean (c • M) = c • mulVecEuclidean M := by ext ξ i; simp [Matrix.smul_mulVec]

theorem mulVecEuclidean_mul [Fintype n] [Fintype m] (L : Matrix l n ℝ) (M : Matrix n m ℝ) :
    mulVecEuclidean (L * M) = (mulVecEuclidean L).comp (mulVecEuclidean M) := by
  ext ξ i; exact congrFun (Matrix.mulVec_mulVec ξ.ofLp L M).symm i

@[simp, grind =] theorem mulVecEuclidean_mul_apply [Fintype n] [Fintype m] (L : Matrix l n ℝ)
    (M : Matrix n m ℝ) (ξ : EuclideanSpace ℝ m) :
    mulVecEuclidean (L * M) ξ = mulVecEuclidean L (mulVecEuclidean M ξ) := by
  rw [mulVecEuclidean_mul, LinearMap.comp_apply]

/-- Over `ℝ`, `M.rowL1Norm i` equals `∑ j, |M i j|`. -/
theorem rowL1Norm_real_eq_sum_abs [Fintype m] (M : Matrix n m ℝ) (i : n) :
    M.rowL1Norm i = ∑ j : m, |M i j| := by simp [Matrix.rowL1Norm_def, Real.norm_eq_abs]

theorem rowL1Norm_diagonal [Fintype n] [DecidableEq n]
    (d : n → ℝ) (i : n) : (Matrix.diagonal d).rowL1Norm i = |d i| := by
  rw [rowL1Norm_real_eq_sum_abs, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Matrix.diagonal_apply_ne' _ hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem rowL1Norm_fromCols {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    (M₁ : Matrix n m₁ ℝ) (M₂ : Matrix n m₂ ℝ) (i : n) :
    (Matrix.fromCols M₁ M₂).rowL1Norm i = M₁.rowL1Norm i + M₂.rowL1Norm i := by
  rw [rowL1Norm_real_eq_sum_abs, rowL1Norm_real_eq_sum_abs, rowL1Norm_real_eq_sum_abs,
    Fintype.sum_sum_type]; rfl

/-- Sharp coordinate bound `|(M *ᵥ ξ) i| ≤ M.rowL1Norm i` for `ξ ∈ [-1, 1]^m`. -/
theorem abs_mulVec_le_rowL1Norm [Fintype m] (M : Matrix n m ℝ) {ξ : m → ℝ}
    (hξ : ∀ j : m, |ξ j| ≤ 1) (i : n) : |(M *ᵥ ξ) i| ≤ M.rowL1Norm i := by
  rw [Matrix.mulVec, dotProduct, rowL1Norm_real_eq_sum_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hξ j) (abs_nonneg _)).trans_eq (mul_one _)

/-- Column Euclidean `ℓ²` norm `‖M(:, j)‖₂` on `EuclideanSpace ℝ n`. -/
noncomputable def colL2Norm {n m : Type*} [Fintype n] (M : Matrix n m ℝ) (j : m) : ℝ :=
  ‖WithLp.toLp 2 (fun i ↦ M i j)‖

lemma colL2Norm_def {n m : Type*} [Fintype n] (M : Matrix n m ℝ) (j : m) :
    colL2Norm M j = ‖WithLp.toLp 2 (fun i ↦ M i j)‖ := rfl

theorem colL2Norm_nonneg {n m : Type*} [Fintype n] (M : Matrix n m ℝ) (j : m) :
    0 ≤ colL2Norm M j := norm_nonneg _

theorem colL2Norm_sq {n m : Type*} [Fintype n] (M : Matrix n m ℝ) (j : m) :
    colL2Norm M j ^ 2 = ∑ i : n, M i j ^ 2 := by
  rw [colL2Norm_def, PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

/-- Identification of `colL2Norm M j` with the `EuclideanSpace ℝ n` norm of column `j`. -/
theorem colL2Norm_eq_norm_toLp [Fintype n] (M : Matrix n m ℝ) (j : m) :
    colL2Norm M j = ‖WithLp.toLp 2 (fun i ↦ M i j)‖ := rfl

end MulVecAndNorms

/-! ### 2. Centered Zonotope Bridges and Property 1 (`\label{zonotope}`, `\label{Pro1}`) -/

section CenteredZonotopeProps

/-- Every centered zonotope `Z.toSet` in `EuclideanSpace ℝ n` is a convex polytope. -/
theorem isPolytope_centeredZonotope {n m : Type*} [Fintype m]
    (Z : Convex.CenteredZonotope n m) : Convex.IsPolytope Z.toSet := by
  rw [Z.toSet_eq_translate_zonotope, Set.singleton_add]
  convert (Convex.isPolytope_zonotope Finset.univ
    (fun j : m ↦ (2 : ℝ) • WithLp.toLp 2 (fun i ↦ Z.gen i j))).translate
    (Z.center - ∑ j : m, WithLp.toLp 2 (fun i ↦ Z.gen i j)) using 2
  ext y; simp [add_comm]

/-- For `0 ≤ b` in `EuclideanSpace ℝ n`, `|x - p| ≤ b ↔ x ∈ ⟨p, diag(b)⟩`. -/
theorem abs_sub_le_iff_mem_centeredZonotope_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {x p b : EuclideanSpace ℝ n} (hb : 0 ≤ b) :
    |x - p| ≤ b ↔ x ∈ (⟨p, Matrix.diagonal b.ofLp⟩ : Convex.CenteredZonotope n n).toSet := by
  rw [euclidean_abs_le_iff, Convex.CenteredZonotope.mem_toSet_iff]
  have hb' := euclidean_le_iff.mp hb
  constructor
  · intro h
    let β : n → ℝ := fun i ↦ if b.ofLp i = 0 then 0 else (x.ofLp i - p.ofLp i) / b.ofLp i
    have hβ : β ∈ Convex.unitBox n := Convex.mem_unitBox_iff.mpr fun i ↦ by
      simp only [β]; split_ifs with hbi
      · simp
      · have hb_pos : 0 < b.ofLp i := lt_of_le_of_ne (hb' i) (Ne.symm hbi)
        rw [abs_div, abs_of_pos hb_pos]; exact (div_le_one hb_pos).mpr (h i)
    refine ⟨β, hβ, ?_⟩; ext i; simp only [PiLp.add_apply, Matrix.mulVec_diagonal, β]
    split_ifs with hbi
    · have hzero : x.ofLp i - p.ofLp i = 0 := abs_nonpos_iff.mp (hbi ▸ h i); linarith
    · rw [mul_div_cancel₀ _ hbi]; ring
  · rintro ⟨β, hβ, rfl⟩ i
    simp only [add_sub_cancel_left, Matrix.mulVec_diagonal]
    rw [abs_mul, abs_of_nonneg (hb' i)]
    exact (mul_le_mul_of_nonneg_left (Convex.mem_unitBox_iff.mp hβ i) (hb' i)).trans_eq
      (mul_one _)

/-- Centered symmetric box bound (`\label{eq15}`): `|w| ≤ wBar ↔ w ∈ ⟨0, diag(wBar)⟩`. -/
theorem abs_le_iff_mem_centeredZonotope_zero_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {w wBar : EuclideanSpace ℝ n} (hwBar : 0 ≤ wBar) :
    |w| ≤ wBar ↔ w ∈ (⟨0, Matrix.diagonal wBar.ofLp⟩ : Convex.CenteredZonotope n n).toSet := by
  simpa using abs_sub_le_iff_mem_centeredZonotope_diagonal (x := w) (p := 0) hwBar

@[simp, grind =] theorem ofLp_zonotopeLowerBound {n m : Type*} [Fintype m]
    (Z : Convex.CenteredZonotope n m) (i : n) :
    (zonotopeLowerBound Z).ofLp i = Z.center.ofLp i - Z.gen.rowL1Norm i := rfl

@[simp, grind =] theorem ofLp_zonotopeUpperBound {n m : Type*} [Fintype m]
    (Z : Convex.CenteredZonotope n m) (i : n) :
    (zonotopeUpperBound Z).ofLp i = Z.center.ofLp i + Z.gen.rowL1Norm i := rfl

/-- The zonotope lower bound is entrywise at most the zonotope upper bound (`\label{eq6}`). -/
theorem zonotopeLowerBound_le_zonotopeUpperBound {n m : Type*} [Fintype m]
    (Z : Convex.CenteredZonotope n m) : zonotopeLowerBound Z ≤ zonotopeUpperBound Z := by
  rw [euclidean_le_iff]; intro i
  have hnn : 0 ≤ Z.gen.rowL1Norm i := Z.gen.rowL1Norm_nonneg i
  simp only [ofLp_zonotopeLowerBound, ofLp_zonotopeUpperBound]; linarith

/-- Outer box enclosure `Z.toSet ⊆ Set.Icc (zonotopeLowerBound Z) (zonotopeUpperBound Z)`. -/
theorem centeredZonotope_subset_Icc {n m : Type*} [Fintype m]
    (Z : Convex.CenteredZonotope n m) :
    Z.toSet ⊆ Set.Icc (zonotopeLowerBound Z) (zonotopeUpperBound Z) := by
  intro x hx; obtain ⟨β, hβ, rfl⟩ := Convex.CenteredZonotope.mem_toSet_iff.mp hx
  rw [Set.mem_Icc, euclidean_le_iff, euclidean_le_iff]
  have hβ' := Convex.mem_unitBox_iff.mp hβ
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨hlo, _⟩ := abs_le.mp (abs_mulVec_le_rowL1Norm Z.gen hβ' i)
    simp only [ofLp_zonotopeLowerBound, WithLp.ofLp_add, Pi.add_apply]; linarith
  · obtain ⟨_, hhi⟩ := abs_le.mp (abs_mulVec_le_rowL1Norm Z.gen hβ' i)
    simp only [ofLp_zonotopeUpperBound, WithLp.ofLp_add, Pi.add_apply]; linarith

private lemma exists_mem_centeredZonotope_ofLp_eq_sign_sum {n m : Type*} [Fintype m]
    (Z : Convex.CenteredZonotope n m) (s : ℝ) (hs : |s| = 1) (i : n) :
    ∃ x ∈ Z.toSet, x.ofLp i = Z.center.ofLp i + s * Z.gen.rowL1Norm i := by
  classical
  let β : m → ℝ := fun j ↦ s * if 0 ≤ Z.gen i j then 1 else -1
  have hβ : β ∈ Convex.unitBox m := Convex.mem_unitBox_iff.mpr fun j ↦ by
    simp only [β, abs_mul, hs, one_mul]; split_ifs <;> norm_num
  refine ⟨Z.center + WithLp.toLp 2 (Z.gen *ᵥ β),
    Convex.CenteredZonotope.mem_toSet_iff.mpr ⟨β, hβ, rfl⟩, ?_⟩
  simp only [WithLp.ofLp_add, Pi.add_apply, Matrix.mulVec, dotProduct,
    rowL1Norm_real_eq_sum_abs Z.gen i, Finset.mul_sum, β]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs with h
  · rw [mul_one, abs_of_nonneg h]; ring
  · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]; ring

/-- Coordinatewise attainment of `zonotopeUpperBound Z` on `Z.toSet`. -/
theorem exists_mem_centeredZonotope_ofLp_eq_zonotopeUpperBound {n m : Type*} [Fintype m]
    (Z : Convex.CenteredZonotope n m) (i : n) :
    ∃ x ∈ Z.toSet, x.ofLp i = (zonotopeUpperBound Z).ofLp i := by
  simpa using exists_mem_centeredZonotope_ofLp_eq_sign_sum Z 1 (by norm_num) i

/-- Coordinatewise attainment of `zonotopeLowerBound Z` on `Z.toSet`. -/
theorem exists_mem_centeredZonotope_ofLp_eq_zonotopeLowerBound {n m : Type*} [Fintype m]
    (Z : Convex.CenteredZonotope n m) (i : n) :
    ∃ x ∈ Z.toSet, x.ofLp i = (zonotopeLowerBound Z).ofLp i := by
  simpa [sub_eq_add_neg] using exists_mem_centeredZonotope_ofLp_eq_sign_sum Z (-1) (by norm_num) i

/-- Least `Set.Icc` interval-hull characterization of `zonotopeLowerBound` and
`zonotopeUpperBound` (`\label{Pro1}`, `\label{eq6}`). -/
theorem centeredZonotope_subset_Icc_iff {n m : Type*} [Fintype m]
    {Z : Convex.CenteredZonotope n m} {lo hi : EuclideanSpace ℝ n} :
    Z.toSet ⊆ Set.Icc lo hi ↔ lo ≤ zonotopeLowerBound Z ∧ zonotopeUpperBound Z ≤ hi := by
  refine ⟨fun hsub ↦ ?_, fun ⟨hlo, hhi⟩ ↦
    (centeredZonotope_subset_Icc Z).trans (Set.Icc_subset_Icc hlo hhi)⟩
  rw [euclidean_le_iff, euclidean_le_iff]; refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨x, hx, hxi⟩ := exists_mem_centeredZonotope_ofLp_eq_zonotopeLowerBound Z i
    exact hxi ▸ (euclidean_le_iff.mp (hsub hx).1 i)
  · obtain ⟨x, hx, hxi⟩ := exists_mem_centeredZonotope_ofLp_eq_zonotopeUpperBound Z i
    exact hxi ▸ (euclidean_le_iff.mp (hsub hx).2 i)

/-- Linear image of a centered zonotope (`\label{Pro1}`, line 118):
`L ⟨p, M⟩ = ⟨L p, L M⟩`. -/
theorem image_mulVecEuclidean_centeredZonotope {l n m : Type*} [Fintype n] [Fintype m]
    (L : Matrix l n ℝ) (Z : Convex.CenteredZonotope n m) :
    (fun x ↦ mulVecEuclidean L x) '' Z.toSet =
      (⟨mulVecEuclidean L Z.center, L * Z.gen⟩ : Convex.CenteredZonotope l m).toSet := by
  have hmap : Z.map L = ⟨mulVecEuclidean L Z.center, L * Z.gen⟩ := by
    ext
    · simp [Convex.CenteredZonotope.center_map]
    · simp [Convex.CenteredZonotope.gen_map]
  rw [← hmap, Z.toSet_map L]
  rfl

/-- Affine image and translation of a centered zonotope (`\label{Pro1}`, line 118):
`L ⟨p, M⟩ ⊕ z = ⟨L p + z, L M⟩`. Note that `ifacconf.tex` line 116 writes `z ∈ ℝ^n`, where
conformability of `L p + z` requires `z ∈ ℝ^l` (`z : EuclideanSpace ℝ l`). -/
theorem image_mulVecEuclidean_add_centeredZonotope {l n m : Type*} [Fintype n] [Fintype m]
    (L : Matrix l n ℝ) (Z : Convex.CenteredZonotope n m) (z : EuclideanSpace ℝ l) :
    (fun x ↦ mulVecEuclidean L x + z) '' Z.toSet =
      (⟨mulVecEuclidean L Z.center + z, L * Z.gen⟩ : Convex.CenteredZonotope l m).toSet := by
  have htr : (Z.map L).translate z =
      (⟨mulVecEuclidean L Z.center + z, L * Z.gen⟩ : Convex.CenteredZonotope l m) := by
    ext
    · simp [Convex.CenteredZonotope.center_translate, Convex.CenteredZonotope.center_map]
    · simp [Convex.CenteredZonotope.gen_translate, Convex.CenteredZonotope.gen_map]
  rw [← htr, (Z.map L).toSet_translate z, Z.toSet_map L, Set.add_singleton, Set.image_image]
  rfl

/-- Minkowski-sum singleton form of Property 1 (`\label{Pro1}`, line 118):
`L ⟨p, M⟩ + {z} = ⟨L p + z, L M⟩`. -/
theorem image_mulVecEuclidean_centeredZonotope_add_singleton {l n m : Type*}
    [Fintype n] [Fintype m] (L : Matrix l n ℝ) (Z : Convex.CenteredZonotope n m)
    (z : EuclideanSpace ℝ l) :
    (fun x ↦ mulVecEuclidean L x) '' Z.toSet + ({z} : Set (EuclideanSpace ℝ l)) =
      (⟨mulVecEuclidean L Z.center + z, L * Z.gen⟩ : Convex.CenteredZonotope l m).toSet := by
  rw [Set.add_singleton, Set.image_image]
  exact image_mulVecEuclidean_add_centeredZonotope L Z z

/-- Minkowski sum of two centered zonotopes (`\label{Pro1}`, line 122):
`⟨p₁, M₁⟩ ⊕ ⟨p₂, M₂⟩ = ⟨p₁ + p₂, [M₁ M₂]⟩`. -/
theorem centeredZonotope_add_centeredZonotope {n m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    (p₁ p₂ : EuclideanSpace ℝ n) (M₁ : Matrix n m₁ ℝ) (M₂ : Matrix n m₂ ℝ) :
    (⟨p₁, M₁⟩ : Convex.CenteredZonotope n m₁).toSet +
        (⟨p₂, M₂⟩ : Convex.CenteredZonotope n m₂).toSet =
      (⟨p₁ + p₂, Matrix.fromCols M₁ M₂⟩ : Convex.CenteredZonotope n (m₁ ⊕ m₂)).toSet := by
  have hsum : (⟨p₁, M₁⟩ : Convex.CenteredZonotope n m₁).minkowskiSum ⟨p₂, M₂⟩ =
      (⟨p₁ + p₂, Matrix.fromCols M₁ M₂⟩ : Convex.CenteredZonotope n (m₁ ⊕ m₂)) := by
    ext <;> simp
  rw [← hsum, Convex.CenteredZonotope.toSet_minkowskiSum]

end CenteredZonotopeProps

/-! ### 3. Combastel Size Reduction (`\downarrow_q`) and Appendix A.1 Note -/

section SizeReduction

/-- `σ : Equiv.Perm (Fin m)` orders the columns of `M` in descending Euclidean `ℓ²` norm. -/
def IsColNormDescendingPerm {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (σ : Equiv.Perm (Fin m)) : Prop := Antitone fun j : Fin m ↦ colL2Norm M (σ j)

/-- Canonical column permutation sorting the columns of `M` in descending Euclidean `ℓ²` norm. -/
noncomputable def colNormDescPerm {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    Equiv.Perm (Fin m) := Tuple.sort (fun j : Fin m ↦ OrderDual.toDual (colL2Norm M j))

theorem isColNormDescendingPerm_colNormDescPerm {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    IsColNormDescendingPerm M (colNormDescPerm M) :=
  Tuple.monotone_sort (fun j : Fin m ↦ OrderDual.toDual (colL2Norm M j))

/-- Kept-column block `M¹ : Matrix (Fin n) (Fin k) ℝ` taking the first `k` columns under `σ`. -/
def zonotopeKeepCols {n m : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin m) ℝ)
    (σ : Equiv.Perm (Fin m)) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun i (j : Fin k) ↦ if h : j.1 < m then M i (σ ⟨j.1, h⟩) else 0

/-- Literal un-absoluted size-reduction operator `[M¹, M²]` with signed diagonal tail sums. -/
def zonotopeReduceRaw {n m : ℕ} (q : ℕ) (M : Matrix (Fin n) (Fin m) ℝ)
    (σ : Equiv.Perm (Fin m)) : Matrix (Fin n) (Fin (q - n) ⊕ Fin n) ℝ :=
  Matrix.fromCols (zonotopeKeepCols (q - n) M σ)
    (Matrix.diagonal fun i : Fin n ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ q - n ≤ j.1),
      M i (σ j))

/-- Combastel size-reduction operator with `k` kept columns under `σ` and `|·|` tail sums. -/
def zonotopeReduceKeep {n m : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin m) ℝ)
    (σ : Equiv.Perm (Fin m)) : Matrix (Fin n) (Fin k ⊕ Fin n) ℝ :=
  Matrix.fromCols (zonotopeKeepCols k M σ)
    (Matrix.diagonal fun i : Fin n ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k ≤ j.1),
      |M i (σ j)|)

theorem zonotopeReduceKeep_def {n m : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin m) ℝ)
    (σ : Equiv.Perm (Fin m)) :
    zonotopeReduceKeep k M σ = Matrix.fromCols (zonotopeKeepCols k M σ)
      (Matrix.diagonal fun i : Fin n ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k ≤ j.1),
        |M i (σ j)|) := rfl

/-- Repaired Combastel `q`-column size-reduction operator `↓_q(M)` using `colNormDescPerm M`. -/
noncomputable def zonotopeReduce {n m : ℕ} (q : ℕ) (M : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin (q - n) ⊕ Fin n) ℝ := zonotopeReduceKeep (q - n) M (colNormDescPerm M)

theorem zonotopeReduce_def {n m : ℕ} (q : ℕ) (M : Matrix (Fin n) (Fin m) ℝ) :
    zonotopeReduce q M = zonotopeReduceKeep (q - n) M (colNormDescPerm M) := rfl

theorem card_col_zonotopeReduce {n q : ℕ} (hq : n ≤ q) :
    Fintype.card (Fin (q - n) ⊕ Fin n) = q := by simp [Nat.sub_add_cancel hq]

private lemma sum_fin_keep_eq_sum_filter_lt {m k : ℕ} (g : Fin m → ℝ) :
    (∑ j : Fin k, if h : j.1 < m then g ⟨j.1, h⟩ else 0) =
      ∑ j' ∈ Finset.univ.filter (fun j' : Fin m ↦ j'.1 < k), g j' := by
  have hlhs : (∑ j : Fin k, if h : j.1 < m then g ⟨j.1, h⟩ else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < m),
        (if h : j.1 < m then g ⟨j.1, h⟩ else 0) := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    simp [show ¬ j.1 < m from fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)]
  rw [hlhs]; exact Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
    (fun j' hj' ↦ ⟨⟨j'.1, (Finset.mem_filter.mp hj').2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j'.isLt⟩, rfl⟩)
    (fun _ hj ↦ by simp [(Finset.mem_filter.mp hj).2])

@[simp, grind =] theorem rowL1Norm_zonotopeReduceKeep {n m : ℕ} (k : ℕ)
    (M : Matrix (Fin n) (Fin m) ℝ) (σ : Equiv.Perm (Fin m)) (i : Fin n) :
    (zonotopeReduceKeep k M σ).rowL1Norm i = M.rowL1Norm i := by
  rw [zonotopeReduceKeep, rowL1Norm_fromCols, rowL1Norm_diagonal]
  have hkeep : (zonotopeKeepCols k M σ).rowL1Norm i =
      ∑ j' ∈ Finset.univ.filter (fun j' : Fin m ↦ j'.1 < k), |M i (σ j')| := by
    rw [rowL1Norm_real_eq_sum_abs, ← sum_fin_keep_eq_sum_filter_lt (fun j' ↦ |M i (σ j')|)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [zonotopeKeepCols, Matrix.of_apply]; split_ifs <;> simp
  rw [hkeep, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  have hcompl : Finset.univ.filter (fun j : Fin m ↦ k ≤ j.1) =
      Finset.univ.filter (fun j : Fin m ↦ ¬ j.1 < k) := by ext j; simp [not_lt]
  rw [hcompl, Finset.sum_filter_add_sum_filter_not, Equiv.sum_comp σ (fun x ↦ |M i x|),
    rowL1Norm_real_eq_sum_abs]

@[simp, grind =] theorem rowL1Norm_zonotopeReduce {n m : ℕ} (q : ℕ)
    (M : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) :
    (zonotopeReduce q M).rowL1Norm i = M.rowL1Norm i :=
  rowL1Norm_zonotopeReduceKeep (q - n) M (colNormDescPerm M) i

@[simp, grind =] theorem zonotopeLowerBound_zonotopeReduce {n m : ℕ} (q : ℕ)
    (p : EuclideanSpace ℝ (Fin n)) (M : Matrix (Fin n) (Fin m) ℝ) :
    zonotopeLowerBound ⟨p, zonotopeReduce q M⟩ = zonotopeLowerBound ⟨p, M⟩ := by
  ext i; simp

@[simp, grind =] theorem zonotopeUpperBound_zonotopeReduce {n m : ℕ} (q : ℕ)
    (p : EuclideanSpace ℝ (Fin n)) (M : Matrix (Fin n) (Fin m) ℝ) :
    zonotopeUpperBound ⟨p, zonotopeReduce q M⟩ = zonotopeUpperBound ⟨p, M⟩ := by
  ext i; simp

/-- Combastel inclusion `⟨p, M⟩ ⊆ ⟨p, zonotopeReduceKeep k M σ⟩`. -/
theorem centeredZonotope_subset_zonotopeReduceKeep {n m : ℕ} (k : ℕ)
    (p : EuclideanSpace ℝ (Fin n)) (M : Matrix (Fin n) (Fin m) ℝ) (σ : Equiv.Perm (Fin m)) :
    (⟨p, M⟩ : Convex.CenteredZonotope (Fin n) (Fin m)).toSet ⊆
      (⟨p, zonotopeReduceKeep k M σ⟩ :
        Convex.CenteredZonotope (Fin n) (Fin k ⊕ Fin n)).toSet := by
  classical
  intro x hx; obtain ⟨β, hβ, rfl⟩ := Convex.CenteredZonotope.mem_toSet_iff.mp hx
  have hβ' := Convex.mem_unitBox_iff.mp hβ
  let d : Fin n → ℝ := fun i ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k ≤ j.1), |M i (σ j)|
  let r : Fin n → ℝ := fun i ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k ≤ j.1), M i (σ j) * β (σ j)
  have hr_le : ∀ i : Fin n, |r i| ≤ d i := fun i ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hβ' (σ j)) (abs_nonneg _)).trans_eq (mul_one _)
  let η₁ : Fin k → ℝ := fun j ↦ if h : j.1 < m then β (σ ⟨j.1, h⟩) else 0
  let η₂ : Fin n → ℝ := fun i ↦ if d i = 0 then 0 else r i / d i
  have hη : Sum.elim η₁ η₂ ∈ Convex.unitBox (Fin k ⊕ Fin n) :=
    Convex.mem_unitBox_iff.mpr fun idx ↦ by
      rcases idx with j | i
      · simp only [Sum.elim_inl, η₁]; split_ifs with h; exacts [hβ' (σ ⟨j.1, h⟩), by norm_num]
      · simp only [Sum.elim_inr, η₂]; split_ifs with hdi
        · norm_num
        · have hd_pos : 0 < d i :=
            lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Ne.symm hdi)
          rw [abs_div, abs_of_pos hd_pos]; exact (div_le_one hd_pos).mpr (hr_le i)
  refine Convex.CenteredZonotope.mem_toSet_iff.mpr ⟨Sum.elim η₁ η₂, hη, ?_⟩; ext i
  simp only [PiLp.add_apply, zonotopeReduceKeep, Matrix.fromCols_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr]; congr 1
  rw [Pi.add_apply, Matrix.mulVec_diagonal]
  have hhead : (zonotopeKeepCols k M σ *ᵥ η₁) i =
      ∑ j' ∈ Finset.univ.filter (fun j' : Fin m ↦ j'.1 < k), M i (σ j') * β (σ j') := by
    rw [Matrix.mulVec, dotProduct,
      ← sum_fin_keep_eq_sum_filter_lt (fun j' ↦ M i (σ j') * β (σ j'))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [zonotopeKeepCols, Matrix.of_apply, η₁]; split_ifs <;> simp
  have htail : d i * η₂ i = r i := by
    simp only [η₂]; split_ifs with hdi
    · have hr0 : r i = 0 := abs_nonpos_iff.mp (hdi ▸ hr_le i); rw [hdi, zero_mul, hr0]
    · exact mul_div_cancel₀ (r i) hdi
  rw [hhead, htail]
  have hcompl : Finset.univ.filter (fun j : Fin m ↦ k ≤ j.1) =
      Finset.univ.filter (fun j : Fin m ↦ ¬ j.1 < k) := by ext j; simp [not_lt]
  dsimp only [r]
  rw [hcompl, Finset.sum_filter_add_sum_filter_not, Equiv.sum_comp σ (fun j ↦ M i j * β j)]
  rfl

/-- Combastel size-reduction outer inclusion `⟨p, M⟩ ⊆ ⟨p, zonotopeReduce q M⟩`. -/
theorem centeredZonotope_subset_zonotopeReduce {n m : ℕ} (q : ℕ)
    (p : EuclideanSpace ℝ (Fin n)) (M : Matrix (Fin n) (Fin m) ℝ) :
    (⟨p, M⟩ : Convex.CenteredZonotope (Fin n) (Fin m)).toSet ⊆
      (⟨p, zonotopeReduce q M⟩ :
        Convex.CenteredZonotope (Fin n) (Fin (q - n) ⊕ Fin n)).toSet :=
  centeredZonotope_subset_zonotopeReduceKeep (q - n) p M (colNormDescPerm M)

/-- When `m ≤ q - n`, Combastel size reduction `zonotopeReduce q M` leaves `⟨p, M⟩` exact. -/
theorem centeredZonotope_zonotopeReduce_eq_of_le {n m q : ℕ} (hm : m ≤ q - n)
    (p : EuclideanSpace ℝ (Fin n)) (M : Matrix (Fin n) (Fin m) ℝ) :
    (⟨p, zonotopeReduce q M⟩ :
        Convex.CenteredZonotope (Fin n) (Fin (q - n) ⊕ Fin n)).toSet =
      (⟨p, M⟩ : Convex.CenteredZonotope (Fin n) (Fin m)).toSet := by
  refine Subset.antisymm ?_ (centeredZonotope_subset_zonotopeReduce q p M)
  intro x hx; obtain ⟨η, hη, rfl⟩ := Convex.CenteredZonotope.mem_toSet_iff.mp hx
  let σ : Equiv.Perm (Fin m) := colNormDescPerm M
  let β : Fin m → ℝ := fun j ↦ η (Sum.inl ⟨(σ.symm j).1, lt_of_lt_of_le (σ.symm j).isLt hm⟩)
  refine Convex.CenteredZonotope.mem_toSet_iff.mpr
    ⟨β, Convex.mem_unitBox_iff.mpr fun j ↦ Convex.mem_unitBox_iff.mp hη (Sum.inl _), ?_⟩
  ext i; simp only [PiLp.add_apply, zonotopeReduce, zonotopeReduceKeep, Matrix.fromCols_mulVec]
  congr 1; rw [Pi.add_apply, Matrix.mulVec_diagonal]
  have hfilt_empty : Finset.univ.filter (fun j : Fin m ↦ q - n ≤ j.1) = ∅ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    omega
  have hfilt_univ : Finset.univ.filter (fun j' : Fin m ↦ j'.1 < q - n) = Finset.univ := by
    ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have hhead : (zonotopeKeepCols (q - n) M σ *ᵥ (η ∘ Sum.inl)) i =
      ∑ j' : Fin m, M i (σ j') * η (Sum.inl ⟨j'.1, lt_of_lt_of_le j'.isLt hm⟩) := by
    rw [Matrix.mulVec, dotProduct, ← hfilt_univ,
      ← sum_fin_keep_eq_sum_filter_lt
        (fun j' ↦ M i (σ j') * η (Sum.inl ⟨j'.1, lt_of_lt_of_le j'.isLt hm⟩))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [zonotopeKeepCols, Matrix.of_apply, Function.comp_apply]; split_ifs <;> simp
  change (M *ᵥ β) i = (zonotopeKeepCols (q - n) M σ *ᵥ (η ∘ Sum.inl)) i +
    (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ q - n ≤ j.1), |M i (σ j)|) * (η ∘ Sum.inr) i
  rw [hfilt_empty, Finset.sum_empty, zero_mul, add_zero, hhead,
    Matrix.mulVec, dotProduct, ← Equiv.sum_comp σ (fun j ↦ M i j * β j)]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_; simp [β]

/-- `2 × 4` generator matrix with columns `(4, 0)`, `(3, 0)`, `(-2, 0)`, `(0, 1)`. -/
def erratumRawMatrix : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![4, 3, -2, 0], ![0, 0, 0, 1]]

/-- Point `(9, 0) ∈ ℝ²` witnessing non-inclusion under `zonotopeReduceRaw`. -/
def erratumRawPoint : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![9, 0]

/-- Strict column-norm descent `4 > 3 > 2 > 1` forces `1` as the unique descending permutation. -/
theorem eq_one_of_isColNormDescendingPerm_erratumRawMatrix
    {σ : Equiv.Perm (Fin 4)} (hσ : IsColNormDescendingPerm erratumRawMatrix σ) : σ = 1 := by
  have hsq : ∀ (j : Fin 4) (c : ℝ), 0 ≤ c → colL2Norm erratumRawMatrix j ^ 2 = c ^ 2 →
      colL2Norm erratumRawMatrix j = c :=
    fun j c hc h ↦ (sq_eq_sq₀ (colL2Norm_nonneg erratumRawMatrix j) hc).mp h
  have hc0 : colL2Norm erratumRawMatrix 0 = 4 :=
    hsq 0 4 (by positivity) (by
      rw [colL2Norm_sq, Fin.sum_univ_two]; norm_num [erratumRawMatrix])
  have hc1 : colL2Norm erratumRawMatrix 1 = 3 :=
    hsq 1 3 (by positivity) (by
      rw [colL2Norm_sq, Fin.sum_univ_two]; norm_num [erratumRawMatrix])
  have hc2 : colL2Norm erratumRawMatrix 2 = 2 :=
    hsq 2 2 (by positivity) (by
      rw [colL2Norm_sq, Fin.sum_univ_two]; norm_num [erratumRawMatrix])
  have hc3 : colL2Norm erratumRawMatrix 3 = 1 :=
    hsq 3 1 (by positivity) (by
      rw [colL2Norm_sq, Fin.sum_univ_two]; norm_num [erratumRawMatrix])
  have hstrict : StrictAnti (colL2Norm erratumRawMatrix) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> dsimp at hab ⊢ <;>
      first | exact absurd hab (by decide) | (simp only [hc0, hc1, hc2, hc3]; norm_num)
  have hmono : StrictMono σ := fun a b hab ↦ by
    by_contra hnot
    linarith [hstrict (lt_of_le_of_ne (not_lt.mp hnot) fun heq ↦ hab.ne (σ.injective heq.symm)),
      hσ hab.le]
  have h01 := hmono (by decide : (0 : Fin 4) < 1)
  have h12 := hmono (by decide : (1 : Fin 4) < 2)
  have h23 := hmono (by decide : (2 : Fin 4) < 3)
  have h3_lt : (σ 3).1 < 4 := (σ 3).isLt
  have h0 : σ 0 = 0 := Fin.ext (by omega)
  have h1 : σ 1 = 1 := Fin.ext (by omega)
  have h2 : σ 2 = 2 := Fin.ext (by omega)
  have h3 : σ 3 = 3 := Fin.ext (by omega)
  ext j; fin_cases j <;> simp [h0, h1, h2, h3]

theorem colNormDescPerm_erratumRawMatrix : colNormDescPerm erratumRawMatrix = 1 :=
  eq_one_of_isColNormDescendingPerm_erratumRawMatrix
    (isColNormDescendingPerm_colNormDescPerm erratumRawMatrix)

/-- Discrepancy witness (`n = 2 < q = 3 < m = 4`): `erratumRawMatrix` has unique descending
column-norm permutation `1`, yet `zonotopeReduceRaw` fails to enclose `⟨0, erratumRawMatrix⟩`. -/
theorem not_subset_centeredZonotope_zonotopeReduceRaw_fin2 :
    (∀ σ : Equiv.Perm (Fin 4), IsColNormDescendingPerm erratumRawMatrix σ → σ = 1) ∧
      erratumRawPoint ∈
        (⟨0, erratumRawMatrix⟩ : Convex.CenteredZonotope (Fin 2) (Fin 4)).toSet ∧
      erratumRawPoint ∉
        (⟨0, zonotopeReduceRaw 3 erratumRawMatrix
          (colNormDescPerm erratumRawMatrix)⟩ :
          Convex.CenteredZonotope (Fin 2) (Fin (3 - 2) ⊕ Fin 2)).toSet ∧
      ¬ ((⟨0, erratumRawMatrix⟩ : Convex.CenteredZonotope (Fin 2) (Fin 4)).toSet ⊆
          (⟨0, zonotopeReduceRaw 3 erratumRawMatrix
            (colNormDescPerm erratumRawMatrix)⟩ :
            Convex.CenteredZonotope (Fin 2) (Fin (3 - 2) ⊕ Fin 2)).toSet) := by
  have hmem :
      erratumRawPoint ∈ (⟨0,
        erratumRawMatrix⟩ : Convex.CenteredZonotope (Fin 2) (Fin 4)).toSet := by
    refine Convex.CenteredZonotope.mem_toSet_iff.mpr ⟨![1, 1, -1, 0],
      Convex.mem_unitBox_iff.mpr fun j ↦ by fin_cases j <;> norm_num, ?_⟩
    ext i; fin_cases i
    · simp [erratumRawPoint, erratumRawMatrix]; norm_num
    · simp [erratumRawPoint, erratumRawMatrix]
  have hnot : erratumRawPoint ∉
      (⟨0, zonotopeReduceRaw 3 erratumRawMatrix (colNormDescPerm erratumRawMatrix)⟩ :
        Convex.CenteredZonotope (Fin 2) (Fin (3 - 2) ⊕ Fin 2)).toSet := by
    rw [colNormDescPerm_erratumRawMatrix]; intro hm
    have hhi := euclidean_le_iff.mp (centeredZonotope_subset_Icc
      (⟨0, zonotopeReduceRaw 3 erratumRawMatrix 1⟩ :
        Convex.CenteredZonotope (Fin 2) (Fin (3 - 2) ⊕ Fin 2)) hm).2 0
    have hrow : (zonotopeReduceRaw 3 erratumRawMatrix 1).rowL1Norm 0 = 5 := by
      rw [zonotopeReduceRaw, rowL1Norm_fromCols, rowL1Norm_diagonal, rowL1Norm_real_eq_sum_abs,
        show Finset.univ.filter (fun j : Fin 4 ↦ 3 - 2 ≤ j.1) = {1, 2, 3} by decide]
      simp [zonotopeKeepCols, erratumRawMatrix]; norm_num
    have h9 : erratumRawPoint.ofLp 0 = 9 := rfl
    rw [h9, ofLp_zonotopeUpperBound, hrow] at hhi
    simp only [PiLp.zero_apply, zero_add] at hhi; linarith
  exact ⟨fun _ hσ ↦ eq_one_of_isColNormDescendingPerm_erratumRawMatrix hσ,
    hmem, hnot, fun hsub ↦ hnot (hsub hmem)⟩

end SizeReduction

/-! ### 4. Interval Matrix Extensions and Alamo's Zonotope Inclusion (`\label{lemma2}`) -/

section IntervalMatrixExtensions

/-- Rowwise radius `ℓ¹` sum `s_[M](i) = ‖IM.rad(i, :)‖₁` of an interval matrix `IM`. -/
noncomputable def intervalMatrixRowRadiusSum {n m : Type*} [Fintype m]
    (IM : NumericalAnalysis.IntervalMatrix n m) (i : n) : ℝ := IM.rad.rowL1Norm i

theorem intervalMatrixRowRadiusSum_def {n m : Type*} [Fintype m]
    (IM : NumericalAnalysis.IntervalMatrix n m) :
    intervalMatrixRowRadiusSum IM = IM.rad.rowL1Norm := rfl

@[simp, grind =] theorem intervalMatrixRowRadiusSum_apply {n m : Type*} [Fintype m]
    (IM : NumericalAnalysis.IntervalMatrix n m) (i : n) :
    intervalMatrixRowRadiusSum IM i = IM.rad.rowL1Norm i := rfl

theorem intervalMatrixRowRadiusSum_eq_sum {n m : Type*} [Fintype m]
    (IM : NumericalAnalysis.IntervalMatrix n m) (i : n) :
    intervalMatrixRowRadiusSum IM i = ∑ j : m, IM.rad i j := by
  rw [intervalMatrixRowRadiusSum_apply, rowL1Norm_real_eq_sum_abs]
  exact Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (IM.rad_nonneg i j)

/-- Diagonal radius-sum matrix `D^s_[M] = diag(s_[M])` of an interval matrix `IM`. -/
noncomputable def intervalMatrixRadiusDiag {n m : Type*} [Fintype m] [DecidableEq n]
    (IM : NumericalAnalysis.IntervalMatrix n m) : Matrix n n ℝ :=
  Matrix.diagonal (intervalMatrixRowRadiusSum IM)

theorem intervalMatrixRadiusDiag_def {n m : Type*} [Fintype m] [DecidableEq n]
    (IM : NumericalAnalysis.IntervalMatrix n m) :
    intervalMatrixRadiusDiag IM = Matrix.diagonal (intervalMatrixRowRadiusSum IM) := rfl

section MulRight

variable {n l m : Type*} [Fintype l]

/-- Right product `[A] B` of an interval matrix `IM` and point matrix `B` via Rump arithmetic. -/
noncomputable def intervalMatrixMulRight (IM : NumericalAnalysis.IntervalMatrix n l)
    (B : Matrix l m ℝ) : NumericalAnalysis.IntervalMatrix n m where
  lo := Matrix.of fun i j ↦ (IM.mid * B) i j - ∑ k : l, IM.rad i k * |B k j|
  hi := Matrix.of fun i j ↦ (IM.mid * B) i j + ∑ k : l, IM.rad i k * |B k j|
  le i j := by
    simp only [Matrix.of_apply]
    have hnn : 0 ≤ ∑ k : l, IM.rad i k * |B k j| :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (IM.rad_nonneg i k) (abs_nonneg _)
    linarith

theorem intervalMatrixMulRight_def (IM : NumericalAnalysis.IntervalMatrix n l)
    (B : Matrix l m ℝ) :
    intervalMatrixMulRight IM B =
      { lo := Matrix.of fun i j ↦ (IM.mid * B) i j - ∑ k : l, IM.rad i k * |B k j|
        hi := Matrix.of fun i j ↦ (IM.mid * B) i j + ∑ k : l, IM.rad i k * |B k j|
        le := (intervalMatrixMulRight IM B).le } := rfl

@[simp, grind =] theorem lo_intervalMatrixMulRight
    (IM : NumericalAnalysis.IntervalMatrix n l) (B : Matrix l m ℝ) (i : n) (j : m) :
    (intervalMatrixMulRight IM B).lo i j =
      (IM.mid * B) i j - ∑ k : l, IM.rad i k * |B k j| := rfl

@[simp, grind =] theorem hi_intervalMatrixMulRight
    (IM : NumericalAnalysis.IntervalMatrix n l) (B : Matrix l m ℝ) (i : n) (j : m) :
    (intervalMatrixMulRight IM B).hi i j =
      (IM.mid * B) i j + ∑ k : l, IM.rad i k * |B k j| := rfl

@[simp, grind =] theorem mid_intervalMatrixMulRight
    (IM : NumericalAnalysis.IntervalMatrix n l) (B : Matrix l m ℝ) :
    (intervalMatrixMulRight IM B).mid = IM.mid * B := by
  ext i j; simp only [NumericalAnalysis.IntervalMatrix.mid_apply, intervalMatrixMulRight,
    Matrix.of_apply]; linarith

/-- Soundness of `intervalMatrixMulRight`:
`IM.mem A` implies `(intervalMatrixMulRight IM B).mem (A * B)`. -/
theorem mem_intervalMatrixMulRight_of_mem {IM : NumericalAnalysis.IntervalMatrix n l}
    {A : Matrix n l ℝ} (hA : IM.mem A) (B : Matrix l m ℝ) :
    (intervalMatrixMulRight IM B).mem (A * B) := by
  rw [NumericalAnalysis.IntervalMatrix.mem_iff_abs_sub_mid_le_rad]; intro i j
  have hrad : (intervalMatrixMulRight IM B).rad i j = ∑ k : l, IM.rad i k * |B k j| := by
    simp only [NumericalAnalysis.IntervalMatrix.rad_apply, intervalMatrixMulRight,
      Matrix.of_apply]; linarith
  rw [mid_intervalMatrixMulRight, hrad]
  have hsub : (A * B) i j - (IM.mid * B) i j = ∑ k : l, (A i k - IM.mid i k) * B k j := by
    simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib, sub_mul]
  rw [hsub]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_right (IM.abs_sub_mid_le_rad hA i k) (abs_nonneg _)

private lemma exists_mem_mul_eq_mid_add_sign_rad
    (IM : NumericalAnalysis.IntervalMatrix n l) (B : Matrix l m ℝ) (s : ℝ) (hs : |s| = 1)
    (i : n) (j : m) :
    ∃ A, IM.mem A ∧ (A * B) i j = (IM.mid * B) i j + s * ∑ k : l, IM.rad i k * |B k j| := by
  classical
  let A : Matrix n l ℝ := Matrix.of fun r k ↦
    IM.mid r k + s * if 0 ≤ B k j then IM.rad r k else -IM.rad r k
  refine ⟨A, (IM.mem_iff_abs_sub_mid_le_rad A).mpr fun r k ↦ by
    simp only [A, Matrix.of_apply, add_sub_cancel_left, abs_mul, hs, one_mul]
    split_ifs <;> simp only [abs_neg, abs_of_nonneg (IM.rad_nonneg r k), le_rfl], ?_⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]; simp_rw [A, Matrix.of_apply, add_mul]
  rw [Finset.sum_add_distrib]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs with h
  · rw [abs_of_nonneg h]; ring
  · rw [abs_of_neg (lt_of_not_ge h)]; ring

/-- Entrywise upper tightness of `intervalMatrixMulRight IM B`. -/
theorem exists_mem_mul_eq_hi_intervalMatrixMulRight
    (IM : NumericalAnalysis.IntervalMatrix n l) (B : Matrix l m ℝ) (i : n) (j : m) :
    ∃ A, IM.mem A ∧ (A * B) i j = (intervalMatrixMulRight IM B).hi i j := by
  simpa [intervalMatrixMulRight] using exists_mem_mul_eq_mid_add_sign_rad IM B 1 (by norm_num) i j

/-- Entrywise lower tightness of `intervalMatrixMulRight IM B`. -/
theorem exists_mem_mul_eq_lo_intervalMatrixMulRight
    (IM : NumericalAnalysis.IntervalMatrix n l) (B : Matrix l m ℝ) (i : n) (j : m) :
    ∃ A, IM.mem A ∧ (A * B) i j = (intervalMatrixMulRight IM B).lo i j := by
  simpa [intervalMatrixMulRight, sub_eq_add_neg] using
    exists_mem_mul_eq_mid_add_sign_rad IM B (-1) (by norm_num) i j

end MulRight

section VertexHull

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Number `φ = #{(i, j) | IM.lo i j = IM.hi i j}` of degenerate entries in `IM`. -/
noncomputable def intervalMatrixEqualEntryCount
    (IM : NumericalAnalysis.IntervalMatrix n m) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : n × m ↦ IM.lo p.1 p.2 = IM.hi p.1 p.2)).card

/-- Finite set of vertex matrices `V` of `IM` with entries `V i j ∈ {IM.lo i j, IM.hi i j}`. -/
noncomputable def intervalMatrixVertexFinset
    (IM : NumericalAnalysis.IntervalMatrix n m) : Finset (Matrix n m ℝ) := by
  classical
  exact (Finset.univ.filter (fun p : n × m ↦ IM.lo p.1 p.2 ≠ IM.hi p.1 p.2)).powerset.image
    (fun t ↦ Matrix.of fun i j ↦ if (i, j) ∈ t then IM.hi i j else IM.lo i j)

@[simp, grind =] theorem mem_intervalMatrixVertexFinset_iff
    {IM : NumericalAnalysis.IntervalMatrix n m} {V : Matrix n m ℝ} :
    V ∈ intervalMatrixVertexFinset IM ↔ ∀ i j, V i j = IM.lo i j ∨ V i j = IM.hi i j := by
  classical
  unfold intervalMatrixVertexFinset
  simp only [Finset.mem_image, Finset.mem_powerset]
  refine ⟨fun ⟨t, _, h⟩ i j ↦ ?_, fun hV ↦
    ⟨(Finset.univ.filter (fun p : n × m ↦ IM.lo p.1 p.2 ≠ IM.hi p.1 p.2)).filter
      fun p ↦ V p.1 p.2 = IM.hi p.1 p.2, Finset.filter_subset _ _, Matrix.ext fun i j ↦ ?_⟩⟩
  · rw [← h, Matrix.of_apply]; split_ifs; exacts [Or.inr rfl, Or.inl rfl]
  · simp only [Matrix.of_apply, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hmem
    · exact hmem.2.symm
    · rcases hV i j with hlo | hhi
      · exact hlo.symm
      · by_cases hne : IM.lo i j = IM.hi i j
        · exact hne.trans hhi.symm
        · exact absurd ⟨hne, hhi⟩ hmem

/-- Every vertex matrix in `intervalMatrixVertexFinset IM` belongs to `IM`. -/
theorem mem_of_mem_intervalMatrixVertexFinset
    {IM : NumericalAnalysis.IntervalMatrix n m} {V : Matrix n m ℝ}
    (hV : V ∈ intervalMatrixVertexFinset IM) : IM.mem V := fun i j ↦ by
  rcases mem_intervalMatrixVertexFinset_iff.mp hV i j with hlo | hhi
  · rw [hlo]; exact ⟨le_rfl, IM.le i j⟩
  · rw [hhi]; exact ⟨IM.le i j, le_rfl⟩

/-- Exact cardinality `2 ^ (|n| * |m| - φ)` of `intervalMatrixVertexFinset IM`. -/
theorem card_intervalMatrixVertexFinset (IM : NumericalAnalysis.IntervalMatrix n m) :
    (intervalMatrixVertexFinset IM).card =
      2 ^ (Fintype.card n * Fintype.card m - intervalMatrixEqualEntryCount IM) := by
  classical
  have hcard : (Finset.univ.filter (fun p : n × m ↦ IM.lo p.1 p.2 ≠ IM.hi p.1 p.2)).card =
      Fintype.card n * Fintype.card m - intervalMatrixEqualEntryCount IM := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (n × m))) (fun p : n × m ↦ IM.lo p.1 p.2 = IM.hi p.1 p.2)
    rw [Finset.card_univ, Fintype.card_prod] at hsum
    simp only [ne_eq, intervalMatrixEqualEntryCount] at hsum ⊢; omega
  unfold intervalMatrixVertexFinset
  rw [Finset.card_image_of_injOn, Finset.card_powerset, hcard]
  intro t₁ ht₁ t₂ ht₂ h_eq; ext ⟨i, j⟩
  by_cases hne : (i, j) ∈ Finset.univ.filter (fun p : n × m ↦ IM.lo p.1 p.2 ≠ IM.hi p.1 p.2)
  · have h_entry := congrFun (congrFun h_eq i) j
    simp only [Matrix.of_apply] at h_entry
    have hlo_ne_hi : IM.lo i j ≠ IM.hi i j := (Finset.mem_filter.mp hne).2
    by_cases h1 : (i, j) ∈ t₁ <;> by_cases h2 : (i, j) ∈ t₂ <;> simp_all
  · exact iff_of_false (fun h ↦ hne (Finset.mem_powerset.mp ht₁ h))
      (fun h ↦ hne (Finset.mem_powerset.mp ht₂ h))

/-- Square specialization `(intervalMatrixVertexFinset IM).card = 2 ^ (|n| ^ 2 - φ)`. -/
theorem card_intervalMatrixVertexFinset_sq (IM : NumericalAnalysis.IntervalMatrix n n) :
    (intervalMatrixVertexFinset IM).card =
      2 ^ (Fintype.card n ^ 2 - intervalMatrixEqualEntryCount IM) := by
  rw [card_intervalMatrixVertexFinset, sq]

/-- Minkowski-Weyl equivalence: `IM.mem J ↔ J ∈ convexHull ℝ (intervalMatrixVertexFinset IM)`. -/
theorem intervalMatrix_mem_iff_mem_convexHull_vertexFinset
    {IM : NumericalAnalysis.IntervalMatrix n m} {J : Matrix n m ℝ} :
    IM.mem J ↔ J ∈ convexHull ℝ (intervalMatrixVertexFinset IM : Set (Matrix n m ℝ)) := by
  classical
  refine ⟨fun hJ ↦ ?_, fun hconv ↦
    convexHull_min (t := {M : Matrix n m ℝ | IM.mem M})
      (fun _ hV ↦ mem_of_mem_intervalMatrixVertexFinset hV)
      (fun A hA B hB a b ha hb hab i j ↦ ?_) hconv⟩
  · set S := Finset.univ.filter (fun p : n × m ↦ IM.lo p.1 p.2 ≠ IM.hi p.1 p.2)
    let gen : n × m → Matrix n m ℝ := fun p ↦
      Matrix.of fun i j ↦ if (i, j) = p then IM.hi p.1 p.2 - IM.lo p.1 p.2 else 0
    let c : n × m → ℝ := fun p ↦
      if p ∈ S then (J p.1 p.2 - IM.lo p.1 p.2) / (IM.hi p.1 p.2 - IM.lo p.1 p.2) else 0
    have hc : ∀ p ∈ S, 0 ≤ c p ∧ c p ≤ 1 := fun p hp ↦ by
      have hpos := sub_pos.mpr (lt_of_le_of_ne (IM.le p.1 p.2) (Finset.mem_filter.mp hp).2)
      simp only [c, hp, ↓reduceIte]
      exact ⟨div_nonneg (sub_nonneg.mpr (hJ p.1 p.2).1) hpos.le,
        (div_le_one hpos).mpr (sub_le_sub_right (hJ p.1 p.2).2 _)⟩
    have hzon : J - IM.lo ∈ Convex.zonotope S gen := by
      refine Convex.mem_zonotope_iff.mpr ⟨c, hc, Matrix.ext fun i j ↦ ?_⟩
      rw [Matrix.sum_apply, Matrix.sub_apply]; simp_rw [Matrix.smul_apply, gen, Matrix.of_apply,
        smul_eq_mul]
      by_cases hij : (i, j) ∈ S
      · rw [Finset.sum_eq_single (i, j)]
        · simp only [↓reduceIte, c, hij]
          exact div_mul_cancel₀ _ (sub_ne_zero.mpr (Finset.mem_filter.mp hij).2.symm)
        · intro p _ hp; simp [Ne.symm hp]
        · intro hnot; exact absurd hij hnot
      · rw [Finset.sum_eq_zero fun p hp ↦ by simp [show (i, j) ≠ p from fun h ↦ hij (h ▸ hp)]]
        have heq : IM.lo i j = IM.hi i j := by
          by_contra hne; exact hij (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        linarith [(hJ i j).1, (hJ i j).2]
    rw [Convex.zonotope_eq_convexHull_subsetSums] at hzon
    have hvadd : J ∈ IM.lo +ᵥ convexHull ℝ (Convex.subsetSums S gen) := ⟨J - IM.lo, hzon, by simp⟩
    rw [← convexHull_vadd] at hvadd; refine convexHull_mono ?_ hvadd
    rintro _ ⟨_, ⟨t, _, rfl⟩, rfl⟩; simp only [Finset.mem_coe, mem_intervalMatrixVertexFinset_iff]
    intro i j; rw [vadd_eq_add, Matrix.add_apply, Matrix.sum_apply]; simp_rw [gen, Matrix.of_apply]
    by_cases hij : (i, j) ∈ t
    · rw [Finset.sum_eq_single (i, j)]
      · simp
      · intro p _ hp; simp [Ne.symm hp]
      · intro hnot; exact absurd hij hnot
    · rw [Finset.sum_eq_zero fun p hp ↦ by simp [show (i, j) ≠ p from fun h ↦ hij (h ▸ hp)],
        add_zero]; exact Or.inl rfl
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact ⟨(by rw [← add_mul, hab, one_mul] : a * IM.lo i j + b * IM.lo i j = IM.lo i j) ▸
        add_le_add (mul_le_mul_of_nonneg_left (hA i j).1 ha)
          (mul_le_mul_of_nonneg_left (hB i j).1 hb),
      (add_le_add (mul_le_mul_of_nonneg_left (hA i j).2 ha)
        (mul_le_mul_of_nonneg_left (hB i j).2 hb)).trans_eq (by rw [← add_mul, hab, one_mul])⟩

/-- Explicit convex-combination vertex representation of `IM.mem J` (`\label{eq39}`). -/
theorem intervalMatrix_mem_iff_exists_convex_combination_vertexFinset
    {IM : NumericalAnalysis.IntervalMatrix n m} {J : Matrix n m ℝ} :
    IM.mem J ↔ ∃ τ : Matrix n m ℝ → ℝ,
      (∀ V ∈ intervalMatrixVertexFinset IM, 0 ≤ τ V) ∧
      (∑ V ∈ intervalMatrixVertexFinset IM, τ V = 1) ∧
      J = ∑ V ∈ intervalMatrixVertexFinset IM, τ V • V := by
  rw [intervalMatrix_mem_iff_mem_convexHull_vertexFinset, Finset.convexHull_eq]
  refine exists_congr fun τ ↦ and_congr_right fun _ ↦ and_congr_right fun hsum ↦ ?_
  rw [Finset.centerMass, hsum, inv_one, one_smul]; simp [eq_comm]

end VertexHull

section ZonotopeInclusion

/-- Family of zonotopes `p ⊕ [M] B^m = ⋃_{M ∈ IM} ⟨p, M⟩` generated by an interval matrix `IM`. -/
def intervalZonotopeFamily {n m : Type*} [Fintype m] (p : EuclideanSpace ℝ n)
    (IM : NumericalAnalysis.IntervalMatrix n m) : Set (EuclideanSpace ℝ n) :=
  {x | ∃ M, IM.mem M ∧ x ∈ (⟨p, M⟩ : Convex.CenteredZonotope n m).toSet}

theorem intervalZonotopeFamily_def {n m : Type*} [Fintype m] (p : EuclideanSpace ℝ n)
    (IM : NumericalAnalysis.IntervalMatrix n m) :
    intervalZonotopeFamily p IM =
      {x | ∃ M, IM.mem M ∧ x ∈ (⟨p, M⟩ : Convex.CenteredZonotope n m).toSet} := rfl

@[simp, grind =] theorem mem_intervalZonotopeFamily_iff {n m : Type*} [Fintype m]
    {p : EuclideanSpace ℝ n} {IM : NumericalAnalysis.IntervalMatrix n m}
    {x : EuclideanSpace ℝ n} :
    x ∈ intervalZonotopeFamily p IM ↔
      ∃ M, IM.mem M ∧ x ∈ (⟨p, M⟩ : Convex.CenteredZonotope n m).toSet := Iff.rfl

/-- Alamo zonotope outer inclusion `⋄X = ⟨p, [D^c_[M], D^s_[M]]⟩` (`\label{eq10}`). -/
noncomputable def zonotopeInclusion {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (p : EuclideanSpace ℝ n) (IM : NumericalAnalysis.IntervalMatrix n m) :
    Set (EuclideanSpace ℝ n) :=
  (⟨p, Matrix.fromCols IM.mid (intervalMatrixRadiusDiag IM)⟩ :
    Convex.CenteredZonotope n (m ⊕ n)).toSet

theorem zonotopeInclusion_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (p : EuclideanSpace ℝ n) (IM : NumericalAnalysis.IntervalMatrix n m) :
    zonotopeInclusion p IM =
      (⟨p, Matrix.fromCols IM.mid (intervalMatrixRadiusDiag IM)⟩ :
        Convex.CenteredZonotope n (m ⊕ n)).toSet := rfl

/-- Alamo's zonotope inclusion (`\label{lemma2}`, `\label{eq10}`):
`intervalZonotopeFamily p IM ⊆ zonotopeInclusion p IM`. -/
theorem intervalZonotopeFamily_subset_zonotopeInclusion {n m : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] (p : EuclideanSpace ℝ n)
    (IM : NumericalAnalysis.IntervalMatrix n m) :
    intervalZonotopeFamily p IM ⊆ zonotopeInclusion p IM := by
  rintro x ⟨M, hM, hx⟩
  obtain ⟨β, hβ, rfl⟩ := Convex.CenteredZonotope.mem_toSet_iff.mp hx
  have hβ' := Convex.mem_unitBox_iff.mp hβ
  rw [zonotopeInclusion]
  have hsum : (⟨p, Matrix.fromCols IM.mid (intervalMatrixRadiusDiag IM)⟩ :
      Convex.CenteredZonotope n (m ⊕ n)) =
      (⟨p, IM.mid⟩ : Convex.CenteredZonotope n m).minkowskiSum
        (⟨0, intervalMatrixRadiusDiag IM⟩ : Convex.CenteredZonotope n n) := by
    ext <;> simp
  rw [hsum, Convex.CenteredZonotope.toSet_minkowskiSum]
  let z : EuclideanSpace ℝ n := WithLp.toLp 2 ((M - IM.mid) *ᵥ β)
  have hz_mem : z ∈ (⟨0, intervalMatrixRadiusDiag IM⟩ : Convex.CenteredZonotope n n).toSet := by
    let sVec : EuclideanSpace ℝ n := WithLp.toLp 2 (intervalMatrixRowRadiusSum IM)
    have hs_nn : 0 ≤ sVec := euclidean_le_iff.mpr fun i ↦ IM.rad.rowL1Norm_nonneg i
    have hdiag : intervalMatrixRadiusDiag IM = Matrix.diagonal sVec.ofLp := rfl
    rw [hdiag, ← abs_le_iff_mem_centeredZonotope_zero_diagonal hs_nn, euclidean_abs_le_iff]
    intro i; change |z.ofLp i| ≤ intervalMatrixRowRadiusSum IM i
    rw [intervalMatrixRowRadiusSum_eq_sum IM i]
    simp only [z, Matrix.mulVec, dotProduct, Matrix.sub_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    calc |M i j - IM.mid i j| * |β j|
        ≤ IM.rad i j * 1 := mul_le_mul (IM.abs_sub_mid_le_rad hM i j) (hβ' j)
          (abs_nonneg _) (IM.rad_nonneg i j)
      _ = IM.rad i j := mul_one _
  refine ⟨p + WithLp.toLp 2 (IM.mid *ᵥ β),
    Convex.CenteredZonotope.mem_toSet_iff.mpr ⟨β, hβ, rfl⟩, z, hz_mem, ?_⟩
  ext i; simp only [z, PiLp.add_apply, Matrix.sub_mulVec, Pi.sub_apply]; ring

end ZonotopeInclusion

end IntervalMatrixExtensions

end Papers.arxiv_2509_16000
