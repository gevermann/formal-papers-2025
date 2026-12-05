module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Projesh Nath Choudhury, Krushnachandra
   Panigrahy, "Positivity of GCD tensors and their determinants", arXiv:2506.24053,
   https://arxiv.org/abs/2506.24053, DOI: https://doi.org/10.1016/j.laa.2025.11.007. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.StructuredTensor.CompletelyPositive
public import PaperLib.NumberTheory.ArithmeticFunction.SmithDeterminant

/-!
# Definitions and Incidence Foundations (`arXiv:2506.24053v2`)

Foundational carriers, divisibility incidence matrices, GCD-closed finite sets, and Bhat's
generalized Euler totient function for Choudhury–Panigrahy, *Positivity of GCD tensors and their
determinants* (`arXiv:2506.24053v2`).

## Main declarations

* `natGcdTensor`, `gcdTensor`: integer and real $m$-th order $n$-dimensional GCD tensors
  $\mathcal{T}_{[S]}$ on a tuple $s : \mathrm{Fin}\,n \to \mathbb{N}$, with symmetry, positivity,
  constant-index evaluation, and order-2 bridge `toMatrix_gcdTensor` to `Matrix.gcdMatrix`.
* `dvdRectMatrix`: rectangular $n \times l$ divisibility incidence matrix
  $e_{ij} = \mathbf{1}_{f_j \mid s_i}$, unit lower triangularity and determinant $1$ for strictly
  increasing positive tuples (`isLowerTriangular_dvdRectMatrix_self_of_strictMono`,
  `det_dvdRectMatrix_self_of_strictMono`), and full column span `span_cols_dvdRectMatrix_eq_top`.
* `IsGcdClosed`, `genTotient`: GCD-closed finite subsets of $\mathbb{N}$, factor-closed inclusion
  and strictness witness (`IsFactorClosed.isGcdClosed`, `exists_isGcdClosed_not_isFactorClosed`),
  strong-recursion generalized Euler totient $\Psi_S$, divisor-sum identity
  `sum_genTotient_filter_dvd`, factor-closed specialization
  `genTotient_eq_totient_of_isFactorClosed`, and Bhat's positivity theorem
  `IsGcdClosed.genTotient_pos`.

## Source correspondence

* `GCD-tensor-v9.tex` (`arXiv:2506.24053v2`):
  - Definition 1.1 (`\label{def:gcdtnsr2}`, lines 98–107): `natGcdTensor`, `gcdTensor`,
    `toMatrix_gcdTensor`, and Mathlib's `Nat.totient`.
  - Equation `\eqref{matrixE}` and column-span proof (Section 2, lines 177–213): `dvdRectMatrix`,
    `isLowerTriangular_dvdRectMatrix_self_of_strictMono`, `det_dvdRectMatrix_self_of_strictMono`,
    `span_cols_dvdRectMatrix_eq_top`, `mem_Icc_one_sup_of_pos`.
  - Definition 2.3 & Remark 2.4 (Section 2, lines 268–285): `IsGcdClosed`,
    `IsFactorClosed.isGcdClosed`, `isGcdClosed_singleton_two`,
    `exists_isGcdClosed_not_isFactorClosed`, `genTotient`, `genTotient_eq_sub`,
    `sum_genTotient_filter_dvd`, `genTotient_eq_totient_of_isFactorClosed`,
    `IsGcdClosed.genTotient_pos`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2506_24053

/-! ### Section 1: Integer and real GCD tensors (Definition 1.1) -/


/-- Integer-valued $m$-th order $n$-dimensional GCD tensor on `s : Fin n → ℕ`, with entry
`gcd_{k : Fin m} s (idx k)` (empty `gcd` equal to `0` when `m = 0`). -/
def natGcdTensor (m : ℕ) {n : ℕ} (s : Fin n → ℕ) : CubicTensor m n ℕ :=
  fun idx ↦ (Finset.univ : Finset (Fin m)).gcd fun k ↦ s (idx k)

theorem natGcdTensor_def (m : ℕ) {n : ℕ} (s : Fin n → ℕ) :
    natGcdTensor m s = fun idx ↦ (Finset.univ : Finset (Fin m)).gcd fun k ↦ s (idx k) := rfl

@[simp, grind =] theorem natGcdTensor_apply (m : ℕ) {n : ℕ} (s : Fin n → ℕ)
    (idx : Fin m → Fin n) :
    natGcdTensor m s idx = (Finset.univ : Finset (Fin m)).gcd fun k ↦ s (idx k) := rfl

/-- Universal divisibility property of `natGcdTensor`: `d` divides `natGcdTensor m s idx` iff `d`
divides `s (idx k)` for every mode `k : Fin m`. -/
theorem dvd_natGcdTensor_iff {m n : ℕ} {s : Fin n → ℕ} {idx : Fin m → Fin n} {d : ℕ} :
    d ∣ natGcdTensor m s idx ↔ ∀ k : Fin m, d ∣ s (idx k) := by
  simp [natGcdTensor_apply, Finset.dvd_gcd_iff]

/-- Every entry of `natGcdTensor m s` divides each coordinate value `s (idx k)`. -/
theorem natGcdTensor_dvd {m n : ℕ} (s : Fin n → ℕ) (idx : Fin m → Fin n) (k : Fin m) :
    natGcdTensor m s idx ∣ s (idx k) :=
  dvd_natGcdTensor_iff.mp dvd_rfl k

/-- For `1 ≤ m` and positive `s`, every entry of `natGcdTensor m s` is strictly positive. -/
theorem natGcdTensor_pos {m n : ℕ} (hm : 1 ≤ m) {s : Fin n → ℕ} (hs : ∀ i, 0 < s i)
    (idx : Fin m → Fin n) : 0 < natGcdTensor m s idx := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  have hdvd := natGcdTensor_dvd s idx ⟨0, hm⟩
  rw [h0] at hdvd
  exact (hs (idx ⟨0, hm⟩)).ne' (Nat.eq_zero_of_zero_dvd hdvd)

/-- On a constant multi-index `fun _ ↦ i` with `1 ≤ m`, `natGcdTensor m s` evaluates to `s i`. -/
theorem natGcdTensor_apply_const {m n : ℕ} (hm : 1 ≤ m) (s : Fin n → ℕ) (i : Fin n) :
    natGcdTensor m s (fun _ ↦ i) = s i :=
  Nat.dvd_antisymm (natGcdTensor_dvd s (fun _ ↦ i) ⟨0, hm⟩)
    (dvd_natGcdTensor_iff.mpr fun _ ↦ dvd_rfl)

/-- `natGcdTensor m s` is symmetric under all mode permutations. -/
theorem isSymmetric_natGcdTensor (m : ℕ) {n : ℕ} (s : Fin n → ℕ) :
    (natGcdTensor m s).IsSymmetric := by
  rw [CubicTensor.isSymmetric_iff]; intro π idx
  exact Nat.dvd_antisymm
    (dvd_natGcdTensor_iff.mpr fun k ↦ by
      simpa using natGcdTensor_dvd s (idx ∘ π) (π.symm k))
    (dvd_natGcdTensor_iff.mpr fun k ↦ natGcdTensor_dvd s idx (π k))

/-- Order-2 specialization of `natGcdTensor`: `natGcdTensor 2 s ![i, j] = (s i).gcd (s j)`. -/
theorem natGcdTensor_two_apply {n : ℕ} (s : Fin n → ℕ) (i j : Fin n) :
    natGcdTensor 2 s ![i, j] = (s i).gcd (s j) := by
  refine Nat.dvd_antisymm ?_ ?_
  · exact Nat.dvd_gcd (natGcdTensor_dvd s ![i, j] 0) (natGcdTensor_dvd s ![i, j] 1)
  · rw [dvd_natGcdTensor_iff]; intro k
    fin_cases k
    · exact Nat.gcd_dvd_left (s i) (s j)
    · exact Nat.gcd_dvd_right (s i) (s j)

/-- Real-valued $m$-th order $n$-dimensional GCD tensor $\mathcal{T}_{[S]} \in \mathbb{R}^{[m,n]}$
(Definition 1.1(i)), with entries `(natGcdTensor m s idx : ℝ)`. -/
def gcdTensor (m : ℕ) {n : ℕ} (s : Fin n → ℕ) : CubicTensor m n ℝ :=
  fun idx ↦ (natGcdTensor m s idx : ℝ)

theorem gcdTensor_def (m : ℕ) {n : ℕ} (s : Fin n → ℕ) :
    gcdTensor m s = fun idx ↦ (natGcdTensor m s idx : ℝ) := rfl

@[simp, grind =] theorem gcdTensor_apply (m : ℕ) {n : ℕ} (s : Fin n → ℕ)
    (idx : Fin m → Fin n) :
    gcdTensor m s idx = (natGcdTensor m s idx : ℝ) := rfl

/-- `gcdTensor m s` is obtained from `natGcdTensor m s` via `entryMap Nat.cast`. -/
theorem gcdTensor_eq_entryMap_natCast (m : ℕ) {n : ℕ} (s : Fin n → ℕ) :
    gcdTensor m s = (natGcdTensor m s).entryMap (fun k : ℕ ↦ (k : ℝ)) := rfl

/-- Every GCD tensor `gcdTensor m s` is symmetric. -/
theorem isSymmetric_gcdTensor (m : ℕ) {n : ℕ} (s : Fin n → ℕ) : (gcdTensor m s).IsSymmetric :=
  (isSymmetric_natGcdTensor m s).entryMap _

/-- Every entry of `gcdTensor m s` is nonnegative. -/
theorem gcdTensor_apply_nonneg (m : ℕ) {n : ℕ} (s : Fin n → ℕ) (idx : Fin m → Fin n) :
    0 ≤ gcdTensor m s idx :=
  Nat.cast_nonneg _

/-- For `1 ≤ m` and positive `s`, every entry of `gcdTensor m s` is strictly positive. -/
theorem gcdTensor_apply_pos {m n : ℕ} (hm : 1 ≤ m) {s : Fin n → ℕ} (hs : ∀ i, 0 < s i)
    (idx : Fin m → Fin n) : 0 < gcdTensor m s idx :=
  Nat.cast_pos.mpr (natGcdTensor_pos hm hs idx)

/-- On a constant multi-index `fun _ ↦ i` with `1 ≤ m`, `gcdTensor m s` evaluates to `(s i : ℝ)`. -/
theorem gcdTensor_apply_const {m n : ℕ} (hm : 1 ≤ m) (s : Fin n → ℕ) (i : Fin n) :
    gcdTensor m s (fun _ ↦ i) = (s i : ℝ) := by
  rw [gcdTensor_apply, natGcdTensor_apply_const hm]

/-- Order-2 bridge: `(gcdTensor 2 s).toMatrix` coincides with `Matrix.gcdMatrix` from
`PaperLib.NumberTheory.ArithmeticFunction.SmithDeterminant`. -/
theorem toMatrix_gcdTensor {n : ℕ} (s : Fin n → ℕ) :
    (gcdTensor 2 s).toMatrix = Matrix.gcdMatrix (fun k : ℕ ↦ (k : ℝ)) s := by
  ext i j
  rw [CubicTensor.toMatrix_apply, gcdTensor_apply, Matrix.gcdMatrix_apply, natGcdTensor_two_apply]


/-! ### Section 2: Rectangular divisibility incidence matrix and full column span -/


/-- Rectangular $n \times l$ divisibility incidence matrix $E = (e_{ij})$ (`\eqref{matrixE}`), with
entry `1` when `f j ∣ s i` and `0` otherwise. -/
def dvdRectMatrix (R : Type*) [Zero R] [One R] {n l : ℕ} (s : Fin n → ℕ) (f : Fin l → ℕ) :
    Matrix (Fin n) (Fin l) R :=
  Matrix.of fun i j ↦ if f j ∣ s i then 1 else 0

theorem dvdRectMatrix_def (R : Type*) [Zero R] [One R] {n l : ℕ} (s : Fin n → ℕ)
    (f : Fin l → ℕ) :
    dvdRectMatrix R s f = Matrix.of fun i j ↦ if f j ∣ s i then 1 else 0 := rfl

@[simp, grind =] theorem dvdRectMatrix_apply (R : Type*) [Zero R] [One R] {n l : ℕ}
    (s : Fin n → ℕ) (f : Fin l → ℕ) (i : Fin n) (j : Fin l) :
    dvdRectMatrix R s f i j = if f j ∣ s i then 1 else 0 := rfl

/-- Over `ℝ`, every entry of `dvdRectMatrix ℝ s f` is nonnegative. -/
theorem dvdRectMatrix_nonneg {n l : ℕ} (s : Fin n → ℕ) (f : Fin l → ℕ) (i : Fin n) (j : Fin l) :
    0 ≤ dvdRectMatrix ℝ s f i j := by
  simp only [dvdRectMatrix_apply]; split_ifs <;> norm_num

/-- Evaluating `symOuterPow m` of the `k`-th column of `dvdRectMatrix R s f` at `idx` yields the
indicator of `f k ∣ natGcdTensor m s idx`. -/
theorem symOuterPow_col_dvdRectMatrix {m n l : ℕ} {R : Type*} [CommSemiring R]
    (s : Fin n → ℕ) (f : Fin l → ℕ) (k : Fin l) (idx : Fin m → Fin n) :
    CubicTensor.symOuterPow m (fun i ↦ dvdRectMatrix R s f i k) idx =
      if f k ∣ natGcdTensor m s idx then 1 else 0 := by
  simp only [CubicTensor.symOuterPow_apply, dvdRectMatrix_apply]
  split_ifs with hall
  · exact Finset.prod_eq_one fun t _ ↦ by simp [dvd_natGcdTensor_iff.mp hall t]
  · rw [dvd_natGcdTensor_iff] at hall; push Not at hall
    obtain ⟨t, ht⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])

/-- For a strictly increasing tuple `s : Fin n → ℕ` of positive integers, the square divisibility
matrix `dvdRectMatrix R s s` is lower triangular. -/
theorem isLowerTriangular_dvdRectMatrix_self_of_strictMono {R : Type*} [Zero R] [One R] {n : ℕ}
    {s : Fin n → ℕ} (hs_mono : StrictMono s) (hs_pos : ∀ i, 0 < s i) :
    (dvdRectMatrix R s s).IsLowerTriangular := fun i j hij ↦ by
  change i < j at hij
  rw [dvdRectMatrix_apply, ite_eq_right_iff]
  intro hdiv
  exact absurd (Nat.le_of_dvd (hs_pos i) hdiv) (not_le_of_gt (hs_mono hij))

/-- Over any commutative ring `R`, for a strictly increasing positive tuple `s : Fin n → ℕ`, the
square divisibility incidence matrix `dvdRectMatrix R s s` is unit lower triangular with
`det = 1`. -/
theorem det_dvdRectMatrix_self_of_strictMono {R : Type*} [CommRing R] {n : ℕ} {s : Fin n → ℕ}
    (hs_mono : StrictMono s) (hs_pos : ∀ i, 0 < s i) :
    (dvdRectMatrix R s s).det = 1 := by
  have hup : (dvdRectMatrix R s s)ᵀ.IsUpperTriangular := fun i j hij ↦
    isLowerTriangular_dvdRectMatrix_self_of_strictMono hs_mono hs_pos hij
  rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hup]
  simp

private lemma exists_perm_strictMono {n : ℕ} {s : Fin n → ℕ} (hs_inj : Function.Injective s) :
    ∃ σ : Equiv.Perm (Fin n), StrictMono (s ∘ σ) := by
  let S : Finset ℕ := Finset.univ.image s
  have hcard : S.card = n := by rw [Finset.card_image_of_injective _ hs_inj, Finset.card_fin]
  let iso : Fin n ≃o S := S.orderIsoOfFin hcard
  let eS : Fin n ≃ S := Equiv.ofBijective
    (fun i ↦ ⟨s i, Finset.mem_image_of_mem s (Finset.mem_univ i)⟩)
    ⟨fun i j h ↦ hs_inj (Subtype.ext_iff.mp h), fun ⟨y, hy⟩ ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨i, rfl⟩⟩
  let σ : Equiv.Perm (Fin n) := iso.toEquiv.trans eS.symm
  have hval (a : Fin n) : s (σ a) = (iso a).val := by
    change (eS (eS.symm (iso a))).val = (iso a).val
    rw [Equiv.apply_symm_apply]
  refine ⟨σ, fun a b hab ↦ ?_⟩
  simp only [Function.comp_apply, hval]
  exact iso.strictMono hab

/-- **Full column-span theorem for `dvdRectMatrix`** (Section 2, lines 182–200): if
`s : Fin n → ℕ` consists of `n` distinct positive integers contained in `Set.range f`, then the
columns of `dvdRectMatrix ℝ s f` span `Fin n → ℝ`. -/
theorem span_cols_dvdRectMatrix_eq_top {n l : ℕ} {s : Fin n → ℕ} (hs_inj : Function.Injective s)
    (hs_pos : ∀ i, 0 < s i) {f : Fin l → ℕ} (hsub : ∀ i : Fin n, s i ∈ Set.range f) :
    Submodule.span ℝ (Set.range fun k : Fin l ↦ fun i : Fin n ↦ dvdRectMatrix ℝ s f i k) = ⊤ := by
  obtain ⟨σ, hσ_mono⟩ := exists_perm_strictMono hs_inj
  choose g hg using fun b : Fin n ↦ hsub (σ b)
  let M : Matrix (Fin n) (Fin n) ℝ := dvdRectMatrix ℝ (s ∘ σ) (s ∘ σ)
  have hM_entry (a b : Fin n) : dvdRectMatrix ℝ s f (σ a) (g b) = M a b := by
    simp only [M, dvdRectMatrix_apply, Function.comp_apply, hg b]
  have hM_det : M.det = 1 :=
    det_dvdRectMatrix_self_of_strictMono hσ_mono fun a ↦ hs_pos (σ a)
  have hM_unit : IsUnit M.det := hM_det ▸ isUnit_one
  rw [eq_top_iff]; intro v _
  let y : Fin n → ℝ := M⁻¹ *ᵥ (v ∘ σ)
  have hMy : M *ᵥ y = v ∘ σ := by
    simp only [y, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_unit, Matrix.one_mulVec]
  have hv_eq : v = ∑ b : Fin n, y b • (fun i : Fin n ↦ dvdRectMatrix ℝ s f i (g b)) := by
    funext i
    have hi := congrFun hMy (σ.symm i)
    simp only [Function.comp_apply, Equiv.apply_symm_apply, Matrix.mulVec, dotProduct] at hi
    rw [← hi, Finset.sum_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    have hent := hM_entry (σ.symm i) b
    rw [Equiv.apply_symm_apply] at hent
    rw [hent, mul_comm]
  rw [hv_eq]
  exact Submodule.sum_mem _ fun b _ ↦
    Submodule.smul_mem _ (y b) (Submodule.subset_span ⟨g b, rfl⟩)


/-! ### Section 3: GCD-closed finite sets and Bhat's generalized Euler totient -/


/-- Every value of a positive tuple `s : Fin n → ℕ` lies in the factor-closed interval
`Finset.Icc 1 (Finset.univ.sup s)`. -/
theorem mem_Icc_one_sup_of_pos {n : ℕ} {s : Fin n → ℕ} (hs_pos : ∀ i, 0 < s i) (i : Fin n) :
    s i ∈ Finset.Icc 1 (Finset.univ.sup s) :=
  Finset.mem_Icc.mpr ⟨hs_pos i, Finset.le_sup (f := s) (Finset.mem_univ i)⟩

/-- A finite subset `S` of `ℕ` is **GCD-closed** (Definition 2.3(i), Bhat 1991) if `0 ∉ S` and
`x.gcd y ∈ S` whenever `x ∈ S` and `y ∈ S`. -/
def IsGcdClosed (S : Finset ℕ) : Prop :=
  0 ∉ S ∧ ∀ ⦃x : ℕ⦄, x ∈ S → ∀ ⦃y : ℕ⦄, y ∈ S → x.gcd y ∈ S

theorem isGcdClosed_def (S : Finset ℕ) :
    IsGcdClosed S = (0 ∉ S ∧ ∀ ⦃x : ℕ⦄, x ∈ S → ∀ ⦃y : ℕ⦄, y ∈ S → x.gcd y ∈ S) := rfl

@[simp, grind =] theorem isGcdClosed_iff {S : Finset ℕ} :
    IsGcdClosed S ↔ 0 ∉ S ∧ ∀ ⦃x : ℕ⦄, x ∈ S → ∀ ⦃y : ℕ⦄, y ∈ S → x.gcd y ∈ S := Iff.rfl

/-- Zero does not belong to any GCD-closed finite set `S`. -/
theorem IsGcdClosed.notMem_zero {S : Finset ℕ} (hS : IsGcdClosed S) : 0 ∉ S := hS.1

/-- Every element of a GCD-closed finite set is nonzero. -/
theorem IsGcdClosed.ne_zero_of_mem {S : Finset ℕ} (hS : IsGcdClosed S) {x : ℕ} (hx : x ∈ S) :
    x ≠ 0 := fun hx0 ↦ hS.notMem_zero (hx0 ▸ hx)

/-- Every element of a GCD-closed finite set is strictly positive. -/
theorem IsGcdClosed.pos_of_mem {S : Finset ℕ} (hS : IsGcdClosed S) {x : ℕ} (hx : x ∈ S) :
    0 < x := Nat.pos_of_ne_zero (hS.ne_zero_of_mem hx)

/-- Binary `gcd` closure for `IsGcdClosed`. -/
theorem IsGcdClosed.gcd_mem {S : Finset ℕ} (hS : IsGcdClosed S) {x y : ℕ} (hx : x ∈ S)
    (hy : y ∈ S) : x.gcd y ∈ S := hS.2 hx hy

/-- Decidability of `IsGcdClosed`. -/
instance instDecidablePredIsGcdClosed : DecidablePred IsGcdClosed := fun S ↦
  decidable_of_iff (0 ∉ S ∧ ∀ x ∈ S, ∀ y ∈ S, x.gcd y ∈ S)
    ⟨fun ⟨h0, h⟩ ↦ isGcdClosed_iff.mpr ⟨h0, fun {x} hx {y} hy ↦ h x hx y hy⟩,
      fun hS ↦ ⟨hS.notMem_zero, fun _ hx _ hy ↦ hS.gcd_mem hx hy⟩⟩

/-- Nonempty `Finset.gcd` closure for `IsGcdClosed`. -/
theorem IsGcdClosed.gcd_mem_of_nonempty {ι : Type*} {S : Finset ℕ} (hS : IsGcdClosed S)
    {t : Finset ι} (ht : t.Nonempty) {g : ι → ℕ} (hg : ∀ i ∈ t, g i ∈ S) :
    t.gcd g ∈ S := by
  induction ht using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa [Finset.gcd_singleton] using hg a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    rw [Finset.gcd_cons]
    exact hS.gcd_mem (hg a (Finset.mem_cons_self a t))
      (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

/-- **Remark 2.4(i), forward**: every factor-closed finite subset of `ℕ` is GCD-closed. -/
theorem IsFactorClosed.isGcdClosed {S : Finset ℕ} (hS : S.IsFactorClosed) : IsGcdClosed S :=
  ⟨hS.notMem_zero, fun _ hx _ _ ↦ hS.gcd_mem hx _⟩

/-- `{2}` is GCD-closed (`0 ∉ {2}` and `gcd(2, 2) = 2 ∈ {2}`). -/
theorem isGcdClosed_singleton_two : IsGcdClosed ({2} : Finset ℕ) := by decide

/-- **Remark 2.4(i), strictness**: there exists a nonempty GCD-closed finite set that is not
factor-closed. -/
theorem exists_isGcdClosed_not_isFactorClosed :
    ∃ S : Finset ℕ, S.Nonempty ∧ IsGcdClosed S ∧ ¬ S.IsFactorClosed :=
  ⟨{2}, Finset.singleton_nonempty 2, isGcdClosed_singleton_two,
    Finset.not_isFactorClosed_singleton_two⟩

/-- **Generalized Euler totient function** $\Psi_S(n)$ on a finite set `S : Finset ℕ`
(Definition 2.3(ii), Bhat 1991), defined recursively for `n > 0` by
`Ψ_S(n) = n - ∑ d ∈ (S.erase n).filter (· ∣ n), Ψ_S(d)` (and `0` at `n = 0`). -/
def genTotient (S : Finset ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => ((k + 1 : ℕ) : ℝ) -
      ∑ d ∈ ((S.erase (k + 1)).filter (· ∣ k + 1)).attach, genTotient S d.1
termination_by n => n
decreasing_by
  rcases Finset.mem_filter.mp d.2 with ⟨hd_erase, hd_dvd⟩
  exact lt_of_le_of_ne (Nat.le_of_dvd (Nat.succ_pos k) hd_dvd)
    (Finset.mem_erase.mp hd_erase).1

@[simp] theorem genTotient_zero (S : Finset ℕ) : genTotient S 0 = 0 := by
  rw [genTotient]

/-- Exact recurrence for `genTotient` at any positive integer `0 < x`
(Definition 2.3(ii)). -/
theorem genTotient_eq_sub {S : Finset ℕ} {x : ℕ} (hx : 0 < x) :
    genTotient S x = (x : ℝ) - ∑ d ∈ (S.erase x).filter (· ∣ x), genTotient S d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  conv_lhs => rw [genTotient]
  rw [Finset.sum_attach]

theorem genTotient_def (S : Finset ℕ) (x : ℕ) :
    genTotient S x =
      if x = 0 then 0 else (x : ℝ) - ∑ d ∈ (S.erase x).filter (· ∣ x), genTotient S d := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [ite_eq_right hx, genTotient_eq_sub (Nat.pos_of_ne_zero hx)]

/-- Divisor-sum identity for `genTotient`: for every positive `x ∈ S`,
`∑ d ∈ S.filter (· ∣ x), genTotient S d = (x : ℝ)`. -/
theorem sum_genTotient_filter_dvd {S : Finset ℕ} {x : ℕ} (hx_pos : 0 < x) (hx : x ∈ S) :
    ∑ d ∈ S.filter (· ∣ x), genTotient S d = (x : ℝ) := by
  have hx_mem : x ∈ S.filter (· ∣ x) := Finset.mem_filter.mpr ⟨hx, dvd_rfl⟩
  rw [← Finset.add_sum_erase _ _ hx_mem, ← Finset.filter_erase, genTotient_eq_sub hx_pos]
  ring

/-- **Remark 2.4(ii)**: when `S` is factor-closed, `genTotient S x = (x.totient : ℝ)` for every
`x ∈ S`. -/
theorem genTotient_eq_totient_of_isFactorClosed {S : Finset ℕ} (hS : S.IsFactorClosed) :
    ∀ {x : ℕ}, x ∈ S → genTotient S x = (x.totient : ℝ) := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro hx
    have hx_pos : 0 < x := hS.pos_of_mem hx
    have hfilt : (S.erase x).filter (· ∣ x) = x.divisors.erase x := by
      ext d; simp only [Finset.mem_filter, Finset.mem_erase, Nat.mem_divisors]
      exact ⟨fun ⟨⟨hne, _⟩, hd⟩ ↦ ⟨hne, hd, hx_pos.ne'⟩,
        fun ⟨hne, hd, _⟩ ↦ ⟨⟨hne, hS.mem_of_dvd hx hd⟩, hd⟩⟩
    have hsum_eq : ∑ d ∈ (S.erase x).filter (· ∣ x), genTotient S d =
        ∑ d ∈ x.divisors.erase x, (d.totient : ℝ) := by
      rw [hfilt]; refine Finset.sum_congr rfl fun d hd ↦ ?_
      rcases Finset.mem_erase.mp hd with ⟨hne, hdiv⟩
      have hd_dvd : d ∣ x := Nat.dvd_of_mem_divisors hdiv
      exact ih d (lt_of_le_of_ne (Nat.le_of_dvd hx_pos hd_dvd) hne) (hS.mem_of_dvd hx hd_dvd)
    have hgauss : (x.totient : ℝ) + ∑ d ∈ x.divisors.erase x, (d.totient : ℝ) = (x : ℝ) := by
      have hmem : x ∈ x.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hx_pos.ne'⟩
      have hnat := Nat.sum_totient x
      rw [← Finset.add_sum_erase _ _ hmem] at hnat
      exact_mod_cast hnat
    rw [genTotient_eq_sub hx_pos, hsum_eq]
    linarith

private def gcdClosure (S : Finset ℕ) (d : ℕ) : ℕ :=
  (S.filter (d ∣ ·)).gcd id

private lemma dvd_gcdClosure (S : Finset ℕ) (d : ℕ) : d ∣ gcdClosure S d :=
  Finset.dvd_gcd fun _ hz ↦ (Finset.mem_filter.mp hz).2

private lemma gcdClosure_dvd_of_mem {S : Finset ℕ} {y d : ℕ} (hy : y ∈ S) (hdy : d ∣ y) :
    gcdClosure S d ∣ y :=
  Finset.gcd_dvd (f := id) (Finset.mem_filter.mpr ⟨hy, hdy⟩)

private lemma gcdClosure_self_of_mem {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) :
    gcdClosure S x = x :=
  Nat.dvd_antisymm (gcdClosure_dvd_of_mem hx dvd_rfl) (dvd_gcdClosure S x)

private lemma gcdClosure_mem_filter_of_dvd {S : Finset ℕ} (hS : IsGcdClosed S) {y d : ℕ}
    (hy : y ∈ S) (hdy : d ∣ y) : gcdClosure S d ∈ S.filter (· ∣ y) :=
  Finset.mem_filter.mpr
    ⟨hS.gcd_mem_of_nonempty ⟨y, Finset.mem_filter.mpr ⟨hy, hdy⟩⟩
      (fun _ hz ↦ (Finset.mem_filter.mp hz).1), gcdClosure_dvd_of_mem hy hdy⟩

/-- **Bhat's closed-form formula (1991)** for `genTotient` on a GCD-closed set `S`: for
every `x ∈ S`, `genTotient S x` equals the sum of `(d.totient : ℝ)` over divisors `d` of `x` whose
multiples in `S` have `gcd` equal to `x`. -/
theorem IsGcdClosed.genTotient_eq_sum_totient {S : Finset ℕ} (hS : IsGcdClosed S) :
    ∀ {x : ℕ}, x ∈ S →
      genTotient S x =
        ∑ d ∈ x.divisors.filter (fun d ↦ (S.filter (d ∣ ·)).gcd id = x), (d.totient : ℝ) := by
  intro x
  let θ : ℕ → ℝ := fun c ↦ ∑ d ∈ c.divisors.filter (fun d ↦ gcdClosure S d = c), (d.totient : ℝ)
  have hsum_θ {y : ℕ} (hy : y ∈ S) : ∑ c ∈ S.filter (· ∣ y), θ c = (y : ℝ) := by
    have hy0 : y ≠ 0 := hS.ne_zero_of_mem hy
    have hfiber : ∑ c ∈ S.filter (· ∣ y),
        ∑ d ∈ y.divisors.filter (fun d ↦ gcdClosure S d = c), (d.totient : ℝ) =
        ∑ d ∈ y.divisors, (d.totient : ℝ) :=
      Finset.sum_fiberwise_of_maps_to
        (fun d hd ↦ gcdClosure_mem_filter_of_dvd hS hy (Nat.dvd_of_mem_divisors hd)) _
    have hcongr : ∑ c ∈ S.filter (· ∣ y), θ c =
        ∑ c ∈ S.filter (· ∣ y),
          ∑ d ∈ y.divisors.filter (fun d ↦ gcdClosure S d = c), (d.totient : ℝ) := by
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rcases Finset.mem_filter.mp hc with ⟨hcS, hcy⟩
      have hc0 : c ≠ 0 := hS.ne_zero_of_mem hcS
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext d; simp only [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨fun ⟨⟨hdc, _⟩, hgc⟩ ↦ ⟨⟨hdc.trans hcy, hy0⟩, hgc⟩,
        fun ⟨_, hgc⟩ ↦ ⟨⟨hgc ▸ dvd_gcdClosure S d, hc0⟩, hgc⟩⟩
    rw [hcongr, hfiber]
    exact_mod_cast Nat.sum_totient y
  change x ∈ S → genTotient S x = θ x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro hx
    have hx_pos : 0 < x := hS.pos_of_mem hx
    have hx_mem : x ∈ S.filter (· ∣ x) := Finset.mem_filter.mpr ⟨hx, dvd_rfl⟩
    have h1 := sum_genTotient_filter_dvd hx_pos hx
    have h2 := hsum_θ hx
    rw [← Finset.add_sum_erase _ _ hx_mem, ← Finset.filter_erase] at h1 h2
    have hproper : ∑ c ∈ (S.erase x).filter (· ∣ x), genTotient S c =
        ∑ c ∈ (S.erase x).filter (· ∣ x), θ c := by
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rcases Finset.mem_filter.mp hc with ⟨hc_er, hcx⟩
      rcases Finset.mem_erase.mp hc_er with ⟨hc_ne, hcS⟩
      exact ih c (lt_of_le_of_ne (Nat.le_of_dvd hx_pos hcx) hc_ne) hcS
    linarith

/-- **Bhat's positivity theorem (1991)**: if `S : Finset ℕ` is GCD-closed, then
`(x.totient : ℝ) ≤ genTotient S x` and in particular `0 < genTotient S x` for every `x ∈ S`. -/
theorem IsGcdClosed.totient_le_genTotient {S : Finset ℕ} (hS : IsGcdClosed S) {x : ℕ}
    (hx : x ∈ S) : (x.totient : ℝ) ≤ genTotient S x := by
  rw [hS.genTotient_eq_sum_totient hx]
  have hx_mem : x ∈ x.divisors.filter (fun d ↦ (S.filter (d ∣ ·)).gcd id = x) :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, hS.ne_zero_of_mem hx⟩,
      gcdClosure_self_of_mem hx⟩
  exact Finset.single_le_sum (fun d _ ↦ (Nat.cast_nonneg d.totient : (0 : ℝ) ≤ d.totient)) hx_mem

/-- **Bhat's positivity theorem (1991)**: for every GCD-closed `S : Finset ℕ` and `x ∈ S`,
`0 < genTotient S x`. -/
theorem IsGcdClosed.genTotient_pos {S : Finset ℕ} (hS : IsGcdClosed S) {x : ℕ} (hx : x ∈ S) :
    0 < genTotient S x :=
  lt_of_lt_of_le ((Nat.cast_pos (α := ℝ)).mpr (Nat.totient_pos.mpr (hS.pos_of_mem hx)))
    (hS.totient_le_genTotient hx)


end Papers.arxiv_2506_24053
