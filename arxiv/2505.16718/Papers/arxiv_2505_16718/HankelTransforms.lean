module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Barry, "$d$-orthogonal polynomials,
   Fuss-Catalan matrices and lattice paths", arXiv:2505.16718, https://arxiv.org/abs/2505.16718.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_16718.RiordanCharacterization

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Hankel Matrices, Hankel Transforms, and Riordan Congruence Principles

This module develops the general Hankel matrix, Hankel transform, Riordan congruence invariance,
bivariate generating-function diagonal-difference criterion, and unit-lower-triangular congruence
machinery for Section 9 of Paul Barry, *$d$-orthogonal polynomials, Fuss-Catalan matrices and
lattice paths* (`arXiv:2505.16718v1`), under standard Lean axioms.

## Main declarations

- **Hankel matrices and Hankel transforms**:
  `Papers.arxiv_2505_16718.hankelMatrix`, `Papers.arxiv_2505_16718.hankelTransform`,
  `Papers.arxiv_2505_16718.map_hankelTransform`.
- **Riordan congruence invariance**:
  `Papers.arxiv_2505_16718.riordanHankelCongr`,
  `Papers.arxiv_2505_16718.leadPrincipal_riordanHankelCongr`,
  `Papers.arxiv_2505_16718.hankelTransform_eq_det_riordanHankelCongr`.
- **Quadratic-coordinate bivariate criterion and banded lower-triangular congruence**:
  `Papers.arxiv_2505_16718.diagDiff`,
  `Papers.arxiv_2505_16718.riordanHankelCongr_eq_of_diagDiff_zero`,
  `Papers.arxiv_2505_16718.ltCongr`, `Papers.arxiv_2505_16718.det_leadPrincipal_ltCongr`,
  `Papers.arxiv_2505_16718.ltCongr_apply_of_bandwidth`.

## Source correspondence

- Section 9 (lines 1242–1268, Layman Hankel transform framework): `hankelMatrix`,
  `hankelTransform`, `riordanHankelCongr`, `hankelTransform_eq_det_riordanHankelCongr`,
  `riordanHankelCongr_eq_of_diagDiff_zero`, `ltCongr`, `det_leadPrincipal_ltCongr`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_16718

open scoped PowerSeries

/-! ### 1. Hankel Matrices, Hankel Transforms, and Riordan Congruence -/

section HankelGeneral

/-- The `(n + 1) × (n + 1)` Hankel matrix `(a (i + j))_{0 ≤ i, j ≤ n}` associated to a sequence
`a : ℕ → R`. -/
def hankelMatrix {R : Type*} (a : ℕ → R) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦ a (i.1 + j.1)

/-- Unfolding formula for `hankelMatrix`. -/
theorem hankelMatrix_def {R : Type*} (a : ℕ → R) (n : ℕ) :
    hankelMatrix a n = Matrix.of fun i j ↦ a (i.1 + j.1) :=
  rfl

/-- Entry evaluation for `hankelMatrix`. -/
@[simp, grind =]
theorem hankelMatrix_apply {R : Type*} (a : ℕ → R) (n : ℕ) (i j : Fin (n + 1)) :
    hankelMatrix a n i j = a (i.1 + j.1) :=
  rfl

/-- Every Hankel matrix is symmetric. -/
theorem isSymm_hankelMatrix {R : Type*} (a : ℕ → R) (n : ℕ) :
    (hankelMatrix a n).IsSymm := by
  ext i j
  simp [Nat.add_comm]

/-- The `n`-th Hankel transform term `det (a_{i + j})_{0 ≤ i, j ≤ n}` of a sequence `a : ℕ → R`. -/
def hankelTransform {R : Type*} [CommRing R] (a : ℕ → R) (n : ℕ) : R :=
  (hankelMatrix a n).det

/-- Unfolding formula for `hankelTransform`. -/
theorem hankelTransform_def {R : Type*} [CommRing R] (a : ℕ → R) (n : ℕ) :
    hankelTransform a n = (hankelMatrix a n).det :=
  rfl

/-- At `n = 0`, `hankelTransform a 0 = a 0`. -/
@[simp]
theorem hankelTransform_zero {R : Type*} [CommRing R] (a : ℕ → R) :
    hankelTransform a 0 = a 0 := by
  rw [hankelTransform_def, Matrix.det_fin_one, hankelMatrix_apply]
  rfl

/-- Ring homomorphisms commute with `hankelTransform`. -/
theorem map_hankelTransform {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : ℕ → R)
    (n : ℕ) : φ (hankelTransform a n) = hankelTransform (fun m ↦ φ (a m)) n := by
  rw [hankelTransform_def, hankelTransform_def, RingHom.map_det]
  congr 1

/-- Infinite congruent matrix `E * H(a) * Eᵀ` associated to a Riordan array `E` and sequence `a`. -/
noncomputable def riordanHankelCongr {R : Type*} [CommRing R] (E : Combinatorics.RiordanArray R)
    (a : ℕ → R) : Matrix ℕ ℕ R :=
  Matrix.of fun i j ↦
    ∑ r ∈ Finset.range (i + 1), ∑ s ∈ Finset.range (j + 1), E.entry i r * a (r + s) * E.entry j s

/-- Unfolding formula for `riordanHankelCongr`. -/
theorem riordanHankelCongr_def {R : Type*} [CommRing R] (E : Combinatorics.RiordanArray R)
    (a : ℕ → R) :
    riordanHankelCongr E a =
      Matrix.of fun i j ↦
        ∑ r ∈ Finset.range (i + 1),
          ∑ s ∈ Finset.range (j + 1), E.entry i r * a (r + s) * E.entry j s :=
  rfl

/-- Entry evaluation for `riordanHankelCongr`. -/
@[simp, grind =]
theorem riordanHankelCongr_apply {R : Type*} [CommRing R] (E : Combinatorics.RiordanArray R)
    (a : ℕ → R) (i j : ℕ) :
    riordanHankelCongr E a i j =
      ∑ r ∈ Finset.range (i + 1),
        ∑ s ∈ Finset.range (j + 1), E.entry i r * a (r + s) * E.entry j s :=
  rfl

private theorem sum_range_entry_mul {R : Type*} [CommRing R] (E : Combinatorics.RiordanArray R)
    {i n : ℕ} (hi : i ≤ n) (f : ℕ → R) :
    ∑ r ∈ Finset.range (n + 1), E.entry i r * f r =
      ∑ r ∈ Finset.range (i + 1), E.entry i r * f r := by
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hi)) fun r _ hr2 ↦ ?_
  rw [Finset.mem_range, not_lt] at hr2
  rw [E.entry_eq_zero_of_lt hr2, zero_mul]

/-- The `(n + 1) × (n + 1)` leading principal submatrix of `riordanHankelCongr E a` equals
`E.leadPrincipal n * hankelMatrix a n * (E.leadPrincipal n).transpose`. -/
theorem leadPrincipal_riordanHankelCongr {R : Type*} [CommRing R]
    (E : Combinatorics.RiordanArray R) (a : ℕ → R) (n : ℕ) :
    (riordanHankelCongr E a).leadPrincipal n =
      E.leadPrincipal n * hankelMatrix a n * (E.leadPrincipal n).transpose := by
  ext i j
  rw [Matrix.leadPrincipal_apply, riordanHankelCongr_apply, Matrix.mul_apply,
    Finset.sum_fin_eq_sum_range]
  have hout :
      ∑ s ∈ Finset.range (n + 1),
          (if h : s < n + 1 then
            (E.leadPrincipal n * hankelMatrix a n) i ⟨s, h⟩ *
              (E.leadPrincipal n).transpose ⟨s, h⟩ j
          else 0) =
        ∑ s ∈ Finset.range (n + 1),
          E.entry j.1 s * ∑ r ∈ Finset.range (i.1 + 1), E.entry i.1 r * a (r + s) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs' : s < n + 1 := Finset.mem_range.mp hs
    rw [dite_eq_left hs', Matrix.transpose_apply, Combinatorics.RiordanArray.leadPrincipal_apply,
      Matrix.mul_apply, Finset.sum_fin_eq_sum_range]
    have hin :
        ∑ r ∈ Finset.range (n + 1),
            (if hr : r < n + 1 then
              E.leadPrincipal n i ⟨r, hr⟩ * hankelMatrix a n ⟨r, hr⟩ ⟨s, hs'⟩
            else 0) =
          ∑ r ∈ Finset.range (n + 1), E.entry i.1 r * a (r + s) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr' : r < n + 1 := Finset.mem_range.mp hr
      simp [hr']
    rw [hin, sum_range_entry_mul E (Nat.lt_succ_iff.mp i.2), mul_comm]
  rw [hout, sum_range_entry_mul E (Nat.lt_succ_iff.mp j.2)]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- If `E` is normalized and `[X¹] E.f = 1`, then `(E.leadPrincipal n).det = 1`. -/
theorem det_leadPrincipal_eq_one {R : Type*} [CommRing R] (E : Combinatorics.RiordanArray R)
    (hE₀ : E.IsNormalized) (hE₁ : PowerSeries.coeff 1 E.f = 1) (n : ℕ) :
    (E.leadPrincipal n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (E.leadPrincipal_isLowerTriangular n)]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [Combinatorics.RiordanArray.leadPrincipal_apply, E.entry_diag,
    Combinatorics.RiordanArray.isNormalized_iff.mp hE₀, hE₁, one_pow, mul_one]

/-- **Riordan Congruence Invariance of Hankel Transforms.** For any normalized Riordan array `E`
with `[X¹] E.f = 1`, the `n`-th Hankel transform of `a` equals the `(n + 1) × (n + 1)` leading
principal determinant of `riordanHankelCongr E a`. -/
theorem hankelTransform_eq_det_riordanHankelCongr {R : Type*} [CommRing R]
    (E : Combinatorics.RiordanArray R) (hE₀ : E.IsNormalized)
    (hE₁ : PowerSeries.coeff 1 E.f = 1) (a : ℕ → R) (n : ℕ) :
    hankelTransform a n = ((riordanHankelCongr E a).leadPrincipal n).det := by
  rw [leadPrincipal_riordanHankelCongr, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_leadPrincipal_eq_one E hE₀ hE₁ n, one_mul, mul_one, hankelTransform_def]

end HankelGeneral

/-! ### 2. Bivariate Generating Function and Unit-Lower-Triangular Congruence Tools -/

section CongruenceMachinery

/-- Left embedding `R⟦X⟧ →+* (R⟦X⟧)⟦Y⟧` into the inner variable. -/
noncomputable def bivLeft {R : Type*} [CommRing R] :
    R⟦X⟧ →+* PowerSeries (PowerSeries R) :=
  PowerSeries.C

/-- Right embedding `R⟦X⟧ →+* (R⟦X⟧)⟦Y⟧` into the outer variable. -/
noncomputable def bivRight {R : Type*} [CommRing R] :
    R⟦X⟧ →+* PowerSeries (PowerSeries R) :=
  PowerSeries.map PowerSeries.C

/-- `bivRight X = X` (outer variable). -/
@[simp]
theorem bivRight_X {R : Type*} [CommRing R] :
    bivRight (PowerSeries.X : R⟦X⟧) = PowerSeries.X :=
  PowerSeries.map_X PowerSeries.C

/-- `bivLeft` and `bivRight` agree on scalar constants `PowerSeries.C c`. -/
theorem bivLeft_C_eq_bivRight_C {R : Type*} [CommRing R] (c : R) :
    bivLeft (PowerSeries.C c : R⟦X⟧) = bivRight (PowerSeries.C c : R⟦X⟧) := by
  ext j i
  cases j <;> simp [bivLeft, bivRight]

private theorem coeff_coeff_bivLeft_mul_bivRight {R : Type*} [CommRing R] (φ ψ : R⟦X⟧)
    (i j : ℕ) :
    PowerSeries.coeff i (PowerSeries.coeff j (bivLeft φ * bivRight ψ)) =
      PowerSeries.coeff i φ * PowerSeries.coeff j ψ := by
  rw [bivLeft, bivRight, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, mul_comm,
    PowerSeries.coeff_C_mul]
  ring

private theorem mul_left_cancel_biv_sub {R : Type*} [CommRing R]
    {F₁ F₂ : PowerSeries (PowerSeries R)}
    (h : (bivLeft PowerSeries.X - bivRight PowerSeries.X) * F₁ =
      (bivLeft PowerSeries.X - bivRight PowerSeries.X) * F₂) :
    F₁ = F₂ := by
  let D := F₁ - F₂
  have hD : (PowerSeries.C (PowerSeries.X : R⟦X⟧) - PowerSeries.X) * D = 0 := by
    dsimp [D, bivLeft] at h ⊢
    rw [bivRight_X] at h
    linear_combination h
  have hcoeff : ∀ j : ℕ, PowerSeries.coeff j D = 0 := by
    intro j
    induction j with
    | zero =>
      have h0 := congrArg (PowerSeries.coeff 0) hD
      rw [map_zero, sub_mul, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul,
        sub_zero] at h0
      have hs := congrArg PowerSeries.shift h0
      rwa [PowerSeries.shift_X_mul, PowerSeries.shift_zero] at hs
    | succ j ih =>
      have hj := congrArg (PowerSeries.coeff (j + 1)) hD
      rw [map_zero, sub_mul, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, ih,
        sub_zero] at hj
      have hs := congrArg PowerSeries.shift hj
      rwa [PowerSeries.shift_X_mul, PowerSeries.shift_zero] at hs
  ext j i
  have hj := congrArg (PowerSeries.coeff i) (hcoeff j)
  dsimp [D] at hj
  rw [map_sub, map_sub, map_zero] at hj
  exact sub_eq_zero.mp hj

private theorem coeff_coeff_mul_congr {R : Type*} [CommRing R]
    (P Q₁ Q₂ : PowerSeries (PowerSeries R)) {i j : ℕ}
    (hQ : ∀ i' ≤ i, ∀ j' ≤ j,
      PowerSeries.coeff i' (PowerSeries.coeff j' Q₁) =
        PowerSeries.coeff i' (PowerSeries.coeff j' Q₂)) :
    PowerSeries.coeff i (PowerSeries.coeff j (P * Q₁)) =
      PowerSeries.coeff i (PowerSeries.coeff j (P * Q₂)) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpj : p.2 ≤ j := by
    have := Finset.mem_antidiagonal.mp hp
    omega
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hqi : q.2 ≤ i := by
    have := Finset.mem_antidiagonal.mp hq
    omega
  rw [hQ q.2 hqi p.2 hpj]

private theorem geom_sum₂_biv {A : Type*} [CommRing A] (x y : A) (m : ℕ) :
    (x - y) * ∑ r ∈ Finset.range (m + 1), x ^ r * y ^ (m - r) = x ^ (m + 1) - y ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit :
        ∑ r ∈ Finset.range (m + 2), x ^ r * y ^ (m + 1 - r) =
          y * (∑ r ∈ Finset.range (m + 1), x ^ r * y ^ (m - r)) + x ^ (m + 1) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [show m + 1 - r = (m - r) + 1 by omega, pow_succ]
      ring
    rw [hsplit, mul_add, ← mul_left_comm y, ih]
    ring

private theorem coeff_subst_eq_coeff_sum_le {R : Type*} [CommRing R] (a : ℕ → R) {f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) {k N : ℕ} (hk : k ≤ N) :
    PowerSeries.coeff k ((PowerSeries.mk a).subst f) =
      PowerSeries.coeff k (∑ m ∈ Finset.range (N + 1), PowerSeries.C (a m) * f ^ m) := by
  rw [PowerSeries.coeff_subst_eq_sum_range (PowerSeries.mk a) hf k, map_sum]
  simp_rw [PowerSeries.coeff_mk, smul_eq_mul, PowerSeries.coeff_C_mul]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hk)) fun m _ hm2 ↦ ?_
  rw [Finset.mem_range, not_lt] at hm2
  rw [PowerSeries.coeff_of_lt_order k
    (lt_of_lt_of_le (Nat.cast_lt.mpr hm2)
      (PowerSeries.le_order_pow_of_constantCoeff_eq_zero m hf)),
    mul_zero]

private theorem coeff_mul_subst_eq_sum {R : Type*} [CommRing R] (H : R⟦X⟧) (a : ℕ → R)
    {f : R⟦X⟧} (hf : PowerSeries.constantCoeff f = 0) {i N : ℕ} (hi : i ≤ N) :
    PowerSeries.coeff i (H * (PowerSeries.mk a).subst f) =
      PowerSeries.coeff i (H * ∑ m ∈ Finset.range (N + 1), PowerSeries.C (a m) * f ^ m) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp2 : p.2 ≤ N := by
    have := Finset.mem_antidiagonal.mp hp
    omega
  rw [coeff_subst_eq_coeff_sum_le a hf hp2]

/-- Master bivariate generating-function identity for `riordanHankelCongr E a`. -/
private theorem biv_sub_mul_matrixBivariateGF_riordanHankelCongr {R : Type*} [CommRing R]
    (E : Combinatorics.RiordanArray R) (a : ℕ → R) :
    (bivLeft E.f - bivRight E.f) * matrixBivariateGF (riordanHankelCongr E a) =
      bivLeft (E.g * E.f * (PowerSeries.mk a).subst E.f) * bivRight E.g -
        bivLeft E.g * bivRight (E.g * E.f * (PowerSeries.mk a).subst E.f) := by
  ext j i
  let N := i + j + 1
  let S : PowerSeries (PowerSeries R) :=
    ∑ m ∈ Finset.range (N + 1),
      bivLeft (PowerSeries.C (a m)) *
        ∑ r ∈ Finset.range (m + 1),
          bivLeft (E.g * E.f ^ r) * bivRight (E.g * E.f ^ (m - r))
  have hC_mul : ∀ (c : R) (F : PowerSeries (PowerSeries R)) (j' i' : ℕ),
      PowerSeries.coeff i' (PowerSeries.coeff j' (bivLeft (PowerSeries.C c) * F)) =
        c * PowerSeries.coeff i' (PowerSeries.coeff j' F) := by
    intro c F j' i'
    rw [bivLeft, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  have hBS : ∀ i' ≤ i, ∀ j' ≤ j,
      PowerSeries.coeff i' (PowerSeries.coeff j' (matrixBivariateGF (riordanHankelCongr E a))) =
        PowerSeries.coeff i' (PowerSeries.coeff j' S) := by
    intro i' hi' j' hj'
    rw [coeff_coeff_matrixBivariateGF, riordanHankelCongr_apply]
    dsimp [S]
    simp_rw [map_sum, hC_mul, map_sum, coeff_coeff_bivLeft_mul_bivRight,
      ← Combinatorics.RiordanArray.entry_def, Finset.mul_sum]
    rw [← Finset.sum_product']
    have hsig :
        (∑ m ∈ Finset.range (N + 1),
            ∑ r ∈ Finset.range (m + 1), a m * (E.entry i' r * E.entry j' (m - r))) =
          ∑ q ∈ (Finset.range (N + 1)).sigma (fun m ↦ Finset.range (m + 1)),
            a q.1 * (E.entry i' q.2 * E.entry j' (q.1 - q.2)) :=
      (Finset.sum_sigma (Finset.range (N + 1)) (fun m ↦ Finset.range (m + 1))
        (fun q ↦ a q.1 * (E.entry i' q.2 * E.entry j' (q.1 - q.2)))).symm
    classical
    rw [hsig, ← Finset.sum_filter_ne_zero (s := Finset.range (i' + 1) ×ˢ Finset.range (j' + 1)),
      ← Finset.sum_filter_ne_zero (s := (Finset.range (N + 1)).sigma fun m ↦ Finset.range (m + 1))]
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hmem
      rw [Finset.mem_range] at hp1 hp2
      refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_,
        Finset.mem_range.mpr ?_⟩, ?_⟩
      · dsimp; omega
      · dsimp; omega
      · dsimp
        rwa [Nat.add_sub_cancel_left, show a (p.1 + p.2) * (E.entry i' p.1 * E.entry j' p.2) =
          E.entry i' p.1 * a (p.1 + p.2) * E.entry j' p.2 by ring]
    · intro p₁ _ p₂ _ heq
      have h1 : p₁.1 = p₂.1 := (Sigma.mk.inj_iff.mp heq).2 |> eq_of_heq
      have hsum : p₁.1 + p₁.2 = p₂.1 + p₂.2 := (Sigma.mk.inj_iff.mp heq).1
      ext
      · exact h1
      · omega
    · intro q hq
      obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_sigma.mp hmem
      rw [Finset.mem_range] at hq1 hq2
      have hri : q.2 ≤ i' := by
        by_contra hlt
        exact hne (by rw [E.entry_eq_zero_of_lt (Nat.lt_of_not_ge hlt), zero_mul, mul_zero])
      have hsj : q.1 - q.2 ≤ j' := by
        by_contra hlt
        exact hne (by rw [E.entry_eq_zero_of_lt (Nat.lt_of_not_ge hlt), mul_zero, mul_zero])
      refine ⟨(q.2, q.1 - q.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, ?_⟩, ?_⟩
      · intro hz
        apply hne
        rw [Nat.add_sub_cancel' (by omega)] at hz
        linear_combination hz
      · exact Sigma.ext (Nat.add_sub_cancel' (by omega)) HEq.rfl
    · intro p _
      rw [Nat.add_sub_cancel_left]
      ring
  rw [coeff_coeff_mul_congr _ _ S hBS]
  have hS_alg :
      (bivLeft E.f - bivRight E.f) * S =
        bivLeft (E.g * E.f * ∑ m ∈ Finset.range (N + 1), PowerSeries.C (a m) * E.f ^ m) *
            bivRight E.g -
          bivLeft E.g *
            bivRight (E.g * E.f * ∑ m ∈ Finset.range (N + 1), PowerSeries.C (a m) * E.f ^ m) := by
    dsimp [S]
    rw [Finset.mul_sum]
    have hterm : ∀ m : ℕ,
        (bivLeft E.f - bivRight E.f) *
            (bivLeft (PowerSeries.C (a m)) *
              ∑ r ∈ Finset.range (m + 1),
                bivLeft (E.g * E.f ^ r) * bivRight (E.g * E.f ^ (m - r))) =
          bivLeft (E.g * E.f * (PowerSeries.C (a m) * E.f ^ m)) * bivRight E.g -
            bivLeft E.g * bivRight (E.g * E.f * (PowerSeries.C (a m) * E.f ^ m)) := by
      intro m
      have hsum :
          ∑ r ∈ Finset.range (m + 1),
              bivLeft (E.g * E.f ^ r) * bivRight (E.g * E.f ^ (m - r)) =
            bivLeft E.g * bivRight E.g *
              ∑ r ∈ Finset.range (m + 1), bivLeft E.f ^ r * bivRight E.f ^ (m - r) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [map_mul, map_pow, map_mul, map_pow]
        ring
      have h1 :
          (bivLeft E.f - bivRight E.f) *
              (bivLeft (PowerSeries.C (a m)) *
                (bivLeft E.g * bivRight E.g *
                  ∑ r ∈ Finset.range (m + 1), bivLeft E.f ^ r * bivRight E.f ^ (m - r))) =
            bivLeft (PowerSeries.C (a m)) * bivLeft E.g * bivRight E.g *
              ((bivLeft E.f - bivRight E.f) *
                ∑ r ∈ Finset.range (m + 1), bivLeft E.f ^ r * bivRight E.f ^ (m - r)) := by
        ring
      rw [hsum, h1, geom_sum₂_biv (bivLeft E.f) (bivRight E.f) m, pow_succ, pow_succ]
      simp only [map_mul, map_pow, ← bivLeft_C_eq_bivRight_C]
      ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.mul_sum, map_sum, Finset.sum_mul]
    · rw [Finset.mul_sum, map_sum, Finset.mul_sum]
  rw [hS_alg, map_sub, map_sub, map_sub, map_sub,
    coeff_coeff_bivLeft_mul_bivRight, coeff_coeff_bivLeft_mul_bivRight,
    coeff_coeff_bivLeft_mul_bivRight, coeff_coeff_bivLeft_mul_bivRight,
    coeff_mul_subst_eq_sum (E.g * E.f) a E.constantCoeff_f (by omega : i ≤ N),
    coeff_mul_subst_eq_sum (E.g * E.f) a E.constantCoeff_f (by omega : j ≤ N)]

/-- Diagonal first-difference matrix `diagDiff M i j = M i j - M (i - 1) (j - 1)` (with `0` along
row `0` and column `0`). -/
def diagDiff {R : Type*} [Ring R] (M : Matrix ℕ ℕ R) : Matrix ℕ ℕ R :=
  Matrix.of fun i j ↦ M i j - if i = 0 ∨ j = 0 then 0 else M (i - 1) (j - 1)

/-- Entry evaluation for `diagDiff`. -/
@[simp, grind =]
theorem diagDiff_apply {R : Type*} [Ring R] (M : Matrix ℕ ℕ R) (i j : ℕ) :
    diagDiff M i j = M i j - if i = 0 ∨ j = 0 then 0 else M (i - 1) (j - 1) :=
  rfl

private theorem one_sub_biv_mul_matrixBivariateGF {R : Type*} [CommRing R] (M : Matrix ℕ ℕ R) :
    (1 - bivLeft PowerSeries.X * bivRight PowerSeries.X) * matrixBivariateGF M =
      matrixBivariateGF (diagDiff M) := by
  rw [bivRight_X, bivLeft]
  ext j i
  rw [sub_mul, one_mul, mul_assoc, map_sub, map_sub, coeff_coeff_matrixBivariateGF,
    coeff_coeff_matrixBivariateGF, diagDiff_apply, PowerSeries.coeff_C_mul]
  cases j with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, mul_zero, map_zero, ite_eq_left (.inr rfl)]
  | succ j =>
    rw [PowerSeries.coeff_succ_X_mul]
    cases i with
    | zero =>
      rw [PowerSeries.coeff_zero_X_mul, ite_eq_left (.inl rfl)]
    | succ i =>
      rw [PowerSeries.coeff_succ_X_mul, coeff_coeff_matrixBivariateGF]
      simp

private theorem matrixBivariateGF_eq_sum_of_support {R : Type*} [CommRing R]
    (D : Matrix ℕ ℕ R) (B : ℕ) (hD : ∀ i j, B ≤ i ∨ B ≤ j → D i j = 0) :
    matrixBivariateGF D =
      ∑ i ∈ Finset.range B, ∑ j ∈ Finset.range B,
        bivLeft (PowerSeries.C (D i j)) *
          (bivLeft PowerSeries.X ^ i * bivRight PowerSeries.X ^ j) := by
  have hC_mul : ∀ (c : R) (F : PowerSeries (PowerSeries R)) (j' i' : ℕ),
      PowerSeries.coeff i' (PowerSeries.coeff j' (bivLeft (PowerSeries.C c) * F)) =
        c * PowerSeries.coeff i' (PowerSeries.coeff j' F) := by
    intro c F j' i'
    rw [bivLeft, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  ext j i
  rw [coeff_coeff_matrixBivariateGF]
  simp_rw [map_sum, hC_mul, ← map_pow, coeff_coeff_bivLeft_mul_bivRight, PowerSeries.coeff_X_pow]
  by_cases hi : i < B
  · by_cases hj : j < B
    · rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'
          simp [hj'.symm]
        · intro hj'
          exact False.elim (hj' (Finset.mem_range.mpr hj))
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j' _ ↦ ?_
        simp [hi'.symm]
      · intro hi'
        exact False.elim (hi' (Finset.mem_range.mpr hi))
    · rw [hD i j (.inr (not_lt.mp hj))]
      refine (Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun j' hj' ↦ ?_).symm
      have hne : j ≠ j' := by
        rw [Finset.mem_range] at hj'
        omega
      simp [hne]
  · rw [hD i j (.inl (not_lt.mp hi))]
    refine (Finset.sum_eq_zero fun i' hi' ↦ Finset.sum_eq_zero fun j' _ ↦ ?_).symm
    have hne : i ≠ i' := by
      rw [Finset.mem_range] at hi'
      omega
    simp [hne]

/-- **Quadratic Coordinate Hankel Congruence Criterion.** When `E.f = X / (1 + α X + X²)` and
`diagDiff M` is supported inside `[0, B) × [0, B)`, `riordanHankelCongr E a = M` follows from a
single finite polynomial identity in `(R⟦X⟧)⟦Y⟧`. -/
theorem riordanHankelCongr_eq_of_diagDiff_zero {R : Type*} [CommRing R]
    (α : R) (E : Combinatorics.RiordanArray R)
    (hEf : E.f = PowerSeries.X *
      PowerSeries.invOfUnit (1 + PowerSeries.C α * PowerSeries.X + PowerSeries.X ^ 2) 1)
    (a : ℕ → R) (P₁ P₂ : R⟦X⟧)
    (hP₁ : (1 + PowerSeries.C α * PowerSeries.X + PowerSeries.X ^ 2) * E.g = P₁)
    (hP₂ : (1 + PowerSeries.C α * PowerSeries.X + PowerSeries.X ^ 2) *
      (E.g * E.f * (PowerSeries.mk a).subst E.f) = P₂)
    (M : Matrix ℕ ℕ R) (B : ℕ) (hB : ∀ i j, B ≤ i ∨ B ≤ j → diagDiff M i j = 0)
    (hpoly :
      (bivLeft PowerSeries.X - bivRight PowerSeries.X) *
          (∑ i ∈ Finset.range B, ∑ j ∈ Finset.range B,
            bivLeft (PowerSeries.C (diagDiff M i j)) *
              (bivLeft PowerSeries.X ^ i * bivRight PowerSeries.X ^ j)) =
        bivLeft P₂ * bivRight P₁ - bivLeft P₁ * bivRight P₂) :
    riordanHankelCongr E a = M := by
  let Q : R⟦X⟧ := 1 + PowerSeries.C α * PowerSeries.X + PowerSeries.X ^ 2
  have hQ0 : PowerSeries.constantCoeff Q = ((1 : Rˣ) : R) := by simp [Q]
  have hQEf : Q * E.f = PowerSeries.X := by
    rw [hEf, ← mul_assoc, mul_comm Q PowerSeries.X, mul_assoc,
      PowerSeries.mul_invOfUnit Q 1 hQ0, mul_one]
  have hfactor :
      bivLeft Q * bivRight Q * (bivLeft E.f - bivRight E.f) =
        (bivLeft PowerSeries.X - bivRight PowerSeries.X) *
          (1 - bivLeft PowerSeries.X * bivRight PowerSeries.X) := by
    calc
      bivLeft Q * bivRight Q * (bivLeft E.f - bivRight E.f)
          = bivLeft (Q * E.f) * bivRight Q - bivLeft Q * bivRight (Q * E.f) := by
            rw [map_mul, map_mul]
            ring
      _ = bivLeft PowerSeries.X * bivRight Q - bivLeft Q * bivRight PowerSeries.X := by
            rw [hQEf]
      _ = (bivLeft PowerSeries.X - bivRight PowerSeries.X) *
            (1 - bivLeft PowerSeries.X * bivRight PowerSeries.X) := by
            dsimp [Q]
            simp only [map_add, map_one, map_mul, map_pow, ← bivLeft_C_eq_bivRight_C]
            ring
  have hm := congrArg (bivLeft Q * bivRight Q * ·)
    (biv_sub_mul_matrixBivariateGF_riordanHankelCongr E a)
  have hrhs :
      bivLeft Q * bivRight Q *
          (bivLeft (E.g * E.f * (PowerSeries.mk a).subst E.f) * bivRight E.g -
            bivLeft E.g * bivRight (E.g * E.f * (PowerSeries.mk a).subst E.f)) =
        bivLeft P₂ * bivRight P₁ - bivLeft P₁ * bivRight P₂ := by
    rw [← hP₁, ← hP₂]
    simp only [map_mul]
    ring
  rw [← mul_assoc, hfactor, hrhs] at hm
  have htarget :
      (bivLeft PowerSeries.X - bivRight PowerSeries.X) *
          ((1 - bivLeft PowerSeries.X * bivRight PowerSeries.X) * matrixBivariateGF M) =
        bivLeft P₂ * bivRight P₁ - bivLeft P₁ * bivRight P₂ := by
    rw [one_sub_biv_mul_matrixBivariateGF, matrixBivariateGF_eq_sum_of_support _ B hB]
    exact hpoly
  rw [mul_assoc] at hm
  have heq1 := mul_left_cancel_biv_sub (hm.trans htarget.symm)
  have hu : IsUnit (1 - bivLeft (PowerSeries.X : R⟦X⟧) * bivRight PowerSeries.X) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, bivRight_X]
    simp
  exact matrixBivariateGF_injective (hu.mul_left_cancel heq1)

/-- Infinite lower-triangular congruence `U * J * Uᵀ` on `Matrix ℕ ℕ R`. -/
def ltCongr {R : Type*} [CommRing R] (U J : Matrix ℕ ℕ R) : Matrix ℕ ℕ R :=
  Matrix.of fun i j ↦
    ∑ k ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (j + 1), U i k * J k l * U j l

/-- Symmetry of `ltCongr U J` when `J` is symmetric. -/
theorem ltCongr_symm {R : Type*} [CommRing R] {U J : Matrix ℕ ℕ R}
    (hJ : ∀ k l, J k l = J l k) (i j : ℕ) :
    ltCongr U J i j = ltCongr U J j i := by
  dsimp [ltCongr]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hJ k l]
  ring

/-- Unit-lower-triangular congruence preserves all leading principal determinants. -/
theorem det_leadPrincipal_ltCongr {R : Type*} [CommRing R] {U J : Matrix ℕ ℕ R}
    (hU_lt : ∀ i k, i < k → U i k = 0) (hU_diag : ∀ i, U i i = 1) (n : ℕ) :
    ((ltCongr U J).leadPrincipal n).det = (J.leadPrincipal n).det := by
  have hsub : (ltCongr U J).leadPrincipal n =
      U.leadPrincipal n * J.leadPrincipal n * (U.leadPrincipal n).transpose := by
    ext i j
    rw [Matrix.leadPrincipal_apply, ltCongr, Matrix.of_apply, Matrix.mul_apply,
      Finset.sum_fin_eq_sum_range]
    have hout :
        ∑ l ∈ Finset.range (n + 1),
            (if h : l < n + 1 then
              (U.leadPrincipal n * J.leadPrincipal n) i ⟨l, h⟩ *
                (U.leadPrincipal n).transpose ⟨l, h⟩ j
            else 0) =
          ∑ l ∈ Finset.range (n + 1),
            U j.1 l * ∑ k ∈ Finset.range (i.1 + 1), U i.1 k * J k l := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl' : l < n + 1 := Finset.mem_range.mp hl
      rw [dite_eq_left hl', Matrix.transpose_apply, Matrix.leadPrincipal_apply, Matrix.mul_apply,
        Finset.sum_fin_eq_sum_range]
      have hin :
          ∑ k ∈ Finset.range (n + 1),
              (if hk : k < n + 1 then
                U.leadPrincipal n i ⟨k, hk⟩ * J.leadPrincipal n ⟨k, hk⟩ ⟨l, hl'⟩
              else 0) =
            ∑ k ∈ Finset.range (i.1 + 1), U i.1 k * J k l := by
        trans ∑ k ∈ Finset.range (n + 1), U i.1 k * J k l
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          simp [Finset.mem_range.mp hk]
        · symm
          refine Finset.sum_subset (Finset.range_mono i.2) fun k _ hk2 ↦ ?_
          rw [Finset.mem_range, not_lt] at hk2
          rw [hU_lt i.1 k hk2, zero_mul]
      rw [hin, mul_comm]
    rw [hout]
    have hj_trim :
        ∑ l ∈ Finset.range (n + 1), U j.1 l * ∑ k ∈ Finset.range (i.1 + 1), U i.1 k * J k l =
          ∑ l ∈ Finset.range (j.1 + 1),
            U j.1 l * ∑ k ∈ Finset.range (i.1 + 1), U i.1 k * J k l := by
      symm
      refine Finset.sum_subset (Finset.range_mono j.2) fun l _ hl2 ↦ ?_
      rw [Finset.mem_range, not_lt] at hl2
      rw [hU_lt j.1 l hl2, zero_mul]
    rw [hj_trim]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hU_tri : (U.leadPrincipal n).IsLowerTriangular := fun a b hab ↦
    hU_lt a.1 b.1 (OrderDual.toDual_lt_toDual.mp hab)
  have hU_det : (U.leadPrincipal n).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ hU_tri]
    exact Finset.prod_eq_one fun i _ ↦ hU_diag i.1
  rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hU_det, one_mul, mul_one]

private theorem sum_range_band {R : Type*} [CommRing R] (U : Matrix ℕ ℕ R) (B : ℕ)
    (hU : ∀ i k, B < i - k → U i k = 0) (m : ℕ) (f : ℕ → R) :
    ∑ k ∈ Finset.range (m + 1), U m k * f k =
      ∑ d ∈ Finset.range (B + 1), if d ≤ m then U m (m - d) * f (m - d) else 0 := by
  have hrefl :
      ∑ k ∈ Finset.range (m + 1), U m k * f k =
        ∑ d ∈ Finset.range (m + 1), if d ≤ m then U m (m - d) * f (m - d) else 0 := by
    rw [← Finset.sum_range_reflect (fun k ↦ U m k * f k) (m + 1)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Finset.mem_range] at hd
    rw [ite_eq_left (by omega), show m + 1 - 1 - d = m - d by omega]
  rw [hrefl]
  by_cases hmB : m ≤ B
  · refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hmB)) fun d _ hd2 ↦ ?_
    rw [Finset.mem_range, not_lt] at hd2
    exact ite_eq_right (by omega)
  · symm
    refine Finset.sum_subset (Finset.range_mono (by omega : B + 1 ≤ m + 1)) fun d hd1 hd2 ↦ ?_
    rw [Finset.mem_range] at hd1
    rw [Finset.mem_range, not_lt] at hd2
    rw [ite_eq_left (by omega), hU m (m - d) (by omega), zero_mul]

/-- Bandwidth-bounded evaluation of `ltCongr U J` as a `(B + 1) × (B + 1)` finite sum. -/
theorem ltCongr_apply_of_bandwidth {R : Type*} [CommRing R] {U J : Matrix ℕ ℕ R}
    (B : ℕ) (hU : ∀ i k, B < i - k → U i k = 0) (i j : ℕ) :
    ltCongr U J i j =
      ∑ d₁ ∈ Finset.range (B + 1), ∑ d₂ ∈ Finset.range (B + 1),
        if d₁ ≤ i ∧ d₂ ≤ j then U i (i - d₁) * J (i - d₁) (j - d₂) * U j (j - d₂) else 0 := by
  dsimp [ltCongr]
  have h1 :
      (∑ k ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (j + 1), U i k * J k l * U j l) =
        ∑ k ∈ Finset.range (i + 1), U i k * ∑ l ∈ Finset.range (j + 1), U j l * J k l := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [h1, sum_range_band U B hU i]
  refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
  by_cases hd₁ : d₁ ≤ i
  · rw [ite_eq_left hd₁, sum_range_band U B hU j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
    by_cases hd₂ : d₂ ≤ j
    · rw [ite_eq_left hd₂, ite_eq_left ⟨hd₁, hd₂⟩]
      ring
    · rw [ite_eq_right hd₂, mul_zero, ite_eq_right fun h ↦ hd₂ h.2]
  · rw [ite_eq_right hd₁]
    symm
    refine Finset.sum_eq_zero fun d₂ _ ↦ ite_eq_right fun h ↦ hd₁ h.1

end CongruenceMachinery

end Papers.arxiv_2505_16718
