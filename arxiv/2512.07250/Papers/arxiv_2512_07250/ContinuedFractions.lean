module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil, "Non-Hermitian
   Bose-Hubbard-like quantum models", arXiv:2512.07250 (v1), https://arxiv.org/abs/2512.07250,
   DOI: https://doi.org/10.1088/1742-6596/3152/1/012023. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (CC-BY-4.0, https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Tridiagonal Hamiltonians, Continued Fractions, and Fixed-Point Convergence

This module formalizes the tridiagonal matrix factorization, finite continued-fraction Green's
function representation, and fixed-point convergence analysis for non-Hermitian tridiagonal
quantum Hamiltonians.

## Main declarations

- `IsTridiagonal`, `tridiagMatrix`, `tridiagMatrix_isTridiagonal`,
  `tridiagMatrix_conjTranspose`, `tridiagMatrix_transpose`: finite tridiagonal matrices and their
  transpose and conjugate-transpose identities.
- `cfDenom`, `cfValue`, `upperBidiag`, `lowerBidiag`, `tridiag_sub_scalar_eq_ufl`,
  `det_tridiag_sub_scalar`, `secular_iff_cfDenom_zero`, `greensFunction_zero_zero_eq_cfValue`:
  backward continued-fraction recurrence, unit bidiagonal $\mathcal{U}\mathcal{F}\mathcal{L}$
  factorization of $H - E I$, secular determinant reduction, and the $(0,0)$ resolvent entry.
- `ubh2Hamiltonian_cfValue_zero`: concrete verification of the continued-fraction Green's
  function identity on the two-site non-Hermitian Bose-Hubbard Hamiltonian at $\gamma = 1/2$ and
  $z = 0$.
- `cfStep`, `cfFixedPlus`, `cfFixedMinus`, `cfStep_cfFixedPlus`, `cfStep_cfFixedMinus`,
  `cfFixedMinus_mul_cfFixedPlus`, `hasDerivAt_cfStep`, `hasDerivAt_cfStep_of_fixed`,
  `cfFixedMinus_attracting_and_cfFixedPlus_repelling`, `cfFixed_sq_div_two_delta`,
  `tendsto_iterate_cfStep`: fixed-point analysis and contraction convergence of the scaled
  stationary continued-fraction map.

## Source correspondence

- Tridiagonal Hamiltonians and conjugate transpose: `\label{trufinkit}`.
- Green's function continued-fraction formula: `\label{Virendra}`.
- Bidiagonal $\mathcal{U}\mathcal{F}\mathcal{L}$ factorization and backward continued-fraction
  recurrence: `\label{finkit}`, `\label{cf}`.
- Two-site non-Hermitian Bose-Hubbard sanity check: `\label{dopp2}`.
- Stationary continued-fraction map, fixed points, and derivative stability: `\label{fpcf}`,
  `\label{tyfps}`.
-/

@[expose] public section

namespace Papers.arxiv_2512_07250

open scoped Matrix

/-! ### Finite Tridiagonal Matrices -/

/-- A square matrix indexed by `Fin N` is tridiagonal if all entries outside the main diagonal
and its immediate superdiagonal and subdiagonal vanish. -/
def IsTridiagonal {R : Type*} [Zero R] {N : ℕ} (H : Matrix (Fin N) (Fin N) R) : Prop :=
  ∀ i j : Fin N, 1 < Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) → H i j = 0

/-- Construct an `N × N` tridiagonal matrix with main diagonal `a`, superdiagonal `b`, and
subdiagonal `c`. -/
def tridiagMatrix {R : Type*} [Zero R] (N : ℕ) (a : Fin N → R) (b c : Fin (N - 1) → R) :
    Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦
    if _h0 : i = j then a i
    else if h1 : j.val = i.val + 1 then b ⟨i.val, by omega⟩
    else if h2 : i.val = j.val + 1 then c ⟨j.val, by omega⟩
    else 0

@[simp]
theorem tridiagMatrix_apply_diag {R : Type*} [Zero R] (N : ℕ)
    (a : Fin N → R) (b c : Fin (N - 1) → R) (i : Fin N) :
    tridiagMatrix N a b c i i = a i := by
  simp [tridiagMatrix]

theorem tridiagMatrix_apply_superdiag {R : Type*} [Zero R] (N : ℕ)
    (a : Fin N → R) (b c : Fin (N - 1) → R) (i j : Fin N) (h : j.val = i.val + 1) :
    tridiagMatrix N a b c i j = b ⟨i.val, by omega⟩ := by
  have hij : i ≠ j := fun heq ↦ by subst heq; omega
  simp [tridiagMatrix, hij, h]

theorem tridiagMatrix_apply_subdiag {R : Type*} [Zero R] (N : ℕ)
    (a : Fin N → R) (b c : Fin (N - 1) → R) (i j : Fin N) (h : i.val = j.val + 1) :
    tridiagMatrix N a b c i j = c ⟨j.val, by omega⟩ := by
  have hij : i ≠ j := fun heq ↦ by subst heq; omega
  have h1 : ¬ j.val = i.val + 1 := by omega
  rw [tridiagMatrix, Matrix.of_apply, dite_eq_right hij, dite_eq_right h1, dite_eq_left h]

theorem tridiagMatrix_apply_of_one_lt {R : Type*} [Zero R] (N : ℕ)
    (a : Fin N → R) (b c : Fin (N - 1) → R) (i j : Fin N)
    (h : 1 < Int.natAbs ((i.val : ℤ) - (j.val : ℤ))) :
    tridiagMatrix N a b c i j = 0 := by
  have hij : i ≠ j := fun heq ↦ by subst heq; simp at h
  have h1 : ¬ j.val = i.val + 1 := by omega
  have h2 : ¬ i.val = j.val + 1 := by omega
  simp [tridiagMatrix, hij, h1, h2]

/-- Every matrix produced by `tridiagMatrix` satisfies `IsTridiagonal`. -/
theorem tridiagMatrix_isTridiagonal {R : Type*} [Zero R] (N : ℕ)
    (a : Fin N → R) (b c : Fin (N - 1) → R) :
    IsTridiagonal (tridiagMatrix N a b c) :=
  fun i j h ↦ tridiagMatrix_apply_of_one_lt N a b c i j h

/-- Conjugate transposition of a tridiagonal matrix conjugates all entries and swaps the
superdiagonal and subdiagonal. -/
theorem tridiagMatrix_conjTranspose {R : Type*} [Semiring R] [StarRing R] (N : ℕ)
    (a : Fin N → R) (b c : Fin (N - 1) → R) :
    (tridiagMatrix N a b c)ᴴ =
      tridiagMatrix N (fun k ↦ star (a k)) (fun k ↦ star (c k)) (fun k ↦ star (b k)) := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases h1 : j.val = i.val + 1
    · rw [tridiagMatrix_apply_superdiag _ _ _ _ _ _ h1,
        tridiagMatrix_apply_subdiag _ _ _ _ _ _ h1]
    · by_cases h2 : i.val = j.val + 1
      · rw [tridiagMatrix_apply_subdiag _ _ _ _ _ _ h2,
          tridiagMatrix_apply_superdiag _ _ _ _ _ _ h2]
      · have hne_val : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
        have habs1 : 1 < Int.natAbs ((j.val : ℤ) - (i.val : ℤ)) := by omega
        have habs2 : 1 < Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) := by omega
        rw [tridiagMatrix_apply_of_one_lt _ _ _ _ _ _ habs1,
          tridiagMatrix_apply_of_one_lt _ _ _ _ _ _ habs2, star_zero]

/-- Transposition of a tridiagonal matrix swaps the superdiagonal and subdiagonal. -/
theorem tridiagMatrix_transpose {R : Type*} [Zero R] (N : ℕ)
    (a : Fin N → R) (b c : Fin (N - 1) → R) :
    (tridiagMatrix N a b c)ᵀ = tridiagMatrix N a c b := by
  ext i j
  rw [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases h1 : j.val = i.val + 1
    · rw [tridiagMatrix_apply_superdiag _ _ _ _ _ _ h1,
        tridiagMatrix_apply_subdiag _ _ _ _ _ _ h1]
    · by_cases h2 : i.val = j.val + 1
      · rw [tridiagMatrix_apply_subdiag _ _ _ _ _ _ h2,
          tridiagMatrix_apply_superdiag _ _ _ _ _ _ h2]
      · have hne_val : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
        have habs1 : 1 < Int.natAbs ((j.val : ℤ) - (i.val : ℤ)) := by omega
        have habs2 : 1 < Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) := by omega
        rw [tridiagMatrix_apply_of_one_lt _ _ _ _ _ _ habs1,
          tridiagMatrix_apply_of_one_lt _ _ _ _ _ _ habs2]

/-! ### Continued-Fraction Recurrence and $\mathcal{U}\mathcal{F}\mathcal{L}$ Factorization -/

/-- Backward continued-fraction denominator $1/f_k$ computed from $k = N - 1$ down to $0$. -/
def cfDenom {𝔽 : Type*} [Field 𝔽] {N : ℕ} (a : Fin N → 𝔽) (b c : Fin (N - 1) → 𝔽)
    (E : 𝔽) (k : Fin N) : 𝔽 :=
  if hk : k.val + 1 < N then
    let k' : Fin N := ⟨k.val + 1, hk⟩
    let idx : Fin (N - 1) := ⟨k.val, by omega⟩
    a k - E - b idx * (cfDenom a b c E k')⁻¹ * c idx
  else
    a k - E
termination_by N - 1 - k.val
decreasing_by
  omega

/-- Backward continued-fraction iterate $f_k = (1/f_k)^{-1}$ computed from $k = N - 1$ down to
$0$. -/
def cfValue {𝔽 : Type*} [Field 𝔽] {N : ℕ} (a : Fin N → 𝔽) (b c : Fin (N - 1) → 𝔽)
    (E : 𝔽) (k : Fin N) : 𝔽 :=
  (cfDenom a b c E k)⁻¹

theorem cfValue_def {𝔽 : Type*} [Field 𝔽] {N : ℕ} (a : Fin N → 𝔽) (b c : Fin (N - 1) → 𝔽)
    (E : 𝔽) (k : Fin N) :
    cfValue a b c E k = (cfDenom a b c E k)⁻¹ :=
  rfl

theorem cfDenom_last {𝔽 : Type*} [Field 𝔽] {N : ℕ} (a : Fin N → 𝔽) (b c : Fin (N - 1) → 𝔽)
    (E : 𝔽) (k : Fin N) (hk : k.val + 1 = N) :
    cfDenom a b c E k = a k - E := by
  rw [cfDenom, dite_eq_right]
  intro h
  omega

theorem cfDenom_step {𝔽 : Type*} [Field 𝔽] {N : ℕ} (a : Fin N → 𝔽) (b c : Fin (N - 1) → 𝔽)
    (E : 𝔽) (k : Fin N) (hk : k.val + 1 < N) :
    cfDenom a b c E k =
      a k - E - b ⟨k.val, by omega⟩ * cfValue a b c E ⟨k.val + 1, hk⟩ * c ⟨k.val, by omega⟩ := by
  rw [cfDenom, dite_eq_left hk]
  rfl

/-- Unit upper bidiagonal `N × N` matrix with `1` on the main diagonal and `-u k` at `(k, k + 1)`.
-/
def upperBidiag {R : Type*} [Zero R] [One R] [Neg R] (N : ℕ) (u : Fin (N - 1) → R) :
    Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦
    if _h0 : i = j then 1
    else if h1 : j.val = i.val + 1 then -u ⟨i.val, by omega⟩
    else 0

/-- Unit lower bidiagonal `N × N` matrix with `1` on the main diagonal and `-v k` at `(k + 1, k)`.
-/
def lowerBidiag {R : Type*} [Zero R] [One R] [Neg R] (N : ℕ) (v : Fin (N - 1) → R) :
    Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦
    if _h0 : i = j then 1
    else if h1 : i.val = j.val + 1 then -v ⟨j.val, by omega⟩
    else 0

/-- The determinant of a unit upper bidiagonal matrix over a commutative ring is `1`. -/
theorem det_upperBidiag {R : Type*} [CommRing R] (N : ℕ) (u : Fin (N - 1) → R) :
    (upperBidiag N u).det = 1 := by
  have htri : (upperBidiag N u).IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := Fin.ne_of_gt hij
    have h1 : ¬ j.val = i.val + 1 := by
      have : j.val < i.val := hij
      omega
    simp [upperBidiag, hne, h1]
  exact (Matrix.det_of_isUpperTriangular htri).trans (by simp [upperBidiag])

/-- The determinant of a unit lower bidiagonal matrix over a commutative ring is `1`. -/
theorem det_lowerBidiag {R : Type*} [CommRing R] (N : ℕ) (v : Fin (N - 1) → R) :
    (lowerBidiag N v).det = 1 := by
  have htri : (lowerBidiag N v).IsLowerTriangular := by
    intro i j hij
    have hij' : i.val < j.val := hij
    have hne : i ≠ j := by omega
    have h1 : ¬ i.val = j.val + 1 := by omega
    simp [lowerBidiag, hne, h1]
  exact (Matrix.det_of_isLowerTriangular (lowerBidiag N v) htri).trans (by simp [lowerBidiag])

private lemma mul_diagonal_mul_apply {R : Type*} [Semiring R] {N : ℕ}
    (U L : Matrix (Fin N) (Fin N) R) (d : Fin N → R) (i j : Fin N) :
    (U * Matrix.diagonal d * L) i j = ∑ m : Fin N, U i m * d m * L m j := by
  simp [Matrix.mul_apply, Matrix.diagonal]

/-- Exact $\mathcal{U}\mathcal{F}\mathcal{L}$ bidiagonal factorization of the shifted tridiagonal
matrix $H - E I$ whenever all tail continued-fraction denominators $1/f_k$ ($k \ge 1$) are
nonzero. -/
theorem tridiag_sub_scalar_eq_ufl {𝔽 : Type*} [Field 𝔽] (N : ℕ)
    (a : Fin N → 𝔽) (b c : Fin (N - 1) → 𝔽) (E : 𝔽)
    (hden : ∀ k : Fin N, 0 < k.val → cfDenom a b c E k ≠ 0) :
    let u : Fin (N - 1) → 𝔽 := fun idx ↦ -b idx * cfValue a b c E ⟨idx.val + 1, by omega⟩
    let v : Fin (N - 1) → 𝔽 := fun idx ↦ -cfValue a b c E ⟨idx.val + 1, by omega⟩ * c idx
    let d : Fin N → 𝔽 := fun k ↦ cfDenom a b c E k
    tridiagMatrix N a b c - E • 1 = upperBidiag N u * Matrix.diagonal d * lowerBidiag N v := by
  intro u v d
  ext i j
  rw [mul_diagonal_mul_apply]
  have hU_supp : ∀ m : Fin N, m.val ≠ i.val → m.val ≠ i.val + 1 → upperBidiag N u i m = 0 := by
    intro m hm0 hm1
    have hne : i ≠ m := fun h ↦ hm0 (congrArg Fin.val h).symm
    simp [upperBidiag, hne, hm1]
  have hL_supp : ∀ m : Fin N, m.val ≠ j.val → m.val ≠ j.val + 1 → lowerBidiag N v m j = 0 := by
    intro m hm0 hm1
    have hne : m ≠ j := fun h ↦ hm0 (congrArg Fin.val h)
    simp [lowerBidiag, hne, hm1]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i.val + 1 < N
    · let i' : Fin N := ⟨i.val + 1, hi⟩
      have hne_ii' : i ≠ i' := by
        intro h
        have := congrArg Fin.val h
        dsimp [i'] at this
        omega
      rw [Finset.sum_eq_add i i' hne_ii']
      · have hUi : upperBidiag N u i i = 1 := by simp [upperBidiag]
        have hLi : lowerBidiag N v i i = 1 := by simp [lowerBidiag]
        have hUi' : upperBidiag N u i i' = b ⟨i.val, by omega⟩ * cfValue a b c E i' := by
          simp [upperBidiag, hne_ii', i', u]
        have hLi' : lowerBidiag N v i' i = cfValue a b c E i' * c ⟨i.val, by omega⟩ := by
          simp [lowerBidiag, hne_ii'.symm, i', v]
        have hden_i' : cfDenom a b c E i' ≠ 0 := hden i' (by dsimp [i']; omega)
        have hvd : cfValue a b c E i' * d i' = 1 := inv_mul_cancel₀ hden_i'
        rw [hUi, hLi, hUi', hLi']
        simp only [Matrix.sub_apply, tridiagMatrix_apply_diag, Matrix.smul_apply,
          Matrix.one_apply_eq, smul_eq_mul, mul_one, one_mul]
        have hd_i : d i =
            a i - E - b ⟨i.val, by omega⟩ * cfValue a b c E i' * c ⟨i.val, by omega⟩ :=
          cfDenom_step a b c E i hi
        dsimp only [d] at hd_i ⊢
        calc
          a i - E = (a i - E - b ⟨i.val, by omega⟩ * cfValue a b c E i' * c ⟨i.val, by omega⟩) +
              b ⟨i.val, by omega⟩ * (cfValue a b c E i' * cfDenom a b c E i') *
                cfValue a b c E i' * c ⟨i.val, by omega⟩ := by
            rw [hvd]
            ring
          _ = cfDenom a b c E i +
              b ⟨i.val, by omega⟩ * cfValue a b c E i' * cfDenom a b c E i' *
                (cfValue a b c E i' * c ⟨i.val, by omega⟩) := by
            rw [← hd_i]
            ring
      · intro m _ hm
        have hm0 : m.val ≠ i.val := fun h ↦ hm.1 (Fin.ext h)
        have hm1 : m.val ≠ i.val + 1 := fun h ↦ hm.2 (Fin.ext h)
        rw [hU_supp m hm0 hm1]
        ring
      · simp
      · simp
    · rw [Finset.sum_eq_single i]
      · have hUi : upperBidiag N u i i = 1 := by simp [upperBidiag]
        have hLi : lowerBidiag N v i i = 1 := by simp [lowerBidiag]
        rw [hUi, hLi]
        simp only [Matrix.sub_apply, tridiagMatrix_apply_diag, Matrix.smul_apply,
          Matrix.one_apply_eq, smul_eq_mul, mul_one, one_mul]
        exact (cfDenom_last a b c E i (by omega)).symm
      · intro m _ hm_i
        have hm0 : m.val ≠ i.val := fun h ↦ hm_i (Fin.ext h)
        have hm1 : m.val ≠ i.val + 1 := by omega
        rw [hU_supp m hm0 hm1]
        ring
      · intro hi_mem
        exact False.elim (hi_mem (Finset.mem_univ i))
  · by_cases h1 : j.val = i.val + 1
    · rw [Finset.sum_eq_single j]
      · have hUj : upperBidiag N u i j = b ⟨i.val, by omega⟩ * cfValue a b c E j := by
          have hj_eq : j = ⟨i.val + 1, by omega⟩ := Fin.ext h1
          simp [upperBidiag, hij, h1, u, ← hj_eq]
        have hLj : lowerBidiag N v j j = 1 := by simp [lowerBidiag]
        have hden_j : cfDenom a b c E j ≠ 0 := hden j (by omega)
        have hvd : cfValue a b c E j * d j = 1 := inv_mul_cancel₀ hden_j
        rw [hUj, hLj]
        simp only [Matrix.sub_apply, tridiagMatrix_apply_superdiag N a b c i j h1,
          Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero, sub_zero, mul_one]
        calc
          b ⟨i.val, by omega⟩ = b ⟨i.val, by omega⟩ * (cfValue a b c E j * d j) := by
            rw [hvd, mul_one]
          _ = b ⟨i.val, by omega⟩ * cfValue a b c E j * d j := by ring
      · intro m _ hmj
        by_cases hmi : m = i
        · subst hmi
          have hm0 : m.val ≠ j.val := by omega
          have hm1 : m.val ≠ j.val + 1 := by omega
          rw [hL_supp m hm0 hm1]
          ring
        · have hm0 : m.val ≠ i.val := fun h ↦ hmi (Fin.ext h)
          have hm1 : m.val ≠ i.val + 1 := fun h ↦ hmj (Fin.ext (by omega))
          rw [hU_supp m hm0 hm1]
          ring
      · intro hj_mem
        exact False.elim (hj_mem (Finset.mem_univ j))
    · by_cases h2 : i.val = j.val + 1
      · rw [Finset.sum_eq_single i]
        · have hUi : upperBidiag N u i i = 1 := by simp [upperBidiag]
          have hLi : lowerBidiag N v i j = cfValue a b c E i * c ⟨j.val, by omega⟩ := by
            have hi_eq : i = ⟨j.val + 1, by omega⟩ := Fin.ext h2
            simp [lowerBidiag, hij, h2, v, ← hi_eq]
          have hden_i : cfDenom a b c E i ≠ 0 := hden i (by omega)
          have hdv : d i * cfValue a b c E i = 1 := mul_inv_cancel₀ hden_i
          rw [hUi, hLi]
          simp only [Matrix.sub_apply, tridiagMatrix_apply_subdiag N a b c i j h2,
            Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero, sub_zero, one_mul]
          calc
            c ⟨j.val, by omega⟩ = (d i * cfValue a b c E i) * c ⟨j.val, by omega⟩ := by
              rw [hdv, one_mul]
            _ = d i * (cfValue a b c E i * c ⟨j.val, by omega⟩) := by ring
        · intro m _ hmi
          have hm0 : m.val ≠ i.val := fun h ↦ hmi (Fin.ext h)
          by_cases hm1 : m.val = i.val + 1
          · have hmj0 : m.val ≠ j.val := by omega
            have hmj1 : m.val ≠ j.val + 1 := by omega
            rw [hL_supp m hmj0 hmj1]
            ring
          · rw [hU_supp m hm0 hm1]
            ring
        · intro hi_mem
          exact False.elim (hi_mem (Finset.mem_univ i))
      · have habs : 1 < Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) := by
          have : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
          omega
        simp only [Matrix.sub_apply, tridiagMatrix_apply_of_one_lt N a b c i j habs,
          Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero, sub_zero]
        symm
        apply Finset.sum_eq_zero
        intro m _
        by_cases hmi : m.val = i.val ∨ m.val = i.val + 1
        · have hmj0 : m.val ≠ j.val := by omega
          have hmj1 : m.val ≠ j.val + 1 := by omega
          rw [hL_supp m hmj0 hmj1]
          ring
        · push Not at hmi
          rw [hU_supp m hmi.1 hmi.2]
          ring

/-- The characteristic polynomial determinant $\det(H - E I)$ factors as the product of all
continued-fraction denominators $1/f_k$. -/
theorem det_tridiag_sub_scalar {𝔽 : Type*} [Field 𝔽] (N : ℕ)
    (a : Fin N → 𝔽) (b c : Fin (N - 1) → 𝔽) (E : 𝔽)
    (hden : ∀ k : Fin N, 0 < k.val → cfDenom a b c E k ≠ 0) :
    (tridiagMatrix N a b c - E • 1).det = ∏ k : Fin N, cfDenom a b c E k := by
  rw [tridiag_sub_scalar_eq_ufl N a b c E hden]
  rw [Matrix.det_mul, Matrix.det_mul, det_upperBidiag, det_lowerBidiag, Matrix.det_diagonal]
  ring

/-- When all tail denominators $1/f_k$ ($k \ge 1$) are nonzero, $E$ is an eigenvalue of $H$ if
and only if the top continued-fraction denominator $1/f_0$ vanishes. -/
theorem secular_iff_cfDenom_zero {𝔽 : Type*} [Field 𝔽] (N : ℕ) (hN : 1 ≤ N)
    (a : Fin N → 𝔽) (b c : Fin (N - 1) → 𝔽) (E : 𝔽)
    (hden : ∀ k : Fin N, 0 < k.val → cfDenom a b c E k ≠ 0) :
    (tridiagMatrix N a b c - E • 1).det = 0 ↔ cfDenom a b c E ⟨0, hN⟩ = 0 := by
  rw [det_tridiag_sub_scalar N a b c E hden, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨k, -, hk⟩
    by_cases hk0 : k.val = 0
    · have : k = ⟨0, hN⟩ := Fin.ext hk0
      rwa [← this]
    · exact False.elim (hden k (by omega) hk)
  · intro h0
    exact ⟨⟨0, hN⟩, Finset.mem_univ _, h0⟩

private lemma upperBidiag_mul_col_zero_eq_one {𝔽 : Type*} [Field 𝔽] {N : ℕ} (hN : 1 ≤ N)
    (u : Fin (N - 1) → 𝔽) (Y : Matrix (Fin N) (Fin N) 𝔽)
    (hUY : upperBidiag N u * Y = 1) :
    (∀ k : Fin N, 0 < k.val → Y k ⟨0, hN⟩ = 0) ∧ Y ⟨0, hN⟩ ⟨0, hN⟩ = 1 := by
  have hcol : ∀ (d : ℕ) (k : Fin N), N - 1 - k.val = d → 0 < k.val → Y k ⟨0, hN⟩ = 0 := by
    intro d
    induction d with
    | zero =>
      intro k hd hkpos
      have hk_last : ¬ k.val + 1 < N := by omega
      have h1 : (upperBidiag N u * Y) k ⟨0, hN⟩ = 0 := by
        rw [hUY]
        have hne : k ≠ ⟨0, hN⟩ := fun h ↦ by
          have := congrArg Fin.val h
          dsimp at this
          omega
        simp [Matrix.one_apply_ne hne]
      rw [Matrix.mul_apply, Finset.sum_eq_single k] at h1
      · have hUk : upperBidiag N u k k = 1 := by simp [upperBidiag]
        rwa [hUk, one_mul] at h1
      · intro m _ hmk
        have hm0 : m.val ≠ k.val := fun h ↦ hmk (Fin.ext h)
        have hm1 : m.val ≠ k.val + 1 := by omega
        have hne : k ≠ m := fun h ↦ hm0 (congrArg Fin.val h).symm
        have hUm : upperBidiag N u k m = 0 := by simp [upperBidiag, hne, hm1]
        rw [hUm, zero_mul]
      · intro hk_mem
        exact False.elim (hk_mem (Finset.mem_univ k))
    | succ d ih =>
      intro k hd hkpos
      have hk_lt : k.val + 1 < N := by omega
      let k' : Fin N := ⟨k.val + 1, hk_lt⟩
      have hk'_zero : Y k' ⟨0, hN⟩ = 0 := ih k' (by dsimp [k']; omega) (by dsimp [k']; omega)
      have hne_kk' : k ≠ k' := fun h ↦ by
        have := congrArg Fin.val h
        dsimp [k'] at this
        omega
      have h1 : (upperBidiag N u * Y) k ⟨0, hN⟩ = 0 := by
        rw [hUY]
        have hne : k ≠ ⟨0, hN⟩ := fun h ↦ by
          have := congrArg Fin.val h
          dsimp at this
          omega
        simp [Matrix.one_apply_ne hne]
      rw [Matrix.mul_apply, Finset.sum_eq_add k k' hne_kk'] at h1
      · have hUk : upperBidiag N u k k = 1 := by simp [upperBidiag]
        rw [hUk, one_mul, hk'_zero, mul_zero, add_zero] at h1
        exact h1
      · intro m _ hm
        have hm0 : m.val ≠ k.val := fun h ↦ hm.1 (Fin.ext h)
        have hm1 : m.val ≠ k.val + 1 := fun h ↦ hm.2 (Fin.ext h)
        have hne : k ≠ m := fun h ↦ hm0 (congrArg Fin.val h).symm
        have hUm : upperBidiag N u k m = 0 := by simp [upperBidiag, hne, hm1]
        rw [hUm, zero_mul]
      · simp
      · simp
  have hpos : ∀ k : Fin N, 0 < k.val → Y k ⟨0, hN⟩ = 0 :=
    fun k hk ↦ hcol (N - 1 - k.val) k rfl hk
  refine ⟨hpos, ?_⟩
  let k0 : Fin N := ⟨0, hN⟩
  have h1 : (upperBidiag N u * Y) k0 k0 = 1 := by
    rw [hUY]
    simp
  rw [Matrix.mul_apply, Finset.sum_eq_single k0] at h1
  · have hUk0 : upperBidiag N u k0 k0 = 1 := by simp [upperBidiag]
    rwa [hUk0, one_mul] at h1
  · intro m _ hmk0
    have hmpos : 0 < m.val := by
      have : m.val ≠ 0 := fun h ↦ hmk0 (Fin.ext h)
      omega
    rw [hpos m hmpos, mul_zero]
  · intro hk0_mem
    exact False.elim (hk0_mem (Finset.mem_univ k0))

/-- When all continued-fraction denominators $1/f_k$ ($0 \le k < N$) are nonzero, $H - z I$ is
invertible and the $(0,0)$ entry of the Green's function $(H - z I)^{-1}$ equals the finite
continued fraction $f_0(z)$. -/
theorem greensFunction_zero_zero_eq_cfValue {𝔽 : Type*} [Field 𝔽] (N : ℕ) (hN : 1 ≤ N)
    (a : Fin N → 𝔽) (b c : Fin (N - 1) → 𝔽) (z : 𝔽)
    (hden : ∀ k : Fin N, cfDenom a b c z k ≠ 0) :
    IsUnit (tridiagMatrix N a b c - z • 1) ∧
      ((tridiagMatrix N a b c - z • 1)⁻¹) ⟨0, hN⟩ ⟨0, hN⟩ = cfValue a b c z ⟨0, hN⟩ := by
  have htail : ∀ k : Fin N, 0 < k.val → cfDenom a b c z k ≠ 0 := fun k _ ↦ hden k
  have hdet_ne : (tridiagMatrix N a b c - z • 1).det ≠ 0 := by
    rw [det_tridiag_sub_scalar N a b c z htail, Finset.prod_ne_zero_iff]
    exact fun k _ ↦ hden k
  have hunit : IsUnit (tridiagMatrix N a b c - z • 1) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
  refine ⟨hunit, ?_⟩
  let u : Fin (N - 1) → 𝔽 := fun idx ↦ -b idx * cfValue a b c z ⟨idx.val + 1, by omega⟩
  let v : Fin (N - 1) → 𝔽 := fun idx ↦ -cfValue a b c z ⟨idx.val + 1, by omega⟩ * c idx
  let d : Fin N → 𝔽 := fun k ↦ cfDenom a b c z k
  let X : Matrix (Fin N) (Fin N) 𝔽 := (tridiagMatrix N a b c - z • 1)⁻¹
  have hmul_inv : (tridiagMatrix N a b c - z • 1) * X = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_ne)
  rw [tridiag_sub_scalar_eq_ufl N a b c z htail] at hmul_inv
  have hassoc : upperBidiag N u * (Matrix.diagonal d * (lowerBidiag N v * X)) = 1 := by
    simp only [Matrix.mul_assoc] at hmul_inv
    exact hmul_inv
  let k0 : Fin N := ⟨0, hN⟩
  have hY00 : (Matrix.diagonal d * (lowerBidiag N v * X)) k0 k0 = 1 :=
    (upperBidiag_mul_col_zero_eq_one hN u (Matrix.diagonal d * (lowerBidiag N v * X)) hassoc).2
  have hLX00 : (lowerBidiag N v * X) k0 k0 = X k0 k0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single k0]
    · have hLk0 : lowerBidiag N v k0 k0 = 1 := by simp [lowerBidiag]
      rw [hLk0, one_mul]
    · intro m _ hmk0
      have hm0 : k0 ≠ m := hmk0.symm
      have hm1 : ¬ k0.val = m.val + 1 := by dsimp [k0]; omega
      have hLm : lowerBidiag N v k0 m = 0 := by simp [lowerBidiag, hm0, hm1]
      rw [hLm, zero_mul]
    · intro hk0_mem
      exact False.elim (hk0_mem (Finset.mem_univ k0))
  rw [Matrix.mul_apply, Finset.sum_eq_single k0] at hY00
  · rw [Matrix.diagonal_apply_eq, hLX00] at hY00
    rw [cfValue_def]
    exact eq_inv_of_mul_eq_one_right hY00
  · intro m _ hmk0
    rw [Matrix.diagonal_apply_ne _ hmk0.symm, zero_mul]
  · intro hk0_mem
    exact False.elim (hk0_mem (Finset.mem_univ k0))

/-- Concrete intended-domain verification on the two-site non-Hermitian Bose-Hubbard Hamiltonian
$H_{(UBH)}^{(2)}(\gamma) = \begin{pmatrix} -i\gamma & 1 \\ 1 & i\gamma \end{pmatrix}$ at
$\gamma = 1/2$ and $z = 0$, evaluating the $(0,0)$ Green's function entry to $-\frac{2}{3}i$. -/
theorem ubh2Hamiltonian_cfValue_zero :
    let a : Fin 2 → ℂ := ![-Complex.I / 2, Complex.I / 2]
    let b : Fin 1 → ℂ := ![1]
    let c : Fin 1 → ℂ := ![1]
    (∀ k : Fin 2, cfDenom a b c 0 k ≠ 0) ∧
      ((tridiagMatrix 2 a b c - (0 : ℂ) • 1)⁻¹) ⟨0, by omega⟩ ⟨0, by omega⟩ =
        -(2 / 3 : ℂ) * Complex.I := by
  intro a b c
  have h1 : cfDenom a b c 0 ⟨1, by omega⟩ = Complex.I / 2 := by
    rw [cfDenom_last a b c 0 ⟨1, by omega⟩ rfl]
    simp [a]
  have h0 : cfDenom a b c 0 ⟨0, by omega⟩ = (3 / 2 : ℂ) * Complex.I := by
    rw [cfDenom_step a b c 0 ⟨0, by omega⟩ (Nat.lt_succ_self 1), cfValue_def, h1]
    have ha0 : a ⟨0, by omega⟩ = -Complex.I / 2 := rfl
    have hb0 : b ⟨0, by omega⟩ = 1 := rfl
    have hc0 : c ⟨0, by omega⟩ = 1 := rfl
    rw [ha0, hb0, hc0]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hden : ∀ k : Fin 2, cfDenom a b c 0 k ≠ 0 := by
    intro k
    fin_cases k
    · rw [h0]
      exact mul_ne_zero (by norm_num) Complex.I_ne_zero
    · rw [h1]
      exact div_ne_zero Complex.I_ne_zero (by norm_num)
  refine ⟨hden, ?_⟩
  rw [(greensFunction_zero_zero_eq_cfValue 2 (by omega) a b c 0 hden).2, cfValue_def, h0]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  ring_nf
  rw [Complex.I_sq]
  ring

/-! ### Fixed-Point Attraction Convergence -/

/-- General stationary (`k`-independent) continued-fraction map
`f ↦ 1 / (β - E - α^2 f)`. -/
noncomputable def cfStationaryStep (α β E f : ℝ) : ℝ :=
  1 / (β - E - α ^ 2 * f)

/-- The scaled stationary continued-fraction iteration map $f \mapsto \frac{2}{2\beta - f}$. -/
noncomputable def cfStep (β f : ℝ) : ℝ :=
  2 / (2 * β - f)

/-- At `α = 1 / √2` and `E = 0`, `cfStationaryStep` reduces identically to `cfStep`
(`\label{fpcf}` → `\label{ipro}`). -/
theorem cfStationaryStep_inv_sqrt_two (β f : ℝ) :
    cfStationaryStep (1 / Real.sqrt 2) β 0 f = cfStep β f := by
  unfold cfStationaryStep cfStep
  have hsq : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hsq, sub_zero]
  by_cases hden : 2 * β - f = 0
  · have hden2 : β - 1 / 2 * f = 0 := by linarith
    rw [hden, hden2, div_zero, div_zero]
  · have hden2 : β - 1 / 2 * f ≠ 0 := by
      intro h0
      apply hden
      linarith
    field_simp [hden, hden2]

/-- The larger fixed point $\beta + \sqrt{\beta^2 - 2}$ of `cfStep β`. -/
noncomputable def cfFixedPlus (β : ℝ) : ℝ :=
  β + Real.sqrt (β ^ 2 - 2)

/-- Equation lemma for `cfFixedPlus`. -/
theorem cfFixedPlus_def (β : ℝ) : cfFixedPlus β = β + Real.sqrt (β ^ 2 - 2) :=
  rfl

/-- The smaller fixed point $\beta - \sqrt{\beta^2 - 2}$ of `cfStep β`. -/
noncomputable def cfFixedMinus (β : ℝ) : ℝ :=
  β - Real.sqrt (β ^ 2 - 2)

/-- Equation lemma for `cfFixedMinus`. -/
theorem cfFixedMinus_def (β : ℝ) : cfFixedMinus β = β - Real.sqrt (β ^ 2 - 2) :=
  rfl

private lemma two_lt_sq_of_sqrt_two_lt {β : ℝ} (hβ : Real.sqrt 2 < β) : 2 < β ^ 2 := by
  have h0 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsq : (Real.sqrt 2) ^ 2 < β ^ 2 := by nlinarith
  rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq

private lemma sqrt_sub_two_lt_self {β : ℝ} (hβ : Real.sqrt 2 < β) :
    Real.sqrt (β ^ 2 - 2) < β := by
  have h2 : 2 < β ^ 2 := two_lt_sq_of_sqrt_two_lt hβ
  have hβ_pos : 0 < β := lt_trans (Real.sqrt_pos.mpr (by norm_num)) hβ
  calc
    Real.sqrt (β ^ 2 - 2) < Real.sqrt (β ^ 2) :=
      Real.sqrt_lt_sqrt (by linarith) (by linarith)
    _ = β := Real.sqrt_sq hβ_pos.le

/-- Product of the two fixed points equals `2`. -/
theorem cfFixedMinus_mul_cfFixedPlus {β : ℝ} (hβ : Real.sqrt 2 < β) :
    cfFixedMinus β * cfFixedPlus β = 2 := by
  have h2 : 2 < β ^ 2 := two_lt_sq_of_sqrt_two_lt hβ
  unfold cfFixedMinus cfFixedPlus
  calc
    (β - Real.sqrt (β ^ 2 - 2)) * (β + Real.sqrt (β ^ 2 - 2))
        = β ^ 2 - (Real.sqrt (β ^ 2 - 2)) ^ 2 := by ring
    _ = β ^ 2 - (β ^ 2 - 2) := by rw [Real.sq_sqrt (by linarith)]
    _ = 2 := by ring

/-- `cfFixedPlus β` is a fixed point of `cfStep β` for $\beta > \sqrt{2}$. -/
theorem cfStep_cfFixedPlus {β : ℝ} (hβ : Real.sqrt 2 < β) :
    cfStep β (cfFixedPlus β) = cfFixedPlus β := by
  have hlt : Real.sqrt (β ^ 2 - 2) < β := sqrt_sub_two_lt_self hβ
  have hminus_pos : 0 < cfFixedMinus β := by
    unfold cfFixedMinus
    linarith
  have hsub : 2 * β - cfFixedPlus β = cfFixedMinus β := by
    unfold cfFixedPlus cfFixedMinus
    ring
  unfold cfStep
  rw [hsub, div_eq_iff hminus_pos.ne', mul_comm]
  exact (cfFixedMinus_mul_cfFixedPlus hβ).symm

/-- `cfFixedMinus β` is a fixed point of `cfStep β` for $\beta > \sqrt{2}$. -/
theorem cfStep_cfFixedMinus {β : ℝ} (hβ : Real.sqrt 2 < β) :
    cfStep β (cfFixedMinus β) = cfFixedMinus β := by
  have hβ_pos : 0 < β := lt_trans (Real.sqrt_pos.mpr (by norm_num)) hβ
  have hsqrt_nonneg : 0 ≤ Real.sqrt (β ^ 2 - 2) := Real.sqrt_nonneg _
  have hplus_pos : 0 < cfFixedPlus β := by
    unfold cfFixedPlus
    linarith
  have hsub : 2 * β - cfFixedMinus β = cfFixedPlus β := by
    unfold cfFixedPlus cfFixedMinus
    ring
  unfold cfStep
  rw [hsub, div_eq_iff hplus_pos.ne']
  exact (cfFixedMinus_mul_cfFixedPlus hβ).symm

/-- Derivative of the continued-fraction iteration map `cfStep β` away from the pole $2\beta$. -/
theorem hasDerivAt_cfStep (β f : ℝ) (hf : f ≠ 2 * β) :
    HasDerivAt (cfStep β) (2 / (2 * β - f) ^ 2) f := by
  have hsub_ne : 2 * β - f ≠ 0 := sub_ne_zero.mpr hf.symm
  have h0 : HasDerivAt (fun x : ℝ ↦ x) 1 f := hasDerivAt_id f
  have h1 : HasDerivAt (fun x ↦ 2 * β - x) (-1) f := h0.const_sub (2 * β)
  have h2 : HasDerivAt (fun x ↦ (2 * β - x)⁻¹) (-(-1) / (2 * β - f) ^ 2) f := h1.inv hsub_ne
  have h3 : HasDerivAt (fun x ↦ 2 * (2 * β - x)⁻¹) (2 * (-(-1) / (2 * β - f) ^ 2)) f :=
    h2.const_mul 2
  have heq : (fun x ↦ 2 * (2 * β - x)⁻¹) = cfStep β := by
    ext x
    simp [cfStep, div_eq_mul_inv]
  rw [heq] at h3
  convert h3 using 1
  ring

/-- At any fixed point $f$ of `cfStep β`, the derivative equals $f^2 / 2$. -/
theorem hasDerivAt_cfStep_of_fixed (β f : ℝ) (hf : f ≠ 2 * β) (hfix : cfStep β f = f) :
    HasDerivAt (cfStep β) (f ^ 2 / 2) f := by
  have hsub_ne : 2 * β - f ≠ 0 := sub_ne_zero.mpr hf.symm
  have hmul : f * (2 * β - f) = 2 := by
    have : 2 / (2 * β - f) = f := hfix
    rw [div_eq_iff hsub_ne] at this
    exact this.symm
  convert hasDerivAt_cfStep β f hf using 1
  have hsq : f ^ 2 * (2 * β - f) ^ 2 = 4 := by
    calc
      f ^ 2 * (2 * β - f) ^ 2 = (f * (2 * β - f)) ^ 2 := by ring
      _ = 2 ^ 2 := by rw [hmul]
      _ = 4 := by norm_num
  field_simp [hsub_ne]
  linarith

/-- For $\beta > \sqrt{2}$, the smaller fixed point is strictly attracting ($0 < (f_-)^2/2 < 1$)
and the larger fixed point is strictly repelling ($1 < (f_+)^2/2$). -/
theorem cfFixedMinus_attracting_and_cfFixedPlus_repelling {β : ℝ} (hβ : Real.sqrt 2 < β) :
    (0 < (cfFixedMinus β) ^ 2 / 2 ∧ (cfFixedMinus β) ^ 2 / 2 < 1) ∧
      1 < (cfFixedPlus β) ^ 2 / 2 := by
  have hβ_pos : 0 < β := lt_trans (Real.sqrt_pos.mpr (by norm_num)) hβ
  have hlt : Real.sqrt (β ^ 2 - 2) < β := sqrt_sub_two_lt_self hβ
  have hsqrt_pos : 0 < Real.sqrt (β ^ 2 - 2) :=
    Real.sqrt_pos.mpr (by linarith [two_lt_sq_of_sqrt_two_lt hβ])
  have hminus_pos : 0 < cfFixedMinus β := by
    unfold cfFixedMinus
    linarith
  have hminus_lt_plus : cfFixedMinus β < cfFixedPlus β := by
    unfold cfFixedMinus cfFixedPlus
    linarith
  have hprod : cfFixedMinus β * cfFixedPlus β = 2 := cfFixedMinus_mul_cfFixedPlus hβ
  refine ⟨⟨by positivity, ?_⟩, ?_⟩
  · have : (cfFixedMinus β) ^ 2 < 2 := by nlinarith
    linarith
  · have : 2 < (cfFixedPlus β) ^ 2 := by nlinarith
    linarith

/-- Exact expansion of the fixed-point multipliers $(f_\pm)^2 / 2$ under the parametrization
$\beta = \sqrt{2}(1 + \delta^2)$. -/
theorem cfFixed_sq_div_two_delta (δ : ℝ) :
    let β := Real.sqrt 2 * (1 + δ ^ 2)
    (cfFixedMinus β) ^ 2 / 2 =
      1 - 2 * Real.sqrt 2 * |δ| * (1 + δ ^ 2) * Real.sqrt (1 + δ ^ 2 / 2) +
        2 * δ ^ 2 * (2 + δ ^ 2) ∧
    (cfFixedPlus β) ^ 2 / 2 =
      1 + 2 * Real.sqrt 2 * |δ| * (1 + δ ^ 2) * Real.sqrt (1 + δ ^ 2 / 2) +
        2 * δ ^ 2 * (2 + δ ^ 2) := by
  intro β
  have hβ_sq : β ^ 2 = 2 * (1 + δ ^ 2) ^ 2 := by
    dsimp [β]
    calc
      (Real.sqrt 2 * (1 + δ ^ 2)) ^ 2 = (Real.sqrt 2) ^ 2 * (1 + δ ^ 2) ^ 2 := by ring
      _ = 2 * (1 + δ ^ 2) ^ 2 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hrad : β ^ 2 - 2 = (2 * |δ|) ^ 2 * (1 + δ ^ 2 / 2) := by
    rw [hβ_sq, ← sq_abs δ]
    ring
  have hsqrt_rad : Real.sqrt (β ^ 2 - 2) = 2 * |δ| * Real.sqrt (1 + δ ^ 2 / 2) := by
    rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hrad_nonneg : 0 ≤ β ^ 2 - 2 := by
    rw [hrad]
    positivity
  have hsqrt_sq : (Real.sqrt (β ^ 2 - 2)) ^ 2 = β ^ 2 - 2 := Real.sq_sqrt hrad_nonneg
  constructor
  · unfold cfFixedMinus
    calc
      (β - Real.sqrt (β ^ 2 - 2)) ^ 2 / 2
          = (β ^ 2 - 2 * β * Real.sqrt (β ^ 2 - 2) + (Real.sqrt (β ^ 2 - 2)) ^ 2) / 2 := by ring
      _ = (β ^ 2 - 2 * β * Real.sqrt (β ^ 2 - 2) + (β ^ 2 - 2)) / 2 := by rw [hsqrt_sq]
      _ = (β ^ 2 - 1) - β * Real.sqrt (β ^ 2 - 2) := by ring
      _ = 1 - 2 * Real.sqrt 2 * |δ| * (1 + δ ^ 2) * Real.sqrt (1 + δ ^ 2 / 2) +
            2 * δ ^ 2 * (2 + δ ^ 2) := by
        rw [hsqrt_rad, hβ_sq]
        dsimp [β]
        ring
  · unfold cfFixedPlus
    calc
      (β + Real.sqrt (β ^ 2 - 2)) ^ 2 / 2
          = (β ^ 2 + 2 * β * Real.sqrt (β ^ 2 - 2) + (Real.sqrt (β ^ 2 - 2)) ^ 2) / 2 := by ring
      _ = (β ^ 2 + 2 * β * Real.sqrt (β ^ 2 - 2) + (β ^ 2 - 2)) / 2 := by rw [hsqrt_sq]
      _ = (β ^ 2 - 1) + β * Real.sqrt (β ^ 2 - 2) := by ring
      _ = 1 + 2 * Real.sqrt 2 * |δ| * (1 + δ ^ 2) * Real.sqrt (1 + δ ^ 2 / 2) +
            2 * δ ^ 2 * (2 + δ ^ 2) := by
        rw [hsqrt_rad, hβ_sq]
        dsimp [β]
        ring

private lemma cfStep_mapsTo_Icc {β : ℝ} (hβ : Real.sqrt 2 < β) {x : ℝ} (hx : x ∈ Set.Icc 0 β) :
    cfStep β x ∈ Set.Icc 0 β := by
  have h2 : 2 < β ^ 2 := two_lt_sq_of_sqrt_two_lt hβ
  have hβ_pos : 0 < β := lt_trans (Real.sqrt_pos.mpr (by norm_num)) hβ
  have hden_ge : β ≤ 2 * β - x := by linarith [hx.2]
  have hden_pos : 0 < 2 * β - x := lt_of_lt_of_le hβ_pos hden_ge
  refine ⟨div_nonneg (by norm_num) hden_pos.le, ?_⟩
  calc
    2 / (2 * β - x) ≤ 2 / β := div_le_div_of_nonneg_left (by norm_num) hβ_pos hden_ge
    _ ≤ β := (div_le_iff₀ hβ_pos).mpr (by nlinarith)

private lemma cfStep_lipschitz_Icc {β : ℝ} (hβ : Real.sqrt 2 < β) {x y : ℝ}
    (hx : x ∈ Set.Icc 0 β) (hy : y ∈ Set.Icc 0 β) :
    |cfStep β x - cfStep β y| ≤ (2 / β ^ 2) * |x - y| := by
  have hβ_pos : 0 < β := lt_trans (Real.sqrt_pos.mpr (by norm_num)) hβ
  have hdx_ge : β ≤ 2 * β - x := by linarith [hx.2]
  have hdy_ge : β ≤ 2 * β - y := by linarith [hy.2]
  have hdx_pos : 0 < 2 * β - x := lt_of_lt_of_le hβ_pos hdx_ge
  have hdy_pos : 0 < 2 * β - y := lt_of_lt_of_le hβ_pos hdy_ge
  have hprod_ge : β ^ 2 ≤ (2 * β - x) * (2 * β - y) := by nlinarith
  have hdiff : cfStep β x - cfStep β y = (2 * (x - y)) / ((2 * β - x) * (2 * β - y)) := by
    unfold cfStep
    field_simp [hdx_pos.ne', hdy_pos.ne']
    ring
  rw [hdiff, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (mul_pos hdx_pos hdy_pos)]
  calc
    (2 * |x - y|) / ((2 * β - x) * (2 * β - y))
        ≤ (2 * |x - y|) / β ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hβ_pos) hprod_ge
    _ = (2 / β ^ 2) * |x - y| := by ring

/-- For $\beta > \sqrt{2}$ and any initial value $f_0 \in [0, \beta]$, iterates of `cfStep β`
converge to the attracting fixed point `cfFixedMinus β`. -/
theorem tendsto_iterate_cfStep {β f₀ : ℝ} (hβ : Real.sqrt 2 < β) (hf₀ : f₀ ∈ Set.Icc 0 β) :
    Filter.Tendsto (fun n ↦ (cfStep β)^[n] f₀) Filter.atTop (nhds (cfFixedMinus β)) := by
  have h2 : 2 < β ^ 2 := two_lt_sq_of_sqrt_two_lt hβ
  have hlt : Real.sqrt (β ^ 2 - 2) < β := sqrt_sub_two_lt_self hβ
  have hsqrt_nonneg : 0 ≤ Real.sqrt (β ^ 2 - 2) := Real.sqrt_nonneg _
  have hminus_mem : cfFixedMinus β ∈ Set.Icc 0 β := by
    unfold cfFixedMinus
    exact ⟨by linarith, by linarith⟩
  have hiter_mem : ∀ n : ℕ, (cfStep β)^[n] f₀ ∈ Set.Icc 0 β := by
    intro n
    induction n with
    | zero => exact hf₀
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact cfStep_mapsTo_Icc hβ ih
  let q : ℝ := 2 / β ^ 2
  have hq_nonneg : 0 ≤ q := div_nonneg (by norm_num) (sq_nonneg β)
  have hq_lt_one : q < 1 := (div_lt_one (by linarith)).mpr h2
  have hdist : ∀ n : ℕ, |(cfStep β)^[n] f₀ - cfFixedMinus β| ≤ q ^ n * |f₀ - cfFixedMinus β| := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      conv_lhs => rw [Function.iterate_succ_apply', ← cfStep_cfFixedMinus hβ]
      calc
        |cfStep β ((cfStep β)^[n] f₀) - cfStep β (cfFixedMinus β)|
            ≤ q * |(cfStep β)^[n] f₀ - cfFixedMinus β| :=
          cfStep_lipschitz_Icc hβ (hiter_mem n) hminus_mem
        _ ≤ q * (q ^ n * |f₀ - cfFixedMinus β|) :=
          mul_le_mul_of_nonneg_left ih hq_nonneg
        _ = q ^ (n + 1) * |f₀ - cfFixedMinus β| := by ring
  have hlim_rhs : Filter.Tendsto (fun n : ℕ ↦ q ^ n * |f₀ - cfFixedMinus β|)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).mul_const
      |f₀ - cfFixedMinus β|
  have hlim_norm : Filter.Tendsto (fun n : ℕ ↦ ‖(cfStep β)^[n] f₀ - cfFixedMinus β‖)
      Filter.atTop (nhds 0) := by
    simp only [Real.norm_eq_abs]
    exact squeeze_zero (fun _ ↦ abs_nonneg _) hdist hlim_rhs
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hlim_norm

end Papers.arxiv_2512_07250

end
