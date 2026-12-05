module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Al-Sulami, Hamza Fawzi, and Shengding
   Sun, "Exact algorithms for quadratic optimization over roots of unity", arXiv:2508.02006 (v1),
   https://arxiv.org/abs/2508.02006v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2508_02006.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Quadratic Reformulations and MIMO Detection Reduction

This module formalizes three exact reformulations of quadratic optimization over complex $m$-th
roots of unity $B_m^n$:

1. The general $mn$-variable binary quadratic reformulation with simplex (one-hot) constraints
   and matrix $\mathrm{Re}(Q \otimes W)$ where $W_{jl} = \omega^{l-j}$.
2. The unconstrained $2n$-variable pure QUBO reformulation in the $m = 4$ case via the change
   of variables $w = (1 + i) z$, producing the $2n \times 2n$ real symmetric block matrix.
3. The exact reduction of the $m$-PSK maximum-likelihood MIMO detection problem
   $\min_{x \in B_m^n} \|Hx - r\|_2^2$ to an $(n + 1)$-variable generalized QUBO instance.

## Main declarations

* `Papers.arxiv_2508_02006.rootDiffMatrix`: the $m \times m$ Hermitian Toeplitz matrix
  $W_{jl} = \omega^{l - j}$, with `rootDiffMatrix_isHermitian` and
  `star_mul_eq_dotProduct_rootDiffMatrix`.
* `Papers.arxiv_2508_02006.basicReformMatrix`,
  `Papers.arxiv_2508_02006.basicReformMatrixFlat`,
  `Papers.arxiv_2508_02006.basicReformFeasibleSet`, and
  `Papers.arxiv_2508_02006.basicReformFeasibleSetFlat`: the real $mn \times mn$ reformulation
  matrix and binary one-hot feasible set in product and flat `Fin (n * m)` indexing, with
  `basicReformMatrix_isSymm`, `basicReformMatrixFlat_isSymm`,
  `basicReform_bijOn_rootsOfUnityVecSet`, `genQuboOptVal_eq_basicReform`,
  `genQuboOptVal_eq_basicReformFlat`, `isGreatest_basicReformFlat`, and
  `isGreatest_hermitianQuadForm_basicReformFlat`.
* `Papers.arxiv_2508_02006.realBlockMatrix`, `Papers.arxiv_2508_02006.realBlockMatrixFlat`,
  `Papers.arxiv_2508_02006.binarySignSet`, and `Papers.arxiv_2508_02006.binarySignPairSet`:
  the $2n \times 2n$ real block matrix and $\{\pm 1\}$ feasible sets, with
  `realBlockMatrix_isSymm`, `realBlockMatrixFlat_isSymm`, `rootsOfUnitySet_four`,
  `genQuboOptVal_four_eq_qubo`, `genQuboOptVal_four_eq_quboFlat`, `isGreatest_quboFlat_four`,
  and `isGreatest_hermitianQuadForm_quboFlat_four`.
* `Papers.arxiv_2508_02006.mimoQuadMatrix`, `Papers.arxiv_2508_02006.mimoQuadMatrixFin`,
  `Papers.arxiv_2508_02006.mimoObjective`, and `Papers.arxiv_2508_02006.mimoOptVal`: the
  $(n + 1) \times (n + 1)$ Hermitian matrix and $m$-PSK MIMO objective, with
  `mimoQuadMatrix_isHermitian`, `mimoQuadMatrixFin_isHermitian`, `isLeast_mimoOptVal`, and
  `genQuboOptVal_mimoQuadMatrixFin_eq_neg_mimoOptVal`.

## Source correspondence

Read against `draft.tex` (`arXiv:2508.02006v1`):

* Section 4.1: `rootDiffMatrix`, `basicReformMatrix`,
  `basicReformMatrixFlat`, `basicReformFeasibleSet`, `basicReformFeasibleSetFlat`,
  `star_mul_eq_dotProduct_rootDiffMatrix`, `genQuboOptVal_eq_basicReform`,
  `genQuboOptVal_eq_basicReformFlat`, `isGreatest_basicReformFlat`, and
  `isGreatest_hermitianQuadForm_basicReformFlat`. In `draft.tex`, the final constraint line of
  `\eqref{eq:basic-reformulation}` writes `$v \in \{0,1\}^{mn}$` as a typographical variant for
  the optimization variable `$x \in \{0,1\}^{mn}$` introduced in the objective and equality
  constraints; `basicReformFeasibleSet` and `basicReformFeasibleSetFlat` use `$x$`.
* Section 4.2, Case $m = 4$: `realBlockMatrix`, `realBlockMatrixFlat`, `binarySignSet`,
  `binarySignPairSet`, `rootsOfUnitySet_four`, `genQuboOptVal_four_eq_qubo`,
  `genQuboOptVal_four_eq_quboFlat`, `isGreatest_quboFlat_four`, and
  `isGreatest_hermitianQuadForm_quboFlat_four`.
* Section 5.1: `mimoQuadMatrix`, `mimoQuadMatrixFin`, `mimoObjective`,
  `mimoOptVal`, `mimoQuadMatrix_isHermitian`, `mimoQuadMatrixFin_isHermitian`,
  `isLeast_mimoOptVal`, and `genQuboOptVal_mimoQuadMatrixFin_eq_neg_mimoOptVal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_02006

open scoped ComplexOrder Matrix

private lemma quadForm_submatrix_equiv {α β R : Type*} [Fintype α] [Fintype β] [CommSemiring R]
    (e : α ≃ β) (M : Matrix α α R) (u v : β → R) :
    u ⬝ᵥ (M.submatrix e.symm e.symm) *ᵥ v = (u ∘ e) ⬝ᵥ M *ᵥ (v ∘ e) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Function.comp_apply]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Equiv.symm_apply_apply]
  congr 1
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Equiv.symm_apply_apply]

private lemma image_eq_of_bijOn {α β γ : Type*} {s : Set α} {t : Set β}
    {φ : α → β} {f : α → γ} {g : β → γ} (hbij : Set.BijOn φ s t)
    (heq : ∀ a ∈ s, f a = g (φ a)) : g '' t = f '' s := by
  ext r
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, ha, rfl⟩ := hbij.surjOn hb
    exact ⟨a, ha, heq a ha⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨φ a, hbij.mapsTo ha, (heq a ha).symm⟩

private lemma isGreatest_hermitianQuadForm_genQuboOptVal {m n : ℕ} (hm : 0 < m)
    {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.IsHermitian) :
    IsGreatest (hermitianQuadForm Q '' rootsOfUnityVecSet m n) (genQuboOptVal m Q : ℂ) := by
  obtain ⟨⟨z, hz, hval⟩, hub⟩ := isGreatest_genQuboOptVal hm Q
  refine ⟨⟨z, hz, by rw [← ofReal_hermitianQuadFormReal hQ z, hval]⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  rw [← ofReal_hermitianQuadFormReal hQ w, Complex.real_le_real]
  exact hub ⟨w, hw, rfl⟩

/-! ### Section 4.1: General $mn$-variable binary reformulation -/

section BasicReformulation

/-- The $m \times m$ complex matrix $W_{jl} = \omega^{l - j}$ where $\omega = \exp(2\pi i / m)$. -/
noncomputable def rootDiffMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun (j l : Fin m) ↦ primitiveRoot m ^ ((l : ℤ) - (j : ℤ))

/-- Definitional unfolding of `rootDiffMatrix`. -/
theorem rootDiffMatrix_def (m : ℕ) :
    rootDiffMatrix m = Matrix.of fun (j l : Fin m) ↦ primitiveRoot m ^ ((l : ℤ) - (j : ℤ)) := rfl

@[simp]
theorem rootDiffMatrix_apply (m : ℕ) (j l : Fin m) :
    rootDiffMatrix m j l = primitiveRoot m ^ ((l : ℤ) - (j : ℤ)) := rfl

/-- The matrix `rootDiffMatrix m` is Hermitian for every `m`. -/
theorem rootDiffMatrix_isHermitian (m : ℕ) : (rootDiffMatrix m).IsHermitian := by
  ext j l
  simp only [Matrix.conjTranspose_apply, rootDiffMatrix_apply]
  rw [← star_primitiveRoot_pow_mul_pow m l j, ← star_primitiveRoot_pow_mul_pow m j l,
    star_mul, star_star, mul_comm]

/-- The real $mn \times mn$ reformulation matrix $\mathrm{Re}(Q \otimes W)$ indexed by
`Fin n × Fin m`. -/
noncomputable def basicReformMatrix {n : ℕ} (m : ℕ) (Q : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ :=
  (Matrix.kroneckerMap (· * ·) Q (rootDiffMatrix m)).map Complex.re

@[simp]
theorem basicReformMatrix_apply {n : ℕ} (m : ℕ) (Q : Matrix (Fin n) (Fin n) ℂ)
    (p q : Fin n × Fin m) :
    basicReformMatrix m Q p q = (Q p.1 q.1 * rootDiffMatrix m p.2 q.2).re := rfl

/-- Flat `Fin (n * m)` reindexing of `basicReformMatrix m Q`. -/
noncomputable def basicReformMatrixFlat {n : ℕ} (m : ℕ) (Q : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (n * m)) (Fin (n * m)) ℝ :=
  (basicReformMatrix m Q).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

@[simp]
theorem basicReformMatrixFlat_apply {n : ℕ} (m : ℕ) (Q : Matrix (Fin n) (Fin n) ℂ)
    (p q : Fin (n * m)) :
    basicReformMatrixFlat m Q p q =
      basicReformMatrix m Q (finProdFinEquiv.symm p) (finProdFinEquiv.symm q) := rfl

/-- For Hermitian `Q`, `basicReformMatrix m Q` is a real symmetric matrix. -/
theorem basicReformMatrix_isSymm {n : ℕ} (m : ℕ) {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q.IsHermitian) : (basicReformMatrix m Q).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, basicReformMatrix_apply]
  have hconj :
      star (Q p.1 q.1 * rootDiffMatrix m p.2 q.2) = Q q.1 p.1 * rootDiffMatrix m q.2 p.2 := by
    rw [star_mul, mul_comm, ← hQ.apply q.1 p.1, ← (rootDiffMatrix_isHermitian m).apply q.2 p.2]
  rw [← hconj, Complex.star_def, Complex.conj_re]

/-- For Hermitian `Q`, `basicReformMatrixFlat m Q` is a real symmetric matrix. -/
theorem basicReformMatrixFlat_isSymm {n : ℕ} (m : ℕ) {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q.IsHermitian) : (basicReformMatrixFlat m Q).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, basicReformMatrixFlat_apply]
  exact congrFun (congrFun (basicReformMatrix_isSymm m hQ)
    (finProdFinEquiv.symm p)) (finProdFinEquiv.symm q)

/-- Feasible set of binary one-hot vectors in `{0, 1} ^ (Fin n × Fin m)` with unit row sums. -/
def basicReformFeasibleSet (m n : ℕ) : Set (Fin n × Fin m → ℝ) :=
  {x | (∀ p, x p = 0 ∨ x p = 1) ∧ ∀ j : Fin n, ∑ k : Fin m, x (j, k) = 1}

@[simp]
theorem mem_basicReformFeasibleSet {m n : ℕ} {x : Fin n × Fin m → ℝ} :
    x ∈ basicReformFeasibleSet m n ↔
      (∀ p, x p = 0 ∨ x p = 1) ∧ ∀ j : Fin n, ∑ k : Fin m, x (j, k) = 1 := Iff.rfl

/-- Flat `Fin (n * m)` reindexing of `basicReformFeasibleSet m n`. -/
def basicReformFeasibleSetFlat (m n : ℕ) : Set (Fin (n * m) → ℝ) :=
  {x | (∀ p, x p = 0 ∨ x p = 1) ∧ ∀ j : Fin n, ∑ k : Fin m, x (finProdFinEquiv (j, k)) = 1}

@[simp]
theorem mem_basicReformFeasibleSetFlat {m n : ℕ} {x : Fin (n * m) → ℝ} :
    x ∈ basicReformFeasibleSetFlat m n ↔
      (∀ p, x p = 0 ∨ x p = 1) ∧ ∀ j : Fin n, ∑ k : Fin m, x (finProdFinEquiv (j, k)) = 1 :=
  Iff.rfl

/-- Decoding map from a product-indexed vector `x : Fin n × Fin m → ℝ` to a complex vector
`z : Fin n → ℂ` given by $z_j = \sum_{k=0}^{m-1} x_{j,k} \omega^k$. -/
noncomputable def basicReformDecode {m n : ℕ} (x : Fin n × Fin m → ℝ) : Fin n → ℂ :=
  fun j ↦ ∑ k : Fin m, (x (j, k) : ℂ) * primitiveRoot m ^ (k : ℕ)

@[simp]
theorem basicReformDecode_apply {m n : ℕ} (x : Fin n × Fin m → ℝ) (j : Fin n) :
    basicReformDecode x j = ∑ k : Fin m, (x (j, k) : ℂ) * primitiveRoot m ^ (k : ℕ) := rfl

private lemma oneHot_eq_ite {m : ℕ} {v : Fin m → ℝ}
    (hbin : ∀ k, v k = 0 ∨ v k = 1) (hsum : ∑ k : Fin m, v k = 1) :
    ∃ k : Fin m, ∀ i : Fin m, v i = if i = k then 1 else 0 := by
  have hnonneg : ∀ k : Fin m, 0 ≤ v k := fun k ↦ by rcases hbin k with h | h <;> linarith
  have hex : ∃ k : Fin m, v k = 1 := by
    by_contra h
    push Not at h
    have hzero : ∀ k : Fin m, v k = 0 := fun k ↦ (hbin k).resolve_right (h k)
    simp [hzero] at hsum
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, fun i ↦ ?_⟩
  by_cases hi : i = k
  · subst hi; simp [hk]
  · simp only [hi, ↓reduceIte]
    refine (hbin i).resolve_right fun h1 ↦ ?_
    have hsumle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({k, i} : Finset _))
      fun j _ _ ↦ hnonneg j
    rw [Finset.sum_pair (Ne.symm hi)] at hsumle
    linarith

private lemma sum_ofReal_ite_mul {m : ℕ} (k₀ : Fin m) (f : Fin m → ℂ) :
    ∑ k : Fin m, (((if k = k₀ then (1 : ℝ) else 0) : ℝ) : ℂ) * f k = f k₀ := by
  rw [Finset.sum_eq_single k₀]
  · simp
  · intro k _ hne; simp [hne]
  · intro h; exact (h (Finset.mem_univ k₀)).elim

/-- Bilinear root-difference identity: if `xj, xl : Fin m → ℝ` are one-hot binary vectors encoding
`zj = ω ^ kj` and `zl = ω ^ kl`, then `star zj * zl = xjᵀ W xl`. -/
theorem star_mul_eq_dotProduct_rootDiffMatrix {m : ℕ} {xj xl : Fin m → ℝ}
    (hxj_bin : ∀ k, xj k = 0 ∨ xj k = 1) (hxj_sum : ∑ k : Fin m, xj k = 1)
    (hxl_bin : ∀ k, xl k = 0 ∨ xl k = 1) (hxl_sum : ∑ k : Fin m, xl k = 1) :
    star (∑ k : Fin m, (xj k : ℂ) * primitiveRoot m ^ (k : ℕ)) *
      (∑ k : Fin m, (xl k : ℂ) * primitiveRoot m ^ (k : ℕ)) =
    (fun k ↦ (xj k : ℂ)) ⬝ᵥ rootDiffMatrix m *ᵥ (fun k ↦ (xl k : ℂ)) := by
  obtain ⟨kj, hkj⟩ := oneHot_eq_ite hxj_bin hxj_sum
  obtain ⟨kl, hkl⟩ := oneHot_eq_ite hxl_bin hxl_sum
  simp_rw [hkj, hkl]
  rw [sum_ofReal_ite_mul kj, sum_ofReal_ite_mul kl, star_primitiveRoot_pow_mul_pow]
  simp only [dotProduct, Matrix.mulVec, rootDiffMatrix_apply]
  rw [sum_ofReal_ite_mul kj, Finset.sum_eq_single kl]
  · simp
  · intro b _ hne; simp [hne]
  · intro h; exact (h (Finset.mem_univ kl)).elim

/-- Inverse-form bilinear identity for one-hot encodings of `m`-th roots of unity (`0 < m`):
`zj⁻¹ * zl = xjᵀ W xl`. -/
theorem inv_mul_eq_dotProduct_rootDiffMatrix {m : ℕ} (hm : 0 < m) {xj xl : Fin m → ℝ}
    (hxj_bin : ∀ k, xj k = 0 ∨ xj k = 1) (hxj_sum : ∑ k : Fin m, xj k = 1)
    (hxl_bin : ∀ k, xl k = 0 ∨ xl k = 1) (hxl_sum : ∑ k : Fin m, xl k = 1) :
    (∑ k : Fin m, (xj k : ℂ) * primitiveRoot m ^ (k : ℕ))⁻¹ *
      (∑ k : Fin m, (xl k : ℂ) * primitiveRoot m ^ (k : ℕ)) =
    (fun k ↦ (xj k : ℂ)) ⬝ᵥ rootDiffMatrix m *ᵥ (fun k ↦ (xl k : ℂ)) := by
  obtain ⟨kj, hkj⟩ := oneHot_eq_ite hxj_bin hxj_sum
  have hmem : (∑ k : Fin m, (xj k : ℂ) * primitiveRoot m ^ (k : ℕ)) ∈ rootsOfUnitySet m := by
    simp_rw [hkj]
    rw [sum_ofReal_ite_mul kj]
    exact primitiveRoot_pow_mem_rootsOfUnitySet hm kj
  rw [← star_eq_inv_of_mem_rootsOfUnitySet hm hmem]
  exact star_mul_eq_dotProduct_rootDiffMatrix hxj_bin hxj_sum hxl_bin hxl_sum

/-- For `0 < m`, `basicReformDecode` maps `basicReformFeasibleSet m n` bijectively onto
`rootsOfUnityVecSet m n`. -/
theorem basicReform_bijOn_rootsOfUnityVecSet {m n : ℕ} (hm : 0 < m) :
    Set.BijOn (basicReformDecode (m := m) (n := n))
      (basicReformFeasibleSet m n) (rootsOfUnityVecSet m n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx j
    obtain ⟨kj, hkj⟩ := oneHot_eq_ite (fun k ↦ hx.1 (j, k)) (hx.2 j)
    simp only [basicReformDecode_apply]
    simp_rw [hkj]
    rw [sum_ofReal_ite_mul kj]
    exact primitiveRoot_pow_mem_rootsOfUnitySet hm kj
  · intro x hx y hy hxy
    funext ⟨j, k⟩
    obtain ⟨kx, hkx⟩ := oneHot_eq_ite (fun a ↦ hx.1 (j, a)) (hx.2 j)
    obtain ⟨ky, hky⟩ := oneHot_eq_ite (fun a ↦ hy.1 (j, a)) (hy.2 j)
    have hpow : primitiveRoot m ^ (kx : ℕ) = primitiveRoot m ^ (ky : ℕ) := by
      have hj := congrFun hxy j
      simp only [basicReformDecode_apply] at hj
      simp_rw [hkx, hky] at hj
      rwa [sum_ofReal_ite_mul kx, sum_ofReal_ite_mul ky] at hj
    rw [hkx k, hky k, primitiveRoot_pow_injective_fin hm hpow]
  · intro z hz
    have hchoice : ∀ j : Fin n, ∃ k : Fin m, z j = primitiveRoot m ^ (k : ℕ) := fun j ↦ by
      obtain ⟨k, hk⟩ := (rootsOfUnitySet_eq_range_fin hm).subset (hz j)
      exact ⟨k, hk.symm⟩
    choose k hk using hchoice
    refine ⟨fun p ↦ if p.2 = k p.1 then 1 else 0,
      ⟨fun p ↦ by by_cases hp : p.2 = k p.1 <;> simp [hp], fun j ↦ by simp⟩, ?_⟩
    funext j
    simp only [basicReformDecode_apply, hk j]
    exact sum_ofReal_ite_mul (k j) (fun a ↦ primitiveRoot m ^ (a : ℕ))

/-- Pointwise quadratic-form identity for the $mn$-variable binary reformulation:
`xᵀ Re(Q ⊗ W) x = Re(z^* Q z)` whenever `x ∈ basicReformFeasibleSet m n` decodes to `z`. -/
theorem basicReform_quadForm_eq {m n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ)
    {x : Fin n × Fin m → ℝ} (hx : x ∈ basicReformFeasibleSet m n) :
    x ⬝ᵥ basicReformMatrix m Q *ᵥ x = hermitianQuadFormReal Q (basicReformDecode x) := by
  have hcomplex :
      (∑ j : Fin n, ∑ l : Fin n,
        Q j l * ((fun a ↦ (x (j, a) : ℂ)) ⬝ᵥ rootDiffMatrix m *ᵥ (fun b ↦ (x (l, b) : ℂ)))) =
      hermitianQuadForm Q (basicReformDecode x) := by
    rw [hermitianQuadForm_eq_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_assoc, ← star_mul_eq_dotProduct_rootDiffMatrix
      (fun a ↦ hx.1 (j, a)) (hx.2 j) (fun b ↦ hx.1 (l, b)) (hx.2 l)]
    rfl
  rw [hermitianQuadFormReal_def, ← hcomplex, Complex.re_sum]
  simp only [Complex.re_sum, dotProduct, Matrix.mulVec, basicReformMatrix_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc
    ∑ a : Fin m, x (j, a) * ∑ q : Fin n × Fin m,
        (Q j q.1 * rootDiffMatrix m a q.2).re * x q
      = ∑ a : Fin m, ∑ l : Fin n, ∑ b : Fin m,
          x (j, a) * ((Q j l * rootDiffMatrix m a b).re * x (l, b)) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ Finset.mul_sum _ _ _
    _ = ∑ l : Fin n, ∑ a : Fin m, ∑ b : Fin m,
          x (j, a) * ((Q j l * rootDiffMatrix m a b).re * x (l, b)) := Finset.sum_comm
    _ = ∑ l : Fin n,
          (Q j l * ∑ a : Fin m, (x (j, a) : ℂ) *
            ∑ b : Fin m, rootDiffMatrix m a b * (x (l, b) : ℂ)).re := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        have hterm :
            Q j l * ((x (j, a) : ℂ) * (rootDiffMatrix m a b * (x (l, b) : ℂ))) =
              ((x (j, a) * x (l, b) : ℝ) : ℂ) * (Q j l * rootDiffMatrix m a b) := by
          push_cast; ring
        rw [hterm, Complex.re_ofReal_mul]
        ring

/-- For `0 < m`, `basicReformFeasibleSet m n` is finite. -/
theorem basicReformFeasibleSet_finite {m n : ℕ} (hm : 0 < m) :
    (basicReformFeasibleSet m n).Finite := by
  have hbij := basicReform_bijOn_rootsOfUnityVecSet (m := m) (n := n) hm
  exact (hbij.image_eq ▸ rootsOfUnityVecSet_finite hm).of_finite_image hbij.injOn

/-- For `0 < m`, `basicReformFeasibleSet m n` is nonempty. -/
theorem basicReformFeasibleSet_nonempty {m n : ℕ} (hm : 0 < m) :
    (basicReformFeasibleSet m n).Nonempty := by
  let k0 : Fin m := ⟨0, hm⟩
  exact ⟨fun p ↦ if p.2 = k0 then 1 else 0,
    fun p ↦ by by_cases h : p.2 = k0 <;> simp [h], fun j ↦ by simp⟩

/-- Reindexing equivalence between `basicReformFeasibleSetFlat m n` and
`basicReformFeasibleSet m n`. -/
theorem basicReformFlat_bijOn {m n : ℕ} :
    Set.BijOn (fun x : Fin (n * m) → ℝ ↦ x ∘ finProdFinEquiv)
      (basicReformFeasibleSetFlat m n) (basicReformFeasibleSet m n) := by
  refine ⟨fun x hx ↦ ⟨fun p ↦ hx.1 (finProdFinEquiv p), fun j ↦ hx.2 j⟩, ?_, ?_⟩
  · intro x _ y _ hxy
    funext q
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      congrFun hxy (finProdFinEquiv.symm q)
  · intro x hx
    refine ⟨x ∘ finProdFinEquiv.symm, ⟨fun p ↦ hx.1 _, fun j ↦ ?_⟩, funext fun p ↦ by simp⟩
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hx.2 j

/-- Flat quadratic-form compatibility: `xᵀ basicReformMatrixFlat m Q x` equals the product-indexed
quadratic form at `x ∘ finProdFinEquiv`. -/
theorem basicReformFlat_quadForm_eq {m n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ)
    (x : Fin (n * m) → ℝ) :
    x ⬝ᵥ basicReformMatrixFlat m Q *ᵥ x =
      (x ∘ finProdFinEquiv) ⬝ᵥ basicReformMatrix m Q *ᵥ (x ∘ finProdFinEquiv) :=
  quadForm_submatrix_equiv finProdFinEquiv (basicReformMatrix m Q) x x

/-- For `0 < m`, `basicReformFeasibleSetFlat m n` is finite. -/
theorem basicReformFeasibleSetFlat_finite {m n : ℕ} (hm : 0 < m) :
    (basicReformFeasibleSetFlat m n).Finite := by
  have hbij := basicReformFlat_bijOn (m := m) (n := n)
  exact (hbij.image_eq ▸ basicReformFeasibleSet_finite hm).of_finite_image hbij.injOn

/-- For `0 < m`, `basicReformFeasibleSetFlat m n` is nonempty. -/
theorem basicReformFeasibleSetFlat_nonempty {m n : ℕ} (hm : 0 < m) :
    (basicReformFeasibleSetFlat m n).Nonempty := by
  obtain ⟨y, hy⟩ := basicReformFeasibleSet_nonempty hm
  obtain ⟨x, hx, _⟩ := basicReformFlat_bijOn.surjOn hy
  exact ⟨x, hx⟩

/-- Exact $mn$-variable binary reformulation of the generalized QUBO optimal value (product
indexing): for `0 < m` and any complex matrix `Q`,
`genQuboOptVal m Q = sSup {xᵀ Re(Q ⊗ W) x : x ∈ basicReformFeasibleSet m n}`. -/
theorem genQuboOptVal_eq_basicReform {m n : ℕ} (hm : 0 < m) (Q : Matrix (Fin n) (Fin n) ℂ) :
    genQuboOptVal m Q =
      sSup ((fun x ↦ x ⬝ᵥ basicReformMatrix m Q *ᵥ x) '' basicReformFeasibleSet m n) := by
  rw [genQuboOptVal_def,
    image_eq_of_bijOn (basicReform_bijOn_rootsOfUnityVecSet hm)
      (fun _ hx ↦ basicReform_quadForm_eq Q hx)]

/-- Exact $mn$-variable binary reformulation of the generalized QUBO optimal value (flat
`Fin (n * m)` indexing): for `0 < m` and any complex matrix `Q`, `genQuboOptVal m Q` equals
`sSup {xᵀ basicReformMatrixFlat m Q x : x ∈ basicReformFeasibleSetFlat m n}`. -/
theorem genQuboOptVal_eq_basicReformFlat {m n : ℕ} (hm : 0 < m) (Q : Matrix (Fin n) (Fin n) ℂ) :
    genQuboOptVal m Q =
      sSup ((fun x ↦ x ⬝ᵥ basicReformMatrixFlat m Q *ᵥ x) '' basicReformFeasibleSetFlat m n) := by
  rw [genQuboOptVal_eq_basicReform hm Q,
    image_eq_of_bijOn basicReformFlat_bijOn (fun x _ ↦ basicReformFlat_quadForm_eq Q x)]

/-- For `0 < m`, the flat $mn$-variable binary reformulation supremum is an attained maximum. -/
theorem isGreatest_basicReformFlat {m n : ℕ} (hm : 0 < m) (Q : Matrix (Fin n) (Fin n) ℂ) :
    IsGreatest
      ((fun x ↦ x ⬝ᵥ basicReformMatrixFlat m Q *ᵥ x) '' basicReformFeasibleSetFlat m n)
      (sSup ((fun x ↦ x ⬝ᵥ basicReformMatrixFlat m Q *ᵥ x) '' basicReformFeasibleSetFlat m n)) :=
  ((basicReformFeasibleSetFlat_nonempty hm).image _).isGreatest_csSup
    ((basicReformFeasibleSetFlat_finite hm).image _)

/-- For `0 < m` and Hermitian `Q`, `basicReformMatrixFlat m Q` is real symmetric and the flat
$mn$-variable binary reformulation maximum equals the greatest element of the literal complex
quadratic form `z^* Q z` on $B_m^n$ under `ComplexOrder`. -/
theorem isGreatest_hermitianQuadForm_basicReformFlat {m n : ℕ} (hm : 0 < m)
    {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.IsHermitian) :
    (basicReformMatrixFlat m Q).IsSymm ∧
      IsGreatest (hermitianQuadForm Q '' rootsOfUnityVecSet m n)
        ((sSup ((fun x ↦ x ⬝ᵥ basicReformMatrixFlat m Q *ᵥ x) ''
          basicReformFeasibleSetFlat m n) : ℝ) : ℂ) := by
  refine ⟨basicReformMatrixFlat_isSymm m hQ, ?_⟩
  rw [← genQuboOptVal_eq_basicReformFlat hm Q]
  exact isGreatest_hermitianQuadForm_genQuboOptVal hm hQ

end BasicReformulation

/-! ### Section 4.2, Case $m = 4$: Unconstrained $2n$-variable pure QUBO reformulation -/

section CaseFourQubo

/-- The real $2n \times 2n$ block matrix $\begin{bmatrix} \mathrm{Re}(Q) & -\mathrm{Im}(Q) \\
\mathrm{Im}(Q) & \mathrm{Re}(Q) \end{bmatrix}$ indexed by `Fin n ⊕ Fin n`. -/
def realBlockMatrix {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (Q.map Complex.re) (-(Q.map Complex.im)) (Q.map Complex.im) (Q.map Complex.re)

/-- Canonical equivalence `Fin n ⊕ Fin n ≃ Fin (2 * n)`. -/
def finSumFinEquivTwoMul (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (two_mul n).symm)

/-- Flat `Fin (2 * n)` reindexing of `realBlockMatrix Q`. -/
def realBlockMatrixFlat {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  (realBlockMatrix Q).submatrix (finSumFinEquivTwoMul n).symm (finSumFinEquivTwoMul n).symm

@[simp]
theorem realBlockMatrixFlat_apply {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (p q : Fin (2 * n)) :
    realBlockMatrixFlat Q p q =
      realBlockMatrix Q ((finSumFinEquivTwoMul n).symm p) ((finSumFinEquivTwoMul n).symm q) := rfl

/-- For Hermitian `Q`, `realBlockMatrix Q` is a real symmetric matrix. -/
theorem realBlockMatrix_isSymm {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q.IsHermitian) : (realBlockMatrix Q).IsSymm := by
  have hre : ∀ i j : Fin n, (Q j i).re = (Q i j).re := fun i j ↦ by
    simpa [Complex.star_def] using congrArg Complex.re (hQ.apply i j)
  have him : ∀ i j : Fin n, (Q j i).im = -(Q i j).im := fun i j ↦ by
    have h := congrArg Complex.im (hQ.apply i j)
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  ext p q
  rcases p with i | i <;> rcases q with j | j
  · simp only [Matrix.transpose_apply, realBlockMatrix, Matrix.fromBlocks_apply₁₁, Matrix.map_apply]
    exact hre i j
  · simp only [Matrix.transpose_apply, realBlockMatrix, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.map_apply, Matrix.neg_apply]
    exact him i j
  · simp only [Matrix.transpose_apply, realBlockMatrix, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.map_apply, Matrix.neg_apply]
    rw [him i j, neg_neg]
  · simp only [Matrix.transpose_apply, realBlockMatrix, Matrix.fromBlocks_apply₂₂, Matrix.map_apply]
    exact hre i j

/-- For Hermitian `Q`, `realBlockMatrixFlat Q` is a real symmetric matrix. -/
theorem realBlockMatrixFlat_isSymm {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q.IsHermitian) : (realBlockMatrixFlat Q).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, realBlockMatrixFlat_apply]
  exact congrFun (congrFun (realBlockMatrix_isSymm hQ)
    ((finSumFinEquivTwoMul n).symm p)) ((finSumFinEquivTwoMul n).symm q)

/-- The hypercube `{-1, 1} ^ d` in `Fin d → ℝ`. -/
def binarySignSet (d : ℕ) : Set (Fin d → ℝ) :=
  {v | ∀ i, v i = -1 ∨ v i = 1}

@[simp]
theorem mem_binarySignSet {d : ℕ} {v : Fin d → ℝ} :
    v ∈ binarySignSet d ↔ ∀ i, v i = -1 ∨ v i = 1 := Iff.rfl

/-- The hypercube `{-1, 1} ^ (Fin n ⊕ Fin n)` in `Fin n ⊕ Fin n → ℝ`. -/
def binarySignPairSet (n : ℕ) : Set (Fin n ⊕ Fin n → ℝ) :=
  {v | ∀ i, v i = -1 ∨ v i = 1}

@[simp]
theorem mem_binarySignPairSet {n : ℕ} {v : Fin n ⊕ Fin n → ℝ} :
    v ∈ binarySignPairSet n ↔ ∀ i, v i = -1 ∨ v i = 1 := Iff.rfl

/-- Exact enumeration of the 4th roots of unity: `B_4 = {1, -1, I, -I}`. -/
theorem rootsOfUnitySet_four :
    rootsOfUnitySet 4 = {1, -1, Complex.I, -Complex.I} := by
  ext z
  simp only [mem_rootsOfUnitySet, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hz
    have hfac : (z - 1) * (z + 1) * (z - Complex.I) * (z + Complex.I) = 0 := by
      calc
        (z - 1) * (z + 1) * (z - Complex.I) * (z + Complex.I)
          = (z ^ 2 - 1) * (z ^ 2 - Complex.I ^ 2) := by ring
        _ = z ^ 4 - 1 := by rw [Complex.I_sq]; ring
        _ = 0 := sub_eq_zero.mpr hz
    rcases mul_eq_zero.mp hfac with h123 | h4
    · rcases mul_eq_zero.mp h123 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · left; exact sub_eq_zero.mp h1
        · right; left; exact eq_neg_of_add_eq_zero_left h2
      · right; right; left; exact sub_eq_zero.mp h3
    · right; right; right; exact eq_neg_of_add_eq_zero_left h4
  · rintro (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
    · rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, neg_sq, Complex.I_sq]; norm_num

/-- The set of complex Gaussian corners `{-1, 1} + {-1, 1} * i`. -/
def gaussianSignSet : Set ℂ :=
  {w | (w.re = -1 ∨ w.re = 1) ∧ (w.im = -1 ∨ w.im = 1)}

/-- The change-of-variables map `z ↦ (1 + I) * z` maps `rootsOfUnitySet 4` bijectively onto
`gaussianSignSet = {x + y * I | x, y ∈ {-1, 1}}`. -/
theorem mul_one_add_I_bijOn_rootsOfUnitySet_four :
    Set.BijOn (fun z : ℂ ↦ (1 + Complex.I) * z) (rootsOfUnitySet 4) gaussianSignSet := by
  have hne : (1 + Complex.I : ℂ) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; norm_num at this
  refine ⟨?_, fun _ _ _ _ h ↦ mul_left_cancel₀ hne h, ?_⟩
  · intro z hz
    rw [rootsOfUnitySet_four] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp [gaussianSignSet]
  · rintro w ⟨hre, him⟩
    have hw_eq : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
    rcases hre with hre | hre <;> rcases him with him | him
    · exact ⟨-1, by rw [rootsOfUnitySet_four]; simp,
        by rw [hw_eq, hre, him]; apply Complex.ext <;> simp⟩
    · exact ⟨Complex.I, by rw [rootsOfUnitySet_four]; simp,
        by rw [hw_eq, hre, him]; apply Complex.ext <;> simp⟩
    · exact ⟨-Complex.I, by rw [rootsOfUnitySet_four]; simp,
        by rw [hw_eq, hre, him]; apply Complex.ext <;> simp⟩
    · exact ⟨1, by rw [rootsOfUnitySet_four]; simp,
        by rw [hw_eq, hre, him]; apply Complex.ext <;> simp⟩

/-- Map sending a real split vector `v : Fin n ⊕ Fin n → ℝ` to the complex vector
`z = (1 + i)⁻¹ (x + i y)` where `x = v ∘ Sum.inl` and `y = v ∘ Sum.inr`. -/
noncomputable def binarySignPairToRootVec {n : ℕ} (v : Fin n ⊕ Fin n → ℝ) : Fin n → ℂ :=
  fun j ↦ (1 + Complex.I)⁻¹ * ((v (Sum.inl j) : ℂ) + (v (Sum.inr j) : ℂ) * Complex.I)

/-- `binarySignPairToRootVec` maps `binarySignPairSet n` bijectively onto
`rootsOfUnityVecSet 4 n`. -/
theorem binarySignPairToRootVec_bijOn {n : ℕ} :
    Set.BijOn (binarySignPairToRootVec (n := n))
      (binarySignPairSet n) (rootsOfUnityVecSet 4 n) := by
  have hne : (1 + Complex.I : ℂ) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; norm_num at this
  refine ⟨?_, ?_, ?_⟩
  · intro v hv j
    have hw : ((v (Sum.inl j) : ℂ) + (v (Sum.inr j) : ℂ) * Complex.I) ∈ gaussianSignSet := by
      simp [gaussianSignSet, hv (Sum.inl j), hv (Sum.inr j)]
    obtain ⟨z, hz, hzw⟩ := mul_one_add_I_bijOn_rootsOfUnitySet_four.surjOn hw
    rwa [binarySignPairToRootVec, ← hzw, inv_mul_cancel_left₀ hne]
  · intro v₁ _ v₂ _ h
    funext p
    cases p with
    | inl j => simpa using congrArg Complex.re (mul_left_cancel₀ (inv_ne_zero hne) (congrFun h j))
    | inr j => simpa using congrArg Complex.im (mul_left_cancel₀ (inv_ne_zero hne) (congrFun h j))
  · intro z hz
    let v : Fin n ⊕ Fin n → ℝ :=
      Sum.elim (fun j ↦ ((1 + Complex.I) * z j).re) (fun j ↦ ((1 + Complex.I) * z j).im)
    refine ⟨v, ?_, funext fun j ↦ by
      simp only [binarySignPairToRootVec, v, Sum.elim_inl, Sum.elim_inr, Complex.re_add_im,
        inv_mul_cancel_left₀ hne]⟩
    rintro (j | j)
    · exact (mul_one_add_I_bijOn_rootsOfUnitySet_four.mapsTo (hz j)).1
    · exact (mul_one_add_I_bijOn_rootsOfUnitySet_four.mapsTo (hz j)).2

/-- Real quadratic-form expansion for any complex matrix `Q` and real split vector
`v : Fin n ⊕ Fin n → ℝ`: `Re((x + i y)^* Q (x + i y)) = vᵀ realBlockMatrix Q v`. -/
theorem hermitianQuadFormReal_eq_realBlockMatrix {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ)
    (v : Fin n ⊕ Fin n → ℝ) :
    hermitianQuadFormReal Q
        (fun j ↦ (v (Sum.inl j) : ℂ) + (v (Sum.inr j) : ℂ) * Complex.I) =
      v ⬝ᵥ realBlockMatrix Q *ᵥ v := by
  let x : Fin n → ℝ := fun j ↦ v (Sum.inl j)
  let y : Fin n → ℝ := fun j ↦ v (Sum.inr j)
  rw [hermitianQuadFormReal_def, hermitianQuadForm_eq_sum, Complex.re_sum]
  simp only [Complex.re_sum, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, realBlockMatrix,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.map_apply, Matrix.neg_apply]
  have hterm : ∀ i j : Fin n,
      (Q i j * star ((x i : ℂ) + (y i : ℂ) * Complex.I) *
        ((x j : ℂ) + (y j : ℂ) * Complex.I)).re =
      (x i * ((Q i j).re * x j) + x i * (-(Q i j).im * y j)) +
        (y i * ((Q i j).im * x j) + y i * ((Q i j).re * y j)) := fun i j ↦ by
    simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  calc
    ∑ i : Fin n, ∑ j : Fin n,
        (Q i j * star ((x i : ℂ) + (y i : ℂ) * Complex.I) *
          ((x j : ℂ) + (y j : ℂ) * Complex.I)).re
      = ∑ i : Fin n, ∑ j : Fin n,
          ((x i * ((Q i j).re * x j) + x i * (-(Q i j).im * y j)) +
            (y i * ((Q i j).im * x j) + y i * ((Q i j).re * y j))) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j
    _ = (∑ i : Fin n, x i * ((∑ j : Fin n, (Q i j).re * x j) +
            ∑ j : Fin n, -(Q i j).im * y j)) +
        (∑ i : Fin n, y i * ((∑ j : Fin n, (Q i j).im * x j) +
            ∑ j : Fin n, (Q i j).re * y j)) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_add]

/-- Pointwise identity for the $m = 4$ QUBO reformulation: for any `Q` and `v : Fin n ⊕ Fin n → ℝ`,
`hermitianQuadFormReal Q (binarySignPairToRootVec v) = (1 / 2) * (vᵀ realBlockMatrix Q v)`. -/
theorem hermitianQuadFormReal_binarySignPairToRootVec {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ)
    (v : Fin n ⊕ Fin n → ℝ) :
    hermitianQuadFormReal Q (binarySignPairToRootVec v) =
      (1 / 2 : ℝ) * (v ⬝ᵥ realBlockMatrix Q *ᵥ v) := by
  have hsmul : binarySignPairToRootVec v =
      (1 + Complex.I)⁻¹ • (fun j ↦ (v (Sum.inl j) : ℂ) + (v (Sum.inr j) : ℂ) * Complex.I) := rfl
  have hnorm_sq : ‖(1 + Complex.I : ℂ)‖ ^ 2 = 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; norm_num
  rw [hsmul, hermitianQuadFormReal_smul, norm_inv, inv_pow, hnorm_sq, one_div,
    hermitianQuadFormReal_eq_realBlockMatrix]

/-- `binarySignPairSet n` is finite. -/
theorem binarySignPairSet_finite (n : ℕ) : (binarySignPairSet n).Finite := by
  have h : binarySignPairSet n = Set.univ.pi fun _ : Fin n ⊕ Fin n ↦ ({-1, 1} : Set ℝ) := by
    ext v; simp [binarySignPairSet]
  exact h ▸ Set.Finite.pi fun _ ↦ (Set.finite_singleton (1 : ℝ)).insert (-1)

/-- `binarySignPairSet n` is nonempty. -/
theorem binarySignPairSet_nonempty (n : ℕ) : (binarySignPairSet n).Nonempty :=
  ⟨fun _ ↦ 1, fun _ ↦ Or.inr rfl⟩

/-- `binarySignSet d` is finite. -/
theorem binarySignSet_finite (d : ℕ) : (binarySignSet d).Finite := by
  have h : binarySignSet d = Set.univ.pi fun _ : Fin d ↦ ({-1, 1} : Set ℝ) := by
    ext v; simp [binarySignSet]
  exact h ▸ Set.Finite.pi fun _ ↦ (Set.finite_singleton (1 : ℝ)).insert (-1)

/-- `binarySignSet d` is nonempty. -/
theorem binarySignSet_nonempty (d : ℕ) : (binarySignSet d).Nonempty :=
  ⟨fun _ ↦ 1, fun _ ↦ Or.inr rfl⟩

/-- Reindexing bijection between `binarySignSet (2 * n)` and `binarySignPairSet n`. -/
theorem binarySignFlat_bijOn (n : ℕ) :
    Set.BijOn (fun v : Fin (2 * n) → ℝ ↦ v ∘ finSumFinEquivTwoMul n)
      (binarySignSet (2 * n)) (binarySignPairSet n) := by
  refine ⟨fun v hv p ↦ hv (finSumFinEquivTwoMul n p), ?_, ?_⟩
  · intro v₁ _ v₂ _ h
    funext q
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      congrFun h ((finSumFinEquivTwoMul n).symm q)
  · exact fun v hv ↦ ⟨v ∘ (finSumFinEquivTwoMul n).symm, fun q ↦ hv _, funext fun p ↦ by simp⟩

/-- Flat quadratic-form compatibility for `realBlockMatrixFlat`. -/
theorem realBlockMatrixFlat_quadForm_eq {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ)
    (v : Fin (2 * n) → ℝ) :
    v ⬝ᵥ realBlockMatrixFlat Q *ᵥ v =
      (v ∘ finSumFinEquivTwoMul n) ⬝ᵥ realBlockMatrix Q *ᵥ (v ∘ finSumFinEquivTwoMul n) :=
  quadForm_submatrix_equiv (finSumFinEquivTwoMul n) (realBlockMatrix Q) v v

/-- Unconstrained $2n$-variable QUBO reformulation for $m = 4$ (block-indexed):
for any complex matrix `Q`,
`genQuboOptVal 4 Q = sSup {(1 / 2) * vᵀ realBlockMatrix Q v : v ∈ {-1, 1} ^ (Fin n ⊕ Fin n)}`. -/
theorem genQuboOptVal_four_eq_qubo {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) :
    genQuboOptVal 4 Q =
      sSup ((fun v ↦ (1 / 2 : ℝ) * (v ⬝ᵥ realBlockMatrix Q *ᵥ v)) '' binarySignPairSet n) := by
  rw [genQuboOptVal_def,
    image_eq_of_bijOn binarySignPairToRootVec_bijOn
      (fun v _ ↦ (hermitianQuadFormReal_binarySignPairToRootVec Q v).symm)]

/-- Unconstrained $2n$-variable QUBO reformulation for $m = 4$ (flat `Fin (2 * n)` indexing):
for any complex matrix `Q`,
`genQuboOptVal 4 Q = sSup {(1 / 2) * vᵀ realBlockMatrixFlat Q v : v ∈ {-1, 1} ^ (2n)}`. -/
theorem genQuboOptVal_four_eq_quboFlat {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) :
    genQuboOptVal 4 Q =
      sSup ((fun v ↦ (1 / 2 : ℝ) * (v ⬝ᵥ realBlockMatrixFlat Q *ᵥ v)) ''
        binarySignSet (2 * n)) := by
  rw [genQuboOptVal_four_eq_qubo Q,
    image_eq_of_bijOn (binarySignFlat_bijOn n)
      (fun v _ ↦ congrArg ((1 / 2 : ℝ) * ·) (realBlockMatrixFlat_quadForm_eq Q v))]

/-- The flat $2n$-variable QUBO supremum for $m = 4$ is an attained maximum. -/
theorem isGreatest_quboFlat_four {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) :
    IsGreatest
      ((fun v ↦ (1 / 2 : ℝ) * (v ⬝ᵥ realBlockMatrixFlat Q *ᵥ v)) '' binarySignSet (2 * n))
      (sSup ((fun v ↦ (1 / 2 : ℝ) * (v ⬝ᵥ realBlockMatrixFlat Q *ᵥ v)) ''
        binarySignSet (2 * n))) :=
  ((binarySignSet_nonempty (2 * n)).image _).isGreatest_csSup
    ((binarySignSet_finite (2 * n)).image _)

/-- For Hermitian `Q`, `realBlockMatrixFlat Q` is real symmetric and the flat $2n$-variable QUBO
maximum equals the greatest element of the literal complex quadratic form `z^* Q z` on $B_4^n$
under `ComplexOrder`. -/
theorem isGreatest_hermitianQuadForm_quboFlat_four {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.IsHermitian) :
    (realBlockMatrixFlat Q).IsSymm ∧
      IsGreatest (hermitianQuadForm Q '' rootsOfUnityVecSet 4 n)
        ((sSup ((fun v ↦ (1 / 2 : ℝ) * (v ⬝ᵥ realBlockMatrixFlat Q *ᵥ v)) ''
          binarySignSet (2 * n)) : ℝ) : ℂ) := by
  refine ⟨realBlockMatrixFlat_isSymm hQ, ?_⟩
  rw [← genQuboOptVal_four_eq_quboFlat Q]
  exact isGreatest_hermitianQuadForm_genQuboOptVal (by norm_num : 0 < 4) hQ

end CaseFourQubo

/-! ### Section 5.1: MIMO detection MLE reduction to generalized QUBO -/

section MimoReduction

/-- Canonical equivalence `Unit ⊕ Fin n ≃ Fin (n + 1)` sending `Sum.inl ()` to `0` and
`Sum.inr i` to `i.succ`. -/
def unitSumFinEquiv (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n + 1) where
  toFun
    | Sum.inl () => 0
    | Sum.inr i => i.succ
  invFun := Fin.cases (Sum.inl ()) Sum.inr
  left_inv
    | Sum.inl () => rfl
    | Sum.inr i => by simp
  right_inv := Fin.cases rfl fun _ ↦ rfl

/-- The block-indexed $(n + 1) \times (n + 1)$ Hermitian matrix
$\begin{bmatrix} -r^* r & r^* H \\ H^* r & -H^* H \end{bmatrix}$ associated with the MIMO
detection problem $\min_{x \in B_m^n} \|Hx - r\|_2^2$. -/
def mimoQuadMatrix {d n : ℕ} (H : Matrix (Fin d) (Fin n) ℂ) (r : Fin d → ℂ) :
    Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℂ :=
  Matrix.of fun
    | Sum.inl (), Sum.inl () => -(star r ⬝ᵥ r)
    | Sum.inl (), Sum.inr j => (star r ᵥ* H) j
    | Sum.inr i, Sum.inl () => (Hᴴ *ᵥ r) i
    | Sum.inr i, Sum.inr j => -(Hᴴ * H) i j

/-- Flat `Fin (n + 1)` reindexing of `mimoQuadMatrix H r`. -/
def mimoQuadMatrixFin {d n : ℕ} (H : Matrix (Fin d) (Fin n) ℂ) (r : Fin d → ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (mimoQuadMatrix H r).submatrix (unitSumFinEquiv n).symm (unitSumFinEquiv n).symm

@[simp]
theorem mimoQuadMatrixFin_apply {d n : ℕ} (H : Matrix (Fin d) (Fin n) ℂ) (r : Fin d → ℂ)
    (p q : Fin (n + 1)) :
    mimoQuadMatrixFin H r p q =
      mimoQuadMatrix H r ((unitSumFinEquiv n).symm p) ((unitSumFinEquiv n).symm q) := rfl

/-- `mimoQuadMatrix H r` is Hermitian for every channel matrix `H` and observation vector `r`. -/
theorem mimoQuadMatrix_isHermitian {d n : ℕ} (H : Matrix (Fin d) (Fin n) ℂ) (r : Fin d → ℂ) :
    (mimoQuadMatrix H r).IsHermitian := by
  ext p q
  rcases p with ⟨⟩ | i <;> rcases q with ⟨⟩ | j <;>
    simp only [Matrix.conjTranspose_apply, mimoQuadMatrix, Matrix.of_apply, Matrix.mulVec,
      Matrix.vecMul, Matrix.mul_apply, dotProduct, Pi.star_apply, star_neg, star_sum, star_mul,
      star_star]

/-- `mimoQuadMatrixFin H r` is Hermitian for every channel matrix `H` and observation vector `r`. -/
theorem mimoQuadMatrixFin_isHermitian {d n : ℕ} (H : Matrix (Fin d) (Fin n) ℂ) (r : Fin d → ℂ) :
    (mimoQuadMatrixFin H r).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, mimoQuadMatrixFin_apply]
  exact congrFun (congrFun (mimoQuadMatrix_isHermitian H r)
    ((unitSumFinEquiv n).symm p)) ((unitSumFinEquiv n).symm q)

/-- The MIMO detection least-squares objective $\|H x - r\|_2^2 = \sum_{i=1}^d |(Hx - r)_i|^2$. -/
noncomputable def mimoObjective {d n : ℕ} (H : Matrix (Fin d) (Fin n) ℂ) (r : Fin d → ℂ)
    (x : Fin n → ℂ) : ℝ :=
  ∑ i : Fin d, ‖(H *ᵥ x - r) i‖ ^ 2

/-- Definitional unfolding of `mimoObjective`. -/
theorem mimoObjective_def {d n : ℕ} (H : Matrix (Fin d) (Fin n) ℂ) (r : Fin d → ℂ)
    (x : Fin n → ℂ) :
    mimoObjective H r x = ∑ i : Fin d, ‖(H *ᵥ x - r) i‖ ^ 2 := rfl

/-- Optimal value $\min_{x \in B_m^n} \|H x - r\|_2^2$ of the $m$-PSK MIMO detection problem. -/
noncomputable def mimoOptVal {d n : ℕ} (m : ℕ) (H : Matrix (Fin d) (Fin n) ℂ)
    (r : Fin d → ℂ) : ℝ :=
  sInf (mimoObjective H r '' rootsOfUnityVecSet m n)

/-- Definitional unfolding of `mimoOptVal`. -/
theorem mimoOptVal_def {d n : ℕ} (m : ℕ) (H : Matrix (Fin d) (Fin n) ℂ) (r : Fin d → ℂ) :
    mimoOptVal m H r = sInf (mimoObjective H r '' rootsOfUnityVecSet m n) := rfl

/-- For `0 < m`, `mimoOptVal m H r` is the attained minimum of `mimoObjective H r` on $B_m^n$. -/
theorem isLeast_mimoOptVal {d m n : ℕ} (hm : 0 < m) (H : Matrix (Fin d) (Fin n) ℂ)
    (r : Fin d → ℂ) :
    IsLeast (mimoObjective H r '' rootsOfUnityVecSet m n) (mimoOptVal m H r) :=
  ((rootsOfUnityVecSet_nonempty m n).image _).isLeast_csInf
    ((rootsOfUnityVecSet_finite hm).image _)

private lemma mimoQuadMatrix_quadForm_expand {d n : ℕ} (H : Matrix (Fin d) (Fin n) ℂ)
    (r : Fin d → ℂ) (z₀ : ℂ) (y : Fin n → ℂ) :
    star (Sum.elim (fun _ : Unit ↦ z₀) y) ⬝ᵥ
      mimoQuadMatrix H r *ᵥ Sum.elim (fun _ : Unit ↦ z₀) y =
    -(star z₀ * z₀) * (star r ⬝ᵥ r) +
      star z₀ * (star r ⬝ᵥ (H *ᵥ y)) +
      z₀ * (star (H *ᵥ y) ⬝ᵥ r) -
      star (H *ᵥ y) ⬝ᵥ (H *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMul, Fintype.sum_sum_type,
    Fintype.sum_unique, Pi.star_apply, Sum.elim_inl, Sum.elim_inr, mimoQuadMatrix,
    Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.mul_apply]
  have hA : star z₀ * (-(∑ k : Fin d, star (r k) * r k) * z₀) =
      -(star z₀ * z₀) * ∑ k : Fin d, star (r k) * r k := by ring
  have hB : star z₀ * ∑ j : Fin n, (∑ k : Fin d, star (r k) * H k j) * y j =
      star z₀ * ∑ k : Fin d, star (r k) * ∑ j : Fin n, H k j * y j := by
    congr 1
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hC : ∑ i : Fin n, star (y i) * ((∑ k : Fin d, star (H k i) * r k) * z₀) =
      z₀ * ∑ k : Fin d, star (∑ i : Fin n, H k i * y i) * r k := by
    simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hD :
      ∑ i : Fin n, star (y i) * ∑ j : Fin n, -(∑ k : Fin d, star (H k i) * H k j) * y j =
      -(∑ k : Fin d, star (∑ i : Fin n, H k i * y i) * ∑ j : Fin n, H k j * y j) := by
    have hD1 :
        ∑ i : Fin n, star (y i) * ∑ j : Fin n, -(∑ k : Fin d, star (H k i) * H k j) * y j =
        -(∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin d,
            star (y i) * (star (H k i) * H k j * y j)) := by
      simp only [neg_mul, Finset.sum_neg_distrib, mul_neg, Finset.mul_sum, Finset.sum_mul]
    rw [hD1]
    congr 1
    calc
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin d, star (y i) * (star (H k i) * H k j * y j)
        = ∑ i : Fin n, ∑ k : Fin d, ∑ j : Fin n,
            star (y i) * (star (H k i) * H k j * y j) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : Fin d, ∑ i : Fin n, ∑ j : Fin n,
            star (y i) * (star (H k i) * H k j * y j) := Finset.sum_comm
      _ = ∑ k : Fin d, star (∑ i : Fin n, H k i * y i) * ∑ j : Fin n, H k j * y j := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  calc
    star z₀ * (-(∑ k : Fin d, star (r k) * r k) * z₀ +
        ∑ j : Fin n, (∑ k : Fin d, star (r k) * H k j) * y j) +
      ∑ i : Fin n, star (y i) * ((∑ k : Fin d, star (H k i) * r k) * z₀ +
        ∑ j : Fin n, -(∑ k : Fin d, star (H k i) * H k j) * y j)
      = star z₀ * (-(∑ k : Fin d, star (r k) * r k) * z₀) +
        star z₀ * (∑ j : Fin n, (∑ k : Fin d, star (r k) * H k j) * y j) +
        (∑ i : Fin n, star (y i) * ((∑ k : Fin d, star (H k i) * r k) * z₀)) +
        (∑ i : Fin n, star (y i) *
          ∑ j : Fin n, -(∑ k : Fin d, star (H k i) * H k j) * y j) := by
        simp only [mul_add, Finset.sum_add_distrib]; ring
    _ = -(star z₀ * z₀) * (∑ k : Fin d, star (r k) * r k) +
        star z₀ * (∑ k : Fin d, star (r k) * ∑ j : Fin n, H k j * y j) +
        z₀ * (∑ k : Fin d, star (∑ i : Fin n, H k i * y i) * r k) -
        (∑ k : Fin d, star (∑ i : Fin n, H k i * y i) * ∑ j : Fin n, H k j * y j) := by
        rw [hA, hB, hC, hD]; ring

/-- Pointwise quadratic-form identity for the MIMO reduction: for `z₀ ∈ B_m` and `y : Fin n → ℂ`
(`0 < m`), the quadratic form of `mimoQuadMatrix H r` at `(z₀, y)` equals
`-mimoObjective H r (z₀⁻¹ • y)`. -/
theorem mimoQuadMatrix_quadForm_eq_neg_mimoObjective {d m n : ℕ} (hm : 0 < m)
    (H : Matrix (Fin d) (Fin n) ℂ) (r : Fin d → ℂ)
    {z₀ : ℂ} (hz₀ : z₀ ∈ rootsOfUnitySet m) (y : Fin n → ℂ) :
    (star (Sum.elim (fun _ : Unit ↦ z₀) y) ⬝ᵥ
        mimoQuadMatrix H r *ᵥ Sum.elim (fun _ : Unit ↦ z₀) y).re =
      -mimoObjective H r (z₀⁻¹ • y) := by
  have hz₀_star : star z₀ = z₀⁻¹ := star_eq_inv_of_mem_rootsOfUnitySet hm hz₀
  have hz₀_norm : star z₀ * z₀ = 1 := by
    rw [hz₀_star, inv_mul_cancel₀ (ne_zero_of_mem_rootsOfUnitySet hm hz₀)]
  have hcomplex :
      star (Sum.elim (fun _ : Unit ↦ z₀) y) ⬝ᵥ
        mimoQuadMatrix H r *ᵥ Sum.elim (fun _ : Unit ↦ z₀) y =
      -(∑ i : Fin d, star ((H *ᵥ (z₀⁻¹ • y) - r) i) * (H *ᵥ (z₀⁻¹ • y) - r) i) := by
    rw [mimoQuadMatrix_quadForm_expand, hz₀_norm, neg_one_mul, Matrix.mulVec_smul]
    simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply,
      star_sub, star_mul, ← hz₀_star, star_star, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc
      -(star (r k) * r k) + star z₀ * (star (r k) * (H *ᵥ y) k) +
          z₀ * (star ((H *ᵥ y) k) * r k) - star ((H *ᵥ y) k) * (H *ᵥ y) k
        = -(star (r k) * r k) + star z₀ * (star (r k) * (H *ᵥ y) k) +
          z₀ * (star ((H *ᵥ y) k) * r k) -
          (star z₀ * z₀) * (star ((H *ᵥ y) k) * (H *ᵥ y) k) := by rw [hz₀_norm, one_mul]
      _ = -((star ((H *ᵥ y) k) * z₀ - star (r k)) * (star z₀ * (H *ᵥ y) k - r k)) := by ring
  rw [hcomplex, Complex.neg_re, Complex.re_sum, mimoObjective_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnorm : star ((H *ᵥ (z₀⁻¹ • y) - r) i) * (H *ᵥ (z₀⁻¹ • y) - r) i =
      ((‖(H *ᵥ (z₀⁻¹ • y) - r) i‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj']; norm_cast
  rw [hnorm, Complex.ofReal_re]

/-- Exact reduction of $m$-PSK MIMO maximum-likelihood detection to generalized QUBO:
for every `0 < m`, `genQuboOptVal m (mimoQuadMatrixFin H r) = -mimoOptVal m H r`. -/
theorem genQuboOptVal_mimoQuadMatrixFin_eq_neg_mimoOptVal {d m n : ℕ} (hm : 0 < m)
    (H : Matrix (Fin d) (Fin n) ℂ) (r : Fin d → ℂ) :
    genQuboOptVal m (mimoQuadMatrixFin H r) = -mimoOptVal m H r := by
  have himage :
      hermitianQuadFormReal (mimoQuadMatrixFin H r) '' rootsOfUnityVecSet m (n + 1) =
        Neg.neg '' (mimoObjective H r '' rootsOfUnityVecSet m n) := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      let z₀ : ℂ := w 0
      let y : Fin n → ℂ := fun i ↦ w i.succ
      have hz₀ : z₀ ∈ rootsOfUnitySet m := hw 0
      have hx : z₀⁻¹ • y ∈ rootsOfUnityVecSet m n := fun i ↦
        mul_mem_rootsOfUnitySet (inv_mem_rootsOfUnitySet hz₀) (hw i.succ)
      have hcomp : w ∘ unitSumFinEquiv n = Sum.elim (fun _ : Unit ↦ z₀) y :=
        funext fun p ↦ by rcases p with ⟨⟩ | i <;> rfl
      have hquad : hermitianQuadFormReal (mimoQuadMatrixFin H r) w =
          (star (Sum.elim (fun _ : Unit ↦ z₀) y) ⬝ᵥ
            mimoQuadMatrix H r *ᵥ Sum.elim (fun _ : Unit ↦ z₀) y).re := by
        rw [hermitianQuadFormReal_def, hermitianQuadForm_def, mimoQuadMatrixFin,
          quadForm_submatrix_equiv (unitSumFinEquiv n) (mimoQuadMatrix H r) (star w) w]
        exact congrArg Complex.re (by
          change (star (w ∘ unitSumFinEquiv n) ⬝ᵥ _ *ᵥ _) = _
          rw [hcomp])
      rw [hquad, mimoQuadMatrix_quadForm_eq_neg_mimoObjective hm H r hz₀ y]
      exact ⟨mimoObjective H r (z₀⁻¹ • y), ⟨z₀⁻¹ • y, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      let w : Fin (n + 1) → ℂ :=
        Sum.elim (fun _ : Unit ↦ (1 : ℂ)) x ∘ (unitSumFinEquiv n).symm
      have hw : w ∈ rootsOfUnityVecSet m (n + 1) :=
        Fin.cases (one_mem_rootsOfUnitySet m) (fun i ↦ hx i)
      refine ⟨w, hw, ?_⟩
      have hcomp : w ∘ unitSumFinEquiv n = Sum.elim (fun _ : Unit ↦ (1 : ℂ)) x :=
        funext fun p ↦ by simp [w]
      have hquad : hermitianQuadFormReal (mimoQuadMatrixFin H r) w =
          (star (Sum.elim (fun _ : Unit ↦ (1 : ℂ)) x) ⬝ᵥ
            mimoQuadMatrix H r *ᵥ Sum.elim (fun _ : Unit ↦ (1 : ℂ)) x).re := by
        rw [hermitianQuadFormReal_def, hermitianQuadForm_def, mimoQuadMatrixFin,
          quadForm_submatrix_equiv (unitSumFinEquiv n) (mimoQuadMatrix H r) (star w) w]
        exact congrArg Complex.re (by
          change (star (w ∘ unitSumFinEquiv n) ⬝ᵥ _ *ᵥ _) = _
          rw [hcomp])
      rw [hquad, mimoQuadMatrix_quadForm_eq_neg_mimoObjective hm H r (one_mem_rootsOfUnitySet m) x]
      simp
  rw [genQuboOptVal_def, himage, mimoOptVal_def]
  have hleast := isLeast_mimoOptVal hm H r
  have hgreatest : IsGreatest (Neg.neg '' (mimoObjective H r '' rootsOfUnityVecSet m n))
      (-mimoOptVal m H r) :=
    ⟨⟨mimoOptVal m H r, hleast.1, rfl⟩, by rintro _ ⟨a, ha, rfl⟩; exact neg_le_neg (hleast.2 ha)⟩
  exact hgreatest.csSup_eq

end MimoReduction

/-! ### Non-vacuity intended-domain witnesses -/

section Witnesses

/-- Concrete non-diagonal Hermitian $2 \times 2$ matrix with imaginary off-diagonal entries:
`[[1, I], [-I, 1]]`. -/
def witnessHermitianMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1
    | 0, 1 => Complex.I
    | 1, 0 => -Complex.I
    | _, _ => 1

/-- `witnessHermitianMat` is Hermitian. -/
theorem witnessHermitianMat_isHermitian : witnessHermitianMat.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witnessHermitianMat]

/-- For `witnessHermitianMat = [[1, I], [-I, 1]]`, `genQuboOptVal 4 witnessHermitianMat = 4`,
attained at `(1, -I)`. -/
theorem witnessHermitianMat_genQuboOptVal_four :
    genQuboOptVal 4 witnessHermitianMat = 4 := by
  have hgr := isGreatest_genQuboOptVal (by norm_num : 0 < 4) witnessHermitianMat
  apply le_antisymm
  · obtain ⟨z, hz, hval⟩ := hgr.1
    rw [← hval, hermitianQuadFormReal_def, hermitianQuadForm_eq_sum]
    simp only [Fin.sum_univ_two, witnessHermitianMat, Matrix.of_apply, Fin.val_zero, Fin.val_one]
    have hz0 := hz 0
    have hz1 := hz 1
    rw [rootsOfUnitySet_four] at hz0 hz1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz0 hz1
    rcases hz0 with h0 | h0 | h0 | h0 <;> rcases hz1 with h1 | h1 | h1 | h1 <;>
      simp [h0, h1] <;> norm_num
  · let z : Fin 2 → ℂ := Fin.cons 1 (Fin.cons (-Complex.I) finZeroElim)
    have hz : z ∈ rootsOfUnityVecSet 4 2 := fun i ↦ by
      fin_cases i <;> rw [rootsOfUnitySet_four] <;> simp [z]
    have hval : hermitianQuadFormReal witnessHermitianMat z = 4 := by
      rw [hermitianQuadFormReal_def, hermitianQuadForm_eq_sum]
      simp [Fin.sum_univ_two, witnessHermitianMat, z]; norm_num
    rw [← hval]
    exact hermitianQuadFormReal_le_genQuboOptVal (by norm_num : 0 < 4) witnessHermitianMat hz

/-- Witness applying `genQuboOptVal_eq_basicReformFlat`, `genQuboOptVal_four_eq_quboFlat`,
`isGreatest_hermitianQuadForm_basicReformFlat`, and `isGreatest_hermitianQuadForm_quboFlat_four`
to the concrete non-diagonal complex Hermitian matrix `witnessHermitianMat`. -/
theorem witnessHermitianMat_reformulations_eq_four :
    sSup ((fun x ↦ x ⬝ᵥ basicReformMatrixFlat 4 witnessHermitianMat *ᵥ x) ''
        basicReformFeasibleSetFlat 4 2) = 4 ∧
    sSup ((fun v ↦ (1 / 2 : ℝ) * (v ⬝ᵥ realBlockMatrixFlat witnessHermitianMat *ᵥ v)) ''
        binarySignSet (2 * 2)) = 4 ∧
    (basicReformMatrixFlat 4 witnessHermitianMat).IsSymm ∧
    (realBlockMatrixFlat witnessHermitianMat).IsSymm ∧
    IsGreatest (hermitianQuadForm witnessHermitianMat '' rootsOfUnityVecSet 4 2) (4 : ℂ) := by
  have h1 : sSup ((fun x ↦ x ⬝ᵥ basicReformMatrixFlat 4 witnessHermitianMat *ᵥ x) ''
      basicReformFeasibleSetFlat 4 2) = 4 := by
    rw [← genQuboOptVal_eq_basicReformFlat (by norm_num : 0 < 4) witnessHermitianMat]
    exact witnessHermitianMat_genQuboOptVal_four
  have h2 : sSup ((fun v ↦ (1 / 2 : ℝ) * (v ⬝ᵥ realBlockMatrixFlat witnessHermitianMat *ᵥ v)) ''
      binarySignSet (2 * 2)) = 4 := by
    rw [← genQuboOptVal_four_eq_quboFlat witnessHermitianMat]
    exact witnessHermitianMat_genQuboOptVal_four
  obtain ⟨hsym₁, hgr⟩ := isGreatest_hermitianQuadForm_basicReformFlat (by norm_num : 0 < 4)
    witnessHermitianMat_isHermitian
  obtain ⟨hsym₂, _⟩ := isGreatest_hermitianQuadForm_quboFlat_four witnessHermitianMat_isHermitian
  rw [h1] at hgr
  exact ⟨h1, h2, hsym₁, hsym₂, by simpa using hgr⟩

/-- Concrete $2 \times 2$ complex channel matrix `H = [[1, I], [0, 1]]` for a MIMO witness. -/
def witnessMimoH : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1
    | 0, 1 => Complex.I
    | 1, 0 => 0
    | _, _ => 1

/-- Concrete observation vector `r = (2, -I)` equal to `witnessMimoH *ᵥ (1, -I)` for a
zero-residual $m = 4$ MIMO witness. -/
def witnessMimoR : Fin 2 → ℂ :=
  Fin.cons 2 (Fin.cons (-Complex.I) finZeroElim)

/-- Intended-domain witness for the $m = 4$ MIMO reduction on `(d = 2, n = 2)`:
`mimoQuadMatrixFin witnessMimoH witnessMimoR` is Hermitian and both optimal values vanish. -/
theorem witnessMimo_reduction :
    (mimoQuadMatrixFin witnessMimoH witnessMimoR).IsHermitian ∧
    mimoOptVal 4 witnessMimoH witnessMimoR = 0 ∧
    genQuboOptVal 4 (mimoQuadMatrixFin witnessMimoH witnessMimoR) = 0 := by
  have hherm := mimoQuadMatrixFin_isHermitian witnessMimoH witnessMimoR
  have hopt : mimoOptVal 4 witnessMimoH witnessMimoR = 0 := by
    have hleast := isLeast_mimoOptVal (by norm_num : 0 < 4) witnessMimoH witnessMimoR
    apply le_antisymm
    · let x : Fin 2 → ℂ := Fin.cons 1 (Fin.cons (-Complex.I) finZeroElim)
      have hx : x ∈ rootsOfUnityVecSet 4 2 := fun i ↦ by
        fin_cases i <;> rw [rootsOfUnitySet_four] <;> simp [x]
      have hzero : mimoObjective witnessMimoH witnessMimoR x = 0 := by
        rw [mimoObjective_def, Fin.sum_univ_two]
        have h0 : (witnessMimoH *ᵥ x - witnessMimoR) 0 = 0 := by
          simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, witnessMimoH,
            witnessMimoR, Matrix.of_apply, Fin.val_zero, Fin.val_one, x, Fin.cons_zero,
            Fin.cons_one]
          ring_nf; simp
        have h1 : (witnessMimoH *ᵥ x - witnessMimoR) 1 = 0 := by
          simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, witnessMimoH,
            witnessMimoR, Matrix.of_apply, Fin.val_zero, Fin.val_one, x, Fin.cons_zero,
            Fin.cons_one]
          ring
        rw [h0, h1]; norm_num
      exact hzero ▸ hleast.2 ⟨x, hx, rfl⟩
    · obtain ⟨x, _, hxval⟩ := hleast.1
      rw [← hxval, mimoObjective_def]
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  refine ⟨hherm, hopt, ?_⟩
  rw [genQuboOptVal_mimoQuadMatrixFin_eq_neg_mimoOptVal (by norm_num : 0 < 4), hopt, neg_zero]

end Witnesses

end Papers.arxiv_2508_02006
