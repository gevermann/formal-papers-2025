module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Kružík, David Horák, "Accelerating
   MPGP-type Methods Through Preconditioning", arXiv:2507.00617,
   https://arxiv.org/abs/2507.00617v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00617.SpectralAnalysis
public import PaperLib.Analysis.MeanInequalities.MajorizationSchur.KantorovichPolyaGruss

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytical Sharpness of Approximate Preconditioning for the 1D Dirichlet Laplacian

Formalization of the odd-$n$ 1D Dirichlet Laplacian sharpness construction
(`arXiv:2507.00617`, Section 5, lines 857–882 and 972–1049) under standard Lean axioms:

1. **1D Dirichlet Laplacian**: `tridiagLaplacian n`, symmetry `isSymm_tridiagLaplacian`,
   sum-of-squares quadratic form `tridiagLaplacian_dotProduct_mulVec`, and positive definiteness
   `posDef_tridiagLaplacian`.
2. **Exact eigendecomposition and condition number**: discrete sine eigenvectors
   `laplacianEigVec n k`, eigenvalues `laplacianEigVal n k = 2 * (1 - cos ((k + 1) * π / (n + 1)))`,
   strict monotonicity `strictMono_laplacianEigVal`, exact spectrum `spectrum_tridiagLaplacian`,
   and Euclidean condition number `l2CondNumber_tridiagLaplacian`.
3. **Odd-$n$ alternating free/active block partition**: coordinate bijection `oddEvenEquiv m`
   for $n = 2m + 1$ ($m \ge 1$), positive-definite block matrix `tridiagLaplacianBlk m`,
   nontrivial kernel `ker_tridiagLaplacian_activeFree_nontrivial` of $A_{\mathcal{A}\mathcal{F}}$,
   and explicit Schur complement eigenvector `tridiagSchurEigVec m` satisfying
   $S x_{\mathcal{F}} = (1 - \cos(2\pi / (2m + 2))) x_{\mathcal{F}}$.
4. **Sharpness of the Kantorovich condition-number bound**: exact attainment
   `tridiagLaplacian_effectiveCondNumber_eq_sharp` and original-coordinate box-QP realization
   `tridiagLaplacian_blocks_sharpness` with
   $\kappa_{\mathrm{eff}}(M^{-1} A) = (\kappa(A) + 1)^2 / (4 \kappa(A))$.

## Main declarations

- `Papers.arxiv_2507_00617.tridiagLaplacian`,
  `Papers.arxiv_2507_00617.isSymm_tridiagLaplacian`,
  `Papers.arxiv_2507_00617.tridiagLaplacian_dotProduct_mulVec`,
  `Papers.arxiv_2507_00617.posDef_tridiagLaplacian`.
- `Papers.arxiv_2507_00617.laplacianEigVec`,
  `Papers.arxiv_2507_00617.laplacianEigVal`,
  `Papers.arxiv_2507_00617.tridiagLaplacian_mulVec_laplacianEigVec`,
  `Papers.arxiv_2507_00617.laplacianEigVec_ne_zero`,
  `Papers.arxiv_2507_00617.strictMono_laplacianEigVal`,
  `Papers.arxiv_2507_00617.l2CondNumber_tridiagLaplacian`.
- `Papers.arxiv_2507_00617.oddEvenEquiv`,
  `Papers.arxiv_2507_00617.tridiagLaplacianBlk`,
  `Papers.arxiv_2507_00617.posDef_tridiagLaplacian_blocks`,
  `Papers.arxiv_2507_00617.ker_tridiagLaplacian_activeFree_nontrivial`,
  `Papers.arxiv_2507_00617.tridiagSchurEigVec`,
  `Papers.arxiv_2507_00617.tridiagSchurEigVec_ne_zero`,
  `Papers.arxiv_2507_00617.faceSchurComplement_tridiagLaplacian_mulVec_eigVec`,
  `Papers.arxiv_2507_00617.tridiagLaplacian_effectiveCondNumber_eq_sharp`,
  `Papers.arxiv_2507_00617.tridiagLaplacian_blocks_sharpness`.
-/

public section

namespace Papers.arxiv_2507_00617

open Matrix Set
open scoped MatrixOrder

section TridiagLaplacian

/-- The $n \times n$ 1D Dirichlet Laplacian tridiagonal matrix with $2$ on the main diagonal,
$-1$ on the first super- and subdiagonals, and $0$ elsewhere (`arXiv:2507.00617`, Section 5). -/
@[expose] def tridiagLaplacian (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 2
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1
    else 0

theorem tridiagLaplacian_def (n : ℕ) :
    tridiagLaplacian n =
      Matrix.of fun i j ↦
        if i = j then 2
        else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1
        else 0 := rfl

@[simp, grind =]
theorem tridiagLaplacian_apply (n : ℕ) (i j : Fin n) :
    tridiagLaplacian n i j =
      if i = j then 2
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1
      else 0 := rfl

/-- The 1D Dirichlet Laplacian `tridiagLaplacian n` is symmetric. -/
theorem isSymm_tridiagLaplacian (n : ℕ) : (tridiagLaplacian n).IsSymm := by
  ext i j
  simp only [transpose_apply, tridiagLaplacian_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, or_comm]

private lemma dotProduct_self_pos {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) ?_
  intro h0
  apply hv
  ext i
  exact mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).mp h0.symm i
      (Finset.mem_univ i))

private lemma tridiagLaplacian_mulVec_apply (n : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    (tridiagLaplacian n *ᵥ x) i =
      2 * x i - (if 0 < i.1 then x ⟨i.1 - 1, by omega⟩ else 0) -
        (if h : i.1 + 1 < n then x ⟨i.1 + 1, h⟩ else 0) := by
  simp only [mulVec, dotProduct, tridiagLaplacian_apply]
  have hsplit : ∀ j : Fin n,
      (if i = j then (2 : ℝ)
        else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0) * x j =
        (if j = i then 2 * x j else 0) +
        (if j.1 + 1 = i.1 then -(x j) else 0) +
        (if i.1 + 1 = j.1 then -(x j) else 0) := by
    intro j
    by_cases h1 : i = j
    · subst h1; simp
    · have h1' : j ≠ i := Ne.symm h1
      by_cases h2 : j.1 + 1 = i.1
      · have h3 : ¬(i.1 + 1 = j.1) := by omega
        simp [h1, h1', h2, h3]
      · by_cases h3 : i.1 + 1 = j.1
        · simp [h1, h1', h2, h3]
        · simp [h1, h1', h2, h3]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hdiag : ∑ j : Fin n, (if j = i then 2 * x j else 0) = 2 * x i := by simp
  have hsub : ∑ j : Fin n, (if j.1 + 1 = i.1 then -(x j) else 0) =
      -(if 0 < i.1 then x ⟨i.1 - 1, by omega⟩ else 0) := by
    split_ifs with hi
    · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
      · have : i.1 - 1 + 1 = i.1 := by omega
        simp [this]
      · intro j _ hj
        have hne : j.1 + 1 ≠ i.1 := fun h ↦ hj (Fin.ext (by dsimp; omega))
        simp [hne]
      · simp
    · have : ∀ j : Fin n, j.1 + 1 ≠ i.1 := fun j ↦ by omega
      simp [this]
  have hsup : ∑ j : Fin n, (if i.1 + 1 = j.1 then -(x j) else 0) =
      -(if h : i.1 + 1 < n then x ⟨i.1 + 1, h⟩ else 0) := by
    split_ifs with hi
    · rw [Finset.sum_eq_single ⟨i.1 + 1, hi⟩]
      · simp
      · intro j _ hj
        have hne : i.1 + 1 ≠ j.1 := fun h ↦ hj (Fin.ext (by dsimp; omega))
        simp [hne]
      · simp
    · have : ∀ j : Fin n, i.1 + 1 ≠ j.1 := fun j ↦ by omega
      simp [this]
  rw [hdiag, hsub, hsup]
  ring

/-- Sum-of-squares quadratic form identity for `tridiagLaplacian n` (`n ≥ 1`):
$x^T A x = x_0^2 + \sum_{i=0}^{n-2} (x_i - x_{i+1})^2 + x_{n-1}^2$. -/
theorem tridiagLaplacian_dotProduct_mulVec {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    x ⬝ᵥ (tridiagLaplacian n *ᵥ x) =
      x ⟨0, hn⟩ ^ 2 +
        (∑ i : Fin (n - 1), (x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩) ^ 2) +
        x ⟨n - 1, by omega⟩ ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp_rw [dotProduct, tridiagLaplacian_mulVec_apply, mul_sub, Finset.sum_sub_distrib]
  have h1 : (∑ i : Fin (m + 1), x i * (2 * x i)) = 2 * ∑ i : Fin (m + 1), x i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : (∑ i : Fin (m + 1), x i * (if 0 < i.1 then x ⟨i.1 - 1, by omega⟩ else 0)) =
      ∑ i : Fin m, x ⟨i.1 + 1, by omega⟩ * x ⟨i.1, by omega⟩ := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsucc : (i.succ : Fin (m + 1)) = ⟨i.1 + 1, by omega⟩ := rfl
    rw [hsucc]
    simp
  have h3 : (∑ i : Fin (m + 1), x i * (if h : i.1 + 1 < m + 1 then x ⟨i.1 + 1, h⟩ else 0)) =
      ∑ i : Fin m, x ⟨i.1, by omega⟩ * x ⟨i.1 + 1, by omega⟩ := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcast : (i.castSucc : Fin (m + 1)) = ⟨i.1, by omega⟩ := rfl
    rw [hcast]
    simp [Nat.add_lt_add_right i.2 1]
  have hsum_cast : (∑ i : Fin m, x ⟨i.1, by omega⟩ ^ 2) + x ⟨m, by omega⟩ ^ 2 =
      ∑ i : Fin (m + 1), x i ^ 2 := by
    rw [Fin.sum_univ_castSucc]; rfl
  have hsum_succ : x ⟨0, Nat.succ_pos m⟩ ^ 2 + (∑ i : Fin m, x ⟨i.1 + 1, by omega⟩ ^ 2) =
      ∑ i : Fin (m + 1), x i ^ 2 := by
    rw [Fin.sum_univ_succ]; rfl
  have hsq_sum : (∑ i : Fin m, (x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩) ^ 2) =
      (∑ i : Fin m, x ⟨i.1, by omega⟩ ^ 2) + (∑ i : Fin m, x ⟨i.1 + 1, by omega⟩ ^ 2) -
        2 * ∑ i : Fin m, x ⟨i.1, by omega⟩ * x ⟨i.1 + 1, by omega⟩ := by
    have hexp : ∀ i : Fin m, (x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩) ^ 2 =
        x ⟨i.1, by omega⟩ ^ 2 + x ⟨i.1 + 1, by omega⟩ ^ 2 -
          2 * (x ⟨i.1, by omega⟩ * x ⟨i.1 + 1, by omega⟩) := fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h23 : (∑ i : Fin m, x ⟨i.1 + 1, by omega⟩ * x ⟨i.1, by omega⟩) =
      ∑ i : Fin m, x ⟨i.1, by omega⟩ * x ⟨i.1 + 1, by omega⟩ :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  simp only [Nat.succ_sub_one]
  have h0_eq : (⟨0, hn⟩ : Fin (m + 1)) = ⟨0, Nat.succ_pos m⟩ := rfl
  rw [h1, h2, h3, h23, h0_eq, hsq_sum]
  linarith [hsum_cast, hsum_succ]

/-- The 1D Dirichlet Laplacian `tridiagLaplacian n` is positive definite for `n ≥ 1`. -/
theorem posDef_tridiagLaplacian {n : ℕ} (hn : 1 ≤ n) : (tridiagLaplacian n).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨isSymm_tridiagLaplacian n, fun x hx ↦ ?_⟩
  simp only [star_trivial]
  rw [tridiagLaplacian_dotProduct_mulVec hn x]
  have h0_nn : 0 ≤ x ⟨0, hn⟩ ^ 2 := sq_nonneg _
  have hlast_nn : 0 ≤ x ⟨n - 1, by omega⟩ ^ 2 := sq_nonneg _
  have hmid_nn : 0 ≤ ∑ i : Fin (n - 1), (x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hpos_or_zero :
      0 < x ⟨0, hn⟩ ^ 2 +
          (∑ i : Fin (n - 1), (x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩) ^ 2) +
          x ⟨n - 1, by omega⟩ ^ 2 ∨
        x ⟨0, hn⟩ ^ 2 +
          (∑ i : Fin (n - 1), (x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩) ^ 2) +
          x ⟨n - 1, by omega⟩ ^ 2 = 0 :=
    (lt_or_eq_of_le (add_nonneg (add_nonneg h0_nn hmid_nn) hlast_nn)).imp_right Eq.symm
  rcases hpos_or_zero with hpos | hzero
  · exact hpos
  · exfalso
    have hx0 : x ⟨0, hn⟩ = 0 := sq_eq_zero_iff.mp (by linarith)
    have hmid0 : ∑ i : Fin (n - 1), (x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩) ^ 2 = 0 := by
      linarith
    have hdiff0 : ∀ i : Fin (n - 1), x ⟨i.1, by omega⟩ = x ⟨i.1 + 1, by omega⟩ := fun i ↦
      sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hmid0 i
          (Finset.mem_univ i)))
    have hx_all : ∀ k : ℕ, (hk : k < n) → x ⟨k, hk⟩ = 0 := by
      intro k
      induction k with
      | zero => intro _; exact hx0
      | succ k ih => intro hk; rw [← hdiff0 ⟨k, by omega⟩]; exact ih (by omega)
    exact hx (funext fun i ↦ hx_all i.1 i.2)

end TridiagLaplacian

section LaplacianSpectrum

/-- The $k$-th discrete sine eigenvector of `tridiagLaplacian n`:
$v_k(j) = \sin\left(\frac{(j + 1)(k + 1)\pi}{n + 1}\right)$. -/
@[expose] noncomputable def laplacianEigVec (n : ℕ) (k j : Fin n) : ℝ :=
  Real.sin (((j.1 + 1 : ℝ) * (k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ))

theorem laplacianEigVec_def (n : ℕ) (k j : Fin n) :
    laplacianEigVec n k j =
      Real.sin (((j.1 + 1 : ℝ) * (k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) := rfl

@[simp, grind =]
theorem laplacianEigVec_apply (n : ℕ) (k j : Fin n) :
    laplacianEigVec n k j =
      Real.sin (((j.1 + 1 : ℝ) * (k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) := rfl

/-- The $k$-th eigenvalue of `tridiagLaplacian n`:
$\lambda_k = 2 \left(1 - \cos\left(\frac{(k + 1)\pi}{n + 1}\right)\right)$. -/
@[expose] noncomputable def laplacianEigVal (n : ℕ) (k : Fin n) : ℝ :=
  2 * (1 - Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)))

theorem laplacianEigVal_def (n : ℕ) (k : Fin n) :
    laplacianEigVal n k =
      2 * (1 - Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ))) := rfl

@[simp, grind =]
theorem laplacianEigVal_apply (n : ℕ) (k : Fin n) :
    laplacianEigVal n k =
      2 * (1 - Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ))) := rfl

/-- `laplacianEigVec n k` is an eigenvector of `tridiagLaplacian n` with eigenvalue
`laplacianEigVal n k` (`arXiv:2507.00617`, Section 5). -/
theorem tridiagLaplacian_mulVec_laplacianEigVec (n : ℕ) (k : Fin n) :
    tridiagLaplacian n *ᵥ laplacianEigVec n k = laplacianEigVal n k • laplacianEigVec n k := by
  have hn_pos : (0 : ℝ) < n + 1 := by positivity
  let θ : ℝ := ((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)
  let f : ℤ → ℝ := fun r ↦ Real.sin ((r : ℝ) * θ)
  have hf0 : f 0 = 0 := by simp [f]
  have hf_end : f (n + 1 : ℤ) = 0 := by
    simp only [f, Int.cast_add, Int.cast_natCast, Int.cast_one, θ]
    have harg : ((n : ℝ) + 1) * (((k.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) =
        ((k.1 + 1 : ℕ) : ℝ) * Real.pi := by
      push_cast; field_simp
    rw [harg]
    exact Real.sin_nat_mul_pi (k.1 + 1)
  have htrig : ∀ r : ℤ, 2 * f r - f (r - 1) - f (r + 1) = 2 * (1 - Real.cos θ) * f r := by
    intro r
    have hm : ((r - 1 : ℤ) : ℝ) * θ = (r : ℝ) * θ - θ := by push_cast; ring
    have hp : ((r + 1 : ℤ) : ℝ) * θ = (r : ℝ) * θ + θ := by push_cast; ring
    simp only [f, hm, hp, Real.sin_sub, Real.sin_add]
    ring
  ext i
  rw [tridiagLaplacian_mulVec_apply]
  have hv : ∀ j : Fin n, laplacianEigVec n k j = f (j.1 + 1 : ℤ) := fun j ↦ by
    simp only [laplacianEigVec_apply, f, θ]; push_cast; ring_nf
  simp only [hv, Pi.smul_apply, smul_eq_mul, laplacianEigVal_apply]
  have hprev : (if 0 < i.1 then f (((i.1 - 1 : ℕ) : ℤ) + 1) else 0) = f (i.1 : ℤ) := by
    split_ifs with hi
    · have : ((i.1 - 1 : ℕ) : ℤ) + 1 = (i.1 : ℤ) := by omega
      rw [this]
    · have : (i.1 : ℤ) = 0 := by omega
      rw [this, hf0]
  have hnext : (if _h : i.1 + 1 < n then f (((i.1 + 1 : ℕ) : ℤ) + 1) else 0) =
      f ((i.1 : ℤ) + 2) := by
    split_ifs with hi
    · have : ((i.1 + 1 : ℕ) : ℤ) + 1 = (i.1 : ℤ) + 2 := by omega
      rw [this]
    · have : (i.1 : ℤ) + 2 = (n + 1 : ℤ) := by omega
      rw [this, hf_end]
  rw [hprev, hnext]
  have hr := htrig (i.1 + 1 : ℤ)
  have hm1 : (i.1 + 1 : ℤ) - 1 = (i.1 : ℤ) := by ring
  have hp1 : (i.1 + 1 : ℤ) + 1 = (i.1 : ℤ) + 2 := by ring
  rw [hm1, hp1] at hr
  exact hr.trans (by ring)

/-- The first coordinate of `laplacianEigVec n k` is strictly positive. -/
theorem laplacianEigVec_zero_pos (n : ℕ) (k : Fin n) :
    0 < laplacianEigVec n k ⟨0, k.pos⟩ := by
  have h0 : (⟨0, k.pos⟩ : Fin n).1 = 0 := rfl
  rw [laplacianEigVec_apply, h0, Nat.cast_zero, zero_add, one_mul]
  refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
  · positivity
  · have hlt : (k.1 + 1 : ℝ) < n + 1 := by exact_mod_cast Nat.succ_lt_succ k.2
    have hn : (0 : ℝ) < n + 1 := by positivity
    rw [div_lt_iff₀ hn]
    nlinarith [Real.pi_pos]

/-- Every discrete sine eigenvector `laplacianEigVec n k` is nonzero. -/
theorem laplacianEigVec_ne_zero (n : ℕ) (k : Fin n) :
    laplacianEigVec n k ≠ 0 := by
  intro h0
  have hp := laplacianEigVec_zero_pos n k
  rw [congrFun h0 ⟨0, k.pos⟩] at hp
  exact lt_irrefl 0 hp

/-- The Laplacian eigenvalues `laplacianEigVal n` are strictly increasing in `k`. -/
theorem strictMono_laplacianEigVal (n : ℕ) : StrictMono (laplacianEigVal n) := by
  intro k₁ k₂ hk
  simp only [laplacianEigVal_apply]
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h1_mem : ((k₁.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hn]
    have hle : (k₁.1 + 1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ k₁.2.le
    nlinarith [Real.pi_pos]
  have h2_mem : ((k₂.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hn]
    have hle : (k₂.1 + 1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ k₂.2.le
    nlinarith [Real.pi_pos]
  have hlt : ((k₁.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ) <
      ((k₂.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ) := by
    gcongr
    exact_mod_cast hk
  have hcos : Real.cos (((k₂.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) <
      Real.cos (((k₁.1 + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) :=
    Real.strictAntiOn_cos h1_mem h2_mem hlt
  linarith

private lemma mem_spectrum_of_mulVec_eq_smul {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {μ : ℝ} {v : Fin m → ℝ} (hv : v ≠ 0) (hmul : A *ᵥ v = μ • v) :
    μ ∈ spectrum ℝ A := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det]
  have hdet : (algebraMap ℝ (Matrix (Fin m) (Fin m) ℝ) μ - A).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, ?_⟩
    rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
      Matrix.one_mulVec, hmul, sub_self]
  rw [hdet]
  exact not_isUnit_zero

private lemma dotProduct_laplacianEigVec_eq_zero {n : ℕ} {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂) :
    laplacianEigVec n k₁ ⬝ᵥ laplacianEigVec n k₂ = 0 := by
  have h1 := tridiagLaplacian_mulVec_laplacianEigVec n k₁
  have h2 := tridiagLaplacian_mulVec_laplacianEigVec n k₂
  have hsymm := isSymm_tridiagLaplacian n
  have hdot : (tridiagLaplacian n *ᵥ laplacianEigVec n k₁) ⬝ᵥ laplacianEigVec n k₂ =
      laplacianEigVec n k₁ ⬝ᵥ (tridiagLaplacian n *ᵥ laplacianEigVec n k₂) := by
    rw [dotProduct_comm _ (laplacianEigVec n k₂), dotProduct_mulVec, ← mulVec_transpose,
      hsymm.eq, dotProduct_comm]
  rw [h1, h2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hdot
  have hval_ne : laplacianEigVal n k₁ ≠ laplacianEigVal n k₂ :=
    (strictMono_laplacianEigVal n).injective.ne hne
  by_contra h0
  exact hval_ne (mul_right_cancel₀ h0 hdot)

/-- The spectrum of `tridiagLaplacian n` is exactly `{laplacianEigVal n k | k : Fin n}`. -/
theorem spectrum_tridiagLaplacian (n : ℕ) :
    spectrum ℝ (tridiagLaplacian n) = Set.range (laplacianEigVal n) := by
  ext μ
  constructor
  · intro hμ
    by_cases hn : n = 0
    · subst hn
      exfalso
      have hunit : IsUnit (algebraMap ℝ (Matrix (Fin 0) (Fin 0) ℝ) μ - tridiagLaplacian 0) := by
        rw [Matrix.isUnit_iff_isUnit_det]
        simp
      exact (spectrum.mem_iff.mp hμ) hunit
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hA := posDef_tridiagLaplacian hn1
      have hspec := hA.isHermitian.spectrum_real_eq_range_eigenvalues
      rw [hspec] at hμ
      obtain ⟨j, rfl⟩ := hμ
      let w : Fin n → ℝ := (hA.isHermitian.eigenvectorBasis j).ofLp
      have hw0 : w ≠ 0 := fun h0 ↦
        hA.isHermitian.eigenvectorBasis.orthonormal.ne_zero j (by ext i; exact congrFun h0 i)
      have hw_eig : tridiagLaplacian n *ᵥ w = hA.isHermitian.eigenvalues j • w :=
        hA.isHermitian.mulVec_eigenvectorBasis j
      by_contra hnotin
      have horth_w : ∀ k : Fin n, laplacianEigVec n k ⬝ᵥ w = 0 := by
        intro k
        have hne : laplacianEigVal n k ≠ hA.isHermitian.eigenvalues j := by
          intro heq
          exact hnotin ⟨k, heq⟩
        have hdot : (tridiagLaplacian n *ᵥ laplacianEigVec n k) ⬝ᵥ w =
            laplacianEigVec n k ⬝ᵥ (tridiagLaplacian n *ᵥ w) := by
          rw [dotProduct_comm _ w, dotProduct_mulVec, ← mulVec_transpose,
            (isSymm_tridiagLaplacian n).eq, dotProduct_comm]
        rw [tridiagLaplacian_mulVec_laplacianEigVec, hw_eig, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, smul_eq_mul] at hdot
        by_contra h0
        exact hne (mul_right_cancel₀ h0 hdot)
      have hli : LinearIndependent ℝ (laplacianEigVec n) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc k₀
        have hdot0 : (∑ k : Fin n, c k • laplacianEigVec n k) ⬝ᵥ laplacianEigVec n k₀ = 0 := by
          rw [hc, zero_dotProduct]
        rw [sum_dotProduct] at hdot0
        have hsingle : (∑ k : Fin n, (c k • laplacianEigVec n k) ⬝ᵥ laplacianEigVec n k₀) =
            c k₀ * (laplacianEigVec n k₀ ⬝ᵥ laplacianEigVec n k₀) := by
          rw [Finset.sum_eq_single k₀]
          · rw [smul_dotProduct, smul_eq_mul]
          · intro k _ hk
            rw [smul_dotProduct, smul_eq_mul, dotProduct_laplacianEigVec_eq_zero hk, mul_zero]
          · simp
        rw [hsingle] at hdot0
        have hv_sq_ne : laplacianEigVec n k₀ ⬝ᵥ laplacianEigVec n k₀ ≠ 0 :=
          (dotProduct_self_pos (laplacianEigVec_ne_zero n k₀)).ne'
        exact (mul_eq_zero.mp hdot0).resolve_right hv_sq_ne
      have _ : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
      have hspan : Submodule.span ℝ (Set.range (laplacianEigVec n)) = ⊤ :=
        hli.span_eq_top_of_card_eq_finrank (by rw [Module.finrank_pi, Fintype.card_fin])
      have hw_mem : w ∈ Submodule.span ℝ (Set.range (laplacianEigVec n)) := by
        rw [hspan]; trivial
      have hww : w ⬝ᵥ w = 0 := by
        refine Submodule.span_induction (p := fun u _ ↦ u ⬝ᵥ w = 0) ?_ ?_ ?_ ?_ hw_mem
        · rintro _ ⟨k, rfl⟩
          exact horth_w k
        · exact zero_dotProduct w
        · intro u v _ _ hu hv
          rw [add_dotProduct, hu, hv, add_zero]
        · intro a u _ hu
          rw [smul_dotProduct, hu, smul_eq_mul, mul_zero]
      exact hw0 <| funext fun i ↦
        mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).mp
          hww i (Finset.mem_univ i))
  · rintro ⟨k, rfl⟩
    exact mem_spectrum_of_mulVec_eq_smul (laplacianEigVec_ne_zero n k)
      (tridiagLaplacian_mulVec_laplacianEigVec n k)

/-- Minimal eigenvalue of `tridiagLaplacian n` for `n ≥ 1`. -/
theorem isLeast_spectrum_tridiagLaplacian {n : ℕ} (hn : 1 ≤ n) :
    IsLeast (spectrum ℝ (tridiagLaplacian n)) (laplacianEigVal n ⟨0, hn⟩) := by
  rw [spectrum_tridiagLaplacian]
  refine ⟨⟨⟨0, hn⟩, rfl⟩, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact (strictMono_laplacianEigVal n).monotone (Fin.le_def.mpr (Nat.zero_le k.1))

/-- Maximal eigenvalue of `tridiagLaplacian n` for `n ≥ 1`. -/
theorem isGreatest_spectrum_tridiagLaplacian {n : ℕ} (hn : 1 ≤ n) :
    IsGreatest (spectrum ℝ (tridiagLaplacian n)) (laplacianEigVal n ⟨n - 1, by omega⟩) := by
  rw [spectrum_tridiagLaplacian]
  refine ⟨⟨⟨n - 1, by omega⟩, rfl⟩, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact (strictMono_laplacianEigVal n).monotone (Fin.le_def.mpr (by dsimp; omega))

/-- Exact Euclidean condition number of the $n \times n$ 1D Dirichlet Laplacian for `n ≥ 1`:
$\kappa(A) = \frac{1 + \cos(\pi / (n + 1))}{1 - \cos(\pi / (n + 1))}$
(`arXiv:2507.00617`, Section 5). -/
theorem l2CondNumber_tridiagLaplacian {n : ℕ} (hn : 1 ≤ n) :
    (tridiagLaplacian n).l2CondNumber =
      (1 + Real.cos (Real.pi / (n + 1 : ℝ))) / (1 - Real.cos (Real.pi / (n + 1 : ℝ))) := by
  have hA := posDef_tridiagLaplacian hn
  rw [hA.l2CondNumber_eq_div_of_isLeast_isGreatest
    (isLeast_spectrum_tridiagLaplacian hn) (isGreatest_spectrum_tridiagLaplacian hn)]
  have hmin : laplacianEigVal n ⟨0, hn⟩ =
      2 * (1 - Real.cos (Real.pi / (n + 1 : ℝ))) := by
    simp [laplacianEigVal_apply]
  have hmax : laplacianEigVal n ⟨n - 1, by omega⟩ =
      2 * (1 + Real.cos (Real.pi / (n + 1 : ℝ))) := by
    simp only [laplacianEigVal_apply]
    have hsub : (((n - 1 : ℕ) + 1 : ℝ) * Real.pi) / (n + 1 : ℝ) =
        Real.pi - Real.pi / (n + 1 : ℝ) := by
      have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hn
      rw [hn1]
      have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [hsub, Real.cos_pi_sub]
    ring
  rw [hmin, hmax]
  have hcos_lt : Real.cos (Real.pi / (n + 1 : ℝ)) < 1 := by
    have hpi_le : Real.pi / (n + 1 : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ (by positivity)]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [Real.pi_pos]
    have hpos : 0 < Real.pi / (n + 1 : ℝ) := div_pos Real.pi_pos (by positivity)
    simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hpos.le, hpi_le⟩ hpos
  have hden_ne : 1 - Real.cos (Real.pi / (n + 1 : ℝ)) ≠ 0 := sub_ne_zero.mpr hcos_lt.ne'
  field_simp

end LaplacianSpectrum

section OddEvenBlocks

/-- Bijection between `Fin (m + 1) ⊕ Fin m` and `Fin (2 * m + 1)` sending `Sum.inl l` to the
even 0-based index `2 * l` (1-based odd free indices) and `Sum.inr l` to `2 * l + 1`
(1-based even active indices) (`arXiv:2507.00617`, Section 5). -/
@[expose] def oddEvenEquiv (m : ℕ) : Fin (m + 1) ⊕ Fin m ≃ Fin (2 * m + 1) where
  toFun := Sum.elim (fun l ↦ ⟨2 * l.1, by omega⟩) (fun l ↦ ⟨2 * l.1 + 1, by omega⟩)
  invFun i :=
    if _h : i.1 % 2 = 0 then Sum.inl ⟨i.1 / 2, by omega⟩
    else Sum.inr ⟨i.1 / 2, by omega⟩
  left_inv := by
    rintro (l | l) <;> dsimp only <;> split_ifs with h
    · exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · exfalso; dsimp at h; omega
    · exfalso; dsimp at h; omega
    · exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
  right_inv i := by
    dsimp only
    split_ifs with h <;> exact Fin.ext (by dsimp; omega)

@[simp, grind =]
theorem oddEvenEquiv_inl (m : ℕ) (l : Fin (m + 1)) :
    oddEvenEquiv m (Sum.inl l) = ⟨2 * l.1, by omega⟩ := rfl

@[simp, grind =]
theorem oddEvenEquiv_inr (m : ℕ) (l : Fin m) :
    oddEvenEquiv m (Sum.inr l) = ⟨2 * l.1 + 1, by omega⟩ := rfl

/-- The `(2 * m + 1) × (2 * m + 1)` 1D Dirichlet Laplacian reordered into `(m + 1) + m`
free/active blocks via `oddEvenEquiv m`. -/
@[expose] def tridiagLaplacianBlk (m : ℕ) :
    Matrix (Fin (m + 1) ⊕ Fin m) (Fin (m + 1) ⊕ Fin m) ℝ :=
  (tridiagLaplacian (2 * m + 1)).submatrix (oddEvenEquiv m) (oddEvenEquiv m)

theorem tridiagLaplacianBlk_def (m : ℕ) :
    tridiagLaplacianBlk m =
      (tridiagLaplacian (2 * m + 1)).submatrix (oddEvenEquiv m) (oddEvenEquiv m) := rfl

/-- Positive definiteness of the `2 × 2` block partition of `tridiagLaplacian (2 * m + 1)`
under `oddEvenEquiv m`. -/
theorem posDef_tridiagLaplacian_blocks (m : ℕ) :
    (fromBlocks (tridiagLaplacianBlk m).toBlocks₁₁ (tridiagLaplacianBlk m).toBlocks₁₂
      (tridiagLaplacianBlk m).toBlocks₂₁ (tridiagLaplacianBlk m).toBlocks₂₂).PosDef := by
  have heq : fromBlocks (tridiagLaplacianBlk m).toBlocks₁₁ (tridiagLaplacianBlk m).toBlocks₁₂
      (tridiagLaplacianBlk m).toBlocks₂₁ (tridiagLaplacianBlk m).toBlocks₂₂ =
      tridiagLaplacianBlk m := by
    ext (i | i) (j | j) <;> rfl
  rw [heq, tridiagLaplacianBlk_def]
  exact (posDef_tridiagLaplacian (n := 2 * m + 1) (by omega)).submatrix
    (oddEvenEquiv m).injective

private lemma tridiagLaplacianBlk_toBlocks₁₁_eq (m : ℕ) :
    (tridiagLaplacianBlk m).toBlocks₁₁ = (2 : ℝ) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := by
  ext i j
  dsimp only [toBlocks₁₁, tridiagLaplacianBlk_def, submatrix_apply, oddEvenEquiv_inl,
    Matrix.of_apply]
  rw [tridiagLaplacian_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp
  · have hne : (⟨2 * i.1, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨2 * j.1, by omega⟩ := by
      intro h; apply hij; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    have hpar : ¬(2 * i.1 + 1 = 2 * j.1 ∨ 2 * j.1 + 1 = 2 * i.1) := by omega
    simp [hij, hne, hpar]

private lemma tridiagLaplacianBlk_toBlocks₂₂_eq (m : ℕ) :
    (tridiagLaplacianBlk m).toBlocks₂₂ = (2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  ext i j
  dsimp only [toBlocks₂₂, tridiagLaplacianBlk_def, submatrix_apply, oddEvenEquiv_inr,
    Matrix.of_apply]
  rw [tridiagLaplacian_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp
  · have hne : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨2 * j.1 + 1, by omega⟩ := by
      intro h; apply hij; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    have hpar : ¬((2 * i.1 + 1) + 1 = 2 * j.1 + 1 ∨ (2 * j.1 + 1) + 1 = 2 * i.1 + 1) := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), ite_eq_right_iff.mpr (fun h ↦ absurd h hpar)]
    simp [hij]

private lemma tridiagLaplacianBlk_toBlocks₂₂_inv_eq (m : ℕ) :
    (tridiagLaplacianBlk m).toBlocks₂₂⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  rw [tridiagLaplacianBlk_toBlocks₂₂_eq]
  refine Matrix.inv_eq_right_inv ?_
  simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul]
  norm_num

private lemma tridiagLaplacianBlk_toBlocks₁₂_apply (m : ℕ) (i : Fin (m + 1)) (j : Fin m) :
    (tridiagLaplacianBlk m).toBlocks₁₂ i j =
      if i.1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0 := by
  have hne : (⟨2 * i.1, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨2 * j.1 + 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hiff : (2 * i.1 + 1 = 2 * j.1 + 1 ∨ (2 * j.1 + 1) + 1 = 2 * i.1) ↔
      (i.1 = j.1 ∨ j.1 + 1 = i.1) := by omega
  dsimp only [toBlocks₁₂, tridiagLaplacianBlk_def, submatrix_apply, oddEvenEquiv_inl,
    oddEvenEquiv_inr, Matrix.of_apply]
  rw [tridiagLaplacian_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
  simp only [hiff]

private lemma tridiagLaplacianBlk_toBlocks₂₁_apply (m : ℕ) (i : Fin m) (j : Fin (m + 1)) :
    (tridiagLaplacianBlk m).toBlocks₂₁ i j =
      if j.1 = i.1 ∨ i.1 + 1 = j.1 then -1 else 0 := by
  have hne : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨2 * j.1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hiff : ((2 * i.1 + 1) + 1 = 2 * j.1 ∨ 2 * j.1 + 1 = 2 * i.1 + 1) ↔
      (j.1 = i.1 ∨ i.1 + 1 = j.1) := by omega
  dsimp only [toBlocks₂₁, tridiagLaplacianBlk_def, submatrix_apply, oddEvenEquiv_inr,
    oddEvenEquiv_inl, Matrix.of_apply]
  rw [tridiagLaplacian_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
  simp only [hiff]

/-- The alternating vector $v_0(l) = (-1)^l$ is nonzero and lies in the kernel of the active–free
coupling block `A_AF = (tridiagLaplacianBlk m).toBlocks₂₁` (`arXiv:2507.00617`, Section 5,
`main.tex:1048`). -/
theorem ker_tridiagLaplacian_activeFree_nontrivial (m : ℕ) :
    ∃ v₀ : Fin (m + 1) → ℝ,
      v₀ = (fun l ↦ (-1 : ℝ) ^ l.1) ∧ v₀ ≠ 0 ∧ (tridiagLaplacianBlk m).toBlocks₂₁ *ᵥ v₀ = 0 := by
  refine ⟨fun l ↦ (-1 : ℝ) ^ l.1, rfl, ?_, ?_⟩
  · intro h0
    have h := congrFun h0 0
    simp at h
  · ext i
    simp only [mulVec, dotProduct, Pi.zero_apply]
    simp_rw [tridiagLaplacianBlk_toBlocks₂₁_apply]
    have hne : i.castSucc ≠ i.succ := by
      intro h; have := congrArg Fin.val h; simp at this
    rw [Finset.sum_eq_add i.castSucc i.succ hne _ (by simp) (by simp)]
    · simp only [Fin.val_castSucc, Fin.val_succ, true_or, or_true, ↓reduceIte, pow_succ]
      ring
    · intro j _ ⟨hj1, hj2⟩
      have hnot : ¬(j.1 = i.1 ∨ i.1 + 1 = j.1) := by
        rintro (h | h)
        · apply hj1; ext; exact h
        · apply hj2; ext; exact h.symm
      simp [hnot]

/-- Because `A_AF` has nontrivial kernel, `effectiveCondNumber (posDef_tridiagLaplacian_blocks m)`
equals the largest eigenvalue `λ_m` of $S^{-1} A_{\mathcal{F}\mathcal{F}}$. -/
theorem effectiveCondNumber_tridiagLaplacian_blocks_eq_max_eig (m : ℕ) :
    effectiveCondNumber (posDef_tridiagLaplacian_blocks m) =
      approxPrecondEigenvaluesInc (posDef_tridiagLaplacian_blocks m) ⟨m, by simp⟩ := by
  obtain ⟨v₀, _, hv₀0, hv₀_ker⟩ := ker_tridiagLaplacian_activeFree_nontrivial m
  have h := effectiveCondNumber_eq_max_eigenvalue_of_ker_nontrivial
    (posDef_tridiagLaplacian_blocks m) ⟨v₀, hv₀0, hv₀_ker⟩
  rw [h]
  congr 1
  ext
  simp

end OddEvenBlocks

section SchurEigenvectorAndSharpness

/-- Explicit Schur complement eigenvector $x_{\mathcal{F}} \in \mathbb{R}^{m + 1}$ with
$(x_{\mathcal{F}})_l = 2 \sin\left(\frac{(2l + 1)\pi}{2m + 2}\right)$
(`arXiv:2507.00617`, Section 5, `main.tex:1009`). -/
@[expose] noncomputable def tridiagSchurEigVec (m : ℕ) (l : Fin (m + 1)) : ℝ :=
  2 * Real.sin (((2 * l.1 + 1 : ℝ) * Real.pi) / (2 * m + 2 : ℝ))

theorem tridiagSchurEigVec_def (m : ℕ) (l : Fin (m + 1)) :
    tridiagSchurEigVec m l =
      2 * Real.sin (((2 * l.1 + 1 : ℝ) * Real.pi) / (2 * m + 2 : ℝ)) := rfl

@[simp, grind =]
theorem tridiagSchurEigVec_apply (m : ℕ) (l : Fin (m + 1)) :
    tridiagSchurEigVec m l =
      2 * Real.sin (((2 * l.1 + 1 : ℝ) * Real.pi) / (2 * m + 2 : ℝ)) := rfl

/-- `tridiagSchurEigVec m` is nonzero (its `0`-th coordinate is positive). -/
theorem tridiagSchurEigVec_ne_zero (m : ℕ) : tridiagSchurEigVec m ≠ 0 := by
  intro h0
  have hz := congrFun h0 0
  simp only [tridiagSchurEigVec_apply, Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_add,
    one_mul, Pi.zero_apply] at hz
  have hsin : 0 < Real.sin (Real.pi / (2 * m + 2 : ℝ)) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  linarith

private lemma tridiagLaplacianBlk_toBlocks₂₁_mulVec (m : ℕ) (v : Fin (m + 1) → ℝ) (i : Fin m) :
    ((tridiagLaplacianBlk m).toBlocks₂₁ *ᵥ v) i = -(v i.castSucc + v i.succ) := by
  simp only [mulVec, dotProduct]
  simp_rw [tridiagLaplacianBlk_toBlocks₂₁_apply]
  have hne : i.castSucc ≠ i.succ := by
    intro h; have := congrArg Fin.val h; simp at this
  rw [Finset.sum_eq_add i.castSucc i.succ hne _ (by simp) (by simp)]
  · simp only [Fin.val_castSucc, Fin.val_succ, true_or, or_true, ↓reduceIte]
    ring
  · intro j _ ⟨hj1, hj2⟩
    have hnot : ¬(j.1 = i.1 ∨ i.1 + 1 = j.1) := by
      rintro (h | h)
      · apply hj1; ext; exact h
      · apply hj2; ext; exact h.symm
    simp [hnot]

private lemma tridiagLaplacianBlk_toBlocks₁₂_mulVec {m : ℕ} (_hm : 1 ≤ m) (y : Fin m → ℝ)
    (l : Fin (m + 1)) :
    ((tridiagLaplacianBlk m).toBlocks₁₂ *ᵥ y) l =
      -(if h : l.1 < m then y ⟨l.1, h⟩ else 0) -
        (if h : 0 < l.1 then y ⟨l.1 - 1, by omega⟩ else 0) := by
  simp only [mulVec, dotProduct]
  simp_rw [tridiagLaplacianBlk_toBlocks₁₂_apply]
  have hsplit : ∀ j : Fin m,
      (if l.1 = j.1 ∨ j.1 + 1 = l.1 then (-1 : ℝ) else 0) * y j =
        (if j.1 = l.1 then -(y j) else 0) + (if j.1 + 1 = l.1 then -(y j) else 0) := by
    intro j
    by_cases h1 : j.1 = l.1 <;> by_cases h2 : j.1 + 1 = l.1
    · exfalso; omega
    · have h : l.1 = j.1 ∨ j.1 + 1 = l.1 := Or.inl h1.symm
      rw [ite_eq_left_iff.mpr (fun hc ↦ absurd h hc),
        ite_eq_left_iff.mpr (fun hc ↦ absurd h1 hc),
        ite_eq_right_iff.mpr (fun hc ↦ absurd hc h2)]
      ring
    · have h : l.1 = j.1 ∨ j.1 + 1 = l.1 := Or.inr h2
      rw [ite_eq_left_iff.mpr (fun hc ↦ absurd h hc),
        ite_eq_right_iff.mpr (fun hc ↦ absurd hc h1),
        ite_eq_left_iff.mpr (fun hc ↦ absurd h2 hc)]
      ring
    · have h : ¬(l.1 = j.1 ∨ j.1 + 1 = l.1) := fun h' ↦ h'.elim (fun e ↦ h1 e.symm) h2
      rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc h),
        ite_eq_right_iff.mpr (fun hc ↦ absurd hc h1),
        ite_eq_right_iff.mpr (fun hc ↦ absurd hc h2)]
      ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hs1 : ∑ j : Fin m, (if j.1 = l.1 then -(y j) else 0) =
      -(if h : l.1 < m then y ⟨l.1, h⟩ else 0) := by
    split_ifs with hl
    · rw [Finset.sum_eq_single ⟨l.1, hl⟩]
      · simp
      · intro j _ hj
        have : j.1 ≠ l.1 := fun h ↦ hj (Fin.ext h)
        simp [this]
      · simp
    · have : ∀ j : Fin m, j.1 ≠ l.1 := fun j h ↦ hl (h ▸ j.2)
      simp [this]
  have hs2 : ∑ j : Fin m, (if j.1 + 1 = l.1 then -(y j) else 0) =
      -(if h : 0 < l.1 then y ⟨l.1 - 1, by omega⟩ else 0) := by
    split_ifs with hl
    · rw [Finset.sum_eq_single ⟨l.1 - 1, by omega⟩]
      · have : l.1 - 1 + 1 = l.1 := by omega
        simp [this]
      · intro j _ hj
        have : j.1 + 1 ≠ l.1 := fun h ↦ hj (Fin.ext (by dsimp; omega))
        simp [this]
      · simp
    · have : ∀ j : Fin m, j.1 + 1 ≠ l.1 := fun j ↦ by omega
      simp [this]
  rw [hs1, hs2]
  ring

/-- Exact eigenvector relation for the Schur complement $S x_{\mathcal{F}} =
(1 - \cos(2\pi / (2m + 2))) x_{\mathcal{F}}$ (`arXiv:2507.00617`, Section 5,
`main.tex:1016-1046`). -/
theorem faceSchurComplement_tridiagLaplacian_mulVec_eigVec {m : ℕ} (hm : 1 ≤ m) :
    faceSchurComplement (tridiagLaplacianBlk m).toBlocks₁₁
        (tridiagLaplacianBlk m).toBlocks₁₂
        (tridiagLaplacianBlk m).toBlocks₂₁
        (tridiagLaplacianBlk m).toBlocks₂₂ *ᵥ tridiagSchurEigVec m =
      (1 - Real.cos (2 * Real.pi / (2 * m + 2 : ℝ))) • tridiagSchurEigVec m := by
  let x := tridiagSchurEigVec m
  let φ : ℝ := Real.pi / (2 * m + 2 : ℝ)
  let δ : ℝ := 2 * Real.pi / (2 * m + 2 : ℝ)
  let g : ℤ → ℝ := fun r ↦ 2 * Real.sin ((2 * (r : ℝ) + 1) * φ)
  have hδ : δ = 2 * φ := by simp only [δ, φ]; ring
  have hgx : ∀ j : Fin (m + 1), x j = g j.1 := fun j ↦ by
    simp only [x, tridiagSchurEigVec_apply, g, φ, Int.cast_natCast]; ring_nf
  have hg_neg : g (-1) = -g 0 := by
    simp only [g, Int.cast_neg, Int.cast_one, Int.cast_zero]
    rw [show (2 * (-1 : ℝ) + 1) * φ = -((2 * (0 : ℝ) + 1) * φ) by ring, Real.sin_neg]
    ring
  have hg_top : g (m + 1 : ℤ) = -g (m : ℤ) := by
    simp only [g, Int.cast_add, Int.cast_natCast, Int.cast_one]
    have h1 : (2 * ((m : ℝ) + 1) + 1) * φ = Real.pi + φ := by
      simp only [φ]; have hden : 2 * (m : ℝ) + 2 ≠ 0 := by positivity
      field_simp
    have h2 : (2 * (m : ℝ) + 1) * φ = Real.pi - φ := by
      simp only [φ]; have hden : 2 * (m : ℝ) + 2 ≠ 0 := by positivity
      field_simp; ring
    rw [h1, h2, Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_sub]; ring
  have htrig : ∀ r : ℤ, g r - (1 / 2 : ℝ) * (g (r - 1) + g (r + 1)) = (1 - Real.cos δ) * g r := by
    intro r
    have h1 : (2 * ((r - 1 : ℤ) : ℝ) + 1) * φ = (2 * (r : ℝ) + 1) * φ - δ := by
      push_cast; rw [hδ]; ring
    have h2 : (2 * ((r + 1 : ℤ) : ℝ) + 1) * φ = (2 * (r : ℝ) + 1) * φ + δ := by
      push_cast; rw [hδ]; ring
    simp only [g, h1, h2, Real.sin_sub, Real.sin_add]; ring
  have hS : faceSchurComplement (tridiagLaplacianBlk m).toBlocks₁₁
      (tridiagLaplacianBlk m).toBlocks₁₂
      (tridiagLaplacianBlk m).toBlocks₂₁
      (tridiagLaplacianBlk m).toBlocks₂₂ *ᵥ x =
      (2 : ℝ) • x - (1 / 2 : ℝ) • ((tridiagLaplacianBlk m).toBlocks₁₂ *ᵥ
        ((tridiagLaplacianBlk m).toBlocks₂₁ *ᵥ x)) := by
    rw [faceSchurComplement_def, tridiagLaplacianBlk_toBlocks₁₁_eq,
      tridiagLaplacianBlk_toBlocks₂₂_inv_eq, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mulVec,
      Matrix.mulVec_mulVec]
  rw [hS]
  ext l
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hy : ∀ i : Fin m, ((tridiagLaplacianBlk m).toBlocks₂₁ *ᵥ x) i =
      -(g (i.1 : ℤ) + g ((i.1 : ℤ) + 1)) := fun i ↦ by
    rw [tridiagLaplacianBlk_toBlocks₂₁_mulVec, hgx, hgx]
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  rw [tridiagLaplacianBlk_toBlocks₁₂_mulVec hm]
  have ha : (if h : l.1 < m then ((tridiagLaplacianBlk m).toBlocks₂₁ *ᵥ x) ⟨l.1, h⟩ else 0) =
      -(g (l.1 : ℤ) + g ((l.1 : ℤ) + 1)) := by
    split_ifs with hl
    · exact hy ⟨l.1, hl⟩
    · have hlm : l.1 = m := by omega
      rw [hlm, hg_top]; ring
  have hb : (if h : 0 < l.1 then
        ((tridiagLaplacianBlk m).toBlocks₂₁ *ᵥ x) ⟨l.1 - 1, by omega⟩ else 0) =
      -(g ((l.1 : ℤ) - 1) + g (l.1 : ℤ)) := by
    split_ifs with hl
    · rw [hy ⟨l.1 - 1, by omega⟩]
      have hcast : ((l.1 - 1 : ℕ) : ℤ) = (l.1 : ℤ) - 1 := by omega
      dsimp only; rw [hcast]; ring_nf
    · have hl0 : l.1 = 0 := by omega
      rw [hl0]; simp only [Nat.cast_zero, zero_sub, hg_neg]; ring
  change 2 * x l - (1 / 2 : ℝ) * (-(if h : l.1 < m then
      ((tridiagLaplacianBlk m).toBlocks₂₁ *ᵥ x) ⟨l.1, h⟩ else 0) -
    (if h : 0 < l.1 then ((tridiagLaplacianBlk m).toBlocks₂₁ *ᵥ x) ⟨l.1 - 1, by omega⟩ else 0)) =
    (1 - Real.cos δ) * x l
  rw [ha, hb, hgx l]
  linarith [htrig (l.1 : ℤ)]

private lemma rayleigh_tridiagSchurEigVec_eq {m : ℕ} (hm : 1 ≤ m) :
    let A_blk := tridiagLaplacianBlk m
    let S := faceSchurComplement A_blk.toBlocks₁₁ A_blk.toBlocks₁₂ A_blk.toBlocks₂₁ A_blk.toBlocks₂₂
    let x := tridiagSchurEigVec m
    (x ⬝ᵥ (A_blk.toBlocks₁₁ *ᵥ x)) / (x ⬝ᵥ (S *ᵥ x)) =
      ((tridiagLaplacian (2 * m + 1)).l2CondNumber + 1) ^ 2 /
        (4 * (tridiagLaplacian (2 * m + 1)).l2CondNumber) := by
  intro A_blk S x
  have hxx_pos : 0 < x ⬝ᵥ x := dotProduct_self_pos (tridiagSchurEigVec_ne_zero m)
  have hnum : x ⬝ᵥ (A_blk.toBlocks₁₁ *ᵥ x) = 2 * (x ⬝ᵥ x) := by
    change x ⬝ᵥ ((tridiagLaplacianBlk m).toBlocks₁₁ *ᵥ x) = 2 * (x ⬝ᵥ x)
    rw [tridiagLaplacianBlk_toBlocks₁₁_eq, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul]
  have hden : x ⬝ᵥ (S *ᵥ x) =
      (1 - Real.cos (2 * Real.pi / (2 * m + 2 : ℝ))) * (x ⬝ᵥ x) := by
    rw [faceSchurComplement_tridiagLaplacian_mulVec_eigVec hm, dotProduct_smul, smul_eq_mul]
  rw [hnum, hden]
  have hrat : (2 * (x ⬝ᵥ x)) / ((1 - Real.cos (2 * Real.pi / (2 * m + 2 : ℝ))) * (x ⬝ᵥ x)) =
      2 / (1 - Real.cos (2 * Real.pi / (2 * m + 2 : ℝ))) :=
    mul_div_mul_right _ _ hxx_pos.ne'
  rw [hrat, l2CondNumber_tridiagLaplacian (n := 2 * m + 1) (by omega)]
  have hcast : ((2 * m + 1 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) + 2 := by push_cast; ring
  rw [hcast]
  let θ : ℝ := Real.pi / (2 * (m : ℝ) + 2)
  have h2θ : 2 * Real.pi / (2 * (m : ℝ) + 2) = 2 * θ := by simp only [θ]; ring
  have hθ_eq : Real.pi / (2 * (m : ℝ) + 2) = θ := rfl
  rw [h2θ, Real.cos_two_mul, hθ_eq]
  have hθ_pos : 0 < θ := by simp only [θ]; positivity
  have hθ_lt : θ < Real.pi / 2 := by
    simp only [θ]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [Real.pi_pos]
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
  have hcos_lt : Real.cos θ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hθ_pos.le, by linarith [Real.pi_pos]⟩ hθ_pos
  have h1 : 1 - Real.cos θ ≠ 0 := sub_ne_zero.mpr hcos_lt.ne'
  have h2 : 1 + Real.cos θ ≠ 0 := by linarith
  have h3 : 1 - (2 * Real.cos θ ^ 2 - 1) ≠ 0 := by nlinarith
  field_simp
  ring

private lemma kantorovich_upper_bound_rayleigh {m : ℕ} (_hm : 1 ≤ m)
    {vF : Fin (m + 1) → ℝ} (hvF : vF ≠ 0) :
    let A_blk := tridiagLaplacianBlk m
    let S := faceSchurComplement A_blk.toBlocks₁₁ A_blk.toBlocks₁₂ A_blk.toBlocks₂₁ A_blk.toBlocks₂₂
    (vF ⬝ᵥ (A_blk.toBlocks₁₁ *ᵥ vF)) / (vF ⬝ᵥ (S *ᵥ vF)) ≤
      ((tridiagLaplacian (2 * m + 1)).l2CondNumber + 1) ^ 2 /
        (4 * (tridiagLaplacian (2 * m + 1)).l2CondNumber) := by
  intro A_blk S
  have hA_blk := posDef_tridiagLaplacian_blocks m
  have hS : S.PosDef := posDef_faceSchurComplement hA_blk
  have hFF : A_blk.toBlocks₁₁.PosDef := by simpa using hA_blk.toBlocks₁₁
  have hv_sq_pos : 0 < vF ⬝ᵥ vF := dotProduct_self_pos hvF
  have hSv_pos : 0 < vF ⬝ᵥ (S *ᵥ vF) := by
    simpa only [star_trivial] using hS.dotProduct_mulVec_pos hvF
  have hFFv_pos : 0 < vF ⬝ᵥ (A_blk.toBlocks₁₁ *ᵥ vF) := by
    simpa only [star_trivial] using hFF.dotProduct_mulVec_pos hvF
  let RS := CFC.sqrt S
  let RSinv := (CFC.sqrt S)⁻¹
  have hRS_symm : RS.IsSymm :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian.isSymm
  have hRS_unit : IsUnit RS := isUnit_of_mul_isUnit_left (y := RS)
    (by rw [CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]; exact hS.isUnit)
  have hRSinv_symm : RSinv.IsSymm := by
    rw [IsSymm, Matrix.transpose_nonsing_inv, hRS_symm.eq]
  have hRS_cancel : RS * RSinv = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hRS_unit)
  have hRS_sq : RSᵀ * RS = S := by
    rw [hRS_symm.eq, CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]
  have hRSinv_sq : RSinvᵀ * RSinv = S⁻¹ := by
    rw [hRSinv_symm.eq]
    have hinv_l : RSinv * RS = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hRS_unit)
    have hsq : RSinv * RSinv * S = 1 := by
      calc RSinv * RSinv * S
          = RSinv * RSinv * (RS * RS) := by
            rw [CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]
        _ = RSinv * (RSinv * RS) * RS := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hinv_l, Matrix.mul_one, hinv_l]
    exact (Matrix.inv_eq_left_inv hsq).symm
  have hmulVec_dot : ∀ (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (a b : Fin (m + 1) → ℝ),
      (M *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (Mᵀ *ᵥ b) := fun M a b ↦ by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  let u := RS *ᵥ vF
  let w := RSinv *ᵥ vF
  have huv : u ⬝ᵥ w = vF ⬝ᵥ vF := by
    dsimp [u, w]; rw [hmulVec_dot, Matrix.mulVec_mulVec, hRS_symm.eq, hRS_cancel, Matrix.one_mulVec]
  have huu : u ⬝ᵥ u = vF ⬝ᵥ (S *ᵥ vF) := by
    dsimp [u]; rw [hmulVec_dot, Matrix.mulVec_mulVec, hRS_sq]
  have hww : w ⬝ᵥ w = vF ⬝ᵥ (S⁻¹ *ᵥ vF) := by
    dsimp [w]; rw [hmulVec_dot, Matrix.mulVec_mulVec, hRSinv_sq]
  have hcs : (vF ⬝ᵥ vF) ^ 2 ≤ (vF ⬝ᵥ (S *ᵥ vF)) * (vF ⬝ᵥ (S⁻¹ *ᵥ vF)) := by
    rw [← huv, ← huu, ← hww]
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u w
  have hcs_div : (vF ⬝ᵥ (A_blk.toBlocks₁₁ *ᵥ vF)) / (vF ⬝ᵥ (S *ᵥ vF)) ≤
      (vF ⬝ᵥ (A_blk.toBlocks₁₁ *ᵥ vF)) * (vF ⬝ᵥ (S⁻¹ *ᵥ vF)) / (vF ⬝ᵥ vF) ^ 2 := by
    rw [div_le_div_iff₀ hSv_pos (sq_pos_of_pos hv_sq_pos)]
    linarith [mul_le_mul_of_nonneg_left hcs hFFv_pos.le]
  let y : Fin (m + 1) ⊕ Fin m → ℝ := Sum.elim vF 0
  have hy_dot : y ⬝ᵥ y = vF ⬝ᵥ vF := by simp [y, dotProduct, Fintype.sum_sum_type]
  have hy_A : y ⬝ᵥ ((fromBlocks A_blk.toBlocks₁₁ A_blk.toBlocks₁₂
      A_blk.toBlocks₂₁ A_blk.toBlocks₂₂) *ᵥ y) = vF ⬝ᵥ (A_blk.toBlocks₁₁ *ᵥ vF) := by
    simp [y, fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
  have hy_Ainv : y ⬝ᵥ ((fromBlocks A_blk.toBlocks₁₁ A_blk.toBlocks₁₂
      A_blk.toBlocks₂₁ A_blk.toBlocks₂₂)⁻¹ *ᵥ y) = vF ⬝ᵥ (S⁻¹ *ᵥ vF) := by
    have hcomp := inv_fromBlocks_mulVec_elim_inl hA_blk vF
    simp only [y, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hcomp i]
  let mEig := laplacianEigVal (2 * m + 1) ⟨0, by omega⟩
  let MEig := laplacianEigVal (2 * m + 1) ⟨2 * m, by omega⟩
  have hmEig_pos : 0 < mEig := by
    have hne := laplacianEigVec_ne_zero (2 * m + 1) ⟨0, by omega⟩
    have hq := (posDef_tridiagLaplacian (n := 2 * m + 1) (by omega)).dotProduct_mulVec_pos hne
    rw [star_trivial, tridiagLaplacian_mulVec_laplacianEigVec, dotProduct_smul, smul_eq_mul] at hq
    exact (mul_pos_iff.mp hq).elim (fun h ↦ h.1)
      (fun h ↦ absurd h.2 (dotProduct_self_pos hne).not_gt)
  have heig_spec : ∀ i, hA_blk.isHermitian.eigenvalues i ∈
      spectrum ℝ (tridiagLaplacian (2 * m + 1)) := by
    intro i
    have h1 : hA_blk.isHermitian.eigenvalues i ∈
        spectrum ℝ (fromBlocks A_blk.toBlocks₁₁ A_blk.toBlocks₁₂
          A_blk.toBlocks₂₁ A_blk.toBlocks₂₂) :=
      hA_blk.isHermitian.spectrum_real_eq_range_eigenvalues ▸ ⟨i, rfl⟩
    let μ : ℝ := hA_blk.isHermitian.eigenvalues i
    change μ ∈ spectrum ℝ (tridiagLaplacian (2 * m + 1))
    change μ ∈ spectrum ℝ (fromBlocks A_blk.toBlocks₁₁ A_blk.toBlocks₁₂
      A_blk.toBlocks₂₁ A_blk.toBlocks₂₂) at h1
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det] at h1 ⊢
    have hblk_eq : fromBlocks A_blk.toBlocks₁₁ A_blk.toBlocks₁₂
        A_blk.toBlocks₂₁ A_blk.toBlocks₂₂ =
        Matrix.reindex (oddEvenEquiv m).symm (oddEvenEquiv m).symm
          (tridiagLaplacian (2 * m + 1)) := by ext (a | a) (b | b) <;> rfl
    have hmat : algebraMap ℝ (Matrix (Fin (m + 1) ⊕ Fin m) (Fin (m + 1) ⊕ Fin m) ℝ) μ -
        fromBlocks A_blk.toBlocks₁₁ A_blk.toBlocks₁₂ A_blk.toBlocks₂₁ A_blk.toBlocks₂₂ =
        Matrix.reindex (oddEvenEquiv m).symm (oddEvenEquiv m).symm
          (algebraMap ℝ (Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) μ -
            tridiagLaplacian (2 * m + 1)) := by
      rw [hblk_eq]; ext a b
      simp [Algebra.algebraMap_eq_smul_one, Matrix.reindex_apply, Matrix.one_apply]
    rwa [hmat, Matrix.det_reindex_self] at h1
  have hkant :=
    _root_.PaperLib.Analysis.MajorizationEquicont.kantorovich_hermitianPosDef_dotProduct
    hA_blk hmEig_pos
    (fun i ↦ (isLeast_spectrum_tridiagLaplacian (n := 2 * m + 1) (by omega)).2 (heig_spec i))
    (fun i ↦ (isGreatest_spectrum_tridiagLaplacian (n := 2 * m + 1) (by omega)).2 (heig_spec i))
    y
  simp only [RCLike.re_to_real, star_trivial] at hkant
  rw [hy_A, hy_Ainv, hy_dot] at hkant
  have hdiv_kant : (vF ⬝ᵥ (A_blk.toBlocks₁₁ *ᵥ vF)) * (vF ⬝ᵥ (S⁻¹ *ᵥ vF)) / (vF ⬝ᵥ vF) ^ 2 ≤
      (MEig + mEig) ^ 2 / (4 * MEig * mEig) :=
    (div_le_iff₀ (sq_pos_of_pos hv_sq_pos)).mpr hkant
  have hcond_eq : (MEig + mEig) ^ 2 / (4 * MEig * mEig) =
      ((tridiagLaplacian (2 * m + 1)).l2CondNumber + 1) ^ 2 /
        (4 * (tridiagLaplacian (2 * m + 1)).l2CondNumber) := by
    have hL : (tridiagLaplacian (2 * m + 1)).l2CondNumber = MEig / mEig :=
      (posDef_tridiagLaplacian (n :=
        2 * m + 1) (by omega)).l2CondNumber_eq_div_of_isLeast_isGreatest
        (isLeast_spectrum_tridiagLaplacian (n := 2 * m + 1) (by omega))
        (isGreatest_spectrum_tridiagLaplacian (n := 2 * m + 1) (by omega))
    have hm_ne : mEig ≠ 0 := hmEig_pos.ne'
    have hM_ne : MEig ≠ 0 := (lt_of_lt_of_le hmEig_pos
      ((strictMono_laplacianEigVal (2 * m + 1)).monotone (Fin.zero_le _))).ne'
    rw [hL]; field_simp
  exact hcs_div.trans (hdiv_kant.trans_eq hcond_eq)

/-- Exact attainment of the Kantorovich effective condition number bound for the odd-$n$
1D Dirichlet Laplacian (`arXiv:2507.00617`, Section 5, `main.tex:972-1049`):
$\kappa_{\mathrm{eff}}(M^{-1} A) = \frac{(\kappa(A) + 1)^2}{4 \kappa(A)}$ for $n = 2m + 1$
($m \ge 1$). -/
theorem tridiagLaplacian_effectiveCondNumber_eq_sharp {m : ℕ} (hm : 1 ≤ m) :
    effectiveCondNumber (posDef_tridiagLaplacian_blocks m) =
      ((tridiagLaplacian (2 * m + 1)).l2CondNumber + 1) ^ 2 /
        (4 * (tridiagLaplacian (2 * m + 1)).l2CondNumber) := by
  have hmax_eq := effectiveCondNumber_tridiagLaplacian_blocks_eq_max_eig m
  have hidx : (⟨Fintype.card (Fin (m + 1)) - 1,
      Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ : Fin (Fintype.card (Fin (m + 1)))) =
      ⟨m, by simp⟩ := Fin.ext (by simp)
  have hle : effectiveCondNumber (posDef_tridiagLaplacian_blocks m) ≤
      ((tridiagLaplacian (2 * m + 1)).l2CondNumber + 1) ^ 2 /
        (4 * (tridiagLaplacian (2 * m + 1)).l2CondNumber) := by
    obtain ⟨vF, hvF0, hvF_eq⟩ :=
      exists_rayleigh_faceSchurComplement_eq_max_eig (posDef_tridiagLaplacian_blocks m)
    rw [hmax_eq, ← hidx, ← hvF_eq]
    exact kantorovich_upper_bound_rayleigh hm hvF0
  have hge : ((tridiagLaplacian (2 * m + 1)).l2CondNumber + 1) ^ 2 /
      (4 * (tridiagLaplacian (2 * m + 1)).l2CondNumber) ≤
      effectiveCondNumber (posDef_tridiagLaplacian_blocks m) := by
    rw [← rayleigh_tridiagSchurEigVec_eq hm, hmax_eq, ← hidx]
    exact (rayleigh_faceSchurComplement_bounds_by_eig (posDef_tridiagLaplacian_blocks m)
      (tridiagSchurEigVec_ne_zero m)).2
  exact le_antisymm hle hge

private lemma reindex_inv_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (M : Matrix α α ℝ) (hM : IsUnit M) :
    (Matrix.reindex e e M)⁻¹ = Matrix.reindex e e M⁻¹ := by
  cases hM.nonempty_invertible
  rw [← invOf_eq_nonsing_inv M]
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
  change (∑ k, (fun a ↦ M (e.symm i) a * ⅟M a (e.symm j)) (e.symm k)) = if i = j then 1 else 0
  rw [Equiv.sum_comp e.symm (fun a ↦ M (e.symm i) a * ⅟M a (e.symm j))]
  have hentry := congrFun (congrFun (mul_invOf_self M) (e.symm i)) (e.symm j)
  simpa only [Matrix.mul_apply, Matrix.one_apply, e.symm.injective.eq_iff] using hentry

private lemma dotProduct_reindex_mulVec {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (M : Matrix α α ℝ) (w : β → ℝ) :
    w ⬝ᵥ (Matrix.reindex e e M *ᵥ w) = (w ∘ e) ⬝ᵥ (M *ᵥ (w ∘ e)) := by
  simp only [dotProduct, mulVec, Matrix.reindex_apply, Matrix.submatrix_apply, Function.comp_apply]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Equiv.symm_apply_apply, ← Equiv.sum_comp e]
  simp only [Equiv.symm_apply_apply]

/-- Original-coordinate realization of the odd-$n$ 1D Dirichlet Laplacian sharpness example
(`arXiv:2507.00617`, Section 5): explicit box constraints $l, u$ and feasible point $x_0$ with
$\mathcal{F}(x_0) = \{i \mid \mathrm{Even}(i)\}$ (1-based odd coordinates) and
$\mathcal{A}(x_0) = \{i \mid \mathrm{Odd}(i)\}$ (1-based even coordinates) achieving
$\kappa_{\mathrm{eff}}(M^{-1} A) = \frac{(\kappa(A) + 1)^2}{4 \kappa(A)}$. -/
theorem tridiagLaplacian_blocks_sharpness {m : ℕ} (hm : 1 ≤ m) :
    ∃ (l u x₀ : Fin (2 * m + 1) → ℝ) (hx₀ : x₀ ∈ boxSet l u)
      (hne : Nonempty (FreeIdx l u x₀)),
      freeSet l u x₀ = {i | Even i.1} ∧
      activeSet l u x₀ = {i | Odd i.1} ∧
      @effectiveCondNumberBlocks (Fin (2 * m + 1)) _ _ l u x₀ hx₀
        (tridiagLaplacian (2 * m + 1)) (posDef_tridiagLaplacian (n := 2 * m + 1) (by omega)) hne =
        ((tridiagLaplacian (2 * m + 1)).l2CondNumber + 1) ^ 2 /
          (4 * (tridiagLaplacian (2 * m + 1)).l2CondNumber) := by
  let l : Fin (2 * m + 1) → ℝ := fun _ ↦ 0
  let u : Fin (2 * m + 1) → ℝ := fun _ ↦ 2
  let x₀ : Fin (2 * m + 1) → ℝ := fun i ↦ if Even i.1 then 1 else 0
  have hx₀ : x₀ ∈ boxSet l u := by
    rw [mem_boxSet_iff]; intro i; dsimp [l, u, x₀]; split_ifs <;> constructor <;> norm_num
  have hfree : freeSet l u x₀ = {i | Even i.1} := by
    ext i; simp only [mem_freeSet_iff, Set.mem_ofPred_eq, l, u, x₀]
    split_ifs with he
    · exact ⟨fun _ ↦ he, fun _ ↦ by norm_num⟩
    · exact ⟨fun h ↦ by linarith, fun h ↦ absurd h he⟩
  have hact : activeSet l u x₀ = {i | Odd i.1} := by
    ext i; simp only [mem_activeSet_iff, Set.mem_ofPred_eq, l, u, x₀]
    split_ifs with he
    · exact ⟨by rintro (h | h) <;> linarith, fun ho ↦ absurd he (Nat.not_even_iff_odd.mpr ho)⟩
    · exact ⟨fun _ ↦ Nat.not_even_iff_odd.mp he, fun _ ↦ Or.inl rfl⟩
  have h0_free : (⟨0, Nat.succ_pos _⟩ : Fin (2 * m + 1)) ∈ freeSet l u x₀ := by
    rw [hfree]; simp
  let hne : Nonempty (FreeIdx l u x₀) := ⟨⟨⟨0, Nat.succ_pos _⟩, h0_free⟩⟩
  refine ⟨l, u, x₀, hx₀, hne, hfree, hact, ?_⟩
  let _ : Nonempty (FreeIdx l u x₀) := hne
  let _ : Fintype (FreeIdx l u x₀) := instFintypeFreeIdx l u x₀
  let _ : Fintype (ActiveIdx l u x₀) := instFintypeActiveIdx l u x₀
  let eF : Fin (m + 1) ≃ FreeIdx l u x₀ :=
    { toFun := fun k ↦ ⟨⟨2 * k.1, by omega⟩, by rw [hfree]; exact ⟨k.1, by ring⟩⟩
      invFun := fun i ↦ ⟨i.1.1 / 2, by
        rcases (by simpa [hfree] using i.2 : Even i.1.1) with ⟨k, hk⟩; omega⟩
      left_inv := fun k ↦ by ext; dsimp; omega
      right_inv := fun i ↦ by
        ext; dsimp
        rcases (by simpa [hfree] using i.2 : Even i.1.1) with ⟨k, hk⟩; omega }
  let eA : Fin m ≃ ActiveIdx l u x₀ :=
    { toFun := fun k ↦ ⟨⟨2 * k.1 + 1, by omega⟩, by rw [hact]; exact ⟨k.1, by ring⟩⟩
      invFun := fun i ↦ ⟨i.1.1 / 2, by
        rcases (by simpa [hact] using i.2 : Odd i.1.1) with ⟨k, hk⟩; omega⟩
      left_inv := fun k ↦ by ext; dsimp; omega
      right_inv := fun i ↦ by
        ext; dsimp
        rcases (by simpa [hact] using i.2 : Odd i.1.1) with ⟨k, hk⟩; omega }
  let A := tridiagLaplacian (2 * m + 1)
  have hA : A.PosDef := posDef_tridiagLaplacian (n := 2 * m + 1) (by omega)
  let hOrig := posDef_fromBlocks_freeActive hx₀ hA
  let A_FF' := freeFreeBlock l u x₀ A
  let A_FA' := freeActiveBlock l u x₀ A
  let A_AF' := activeFreeBlock l u x₀ A
  let A_AA' := activeActiveBlock l u x₀ A
  let S' := faceSchurComplement A_FF' A_FA' A_AF' A_AA'
  let A_blk := tridiagLaplacianBlk m
  let hBlk := posDef_tridiagLaplacian_blocks m
  let S := faceSchurComplement A_blk.toBlocks₁₁ A_blk.toBlocks₁₂ A_blk.toBlocks₂₁ A_blk.toBlocks₂₂
  have hFF_re' : Matrix.reindex eF.symm eF.symm A_FF' = A_blk.toBlocks₁₁ := by ext i j; rfl
  have hFA_re' : Matrix.reindex eF.symm eA.symm A_FA' = A_blk.toBlocks₁₂ := by ext i j; rfl
  have hAF_re' : Matrix.reindex eA.symm eF.symm A_AF' = A_blk.toBlocks₂₁ := by ext i j; rfl
  have hAA_re' : Matrix.reindex eA.symm eA.symm A_AA' = A_blk.toBlocks₂₂ := by ext i j; rfl
  have hFF_re : A_FF' = Matrix.reindex eF eF A_blk.toBlocks₁₁ := by rw [← hFF_re']; ext a b; simp
  have hFA_re : A_FA' = Matrix.reindex eF eA A_blk.toBlocks₁₂ := by rw [← hFA_re']; ext a b; simp
  have hAF_re : A_AF' = Matrix.reindex eA eF A_blk.toBlocks₂₁ := by rw [← hAF_re']; ext a b; simp
  have hAA_re : A_AA' = Matrix.reindex eA eA A_blk.toBlocks₂₂ := by rw [← hAA_re']; ext a b; simp
  have hAAinv_re : A_AA'⁻¹ = Matrix.reindex eA eA A_blk.toBlocks₂₂⁻¹ := by
    rw [hAA_re]
    exact reindex_inv_eq eA A_blk.toBlocks₂₂ (by simpa using hBlk.toBlocks₂₂.isUnit)
  have hS_re : S' = Matrix.reindex eF eF S := by
    ext a b
    simp only [S', S, faceSchurComplement_apply, hFF_re, hFA_re, hAF_re, hAAinv_re,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    congr 1
    rw [← Equiv.sum_comp eA.symm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Equiv.sum_comp eA.symm]
  have hray_eq : ∀ w : FreeIdx l u x₀ → ℝ,
      (w ⬝ᵥ (A_FF' *ᵥ w)) / (w ⬝ᵥ (S' *ᵥ w)) =
        ((w ∘ eF) ⬝ᵥ (A_blk.toBlocks₁₁ *ᵥ (w ∘ eF))) / ((w ∘ eF) ⬝ᵥ (S *ᵥ (w ∘ eF))) := fun w ↦ by
    rw [hFF_re, hS_re, dotProduct_reindex_mulVec, dotProduct_reindex_mulVec]
  obtain ⟨v₀, _, hv₀0, hv₀_ker⟩ := ker_tridiagLaplacian_activeFree_nontrivial m
  have hker' : ∃ vF : FreeIdx l u x₀ → ℝ, vF ≠ 0 ∧ A_AF' *ᵥ vF = 0 := by
    refine ⟨v₀ ∘ eF.symm, fun h0 ↦ hv₀0 (funext fun k ↦ by simpa using congrFun h0 (eF k)), ?_⟩
    ext a
    rw [hAF_re]
    simp only [mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Function.comp_apply, Pi.zero_apply]
    rw [← Equiv.sum_comp eF]
    simp only [Equiv.symm_apply_apply]
    exact congrFun hv₀_ker (eA.symm a)
  have heff_max : effectiveCondNumberBlocks hx₀ hA =
      approxPrecondEigenvaluesInc hOrig
        ⟨Fintype.card (FreeIdx l u x₀) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
    effectiveCondNumber_eq_max_eigenvalue_of_ker_nontrivial hOrig hker'
  have hle : effectiveCondNumberBlocks hx₀ hA ≤
      ((tridiagLaplacian (2 * m + 1)).l2CondNumber + 1) ^ 2 /
        (4 * (tridiagLaplacian (2 * m + 1)).l2CondNumber) := by
    obtain ⟨w, hw0, hw_eq⟩ := exists_rayleigh_faceSchurComplement_eq_max_eig hOrig
    rw [heff_max, ← hw_eq, hray_eq w]
    have hweF0 : w ∘ eF ≠ 0 :=
      fun h0 ↦ hw0 (funext fun i ↦ by simpa using congrFun h0 (eF.symm i))
    exact kantorovich_upper_bound_rayleigh hm hweF0
  have hge : ((tridiagLaplacian (2 * m + 1)).l2CondNumber + 1) ^ 2 /
      (4 * (tridiagLaplacian (2 * m + 1)).l2CondNumber) ≤
      effectiveCondNumberBlocks hx₀ hA := by
    let xF' : FreeIdx l u x₀ → ℝ := tridiagSchurEigVec m ∘ eF.symm
    have hxF'0 : xF' ≠ 0 := fun h0 ↦
      tridiagSchurEigVec_ne_zero m (funext fun k ↦ by simpa [xF'] using congrFun h0 (eF k))
    have hxF'_comp : xF' ∘ eF = tridiagSchurEigVec m := by
      ext k; simp [xF']
    have hray := (rayleigh_faceSchurComplement_bounds_by_eig hOrig hxF'0).2
    rw [hray_eq xF', hxF'_comp, rayleigh_tridiagSchurEigVec_eq hm] at hray
    exact hray.trans_eq heff_max.symm
  exact le_antisymm hle hge

end SchurEigenvectorAndSharpness

end Papers.arxiv_2507_00617
