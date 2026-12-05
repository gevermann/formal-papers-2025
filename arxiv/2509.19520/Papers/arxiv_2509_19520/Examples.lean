module

public import Papers.arxiv_2509_19520.CoupledWitness

import Papers.arxiv_2509_19520.TestFunctions
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Cubed-Laplacian Systems: Boundary-Face Positivity Converse and Maximum-Principle Failure

This module establishes the boundary-face positivity converse and the sixth-order failure of the
scalar maximum principle complementing the necessary conditions for the preservation of
nonnegativity of solutions to constant-coefficient convection-diffusion-reaction systems with the
cubed Laplacian (`arXiv:2509.19520v1` by Messoud Efendiev and Vitali Vougalter):
$$
  \frac{\partial u}{\partial t}
    = A \Delta^3 u + \sum_{i=1}^d \Gamma^i \frac{\partial u}{\partial x_i} - F(u),
  \qquad x \in \mathbb{R}^d,\; t \in [0, \infty).
$$

Specifically, we prove:
1. **Boundary-face operator positivity converse**: whenever $A$ and every $\Gamma^i$ are diagonal
   and $F$ is continuous and quasi-nonpositive, any $C^6$ nonnegative profile $u_0$ vanishing on the
   $k$-th boundary face ($u_{0,k} \equiv 0$) satisfies `(cubedLaplacianRHS A Γ F u₀ x) k ≥ 0`
   pointwise (`Papers.«arxiv-2509.19520».cubedLaplacianRHS_boundary_nonneg_of_isDiag`) and against
   every nonnegative
   smooth compactly supported test function
   (`Papers.«arxiv-2509.19520».integral_cubedLaplacianRHS_boundary_nonneg_of_isDiag`). We specialize
   this converse to the
   strictly parabolic diffusion matrix $A = I_2$ satisfying $A + A^T = 2I_2 > 0$
   (`Papers.«arxiv-2509.19520».integral_cubedLaplacianRHS_boundary_nonneg_strictParabolic`,
   `Papers.«arxiv-2509.19520».exists_strictParabolic_boundary_converse_system`).
2. **Sixth-order failure of the scalar maximum principle**: whenever $d \neq 0$ and a diagonal
   diffusion entry satisfies $a_{k,k} > 0$ (even for diagonal $A, \Gamma^i$ and quasi-nonpositive
   $F$), rescaling `Papers.«arxiv-2509.19520».exists_sixthOrder_neg_laplacian_bump` yields a
   nonnegative $C_c^\infty$
   profile $u_0$ with $u_0(0) = 0$ and `(cubedLaplacianRHS A Γ F u₀ 0) k < 0`
   (`Papers.«arxiv-2509.19520».exists_nonneg_bump_cubedLaplacianRHS_neg_of_diag_pos`), refuting
   global classical
   nonnegativity preservation (`Papers.«arxiv-2509.19520».not_forall_classical_nonneg_of_diag_pos`).

## Main declarations

* `Papers.«arxiv-2509.19520».cubedLaplacianRHS_boundary_nonneg_of_isDiag`,
  `Papers.«arxiv-2509.19520».integral_cubedLaplacianRHS_boundary_nonneg_of_isDiag`,
  `Papers.«arxiv-2509.19520».integral_cubedLaplacianRHS_boundary_nonneg_strictParabolic`,
  `Papers.«arxiv-2509.19520».exists_strictParabolic_boundary_converse_system`: boundary-face
  positivity converse
  and strictly parabolic $N = 2$ specialization with $A = I_2$ ($A + A^T = 2I_2 > 0$).
* `Papers.«arxiv-2509.19520».exists_nonneg_bump_cubedLaplacianRHS_neg_of_diag_pos`,
  `Papers.«arxiv-2509.19520».not_forall_classical_nonneg_of_diag_pos`: sixth-order
  anti-maximum-principle bump witness
  and failure of classical nonnegativity preservation under $a_{k,k} > 0$.

## Source correspondence

* `bioc.tex`, Section 1 (lines 155–156, maximum principle failure
  for $\Delta^3$): `Papers.«arxiv-2509.19520».exists_nonneg_bump_cubedLaplacianRHS_neg_of_diag_pos`,
  `Papers.«arxiv-2509.19520».not_forall_classical_nonneg_of_diag_pos`.
* `bioc.tex`, Section 1–2 (`\label{h1}`, `\label{fc}`, `\label{sc0}`,
  lines 207, 248–266, 368–375):
  `Papers.«arxiv-2509.19520».cubedLaplacianRHS_boundary_nonneg_of_isDiag`,
  `Papers.«arxiv-2509.19520».integral_cubedLaplacianRHS_boundary_nonneg_of_isDiag`,
  `Papers.«arxiv-2509.19520».integral_cubedLaplacianRHS_boundary_nonneg_strictParabolic`,
  `Papers.«arxiv-2509.19520».exists_strictParabolic_boundary_converse_system`.
-/

public section

namespace Papers.arxiv_2509_19520

open Filter InnerProductSpace MeasureTheory
open scoped ContDiff Matrix Topology

/-!
## 1. Boundary-Face Operator Positivity Converse
-/

section BoundaryFaceConverse

/-- Pointwise boundary-face positivity converse: if $A$ and all $\Gamma^i$ are diagonal and $F$ is
quasi-nonpositive, then for any $C^6$ nonnegative vector field $u_0$ vanishing on the $k$-th
coordinate face ($u_{0,k} \equiv 0$), the $k$-th component of `cubedLaplacianRHS A Γ F u₀ x` is
nonnegative at every $x \in \mathbb{R}^d$. -/
theorem cubedLaplacianRHS_boundary_nonneg_of_isDiag {d N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} {Γ : Fin d → Matrix (Fin N) (Fin N) ℝ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hA : A.IsDiag) (hΓ : ∀ i : Fin d, (Γ i).IsDiag) (hF_q : IsQuasiNonpos F)
    (k : Fin N) {u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    (hu₀ : ContDiff ℝ 6 u₀) (hu₀_nonneg : ∀ x j, 0 ≤ u₀ x j) (hu₀_k : ∀ x, u₀ x k = 0) :
    ∀ x, 0 ≤ (cubedLaplacianRHS A Γ F u₀ x) k := by
  intro x
  rw [cubedLaplacianRHS_coord_apply A Γ F (hu₀.contDiffAt) k]
  have huk_fun : (fun y ↦ u₀ y k) = 0 := funext hu₀_k
  have hdiff : ∑ j : Fin N, A k j * iteratedLaplacian 3 (fun y ↦ u₀ y j) x = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk
      rw [huk_fun, iteratedLaplacian_zero_fun, Pi.zero_apply, mul_zero]
    · rw [hA (Ne.symm hjk), zero_mul]
  have hconv : ∑ i : Fin d, ∑ j : Fin N,
      Γ i k j * TauCeti.coordinateDeriv [i] (fun y ↦ u₀ y j) x = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk
      rw [huk_fun, TauCeti.coordinateDeriv_zero, Pi.zero_apply, mul_zero]
    · rw [hΓ i (Ne.symm hjk), zero_mul]
  rw [hdiff, hconv, zero_add, zero_sub]
  exact neg_nonneg.mpr (hF_q.apply_nonpos (fun l _ ↦ hu₀_nonneg x l) (hu₀_k x))

/-- Integral boundary-face positivity converse: under diagonality of $A$ and $\Gamma^i$, continuity
and quasi-nonpositivity of $F$, for any $C^6$ nonnegative profile $u_0$ vanishing on the $k$-th face
and any nonnegative test function $\tilde v \in C_c^\infty(\mathbb{R}^d)$, the pairing
$\int_{\mathbb{R}^d} (\mathrm{cubedLaplacianRHS}\, A\, \Gamma\, F\, u_0)_k(x)\,\tilde v(x)\,dx$
is nonnegative. -/
theorem integral_cubedLaplacianRHS_boundary_nonneg_of_isDiag {d N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} {Γ : Fin d → Matrix (Fin N) (Fin N) ℝ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hA : A.IsDiag) (hΓ : ∀ i : Fin d, (Γ i).IsDiag)
    (hF_cont : Continuous F) (hF_q : IsQuasiNonpos F)
    (k : Fin N) {u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    (hu₀ : ContDiff ℝ 6 u₀) (hu₀_nonneg : ∀ x j, 0 ≤ u₀ x j)
    (hu₀_k : ∀ x, u₀ x k = 0) {vTilde : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_smooth : ContDiff ℝ ∞ vTilde) (hv_cpt : HasCompactSupport vTilde)
    (hv_nonneg : ∀ x, 0 ≤ vTilde x) :
    0 ≤ ∫ x, (cubedLaplacianRHS A Γ F u₀ x) k * vTilde x := by
  have hrhs_cont : Continuous (fun x ↦ (cubedLaplacianRHS A Γ F u₀ x) k) :=
    (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) k).comp
      (continuous_cubedLaplacianRHS A Γ hu₀ hF_cont)
  have hint : Integrable (fun x ↦ (cubedLaplacianRHS A Γ F u₀ x) k * vTilde x) volume :=
    (hrhs_cont.mul hv_smooth.continuous).integrable_of_hasCompactSupport hv_cpt.mul_left
  have hpt : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤
      fun x ↦ (cubedLaplacianRHS A Γ F u₀ x) k * vTilde x := fun x ↦
    mul_nonneg (cubedLaplacianRHS_boundary_nonneg_of_isDiag hA hΓ hF_q k hu₀ hu₀_nonneg hu₀_k x)
      (hv_nonneg x)
  simpa using integral_mono (integrable_zero _ _ _) hint hpt

private lemma one_add_transpose_eq_two_smul_one :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  by_cases hij : i = j <;> simp [hij]; norm_num

private lemma inner_one_add_transpose_pos (v : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ 0) :
    0 < inner ℝ v (((1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ).toEuclideanLin v) := by
  rw [one_add_transpose_eq_two_smul_one, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ),
    map_smul, map_one, smul_apply, one_apply_eq_self, inner_smul_right,
    real_inner_self_eq_norm_sq]
  exact mul_pos (by norm_num) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))

/-- Strictly parabolic $N = 2$ specialization of the boundary-face positivity converse: with
$A = I_2$ (satisfying $A + A^T = 2I_2 > 0$), $\Gamma^i = \mathrm{unitConvectionMatrices}\, d\, i$,
and $F(y) = \mathrm{coupledReactionMatrix} \cdot y$, the boundary-face pairing
$\int_{\mathbb{R}^d} (\mathrm{cubedLaplacianRHS}\, A\, \Gamma\, F\, u_0)_k(x)\,\tilde v(x)\,dx$
is nonnegative for every nonnegative $u_0 \in C^6$ with $u_{0,k} \equiv 0$ and every
$\tilde v \in C_c^\infty(\mathbb{R}^d)$ with $\tilde v \ge 0$. -/
theorem integral_cubedLaplacianRHS_boundary_nonneg_strictParabolic {d : ℕ}
    (k : Fin 2) {u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 2)}
    (hu₀ : ContDiff ℝ 6 u₀) (hu₀_nonneg : ∀ x j, 0 ≤ u₀ x j)
    (hu₀_k : ∀ x, u₀ x k = 0) {vTilde : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_smooth : ContDiff ℝ ∞ vTilde) (hv_cpt : HasCompactSupport vTilde)
    (hv_nonneg : ∀ x, 0 ≤ vTilde x) :
    0 ≤ ∫ x, (cubedLaplacianRHS (1 : Matrix (Fin 2) (Fin 2) ℝ) (unitConvectionMatrices d)
      (fun y ↦ coupledReactionMatrix.toEuclideanLin y) u₀ x) k * vTilde x :=
  integral_cubedLaplacianRHS_boundary_nonneg_of_isDiag Matrix.isDiag_one
    (isDiag_unitConvectionMatrices d) contDiff_coupledReaction.continuous
    isQuasiNonpos_coupledReaction k hu₀ hu₀_nonneg hu₀_k hv_smooth hv_cpt hv_nonneg

/-- Concrete strictly parabolic $N = 2$ system $(A, \Gamma, F)$ with $A = I_2$ (so
$A + A^T = 2 I_2$ is strictly positive definite with diagonal entries $2 > 0$),
$\Gamma^i = \mathrm{unitConvectionMatrices}\, d\, i$, and
$F(y) = \mathrm{coupledReactionMatrix} \cdot y$, satisfying all boundary-face positivity
hypotheses and both pointwise and integral boundary-face nonnegativity for every $C^6$ nonnegative
profile vanishing on the $k$-th boundary face. -/
theorem exists_strictParabolic_boundary_converse_system (d : ℕ) :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (Γ : Fin d → Matrix (Fin 2) (Fin 2) ℝ)
      (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      A + Aᵀ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (∀ j : Fin 2, 0 < (A + Aᵀ) j j) ∧
      (∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → 0 < inner ℝ v ((A + Aᵀ).toEuclideanLin v)) ∧
      A.IsDiag ∧
      (∀ i : Fin d, (Γ i).IsDiag) ∧
      Continuous F ∧
      IsQuasiNonpos F ∧
      (∀ (k : Fin 2) (u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 2)),
        ContDiff ℝ 6 u₀ → (∀ x j, 0 ≤ u₀ x j) → (∀ x, u₀ x k = 0) →
        (∀ x, 0 ≤ (cubedLaplacianRHS A Γ F u₀ x) k) ∧
        ∀ vTilde : EuclideanSpace ℝ (Fin d) → ℝ,
          ContDiff ℝ ∞ vTilde → HasCompactSupport vTilde → (∀ x, 0 ≤ vTilde x) →
          0 ≤ ∫ x, (cubedLaplacianRHS A Γ F u₀ x) k * vTilde x) := by
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun y ↦ coupledReactionMatrix.toEuclideanLin y
  refine ⟨1, unitConvectionMatrices d, F, one_add_transpose_eq_two_smul_one, fun j ↦ ?_,
    inner_one_add_transpose_pos, Matrix.isDiag_one, isDiag_unitConvectionMatrices d,
    contDiff_coupledReaction.continuous, isQuasiNonpos_coupledReaction,
    fun k u₀ hu₀ hu₀_nonneg hu₀_k ↦ ⟨?_, fun vTilde hv_smooth hv_cpt hv_nonneg ↦ ?_⟩⟩
  · rw [one_add_transpose_eq_two_smul_one]
    simp
  · exact cubedLaplacianRHS_boundary_nonneg_of_isDiag Matrix.isDiag_one
      (isDiag_unitConvectionMatrices d) isQuasiNonpos_coupledReaction k hu₀ hu₀_nonneg hu₀_k
  · exact integral_cubedLaplacianRHS_boundary_nonneg_strictParabolic k hu₀ hu₀_nonneg hu₀_k
      hv_smooth hv_cpt hv_nonneg

end BoundaryFaceConverse

/-!
## 2. Sixth-Order Failure of the Scalar Maximum Principle
-/

section MaximumPrincipleFailure

/-- For any dimension $d \neq 0$, matrix parameters $(A, \Gamma, F)$, and coordinate $k$ with
positive diagonal diffusion coefficient $a_{k,k} > 0$, there exists a nonnegative smooth compactly
supported initial profile $u_0 \in C_c^\infty(\mathbb{R}^d, \mathbb{R}^N)$ attaining a global
minimum $u_0(0) = 0$ at the origin such that `(cubedLaplacianRHS A Γ F u₀ 0) k < 0`. -/
theorem exists_nonneg_bump_cubedLaplacianRHS_neg_of_diag_pos {d N : ℕ} [NeZero d]
    (A : Matrix (Fin N) (Fin N) ℝ)
    (Γ : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {k : Fin N} (hAkk : 0 < A k k) :
    ∃ u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N),
      ContDiff ℝ ∞ u₀ ∧
      HasCompactSupport u₀ ∧
      (∀ x j, 0 ≤ u₀ x j) ∧
      u₀ 0 = 0 ∧
      (cubedLaplacianRHS A Γ F u₀ 0) k < 0 := by
  obtain ⟨η, hη_smooth, hη_cpt, hη_nonneg, hη0, hη_deriv, hη_lap⟩ :=
    exists_sixthOrder_neg_laplacian_bump d
  let c : ℝ := (|F 0 k| + 1) / (720 * A k k)
  have hc_pos : 0 < c := by
    have hden : 0 < 720 * A k k := by linarith
    have hnum : 0 < |F 0 k| + 1 := by positivity
    exact div_pos hnum hden
  let e_k : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single k (1 : ℝ)
  let u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N) :=
    fun x ↦ (c * η x) • e_k
  have hu₀_smooth : ContDiff ℝ ∞ u₀ :=
    (contDiff_const.mul hη_smooth).smul contDiff_const
  have hu₀_cpt : HasCompactSupport u₀ := by
    refine hη_cpt.mono fun x hx ↦ ?_
    by_contra hxη
    have hηx : η x = 0 := by simpa using hxη
    apply hx
    simp [u₀, hηx]
  have hu₀_nonneg : ∀ x j, 0 ≤ u₀ x j := by
    intro x j
    by_cases hjk : j = k
    · subst hjk
      simpa [u₀, e_k] using mul_nonneg hc_pos.le (hη_nonneg x)
    · simp [u₀, e_k, hjk]
  have hu₀_zero : u₀ 0 = 0 := by
    simp [u₀, hη0]
  have hcoord_eq (j : Fin N) :
      (fun y ↦ u₀ y j) = if j = k then c • η else 0 := by
    funext y
    by_cases hjk : j = k
    · subst hjk
      simp [u₀, e_k]
    · simp [u₀, e_k, hjk]
  have hlap_k : iteratedLaplacian 3 (c • η) 0 = c * (-720) := by
    have hη6 : ContDiffAt ℝ (2 * 3 : ℕ) η 0 := (hη_smooth.of_le (by simp)).contDiffAt
    rw [(iteratedLaplacian_smul_nhds (m := 3) c hη6).eq_of_nhds, Pi.smul_apply, hη_lap,
      smul_eq_mul]
  have hcd_k (i : Fin d) : TauCeti.coordinateDeriv [i] (c • η) 0 = 0 := by
    rw [TauCeti.coordinateDeriv_const_smul, Pi.smul_apply, hη_deriv i, smul_zero]
  have hrhs_eval : (cubedLaplacianRHS A Γ F u₀ 0) k = -(720 * A k k) * c - F 0 k := by
    rw [cubedLaplacianRHS_coord_apply A Γ F (hu₀_smooth.of_le (by simp)).contDiffAt k, hu₀_zero]
    have hdiff : ∑ j : Fin N, A k j * iteratedLaplacian 3 (fun y ↦ u₀ y j) 0 =
        -(720 * A k k) * c := by
      rw [Finset.sum_eq_single k]
      · simp only [hcoord_eq k, ↓reduceIte, hlap_k]
        ring
      · intro j _ hjk
        simp [hcoord_eq j, hjk]
      · intro hk
        exact (hk (Finset.mem_univ k)).elim
    have hconv : ∑ i : Fin d, ∑ j : Fin N,
        Γ i k j * TauCeti.coordinateDeriv [i] (fun y ↦ u₀ y j) 0 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hjk : j = k
      · subst hjk
        simp [hcoord_eq j, hcd_k i]
      · simp [hcoord_eq j, hjk]
    rw [hdiff, hconv, add_zero]
  have hrhs_neg : (cubedLaplacianRHS A Γ F u₀ 0) k < 0 := by
    rw [hrhs_eval]
    have hden_ne : 720 * A k k ≠ 0 := by linarith
    have hprod : (720 * A k k) * c = |F 0 k| + 1 := by
      simp only [c]
      field_simp
    have hle : -(|F 0 k| + 1) - F 0 k ≤ -1 := by
      linarith [neg_abs_le (F 0 k)]
    linarith
  exact ⟨u₀, hu₀_smooth, hu₀_cpt, hu₀_nonneg, hu₀_zero, hrhs_neg⟩

/-- Failure of global classical nonnegativity preservation whenever $d \neq 0$ and some diagonal
diffusion entry satisfies $a_{k,k} > 0$ (even if $A$ and all $\Gamma^i$ are diagonal and $F$ is
quasi-nonpositive): there exists a nonnegative $u_0 \in C_c^\infty(\mathbb{R}^d, \mathbb{R}^N)$
which cannot be extended to any nonnegative classical solution on $[0, \infty)$. -/
theorem not_forall_classical_nonneg_of_diag_pos {d N : ℕ} [NeZero d]
    (A : Matrix (Fin N) (Fin N) ℝ)
    (Γ : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {k : Fin N} (hAkk : 0 < A k k) :
    ¬ (∀ u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N),
        ContDiff ℝ ∞ u₀ → HasCompactSupport u₀ → (∀ x j, 0 ≤ u₀ x j) →
        ∃ u, IsClassicalCubedLaplacianSolution A Γ F u₀ u ∧
          ∀ t ∈ Set.Ici (0 : ℝ), ∀ x j, 0 ≤ u t x j) := by
  intro h
  obtain ⟨u₀, hu₀_smooth, hu₀_cpt, hu₀_nonneg, hu₀_zero, hrhs_neg⟩ :=
    exists_nonneg_bump_cubedLaplacianRHS_neg_of_diag_pos A Γ F hAkk
  obtain ⟨u, hu_sol, hu_nonneg⟩ := h u₀ hu₀_smooth hu₀_cpt hu₀_nonneg
  have hderiv : HasDerivWithinAt (fun s ↦ u s 0 k)
      ((cubedLaplacianRHS A Γ F u₀ 0) k) (Set.Ici (0 : ℝ)) 0 := by
    have hvec := hu_sol.hasDerivWithinAt (le_rfl : (0 : ℝ) ∈ Set.Ici 0) 0
    rw [hu_sol.init_eq] at hvec
    let pk : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) k
    exact pk.hasFDerivAt.comp_hasDerivWithinAt 0 hvec
  have hslope : Tendsto (fun s : ℝ ↦ s⁻¹ * (u s 0 k - u 0 0 k)) (𝓝[>] 0)
      (𝓝 ((cubedLaplacianRHS A Γ F u₀ 0) k)) := by
    have hlim := (hasDerivWithinAt_iff_tendsto_slope'
      (Set.notMem_Ioi.mpr le_rfl)).mp (hderiv.mono Set.Ioi_subset_Ici_self)
    exact hlim.congr (fun s ↦ by simp [slope_def_field, div_eq_inv_mul])
  have h0k : u 0 0 k = 0 := by
    rw [hu_sol.init_eq, hu₀_zero]
    rfl
  rw [h0k] at hslope
  have hnonneg_rhs : 0 ≤ (cubedLaplacianRHS A Γ F u₀ 0) k := by
    refine ge_of_tendsto hslope ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs_pos : 0 < s := hs
    simpa using mul_nonneg (inv_nonneg.mpr hs_pos.le) (hu_nonneg s hs_pos.le 0 k)
  exact hrhs_neg.not_ge hnonneg_rhs

end MaximumPrincipleFailure

end Papers.arxiv_2509_19520
