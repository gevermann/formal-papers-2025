module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Priestley, Petros Wallden, "A
   Practically Scalable Approach to the Closest Vector Problem for Sieving via QAOA with Fixed
   Angles", arXiv:2503.08403, https://arxiv.org/abs/2503.08403, DOI:
   https://doi.org/10.1088/2058-9565/ae4cc6. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Papers.arxiv_2503_08403.QAOA

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Spectral Gap and Operator Exponential Bounds for Adiabatic QAOA

This module provides the spectral and operator-exponential foundations for the unconditional
proof of Farhi–Goldstone–Gutmann's QAOA convergence theorem (Eq. 8, `main.tex:279`) in
`Papers.arxiv_2503_08403.AdiabaticQAOA`:

* Diagonal operators `diagOp e f` in a finite-dimensional orthonormal basis `e`, their algebraic
  rules, adjoints, operator norms, and exponentials (`exp_diagOp`).
* Banach-algebra exponential perturbation (`norm_exp_sub_exp_le`), first-order Trotter step error
  (`norm_trotter_step_le`), and iterated-product telescoping (`norm_iterMul_sub_le`).
* The interpolated Hamiltonian `interpHam C s = (1 - s) B + s H_C`, elementary Perron–Frobenius
  ground-state uniqueness for `s < 1`, Lipschitz continuity of the two lowest eigenvalues, and
  existence of a uniform positive spectral gap `Δ > 0` on `[0, 1 - η]`
  (`exists_uniform_spectral_gap`).
-/

public section

namespace Papers.arxiv_2503_08403

open Matrix Finset Cslib.Quantum

/-! ### Section 1: Diagonal operators in an orthonormal basis -/

private theorem clm_adjoint_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (c : ℂ) (A : E →L[ℂ] E) :
    (c • A).adjoint = starRingEnd ℂ c • A.adjoint :=
  map_smulₛₗ ContinuousLinearMap.adjoint c A

/-- Operator on a finite-dimensional complex inner-product space that is diagonal in an orthonormal
basis `e` with eigenvalues `f`. -/
noncomputable def diagOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {d : ℕ} (e : OrthonormalBasis (Fin d) ℂ E) (f : Fin d → ℂ) : E →L[ℂ] E :=
  ∑ i : Fin d, (f i • innerSL ℂ (e i)).smulRight (e i)

/-- Action of `diagOp e f` on an arbitrary vector `x`. -/
theorem diagOp_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {d : ℕ} (e : OrthonormalBasis (Fin d) ℂ E) (f : Fin d → ℂ) (x : E) :
    diagOp e f x = ∑ i : Fin d, (f i * inner ℂ (e i) x) • e i := by
  simp [diagOp, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

/-- Action of `diagOp e f` on a basis vector `e j`. -/
theorem diagOp_basis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {d : ℕ} (e : OrthonormalBasis (Fin d) ℂ E) (f : Fin d → ℂ) (j : Fin d) :
    diagOp e f (e j) = f j • e j := by
  rw [diagOp_apply, Finset.sum_eq_single j]
  · rw [orthonormal_iff_ite.mp e.orthonormal j j]; simp
  · intro i _ hij
    rw [orthonormal_iff_ite.mp e.orthonormal i j]; simp [hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Extensionality of continuous linear endomorphisms on an orthonormal basis. -/
theorem ext_of_orthonormalBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {d : ℕ} (e : OrthonormalBasis (Fin d) ℂ E)
    {T₁ T₂ : E →L[ℂ] E} (h : ∀ i : Fin d, T₁ (e i) = T₂ (e i)) : T₁ = T₂ := by
  ext x
  rw [← e.sum_repr' x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, h i]

/-- `diagOp e (fun _ => 1)` is the identity operator. -/
theorem diagOp_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {d : ℕ} (e : OrthonormalBasis (Fin d) ℂ E) :
    diagOp e (fun _ => 1) = 1 :=
  ext_of_orthonormalBasis e fun i => by simp [diagOp_basis]

/-- Addition of diagonal operators in the same orthonormal basis. -/
theorem diagOp_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {d : ℕ} (e : OrthonormalBasis (Fin d) ℂ E) (f g : Fin d → ℂ) :
    diagOp e f + diagOp e g = diagOp e (fun i => f i + g i) :=
  ext_of_orthonormalBasis e fun i => by simp [diagOp_basis, add_smul]

/-- Subtraction of diagonal operators in the same orthonormal basis. -/
theorem diagOp_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {d : ℕ} (e : OrthonormalBasis (Fin d) ℂ E) (f g : Fin d → ℂ) :
    diagOp e f - diagOp e g = diagOp e (fun i => f i - g i) :=
  ext_of_orthonormalBasis e fun i => by simp [diagOp_basis, sub_smul]

/-- Scalar multiplication of a diagonal operator. -/
theorem diagOp_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {d : ℕ} (e : OrthonormalBasis (Fin d) ℂ E) (c : ℂ) (f : Fin d → ℂ) :
    c • diagOp e f = diagOp e (fun i => c * f i) :=
  ext_of_orthonormalBasis e fun i => by simp [diagOp_basis, mul_smul]

/-- Product of diagonal operators in the same orthonormal basis. -/
theorem diagOp_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {d : ℕ} (e : OrthonormalBasis (Fin d) ℂ E) (f g : Fin d → ℂ) :
    diagOp e f * diagOp e g = diagOp e (fun i => f i * g i) :=
  ext_of_orthonormalBasis e fun i => by
    change diagOp e f (diagOp e g (e i)) = _
    simp [diagOp_basis, map_smul, smul_smul, mul_comm]

/-- Powers of a diagonal operator. -/
theorem diagOp_pow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {d : ℕ} (e : OrthonormalBasis (Fin d) ℂ E) (f : Fin d → ℂ) (k : ℕ) :
    diagOp e f ^ k = diagOp e (fun i => f i ^ k) := by
  induction k with
  | zero => simpa using (diagOp_one e).symm
  | succ k ih =>
    rw [pow_succ, ih, diagOp_mul]
    congr 1

/-- Adjoint of a diagonal operator conjugates each eigenvalue. -/
theorem diagOp_adjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {d : ℕ} (e : OrthonormalBasis (Fin d) ℂ E) (f : Fin d → ℂ) :
    (diagOp e f).adjoint = diagOp e (fun i => star (f i)) := by
  refine ext_of_orthonormalBasis e fun j => ?_
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right, ← e.sum_repr' x, map_sum, sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, diagOp_basis, diagOp_basis, inner_smul_left, inner_smul_left,
    inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp e.orthonormal i j]
  split_ifs with hij
  · subst hij; simp
  · simp

/-- Parseval identity for linear combinations of an orthonormal basis. -/
theorem norm_sq_sum_smul_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {d : ℕ} (e : OrthonormalBasis (Fin d) ℂ E) (c : Fin d → ℂ) :
    ‖∑ i : Fin d, c i • e i‖ ^ 2 = ∑ i : Fin d, ‖c i‖ ^ 2 := by
  have hinner : ((‖∑ i : Fin d, c i • e i‖ ^ 2 : ℝ) : ℂ) =
      inner ℂ (∑ i : Fin d, c i • e i) (∑ j : Fin d, c j • e j) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hrhs : inner ℂ (∑ i : Fin d, c i • e i) (∑ j : Fin d, c j • e j) =
      ∑ i : Fin d, ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp e.orthonormal i i]
      simp only [↓reduceIte, mul_one, Complex.conj_mul', Complex.ofReal_pow]
    · intro j _ hji
      rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp e.orthonormal i j]
      simp [hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hre := congrArg Complex.re (hinner.trans hrhs)
  simpa only [Complex.ofReal_re, Complex.re_sum] using hre

/-- Parseval identity for the expansion of `x` in an orthonormal basis. -/
theorem norm_sq_eq_sum_inner_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {d : ℕ} (e : OrthonormalBasis (Fin d) ℂ E) (x : E) :
    ‖x‖ ^ 2 = ∑ i : Fin d, ‖inner ℂ (e i) x‖ ^ 2 := by
  conv_lhs => rw [← e.sum_repr' x]
  exact norm_sq_sum_smul_orthonormal e fun i => inner ℂ (e i) x

/-- Squared norm of `diagOp e f x`. -/
theorem norm_diagOp_apply_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {d : ℕ} (e : OrthonormalBasis (Fin d) ℂ E) (f : Fin d → ℂ) (x : E) :
    ‖diagOp e f x‖ ^ 2 = ∑ i : Fin d, ‖f i‖ ^ 2 * ‖inner ℂ (e i) x‖ ^ 2 := by
  rw [diagOp_apply, norm_sq_sum_smul_orthonormal]
  refine Finset.sum_congr rfl fun i _ => by rw [norm_mul, mul_pow]

/-- Operator-norm bound for a diagonal operator. -/
theorem norm_diagOp_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {d : ℕ} (e : OrthonormalBasis (Fin d) ℂ E) (f : Fin d → ℂ) {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ i : Fin d, ‖f i‖ ≤ M) :
    ‖diagOp e f‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x => ?_
  have hsq : ‖diagOp e f x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
    rw [norm_diagOp_apply_sq, mul_pow, norm_sq_eq_sum_inner_orthonormal e x, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) hM).mpr (hf i)
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hM (norm_nonneg x)) hsq

/-- A diagonal operator with unimodular eigenvalues preserves vector norms. -/
theorem norm_diagOp_apply_eq_of_norm_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {d : ℕ} (e : OrthonormalBasis (Fin d) ℂ E)
    (f : Fin d → ℂ) (hf : ∀ i : Fin d, ‖f i‖ = 1) (x : E) :
    ‖diagOp e f x‖ = ‖x‖ := by
  have hsq : ‖diagOp e f x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_diagOp_apply_sq, norm_sq_eq_sum_inner_orthonormal e x]
    refine Finset.sum_congr rfl fun i _ => by rw [hf i, one_pow, one_mul]
  nlinarith [norm_nonneg (diagOp e f x), norm_nonneg x]

/-- Rayleigh quotient of a real-eigenvalue diagonal operator. -/
theorem inner_diagOp_self_re {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {d : ℕ} (e : OrthonormalBasis (Fin d) ℂ E) (f : Fin d → ℝ) (x : E) :
    (inner ℂ x (diagOp e (fun i => (f i : ℂ)) x)).re =
      ∑ i : Fin d, f i * ‖inner ℂ (e i) x‖ ^ 2 := by
  have hinner :
      inner ℂ x (diagOp e (fun i => (f i : ℂ)) x) =
        ∑ i : Fin d, ((f i * ‖inner ℂ (e i) x‖ ^ 2 : ℝ) : ℂ) := by
    rw [diagOp_apply, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, ← inner_conj_symm (e i) x]
    have hmul : (f i : ℂ) * inner ℂ (e i) x * (starRingEnd ℂ) (inner ℂ (e i) x) =
        ((f i * ‖inner ℂ (e i) x‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_assoc, Complex.mul_conj]
      simp only [Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
    simpa [mul_comm] using hmul
  rw [hinner, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _

private theorem exp_apply_of_eigenvector {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E} {v : E} {c : ℂ}
    (hTv : T v = c • v) : NormedSpace.exp T v = Complex.exp c • v := by
  have hpow : ∀ k : ℕ, (T ^ k) v = c ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      change T ((T ^ k) v) = _
      rw [ih, map_smul, hTv, smul_smul, pow_succ']
      rw [mul_comm]
  have hT : HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ • T ^ k) (NormedSpace.exp T) := by
    simpa only [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) T
  have h1 : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ * c ^ k) • v) (NormedSpace.exp T v) := by
    refine ((ContinuousLinearMap.apply ℂ E v).hasSum hT).congr_fun fun k => ?_
    symm
    change ((k.factorial : ℂ)⁻¹ • T ^ k) v = _
    rw [smul_apply, hpow k, smul_smul]
  have hscalar : HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ * c ^ k) (Complex.exp c) := by
    rw [Complex.exp_eq_exp_ℂ]
    simpa only [NormedSpace.expSeries_apply_eq, smul_eq_mul] using
      NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) c
  exact h1.unique (hscalar.smul_const v)

/-- Exponential of a diagonal operator applies `Complex.exp` to each eigenvalue. -/
theorem exp_diagOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {d : ℕ} (e : OrthonormalBasis (Fin d) ℂ E) (f : Fin d → ℂ) :
    NormedSpace.exp (diagOp e f) = diagOp e (fun i => Complex.exp (f i)) :=
  ext_of_orthonormalBasis e fun j => by
    rw [exp_apply_of_eigenvector (diagOp_basis e f j), diagOp_basis]

/-! ### Section 2: Banach-algebra exponential perturbation, Trotter, and product telescoping -/

private theorem pow_sub_pow_eq_sum {R : Type*} [Ring R] (X Y : R) :
    ∀ k : ℕ, X ^ k - Y ^ k = ∑ j ∈ Finset.range k, X ^ j * (X - Y) * Y ^ (k - 1 - j)
  | 0 => by simp
  | k + 1 => by
    have hsplit : X ^ (k + 1) - Y ^ (k + 1) = (X - Y) * Y ^ k + X * (X ^ k - Y ^ k) := by
      rw [pow_succ', pow_succ']; noncomm_ring
    rw [hsplit, pow_sub_pow_eq_sum X Y k, Finset.mul_sum]
    have hshift :
        ∑ j ∈ Finset.range k, X * (X ^ j * (X - Y) * Y ^ (k - 1 - j)) =
          ∑ j ∈ Finset.range k, X ^ (j + 1) * (X - Y) * Y ^ (k - (j + 1)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hidx : k - 1 - j = k - (j + 1) := by omega
      simp only [hidx, pow_succ', mul_assoc]
    rw [hshift, Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, one_mul, add_comm]

private theorem norm_pow_sub_pow_le {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸]
    (X Y : 𝔸) {M : ℝ} (hXM : ‖X‖ ≤ M) (hYM : ‖Y‖ ≤ M) (k : ℕ) :
    ‖X ^ k - Y ^ k‖ ≤ (k : ℝ) * M ^ (k - 1) * ‖X - Y‖ := by
  have hM : 0 ≤ M := le_trans (norm_nonneg X) hXM
  rw [pow_sub_pow_eq_sum X Y k]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ j ∈ Finset.range k, ‖X ^ j * (X - Y) * Y ^ (k - 1 - j)‖
      ≤ ∑ _j ∈ Finset.range k, M ^ (k - 1) * ‖X - Y‖ := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjlt : j < k := Finset.mem_range.mp hj
        have hexp : j + (k - 1 - j) = k - 1 := by omega
        calc
          ‖X ^ j * (X - Y) * Y ^ (k - 1 - j)‖
            ≤ ‖X ^ j‖ * ‖X - Y‖ * ‖Y ^ (k - 1 - j)‖ :=
              (norm_mul_le _ _).trans
                (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ ‖X‖ ^ j * ‖X - Y‖ * ‖Y‖ ^ (k - 1 - j) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_right (norm_pow_le X j) (norm_nonneg _))
                (norm_pow_le Y (k - 1 - j)) (norm_nonneg _) (by positivity)
          _ ≤ M ^ j * ‖X - Y‖ * M ^ (k - 1 - j) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hXM j)
                  (norm_nonneg _))
                (pow_le_pow_left₀ (norm_nonneg _) hYM _) (by positivity) (by positivity)
          _ = M ^ (k - 1) * ‖X - Y‖ := by rw [mul_right_comm, ← pow_add, hexp]
    _ = (k : ℝ) * M ^ (k - 1) * ‖X - Y‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

/-- Perturbation bound for the Banach-algebra exponential:
`‖exp X - exp Y‖ ≤ ‖X - Y‖ * exp (max ‖X‖ ‖Y‖)`. -/
theorem norm_exp_sub_exp_le {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸]
    [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] (X Y : 𝔸) :
    ‖NormedSpace.exp X - NormedSpace.exp Y‖ ≤ ‖X - Y‖ * Real.exp (max ‖X‖ ‖Y‖) := by
  set M : ℝ := max ‖X‖ ‖Y‖
  have hXM : ‖X‖ ≤ M := le_max_left _ _
  have hYM : ‖Y‖ ≤ M := le_max_right _ _
  have hX := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) X
  have hY := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) Y
  have hsub : HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ • (X ^ k - Y ^ k))
      (NormedSpace.exp X - NormedSpace.exp Y) :=
    (hX.sub hY).congr_fun fun k => by simp only [NormedSpace.expSeries_apply_eq, smul_sub]
  have hreal_exp : HasSum (fun m : ℕ => (m.factorial : ℝ)⁻¹ * M ^ m) (Real.exp M) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa only [NormedSpace.expSeries_apply_eq, smul_eq_mul] using
      NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) M
  have hdom : HasSum
      (fun k : ℕ => if k = 0 then (0 : ℝ) else ((k - 1).factorial : ℝ)⁻¹ * M ^ (k - 1) * ‖X - Y‖)
      (‖X - Y‖ * Real.exp M) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, ↓reduceIte, sub_zero, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, Nat.add_sub_cancel]
    simpa only [mul_comm (‖X - Y‖)] using hreal_exp.mul_right ‖X - Y‖
  have hle : ∀ k : ℕ, ‖(k.factorial : ℂ)⁻¹ • (X ^ k - Y ^ k)‖ ≤
      if k = 0 then 0 else ((k - 1).factorial : ℝ)⁻¹ * M ^ (k - 1) * ‖X - Y‖ := by
    intro k
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, norm_smul, norm_inv,
        Complex.norm_natCast]
      have hm1 : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      calc
        ((m + 1).factorial : ℝ)⁻¹ * ‖X ^ (m + 1) - Y ^ (m + 1)‖
          ≤ ((m + 1).factorial : ℝ)⁻¹ * (((m + 1 : ℕ) : ℝ) * M ^ m * ‖X - Y‖) :=
            mul_le_mul_of_nonneg_left (norm_pow_sub_pow_le X Y hXM hYM (m + 1)) (by positivity)
        _ = (m.factorial : ℝ)⁻¹ * M ^ m * ‖X - Y‖ := by
            rw [hm1, mul_inv]
            have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hne]
  have hnorm_sum : Summable fun k : ℕ => ‖(k.factorial : ℂ)⁻¹ • (X ^ k - Y ^ k)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hdom.summable
  calc
    ‖NormedSpace.exp X - NormedSpace.exp Y‖
      = ‖∑' k : ℕ, (k.factorial : ℂ)⁻¹ • (X ^ k - Y ^ k)‖ := by rw [hsub.tsum_eq]
    _ ≤ ∑' k : ℕ, ‖(k.factorial : ℂ)⁻¹ • (X ^ k - Y ^ k)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ, (if k = 0 then 0 else ((k - 1).factorial : ℝ)⁻¹ * M ^ (k - 1) * ‖X - Y‖) :=
        hnorm_sum.tsum_le_tsum hle hdom.summable
    _ = ‖X - Y‖ * Real.exp M := hdom.tsum_eq

private theorem norm_exp_le {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸]
    [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] (X : 𝔸) :
    ‖NormedSpace.exp X‖ ≤ Real.exp ‖X‖ := by
  have hX : HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ • X ^ k) (NormedSpace.exp X) := by
    simpa only [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) X
  have hreal : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ * ‖X‖ ^ k) (Real.exp ‖X‖) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa only [NormedSpace.expSeries_apply_eq, smul_eq_mul] using
      NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) ‖X‖
  have hle : ∀ k : ℕ, ‖(k.factorial : ℂ)⁻¹ • X ^ k‖ ≤ (k.factorial : ℝ)⁻¹ * ‖X‖ ^ k := by
    intro k
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_pow_le X k) (by positivity)
  have hnorm_sum : Summable fun k : ℕ => ‖(k.factorial : ℂ)⁻¹ • X ^ k‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hreal.summable
  calc
    ‖NormedSpace.exp X‖
      = ‖∑' k : ℕ, (k.factorial : ℂ)⁻¹ • X ^ k‖ := by rw [hX.tsum_eq]
    _ ≤ ∑' k : ℕ, ‖(k.factorial : ℂ)⁻¹ • X ^ k‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * ‖X‖ ^ k := hnorm_sum.tsum_le_tsum hle hreal.summable
    _ = Real.exp ‖X‖ := hreal.tsum_eq

private theorem norm_exp_sub_one_sub_le {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸]
    [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] (X : 𝔸) :
    ‖NormedSpace.exp X - 1 - X‖ ≤ ‖X‖ ^ 2 * Real.exp ‖X‖ := by
  have hX : HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ • X ^ k) (NormedSpace.exp X) := by
    simpa only [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) X
  have htail : HasSum (fun k : ℕ => ((k + 2).factorial : ℂ)⁻¹ • X ^ (k + 2))
      (NormedSpace.exp X - 1 - X) := by
    have h2 := (hasSum_nat_add_iff' 2).mpr hX
    have hsum2 : ∑ i ∈ Finset.range 2, (i.factorial : ℂ)⁻¹ • X ^ i = 1 + X := by
      simp [Finset.sum_range_succ]
    rw [hsum2, sub_add_eq_sub_sub] at h2
    exact h2
  have hreal : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ * ‖X‖ ^ k * ‖X‖ ^ 2)
      (‖X‖ ^ 2 * Real.exp ‖X‖) := by
    have h0 : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ * ‖X‖ ^ k) (Real.exp ‖X‖) := by
      rw [Real.exp_eq_exp_ℝ]
      simpa only [NormedSpace.expSeries_apply_eq, smul_eq_mul] using
        NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) ‖X‖
    simpa only [mul_comm (‖X‖ ^ 2)] using h0.mul_right (‖X‖ ^ 2)
  have hle : ∀ k : ℕ, ‖((k + 2).factorial : ℂ)⁻¹ • X ^ (k + 2)‖ ≤
      (k.factorial : ℝ)⁻¹ * ‖X‖ ^ k * ‖X‖ ^ 2 := by
    intro k
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hfac : (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : k ≤ k + 2)
    have hinv : ((k + 2).factorial : ℝ)⁻¹ ≤ (k.factorial : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) hfac
    calc
      ((k + 2).factorial : ℝ)⁻¹ * ‖X ^ (k + 2)‖
        ≤ (k.factorial : ℝ)⁻¹ * ‖X‖ ^ (k + 2) :=
          mul_le_mul hinv (norm_pow_le X (k + 2)) (norm_nonneg _) (by positivity)
      _ = (k.factorial : ℝ)⁻¹ * ‖X‖ ^ k * ‖X‖ ^ 2 := by rw [pow_add]; ring
  have hnorm_sum : Summable fun k : ℕ => ‖((k + 2).factorial : ℂ)⁻¹ • X ^ (k + 2)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hreal.summable
  calc
    ‖NormedSpace.exp X - 1 - X‖
      = ‖∑' k : ℕ, ((k + 2).factorial : ℂ)⁻¹ • X ^ (k + 2)‖ := by rw [htail.tsum_eq]
    _ ≤ ∑' k : ℕ, ‖((k + 2).factorial : ℂ)⁻¹ • X ^ (k + 2)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * ‖X‖ ^ k * ‖X‖ ^ 2 :=
        hnorm_sum.tsum_le_tsum hle hreal.summable
    _ = ‖X‖ ^ 2 * Real.exp ‖X‖ := hreal.tsum_eq

/-- First-order Lie–Trotter step error in any complex Banach algebra. -/
theorem norm_trotter_step_le {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸]
    [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] (X Y : 𝔸) :
    ‖NormedSpace.exp X * NormedSpace.exp Y - NormedSpace.exp (X + Y)‖ ≤
      (‖X‖ + ‖Y‖) ^ 2 * (1 + (2 + (‖X‖ + ‖Y‖)) * Real.exp (‖X‖ + ‖Y‖) +
        Real.exp (2 * (‖X‖ + ‖Y‖))) := by
  set s : ℝ := ‖X‖ + ‖Y‖
  set rX : 𝔸 := NormedSpace.exp X - 1 - X
  set rY : 𝔸 := NormedSpace.exp Y - 1 - Y
  set rXY : 𝔸 := NormedSpace.exp (X + Y) - 1 - (X + Y)
  have hsX : ‖X‖ ≤ s := le_add_of_nonneg_right (norm_nonneg Y)
  have hsY : ‖Y‖ ≤ s := le_add_of_nonneg_left (norm_nonneg X)
  have hsXY : ‖X + Y‖ ≤ s := norm_add_le X Y
  have hident :
      NormedSpace.exp X * NormedSpace.exp Y - NormedSpace.exp (X + Y) =
        X * Y + (1 + X) * rY + rX * NormedSpace.exp Y - rXY := by
    have h1 : NormedSpace.exp X = 1 + X + rX := by simp [rX]
    have h2 : NormedSpace.exp Y = 1 + Y + rY := by simp [rY]
    have h3 : NormedSpace.exp (X + Y) = 1 + (X + Y) + rXY := by simp [rXY]
    conv_lhs => rw [h1, h3]
    calc
      (1 + X + rX) * NormedSpace.exp Y - (1 + (X + Y) + rXY)
        = (1 + X) * (1 + Y + rY) + rX * NormedSpace.exp Y - (1 + (X + Y) + rXY) := by
          rw [← h2]; noncomm_ring
      _ = X * Y + (1 + X) * rY + rX * NormedSpace.exp Y - rXY := by noncomm_ring
  have hrX : ‖rX‖ ≤ s ^ 2 * Real.exp s :=
    (norm_exp_sub_one_sub_le X).trans
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hsX 2) (Real.exp_le_exp.mpr hsX)
        (Real.exp_pos _).le (by positivity))
  have hrY : ‖rY‖ ≤ s ^ 2 * Real.exp s :=
    (norm_exp_sub_one_sub_le Y).trans
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hsY 2) (Real.exp_le_exp.mpr hsY)
        (Real.exp_pos _).le (by positivity))
  have hrXY : ‖rXY‖ ≤ s ^ 2 * Real.exp s :=
    (norm_exp_sub_one_sub_le (X + Y)).trans
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hsXY 2) (Real.exp_le_exp.mpr hsXY)
        (Real.exp_pos _).le (by positivity))
  have h1X : ‖(1 : 𝔸) + X‖ ≤ 1 + s :=
    (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have hexpY : ‖NormedSpace.exp Y‖ ≤ Real.exp s :=
    (norm_exp_le Y).trans (Real.exp_le_exp.mpr hsY)
  have hXY : ‖X * Y‖ ≤ s ^ 2 := by
    calc
      ‖X * Y‖ ≤ ‖X‖ * ‖Y‖ := norm_mul_le X Y
      _ ≤ s * s := mul_le_mul hsX hsY (norm_nonneg _) (by positivity)
      _ = s ^ 2 := (sq s).symm
  have ht2 : ‖(1 + X) * rY‖ ≤ (1 + s) * (s ^ 2 * Real.exp s) :=
    (norm_mul_le _ _).trans (mul_le_mul h1X hrY (norm_nonneg _) (by positivity))
  have ht3 : ‖rX * NormedSpace.exp Y‖ ≤ s ^ 2 * Real.exp (2 * s) := by
    calc
      ‖rX * NormedSpace.exp Y‖ ≤ ‖rX‖ * ‖NormedSpace.exp Y‖ := norm_mul_le _ _
      _ ≤ (s ^ 2 * Real.exp s) * Real.exp s :=
          mul_le_mul hrX hexpY (norm_nonneg _) (by positivity)
      _ = s ^ 2 * Real.exp (2 * s) := by rw [mul_assoc, ← Real.exp_add, two_mul]
  rw [hident]
  have htri :
      ‖X * Y + (1 + X) * rY + rX * NormedSpace.exp Y - rXY‖ ≤
        ‖X * Y‖ + ‖(1 + X) * rY‖ + ‖rX * NormedSpace.exp Y‖ + ‖rXY‖ := by
    calc
      ‖X * Y + (1 + X) * rY + rX * NormedSpace.exp Y - rXY‖
        ≤ ‖X * Y + (1 + X) * rY + rX * NormedSpace.exp Y‖ + ‖rXY‖ := norm_sub_le _ _
      _ ≤ (‖X * Y + (1 + X) * rY‖ + ‖rX * NormedSpace.exp Y‖) + ‖rXY‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ ((‖X * Y‖ + ‖(1 + X) * rY‖) + ‖rX * NormedSpace.exp Y‖) + ‖rXY‖ := by
          gcongr; exact norm_add_le _ _
  calc
    ‖X * Y + (1 + X) * rY + rX * NormedSpace.exp Y - rXY‖
      ≤ s ^ 2 + (1 + s) * (s ^ 2 * Real.exp s) + s ^ 2 * Real.exp (2 * s) + s ^ 2 * Real.exp s :=
        by linarith
    _ = s ^ 2 * (1 + (2 + s) * Real.exp s + Real.exp (2 * s)) := by ring

/-- Left-ordered iterated product `A (M - 1) * ⋯ * A 0`. -/
def iterMul {R : Type*} [Monoid R] (A : ℕ → R) : ℕ → R
  | 0 => 1
  | M + 1 => A M * iterMul A M

@[simp]
theorem iterMul_zero {R : Type*} [Monoid R] (A : ℕ → R) : iterMul A 0 = 1 := by rfl

theorem iterMul_succ {R : Type*} [Monoid R] (A : ℕ → R) (M : ℕ) :
    iterMul A (M + 1) = A M * iterMul A M := by rfl

/-- Telescoping perturbation bound for products of contractions:
`‖∏ A_k - ∏ B_k‖ ≤ ∑ ‖A_k - B_k‖`. -/
theorem norm_iterMul_sub_le {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸]
    (A B : ℕ → 𝔸) (hA : ∀ k, ‖A k‖ ≤ 1) (hB : ∀ k, ‖B k‖ ≤ 1) :
    ∀ M : ℕ, ‖iterMul A M - iterMul B M‖ ≤ ∑ k ∈ Finset.range M, ‖A k - B k‖
  | 0 => by simp
  | M + 1 => by
    have hPB : ‖iterMul B M‖ ≤ 1 := by
      induction M with
      | zero => simp
      | succ m ih =>
        rw [iterMul_succ]
        calc
          ‖B m * iterMul B m‖ ≤ ‖B m‖ * ‖iterMul B m‖ := norm_mul_le _ _
          _ ≤ 1 * 1 := mul_le_mul (hB m) ih (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    rw [iterMul_succ, iterMul_succ, Finset.sum_range_succ]
    have hsplit : A M * iterMul A M - B M * iterMul B M =
        A M * (iterMul A M - iterMul B M) + (A M - B M) * iterMul B M := by noncomm_ring
    rw [hsplit]
    calc
      ‖A M * (iterMul A M - iterMul B M) + (A M - B M) * iterMul B M‖
        ≤ ‖A M * (iterMul A M - iterMul B M)‖ + ‖(A M - B M) * iterMul B M‖ := norm_add_le _ _
      _ ≤ ‖A M‖ * ‖iterMul A M - iterMul B M‖ + ‖A M - B M‖ * ‖iterMul B M‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ 1 * ‖iterMul A M - iterMul B M‖ + ‖A M - B M‖ * 1 :=
          add_le_add (mul_le_mul_of_nonneg_right (hA M) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hPB (norm_nonneg _))
      _ = ‖iterMul A M - iterMul B M‖ + ‖A M - B M‖ := by ring
      _ ≤ (∑ k ∈ Finset.range M, ‖A k - B k‖) + ‖A M - B M‖ := by
          gcongr; exact norm_iterMul_sub_le A B hA hB M

/-! ### Section 3: Interpolated Hamiltonian, Perron–Frobenius uniqueness, and spectral gap -/

/-- The adiabatic interpolation Hamiltonian `H(s) = (1 - s) B + s H_C` on `n`-qubit states. -/
noncomputable def interpHam {n : ℕ} (C : (Fin n → Bool) → ℝ) (s : ℝ) :
    EuclideanSpace ℂ (Fin n → Bool) →L[ℂ] EuclideanSpace ℂ (Fin n → Bool) :=
  ((1 - s : ℝ) : ℂ) • toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerHamiltonian n) +
    (s : ℂ) • toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (costHamiltonian C)

/-- Driving difference operator `D = H_C - B`. -/
noncomputable def diffHam {n : ℕ} (C : (Fin n → Bool) → ℝ) :
    EuclideanSpace ℂ (Fin n → Bool) →L[ℂ] EuclideanSpace ℂ (Fin n → Bool) :=
  toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (costHamiltonian C) -
    toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerHamiltonian n)

/-- `interpHam C 0` equals the mixer Hamiltonian `B`. -/
theorem interpHam_zero {n : ℕ} (C : (Fin n → Bool) → ℝ) :
    interpHam C 0 = toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerHamiltonian n) := by
  simp [interpHam]

/-- `interpHam C s` is self-adjoint for every real `s`. -/
theorem interpHam_adjoint {n : ℕ} (C : (Fin n → Bool) → ℝ) (s : ℝ) :
    (interpHam C s).adjoint = interpHam C s := by
  rw [interpHam, map_add, clm_adjoint_smul, clm_adjoint_smul, Matrix.adjoint_toEuclideanCLM,
    Matrix.adjoint_toEuclideanCLM, (mixerHamiltonian_isHermitian n).eq,
    (costHamiltonian_isHermitian C).eq]
  simp

/-- `diffHam C` is self-adjoint. -/
theorem diffHam_adjoint {n : ℕ} (C : (Fin n → Bool) → ℝ) :
    (diffHam C).adjoint = diffHam C := by
  rw [diffHam, map_sub, Matrix.adjoint_toEuclideanCLM, Matrix.adjoint_toEuclideanCLM,
    (costHamiltonian_isHermitian C).eq, (mixerHamiltonian_isHermitian n).eq]

/-- `interpHam C s` is a symmetric linear operator. -/
theorem interpHam_isSymmetric {n : ℕ} (C : (Fin n → Bool) → ℝ) (s : ℝ) :
    (interpHam C s).toLinearMap.IsSymmetric := by
  intro x y
  change inner ℂ (interpHam C s x) y = inner ℂ x (interpHam C s y)
  rw [← ContinuousLinearMap.adjoint_inner_right, interpHam_adjoint]

/-- Difference of interpolated Hamiltonians: `H(s₂) - H(s₁) = (s₂ - s₁) • (H_C - B)`. -/
theorem interpHam_sub {n : ℕ} (C : (Fin n → Bool) → ℝ) (s₁ s₂ : ℝ) :
    interpHam C s₂ - interpHam C s₁ = ((s₂ - s₁ : ℝ) : ℂ) • diffHam C := by
  rw [interpHam, interpHam, diffHam]
  simp only [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, smul_sub]
  abel

/-- Operator norm bound for `interpHam C s` when `s ∈ [0, 1]`. -/
theorem norm_interpHam_le {n : ℕ} (C : (Fin n → Bool) → ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖interpHam C s‖ ≤
      ‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerHamiltonian n)‖ +
        ‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (costHamiltonian C)‖ := by
  rw [interpHam]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    nlinarith [norm_nonneg (toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerHamiltonian n))]
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
    nlinarith [norm_nonneg (toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (costHamiltonian C))]

/-- Linear-combination formula for `interpHam C s`. -/
theorem interpHam_eq_add {n : ℕ} (C : (Fin n → Bool) → ℝ) (s : ℝ) :
    interpHam C s =
      ((1 - s : ℝ) : ℂ) • toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerHamiltonian n) +
        (s : ℂ) • toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (costHamiltonian C) := by
  rfl

/-- Coordinatewise action of `interpHam C s` on an `n`-qubit state vector. -/
theorem interpHam_apply_ofLp {n : ℕ} (C : (Fin n → Bool) → ℝ) (s : ℝ)
    (ψ : EuclideanSpace ℂ (Fin n → Bool)) (z : Fin n → Bool) :
    (interpHam C s ψ).ofLp z =
      (s : ℂ) * (C z : ℂ) * ψ.ofLp z -
        (((1 - s) / 2 : ℝ) : ℂ) * ∑ j : Fin n, ψ.ofLp (z + Pi.single j true) := by
  rw [interpHam, add_apply, smul_apply, smul_apply, WithLp.ofLp_add, Pi.add_apply,
    WithLp.ofLp_smul, WithLp.ofLp_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    toEuclideanCLM_costHamiltonian_ofLp, toEuclideanCLM_mixerHamiltonian_ofLp]
  push_cast
  ring

/-- Explicit quadratic form of `interpHam C s`. -/
theorem inner_interpHam_re {n : ℕ} (C : (Fin n → Bool) → ℝ) (s : ℝ)
    (ψ : EuclideanSpace ℂ (Fin n → Bool)) :
    (inner ℂ ψ (interpHam C s ψ)).re =
      s * (∑ z : Fin n → Bool, C z * ‖ψ.ofLp z‖ ^ 2) -
        ((1 - s) / 2) *
          ∑ z : Fin n → Bool, ∑ j : Fin n,
            (starRingEnd ℂ (ψ.ofLp z) * ψ.ofLp (z + Pi.single j true)).re := by
  rw [PiLp.inner_apply, Complex.re_sum]
  have hterm : ∀ z : Fin n → Bool,
      (inner ℂ (ψ.ofLp z) ((interpHam C s ψ).ofLp z)).re =
        s * (C z * ‖ψ.ofLp z‖ ^ 2) -
          ((1 - s) / 2) * ∑ j : Fin n,
            (starRingEnd ℂ (ψ.ofLp z) * ψ.ofLp (z + Pi.single j true)).re := by
    intro z
    rw [interpHam_apply_ofLp, RCLike.inner_apply]
    have hsplit :
        ((s : ℂ) * (C z : ℂ) * ψ.ofLp z -
            (((1 - s) / 2 : ℝ) : ℂ) * ∑ j : Fin n, ψ.ofLp (z + Pi.single j true)) *
          starRingEnd ℂ (ψ.ofLp z) =
        ((s * C z : ℝ) : ℂ) * (ψ.ofLp z * starRingEnd ℂ (ψ.ofLp z)) -
          (((1 - s) / 2 : ℝ) : ℂ) *
            ∑ j : Fin n, starRingEnd ℂ (ψ.ofLp z) * ψ.ofLp (z + Pi.single j true) := by
      have hsum :
          (∑ j : Fin n, ψ.ofLp (z + Pi.single j true)) * starRingEnd ℂ (ψ.ofLp z) =
            ∑ j : Fin n, starRingEnd ℂ (ψ.ofLp z) * ψ.ofLp (z + Pi.single j true) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [sub_mul, mul_assoc ((((1 - s) / 2 : ℝ) : ℂ)), hsum]
      push_cast
      ring
    rw [hsplit, Complex.sub_re, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [Complex.re_ofReal_mul, Complex.ofReal_re, Complex.re_sum]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Entrywise modulus vector `|ψ|` with `(|ψ|)_z = ‖ψ_z‖`. -/
private noncomputable def absVec {n : ℕ} (ψ : EuclideanSpace ℂ (Fin n → Bool)) :
    EuclideanSpace ℂ (Fin n → Bool) :=
  WithLp.toLp 2 fun z => (‖ψ.ofLp z‖ : ℂ)

private theorem norm_absVec {n : ℕ} (ψ : EuclideanSpace ℂ (Fin n → Bool)) :
    ‖absVec ψ‖ = ‖ψ‖ := by
  have hsq : ‖absVec ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun z _ => by simp [absVec]
  nlinarith [norm_nonneg (absVec ψ), norm_nonneg ψ]

private theorem inner_interpHam_absVec_le {n : ℕ} (C : (Fin n → Bool) → ℝ) {s : ℝ} (hs : s < 1)
    (ψ : EuclideanSpace ℂ (Fin n → Bool)) :
    (inner ℂ (absVec ψ) (interpHam C s (absVec ψ))).re ≤ (inner ℂ ψ (interpHam C s ψ)).re := by
  rw [inner_interpHam_re, inner_interpHam_re]
  have hdiag : ∑ z : Fin n → Bool, C z * ‖(absVec ψ).ofLp z‖ ^ 2 =
      ∑ z : Fin n → Bool, C z * ‖ψ.ofLp z‖ ^ 2 :=
    Finset.sum_congr rfl fun z _ => by simp [absVec]
  rw [hdiag]
  have hcoeff : 0 < (1 - s) / 2 := by linarith
  have hoff :
      ∑ z : Fin n → Bool, ∑ j : Fin n,
          (starRingEnd ℂ (ψ.ofLp z) * ψ.ofLp (z + Pi.single j true)).re ≤
        ∑ z : Fin n → Bool, ∑ j : Fin n,
          (starRingEnd ℂ ((absVec ψ).ofLp z) * (absVec ψ).ofLp (z + Pi.single j true)).re := by
    refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun j _ => ?_
    have hre_le := Complex.re_le_norm (starRingEnd ℂ (ψ.ofLp z) * ψ.ofLp (z + Pi.single j true))
    rw [norm_mul, RCLike.norm_conj] at hre_le
    simpa [absVec] using hre_le
  nlinarith

/-- Hypercube connectivity: any predicate on `{0, 1}^n` invariant under single-bit flips that
holds at one bitstring holds everywhere. -/
private theorem forall_of_bitflip_invariant {n : ℕ} (P : (Fin n → Bool) → Prop)
    (hstep : ∀ (z : Fin n → Bool) (j : Fin n), P z → P (z + Pi.single j true))
    {z₀ : Fin n → Bool} (hz₀ : P z₀) : ∀ z : Fin n → Bool, P z := by
  have hdiff : ∀ (k : ℕ) (z : Fin n → Bool),
      (Finset.univ.filter fun j : Fin n => z j ≠ z₀ j).card = k → P z := by
    intro k
    induction k with
    | zero =>
      intro z hk
      have heq : z = z₀ := by
        funext j
        by_contra hne
        have hmem : j ∈ Finset.univ.filter fun i : Fin n => z i ≠ z₀ i := by simp [hne]
        have hpos : 0 < (Finset.univ.filter fun i : Fin n => z i ≠ z₀ i).card :=
          Finset.card_pos.mpr ⟨j, hmem⟩
        omega
      rwa [heq]
    | succ k ih =>
      intro z hk
      have hne : (Finset.univ.filter fun j : Fin n => z j ≠ z₀ j).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨j, hj⟩ := hne
      have hj_diff : z j ≠ z₀ j := (Finset.mem_filter.mp hj).2
      let e_j : Fin n → Bool := Pi.single j true
      let z' : Fin n → Bool := z + e_j
      have hcard' : (Finset.univ.filter fun i : Fin n => z' i ≠ z₀ i).card = k := by
        have hset :
            (Finset.univ.filter fun i : Fin n => z' i ≠ z₀ i) =
              (Finset.univ.filter fun i : Fin n => z i ≠ z₀ i).erase j := by
          ext i
          by_cases hij : i = j
          · subst hij
            have hflip : z' i = z₀ i := by
              have he1 : e_j i = true := Pi.single_eq_same (M := fun _ : Fin n => Bool) i true
              have hz'i : z' i = z i + true := by change z i + e_j i = _; rw [he1]
              rw [hz'i]
              cases h1 : z i <;> cases h2 : z₀ i
              · exact absurd (h1.trans h2.symm) hj_diff
              · decide
              · decide
              · exact absurd (h1.trans h2.symm) hj_diff
            simp [hflip]
          · have hsame : z' i = z i := by
              have he0 : e_j i = 0 := Pi.single_eq_of_ne (M := fun _ : Fin n => Bool) hij true
              change z i + e_j i = z i
              rw [he0, add_zero]
            simp [hsame, hij]
        rw [hset, Finset.card_erase_of_mem hj, hk]
        omega
      have hz' : P z' := ih z' hcard'
      have hback : z' + e_j = z := by
        funext i
        by_cases hij : i = j
        · subst hij
          have he1 : e_j i = true := Pi.single_eq_same (M := fun _ : Fin n => Bool) i true
          change (z i + e_j i) + e_j i = z i
          rw [he1]; cases z i <;> decide
        · have he0 : e_j i = 0 := Pi.single_eq_of_ne (M := fun _ : Fin n => Bool) hij true
          change (z i + e_j i) + e_j i = z i
          rw [he0, add_zero, add_zero]
      rw [← hback]
      exact hstep z' j hz'
  intro z
  exact hdiff _ z rfl

private theorem finrank_qubitSpace (n : ℕ) :
    Module.finrank ℂ (EuclideanSpace ℂ (Fin n → Bool)) = 2 ^ n := by
  rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Lowest eigenvalue index `2^n - 1` under Mathlib's `Antitone` eigenvalue ordering. -/
def groundIdx (n : ℕ) : Fin (2 ^ n) :=
  ⟨2 ^ n - 1, Nat.sub_lt (pow_pos (by omega : 0 < 2) n) one_pos⟩

/-- Second-lowest eigenvalue index `2^n - 2` when `n ≥ 1`. -/
def firstExcitedIdx {n : ℕ} (hn : 1 ≤ n) : Fin (2 ^ n) :=
  ⟨2 ^ n - 2, by
    have h2 : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
    omega⟩

/-- Every index distinct from `groundIdx n` is at most `firstExcitedIdx hn`. -/
theorem le_firstExcitedIdx_of_ne_groundIdx {n : ℕ} (hn : 1 ≤ n) {i : Fin (2 ^ n)}
    (hi : i ≠ groundIdx n) : i ≤ firstExcitedIdx hn := by
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  have hne : i.val ≠ 2 ^ n - 1 := fun h => hi (Fin.ext h)
  change i.val ≤ 2 ^ n - 2
  omega

/-- Orthonormal eigenbasis of `interpHam C s`. -/
noncomputable def hamBasis {n : ℕ} (C : (Fin n → Bool) → ℝ) (s : ℝ) :
    OrthonormalBasis (Fin (2 ^ n)) ℂ (EuclideanSpace ℂ (Fin n → Bool)) :=
  (interpHam_isSymmetric C s).eigenvectorBasis (finrank_qubitSpace n)

/-- Descending eigenvalues of `interpHam C s`. -/
noncomputable def hamEigs {n : ℕ} (C : (Fin n → Bool) → ℝ) (s : ℝ) : Fin (2 ^ n) → ℝ :=
  (interpHam_isSymmetric C s).eigenvalues (finrank_qubitSpace n)

/-- Ground eigenvalue `λ_0(s)` of `interpHam C s`. -/
noncomputable def groundEnergy {n : ℕ} (C : (Fin n → Bool) → ℝ) (s : ℝ) : ℝ :=
  hamEigs C s (groundIdx n)

/-- First excited eigenvalue `λ_1(s)` of `interpHam C s` (for `n ≥ 1`). -/
noncomputable def firstExcitedEnergy {n : ℕ} (hn : 1 ≤ n) (C : (Fin n → Bool) → ℝ)
    (s : ℝ) : ℝ :=
  hamEigs C s (firstExcitedIdx hn)

/-- `groundEnergy C s` equals `hamEigs C s (groundIdx n)`. -/
theorem groundEnergy_eq_hamEigs {n : ℕ} (C : (Fin n → Bool) → ℝ) (s : ℝ) :
    groundEnergy C s = hamEigs C s (groundIdx n) := by rfl

/-- Eigenvector equation on the spectral eigenbasis `hamBasis C s`. -/
theorem interpHam_hamBasis {n : ℕ} (C : (Fin n → Bool) → ℝ) (s : ℝ) (i : Fin (2 ^ n)) :
    interpHam C s (hamBasis C s i) = (hamEigs C s i : ℂ) • hamBasis C s i :=
  (interpHam_isSymmetric C s).apply_eigenvectorBasis (finrank_qubitSpace n) i

/-- `hamEigs C s` is antitone. -/
theorem hamEigs_antitone {n : ℕ} (C : (Fin n → Bool) → ℝ) (s : ℝ) :
    Antitone (hamEigs C s) :=
  (interpHam_isSymmetric C s).eigenvalues_antitone (finrank_qubitSpace n)

/-- Spectral diagonalization of `interpHam C s`. -/
theorem interpHam_eq_diagOp {n : ℕ} (C : (Fin n → Bool) → ℝ) (s : ℝ) :
    interpHam C s = diagOp (hamBasis C s) (fun i => (hamEigs C s i : ℂ)) :=
  ext_of_orthonormalBasis (hamBasis C s) fun i => by
    rw [diagOp_basis, interpHam_hamBasis]

/-- Every eigenvalue of `interpHam C s` is at least `groundEnergy C s`. -/
theorem groundEnergy_le_hamEigs {n : ℕ} (C : (Fin n → Bool) → ℝ) (s : ℝ)
    (i : Fin (2 ^ n)) : groundEnergy C s ≤ hamEigs C s i := by
  refine hamEigs_antitone C s ?_
  change i.val ≤ 2 ^ n - 1
  omega

/-- Rayleigh-Ritz lower bound for `interpHam C s`. -/
theorem groundEnergy_mul_norm_sq_le {n : ℕ} (C : (Fin n → Bool) → ℝ) (s : ℝ)
    (ψ : EuclideanSpace ℂ (Fin n → Bool)) :
    groundEnergy C s * ‖ψ‖ ^ 2 ≤ (inner ℂ ψ (interpHam C s ψ)).re := by
  rw [interpHam_eq_diagOp, inner_diagOp_self_re,
    norm_sq_eq_sum_inner_orthonormal (hamBasis C s) ψ, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (groundEnergy_le_hamEigs C s i) (sq_nonneg _)

private theorem interpHam_eq_groundEnergy_smul_of_rayleigh {n : ℕ} (C : (Fin n → Bool) → ℝ)
    (s : ℝ) {ψ : EuclideanSpace ℂ (Fin n → Bool)}
    (hray : (inner ℂ ψ (interpHam C s ψ)).re = groundEnergy C s * ‖ψ‖ ^ 2) :
    interpHam C s ψ = (groundEnergy C s : ℂ) • ψ := by
  rw [interpHam_eq_diagOp, inner_diagOp_self_re,
    norm_sq_eq_sum_inner_orthonormal (hamBasis C s) ψ, Finset.mul_sum] at hray
  have hsum0 : ∑ i : Fin (2 ^ n),
      (hamEigs C s i - groundEnergy C s) * ‖inner ℂ (hamBasis C s i) ψ‖ ^ 2 = 0 := by
    have hsub :
        (∑ i : Fin (2 ^ n), hamEigs C s i * ‖inner ℂ (hamBasis C s i) ψ‖ ^ 2) -
          (∑ i : Fin (2 ^ n), groundEnergy C s * ‖inner ℂ (hamBasis C s i) ψ‖ ^ 2) = 0 := by
      linarith
    rw [← Finset.sum_sub_distrib] at hsub
    convert hsub using 2 with i
    ring
  have hterm0 : ∀ i : Fin (2 ^ n),
      (hamEigs C s i - groundEnergy C s) * ‖inner ℂ (hamBasis C s i) ψ‖ ^ 2 = 0 := by
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (sub_nonneg.mpr (groundEnergy_le_hamEigs C s j)) (sq_nonneg _)).mp hsum0 i
      (Finset.mem_univ i)
  rw [interpHam_eq_diagOp, diagOp_apply]
  conv_rhs => rw [← (hamBasis C s).sum_repr' ψ]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul]
  rcases mul_eq_zero.mp (hterm0 i) with heig | hcoef
  · rw [sub_eq_zero.mp heig]
  · have hc : inner ℂ (hamBasis C s i) ψ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hcoef)
    simp [hc]

private theorem perron_frobenius_ground_state {n : ℕ} (C : (Fin n → Bool) → ℝ) {s : ℝ}
    (hs : s < 1) {ψ : EuclideanSpace ℂ (Fin n → Bool)} (hψ0 : ψ ≠ 0)
    (heig : interpHam C s ψ = (groundEnergy C s : ℂ) • ψ) :
    (∀ z : Fin n → Bool, 0 < ‖ψ.ofLp z‖) ∧ ∃ u : ℂ, u ≠ 0 ∧ ψ = u • absVec ψ := by
  have hray_ψ : (inner ℂ ψ (interpHam C s ψ)).re = groundEnergy C s * ‖ψ‖ ^ 2 := by
    rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K]
    change ((groundEnergy C s : ℂ) * (‖ψ‖ : ℂ) ^ 2).re = _
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hray_abs_le : (inner ℂ (absVec ψ) (interpHam C s (absVec ψ))).re ≤
      groundEnergy C s * ‖absVec ψ‖ ^ 2 := by
    rw [norm_absVec, ← hray_ψ]
    exact inner_interpHam_absVec_le C hs ψ
  have hray_abs_eq : (inner ℂ (absVec ψ) (interpHam C s (absVec ψ))).re =
      groundEnergy C s * ‖absVec ψ‖ ^ 2 :=
    le_antisymm hray_abs_le (groundEnergy_mul_norm_sq_le C s (absVec ψ))
  have habs_eig : interpHam C s (absVec ψ) = (groundEnergy C s : ℂ) • absVec ψ :=
    interpHam_eq_groundEnergy_smul_of_rayleigh C s hray_abs_eq
  have hpos_all : ∀ z : Fin n → Bool, 0 < ‖ψ.ofLp z‖ := by
    by_contra hnot
    push Not at hnot
    obtain ⟨z₀, hz₀⟩ := hnot
    have hz₀_zero : ‖ψ.ofLp z₀‖ = 0 := le_antisymm hz₀ (norm_nonneg _)
    have hall_zero : ∀ z : Fin n → Bool, ‖ψ.ofLp z‖ = 0 := by
      refine forall_of_bitflip_invariant (fun z => ‖ψ.ofLp z‖ = 0) ?_ hz₀_zero
      intro z j hz
      have hcoord := congrArg Complex.re (congrFun (congrArg WithLp.ofLp habs_eig) z)
      rw [interpHam_apply_ofLp] at hcoord
      simp only [absVec, hz, Complex.ofReal_zero, mul_zero, zero_sub, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul, Complex.neg_re, Complex.re_ofReal_mul, Complex.re_sum,
        Complex.ofReal_re, Complex.zero_re] at hcoord
      have hcoeff : 0 < (1 - s) / 2 := by linarith
      have hsum0 : ∑ k : Fin n, ‖ψ.ofLp (z + Pi.single k true)‖ = 0 := by nlinarith
      exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => norm_nonneg _).mp hsum0 j
        (Finset.mem_univ j)
    apply hψ0
    ext z
    exact norm_eq_zero.mp (hall_zero z)
  have hedge_eq : ∀ (z : Fin n → Bool) (j : Fin n),
      (starRingEnd ℂ (ψ.ofLp z) * ψ.ofLp (z + Pi.single j true)).re =
        ‖ψ.ofLp z‖ * ‖ψ.ofLp (z + Pi.single j true)‖ := by
    have heq_inner : (inner ℂ (absVec ψ) (interpHam C s (absVec ψ))).re =
        (inner ℂ ψ (interpHam C s ψ)).re := by
      rw [hray_abs_eq, norm_absVec, hray_ψ]
    rw [inner_interpHam_re, inner_interpHam_re] at heq_inner
    have hdiag : ∑ z : Fin n → Bool, C z * ‖(absVec ψ).ofLp z‖ ^ 2 =
        ∑ z : Fin n → Bool, C z * ‖ψ.ofLp z‖ ^ 2 :=
      Finset.sum_congr rfl fun z _ => by simp [absVec]
    rw [hdiag] at heq_inner
    have hcoeff : 0 < (1 - s) / 2 := by linarith
    have hsum_eq :
        ∑ z : Fin n → Bool, ∑ j : Fin n,
          (‖ψ.ofLp z‖ * ‖ψ.ofLp (z + Pi.single j true)‖ -
            (starRingEnd ℂ (ψ.ofLp z) * ψ.ofLp (z + Pi.single j true)).re) = 0 := by
      have h1 :
          ∑ z : Fin n → Bool, ∑ j : Fin n,
            (starRingEnd ℂ ((absVec ψ).ofLp z) * (absVec ψ).ofLp (z + Pi.single j true)).re =
          ∑ z : Fin n → Bool, ∑ j : Fin n,
            (starRingEnd ℂ (ψ.ofLp z) * ψ.ofLp (z + Pi.single j true)).re := by
        nlinarith
      simp only [absVec, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re] at h1
      simp_rw [Finset.sum_sub_distrib]
      linarith
    have hnonneg : ∀ z : Fin n → Bool, ∀ j : Fin n,
        0 ≤ ‖ψ.ofLp z‖ * ‖ψ.ofLp (z + Pi.single j true)‖ -
          (starRingEnd ℂ (ψ.ofLp z) * ψ.ofLp (z + Pi.single j true)).re := by
      intro z j
      have h := Complex.re_le_norm (starRingEnd ℂ (ψ.ofLp z) * ψ.ofLp (z + Pi.single j true))
      rw [norm_mul, RCLike.norm_conj] at h
      linarith
    intro z j
    have hz0 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ =>
      Finset.sum_nonneg fun k _ => hnonneg w k).mp hsum_eq z (Finset.mem_univ z)
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hnonneg z k).mp hz0 j
      (Finset.mem_univ j)
    linarith
  let z₀ : Fin n → Bool := fun _ => false
  let u : ℂ := ψ.ofLp z₀ / (‖ψ.ofLp z₀‖ : ℂ)
  have hu_ne : u ≠ 0 :=
    div_ne_zero (norm_pos_iff.mp (hpos_all z₀)) (Complex.ofReal_ne_zero.mpr (hpos_all z₀).ne')
  have hphase : ∀ z : Fin n → Bool, ψ.ofLp z = u * (‖ψ.ofLp z‖ : ℂ) := by
    refine forall_of_bitflip_invariant (fun z => ψ.ofLp z = u * (‖ψ.ofLp z‖ : ℂ)) (z₀ := z₀) ?_ ?_
    · intro z j hz
      set w : ℂ := starRingEnd ℂ (ψ.ofLp z) * ψ.ofLp (z + Pi.single j true)
      have hw_norm : ‖w‖ = ‖ψ.ofLp z‖ * ‖ψ.ofLp (z + Pi.single j true)‖ := by
        simp [w]
      have hw_re : w.re = ‖w‖ := by rw [hw_norm]; exact hedge_eq z j
      have hw_im : w.im = 0 := by
        have hsq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [hw_re] at hsq
        nlinarith
      have hw_eq : w = ((‖ψ.ofLp z‖ * ‖ψ.ofLp (z + Pi.single j true)‖ : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [hw_re, hw_norm]
        · simp [hw_im]
      have hnorm_sq : ψ.ofLp z * starRingEnd ℂ (ψ.ofLp z) = ((‖ψ.ofLp z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hleft : ψ.ofLp z * w = ((‖ψ.ofLp z‖ ^ 2 : ℝ) : ℂ) * ψ.ofLp (z + Pi.single j true) := by
        simp only [w, ← mul_assoc, hnorm_sq]
      have hmul : ((‖ψ.ofLp z‖ ^ 2 : ℝ) : ℂ) * ψ.ofLp (z + Pi.single j true) =
          u * (‖ψ.ofLp z‖ : ℂ) * ((‖ψ.ofLp z‖ * ‖ψ.ofLp (z + Pi.single j true)‖ : ℝ) : ℂ) := by
        calc
          ((‖ψ.ofLp z‖ ^ 2 : ℝ) : ℂ) * ψ.ofLp (z + Pi.single j true)
            = ψ.ofLp z * w := hleft.symm
          _ = (u * (‖ψ.ofLp z‖ : ℂ)) * w := congrArg (· * w) hz
          _ = u * (‖ψ.ofLp z‖ : ℂ) * ((‖ψ.ofLp z‖ * ‖ψ.ofLp (z + Pi.single j true)‖ : ℝ) : ℂ) := by
              rw [hw_eq]
      have hnz : ((‖ψ.ofLp z‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (hpos_all z).ne')
      apply mul_left_cancel₀ hnz
      rw [hmul]
      push_cast
      ring
    · simp only [u]
      have hnz : (‖ψ.ofLp z₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos_all z₀).ne'
      exact (div_mul_cancel₀ _ hnz).symm
  refine ⟨hpos_all, u, hu_ne, ?_⟩
  ext z
  simpa [absVec] using hphase z

/-- Strict positivity of the spectral gap `λ_1(s) - λ_0(s) > 0` for all `s < 1` and `n ≥ 1`. -/
theorem groundEnergy_lt_firstExcitedEnergy {n : ℕ} (hn : 1 ≤ n)
    (C : (Fin n → Bool) → ℝ) {s : ℝ} (hs : s < 1) :
    groundEnergy C s < firstExcitedEnergy hn C s := by
  have hle : groundEnergy C s ≤ firstExcitedEnergy hn C s :=
    groundEnergy_le_hamEigs C s (firstExcitedIdx hn)
  refine lt_of_le_of_ne hle fun heq => ?_
  let ψ₀ := hamBasis C s (groundIdx n)
  let ψ₁ := hamBasis C s (firstExcitedIdx hn)
  have hne_idx : groundIdx n ≠ firstExcitedIdx hn := by
    have h2 : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
    intro h
    have hval := congrArg Fin.val h
    simp only [groundIdx, firstExcitedIdx] at hval
    omega
  have hψ₀_ne : ψ₀ ≠ 0 := norm_pos_iff.mp (by rw [(hamBasis C s).orthonormal.1 _]; exact one_pos)
  have hψ₁_ne : ψ₁ ≠ 0 := norm_pos_iff.mp (by rw [(hamBasis C s).orthonormal.1 _]; exact one_pos)
  have heig₀ : interpHam C s ψ₀ = (groundEnergy C s : ℂ) • ψ₀ :=
    interpHam_hamBasis C s (groundIdx n)
  have heig₁ : interpHam C s ψ₁ = (groundEnergy C s : ℂ) • ψ₁ := by
    have h := interpHam_hamBasis C s (firstExcitedIdx hn)
    change interpHam C s ψ₁ = (firstExcitedEnergy hn C s : ℂ) • ψ₁ at h
    rwa [← heq] at h
  obtain ⟨hpos₀, u₀, hu₀, hrepr₀⟩ := perron_frobenius_ground_state C hs hψ₀_ne heig₀
  obtain ⟨hpos₁, u₁, hu₁, hrepr₁⟩ := perron_frobenius_ground_state C hs hψ₁_ne heig₁
  have horth : inner ℂ ψ₀ ψ₁ = 0 := (hamBasis C s).orthonormal.2 hne_idx
  rw [hrepr₀, hrepr₁, inner_smul_left, inner_smul_right] at horth
  have hpos_inner :
      inner ℂ (absVec ψ₀) (absVec ψ₁) =
        ((∑ z : Fin n → Bool, ‖ψ₀.ofLp z‖ * ‖ψ₁.ofLp z‖ : ℝ) : ℂ) := by
    rw [PiLp.inner_apply]
    push_cast
    refine Finset.sum_congr rfl fun z _ => ?_
    simp [absVec, RCLike.inner_apply, mul_comm]
  rw [hpos_inner] at horth
  have hsum_pos : 0 < ∑ z : Fin n → Bool, ‖ψ₀.ofLp z‖ * ‖ψ₁.ofLp z‖ :=
    Finset.sum_pos (fun z _ => mul_pos (hpos₀ z) (hpos₁ z)) Finset.univ_nonempty
  have hprod_ne : starRingEnd ℂ u₀ * (u₁ * ((∑ z : Fin n → Bool,
      ‖ψ₀.ofLp z‖ * ‖ψ₁.ofLp z‖ : ℝ) : ℂ)) ≠ 0 :=
    mul_ne_zero (star_ne_zero.mpr hu₀)
      (mul_ne_zero hu₁ (Complex.ofReal_ne_zero.mpr hsum_pos.ne'))
  exact hprod_ne horth

/-- Lipschitz continuity of the ground eigenvalue `λ_0(s)`. -/
theorem abs_groundEnergy_sub_le {n : ℕ} (C : (Fin n → Bool) → ℝ) (s₁ s₂ : ℝ) :
    |groundEnergy C s₂ - groundEnergy C s₁| ≤ ‖diffHam C‖ * |s₂ - s₁| := by
  have hstep : ∀ a b : ℝ, groundEnergy C b ≤ groundEnergy C a + ‖diffHam C‖ * |b - a| := by
    intro a b
    let v := hamBasis C a (groundIdx n)
    have hv : ‖v‖ = 1 := (hamBasis C a).orthonormal.1 _
    have hlow : groundEnergy C b ≤ (inner ℂ v (interpHam C b v)).re := by
      simpa [hv] using groundEnergy_mul_norm_sq_le C b v
    have hha : (inner ℂ v (interpHam C a v)).re = groundEnergy C a := by
      have heig : interpHam C a v = (groundEnergy C a : ℂ) • v :=
        interpHam_hamBasis C a (groundIdx n)
      rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]
      simp
    have hdiff : interpHam C b = interpHam C a + ((b - a : ℝ) : ℂ) • diffHam C :=
      eq_add_of_sub_eq' (interpHam_sub C a b)
    have hbound : (inner ℂ v ((((b - a : ℝ) : ℂ) • diffHam C) v)).re ≤ ‖diffHam C‖ * |b - a| := by
      calc
        (inner ℂ v ((((b - a : ℝ) : ℂ) • diffHam C) v)).re
          ≤ ‖inner ℂ v ((((b - a : ℝ) : ℂ) • diffHam C) v)‖ := Complex.re_le_norm _
        _ ≤ ‖v‖ * ‖(((b - a : ℝ) : ℂ) • diffHam C) v‖ := norm_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖((b - a : ℝ) : ℂ) • diffHam C‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg v)
        _ = ‖diffHam C‖ * |b - a| := by
            rw [hv, one_mul, mul_one, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    rw [hdiff, add_apply, inner_add_right, Complex.add_re, hha] at hlow
    linarith
  rw [abs_sub_le_iff]
  refine ⟨by linarith [hstep s₁ s₂], ?_⟩
  have h2 := hstep s₂ s₁
  rw [abs_sub_comm] at h2
  linarith

/-- Lipschitz continuity of the first excited eigenvalue `λ_1(s)` (for `n ≥ 1`). -/
theorem abs_firstExcitedEnergy_sub_le {n : ℕ} (hn : 1 ≤ n) (C : (Fin n → Bool) → ℝ)
    (s₁ s₂ : ℝ) :
    |firstExcitedEnergy hn C s₂ - firstExcitedEnergy hn C s₁| ≤ ‖diffHam C‖ * |s₂ - s₁| := by
  have hstep : ∀ a b : ℝ,
      firstExcitedEnergy hn C b ≤ firstExcitedEnergy hn C a + ‖diffHam C‖ * |b - a| := by
    intro a b
    let u₀ := hamBasis C a (groundIdx n)
    let u₁ := hamBasis C a (firstExcitedIdx hn)
    let w₀ := hamBasis C b (groundIdx n)
    have hne_idx : groundIdx n ≠ firstExcitedIdx hn := by
      have h2 : 2 ≤ 2 ^ n := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
      intro h
      have hval := congrArg Fin.val h
      simp only [groundIdx, firstExcitedIdx] at hval
      omega
    have hu₀ : ‖u₀‖ = 1 := (hamBasis C a).orthonormal.1 _
    have hu₁ : ‖u₁‖ = 1 := (hamBasis C a).orthonormal.1 _
    have hu_orth : inner ℂ u₀ u₁ = 0 := (hamBasis C a).orthonormal.2 hne_idx
    have hex_v : ∃ (c₀ c₁ : ℂ),
        ‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 = 1 ∧ inner ℂ w₀ (c₀ • u₀ + c₁ • u₁) = 0 := by
      by_cases hw : inner ℂ w₀ u₀ = 0
      · exact ⟨1, 0, by simp, by simp [hw]⟩
      · let α := inner ℂ w₀ u₁
        let β := -inner ℂ w₀ u₀
        have hden_pos : 0 < ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
          have hβ : 0 < ‖β‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (neg_ne_zero.mpr hw))
          linarith [sq_nonneg ‖α‖]
        let r : ℝ := Real.sqrt (‖α‖ ^ 2 + ‖β‖ ^ 2)
        have hr : 0 < r := Real.sqrt_pos.mpr hden_pos
        refine ⟨α / (r : ℂ), β / (r : ℂ), ?_, ?_⟩
        · rw [norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
            div_pow, div_pow, ← add_div, Real.sq_sqrt hden_pos.le, div_self hden_pos.ne']
        · rw [inner_add_right, inner_smul_right, inner_smul_right]
          simp only [α, β]
          ring
    obtain ⟨c₀, c₁, hc_sq, hv_orth⟩ := hex_v
    let v := c₀ • u₀ + c₁ • u₁
    have hu₁₀ : inner ℂ u₁ u₀ = 0 := by rw [← inner_conj_symm, hu_orth, map_zero]
    have hu₀₀ : inner ℂ u₀ u₀ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu₀]; simp
    have hu₁₁ : inner ℂ u₁ u₁ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu₁]; simp
    have hv_norm_sq : ‖v‖ ^ 2 = 1 := by
      have hinner : ((‖v‖ ^ 2 : ℝ) : ℂ) = inner ℂ v v := by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      have hcalc : inner ℂ v v = ((‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 : ℝ) : ℂ) := by
        simp only [v, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          hu_orth, hu₁₀, hu₀₀, hu₁₁, mul_zero, add_zero, zero_add, mul_one]
        rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.normSq_eq_norm_sq]
        push_cast; ring
      have hre := congrArg Complex.re (hinner.trans hcalc)
      simpa only [Complex.ofReal_re, hc_sq] using hre
    have hv_norm : ‖v‖ = 1 := by nlinarith [norm_nonneg v]
    have hlow : firstExcitedEnergy hn C b ≤ (inner ℂ v (interpHam C b v)).re := by
      rw [interpHam_eq_diagOp, inner_diagOp_self_re]
      have hsum_norm : ∑ i : Fin (2 ^ n), ‖inner ℂ (hamBasis C b i) v‖ ^ 2 = 1 := by
        rw [← norm_sq_eq_sum_inner_orthonormal (hamBasis C b) v, hv_norm_sq]
      calc
        firstExcitedEnergy hn C b
          = ∑ i : Fin (2 ^ n), firstExcitedEnergy hn C b * ‖inner ℂ (hamBasis C b i) v‖ ^ 2 := by
            rw [← Finset.mul_sum, hsum_norm, mul_one]
        _ ≤ ∑ i : Fin (2 ^ n), hamEigs C b i * ‖inner ℂ (hamBasis C b i) v‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases hi : i = groundIdx n
            · subst hi
              have hv0 : inner ℂ (hamBasis C b (groundIdx n)) v = 0 := hv_orth
              simp [hv0]
            · exact mul_le_mul_of_nonneg_right
                (hamEigs_antitone C b (le_firstExcitedIdx_of_ne_groundIdx hn hi)) (sq_nonneg _)
    have hha : (inner ℂ v (interpHam C a v)).re ≤ firstExcitedEnergy hn C a := by
      have heig₀ : interpHam C a u₀ = (groundEnergy C a : ℂ) • u₀ :=
        interpHam_hamBasis C a (groundIdx n)
      have heig₁ : interpHam C a u₁ = (firstExcitedEnergy hn C a : ℂ) • u₁ :=
        interpHam_hamBasis C a (firstExcitedIdx hn)
      have hval : (inner ℂ v (interpHam C a v)).re =
          groundEnergy C a * ‖c₀‖ ^ 2 + firstExcitedEnergy hn C a * ‖c₁‖ ^ 2 := by
        have hcalc : inner ℂ v (interpHam C a v) =
            ((groundEnergy C a * ‖c₀‖ ^ 2 + firstExcitedEnergy hn C a * ‖c₁‖ ^ 2 : ℝ) : ℂ) := by
          simp only [v, map_add, map_smul, heig₀, heig₁, smul_smul, inner_add_left,
            inner_add_right, inner_smul_left, inner_smul_right, hu_orth, hu₁₀, hu₀₀, hu₁₁,
            mul_zero, add_zero, zero_add, mul_one]
          have h1 : c₀ * (groundEnergy C a : ℂ) * starRingEnd ℂ c₀ =
              ((groundEnergy C a * ‖c₀‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_right_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
          have h2 : c₁ * (firstExcitedEnergy hn C a : ℂ) * starRingEnd ℂ c₁ =
              ((firstExcitedEnergy hn C a * ‖c₁‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_right_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
          rw [h1, h2]; push_cast; ring
        rw [hcalc, Complex.ofReal_re]
      rw [hval]
      have hle : groundEnergy C a ≤ firstExcitedEnergy hn C a :=
        groundEnergy_le_hamEigs C a (firstExcitedIdx hn)
      have hmul : groundEnergy C a * ‖c₀‖ ^ 2 ≤ firstExcitedEnergy hn C a * ‖c₀‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      calc
        groundEnergy C a * ‖c₀‖ ^ 2 + firstExcitedEnergy hn C a * ‖c₁‖ ^ 2
          ≤ firstExcitedEnergy hn C a * ‖c₀‖ ^ 2 + firstExcitedEnergy hn C a * ‖c₁‖ ^ 2 := by
            linarith
        _ = firstExcitedEnergy hn C a * (‖c₀‖ ^ 2 + ‖c₁‖ ^ 2) := by ring
        _ = firstExcitedEnergy hn C a := by rw [hc_sq, mul_one]
    have hdiff : interpHam C b = interpHam C a + ((b - a : ℝ) : ℂ) • diffHam C :=
      eq_add_of_sub_eq' (interpHam_sub C a b)
    have hbound : (inner ℂ v ((((b - a : ℝ) : ℂ) • diffHam C) v)).re ≤ ‖diffHam C‖ * |b - a| := by
      calc
        (inner ℂ v ((((b - a : ℝ) : ℂ) • diffHam C) v)).re
          ≤ ‖inner ℂ v ((((b - a : ℝ) : ℂ) • diffHam C) v)‖ := Complex.re_le_norm _
        _ ≤ ‖v‖ * ‖(((b - a : ℝ) : ℂ) • diffHam C) v‖ := norm_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖((b - a : ℝ) : ℂ) • diffHam C‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg v)
        _ = ‖diffHam C‖ * |b - a| := by
            rw [hv_norm, one_mul, mul_one, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    rw [hdiff, add_apply, inner_add_right, Complex.add_re] at hlow
    linarith
  rw [abs_sub_le_iff]
  refine ⟨by linarith [hstep s₁ s₂], ?_⟩
  have h2 := hstep s₂ s₁
  rw [abs_sub_comm] at h2
  linarith

/-- Uniform positive spectral gap `Δ > 0` on the compact interval `[0, 1 - η]` for `0 < η < 1`. -/
theorem exists_uniform_spectral_gap {n : ℕ} (hn : 1 ≤ n) (C : (Fin n → Bool) → ℝ)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ s ∈ Set.Icc (0 : ℝ) (1 - η),
      ∀ i : Fin (2 ^ n), i ≠ groundIdx n → Δ ≤ hamEigs C s i - groundEnergy C s := by
  let gap : ℝ → ℝ := fun s => firstExcitedEnergy hn C s - groundEnergy C s
  have hcont : Continuous gap := by
    rw [Metric.continuous_iff]
    intro s ε hε
    refine ⟨ε / (2 * ‖diffHam C‖ + 1), by positivity, fun t ht => ?_⟩
    rw [Real.dist_eq] at ht ⊢
    have h1 := abs_firstExcitedEnergy_sub_le hn C s t
    have h0 := abs_groundEnergy_sub_le C s t
    have htri : |gap t - gap s| ≤
        |firstExcitedEnergy hn C t - firstExcitedEnergy hn C s| +
          |groundEnergy C t - groundEnergy C s| := by
      have heq : gap t - gap s =
          (firstExcitedEnergy hn C t - firstExcitedEnergy hn C s) -
            (groundEnergy C t - groundEnergy C s) := by simp [gap]; ring
      rw [heq]
      exact abs_sub _ _
    have hmul : 2 * ‖diffHam C‖ * |t - s| < ε := by
      have hden : 0 < 2 * ‖diffHam C‖ + 1 := by positivity
      have hlt : (2 * ‖diffHam C‖ + 1) * |t - s| < ε := by rwa [lt_div_iff₀' hden] at ht
      nlinarith [abs_nonneg (t - s)]
    linarith
  have hne : (Set.Icc (0 : ℝ) (1 - η)).Nonempty := ⟨0, le_rfl, by linarith⟩
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont.continuousOn
  have hpos : 0 < gap s₀ :=
    sub_pos.mpr (groundEnergy_lt_firstExcitedEnergy hn C (by linarith [hs₀.2]))
  refine ⟨gap s₀, hpos, fun s hs i hi => ?_⟩
  have hle1 : firstExcitedEnergy hn C s ≤ hamEigs C s i :=
    hamEigs_antitone C s (le_firstExcitedIdx_of_ne_groundIdx hn hi)
  have hle2 : gap s₀ ≤ gap s := hmin hs
  linarith

end Papers.arxiv_2503_08403
