module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ugo Nzongani, Andrea Simonetto, Giuseppe Di
   Molfetta, "Non-unitary enhanced transfer efficiency in quantum walk search on complex
   networks", arXiv:2503.01762, https://arxiv.org/abs/2503.01762. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01762.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Continuous-Time Walks, Absorbing Laplacians, and Matrix Semigroup Tools (arXiv:2503.01762)

This module proves the continuous-time random walk, continuous-time quantum walk, spatial search
Hamiltonian, absorbing Laplacian, and matrix exponential results from Section II
(`main.tex:81-143`) of `arXiv:2503.01762`:

1. **Matrix exponential calculus and Lie–Trotter product formula**: entrywise derivatives of
   $t \mapsto e^{tA}$, linear ODE uniqueness (`vec_ode_unique_C`), and the Banach-algebra
   Lie–Trotter product formula (`tendsto_lieTrotter_matrix`) used in `Lindblad.lean`.
2. **Continuous-Time Random Walks** (`main.tex:85-98`, Eq. 2): vanishing column sums of the
   graph Laplacian, ODE satisfaction $\dot{p} = -L p$, and preservation of valid probability
   distributions for all $t \ge 0$.
3. **Continuous-Time Quantum Walks and Search Hamiltonian** (`main.tex:100-106`, `132-142`,
   Eqs. 3, 6–7): unitarity of $e^{-itH}$, Schrödinger equation, norm conservation, time-rescaling
   equivalence between $\gamma^{-1} H_{m,\gamma}$ and $H_{m,\gamma}$, and spectral containment of
   the normalized Laplacian $I - L/\lambda_{\max}$ in $[0, 1]$.
4. **Absorbing Laplacian Analysis** (`main.tex:126`): exact marked-column sum $\deg(m) - 1$ for
   the literal $D - \hat{A}$, concrete $K_3$ counterexample showing non-conservation of
   probability, and probability conservation + absorption for the exact column-zeroed
   `absorbingLaplacian`.
-/

public section

namespace Papers.arxiv_2503_01762

open Matrix Finset Filter Topology
open scoped ComplexOrder

/-! ### 1. Matrix Exponential Calculus, ODE Uniqueness, and Lie–Trotter -/

section MatrixExpAndODE

/-- Entrywise semigroup law $e^{(s + t) A} = e^{s A} e^{t A}$ for matrices over `ℝ` or `ℂ`. -/
theorem exp_add_smul_matrix {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (s t : 𝕜) :
    NormedSpace.exp ((s + t) • A) = NormedSpace.exp (s • A) * NormedSpace.exp (t • A) := by
  have hcomm : Commute (s • A) (t • A) := by
    rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_comm]
  rw [add_smul]
  exact Matrix.exp_add_of_commute (s • A) (t • A) hcomm

/-- Entrywise right derivative of $s \mapsto e^{s A}$ at any $t \in \mathbb{R}$. -/
theorem hasDerivAt_exp_real_smul_matrix {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (t : ℝ) (i j : n) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) i j)
      ((NormedSpace.exp (t • A) * A) i j) t := by
  have h0 : HasDerivAt (fun h : ℝ ↦ NormedSpace.exp ((t + h) • A) i j)
      ((NormedSpace.exp (t • A) * A) i j) 0 := by
    have hfun : (fun h : ℝ ↦ NormedSpace.exp ((t + h) • A) i j) =
        fun h : ℝ ↦ ∑ k : n, NormedSpace.exp (t • A) i k * NormedSpace.exp (h • A) k j := by
      ext h
      have hcomm : Commute (t • A) (h • A) := by
        rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, smul_comm]
      rw [add_smul, Matrix.exp_add_of_commute (t • A) (h • A) hcomm, Matrix.mul_apply]
    rw [hfun]
    have hs := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
      (Matrix.hasDerivAt_exp_smul_apply A k j).const_mul (NormedSpace.exp (t • A) i k)
    simpa [Matrix.mul_apply] using hs
  have hsub : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id t).sub_const t
  rw [show (0 : ℝ) = t - t from (sub_self t).symm] at h0
  have hshift := HasDerivAt.scomp (h := fun s : ℝ ↦ s - t) t h0 hsub
  simpa [Function.comp_def, add_sub_cancel] using hshift

/-- Entrywise left derivative of $s \mapsto e^{s A}$ at any $t \in \mathbb{R}$. -/
theorem hasDerivAt_exp_real_smul_matrix' {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (t : ℝ) (i j : n) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) i j)
      ((A * NormedSpace.exp (t • A)) i j) t := by
  have h0 : HasDerivAt (fun h : ℝ ↦ NormedSpace.exp ((h + t) • A) i j)
      ((A * NormedSpace.exp (t • A)) i j) 0 := by
    have hfun : (fun h : ℝ ↦ NormedSpace.exp ((h + t) • A) i j) =
        fun h : ℝ ↦ ∑ k : n, NormedSpace.exp (h • A) i k * NormedSpace.exp (t • A) k j := by
      ext h
      have hcomm : Commute (h • A) (t • A) := by
        rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, smul_comm]
      rw [add_smul, Matrix.exp_add_of_commute (h • A) (t • A) hcomm, Matrix.mul_apply]
    rw [hfun]
    have hs := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
      (Matrix.hasDerivAt_exp_smul_apply A i k).mul_const (NormedSpace.exp (t • A) k j)
    simpa [Matrix.mul_apply] using hs
  have hsub : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id t).sub_const t
  rw [show (0 : ℝ) = t - t from (sub_self t).symm] at h0
  have hshift := HasDerivAt.scomp (h := fun s : ℝ ↦ s - t) t h0 hsub
  simpa [Function.comp_def, sub_add_cancel] using hshift

/-- Entrywise right derivative of $s \mapsto e^{(s : \mathbb{C}) A}$ for complex matrices. -/
theorem hasDerivAt_exp_ofReal_smul_matrix {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (t : ℝ) (i j : n) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • A) i j)
      ((NormedSpace.exp ((t : ℂ) • A) * A) i j) t := by
  have hcast : ∀ s : ℝ, ((s : ℂ) • A) = s • A := fun s ↦ by
    ext a b; simp [Complex.real_smul]
  simpa only [hcast] using hasDerivAt_exp_real_smul_matrix A t i j

/-- Entrywise left derivative of $s \mapsto e^{(s : \mathbb{C}) A}$ for complex matrices. -/
theorem hasDerivAt_exp_ofReal_smul_matrix' {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (t : ℝ) (i j : n) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • A) i j)
      ((A * NormedSpace.exp ((t : ℂ) • A)) i j) t := by
  have hcast : ∀ s : ℝ, ((s : ℂ) • A) = s • A := fun s ↦ by
    ext a b; simp [Complex.real_smul]
  simpa only [hcast] using hasDerivAt_exp_real_smul_matrix' A t i j

/-- Real derivative of the complex conjugate of a differentiable `ℝ → ℂ` function. -/
theorem hasDerivAt_star_C {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ ↦ star (f s)) (star f') t := by
  have h1 := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h
  simpa only [Function.comp_def, Complex.conjCLE_apply, ContinuousLinearEquiv.coe_coe,
    Complex.star_def] using h1

/-- Uniqueness of solutions to the complex linear matrix ODE $\dot{v}(t) = M v(t)$. -/
theorem vec_ode_unique_C {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (v : ℝ → n → ℂ)
    (hderiv : ∀ t i, HasDerivAt (fun s ↦ v s i) ((M *ᵥ v t) i) t) (t : ℝ) :
    v t = NormedSpace.exp ((t : ℂ) • M) *ᵥ v 0 := by
  have hg : ∀ i, ∀ s : ℝ,
      HasDerivAt (fun u : ℝ ↦ (NormedSpace.exp (((-u : ℝ) : ℂ) • M) *ᵥ v u) i) 0 s := by
    intro i s
    have hfun : (fun u : ℝ ↦ (NormedSpace.exp (((-u : ℝ) : ℂ) • M) *ᵥ v u) i) =
        fun u : ℝ ↦ ∑ j : n, NormedSpace.exp (((-u : ℝ) : ℂ) • M) i j * v u j := by
      ext u; simp [mulVec, dotProduct]
    rw [hfun]
    have hterm : ∀ j : n, HasDerivAt
        (fun u : ℝ ↦ NormedSpace.exp (((-u : ℝ) : ℂ) • M) i j * v u j)
        ((-(NormedSpace.exp (((-s : ℝ) : ℂ) • M) * M) i j) * v s j +
          NormedSpace.exp (((-s : ℝ) : ℂ) • M) i j * (M *ᵥ v s) j) s := by
      intro j
      have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (((-u : ℝ) : ℂ) • M) i j)
          (-(NormedSpace.exp (((-s : ℝ) : ℂ) • M) * M) i j) s := by
        have hcomp := (hasDerivAt_exp_ofReal_smul_matrix M (-s) i j).scomp s (hasDerivAt_neg s)
        simpa [Function.comp_def, neg_one_smul] using hcomp
      exact hexp.mul (hderiv s j)
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j
    have hcancel :
        ∑ j : n, (-(NormedSpace.exp (((-s : ℝ) : ℂ) • M) * M) i j * v s j +
          NormedSpace.exp (((-s : ℝ) : ℂ) • M) i j * (M *ᵥ v s) j) = 0 := by
      rw [Finset.sum_add_distrib]
      have h1 : ∑ j : n, -(NormedSpace.exp (((-s : ℝ) : ℂ) • M) * M) i j * v s j =
          -((NormedSpace.exp (((-s : ℝ) : ℂ) • M) * M) *ᵥ v s) i := by
        simp [mulVec, dotProduct, Finset.sum_neg_distrib]
      have h2 : ∑ j : n, NormedSpace.exp (((-s : ℝ) : ℂ) • M) i j * (M *ᵥ v s) j =
          (NormedSpace.exp (((-s : ℝ) : ℂ) • M) *ᵥ (M *ᵥ v s)) i := by
        simp [mulVec, dotProduct]
      rw [h1, h2, Matrix.mulVec_mulVec]
      simp
    rwa [hcancel] at hsum
  have hconst : NormedSpace.exp (((-t : ℝ) : ℂ) • M) *ᵥ v t = v 0 := by
    ext i
    have hc := is_const_of_deriv_eq_zero
      (fun s ↦ (hg i s).differentiableAt) (fun s ↦ (hg i s).deriv) t 0
    simpa [NormedSpace.exp_zero] using hc
  calc v t = (1 : Matrix n n ℂ) *ᵥ v t := by simp
    _ = (NormedSpace.exp ((t : ℂ) • M) * NormedSpace.exp (((-t : ℝ) : ℂ) • M)) *ᵥ v t := by
        rw [← exp_add_smul_matrix]
        simp [NormedSpace.exp_zero]
    _ = NormedSpace.exp ((t : ℂ) • M) *ᵥ (NormedSpace.exp (((-t : ℝ) : ℂ) • M) *ᵥ v t) := by
        rw [Matrix.mulVec_mulVec]
    _ = NormedSpace.exp ((t : ℂ) • M) *ᵥ v 0 := by rw [hconst]

private lemma ring_pow_sub_pow {R : Type*} [Ring R] (S T : R) (n : ℕ) :
    S ^ n - T ^ n = ∑ k ∈ Finset.range n, S ^ k * (S - T) * T ^ (n - 1 - k) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hsplit : S ^ (m + 1) - T ^ (m + 1) =
        (S ^ m - T ^ m) * T + S ^ m * (S - T) := by
      simp only [pow_succ]
      noncomm_ring
    rw [hsplit, ih, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k < m := Finset.mem_range.mp hk
      have hsub : m - k = (m - 1 - k) + 1 := by omega
      simp only [Nat.add_sub_cancel, hsub, pow_succ, mul_assoc]
    · simp

private lemma norm_exp_sub_one_sub_le {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (x : A) :
    ‖NormedSpace.exp x - (1 + x)‖ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖ := by
  have hsum : HasSum (fun k : ℕ ↦ ((k + 2).factorial : ℝ)⁻¹ • x ^ (k + 2))
      (NormedSpace.exp x - (1 + x)) := by
    have hs : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • x ^ n) (NormedSpace.exp x) :=
      NormedSpace.exp_series_hasSum_exp' x
    have hshift := (hasSum_nat_add_iff' 2).mpr hs
    have h2 : ∑ i ∈ Finset.range 2, (i.factorial : ℝ)⁻¹ • x ^ i = 1 + x := by
      simp [Finset.sum_range_succ]
    simpa [h2, add_comm] using hshift
  have hnorm_bound : ∀ k : ℕ, ‖((k + 2).factorial : ℝ)⁻¹ • x ^ (k + 2)‖ ≤
      ‖x‖ ^ 2 * ((k.factorial : ℝ)⁻¹ * ‖x‖ ^ k) := by
    intro k
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hpow : ‖x ^ (k + 2)‖ ≤ ‖x‖ ^ (k + 2) := norm_pow_le' x (by omega)
    have hfac : (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hinv : ((k + 2).factorial : ℝ)⁻¹ ≤ (k.factorial : ℝ)⁻¹ :=
      inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos k)) hfac
    calc ((k + 2).factorial : ℝ)⁻¹ * ‖x ^ (k + 2)‖
        ≤ (k.factorial : ℝ)⁻¹ * ‖x‖ ^ (k + 2) :=
          mul_le_mul hinv hpow (norm_nonneg _) (by positivity)
      _ = ‖x‖ ^ 2 * ((k.factorial : ℝ)⁻¹ * ‖x‖ ^ k) := by
          rw [pow_add]; ring
  have hsum_rhs : HasSum (fun k : ℕ ↦ ‖x‖ ^ 2 * ((k.factorial : ℝ)⁻¹ * ‖x‖ ^ k))
      (‖x‖ ^ 2 * Real.exp ‖x‖) := by
    have hexp : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * ‖x‖ ^ k) (Real.exp ‖x‖) := by
      simpa [Real.exp_eq_exp_ℝ, smul_eq_mul] using
        (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖x‖)
    exact hexp.mul_left (‖x‖ ^ 2)
  have hsummable : Summable (fun k : ℕ ↦ ‖((k + 2).factorial : ℝ)⁻¹ • x ^ (k + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_bound hsum_rhs.summable
  calc ‖NormedSpace.exp x - (1 + x)‖
      = ‖∑' k : ℕ, ((k + 2).factorial : ℝ)⁻¹ • x ^ (k + 2)‖ := by rw [hsum.tsum_eq]
    _ ≤ ∑' k : ℕ, ‖((k + 2).factorial : ℝ)⁻¹ • x ^ (k + 2)‖ := norm_tsum_le_tsum_norm hsummable
    _ ≤ ∑' k : ℕ, ‖x‖ ^ 2 * ((k.factorial : ℝ)⁻¹ * ‖x‖ ^ k) :=
        hsummable.tsum_le_tsum hnorm_bound hsum_rhs.summable
    _ = ‖x‖ ^ 2 * Real.exp ‖x‖ := hsum_rhs.tsum_eq

private lemma lieTrotter_norm_bound {A : Type*} [NormedRing A] [NormedAlgebra ℚ A]
    [NormedAlgebra ℝ A] [CompleteSpace A] (h1 : ‖(1 : A)‖ ≤ 1) (X Y : A) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ‖(NormedSpace.exp ((n : ℝ)⁻¹ • X) * NormedSpace.exp ((n : ℝ)⁻¹ • Y)) ^ n -
        NormedSpace.exp (X + Y)‖ < ε := by
  set M : ℝ := ‖X‖ + ‖Y‖ with hM_def
  have hM_nonneg : 0 ≤ M := by positivity
  set C : ℝ :=
    ‖X‖ * ‖Y‖ + (1 + M) * (M ^ 2 * Real.exp M) +
      (M ^ 2 * Real.exp M) * (1 + M + M ^ 2 * Real.exp M) +
      M ^ 2 * Real.exp M
  have hC_nonneg : 0 ≤ C := by positivity
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (C * Real.exp M / ε)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set r : ℝ := (n : ℝ)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr hn_pos
  have hr_le1 : r ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn1)
  set a := r • X
  set b := r • Y
  set S := NormedSpace.exp a * NormedSpace.exp b
  set T := NormedSpace.exp (a + b)
  have hTn : T ^ n = NormedSpace.exp (X + Y) := by
    have hexp_pow : ∀ k : ℕ, NormedSpace.exp (a + b) ^ k = NormedSpace.exp ((k : ℝ) • (a + b)) := by
      intro k
      induction k with
      | zero => simp [NormedSpace.exp_zero]
      | succ k ih =>
        rw [pow_succ, ih, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        symm
        exact NormedSpace.exp_add_of_commute (Commute.smul_left (Commute.refl (a + b)) (k : ℝ))
    rw [hexp_pow n, ← smul_add, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
  have hnorm_a : ‖a‖ ≤ r * M := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]; nlinarith [norm_nonneg Y]
  have hnorm_b : ‖b‖ ≤ r * M := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]; nlinarith [norm_nonneg X]
  have hnorm_ab : ‖a + b‖ ≤ r * M := by
    calc ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le _ _
      _ = r * ‖X‖ + r * ‖Y‖ := by
          simp [a, b, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
      _ = r * M := by ring
  have hnorm_exp_le : ∀ z : A, ‖NormedSpace.exp z‖ ≤ Real.exp ‖z‖ := by
    intro z
    have hsum : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ • z ^ k) (NormedSpace.exp z) :=
      NormedSpace.exp_series_hasSum_exp' z
    have hbd : ∀ k : ℕ, ‖(k.factorial : ℝ)⁻¹ • z ^ k‖ ≤ (k.factorial : ℝ)⁻¹ * ‖z‖ ^ k := by
      intro k
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      cases k with
      | zero => simpa using h1
      | succ k' =>
        exact mul_le_mul_of_nonneg_left (norm_pow_le' z (Nat.succ_pos k')) (by positivity)
    have hsum_r : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * ‖z‖ ^ k) (Real.exp ‖z‖) := by
      simpa [Real.exp_eq_exp_ℝ, smul_eq_mul] using
        (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖z‖)
    have hs : Summable (fun k : ℕ ↦ ‖(k.factorial : ℝ)⁻¹ • z ^ k‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd hsum_r.summable
    calc ‖NormedSpace.exp z‖
        = ‖∑' k : ℕ, (k.factorial : ℝ)⁻¹ • z ^ k‖ := by rw [hsum.tsum_eq]
      _ ≤ ∑' k : ℕ, ‖(k.factorial : ℝ)⁻¹ • z ^ k‖ := norm_tsum_le_tsum_norm hs
      _ ≤ ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * ‖z‖ ^ k := hs.tsum_le_tsum hbd hsum_r.summable
      _ = Real.exp ‖z‖ := hsum_r.tsum_eq
  have hnormS : ‖S‖ ≤ Real.exp (r * M) := by
    calc ‖S‖ ≤ ‖NormedSpace.exp a‖ * ‖NormedSpace.exp b‖ := norm_mul_le _ _
      _ ≤ Real.exp ‖a‖ * Real.exp ‖b‖ :=
          mul_le_mul (hnorm_exp_le a) (hnorm_exp_le b) (norm_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (‖a‖ + ‖b‖) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (r * M) := by
          apply Real.exp_le_exp.mpr
          simp [a, b, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, hM_def, mul_add]
  have hnormT : ‖T‖ ≤ Real.exp (r * M) :=
    (hnorm_exp_le (a + b)).trans (Real.exp_le_exp.mpr hnorm_ab)
  set Ra := NormedSpace.exp a - (1 + a)
  set Rb := NormedSpace.exp b - (1 + b)
  set Rab := NormedSpace.exp (a + b) - (1 + (a + b))
  have hR_bound : ∀ z : A, ‖z‖ ≤ r * M →
      ‖NormedSpace.exp z - (1 + z)‖ ≤ r ^ 2 * (M ^ 2 * Real.exp M) := by
    intro z hz
    have hzM : ‖z‖ ≤ M := hz.trans (by nlinarith)
    have hzsq : ‖z‖ ^ 2 ≤ r ^ 2 * M ^ 2 := by nlinarith [norm_nonneg z]
    calc ‖NormedSpace.exp z - (1 + z)‖ ≤ ‖z‖ ^ 2 * Real.exp ‖z‖ := norm_exp_sub_one_sub_le z
      _ ≤ (r ^ 2 * M ^ 2) * Real.exp M :=
          mul_le_mul hzsq (Real.exp_le_exp.mpr hzM) (Real.exp_nonneg _) (by positivity)
      _ = r ^ 2 * (M ^ 2 * Real.exp M) := by ring
  have hRa := hR_bound a hnorm_a
  have hRb := hR_bound b hnorm_b
  have hRab := hR_bound (a + b) hnorm_ab
  have hdiff_eq : S - T = a * b + (1 + a) * Rb + Ra * (1 + b + Rb) - Rab := by
    have hEa : NormedSpace.exp a = 1 + a + Ra := by simp [Ra]
    have hEb : NormedSpace.exp b = 1 + b + Rb := by simp [Rb]
    have hEab : NormedSpace.exp (a + b) = 1 + (a + b) + Rab := by simp [Rab]
    change NormedSpace.exp a * NormedSpace.exp b - NormedSpace.exp (a + b) = _
    rw [hEa, hEb, hEab]; noncomm_ring
  have hnorm_diff : ‖S - T‖ ≤ r ^ 2 * C := by
    rw [hdiff_eq]
    have hb1 : ‖a * b‖ ≤ r ^ 2 * (‖X‖ * ‖Y‖) := by
      calc ‖a * b‖ ≤ ‖a‖ * ‖b‖ := norm_mul_le a b
        _ = (r * ‖X‖) * (r * ‖Y‖) := by
            simp [a, b, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
        _ = r ^ 2 * (‖X‖ * ‖Y‖) := by ring
    have hb2 : ‖(1 + a) * Rb‖ ≤ r ^ 2 * ((1 + M) * (M ^ 2 * Real.exp M)) := by
      have h1a : ‖(1 : A) + a‖ ≤ 1 + M :=
        (norm_add_le _ _).trans (add_le_add h1 (hnorm_a.trans (by nlinarith)))
      calc ‖(1 + a) * Rb‖ ≤ ‖1 + a‖ * ‖Rb‖ := norm_mul_le _ _
        _ ≤ (1 + M) * (r ^ 2 * (M ^ 2 * Real.exp M)) :=
            mul_le_mul h1a hRb (norm_nonneg _) (by positivity)
        _ = r ^ 2 * ((1 + M) * (M ^ 2 * Real.exp M)) := by ring
    have hb3 : ‖Ra * (1 + b + Rb)‖ ≤
        r ^ 2 * ((M ^ 2 * Real.exp M) * (1 + M + M ^ 2 * Real.exp M)) := by
      have hRb1 : ‖Rb‖ ≤ M ^ 2 * Real.exp M := by
        have hr2 : r ^ 2 ≤ 1 := by nlinarith
        exact hRb.trans (mul_le_of_le_one_left (by positivity) hr2)
      have h1b : ‖(1 : A) + b + Rb‖ ≤ 1 + M + M ^ 2 * Real.exp M :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add h1 (hnorm_b.trans (by nlinarith)))) hRb1)
      calc ‖Ra * (1 + b + Rb)‖ ≤ ‖Ra‖ * ‖1 + b + Rb‖ := norm_mul_le _ _
        _ ≤ (r ^ 2 * (M ^ 2 * Real.exp M)) * (1 + M + M ^ 2 * Real.exp M) :=
            mul_le_mul hRa h1b (norm_nonneg _) (by positivity)
        _ = r ^ 2 * ((M ^ 2 * Real.exp M) * (1 + M + M ^ 2 * Real.exp M)) := by ring
    have ht1 := norm_sub_le (a * b + (1 + a) * Rb + Ra * (1 + b + Rb)) Rab
    have ht2 := norm_add_le (a * b + (1 + a) * Rb) (Ra * (1 + b + Rb))
    have ht3 := norm_add_le (a * b) ((1 + a) * Rb)
    simp only [C]
    linarith
  have hpow_bound : ∀ k ∈ Finset.range n,
      ‖S ^ k * (S - T) * T ^ (n - 1 - k)‖ ≤ Real.exp M * ‖S - T‖ := by
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    have hSk : ‖S ^ k‖ ≤ Real.exp (r * M) ^ k := by
      cases k with
      | zero => simpa using h1
      | succ k' =>
        exact (norm_pow_le' S (Nat.succ_pos k')).trans
          (pow_le_pow_left₀ (norm_nonneg S) hnormS _)
    have hTk : ‖T ^ (n - 1 - k)‖ ≤ Real.exp (r * M) ^ (n - 1 - k) := by
      cases hrem : n - 1 - k with
      | zero => simpa using h1
      | succ m' =>
        exact (norm_pow_le' T (Nat.succ_pos m')).trans
          (pow_le_pow_left₀ (norm_nonneg T) hnormT _)
    have hexp_prod : Real.exp (r * M) ^ k * Real.exp (r * M) ^ (n - 1 - k) ≤ Real.exp M := by
      rw [← pow_add, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hadd : k + (n - 1 - k) = n - 1 := by omega
      rw [hadd]
      have hle : ((n - 1 : ℕ) : ℝ) * r ≤ 1 := by
        have hsub : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
        calc ((n - 1 : ℕ) : ℝ) * r ≤ (n : ℝ) * r := mul_le_mul_of_nonneg_right hsub hr_pos.le
          _ = 1 := mul_inv_cancel₀ hn_pos.ne'
      rw [← mul_assoc]
      exact mul_le_of_le_one_left hM_nonneg hle
    have hST : ‖S ^ k * (S - T)‖ ≤ Real.exp (r * M) ^ k * ‖S - T‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hSk (norm_nonneg _))
    have hprod : ‖S ^ k * (S - T) * T ^ (n - 1 - k)‖ ≤
        (Real.exp (r * M) ^ k * ‖S - T‖) * Real.exp (r * M) ^ (n - 1 - k) :=
      (norm_mul_le _ _).trans (mul_le_mul hST hTk (norm_nonneg _) (by positivity))
    calc ‖S ^ k * (S - T) * T ^ (n - 1 - k)‖
        ≤ (Real.exp (r * M) ^ k * Real.exp (r * M) ^ (n - 1 - k)) * ‖S - T‖ :=
          hprod.trans_eq (by ring)
      _ ≤ Real.exp M * ‖S - T‖ := mul_le_mul_of_nonneg_right hexp_prod (norm_nonneg _)
  rw [← hTn]
  change ‖S ^ n - T ^ n‖ < ε
  rw [ring_pow_sub_pow]
  have hsum_le : ‖∑ k ∈ Finset.range n, S ^ k * (S - T) * T ^ (n - 1 - k)‖ ≤
      (n : ℝ) * (Real.exp M * ‖S - T‖) := by
    calc ‖∑ k ∈ Finset.range n, S ^ k * (S - T) * T ^ (n - 1 - k)‖
        ≤ ∑ k ∈ Finset.range n, ‖S ^ k * (S - T) * T ^ (n - 1 - k)‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range n, (Real.exp M * ‖S - T‖) := Finset.sum_le_sum hpow_bound
      _ = (n : ℝ) * (Real.exp M * ‖S - T‖) := by simp
  have hbound : (n : ℝ) * (Real.exp M * ‖S - T‖) ≤ C * Real.exp M / (n : ℝ) := by
    have hstep1 : Real.exp M * ‖S - T‖ ≤ Real.exp M * (r ^ 2 * C) :=
      mul_le_mul_of_nonneg_left hnorm_diff (Real.exp_nonneg M)
    have hstep2 : (n : ℝ) * (Real.exp M * ‖S - T‖) ≤ (n : ℝ) * (Real.exp M * (r ^ 2 * C)) :=
      mul_le_mul_of_nonneg_left hstep1 hn_pos.le
    calc (n : ℝ) * (Real.exp M * ‖S - T‖)
        ≤ (n : ℝ) * (Real.exp M * (r ^ 2 * C)) := hstep2
      _ = C * Real.exp M * ((n : ℝ) * (n : ℝ)⁻¹ * (n : ℝ)⁻¹) := by simp only [r]; ring
      _ = C * Real.exp M / (n : ℝ) := by rw [mul_inv_cancel₀ hn_pos.ne']; ring
  have hlt : C * Real.exp M / (n : ℝ) < ε := by
    have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
    have hgt : C * Real.exp M / ε < (n : ℝ) := lt_of_lt_of_le hN hNn
    exact (div_lt_iff₀ hn_pos).mpr ((div_lt_iff₀ hε).mp hgt |>.trans_eq (mul_comm _ _))
  exact lt_of_le_of_lt (hsum_le.trans hbound) hlt

section LieTrotterMatrix

open scoped Matrix.Norms.Operator

private lemma norm_entry_le_opNorm {m : Type*} [Fintype m]
    (X : Matrix m m ℂ) (i j : m) : ‖X i j‖ ≤ ‖X‖ := by
  have hnn : ‖X i j‖₊ ≤ ‖X‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]
    calc ‖X i j‖₊ ≤ ∑ k : m, ‖X i k‖₊ :=
          Finset.single_le_sum (f := fun k : m ↦ ‖X i k‖₊) (fun _ _ ↦ zero_le) (Finset.mem_univ j)
      _ ≤ Finset.univ.sup fun r : m ↦ ∑ k : m, ‖X r k‖₊ :=
          Finset.le_sup (f := fun r : m ↦ ∑ k : m, ‖X r k‖₊) (Finset.mem_univ i)
  exact_mod_cast hnn

private lemma lieTrotter_matrix_entry_bound {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℂ) (i j : m) :
    Tendsto
      (fun n : ℕ ↦
        ((NormedSpace.exp (((n : ℂ)⁻¹) • A) * NormedSpace.exp (((n : ℂ)⁻¹) • B)) ^ n) i j)
      atTop (𝓝 (NormedSpace.exp (A + B) i j)) := by
  by_cases hm : IsEmpty m
  · exact (hm.false i).elim
  · have _ : Nonempty m := not_isEmpty_iff.mp hm
    have h1 : ‖(1 : Matrix m m ℂ)‖ ≤ 1 := by simp
    have hcast : ∀ (n : ℕ) (X : Matrix m m ℂ), ((n : ℂ)⁻¹ • X) = (n : ℝ)⁻¹ • X := fun n X ↦ by
      ext a b; simp [Complex.real_smul]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := lieTrotter_norm_bound h1 A B ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm, hcast n A, hcast n B]
    have hsub :
        ((NormedSpace.exp ((n : ℝ)⁻¹ • A) * NormedSpace.exp ((n : ℝ)⁻¹ • B)) ^ n) i j -
          NormedSpace.exp (A + B) i j =
        ((NormedSpace.exp ((n : ℝ)⁻¹ • A) * NormedSpace.exp ((n : ℝ)⁻¹ • B)) ^ n -
          NormedSpace.exp (A + B)) i j := rfl
    rw [hsub]
    exact lt_of_le_of_lt (norm_entry_le_opNorm _ i j) (hN n hn)

end LieTrotterMatrix

/-- **Lie–Trotter product formula** for complex matrices:
$\lim_{n \to \infty} (e^{A/n} e^{B/n})^n = e^{A + B}$. -/
theorem tendsto_lieTrotter_matrix {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℂ) :
    Tendsto
      (fun n : ℕ ↦
        (NormedSpace.exp (((n : ℂ)⁻¹) • A) * NormedSpace.exp (((n : ℂ)⁻¹) • B)) ^ n)
      atTop (𝓝 (NormedSpace.exp (A + B))) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
    lieTrotter_matrix_entry_bound A B i j

end MatrixExpAndODE

/-! ### 2. Continuous-Time Random Walks (CTRW) -/

section CTRW

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every column of the graph Laplacian $L = D - A$ sums to zero (`main.tex:98`). -/
theorem sum_lapMatrix_col_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj] (j : V) :
    ∑ i : V, G.lapMatrix ℝ i j = 0 := by
  have hrow := congrFun (G.lapMatrix_mulVec_one_eq_zero (R := ℝ)) j
  have hsym : ∀ i, G.lapMatrix ℝ i j = G.lapMatrix ℝ j i := fun i ↦ by
    have hs : (G.lapMatrix ℝ)ᵀ = G.lapMatrix ℝ := G.isSymm_lapMatrix (R := ℝ)
    have hij := congrFun (congrFun hs j) i
    simpa [Matrix.transpose_apply] using hij
  simp only [mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] at hrow
  simpa only [hsym] using hrow

/-- The continuous-time random walk $\vec{p}(t) = e^{-t L}\vec{p}(0)$ satisfies the ODE
$\frac{d}{dt}\vec{p}(t) = -L \vec{p}(t)$ (`main.tex:96`, Eq. 2). -/
theorem hasDerivAt_ctrwEvolution_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (p₀ : V → ℝ) (t : ℝ) (v : V) :
    HasDerivAt (fun s : ℝ ↦ ctrwEvolution G s p₀ v)
      (-(G.lapMatrix ℝ *ᵥ ctrwEvolution G t p₀) v) t := by
  have hfun : (fun s : ℝ ↦ ctrwEvolution G s p₀ v) =
      fun s : ℝ ↦ ∑ j : V, NormedSpace.exp (s • (-G.lapMatrix ℝ)) v j * p₀ j := by
    ext s
    simp only [ctrwEvolution_eq, mulVec, dotProduct, neg_smul, smul_neg]
  rw [hfun]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
    (hasDerivAt_exp_real_smul_matrix' (-G.lapMatrix ℝ) t v j).mul_const (p₀ j)
  have hrhs : ∑ j : V,
      ((-G.lapMatrix ℝ) * NormedSpace.exp (t • (-G.lapMatrix ℝ))) v j * p₀ j =
      -(G.lapMatrix ℝ *ᵥ ctrwEvolution G t p₀) v := by
    calc ∑ j : V,
          ((-G.lapMatrix ℝ) * NormedSpace.exp (t • (-G.lapMatrix ℝ))) v j * p₀ j
        = (((-G.lapMatrix ℝ) * NormedSpace.exp (t • (-G.lapMatrix ℝ))) *ᵥ p₀) v := by
          simp [mulVec, dotProduct]
      _ = ((-G.lapMatrix ℝ) *ᵥ (NormedSpace.exp (t • (-G.lapMatrix ℝ)) *ᵥ p₀)) v := by
          rw [Matrix.mulVec_mulVec]
      _ = -(G.lapMatrix ℝ *ᵥ ctrwEvolution G t p₀) v := by
          simp [ctrwEvolution_eq, neg_smul, smul_neg, Matrix.neg_mulVec]
  rwa [hrhs] at hsum

/-- Total probability is conserved under CTRW evolution (`main.tex:98`). -/
theorem sum_ctrwEvolution_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (p₀ : V → ℝ) (t : ℝ) :
    ∑ v : V, ctrwEvolution G t p₀ v = ∑ v : V, p₀ v := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ ∑ v : V, ctrwEvolution G u p₀ v) 0 s := by
    intro s
    have hs := HasDerivAt.fun_sum (u := Finset.univ) fun v _ ↦
      hasDerivAt_ctrwEvolution_apply G p₀ s v
    have hzero : ∑ v : V, -(G.lapMatrix ℝ *ᵥ ctrwEvolution G s p₀) v = 0 := by
      simp only [Finset.sum_neg_distrib, mulVec, dotProduct]
      rw [Finset.sum_comm]
      have hinner : ∀ j : V, ∑ i : V, G.lapMatrix ℝ i j * ctrwEvolution G s p₀ j = 0 := by
        intro j
        rw [← Finset.sum_mul, sum_lapMatrix_col_eq_zero, zero_mul]
      simp [hinner]
    rwa [hzero] at hs
  have hc := is_const_of_deriv_eq_zero
    (fun s ↦ (hderiv s).differentiableAt) (fun s ↦ (hderiv s).deriv) t 0
  simpa [ctrwEvolution_eq, NormedSpace.exp_zero] using hc

private lemma exp_nonneg_entries {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j) (i j : n) :
    0 ≤ NormedSpace.exp M i j := by
  have hpow : ∀ k : ℕ, ∀ a b : n, 0 ≤ (M ^ k) a b := by
    intro k
    induction k with
    | zero =>
      intro a b
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ k ih =>
      intro a b
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun c _ ↦ mul_nonneg (ih a c) (hM c b)
  have hsum := Matrix.exp_series_hasSum_exp_apply M i j
  exact hsum.nonneg fun k ↦ by
    rw [Rat.smul_def]
    exact mul_nonneg (by positivity) (hpow k i j)

private lemma exp_real_smul_one_eq {n : Type*} [Fintype n] [DecidableEq n] (c : ℝ) :
    NormedSpace.exp (c • (1 : Matrix n n ℝ)) = Real.exp c • (1 : Matrix n n ℝ) := by
  ext i j
  have hsum := Matrix.exp_series_hasSum_exp_apply (c • (1 : Matrix n n ℝ)) i j
  have hpow : ∀ k : ℕ, ((c • (1 : Matrix n n ℝ)) ^ k) i j =
      if i = j then c ^ k else 0 := by
    intro k
    rw [smul_pow, one_pow, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  simp_rw [hpow, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast] at hsum
  by_cases hij : i = j
  · subst hij
    have hrexp : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * c ^ k) (Real.exp c) := by
      simpa [Real.exp_eq_exp_ℝ, smul_eq_mul] using
        (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) c)
    simp only [↓reduceIte] at hsum
    simpa [Matrix.smul_apply, Matrix.one_apply] using hsum.unique hrexp
  · simp only [hij, ↓reduceIte, mul_zero] at hsum
    simpa [Matrix.smul_apply, Matrix.one_apply, hij] using hsum.unique hasSum_zero

/-- For every $t \ge 0$, every entry of the CTRW transition matrix $e^{-t L}$ is nonnegative. -/
theorem exp_neg_smul_lapMatrix_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℝ} (ht : 0 ≤ t) (i j : V) :
    0 ≤ NormedSpace.exp ((-t) • G.lapMatrix ℝ) i j := by
  set d : ℝ := (Fintype.card V : ℝ) with hd_def
  set M : Matrix V V ℝ := d • (1 : Matrix V V ℝ) - G.lapMatrix ℝ
  have hM : ∀ a b : V, 0 ≤ M a b := by
    intro a b
    simp only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.diagonal_apply,
      SimpleGraph.adjMatrix_apply]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, mul_one, G.loopless.irrefl, sub_zero]
      have hdeg : (G.degree a : ℝ) ≤ (Fintype.card V : ℝ) := by
        exact_mod_cast (G.degree_lt_card_verts a).le
      linarith [hd_def]
    · simp only [hab, ↓reduceIte, mul_zero, zero_sub, sub_neg_eq_add, zero_add]
      split_ifs <;> norm_num
  have hdecomp : (-t) • G.lapMatrix ℝ = (-(t * d)) • (1 : Matrix V V ℝ) + t • M := by
    ext a b
    simp only [M, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hcomm : Commute ((-(t * d)) • (1 : Matrix V V ℝ)) (t • M) := by
    rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
      smul_comm]
  have hexp : NormedSpace.exp ((-t) • G.lapMatrix ℝ) =
      Real.exp (-(t * d)) • NormedSpace.exp (t • M) := by
    rw [hdecomp, Matrix.exp_add_of_commute _ _ hcomm, exp_real_smul_one_eq, Matrix.smul_mul,
      Matrix.one_mul]
  rw [hexp, Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (Real.exp_nonneg _)
    (exp_nonneg_entries (fun a b ↦ mul_nonneg ht (hM a b)) i j)

/-- An initially valid probability distribution remains a valid probability distribution under
CTRW evolution $\vec{p}(t) = e^{-t L}\vec{p}(0)$ for all $t \ge 0$ (`main.tex:98`). -/
theorem isProbDist_ctrwEvolution (G : SimpleGraph V) [DecidableRel G.Adj]
    {p₀ : V → ℝ} (hp₀ : IsProbDist p₀) {t : ℝ} (ht : 0 ≤ t) :
    IsProbDist (ctrwEvolution G t p₀) := by
  rw [isProbDist_iff]
  refine ⟨fun v ↦ ?_, by rw [sum_ctrwEvolution_eq, hp₀.sum_eq_one]⟩
  rw [ctrwEvolution_eq, mulVec, dotProduct]
  exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (exp_neg_smul_lapMatrix_nonneg G ht v j) (hp₀.nonneg j)

end CTRW

/-! ### 3. Continuous-Time Quantum Walks and Search Hamiltonian -/

section CTQW

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For a Hermitian Hamiltonian $H$, the adjoint of $U(t) = e^{-itH}$ is $U(-t) = e^{itH}$. -/
theorem ctqwOperator_conjTranspose {H : Matrix V V ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (ctqwOperator H t)ᴴ = ctqwOperator H (-t) := by
  rw [ctqwOperator_eq, ctqwOperator_eq, ← Matrix.exp_conjTranspose]
  congr 1
  rw [Matrix.conjTranspose_smul, hH.eq]
  congr 1
  simp

/-- For a Hermitian Hamiltonian $H$, the CTQW evolution operator $U(t) = e^{-itH}$ is unitary
(`main.tex:106`). -/
theorem ctqwOperator_mem_unitaryGroup {H : Matrix V V ℂ} (hH : H.IsHermitian) (t : ℝ) :
    ctqwOperator H t ∈ Matrix.unitaryGroup V ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (ctqwOperator H t)ᴴ * ctqwOperator H t = 1
  rw [ctqwOperator_conjTranspose hH, ctqwOperator_eq, ctqwOperator_eq, ← exp_add_smul_matrix]
  simp [NormedSpace.exp_zero]

/-- The CTQW state $|\psi(t)\rangle = e^{-itH}|\psi(0)\rangle$ satisfies the Schrödinger equation
$\frac{d}{dt}|\psi(t)\rangle = -i H |\psi(t)\rangle$ (`main.tex:104`, Eq. 3, $\hbar = 1$). -/
theorem hasDerivAt_ctqwState_apply (H : Matrix V V ℂ) (ψ₀ : EuclideanSpace ℂ V) (t : ℝ) (v : V) :
    HasDerivAt (fun s : ℝ ↦ (ctqwState H s ψ₀).ofLp v)
      ((-Complex.I) * (H *ᵥ (ctqwState H t ψ₀).ofLp) v) t := by
  have hfun : (fun s : ℝ ↦ (ctqwState H s ψ₀).ofLp v) =
      fun s : ℝ ↦ ∑ j : V, NormedSpace.exp ((s : ℂ) • ((-Complex.I) • H)) v j * ψ₀.ofLp j := by
    ext s
    have hsmul : (-(Complex.I * (s : ℂ))) • H = (s : ℂ) • ((-Complex.I) • H) := by
      rw [smul_smul]; ring_nf
    simp only [ctqwState_ofLp, ctqwOperator_eq, hsmul, mulVec, dotProduct]
  rw [hfun]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
    (hasDerivAt_exp_ofReal_smul_matrix' ((-Complex.I) • H) t v j).mul_const (ψ₀.ofLp j)
  have hsmul : (-(Complex.I * (t : ℂ))) • H = (t : ℂ) • ((-Complex.I) • H) := by
    rw [smul_smul]; ring_nf
  have hrhs : ∑ j : V,
      (((-Complex.I) • H) * NormedSpace.exp ((t : ℂ) • ((-Complex.I) • H))) v j * ψ₀.ofLp j =
      (-Complex.I) * (H *ᵥ (ctqwState H t ψ₀).ofLp) v := by
    calc ∑ j : V,
          (((-Complex.I) • H) * NormedSpace.exp ((t : ℂ) • ((-Complex.I) • H))) v j * ψ₀.ofLp j
        = ((((-Complex.I) • H) * NormedSpace.exp ((t : ℂ) • ((-Complex.I) • H))) *ᵥ ψ₀.ofLp) v := by
          simp [mulVec, dotProduct]
      _ = (((-Complex.I) • H) *ᵥ
            (NormedSpace.exp ((t : ℂ) • ((-Complex.I) • H)) *ᵥ ψ₀.ofLp)) v := by
          rw [Matrix.mulVec_mulVec]
      _ = (-Complex.I) * (H *ᵥ (ctqwState H t ψ₀).ofLp) v := by
          rw [ctqwState_ofLp, ctqwOperator_eq, hsmul, Matrix.smul_mulVec]
          rfl
  rwa [hrhs] at hsum

/-- For a Hermitian Hamiltonian $H$, CTQW evolution preserves Euclidean norm (`main.tex:106`). -/
theorem norm_ctqwState {H : Matrix V V ℂ} (hH : H.IsHermitian) (t : ℝ)
    (ψ₀ : EuclideanSpace ℂ V) :
    ‖ctqwState H t ψ₀‖ = ‖ψ₀‖ := by
  have hU := ctqwOperator_mem_unitaryGroup hH t
  have hsq : ‖ctqwState H t ψ₀‖ ^ 2 = ‖ψ₀‖ ^ 2 := by
    have hmat : Cslib.Quantum.pureState (ctqwState H t ψ₀) =
        ctqwOperator H t * Cslib.Quantum.pureState ψ₀ * (ctqwOperator H t)ᴴ := by
      ext i j
      simp only [Cslib.Quantum.pureState_apply, ctqwState_ofLp, Matrix.mul_apply, mulVec,
        dotProduct, conjTranspose_apply, star_sum, star_mul']
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring
    have h1 : (Cslib.Quantum.pureState (ctqwState H t ψ₀)).trace =
        (ctqwOperator H t * Cslib.Quantum.pureState ψ₀ * (ctqwOperator H t)ᴴ).trace :=
      congrArg Matrix.trace hmat
    have hUinv : (ctqwOperator H t)ᴴ * ctqwOperator H t = 1 := by
      simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    rw [Cslib.Quantum.trace_pureState, Matrix.trace_mul_cycle, hUinv,
      Matrix.one_mul, Cslib.Quantum.trace_pureState] at h1
    exact_mod_cast h1
  nlinarith [norm_nonneg (ctqwState H t ψ₀), norm_nonneg ψ₀]

/-- The Childs–Goldstone search Hamiltonian $H_{m,\gamma} = L - \gamma |m\rangle\langle m|$ is
Hermitian for every real oracle strength $\gamma$ (`main.tex:136`, Eq. 6). -/
theorem searchHamiltonian_isHermitian (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) (γ : ℝ) :
    (searchHamiltonian G m γ).IsHermitian := by
  rw [searchHamiltonian_eq, Matrix.IsHermitian, Matrix.conjTranspose_sub,
    (G.isHermitian_lapMatrix (R := ℂ)).eq, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_single]
  simp

/-- Time-rescaling equivalence between $H_{\mathrm{search}} = \gamma^{-1} H_{m,\gamma}$ and
$H_{m,\gamma}$: $e^{-i t_{\mathrm{search}} (\gamma^{-1} H_{m,\gamma})} =
e^{-i (t_{\mathrm{search}} \gamma^{-1}) H_{m,\gamma}}$ for $\gamma \ne 0$ (`main.tex:138`). -/
theorem ctqwOperator_searchHamiltonian_time_rescaling (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) {γ : ℝ} (hγ : γ ≠ 0) (tSearch : ℝ) :
    ctqwOperator ((γ : ℂ)⁻¹ • searchHamiltonian G m γ) tSearch =
      ctqwOperator (searchHamiltonian G m γ) (tSearch * γ⁻¹) := by
  rw [ctqwOperator_eq, ctqwOperator_eq, smul_smul]
  have hcoef : -(Complex.I * (tSearch : ℂ)) * (γ : ℂ)⁻¹ =
      -(Complex.I * ((tSearch * γ⁻¹ : ℝ) : ℂ)) := by
    have _ := hγ
    push_cast
    ring
  rw [hcoef]

/-- The normalized Laplacian $I - L / \lambda_{\max}$ is Hermitian (`main.tex:138`, Footnote 1). -/
theorem normalizedLaplacian_isHermitian (G : SimpleGraph V) [DecidableRel G.Adj] (lamMax : ℝ) :
    (normalizedLaplacian G lamMax).IsHermitian := by
  rw [normalizedLaplacian_eq, Matrix.IsHermitian, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
    (G.isHermitian_lapMatrix (R := ℝ)).eq]
  simp

/-- Every eigenvalue of the normalized Laplacian $I - L / \lambda_{\max}$ lies in $[0, 1]$ whenever
$\lambda_{\max} > 0$ upper-bounds the spectrum of $L$ (`main.tex:138`, Footnote 1). -/
theorem normalizedLaplacian_eigenvalues_mem_Icc (G : SimpleGraph V) [DecidableRel G.Adj]
    {lamMax : ℝ} (hpos : 0 < lamMax)
    (hmax : ∀ i : V, (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues i ≤ lamMax)
    (i : V) :
    (normalizedLaplacian_isHermitian G lamMax).eigenvalues i ∈ Set.Icc (0 : ℝ) 1 := by
  have hNL := normalizedLaplacian_isHermitian G lamMax
  have hL := G.isHermitian_lapMatrix (R := ℝ)
  set v : V → ℝ := ⇑(hNL.eigenvectorBasis i)
  have hnorm : dotProduct v v = 1 := by
    have horth := hNL.eigenvectorBasis.orthonormal.1 i
    have hsq : ‖hNL.eigenvectorBasis i‖ ^ 2 = 1 := by rw [horth]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [v, dotProduct, Real.norm_eq_abs, sq_abs, pow_two] using hsq
  have heig : hNL.eigenvalues i = 1 - lamMax⁻¹ * dotProduct v (G.lapMatrix ℝ *ᵥ v) := by
    have he := hNL.eigenvalues_eq i
    simp only [RCLike.re_to_real, star_trivial] at he
    change hNL.eigenvalues i = dotProduct v (normalizedLaplacian G lamMax *ᵥ v) at he
    rw [he, normalizedLaplacian_eq, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hnorm]
  have hL_psd : 0 ≤ dotProduct v (G.lapMatrix ℝ *ᵥ v) := by
    have hpsd := G.posSemidef_lapMatrix (R := ℝ)
    simpa [RCLike.re_to_real, star_trivial] using hpsd.re_dotProduct_nonneg v
  have hL_le : dotProduct v (G.lapMatrix ℝ *ᵥ v) ≤ lamMax := by
    let U : Matrix V V ℝ := (hL.eigenvectorUnitary : Matrix V V ℝ)
    let D : Matrix V V ℝ := Matrix.diagonal hL.eigenvalues
    have hUconj : G.lapMatrix ℝ = U * D * Uᴴ := by
      have hspec := hL.spectral_theorem
      simpa [U, D, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hspec
    set w : V → ℝ := Uᴴ *ᵥ v
    have hleft : v ᵥ* U = w := by
      ext j
      simp only [w, vecMul, mulVec, dotProduct, conjTranspose_apply, star_trivial]
      exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
    have hw_norm : dotProduct w w = 1 := by
      have hU : U * Uᴴ = 1 := by
        simpa [U, star_eq_conjTranspose] using
          (Matrix.mem_unitaryGroup_iff.mp hL.eigenvectorUnitary.2)
      calc dotProduct w w = dotProduct (v ᵥ* U) w := by rw [hleft]
        _ = dotProduct v (U *ᵥ w) := (Matrix.dotProduct_mulVec v U w).symm
        _ = dotProduct v ((U * Uᴴ) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = dotProduct v v := by rw [hU, Matrix.one_mulVec]
        _ = 1 := hnorm
    have hquad : dotProduct v (G.lapMatrix ℝ *ᵥ v) = ∑ j : V, hL.eigenvalues j * w j ^ 2 := by
      have hmul : G.lapMatrix ℝ *ᵥ v = U *ᵥ (D *ᵥ w) := by
        rw [hUconj, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [hmul, Matrix.dotProduct_mulVec, hleft]
      simp only [D, Matrix.mulVec_diagonal, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hquad]
    calc ∑ j : V, hL.eigenvalues j * w j ^ 2
        ≤ ∑ j : V, lamMax * w j ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hmax j) (sq_nonneg _)
      _ = lamMax * ∑ j : V, w j ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = lamMax * dotProduct w w := by simp [dotProduct, pow_two]
      _ = lamMax := by rw [hw_norm, mul_one]
  rw [Set.mem_Icc, heig]
  have hinv_pos : 0 < lamMax⁻¹ := inv_pos.mpr hpos
  constructor
  · have : lamMax⁻¹ * dotProduct v (G.lapMatrix ℝ *ᵥ v) ≤ 1 := by
      calc lamMax⁻¹ * dotProduct v (G.lapMatrix ℝ *ᵥ v)
          ≤ lamMax⁻¹ * lamMax := mul_le_mul_of_nonneg_left hL_le hinv_pos.le
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    linarith
  · have : 0 ≤ lamMax⁻¹ * dotProduct v (G.lapMatrix ℝ *ᵥ v) := mul_nonneg hinv_pos.le hL_psd
    linarith

end CTQW

/-! ### 4. Absorbing Laplacian Analysis (`main.tex:126`) -/

section AbsorbingLaplacian

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Column $m$ of the literal unnormalized absorbing Laplacian $D - \hat{A}$ (`main.tex:126`) sums
to $\deg(m) - 1$, rather than `0`, whenever $\deg(m) \ne 1$. -/
theorem literalAbsorbingLaplacianUnnorm_col_sum_marked (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) :
    ∑ i : V, literalAbsorbingLaplacianUnnorm G m i m = (G.degree m : ℝ) - 1 := by
  have hterm : ∀ i : V, literalAbsorbingLaplacianUnnorm G m i m =
      if i = m then (G.degree m : ℝ) - 1 else 0 := by
    intro i
    simp only [literalAbsorbingLaplacianUnnorm_eq, Matrix.sub_apply, SimpleGraph.degMatrix,
      Matrix.diagonal_apply, literalAbsorbingAdj_apply, ↓reduceIte]
    by_cases h : i = m
    · subst h; simp
    · simp [h]
  simp [hterm]

/-- Concrete counterexample on the complete graph $K_3$ (`⊤ : SimpleGraph (Fin 3)`): the literal
absorbing Laplacian $D - \hat{A}$ (`main.tex:126`) has marked-column sum `1 ≠ 0` and does not fix
the marked basis vector $\vec{e}_0$. -/
theorem literalAbsorbingLaplacian_not_probPreserving_K3 :
    (∑ i : Fin 3, literalAbsorbingLaplacianUnnorm (⊤ : SimpleGraph (Fin 3)) 0 i 0 = 1) ∧
      literalAbsorbingLaplacianUnnorm (⊤ : SimpleGraph (Fin 3)) 0 *ᵥ Pi.single 0 (1 : ℝ) ≠ 0 := by
  have hdeg : (⊤ : SimpleGraph (Fin 3)).degree (0 : Fin 3) = 2 := by decide
  have hsum : ∑ i : Fin 3, literalAbsorbingLaplacianUnnorm (⊤ : SimpleGraph (Fin 3)) 0 i 0 = 1 := by
    rw [literalAbsorbingLaplacianUnnorm_col_sum_marked, hdeg]
    norm_num
  refine ⟨hsum, ?_⟩
  intro hzero
  have h0 := congrFun hzero 0
  simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at h0
  simp only [literalAbsorbingLaplacianUnnorm_eq, Matrix.sub_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply, literalAbsorbingAdj_apply, ↓reduceIte, hdeg] at h0
  norm_num at h0

/-- On $K_3$, the normalized literal absorbing Laplacian
$\hat{L} = (D - \hat{A}) / \|D - \hat{A}\|_2$ (`main.tex:126`) fails CTRW probability conservation
for every $t > 0$ starting from the valid probability distribution $\vec{e}_0$. -/
theorem literalAbsorbingLaplacian_exp_not_isProbDist_K3 {t : ℝ} (ht : 0 < t) :
    IsProbDist (Pi.single (0 : Fin 3) (1 : ℝ)) ∧
      ¬ IsProbDist
        (NormedSpace.exp ((-t) • literalAbsorbingLaplacian (⊤ : SimpleGraph (Fin 3)) 0) *ᵥ
          Pi.single (0 : Fin 3) (1 : ℝ)) := by
  let e₀ : Fin 3 → ℝ := Pi.single (0 : Fin 3) (1 : ℝ)
  have he₀_dist : IsProbDist e₀ := by
    rw [isProbDist_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · by_cases hi : i = 0 <;> simp [e₀, hi]
    · simp [e₀]
  refine ⟨he₀_dist, ?_⟩
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    literalAbsorbingLaplacianUnnorm (⊤ : SimpleGraph (Fin 3)) 0
  have hdeg : (⊤ : SimpleGraph (Fin 3)).degree (0 : Fin 3) = 2 := by decide
  have hAe₀ : A *ᵥ e₀ = e₀ := by
    ext i
    simp only [A, mulVec, dotProduct, e₀, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, literalAbsorbingLaplacianUnnorm_eq,
      Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply, literalAbsorbingAdj_apply]
    by_cases hi : i = 0
    · subst hi; simp [hdeg]; norm_num
    · simp [hi]
  have hnorm_pos : 0 < literalAbsorbingLaplacianNorm (⊤ : SimpleGraph (Fin 3)) 0 := by
    rw [literalAbsorbingLaplacianNorm_eq]
    apply norm_pos_iff.mpr
    intro h0
    let e : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 e₀
    have heval := congrArg
      (fun f : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) ↦ (f e) 0) h0
    simp only [zero_apply, PiLp.zero_apply] at heval
    have hvec : ((Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) A) e) 0 = (A *ᵥ e₀) 0 := rfl
    rw [hvec, hAe₀] at heval
    simp [e₀] at heval
  let Lhat : Matrix (Fin 3) (Fin 3) ℝ :=
    literalAbsorbingLaplacian (⊤ : SimpleGraph (Fin 3)) 0
  let r : ℝ := (literalAbsorbingLaplacianNorm (⊤ : SimpleGraph (Fin 3)) 0)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr hnorm_pos
  have hLhat_e₀ : Lhat *ᵥ e₀ = r • e₀ := by
    change literalAbsorbingLaplacian (⊤ : SimpleGraph (Fin 3)) 0 *ᵥ e₀ = r • e₀
    rw [literalAbsorbingLaplacian_eq]
    exact (Matrix.smul_mulVec r A e₀).trans (by rw [hAe₀])
  let v : ℝ → Fin 3 → ℝ := fun s ↦ Real.exp (-(r * s)) • e₀
  have hconst : ∀ i : Fin 3, ∀ s : ℝ,
      HasDerivAt (fun u : ℝ ↦ (NormedSpace.exp (u • Lhat) *ᵥ v u) i) 0 s := by
    intro i s
    have hfun : (fun u : ℝ ↦ (NormedSpace.exp (u • Lhat) *ᵥ v u) i) =
        fun u : ℝ ↦ ∑ j : Fin 3, NormedSpace.exp (u • Lhat) i j * v u j := by
      ext u; simp [mulVec, dotProduct]
    rw [hfun]
    have hterm : ∀ j : Fin 3, HasDerivAt
        (fun u : ℝ ↦ NormedSpace.exp (u • Lhat) i j * v u j)
        ((NormedSpace.exp (s • Lhat) * Lhat) i j * v s j +
          NormedSpace.exp (s • Lhat) i j * (-(r * v s j))) s := by
      intro j
      have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • Lhat) i j)
          ((NormedSpace.exp (s • Lhat) * Lhat) i j) s :=
        hasDerivAt_exp_real_smul_matrix Lhat s i j
      have hv_deriv : HasDerivAt (fun u : ℝ ↦ v u j) (-(r * v s j)) s := by
        have hd : HasDerivAt (fun u : ℝ ↦ Real.exp (-(r * u)))
            (Real.exp (-(r * s)) * (-r)) s := by
          simpa [Function.comp_def, mul_one] using
            ((hasDerivAt_id s).const_mul r).neg.exp
        have hmul := hd.mul_const (e₀ j)
        simpa [v, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using hmul
      exact hexp.mul hv_deriv
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j
    have hcancel :
        ∑ j : Fin 3, ((NormedSpace.exp (s • Lhat) * Lhat) i j * v s j +
          NormedSpace.exp (s • Lhat) i j * (-(r * v s j))) = 0 := by
      rw [Finset.sum_add_distrib]
      have h1 : ∑ j : Fin 3, (NormedSpace.exp (s • Lhat) * Lhat) i j * v s j =
          Real.exp (-(r * s)) * ((NormedSpace.exp (s • Lhat) *ᵥ (Lhat *ᵥ e₀)) i) := by
        calc ∑ j : Fin 3, (NormedSpace.exp (s • Lhat) * Lhat) i j * v s j
            = Real.exp (-(r * s)) * ∑ j : Fin 3,
                (NormedSpace.exp (s • Lhat) * Lhat) i j * e₀ j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [v, Pi.smul_apply, smul_eq_mul]
              ring
          _ = Real.exp (-(r * s)) * (((NormedSpace.exp (s • Lhat) * Lhat) *ᵥ e₀) i) := rfl
          _ = Real.exp (-(r * s)) * ((NormedSpace.exp (s • Lhat) *ᵥ (Lhat *ᵥ e₀)) i) := by
              rw [Matrix.mulVec_mulVec]
      have h2 : ∑ j : Fin 3, NormedSpace.exp (s • Lhat) i j * (-(r * v s j)) =
          -(Real.exp (-(r * s)) * r * ((NormedSpace.exp (s • Lhat) *ᵥ e₀) i)) := by
        calc ∑ j : Fin 3, NormedSpace.exp (s • Lhat) i j * (-(r * v s j))
            = ∑ j : Fin 3, -(Real.exp (-(r * s)) * r *
                (NormedSpace.exp (s • Lhat) i j * e₀ j)) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [v, Pi.smul_apply, smul_eq_mul]
              ring
          _ = -(Real.exp (-(r * s)) * r * ((NormedSpace.exp (s • Lhat) *ᵥ e₀) i)) := by
              rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
              rfl
      rw [h1, hLhat_e₀, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, h2]
      ring
    rwa [hcancel] at hsum
  have hval : NormedSpace.exp (t • Lhat) *ᵥ v t = v 0 := by
    ext i
    have hc := is_const_of_deriv_eq_zero
      (fun s ↦ (hconst i s).differentiableAt) (fun s ↦ (hconst i s).deriv) t 0
    simpa [NormedSpace.exp_zero] using hc
  have hexp_eq : NormedSpace.exp ((-t) • Lhat) *ᵥ e₀ = v t := by
    calc NormedSpace.exp ((-t) • Lhat) *ᵥ e₀
        = NormedSpace.exp ((-t) • Lhat) *ᵥ v 0 := by simp [v]
      _ = NormedSpace.exp ((-t) • Lhat) *ᵥ (NormedSpace.exp (t • Lhat) *ᵥ v t) := by rw [hval]
      _ = (NormedSpace.exp ((-t) • Lhat) * NormedSpace.exp (t • Lhat)) *ᵥ v t := by
          rw [Matrix.mulVec_mulVec]
      _ = (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v t := by
          rw [← exp_add_smul_matrix, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
      _ = v t := by simp
  intro hdist
  have hsum_one := hdist.sum_eq_one
  change ∑ i : Fin 3, (NormedSpace.exp ((-t) • Lhat) *ᵥ e₀) i = 1 at hsum_one
  rw [hexp_eq] at hsum_one
  have hv_sum : ∑ i : Fin 3, v t i = Real.exp (-(r * t)) := by
    simp [v, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, e₀]
  rw [hv_sum] at hsum_one
  have hlt : Real.exp (-(r * t)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_iff_pos.mpr (mul_pos hr_pos ht))
  linarith

/-- Every column of the exact absorbing Laplacian $L_{\mathrm{abs}}$ sums to zero. -/
theorem absorbingLaplacian_col_sum_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj] (m j : V) :
    ∑ i : V, absorbingLaplacian G m i j = 0 := by
  by_cases hj : j = m
  · subst hj; simp [absorbingLaplacian_apply]
  · simp [absorbingLaplacian_apply, hj, sum_lapMatrix_col_eq_zero]

/-- The marked basis vector $\vec{e}_m$ is stationary under $L_{\mathrm{abs}}$
($L_{\mathrm{abs}} \vec{e}_m = 0$). -/
theorem absorbingLaplacian_mulVec_single_marked (G : SimpleGraph V) [DecidableRel G.Adj] (m : V) :
    absorbingLaplacian G m *ᵥ Pi.single m (1 : ℝ) = 0 := by
  ext i
  simp [mulVec, dotProduct, absorbingLaplacian_apply, Pi.single_apply]

/-- For every $t \ge 0$, every entry of $e^{-t L_{\mathrm{abs}}}$ is nonnegative. -/
theorem exp_neg_smul_absorbingLaplacian_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) {t : ℝ} (ht : 0 ≤ t) (i j : V) :
    0 ≤ NormedSpace.exp ((-t) • absorbingLaplacian G m) i j := by
  set d : ℝ := (Fintype.card V : ℝ) with hd_def
  set M : Matrix V V ℝ := d • (1 : Matrix V V ℝ) - absorbingLaplacian G m
  have hM : ∀ a b : V, 0 ≤ M a b := by
    intro a b
    simp only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      absorbingLaplacian_apply]
    by_cases hbm : b = m
    · subst hbm; simp only [↓reduceIte, sub_zero]
      split_ifs <;> positivity
    · simp only [hbm, ↓reduceIte, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
        Matrix.sub_apply, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, mul_one, G.loopless.irrefl, sub_zero]
        have hdeg : (G.degree a : ℝ) ≤ (Fintype.card V : ℝ) := by
          exact_mod_cast (G.degree_lt_card_verts a).le
        linarith [hd_def]
      · simp only [hab, ↓reduceIte, mul_zero, zero_sub, sub_neg_eq_add, zero_add]
        split_ifs <;> norm_num
  have hdecomp : (-t) • absorbingLaplacian G m =
      (-(t * d)) • (1 : Matrix V V ℝ) + t • M := by
    ext a b
    simp only [M, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hcomm : Commute ((-(t * d)) • (1 : Matrix V V ℝ)) (t • M) := by
    rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
      smul_comm]
  have hexp : NormedSpace.exp ((-t) • absorbingLaplacian G m) =
      Real.exp (-(t * d)) • NormedSpace.exp (t • M) := by
    rw [hdecomp, Matrix.exp_add_of_commute _ _ hcomm, exp_real_smul_one_eq, Matrix.smul_mul,
      Matrix.one_mul]
  rw [hexp, Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (Real.exp_nonneg _)
    (exp_nonneg_entries (fun a b ↦ mul_nonneg ht (hM a b)) i j)

/-- The exact absorbing Laplacian $L_{\mathrm{abs}}$ preserves valid probability distributions
for all $t \ge 0$. -/
theorem isProbDist_exp_neg_smul_absorbingLaplacian (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V) {p₀ : V → ℝ} (hp₀ : IsProbDist p₀) {t : ℝ} (ht : 0 ≤ t) :
    IsProbDist (NormedSpace.exp ((-t) • absorbingLaplacian G m) *ᵥ p₀) := by
  rw [isProbDist_iff]
  refine ⟨fun v ↦ ?_, ?_⟩
  · rw [mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (exp_neg_smul_absorbingLaplacian_nonneg G m ht v j) (hp₀.nonneg j)
  · have hderiv : ∀ s : ℝ,
        HasDerivAt (fun u : ℝ ↦ ∑ v : V, (NormedSpace.exp ((-u) • absorbingLaplacian G m) *ᵥ p₀) v)
          0 s := by
      intro s
      have hfun : (fun u : ℝ ↦ ∑ v : V,
          (NormedSpace.exp ((-u) • absorbingLaplacian G m) *ᵥ p₀) v) =
          fun u : ℝ ↦ ∑ v : V, ∑ j : V,
            NormedSpace.exp (u • (-absorbingLaplacian G m)) v j * p₀ j := by
        ext u; simp [mulVec, dotProduct, neg_smul, smul_neg]
      rw [hfun]
      have hs := HasDerivAt.fun_sum (u := Finset.univ) fun v _ ↦
        HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
          (hasDerivAt_exp_real_smul_matrix' (-absorbingLaplacian G m) s v j).mul_const (p₀ j)
      have hzero : ∑ v : V, ∑ j : V,
          ((-absorbingLaplacian G m) * NormedSpace.exp (s • (-absorbingLaplacian G m))) v j *
            p₀ j = 0 := by
        simp_rw [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hfac : ∑ v : V, (-absorbingLaplacian G m) v k *
            NormedSpace.exp (s • (-absorbingLaplacian G m)) k j * p₀ j =
            -(∑ v : V, absorbingLaplacian G m v k) *
              (NormedSpace.exp (s • (-absorbingLaplacian G m)) k j * p₀ j) := by
          simp only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_assoc,
            ← Finset.sum_mul]
        rw [hfac, absorbingLaplacian_col_sum_eq_zero, neg_zero, zero_mul]
      rwa [hzero] at hs
    have hc := is_const_of_deriv_eq_zero
      (fun s ↦ (hderiv s).differentiableAt) (fun s ↦ (hderiv s).deriv) t 0
    simpa [NormedSpace.exp_zero, hp₀.sum_eq_one] using hc

end AbsorbingLaplacian

end Papers.arxiv_2503_01762
