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

public import Papers.arxiv_2503_08403.AdiabaticResolvent

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Discrete Adiabatic Theorem and Asymptotic Optimality of QAOA (Equation 8)

This module proves the discrete adiabatic bound (`discrete_adiabatic_bound`) via Abel summation
and combines it with first-order Lie–Trotter discretization to establish Equation (8)
(`main.tex:277-280`) of Priestley and Wallden (`arXiv:2503.08403`), originally due to Farhi,
Goldstone, and Gutmann (2014):
`lim_{p → ∞} inf_{γ ∈ [0, 2π]^p, β ∈ [0, π]^p} ⟨γ, β | H_C | γ, β⟩ = min_z C(z)`.

Combining the uniform spectral gap (`Papers.arxiv_2503_08403.AdiabaticSpectrum`) and the
projector/resolvent perturbation estimates (`Papers.arxiv_2503_08403.AdiabaticResolvent`) at
step size `τ = K⁻²` and depth `M = K³` places every variational angle inside `[0, 2π] × [0, π]`
and drives both adiabatic and Trotterization errors to zero unconditionally under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2503_08403

open Matrix Finset Cslib.Quantum

private theorem clm_adjoint_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A B : E →L[ℂ] E) :
    (A * B).adjoint = B.adjoint * A.adjoint :=
  ContinuousLinearMap.adjoint_comp A B

/-! ### Inner-product and Pythagorean helpers -/

private theorem inner_self_re {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    (inner ℂ x x).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem pythagoras_ground_excited {n : ℕ} (C : (Fin n → Bool) → ℝ) (s : ℝ)
    (v : EuclideanSpace ℂ (Fin n → Bool)) :
    ‖groundProj C s v‖ ^ 2 + ‖excitedProj C s v‖ ^ 2 = ‖v‖ ^ 2 := by
  have horth : inner ℂ (groundProj C s v) (excitedProj C s v) = 0 := by
    have h := congrArg (fun T => inner ℂ v (T v)) (groundProj_mul_excitedProj C s)
    change inner ℂ v (groundProj C s (excitedProj C s v)) = inner ℂ v 0 at h
    rw [inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left, groundProj_adjoint] at h
    exact h
  have hqp : inner ℂ (excitedProj C s v) (groundProj C s v) = 0 := by
    rw [← inner_conj_symm, horth, map_zero]
  have hsumv : groundProj C s v + excitedProj C s v = v := by
    have h := congrArg (fun T => T v) (groundProj_add_excitedProj C s)
    simpa using h
  rw [← inner_self_re, ← inner_self_re, ← inner_self_re]
  conv_rhs => rw [← hsumv]
  rw [inner_add_left, inner_add_right, inner_add_right, horth, hqp, add_zero, zero_add,
    Complex.add_re]

/-! ### Abel summation and the Discrete Adiabatic Theorem -/

private theorem abel_summation_conj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (V X : ℕ → E →L[ℂ] E) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
        ((V (k + 1)).adjoint * X k * V (k + 1) - (V k).adjoint * X k * V k) =
      (V (m + 1)).adjoint * X m * V (m + 1) - (V 0).adjoint * X 0 * V 0 +
        ∑ k ∈ Finset.range m, (V (k + 1)).adjoint * (X k - X (k + 1)) * V (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hcomb :
        (V (m + 1)).adjoint * X m * V (m + 1) - (V (m + 1)).adjoint * X (m + 1) * V (m + 1) =
          (V (m + 1)).adjoint * (X m - X (m + 1)) * V (m + 1) := by
      noncomm_ring
    calc
      (V (m + 1)).adjoint * X m * V (m + 1) - (V 0).adjoint * X 0 * V 0 +
          (∑ k ∈ Finset.range m, (V (k + 1)).adjoint * (X k - X (k + 1)) * V (k + 1)) +
          ((V (m + 2)).adjoint * X (m + 1) * V (m + 2) -
            (V (m + 1)).adjoint * X (m + 1) * V (m + 1))
        = (V (m + 2)).adjoint * X (m + 1) * V (m + 2) - (V 0).adjoint * X 0 * V 0 +
            ((∑ k ∈ Finset.range m, (V (k + 1)).adjoint * (X k - X (k + 1)) * V (k + 1)) +
              ((V (m + 1)).adjoint * X m * V (m + 1) -
                (V (m + 1)).adjoint * X (m + 1) * V (m + 1))) := by abel
      _ = _ := by rw [hcomb]

/-- Discrete adiabatic evolution operator `V_k = W_{k-1} ⋯ W_0` along `s_j = j(1 - η)/M`. -/
noncomputable def adiabaticEvol {n : ℕ} (C : (Fin n → Bool) → ℝ) (η τ : ℝ) (M : ℕ) (k : ℕ) :
    EuclideanSpace ℂ (Fin n → Bool) →L[ℂ] EuclideanSpace ℂ (Fin n → Bool) :=
  iterMul (fun j => stepUnitary C (((j + 1 : ℕ) : ℝ) * ((1 - η) / (M : ℝ))) τ) k

/-- `adiabaticEvol` at step `0` is the identity operator. -/
@[simp]
theorem adiabaticEvol_zero {n : ℕ} (C : (Fin n → Bool) → ℝ) (η τ : ℝ) (M : ℕ) :
    adiabaticEvol C η τ M 0 = 1 :=
  iterMul_zero _

/-- Step recurrence for `adiabaticEvol`. -/
theorem adiabaticEvol_succ {n : ℕ} (C : (Fin n → Bool) → ℝ) (η τ : ℝ) (M k : ℕ) :
    adiabaticEvol C η τ M (k + 1) =
      stepUnitary C (((k + 1 : ℕ) : ℝ) * ((1 - η) / (M : ℝ))) τ * adiabaticEvol C η τ M k :=
  iterMul_succ _ k

/-- `adiabaticEvol` is an iterated product of `stepUnitary` operators. -/
theorem adiabaticEvol_eq_iterMul {n : ℕ} (C : (Fin n → Bool) → ℝ) (η τ : ℝ) (M k : ℕ) :
    adiabaticEvol C η τ M k =
      iterMul (fun j => stepUnitary C (((j + 1 : ℕ) : ℝ) * ((1 - η) / (M : ℝ))) τ) k := by
  rfl

private theorem proj_diff_decomp {R : Type*} [Ring R] {P Q P₀ : R}
    (h1 : P + Q = 1) (hP2 : P * P = P) (hP₀2 : P₀ * P₀ = P₀)
    (hPQ : P * Q = 0) (hQP : Q * P = 0) :
    let D := P - P₀
    D = (Q * D * P + P * D * Q) + (P * (D * D) * P - Q * (D * D) * Q) := by
  intro D
  have hPDP : P * D * P = P * (D * D) * P := by
    simp only [D, mul_sub, sub_mul, hP2, hP₀2, mul_assoc]
    have hL : P * (P * (P₀ * P)) = P * (P₀ * P) := by rw [← mul_assoc P P, hP2]
    rw [hL]; abel
  have hQDQ : Q * D * Q = -(Q * (D * D) * Q) := by
    have hQD : Q * D = -(Q * P₀) := by simp only [D, mul_sub, hQP, zero_sub]
    have hDQ : D * Q = -(P₀ * Q) := by simp only [D, sub_mul, hPQ, zero_sub]
    have hre : Q * (D * D) * Q = (Q * D) * (D * Q) := by simp only [mul_assoc]
    calc
      Q * D * Q = -(Q * P₀ * Q) := by rw [hQD, neg_mul]
      _ = -(Q * (P₀ * P₀) * Q) := by rw [hP₀2]
      _ = -((Q * P₀) * (P₀ * Q)) := by simp only [mul_assoc]
      _ = -((Q * D) * (D * Q)) := by rw [hQD, hDQ, neg_mul_neg]
      _ = -(Q * (D * D) * Q) := by rw [hre]
  have hsplit : D = P * D * P + Q * D * Q + Q * D * P + P * D * Q := by
    calc
      D = 1 * D * 1 := by simp
      _ = (P + Q) * D * (P + Q) := by rw [h1]
      _ = _ := by noncomm_ring
  calc
    D = P * D * P + Q * D * Q + Q * D * P + P * D * Q := hsplit
    _ = P * (D * D) * P + -(Q * (D * D) * Q) + Q * D * P + P * D * Q := by rw [hPDP, hQDQ]
    _ = (Q * D * P + P * D * Q) + (P * (D * D) * P - Q * (D * D) * Q) := by abel

/-- Operator norm bound `‖adiabaticEvol C η τ M k‖ ≤ 1`. -/
theorem norm_adiabaticEvol_le {n : ℕ} (C : (Fin n → Bool) → ℝ) (η τ : ℝ) (M : ℕ) :
    ∀ k : ℕ, ‖adiabaticEvol C η τ M k‖ ≤ 1
  | 0 => by rw [adiabaticEvol_zero]; exact ContinuousLinearMap.norm_id_le
  | k + 1 => by
    rw [adiabaticEvol_succ]
    exact (norm_mul_le _ _).trans
      ((mul_le_mul (norm_stepUnitary_le C _ τ) (norm_adiabaticEvol_le C η τ M k) (norm_nonneg _)
        zero_le_one).trans (by norm_num))

/-- `adiabaticEvol` preserves vector norms. -/
theorem norm_adiabaticEvol_apply {n : ℕ} (C : (Fin n → Bool) → ℝ) (η τ : ℝ) (M : ℕ)
    (x : EuclideanSpace ℂ (Fin n → Bool)) :
    ∀ k : ℕ, ‖adiabaticEvol C η τ M k x‖ = ‖x‖
  | 0 => by simp [adiabaticEvol_zero]
  | k + 1 => by
    rw [adiabaticEvol_succ]
    change ‖stepUnitary C _ τ (adiabaticEvol C η τ M k x)‖ = ‖x‖
    rw [norm_stepUnitary_apply, norm_adiabaticEvol_apply C η τ M x k]

private theorem discrete_adiabatic_tele {n : ℕ} (C : (Fin n → Bool) → ℝ) {η Δ τ : ℝ} (m : ℕ)
    (hη0 : 0 < η) (hη1 : η < 1) (hΔ : 0 < Δ) (hτ : 0 < τ)
    (hgap : ∀ s ∈ Set.Icc (0 : ℝ) (1 - η),
      ∀ i : Fin (2 ^ n), i ≠ groundIdx n → Δ ≤ hamEigs C s i - groundEnergy C s)
    (hsmall : τ * (2 * (‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerHamiltonian n)‖ +
      ‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (costHamiltonian C)‖) + 1) ≤ Real.pi) :
    let h : ℝ := (1 - η) / ((m + 1 : ℕ) : ℝ)
    let s : ℕ → ℝ := fun k => (k : ℝ) * h
    let V := adiabaticEvol C η τ (m + 1)
    let D_op : ℕ → _ := fun k => groundProj C (s (k + 1)) - groundProj C (s k)
    let Y : ℕ → _ := fun k => discResolvent C (s (k + 1)) τ * D_op k * groundProj C (s (k + 1))
    let X : ℕ → _ := fun k => Y k + (Y k).adjoint
    let E_op : ℕ → _ := fun k =>
      groundProj C (s (k + 1)) * (D_op k * D_op k) * groundProj C (s (k + 1)) -
        excitedProj C (s (k + 1)) * (D_op k * D_op k) * excitedProj C (s (k + 1))
    (V (m + 1)).adjoint * groundProj C (1 - η) * V (m + 1) - groundProj C 0 =
      ((V (m + 1)).adjoint * X m * V (m + 1) - (V 0).adjoint * X 0 * V 0 +
        ∑ k ∈ Finset.range m, (V (k + 1)).adjoint * (X k - X (k + 1)) * V (k + 1)) +
      ∑ k ∈ Finset.range (m + 1), (V k).adjoint * E_op k * V k := by
  intro h s V D_op Y X E_op
  have hh_pos : 0 < h := by positivity
  have hs_mem : ∀ k ≤ m + 1, s k ∈ Set.Icc (0 : ℝ) (1 - η) := by
    intro k hk
    refine ⟨by positivity, ?_⟩
    have hk' : (k : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hk
    have hmul : (k : ℝ) * h ≤ ((m + 1 : ℕ) : ℝ) * h :=
      mul_le_mul_of_nonneg_right hk' hh_pos.le
    rwa [show ((m + 1 : ℕ) : ℝ) * h = 1 - η from
      mul_div_cancel₀ _ (by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0)] at hmul
  have hs0 : s 0 = 0 := by simp [s]
  have hsM : s (m + 1) = 1 - η := by
    simp only [s, h]
    exact mul_div_cancel₀ _ (by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0)
  have hD_adj : ∀ k, (D_op k).adjoint = D_op k := fun k => by simp [D_op, groundProj_adjoint]
  have hW_comm_P : ∀ k,
      (stepUnitary C (s (k + 1)) τ).adjoint * groundProj C (s (k + 1)) *
        stepUnitary C (s (k + 1)) τ = groundProj C (s (k + 1)) := by
    intro k
    rw [mul_assoc, groundProj_mul_stepUnitary C (s (k + 1)) τ, ← mul_assoc,
      stepUnitary_adjoint_mul_self, one_mul]
  rw [← hsM, ← hs0]
  have hadj1 : (1 : EuclideanSpace ℂ (Fin n → Bool) →L[ℂ] EuclideanSpace ℂ (Fin n → Bool)).adjoint =
      1 := ContinuousLinearMap.adjoint_id
  have hsum1 :
      (V (m + 1)).adjoint * groundProj C (s (m + 1)) * V (m + 1) - groundProj C (s 0) =
        ∑ k ∈ Finset.range (m + 1),
          ((V (k + 1)).adjoint * groundProj C (s (k + 1)) * V (k + 1) -
            (V k).adjoint * groundProj C (s k) * V k) := by
    have hsub :=
      Finset.sum_range_sub (fun k => (V k).adjoint * groundProj C (s k) * V k) (m + 1)
    have hV0 : (V 0).adjoint * groundProj C (s 0) * V 0 = groundProj C (s 0) := by
      simp only [V, adiabaticEvol_zero, hadj1, one_mul, mul_one]
    rw [hV0] at hsub
    exact hsub.symm
  rw [hsum1, ← abel_summation_conj V X m, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k + 1 ≤ m + 1 := Finset.mem_range.mp hk
  have hs_le1 : 0 ≤ s (k + 1) ∧ s (k + 1) ≤ 1 :=
    ⟨(hs_mem (k + 1) hk_le).1, (hs_mem (k + 1) hk_le).2.trans (by linarith)⟩
  have hV_step : V (k + 1) = stepUnitary C (s (k + 1)) τ * V k :=
    adiabaticEvol_succ C η τ (m + 1) k
  have hstep1 :
      (V (k + 1)).adjoint * groundProj C (s (k + 1)) * V (k + 1) -
        (V k).adjoint * groundProj C (s k) * V k = (V k).adjoint * D_op k * V k := by
    rw [hV_step, clm_adjoint_mul]
    have h1 : (V k).adjoint * (stepUnitary C (s (k + 1)) τ).adjoint * groundProj C (s (k + 1)) *
          (stepUnitary C (s (k + 1)) τ * V k) =
        (V k).adjoint * ((stepUnitary C (s (k + 1)) τ).adjoint * groundProj C (s (k + 1)) *
          stepUnitary C (s (k + 1)) τ) * V k := by
      simp only [mul_assoc]
    rw [h1, hW_comm_P]
    simp only [D_op]; noncomm_ring
  have hD_decomp :
      D_op k = ((stepUnitary C (s (k + 1)) τ).adjoint * X k * stepUnitary C (s (k + 1)) τ - X k) +
        E_op k := by
    have hcomm := commutator_solve_symm C hs_le1.1 hs_le1.2 hτ hΔ (hgap _ (hs_mem (k + 1) hk_le))
      hsmall (hD_adj k)
    have hXeq : X k = discResolvent C (s (k + 1)) τ * D_op k * groundProj C (s (k + 1)) +
        groundProj C (s (k + 1)) * D_op k * (discResolvent C (s (k + 1)) τ).adjoint := by
      simp only [X, Y, clm_adjoint_mul, groundProj_adjoint, hD_adj, mul_assoc]
    rw [hXeq, hcomm]
    exact proj_diff_decomp (groundProj_add_excitedProj C (s (k + 1)))
      (groundProj_mul_self C (s (k + 1))) (groundProj_mul_self C (s k))
      (groundProj_mul_excitedProj C (s (k + 1))) (excitedProj_mul_groundProj C (s (k + 1)))
  rw [hstep1, hD_decomp]
  have hV_conj :
      (V k).adjoint * ((stepUnitary C (s (k + 1)) τ).adjoint * X k *
          stepUnitary C (s (k + 1)) τ - X k) * V k =
        (V (k + 1)).adjoint * X k * V (k + 1) - (V k).adjoint * X k * V k := by
    rw [hV_step, clm_adjoint_mul]; noncomm_ring
  rw [mul_add, add_mul, hV_conj]

private theorem discrete_adiabatic_second_diff_le {n : ℕ} (C : (Fin n → Bool) → ℝ)
    {s₀ s₁ s₂ h Δ : ℝ} (hh : 0 < h) (h10 : s₁ - s₀ = h) (h21 : s₂ - s₁ = h) (hΔ : 0 < Δ)
    (hgap₀ : ∀ i : Fin (2 ^ n), i ≠ groundIdx n → Δ ≤ hamEigs C s₀ i - groundEnergy C s₀)
    (hgap₁ : ∀ i : Fin (2 ^ n), i ≠ groundIdx n → Δ ≤ hamEigs C s₁ i - groundEnergy C s₁)
    (hgap₂ : ∀ i : Fin (2 ^ n), i ≠ groundIdx n → Δ ≤ hamEigs C s₂ i - groundEnergy C s₂) :
    ‖(groundProj C s₂ - groundProj C s₁) - (groundProj C s₁ - groundProj C s₀)‖ ≤
      48 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * h ^ 2 := by
  have hdecomp :
      (groundProj C s₂ - groundProj C s₁) - (groundProj C s₁ - groundProj C s₀) =
        ((groundProj C s₂ - groundProj C s₁) - (h : ℂ) • groundProjDeriv C s₁) -
        ((groundProj C s₁ - groundProj C s₀) - (h : ℂ) • groundProjDeriv C s₀) +
        (h : ℂ) • (groundProjDeriv C s₁ - groundProjDeriv C s₀) := by
    rw [smul_sub]; abel
  rw [hdecomp]
  have ht1 := norm_groundProj_taylor_le C hΔ hgap₁ hgap₂
  have ht2 := norm_groundProj_taylor_le C hΔ hgap₀ hgap₁
  have ht3 := norm_groundProjDeriv_sub_le C hΔ hgap₀ hgap₁
  rw [h21] at ht1
  rw [h10] at ht2 ht3
  rw [abs_of_pos hh] at ht3
  have ht3' : ‖(h : ℂ) • (groundProjDeriv C s₁ - groundProjDeriv C s₀)‖ ≤
      20 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * h ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
    calc
      h * ‖groundProjDeriv C s₁ - groundProjDeriv C s₀‖
        ≤ h * (20 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * h) := mul_le_mul_of_nonneg_left ht3 hh.le
      _ = 20 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * h ^ 2 := by ring
  have hsum_eq :
      14 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * h ^ 2 + 14 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * h ^ 2 +
        20 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * h ^ 2 = 48 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * h ^ 2 := by ring
  calc
    ‖((groundProj C s₂ - groundProj C s₁) - (h : ℂ) • groundProjDeriv C s₁) -
        ((groundProj C s₁ - groundProj C s₀) - (h : ℂ) • groundProjDeriv C s₀) +
        (h : ℂ) • (groundProjDeriv C s₁ - groundProjDeriv C s₀)‖
      ≤ ‖((groundProj C s₂ - groundProj C s₁) - (h : ℂ) • groundProjDeriv C s₁) -
          ((groundProj C s₁ - groundProj C s₀) - (h : ℂ) • groundProjDeriv C s₀)‖ +
        ‖(h : ℂ) • (groundProjDeriv C s₁ - groundProjDeriv C s₀)‖ := norm_add_le _ _
    _ ≤ (‖(groundProj C s₂ - groundProj C s₁) - (h : ℂ) • groundProjDeriv C s₁‖ +
          ‖(groundProj C s₁ - groundProj C s₀) - (h : ℂ) • groundProjDeriv C s₀‖) +
        ‖(h : ℂ) • (groundProjDeriv C s₁ - groundProjDeriv C s₀)‖ := by
          gcongr; exact norm_sub_le _ _
    _ ≤ (14 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * h ^ 2 + 14 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * h ^ 2) +
          20 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * h ^ 2 := by linarith
    _ = 48 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * h ^ 2 := hsum_eq

private theorem discrete_adiabatic_Y_diff_le {n : ℕ} (C : (Fin n → Bool) → ℝ)
    {s₀ s₁ s₂ h τ Δ : ℝ} (hh : 0 < h) (h10 : s₁ - s₀ = h) (h21 : s₂ - s₁ = h)
    (hs₁0 : 0 ≤ s₁) (hs₁1 : s₁ ≤ 1) (hs₂0 : 0 ≤ s₂) (hs₂1 : s₂ ≤ 1)
    (hτ : 0 < τ) (hΔ : 0 < Δ)
    (hgap₀ : ∀ i : Fin (2 ^ n), i ≠ groundIdx n → Δ ≤ hamEigs C s₀ i - groundEnergy C s₀)
    (hgap₁ : ∀ i : Fin (2 ^ n), i ≠ groundIdx n → Δ ≤ hamEigs C s₁ i - groundEnergy C s₁)
    (hgap₂ : ∀ i : Fin (2 ^ n), i ≠ groundIdx n → Δ ≤ hamEigs C s₂ i - groundEnergy C s₂)
    (hsmall : τ * (2 * (‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerHamiltonian n)‖ +
      ‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (costHamiltonian C)‖) + 1) ≤ Real.pi) :
    let Dnorm := ‖diffHam C‖
    let CRt := 2 * Real.pi * Dnorm / Δ ^ 2 + Real.pi ^ 2 * Dnorm * Real.exp Real.pi / (2 * Δ ^ 2)
    ‖discResolvent C s₂ τ * (groundProj C s₂ - groundProj C s₁) * groundProj C s₂ -
        discResolvent C s₁ τ * (groundProj C s₁ - groundProj C s₀) * groundProj C s₁‖ ≤
      (CRt * (4 * Dnorm / Δ) + (Real.pi / (2 * Δ)) * (48 * Dnorm ^ 2 / Δ ^ 2) +
        (Real.pi / (2 * Δ)) * (4 * Dnorm / Δ) * (4 * Dnorm / Δ)) * (h ^ 2 / τ) := by
  intro Dnorm CRt
  set D0 := groundProj C s₁ - groundProj C s₀
  set D1 := groundProj C s₂ - groundProj C s₁
  have hsp :
      discResolvent C s₂ τ * D1 * groundProj C s₂ - discResolvent C s₁ τ * D0 * groundProj C s₁ =
        (discResolvent C s₂ τ - discResolvent C s₁ τ) * D1 * groundProj C s₂ +
          discResolvent C s₁ τ * (D1 - D0) * groundProj C s₂ +
          discResolvent C s₁ τ * D0 * D1 := by
    simp only [D1]; noncomm_ring
  rw [hsp]
  have hD0 : ‖D0‖ ≤ 4 * Dnorm / Δ * h := by
    have hb := norm_groundProj_sub_le C hΔ hgap₀ hgap₁
    rwa [h10, abs_of_pos hh] at hb
  have hD1 : ‖D1‖ ≤ 4 * Dnorm / Δ * h := by
    have hb := norm_groundProj_sub_le C hΔ hgap₁ hgap₂
    rwa [h21, abs_of_pos hh] at hb
  have hD_diff : ‖D1 - D0‖ ≤ 48 * Dnorm ^ 2 / Δ ^ 2 * h ^ 2 :=
    discrete_adiabatic_second_diff_le C hh h10 h21 hΔ hgap₀ hgap₁ hgap₂
  have hRt_diff := norm_discResolvent_sub_le C hs₁0 hs₁1 hs₂0 hs₂1 hτ hΔ hgap₁ hgap₂ hsmall
  rw [h21, abs_of_pos hh] at hRt_diff
  have hRt := norm_discResolvent_le C hs₁0 hs₁1 hτ hΔ hgap₁ hsmall
  have ha : ‖(discResolvent C s₂ τ - discResolvent C s₁ τ) * D1 * groundProj C s₂‖ ≤
      CRt * (4 * Dnorm / Δ) * (h ^ 2 / τ) := by
    calc
      ‖(discResolvent C s₂ τ - discResolvent C s₁ τ) * D1 * groundProj C s₂‖
        ≤ ‖discResolvent C s₂ τ - discResolvent C s₁ τ‖ * ‖D1‖ * ‖groundProj C s₂‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (CRt * (h / τ)) * (4 * Dnorm / Δ * h) * 1 :=
          mul_le_mul (mul_le_mul hRt_diff hD1 (norm_nonneg _) (by positivity))
            (norm_groundProj_le C _) (norm_nonneg _) (by positivity)
      _ = CRt * (4 * Dnorm / Δ) * (h ^ 2 / τ) := by ring
  have hb : ‖discResolvent C s₁ τ * (D1 - D0) * groundProj C s₂‖ ≤
      (Real.pi / (2 * Δ)) * (48 * Dnorm ^ 2 / Δ ^ 2) * (h ^ 2 / τ) := by
    calc
      ‖discResolvent C s₁ τ * (D1 - D0) * groundProj C s₂‖
        ≤ ‖discResolvent C s₁ τ‖ * ‖D1 - D0‖ * ‖groundProj C s₂‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (Real.pi / (2 * τ * Δ)) * (48 * Dnorm ^ 2 / Δ ^ 2 * h ^ 2) * 1 :=
          mul_le_mul (mul_le_mul hRt hD_diff (norm_nonneg _) (by positivity))
            (norm_groundProj_le C _) (norm_nonneg _) (by positivity)
      _ = (Real.pi / (2 * Δ)) * (48 * Dnorm ^ 2 / Δ ^ 2) * (h ^ 2 / τ) := by field_simp
  have hc : ‖discResolvent C s₁ τ * D0 * D1‖ ≤
      (Real.pi / (2 * Δ)) * (4 * Dnorm / Δ) * (4 * Dnorm / Δ) * (h ^ 2 / τ) := by
    calc
      ‖discResolvent C s₁ τ * D0 * D1‖
        ≤ ‖discResolvent C s₁ τ‖ * ‖D0‖ * ‖D1‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (Real.pi / (2 * τ * Δ)) * (4 * Dnorm / Δ * h) * (4 * Dnorm / Δ * h) :=
          mul_le_mul (mul_le_mul hRt hD0 (norm_nonneg _) (by positivity)) hD1 (norm_nonneg _)
            (by positivity)
      _ = (Real.pi / (2 * Δ)) * (4 * Dnorm / Δ) * (4 * Dnorm / Δ) * (h ^ 2 / τ) := by field_simp
  calc
    ‖(discResolvent C s₂ τ - discResolvent C s₁ τ) * D1 * groundProj C s₂ +
        discResolvent C s₁ τ * (D1 - D0) * groundProj C s₂ + discResolvent C s₁ τ * D0 * D1‖
      ≤ ‖(discResolvent C s₂ τ - discResolvent C s₁ τ) * D1 * groundProj C s₂ +
          discResolvent C s₁ τ * (D1 - D0) * groundProj C s₂‖ +
        ‖discResolvent C s₁ τ * D0 * D1‖ := norm_add_le _ _
    _ ≤ (‖(discResolvent C s₂ τ - discResolvent C s₁ τ) * D1 * groundProj C s₂‖ +
          ‖discResolvent C s₁ τ * (D1 - D0) * groundProj C s₂‖) +
        ‖discResolvent C s₁ τ * D0 * D1‖ := by gcongr; exact norm_add_le _ _
    _ ≤ (CRt * (4 * Dnorm / Δ) * (h ^ 2 / τ) +
          (Real.pi / (2 * Δ)) * (48 * Dnorm ^ 2 / Δ ^ 2) * (h ^ 2 / τ)) +
        (Real.pi / (2 * Δ)) * (4 * Dnorm / Δ) * (4 * Dnorm / Δ) * (h ^ 2 / τ) := by linarith
    _ = (CRt * (4 * Dnorm / Δ) + (Real.pi / (2 * Δ)) * (48 * Dnorm ^ 2 / Δ ^ 2) +
          (Real.pi / (2 * Δ)) * (4 * Dnorm / Δ) * (4 * Dnorm / Δ)) * (h ^ 2 / τ) := by ring

/-- Discrete adiabatic theorem: along the uniform schedule `s_k = k(1 - η)/M` with step size `τ`,
`‖V_M^* P(1 - η) V_M - P(0)‖ ≤ K₁ / (M τ) + K₂ / M`. -/
theorem discrete_adiabatic_bound {n : ℕ} (C : (Fin n → Bool) → ℝ) {η Δ : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hΔ : 0 < Δ)
    (hgap : ∀ s ∈ Set.Icc (0 : ℝ) (1 - η),
      ∀ i : Fin (2 ^ n), i ≠ groundIdx n → Δ ≤ hamEigs C s i - groundEnergy C s) :
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
      ∀ (M : ℕ), 1 ≤ M → ∀ (τ : ℝ), 0 < τ →
        τ * (2 * (‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerHamiltonian n)‖ +
          ‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (costHamiltonian C)‖) + 1) ≤ Real.pi →
        ‖(adiabaticEvol C η τ M M).adjoint * groundProj C (1 - η) * adiabaticEvol C η τ M M -
            groundProj C 0‖ ≤
          K₁ / ((M : ℝ) * τ) + K₂ / (M : ℝ) := by
  let Dnorm := ‖diffHam C‖
  let CRt := 2 * Real.pi * Dnorm / Δ ^ 2 + Real.pi ^ 2 * Dnorm * Real.exp Real.pi / (2 * Δ ^ 2)
  let cX : ℝ := 2 * (Real.pi / (2 * Δ)) * (4 * Dnorm / Δ)
  let cXd : ℝ :=
    2 * (CRt * (4 * Dnorm / Δ) + (Real.pi / (2 * Δ)) * (48 * Dnorm ^ 2 / Δ ^ 2) +
      (Real.pi / (2 * Δ)) * (4 * Dnorm / Δ) * (4 * Dnorm / Δ))
  let K₁ : ℝ := 2 * cX + cXd
  let K₂ : ℝ := 2 * (4 * Dnorm / Δ) ^ 2
  refine ⟨K₁, K₂, by positivity, by positivity, fun M hM τ hτ hsmall => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  let h : ℝ := (1 - η) / ((m + 1 : ℕ) : ℝ)
  let s : ℕ → ℝ := fun k => (k : ℝ) * h
  have hh_pos : 0 < h := by positivity
  have hh_le : h ≤ 1 / ((m + 1 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hs_mem : ∀ k ≤ m + 1, s k ∈ Set.Icc (0 : ℝ) (1 - η) := by
    intro k hk
    refine ⟨by positivity, ?_⟩
    have hk' : (k : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hk
    have hmul : (k : ℝ) * h ≤ ((m + 1 : ℕ) : ℝ) * h :=
      mul_le_mul_of_nonneg_right hk' hh_pos.le
    rwa [show ((m + 1 : ℕ) : ℝ) * h = 1 - η from
      mul_div_cancel₀ _ (by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0)] at hmul
  have hs_le1 : ∀ k ≤ m + 1, 0 ≤ s k ∧ s k ≤ 1 := fun k hk =>
    ⟨(hs_mem k hk).1, (hs_mem k hk).2.trans (by linarith)⟩
  have hs_step : ∀ k : ℕ, s (k + 1) - s k = h := by intro k; simp only [s]; push_cast; ring
  let V := adiabaticEvol C η τ (m + 1)
  let D_op : ℕ → _ := fun k => groundProj C (s (k + 1)) - groundProj C (s k)
  let Y : ℕ → _ := fun k => discResolvent C (s (k + 1)) τ * D_op k * groundProj C (s (k + 1))
  let X : ℕ → _ := fun k => Y k + (Y k).adjoint
  let E_op : ℕ → _ := fun k =>
    groundProj C (s (k + 1)) * (D_op k * D_op k) * groundProj C (s (k + 1)) -
      excitedProj C (s (k + 1)) * (D_op k * D_op k) * excitedProj C (s (k + 1))
  have hconj_norm : ∀ (k : ℕ)
      (A : EuclideanSpace ℂ (Fin n → Bool) →L[ℂ] EuclideanSpace ℂ (Fin n → Bool)),
      ‖(V k).adjoint * A * V k‖ ≤ ‖A‖ := by
    intro k A
    have hVk : ‖V k‖ ≤ 1 := norm_adiabaticEvol_le C η τ (m + 1) k
    have hVka : ‖(V k).adjoint‖ ≤ 1 := by rwa [ContinuousLinearMap.adjoint.norm_map]
    calc
      ‖(V k).adjoint * A * V k‖ ≤ ‖(V k).adjoint‖ * ‖A‖ * ‖V k‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖A‖ * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hVka (norm_nonneg _)) hVk
          (norm_nonneg _) (by positivity)
      _ = ‖A‖ := by ring
  have hD_norm : ∀ k ≤ m, ‖D_op k‖ ≤ 4 * Dnorm / Δ * h := by
    intro k hk
    have hb := norm_groundProj_sub_le C hΔ (hgap _ (hs_mem k (by omega)))
      (hgap _ (hs_mem (k + 1) (by omega)))
    rwa [hs_step k, abs_of_pos hh_pos] at hb
  have hX_norm : ∀ k ≤ m, ‖X k‖ ≤ cX * (h / τ) := by
    intro k hk
    have hRt := norm_discResolvent_le C (hs_le1 (k + 1) (by omega)).1
      (hs_le1 (k + 1) (by omega)).2 hτ hΔ (hgap _ (hs_mem (k + 1) (by omega))) hsmall
    have hY_le : ‖Y k‖ ≤ (Real.pi / (2 * Δ)) * (4 * Dnorm / Δ) * (h / τ) := by
      calc
        ‖Y k‖ ≤ ‖discResolvent C (s (k + 1)) τ‖ * ‖D_op k‖ * ‖groundProj C (s (k + 1))‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (Real.pi / (2 * τ * Δ)) * (4 * Dnorm / Δ * h) * 1 :=
            mul_le_mul (mul_le_mul hRt (hD_norm k hk) (norm_nonneg _) (by positivity))
              (norm_groundProj_le C _) (norm_nonneg _) (by positivity)
        _ = (Real.pi / (2 * Δ)) * (4 * Dnorm / Δ) * (h / τ) := by field_simp
    calc
      ‖X k‖ ≤ ‖Y k‖ + ‖(Y k).adjoint‖ := norm_add_le _ _
      _ = 2 * ‖Y k‖ := by rw [ContinuousLinearMap.adjoint.norm_map, two_mul]
      _ ≤ cX * (h / τ) := by simp only [cX]; linarith
  have hE_norm : ∀ k ≤ m, ‖E_op k‖ ≤ K₂ * h ^ 2 := by
    intro k hk
    have hD2 : ‖D_op k * D_op k‖ ≤ (4 * Dnorm / Δ) ^ 2 * h ^ 2 :=
      (norm_mul_le _ _).trans
        ((mul_le_mul (hD_norm k hk) (hD_norm k hk) (norm_nonneg _) (by positivity)).trans
          (le_of_eq (by ring)))
    have hsand : ∀ P : EuclideanSpace ℂ (Fin n → Bool) →L[ℂ] EuclideanSpace ℂ (Fin n → Bool),
        ‖P‖ ≤ 1 → ‖P * (D_op k * D_op k) * P‖ ≤ (4 * Dnorm / Δ) ^ 2 * h ^ 2 := fun P hP => by
      calc
        ‖P * (D_op k * D_op k) * P‖ ≤ ‖P‖ * ‖D_op k * D_op k‖ * ‖P‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * ((4 * Dnorm / Δ) ^ 2 * h ^ 2) * 1 :=
          mul_le_mul (mul_le_mul hP hD2 (norm_nonneg _) zero_le_one) hP (norm_nonneg _)
            (by positivity)
        _ = (4 * Dnorm / Δ) ^ 2 * h ^ 2 := by ring
    exact (norm_sub_le _ _).trans (by
      simp only [K₂]
      linarith [hsand _ (norm_groundProj_le C (s (k + 1))),
        hsand _ (norm_excitedProj_le C (s (k + 1)))])
  have hX_diff_norm : ∀ k < m, ‖X k - X (k + 1)‖ ≤ cXd * (h ^ 2 / τ) := by
    intro k hk
    have hYd := discrete_adiabatic_Y_diff_le C hh_pos (hs_step k) (hs_step (k + 1))
      (hs_le1 (k + 1) (by omega)).1 (hs_le1 (k + 1) (by omega)).2
      (hs_le1 (k + 2) (by omega)).1 (hs_le1 (k + 2) (by omega)).2 hτ hΔ
      (hgap _ (hs_mem k (by omega))) (hgap _ (hs_mem (k + 1) (by omega)))
      (hgap _ (hs_mem (k + 2) (by omega))) hsmall
    have hXsub : X k - X (k + 1) = -((Y (k + 1) - Y k) + (Y (k + 1) - Y k).adjoint) := by
      simp only [X, map_sub]; abel
    rw [hXsub, norm_neg]
    calc
      ‖(Y (k + 1) - Y k) + (Y (k + 1) - Y k).adjoint‖
        ≤ ‖Y (k + 1) - Y k‖ + ‖(Y (k + 1) - Y k).adjoint‖ := norm_add_le _ _
      _ = 2 * ‖Y (k + 1) - Y k‖ := by rw [ContinuousLinearMap.adjoint.norm_map, two_mul]
      _ ≤ cXd * (h ^ 2 / τ) := by simp only [cXd]; linarith
  have htele := discrete_adiabatic_tele C m hη0 hη1 hΔ hτ hgap hsmall
  change ‖(V (m + 1)).adjoint * groundProj C (1 - η) * V (m + 1) - groundProj C 0‖ ≤ _
  rw [htele]
  have hM_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have h_div : h / τ ≤ 1 / (((m + 1 : ℕ) : ℝ) * τ) := by
    calc
      h / τ ≤ (1 / ((m + 1 : ℕ) : ℝ)) / τ := div_le_div_of_nonneg_right hh_le hτ.le
      _ = 1 / (((m + 1 : ℕ) : ℝ) * τ) := by rw [div_div]
  have hm_h2 : (m : ℝ) * (h ^ 2 / τ) ≤ 1 / (((m + 1 : ℕ) : ℝ) * τ) := by
    have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
    have hsq_le : h ^ 2 ≤ (1 / ((m + 1 : ℕ) : ℝ)) ^ 2 := pow_le_pow_left₀ hh_pos.le hh_le 2
    have hdiv_le : h ^ 2 / τ ≤ (1 / ((m + 1 : ℕ) : ℝ)) ^ 2 / τ :=
      div_le_div_of_nonneg_right hsq_le hτ.le
    calc
      (m : ℝ) * (h ^ 2 / τ)
        ≤ ((m + 1 : ℕ) : ℝ) * ((1 / ((m + 1 : ℕ) : ℝ)) ^ 2 / τ) :=
          mul_le_mul hm_le hdiv_le (div_nonneg (sq_nonneg h) hτ.le) hM_pos.le
      _ = 1 / (((m + 1 : ℕ) : ℝ) * τ) := by field_simp [hM_pos.ne']
  have hm1_h2 : ((m + 1 : ℕ) : ℝ) * h ^ 2 ≤ 1 / ((m + 1 : ℕ) : ℝ) := by
    have hsq_le : h ^ 2 ≤ (1 / ((m + 1 : ℕ) : ℝ)) ^ 2 := pow_le_pow_left₀ hh_pos.le hh_le 2
    calc
      ((m + 1 : ℕ) : ℝ) * h ^ 2 ≤ ((m + 1 : ℕ) : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le hM_pos.le
      _ = 1 / ((m + 1 : ℕ) : ℝ) := by field_simp [hM_pos.ne']
  have h12 :
      ‖(V (m + 1)).adjoint * X m * V (m + 1) - (V 0).adjoint * X 0 * V 0‖ ≤
        (2 * cX) * (1 / (((m + 1 : ℕ) : ℝ) * τ)) := by
    have h1 := (hconj_norm (m + 1) (X m)).trans (hX_norm m le_rfl)
    have h2 := (hconj_norm 0 (X 0)).trans (hX_norm 0 (Nat.zero_le m))
    calc
      ‖(V (m + 1)).adjoint * X m * V (m + 1) - (V 0).adjoint * X 0 * V 0‖
        ≤ ‖(V (m + 1)).adjoint * X m * V (m + 1)‖ + ‖(V 0).adjoint * X 0 * V 0‖ := norm_sub_le _ _
      _ ≤ (2 * cX) * (h / τ) := by linarith
      _ ≤ (2 * cX) * (1 / (((m + 1 : ℕ) : ℝ) * τ)) :=
          mul_le_mul_of_nonneg_left h_div (by positivity)
  have h3 :
      ‖∑ k ∈ Finset.range m, (V (k + 1)).adjoint * (X k - X (k + 1)) * V (k + 1)‖ ≤
        cXd * (1 / (((m + 1 : ℕ) : ℝ) * τ)) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ k ∈ Finset.range m, ‖(V (k + 1)).adjoint * (X k - X (k + 1)) * V (k + 1)‖
        ≤ ∑ _k ∈ Finset.range m, cXd * (h ^ 2 / τ) :=
          Finset.sum_le_sum fun k hk =>
            (hconj_norm (k + 1) _).trans (hX_diff_norm k (Finset.mem_range.mp hk))
      _ = cXd * ((m : ℝ) * (h ^ 2 / τ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ cXd * (1 / (((m + 1 : ℕ) : ℝ) * τ)) := mul_le_mul_of_nonneg_left hm_h2 (by positivity)
  have h4 :
      ‖∑ k ∈ Finset.range (m + 1), (V k).adjoint * E_op k * V k‖ ≤
        K₂ / ((m + 1 : ℕ) : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ k ∈ Finset.range (m + 1), ‖(V k).adjoint * E_op k * V k‖
        ≤ ∑ _k ∈ Finset.range (m + 1), K₂ * h ^ 2 :=
          Finset.sum_le_sum fun k hk =>
            (hconj_norm k _).trans (hE_norm k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
      _ = K₂ * (((m + 1 : ℕ) : ℝ) * h ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ K₂ * (1 / ((m + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hm1_h2 (by positivity)
      _ = K₂ / ((m + 1 : ℕ) : ℝ) := by ring
  calc
    ‖((V (m + 1)).adjoint * X m * V (m + 1) - (V 0).adjoint * X 0 * V 0 +
          ∑ k ∈ Finset.range m, (V (k + 1)).adjoint * (X k - X (k + 1)) * V (k + 1)) +
        ∑ k ∈ Finset.range (m + 1), (V k).adjoint * E_op k * V k‖
      ≤ ‖(V (m + 1)).adjoint * X m * V (m + 1) - (V 0).adjoint * X 0 * V 0 +
            ∑ k ∈ Finset.range m, (V (k + 1)).adjoint * (X k - X (k + 1)) * V (k + 1)‖ +
        ‖∑ k ∈ Finset.range (m + 1), (V k).adjoint * E_op k * V k‖ := norm_add_le _ _
    _ ≤ (‖(V (m + 1)).adjoint * X m * V (m + 1) - (V 0).adjoint * X 0 * V 0‖ +
          ‖∑ k ∈ Finset.range m, (V (k + 1)).adjoint * (X k - X (k + 1)) * V (k + 1)‖) +
        ‖∑ k ∈ Finset.range (m + 1), (V k).adjoint * E_op k * V k‖ := by
          gcongr; exact norm_add_le _ _
    _ ≤ ((2 * cX) * (1 / (((m + 1 : ℕ) : ℝ) * τ)) + cXd * (1 / (((m + 1 : ℕ) : ℝ) * τ))) +
          K₂ / ((m + 1 : ℕ) : ℝ) := by linarith
    _ = K₁ / (((m + 1 : ℕ) : ℝ) * τ) + K₂ / ((m + 1 : ℕ) : ℝ) := by simp only [K₁]; ring

/-! ### Initial state, final energy, and Lie–Trotter comparison -/

private theorem groundProj_zero_uniformState {n : ℕ} (hn : 1 ≤ n) (C : (Fin n → Bool) → ℝ) :
    groundProj C 0 (uniformState n) = uniformState n := by
  have heig : interpHam C 0 (uniformState n) = ((-(n : ℝ) / 2 : ℝ) : ℂ) • uniformState n := by
    rw [interpHam_zero, toEuclideanCLM_mixerHamiltonian_uniformState]
    congr 1; push_cast; ring
  have hlow : ∀ ψ : EuclideanSpace ℂ (Fin n → Bool),
      (-(n : ℝ) / 2) * ‖ψ‖ ^ 2 ≤ (inner ℂ ψ (interpHam C 0 ψ)).re := by
    intro ψ
    rw [inner_interpHam_re]
    simp only [zero_mul, sub_zero, zero_sub]
    have hsum_le :
        ∑ z : Fin n → Bool, ∑ j : Fin n,
            (starRingEnd ℂ (ψ.ofLp z) * ψ.ofLp (z + Pi.single j true)).re ≤
          (n : ℝ) * ‖ψ‖ ^ 2 := by
      rw [Finset.sum_comm]
      calc
        ∑ j : Fin n, ∑ z : Fin n → Bool,
            (starRingEnd ℂ (ψ.ofLp z) * ψ.ofLp (z + Pi.single j true)).re
          ≤ ∑ _j : Fin n, ‖ψ‖ ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hbi : ∑ z : Fin n → Bool, ‖ψ.ofLp (z + Pi.single j true)‖ ^ 2 = ‖ψ‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              refine Fintype.sum_equiv (Equiv.addRight (Pi.single j true)) _ _ fun _ => rfl
            calc
              ∑ z : Fin n → Bool,
                  (starRingEnd ℂ (ψ.ofLp z) * ψ.ofLp (z + Pi.single j true)).re
                ≤ ∑ z : Fin n → Bool,
                    (‖ψ.ofLp z‖ ^ 2 + ‖ψ.ofLp (z + Pi.single j true)‖ ^ 2) / 2 := by
                  refine Finset.sum_le_sum fun z _ => ?_
                  have h1 := Complex.re_le_norm
                    (starRingEnd ℂ (ψ.ofLp z) * ψ.ofLp (z + Pi.single j true))
                  rw [norm_mul, RCLike.norm_conj] at h1
                  nlinarith [sq_nonneg (‖ψ.ofLp z‖ - ‖ψ.ofLp (z + Pi.single j true)‖)]
              _ = (∑ z : Fin n → Bool, ‖ψ.ofLp z‖ ^ 2 +
                    ∑ z : Fin n → Bool, ‖ψ.ofLp (z + Pi.single j true)‖ ^ 2) / 2 := by
                  rw [← Finset.sum_div, Finset.sum_add_distrib]
              _ = (‖ψ‖ ^ 2 + ‖ψ‖ ^ 2) / 2 := by rw [← EuclideanSpace.norm_sq_eq, hbi]
              _ = ‖ψ‖ ^ 2 := by ring
        _ = (n : ℝ) * ‖ψ‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hlam0 : groundEnergy C 0 = -(n : ℝ) / 2 := by
    have hle1 : groundEnergy C 0 ≤ -(n : ℝ) / 2 := by
      have h := groundEnergy_mul_norm_sq_le C 0 (uniformState n)
      rw [heig, norm_uniformState, one_pow, mul_one, inner_smul_right,
        Complex.re_ofReal_mul, inner_self_re, norm_uniformState, one_pow, mul_one] at h
      exact h
    have hle2 : -(n : ℝ) / 2 ≤ groundEnergy C 0 := by
      let v := hamBasis C 0 (groundIdx n)
      have hv : ‖v‖ = 1 := (hamBasis C 0).orthonormal.1 _
      have heigv : interpHam C 0 v = (groundEnergy C 0 : ℂ) • v := by
        rw [groundEnergy_eq_hamEigs]; exact interpHam_hamBasis C 0 (groundIdx n)
      have h := hlow v
      rw [heigv, hv, one_pow, mul_one, inner_smul_right, Complex.re_ofReal_mul, inner_self_re, hv,
        one_pow, mul_one] at h
      exact h
    exact le_antisymm hle1 hle2
  obtain ⟨Δ₀, hΔ₀, hgap₀⟩ :=
    exists_uniform_spectral_gap hn C (η := 1 / 2) (by norm_num) (by norm_num)
  have hQ0 : excitedProj C 0 (uniformState n) = 0 := by
    rw [excitedProj_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hi
    · simp
    · have hgap_i := hgap₀ 0 ⟨le_rfl, by norm_num⟩ i hi
      have hlt : groundEnergy C 0 < hamEigs C 0 i := by linarith
      have horth : inner ℂ (hamBasis C 0 i) (uniformState n) = 0 := by
        have h1 : inner ℂ (interpHam C 0 (hamBasis C 0 i)) (uniformState n) =
            inner ℂ (hamBasis C 0 i) (interpHam C 0 (uniformState n)) :=
          interpHam_isSymmetric C 0 _ _
        have hv : interpHam C 0 (hamBasis C 0 i) = (hamEigs C 0 i : ℂ) • hamBasis C 0 i :=
          interpHam_hamBasis C 0 i
        rw [hv, heig, ← hlam0, inner_smul_left, inner_smul_right] at h1
        simp only [Complex.conj_ofReal] at h1
        have hdiff : ((hamEigs C 0 i - groundEnergy C 0 : ℝ) : ℂ) *
            inner ℂ (hamBasis C 0 i) (uniformState n) = 0 := by
          push_cast; linear_combination h1
        exact (mul_eq_zero.mp hdiff).resolve_left (Complex.ofReal_ne_zero.mpr (sub_pos.mpr hlt).ne')
      simp [horth]
  have hsum := congrArg (fun T => T (uniformState n)) (groundProj_add_excitedProj C 0)
  simp only [add_apply, one_apply_eq_self, hQ0, add_zero] at hsum
  exact hsum

private theorem final_ground_cost_le {n : ℕ} (C : (Fin n → Bool) → ℝ) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    let ψ := hamBasis C (1 - η) (groundIdx n)
    (inner ℂ ψ (toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (costHamiltonian C) ψ)).re ≤
      minCost C + η / (1 - η) *
        ‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerHamiltonian n)‖ := by
  intro ψ
  obtain ⟨z_min, hz_min⟩ := exists_eq_minCost C
  have hψ_norm : ‖ψ‖ = 1 := (hamBasis C (1 - η)).orthonormal.1 _
  have hket_norm : ‖ket z_min‖ = 1 := by simp [norm_ket]
  have hopt : (inner ℂ ψ (interpHam C (1 - η) ψ)).re ≤
      (inner ℂ (ket z_min) (interpHam C (1 - η) (ket z_min))).re := by
    have hψ_eq : (inner ℂ ψ (interpHam C (1 - η) ψ)).re = groundEnergy C (1 - η) := by
      have heig : interpHam C (1 - η) ψ = (groundEnergy C (1 - η) : ℂ) • ψ := by
        rw [groundEnergy_eq_hamEigs]; exact interpHam_hamBasis C (1 - η) (groundIdx n)
      rw [heig, inner_smul_right, Complex.re_ofReal_mul, inner_self_re, hψ_norm, one_pow, mul_one]
    rw [hψ_eq]
    simpa [hket_norm] using groundEnergy_mul_norm_sq_le C (1 - η) (ket z_min)
  have hket_val : (inner ℂ (ket z_min) (interpHam C (1 - η) (ket z_min))).re =
      (1 - η) * minCost C := by
    rw [inner_interpHam_re]
    have hdiag : ∑ z : Fin n → Bool, C z * ‖(ket z_min).ofLp z‖ ^ 2 = minCost C := by
      rw [Finset.sum_eq_single z_min]
      · simp [ket_apply, hz_min]
      · intro z _ hne; simp [ket_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hoff : ∑ z : Fin n → Bool, ∑ j : Fin n,
        (starRingEnd ℂ ((ket z_min).ofLp z) * (ket z_min).ofLp (z + Pi.single j true)).re = 0 := by
      refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases hz : z = z_min
      · subst hz
        have hne : z + Pi.single j true ≠ z := by
          intro heq
          have hj := congrFun heq j
          have h1 : (Pi.single (M := fun _ : Fin n => Bool) j true) j = true :=
            Pi.single_eq_same (M := fun _ : Fin n => Bool) j true
          change z j + (Pi.single (M := fun _ : Fin n => Bool) j true) j = z j at hj
          rw [h1] at hj
          cases hzj : z j <;> simp_all
        simp [ket_apply, hne]
      · simp [ket_apply, hz]
    rw [hdiag, hoff]; ring
  have hψ_split :
      (inner ℂ ψ (interpHam C (1 - η) ψ)).re =
        η * (inner ℂ ψ (toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerHamiltonian n) ψ)).re +
          (1 - η) *
            (inner ℂ ψ (toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (costHamiltonian C) ψ)).re := by
    rw [interpHam_eq_add]
    simp only [sub_sub_cancel, add_apply, smul_apply, inner_add_right, inner_smul_right,
      Complex.add_re, Complex.re_ofReal_mul]
  have hB_low :
      -‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerHamiltonian n)‖ ≤
        (inner ℂ ψ (toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerHamiltonian n) ψ)).re := by
    have h1 := abs_le.mp (Complex.abs_re_le_norm
      (inner ℂ ψ (toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerHamiltonian n) ψ)))
    have h2 : ‖inner ℂ ψ (toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerHamiltonian n) ψ)‖ ≤
        ‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerHamiltonian n)‖ := by
      calc
        ‖inner ℂ ψ (toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerHamiltonian n) ψ)‖
          ≤ ‖ψ‖ * ‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerHamiltonian n) ψ‖ :=
            norm_inner_le_norm _ _
        _ ≤ ‖ψ‖ * (‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerHamiltonian n)‖ * ‖ψ‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ ψ) (norm_nonneg ψ)
        _ = ‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerHamiltonian n)‖ := by
            rw [hψ_norm]; ring
    linarith
  rw [hψ_split, hket_val] at hopt
  have h1m : 0 < 1 - η := by linarith
  have hcomb : (1 - η) *
      (inner ℂ ψ (toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (costHamiltonian C) ψ)).re ≤
      (1 - η) * minCost C +
        η * ‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerHamiltonian n)‖ := by nlinarith
  have hdiv := (le_div_iff₀' h1m).mpr hcomb
  calc
    (inner ℂ ψ (toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (costHamiltonian C) ψ)).re
      ≤ ((1 - η) * minCost C +
          η * ‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerHamiltonian n)‖) / (1 - η) :=
        hdiv
    _ = minCost C + η / (1 - η) *
          ‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerHamiltonian n)‖ := by
        field_simp [h1m.ne']

private theorem cost_expect_diff_of_excited_norm {n : ℕ} (C : (Fin n → Bool) → ℝ) (s : ℝ)
    {φ : EuclideanSpace ℂ (Fin n → Bool)} (hφ : ‖φ‖ = 1) :
    let ψ := hamBasis C s (groundIdx n)
    (inner ℂ φ (toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (costHamiltonian C) φ)).re -
        (inner ℂ ψ (toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (costHamiltonian C) ψ)).re ≤
      4 * ‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (costHamiltonian C)‖ *
        ‖excitedProj C s φ‖ := by
  intro ψ
  set H := toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (costHamiltonian C)
  have hH_adj : H.adjoint = H := by
    rw [Matrix.adjoint_toEuclideanCLM, (costHamiltonian_isHermitian C).eq]
  set p := groundProj C s φ
  set q := excitedProj C s φ
  have hφ_eq : φ = p + q := by
    have h := congrArg (fun T => T φ) (groundProj_add_excitedProj C s)
    simpa [p, q] using h.symm
  have hp_form : p = inner ℂ ψ φ • ψ := groundProj_apply C s φ
  have hψ_norm : ‖ψ‖ = 1 := (hamBasis C s).orthonormal.1 _
  have hp_norm_sq : ‖p‖ ^ 2 + ‖q‖ ^ 2 = 1 := by
    simpa [p, q, hφ] using pythagoras_ground_excited C s φ
  have hp_le : ‖p‖ ≤ 1 := by nlinarith [norm_nonneg p, sq_nonneg ‖q‖]
  have hq_le : ‖q‖ ≤ 1 := by nlinarith [norm_nonneg q, sq_nonneg ‖p‖]
  have hcoef_sq : ‖inner ℂ ψ φ‖ ^ 2 = 1 - ‖q‖ ^ 2 := by
    have hnormp : ‖p‖ = ‖inner ℂ ψ φ‖ := by rw [hp_form, norm_smul, hψ_norm, mul_one]
    rw [← hnormp]; linarith
  have hpp : (inner ℂ p (H p)).re = (1 - ‖q‖ ^ 2) * (inner ℂ ψ (H ψ)).re := by
    rw [hp_form, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
      Complex.conj_mul', ← Complex.ofReal_pow, hcoef_sq, Complex.re_ofReal_mul]
  have hexpand :
      (inner ℂ φ (H φ)).re - (inner ℂ ψ (H ψ)).re =
        -(‖q‖ ^ 2) * (inner ℂ ψ (H ψ)).re +
          (inner ℂ p (H q)).re + (inner ℂ q (H p)).re + (inner ℂ q (H q)).re := by
    conv_lhs => rw [hφ_eq]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right]
    simp only [Complex.add_re]
    rw [hpp]
    ring
  have hbound : ∀ x y : EuclideanSpace ℂ (Fin n → Bool),
      ‖x‖ ≤ 1 → |(inner ℂ x (H y)).re| ≤ ‖H‖ * ‖y‖ := by
    intro x y hx
    calc
      |(inner ℂ x (H y)).re| ≤ ‖inner ℂ x (H y)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖x‖ * ‖H y‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (‖H‖ * ‖y‖) := mul_le_mul hx (ContinuousLinearMap.le_opNorm H y) (norm_nonneg _)
          zero_le_one
      _ = ‖H‖ * ‖y‖ := one_mul _
  have hb1 : |(inner ℂ ψ (H ψ)).re| ≤ ‖H‖ := by simpa [hψ_norm] using hbound ψ ψ hψ_norm.le
  have hb2 : |(inner ℂ p (H q)).re| ≤ ‖H‖ * ‖q‖ := hbound p q hp_le
  have hb3 : |(inner ℂ q (H p)).re| ≤ ‖H‖ * ‖q‖ := by
    have hsym : inner ℂ q (H p) = starRingEnd ℂ (inner ℂ p (H q)) := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hH_adj, inner_conj_symm]
    rw [hsym, Complex.conj_re]
    exact hb2
  have hb4 : |(inner ℂ q (H q)).re| ≤ ‖H‖ * ‖q‖ := hbound q q hq_le
  have hq2_le : ‖q‖ ^ 2 ≤ ‖q‖ := by nlinarith [norm_nonneg q]
  rw [hexpand]
  have h1 : -(‖q‖ ^ 2) * (inner ℂ ψ (H ψ)).re ≤ ‖H‖ * ‖q‖ := by
    have ha := (abs_le.mp hb1).1
    nlinarith [norm_nonneg H, sq_nonneg ‖q‖]
  linarith [(abs_le.mp hb2).2, (abs_le.mp hb3).2, (abs_le.mp hb4).2]

private theorem qaoaUnitary_eq_iterMul {n : ℕ} (C : (Fin n → Bool) → ℝ) (η τ : ℝ) (M : ℕ) :
    let γ : Fin M → ℝ := fun k => τ * (((k.val + 1 : ℕ) : ℝ) * ((1 - η) / (M : ℝ)))
    let β : Fin M → ℝ := fun k =>
      τ * (1 - ((k.val + 1 : ℕ) : ℝ) * ((1 - η) / (M : ℝ))) / Real.pi
    ∀ m (hm : m ≤ M),
      toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
          (qaoaUnitary (costHamiltonian C) m (fun i => γ ⟨i.val, lt_of_lt_of_le i.isLt hm⟩)
            (fun i => β ⟨i.val, lt_of_lt_of_le i.isLt hm⟩)) =
        iterMul (fun k =>
          NormedSpace.exp ((-Complex.I * ((τ * (1 - ((k + 1 : ℕ) : ℝ) *
              ((1 - η) / (M : ℝ))) : ℝ) : ℂ)) •
              toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerHamiltonian n)) *
            NormedSpace.exp ((-Complex.I * ((τ * (((k + 1 : ℕ) : ℝ) *
              ((1 - η) / (M : ℝ))) : ℝ) : ℂ)) •
              toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (costHamiltonian C))) m := by
  intro γ β m
  induction m with
  | zero => intro _; simp [qaoaUnitary_zero]
  | succ m ih =>
    intro hm
    rw [qaoaUnitary_succ, map_mul, map_mul, iterMul_succ]
    have hinitγ : Fin.init (fun i : Fin (m + 1) => γ ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) =
        fun i : Fin m => γ ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hm)⟩ := by
      ext i; rfl
    have hinitβ : Fin.init (fun i : Fin (m + 1) => β ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) =
        fun i : Fin m => β ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hm)⟩ := by
      ext i; rfl
    rw [hinitγ, hinitβ, ih (Nat.le_of_succ_le hm)]
    congr 1
    congr 1
    · rw [toEuclideanCLM_mixerUnitary]
      congr 2
      simp only [β, Fin.last]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast
      field_simp [hpi]
    · rw [toEuclideanCLM_costUnitary]
      simp [γ, Fin.last]

private theorem excited_norm_sq_le_adiabatic_diff {n : ℕ} (hn : 1 ≤ n) (C : (Fin n → Bool) → ℝ)
    (η τ : ℝ) (M : ℕ) :
    ‖excitedProj C (1 - η) (adiabaticEvol C η τ M M (uniformState n))‖ ^ 2 ≤
      ‖(adiabaticEvol C η τ M M).adjoint * groundProj C (1 - η) * adiabaticEvol C η τ M M -
        groundProj C 0‖ := by
  set v := adiabaticEvol C η τ M M (uniformState n)
  have hv_norm : ‖v‖ = 1 := by rw [norm_adiabaticEvol_apply, norm_uniformState]
  have h1 : (inner ℂ (uniformState n) (groundProj C 0 (uniformState n))).re = 1 := by
    rw [groundProj_zero_uniformState hn C, inner_self_re, norm_uniformState, one_pow]
  have h2 : ‖groundProj C (1 - η) v‖ ^ 2 =
      (inner ℂ (uniformState n)
        (((adiabaticEvol C η τ M M).adjoint * groundProj C (1 - η) *
            adiabaticEvol C η τ M M) (uniformState n))).re := by
    rw [← inner_self_re]
    congr 1
    rw [← ContinuousLinearMap.adjoint_inner_right, groundProj_adjoint]
    change inner ℂ v ((groundProj C (1 - η) * groundProj C (1 - η)) v) = _
    rw [groundProj_mul_self]
    change inner ℂ (adiabaticEvol C η τ M M (uniformState n)) _ = _
    rw [← ContinuousLinearMap.adjoint_inner_right]
    rfl
  have hpyth : ‖groundProj C (1 - η) v‖ ^ 2 + ‖excitedProj C (1 - η) v‖ ^ 2 = 1 := by
    simpa [hv_norm] using pythagoras_ground_excited C (1 - η) v
  have hq_sq : ‖excitedProj C (1 - η) v‖ ^ 2 =
      (inner ℂ (uniformState n)
        ((groundProj C 0 -
          (adiabaticEvol C η τ M M).adjoint * groundProj C (1 - η) *
            adiabaticEvol C η τ M M) (uniformState n))).re := by
    rw [sub_apply, inner_sub_right, Complex.sub_re, h1, ← h2]
    linarith
  rw [hq_sq]
  calc
    (inner ℂ (uniformState n)
        ((groundProj C 0 -
          (adiabaticEvol C η τ M M).adjoint * groundProj C (1 - η) *
            adiabaticEvol C η τ M M) (uniformState n))).re
      ≤ ‖inner ℂ (uniformState n)
          ((groundProj C 0 -
            (adiabaticEvol C η τ M M).adjoint * groundProj C (1 - η) *
              adiabaticEvol C η τ M M) (uniformState n))‖ := Complex.re_le_norm _
    _ ≤ ‖uniformState n‖ *
          ‖(groundProj C 0 -
            (adiabaticEvol C η τ M M).adjoint * groundProj C (1 - η) *
              adiabaticEvol C η τ M M) (uniformState n)‖ := norm_inner_le_norm _ _
    _ ≤ ‖uniformState n‖ * (‖groundProj C 0 -
          (adiabaticEvol C η τ M M).adjoint * groundProj C (1 - η) *
            adiabaticEvol C η τ M M‖ * ‖uniformState n‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖(adiabaticEvol C η τ M M).adjoint * groundProj C (1 - η) *
          adiabaticEvol C η τ M M - groundProj C 0‖ := by
        rw [norm_uniformState, one_mul, mul_one, norm_sub_rev]

private theorem qaoa_trotter_bound {n : ℕ} (C : (Fin n → Bool) → ℝ) {η τ : ℝ} {M : ℕ}
    (hη0 : 0 < η) (hη1 : η < 1) (hM : 1 ≤ M) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    let Bop := toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerHamiltonian n)
    let Hop := toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (costHamiltonian C)
    let S : ℝ := ‖Bop‖ + ‖Hop‖
    let Ctr : ℝ := S ^ 2 * (1 + (2 + S) * Real.exp S + Real.exp (2 * S))
    let γ : Fin M → ℝ := fun k => τ * (((k.val + 1 : ℕ) : ℝ) * ((1 - η) / (M : ℝ)))
    let β : Fin M → ℝ := fun k =>
      τ * (1 - ((k.val + 1 : ℕ) : ℝ) * ((1 - η) / (M : ℝ))) / Real.pi
    ‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (qaoaUnitary (costHamiltonian C) M γ β) -
        adiabaticEvol C η τ M M‖ ≤ (M : ℝ) * (Ctr * τ ^ 2) := by
  intro Bop Hop S Ctr γ β
  let A : ℕ → EuclideanSpace ℂ (Fin n → Bool) →L[ℂ] EuclideanSpace ℂ (Fin n → Bool) := fun k =>
    NormedSpace.exp ((-Complex.I * ((τ * (1 - ((k + 1 : ℕ) : ℝ) *
        ((1 - η) / (M : ℝ))) : ℝ) : ℂ)) • Bop) *
      NormedSpace.exp ((-Complex.I * ((τ * (((k + 1 : ℕ) : ℝ) *
        ((1 - η) / (M : ℝ))) : ℝ) : ℂ)) • Hop)
  let B : ℕ → EuclideanSpace ℂ (Fin n → Bool) →L[ℂ] EuclideanSpace ℂ (Fin n → Bool) := fun k =>
    stepUnitary C (((k + 1 : ℕ) : ℝ) * ((1 - η) / (M : ℝ))) τ
  have hnorm_u : ∀ U ∈ unitaryGroup (Fin n → Bool) ℂ,
      ‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) U‖ ≤ 1 := by
    intro U hU
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul, (mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU x]
  have hA_norm : ∀ k, ‖A k‖ ≤ 1 := by
    intro k
    have h1 : NormedSpace.exp ((-Complex.I * ((τ * (1 - ((k + 1 : ℕ) : ℝ) *
        ((1 - η) / (M : ℝ))) : ℝ) : ℂ)) • Bop) =
        toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
          (NormedSpace.exp ((-Complex.I * ((τ * (1 - ((k + 1 : ℕ) : ℝ) *
            ((1 - η) / (M : ℝ))) : ℝ) : ℂ)) • mixerHamiltonian n)) := by
      rw [toEuclideanCLM_exp, map_smul]
    have h2 : NormedSpace.exp ((-Complex.I * ((τ * (((k + 1 : ℕ) : ℝ) *
        ((1 - η) / (M : ℝ))) : ℝ) : ℂ)) • Hop) =
        toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
          (NormedSpace.exp ((-Complex.I * ((τ * (((k + 1 : ℕ) : ℝ) *
            ((1 - η) / (M : ℝ))) : ℝ) : ℂ)) • costHamiltonian C)) := by
      rw [toEuclideanCLM_exp, map_smul]
    have hu1 := exp_neg_I_smul_mem_unitaryGroup (mixerHamiltonian_isHermitian n)
      (τ * (1 - ((k + 1 : ℕ) : ℝ) * ((1 - η) / (M : ℝ))))
    have hu2 := exp_neg_I_smul_mem_unitaryGroup (costHamiltonian_isHermitian C)
      (τ * (((k + 1 : ℕ) : ℝ) * ((1 - η) / (M : ℝ))))
    calc
      ‖A k‖ ≤ ‖NormedSpace.exp ((-Complex.I * ((τ * (1 - ((k + 1 : ℕ) : ℝ) *
            ((1 - η) / (M : ℝ))) : ℝ) : ℂ)) • Bop)‖ *
          ‖NormedSpace.exp ((-Complex.I * ((τ * (((k + 1 : ℕ) : ℝ) *
            ((1 - η) / (M : ℝ))) : ℝ) : ℂ)) • Hop)‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul (h1 ▸ hnorm_u _ hu1) (h2 ▸ hnorm_u _ hu2) (norm_nonneg _)
          zero_le_one
      _ = 1 := one_mul 1
  have hB_norm : ∀ k, ‖B k‖ ≤ 1 := fun k => norm_stepUnitary_le C _ τ
  rw [qaoaUnitary_eq_iterMul C η τ M M le_rfl, adiabaticEvol_eq_iterMul C η τ M M]
  refine (norm_iterMul_sub_le A B hA_norm hB_norm M).trans ?_
  have hstep : ∀ k ∈ Finset.range M, ‖A k - B k‖ ≤ Ctr * τ ^ 2 := by
    intro k hk
    have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    have hM_real : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    set sk : ℝ := ((k + 1 : ℕ) : ℝ) * ((1 - η) / (M : ℝ))
    have hs0 : 0 ≤ sk := by positivity
    have hs1 : sk ≤ 1 := by
      calc
        sk ≤ (M : ℝ) * ((1 - η) / (M : ℝ)) := mul_le_mul_of_nonneg_right hk_le (by positivity)
        _ = 1 - η := mul_div_cancel₀ _ hM_real.ne'
        _ ≤ 1 := by linarith
    set Xk := (-Complex.I * ((τ * (1 - sk) : ℝ) : ℂ)) • Bop
    set Yk := (-Complex.I * ((τ * sk : ℝ) : ℂ)) • Hop
    have hsum_XY : Xk + Yk = (-Complex.I * (τ : ℂ)) • interpHam C sk := by
      simp only [Xk, Yk, interpHam_eq_add, Bop, Hop, smul_add, smul_smul]
      congr 1 <;> congr 1 <;> push_cast <;> ring
    have hAk : A k = NormedSpace.exp Xk * NormedSpace.exp Yk := rfl
    have hBk : B k = NormedSpace.exp (Xk + Yk) := by
      change stepUnitary C sk τ = NormedSpace.exp (Xk + Yk)
      rw [stepUnitary_eq_exp, hsum_XY]
    rw [hAk, hBk]
    have hnormX : ‖Xk‖ ≤ τ * ‖Bop‖ := by
      simp only [Xk, norm_smul, norm_neg, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ0, abs_of_nonneg (sub_nonneg.mpr hs1)]
      calc
        τ * (1 - sk) * ‖Bop‖ ≤ τ * 1 * ‖Bop‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) hτ0.le) (norm_nonneg _)
        _ = τ * ‖Bop‖ := by ring
    have hnormY : ‖Yk‖ ≤ τ * ‖Hop‖ := by
      simp only [Yk, norm_smul, norm_neg, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ0, abs_of_nonneg hs0]
      calc
        τ * sk * ‖Hop‖ ≤ τ * 1 * ‖Hop‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs1 hτ0.le) (norm_nonneg _)
        _ = τ * ‖Hop‖ := by ring
    have hsum_le : ‖Xk‖ + ‖Yk‖ ≤ τ * S := by simp only [S]; linarith
    have hsum_leS : ‖Xk‖ + ‖Yk‖ ≤ S := by
      calc ‖Xk‖ + ‖Yk‖ ≤ τ * S := hsum_le
        _ ≤ 1 * S := mul_le_mul_of_nonneg_right hτ1 (by positivity)
        _ = S := one_mul S
    refine (norm_trotter_step_le Xk Yk).trans ?_
    have h1 : (‖Xk‖ + ‖Yk‖) ^ 2 ≤ (τ * S) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsum_le 2
    have h2 : 1 + (2 + (‖Xk‖ + ‖Yk‖)) * Real.exp (‖Xk‖ + ‖Yk‖) +
        Real.exp (2 * (‖Xk‖ + ‖Yk‖)) ≤ 1 + (2 + S) * Real.exp S + Real.exp (2 * S) := by
      have ha : (2 + (‖Xk‖ + ‖Yk‖)) * Real.exp (‖Xk‖ + ‖Yk‖) ≤ (2 + S) * Real.exp S :=
        mul_le_mul (by linarith) (Real.exp_le_exp.mpr hsum_leS) (Real.exp_pos _).le (by positivity)
      have hb : Real.exp (2 * (‖Xk‖ + ‖Yk‖)) ≤ Real.exp (2 * S) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith
    calc
      (‖Xk‖ + ‖Yk‖) ^ 2 *
          (1 + (2 + (‖Xk‖ + ‖Yk‖)) * Real.exp (‖Xk‖ + ‖Yk‖) + Real.exp (2 * (‖Xk‖ + ‖Yk‖)))
        ≤ (τ * S) ^ 2 * (1 + (2 + S) * Real.exp S + Real.exp (2 * S)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = Ctr * τ ^ 2 := by simp only [Ctr]; ring
  calc
    ∑ k ∈ Finset.range M, ‖A k - B k‖
      ≤ ∑ _k ∈ Finset.range M, Ctr * τ ^ 2 := Finset.sum_le_sum hstep
    _ = (M : ℝ) * (Ctr * τ ^ 2) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ### Main Theorem: Equation (8) (`main.tex:277-280`) -/

/-- Equation (8) (`main.tex:277-280`, originally Farhi–Goldstone–Gutmann 2014): for any classical
objective `C : (Fin n → Bool) → ℝ`, the optimal `p`-layer QAOA energy over the parameter box
`γ ∈ [0, 2π]^p`, `β ∈ [0, π]^p` converges to `min_z C(z)` as `p → ∞`. -/
theorem tendsto_qaoaInfExpect {n : ℕ} (C : (Fin n → Bool) → ℝ) :
    Filter.Tendsto (qaoaInfExpect C) Filter.atTop (nhds (minCost C)) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hconst : qaoaInfExpect C = fun _ => minCost C := by
      funext p
      refine le_antisymm ?_ (minCost_le_qaoaInfExpect C p)
      have h0 : qaoaExpect (costHamiltonian C) p 0 0 = minCost C := by
        rw [qaoaExpect_eq_sum]
        have hsum_prob :
            ∑ z : Fin 0 → Bool, ‖(qaoaState (costHamiltonian C) p 0 0).ofLp z‖ ^ 2 = 1 := by
          simpa [measureProb] using
            measureProb_qaoaState_univ (costHamiltonian_isHermitian C) p 0 0
        have huniq : ∀ z : Fin 0 → Bool, C z = minCost C := by
          intro z
          obtain ⟨z₀, hz₀⟩ := exists_eq_minCost C
          rw [Subsingleton.elim z z₀, hz₀]
        simp_rw [huniq]
        rw [← Finset.mul_sum, hsum_prob, mul_one]
      rw [← h0]
      exact qaoaInfExpect_le C p 0 0 (fun _ => ⟨le_rfl, by positivity⟩)
        (fun _ => ⟨le_rfl, Real.pi_pos.le⟩)
    rw [hconst]
    exact tendsto_const_nhds
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    rw [Metric.tendsto_atTop]
    intro ε hε
    let Bop := toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerHamiltonian n)
    let Hop := toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (costHamiltonian C)
    let η : ℝ := min (1 / 2) (ε / (4 * (‖Bop‖ + 1)))
    have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
    have hη_le_half : η ≤ 1 / 2 := min_le_left _ _
    have hη1 : η < 1 := by linarith
    have hη_cost : η / (1 - η) * ‖Bop‖ < ε / 2 := by
      have hη_le2 : η ≤ ε / (4 * (‖Bop‖ + 1)) := min_le_right _ _
      have hdiv : η / (1 - η) ≤ 2 * η := by
        rw [div_le_iff₀ (by linarith : 0 < 1 - η)]; nlinarith
      calc
        η / (1 - η) * ‖Bop‖ ≤ (2 * η) * ‖Bop‖ := mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
        _ ≤ (2 * (ε / (4 * (‖Bop‖ + 1)))) * ‖Bop‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (2 * (ε / (4 * (‖Bop‖ + 1)))) * (‖Bop‖ + 1) := by
            have hpos : 0 < 2 * (ε / (4 * (‖Bop‖ + 1))) := by positivity
            linarith
        _ = ε / 2 := by
            have hnz : ‖Bop‖ + 1 ≠ 0 := by positivity
            field_simp [hnz]; ring
    obtain ⟨Δ, hΔ, hgap⟩ := exists_uniform_spectral_gap hn C hη0 hη1
    obtain ⟨K₁, K₂, hK₁, hK₂, had⟩ := discrete_adiabatic_bound C hη0 hη1 hΔ hgap
    let S : ℝ := ‖Bop‖ + ‖Hop‖
    let Ctr : ℝ := S ^ 2 * (1 + (2 + S) * Real.exp S + Real.exp (2 * S))
    let δ : ℝ := ε / (16 * (‖Hop‖ + 1))
    have hδ : 0 < δ := by positivity
    obtain ⟨K, hK⟩ := exists_nat_gt (max (max 2 (2 * S + 1))
      (max ((K₁ + K₂ + 1) / δ ^ 2) ((Ctr + 1) / δ)))
    have hK_ge2 : (2 : ℝ) < (K : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hK
    have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
    have hK_S : 2 * S + 1 < (K : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hK
    have hK_ad : (K₁ + K₂ + 1) / δ ^ 2 < (K : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hK
    have hK_tr : (Ctr + 1) / δ < (K : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hK
    let M : ℕ := K ^ 3
    let τ : ℝ := ((K : ℝ) ^ 2)⁻¹
    have hM_pos : 1 ≤ M := Nat.one_le_pow 3 K (by
      by_contra hlt; have hK0 : K = 0 := by omega
      subst hK0; norm_num at hK_ge2)
    have hτ_pos : 0 < τ := by positivity
    have hτ_le1 : τ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    have hsmall : τ * (2 * S + 1) ≤ Real.pi := by
      have h1 : τ * (2 * S + 1) ≤ 1 := by
        simp only [τ]; rw [inv_mul_le_iff₀ (by positivity)]; nlinarith
      linarith [Real.two_le_pi]
    let γ : Fin M → ℝ := fun k => τ * (((k.val + 1 : ℕ) : ℝ) * ((1 - η) / (M : ℝ)))
    let β : Fin M → ℝ := fun k =>
      τ * (1 - ((k.val + 1 : ℕ) : ℝ) * ((1 - η) / (M : ℝ))) / Real.pi
    have hs_in : ∀ k : Fin M,
        0 ≤ ((k.val + 1 : ℕ) : ℝ) * ((1 - η) / (M : ℝ)) ∧
          ((k.val + 1 : ℕ) : ℝ) * ((1 - η) / (M : ℝ)) ≤ 1 := by
      intro k
      have hk_le : ((k.val + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
      have hM_real : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
      refine ⟨by positivity, ?_⟩
      calc
        ((k.val + 1 : ℕ) : ℝ) * ((1 - η) / (M : ℝ))
          ≤ (M : ℝ) * ((1 - η) / (M : ℝ)) := mul_le_mul_of_nonneg_right hk_le (by positivity)
        _ = 1 - η := mul_div_cancel₀ _ hM_real.ne'
        _ ≤ 1 := by linarith
    have hγ_box : ∀ k : Fin M, 0 ≤ γ k ∧ γ k ≤ 2 * Real.pi := fun k => by
      obtain ⟨hs0, hs1⟩ := hs_in k
      have h1 : γ k ≤ 1 := by simp only [γ]; nlinarith
      exact ⟨by positivity, by linarith [Real.two_le_pi]⟩
    have hβ_box : ∀ k : Fin M, 0 ≤ β k ∧ β k ≤ Real.pi := fun k => by
      obtain ⟨hs0, hs1⟩ := hs_in k
      have hnum : τ * (1 - ((k.val + 1 : ℕ) : ℝ) * ((1 - η) / (M : ℝ))) ≤ 1 := by nlinarith
      have hdiv : β k ≤ 1 / Real.pi := div_le_div_of_nonneg_right hnum Real.pi_pos.le
      have hpi2 : 1 / Real.pi ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith [Real.two_le_pi]
      exact ⟨div_nonneg (mul_nonneg hτ_pos.le (by linarith)) Real.pi_pos.le,
        by linarith [Real.two_le_pi]⟩
    have hV_exc : ‖excitedProj C (1 - η) (adiabaticEvol C η τ M M (uniformState n))‖ ≤ δ := by
      have hsq_le : ‖excitedProj C (1 - η) (adiabaticEvol C η τ M M (uniformState n))‖ ^ 2 ≤
          δ ^ 2 := by
        calc
          ‖excitedProj C (1 - η) (adiabaticEvol C η τ M M (uniformState n))‖ ^ 2
            ≤ ‖(adiabaticEvol C η τ M M).adjoint * groundProj C (1 - η) *
                adiabaticEvol C η τ M M - groundProj C 0‖ :=
              excited_norm_sq_le_adiabatic_diff hn C η τ M
          _ ≤ K₁ / ((M : ℝ) * τ) + K₂ / (M : ℝ) := had M hM_pos τ hτ_pos hsmall
          _ ≤ (K₁ + K₂) / (K : ℝ) := by
              have hM_cast : (M : ℝ) = (K : ℝ) ^ 3 := by simp [M]
              have hMτ : (M : ℝ) * τ = (K : ℝ) := by
                rw [hM_cast]; simp only [τ]; field_simp [hK_pos.ne']
              have hK_le_M : (K : ℝ) ≤ (M : ℝ) := by rw [hM_cast]; nlinarith
              have h2 : K₂ / (M : ℝ) ≤ K₂ / (K : ℝ) :=
                div_le_div_of_nonneg_left hK₂ hK_pos hK_le_M
              rw [hMτ, add_div]; linarith
          _ ≤ δ ^ 2 := by
              have hlt : K₁ + K₂ + 1 < (K : ℝ) * δ ^ 2 := by
                rwa [div_lt_iff₀ (sq_pos_of_pos hδ)] at hK_ad
              rw [div_le_iff₀ hK_pos]; linarith
      exact le_of_pow_le_pow_left₀ two_ne_zero hδ.le hsq_le
    have htrot :
        ‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (qaoaUnitary (costHamiltonian C) M γ β) -
            adiabaticEvol C η τ M M‖ ≤ δ := by
      calc
        ‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (qaoaUnitary (costHamiltonian C) M γ β) -
            adiabaticEvol C η τ M M‖
          ≤ (M : ℝ) * (Ctr * τ ^ 2) := qaoa_trotter_bound C hη0 hη1 hM_pos hτ_pos hτ_le1
        _ = Ctr / (K : ℝ) := by
            have hM_cast : (M : ℝ) = (K : ℝ) ^ 3 := by simp [M]
            rw [hM_cast]; simp only [τ]; field_simp [hK_pos.ne']
        _ ≤ δ := by
            have hlt : Ctr + 1 < (K : ℝ) * δ := by rwa [div_lt_iff₀ hδ] at hK_tr
            rw [div_le_iff₀ hK_pos]; linarith
    have hqaoa_exc :
        ‖excitedProj C (1 - η) (qaoaState (costHamiltonian C) M γ β)‖ ≤ 2 * δ := by
      have hsplit :
          excitedProj C (1 - η) (qaoaState (costHamiltonian C) M γ β) =
            excitedProj C (1 - η) (adiabaticEvol C η τ M M (uniformState n)) +
              excitedProj C (1 - η)
                ((toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
                    (qaoaUnitary (costHamiltonian C) M γ β) - adiabaticEvol C η τ M M)
                  (uniformState n)) := by
        rw [qaoaState_eq_toEuclideanCLM, ← map_add, sub_apply, add_sub_cancel]
      rw [hsplit]
      have h2 :
          ‖excitedProj C (1 - η)
              ((toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
                  (qaoaUnitary (costHamiltonian C) M γ β) - adiabaticEvol C η τ M M)
                (uniformState n))‖ ≤ δ := by
        calc
          ‖excitedProj C (1 - η) _‖
            ≤ ‖excitedProj C (1 - η)‖ *
                ‖(toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
                    (qaoaUnitary (costHamiltonian C) M γ β) - adiabaticEvol C η τ M M)
                  (uniformState n)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * (‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
                (qaoaUnitary (costHamiltonian C) M γ β) - adiabaticEvol C η τ M M‖ *
                ‖uniformState n‖) :=
              mul_le_mul (norm_excitedProj_le C _) (ContinuousLinearMap.le_opNorm _ _)
                (norm_nonneg _) zero_le_one
          _ ≤ δ := by rw [norm_uniformState, one_mul, mul_one]; exact htrot
      exact (norm_add_le _ _).trans (by linarith)
    have hexpect_M : qaoaExpect (costHamiltonian C) M γ β < minCost C + ε := by
      have hdiff := cost_expect_diff_of_excited_norm C (1 - η)
        (norm_qaoaState (costHamiltonian_isHermitian C) M γ β)
      have hfinal := final_ground_cost_le C hη0 hη1
      have herr : 4 * ‖Hop‖ * ‖excitedProj C (1 - η) (qaoaState (costHamiltonian C) M γ β)‖ <
          ε / 2 := by
        calc
          4 * ‖Hop‖ * ‖excitedProj C (1 - η) (qaoaState (costHamiltonian C) M γ β)‖
            ≤ 4 * ‖Hop‖ * (2 * δ) := mul_le_mul_of_nonneg_left hqaoa_exc (by positivity)
          _ = 8 * ‖Hop‖ * (ε / (16 * (‖Hop‖ + 1))) := by simp only [δ]; ring
          _ < 8 * (‖Hop‖ + 1) * (ε / (16 * (‖Hop‖ + 1))) := by
              have hpos : 0 < ε / (16 * (‖Hop‖ + 1)) := by positivity
              nlinarith
          _ = ε / 2 := by
              have hnz : ‖Hop‖ + 1 ≠ 0 := by positivity
              field_simp [hnz]; ring
      rw [qaoaExpect_eq_inner]
      linarith
    refine ⟨M, fun p hp => ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (minCost_le_qaoaInfExpect C p))]
    have hmono : qaoaInfExpect C p ≤ qaoaInfExpect C M := qaoaInfExpect_antitone C hp
    have hinf_M : qaoaInfExpect C M ≤ qaoaExpect (costHamiltonian C) M γ β :=
      qaoaInfExpect_le C M γ β hγ_box hβ_box
    linarith

end Papers.arxiv_2503_08403
