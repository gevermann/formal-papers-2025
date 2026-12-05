module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Linden, Ronald de Wolf, "Adaptive
   quantum phase estimation can be better than non-adaptive", arXiv:2511.05372,
   https://arxiv.org/abs/2511.05372. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05372.Defs
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.Quantum.POVM.OutcomeVector
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Angle Bounds, POVM Overlap Tradeoff, and Coherent Adaptive Lower Bounds

This module formalizes:

- **Appendix A**: Maximum angle induced by a single controlled-`U_φ` application
  (`inner_ctrlPhaseGate_norm_sq_ge`, `inner_ctrlPhaseGate_norm_sq_attained`,
  `stateAngle_ctrlPhaseGate_le`, `stateAngle_ctrlPhaseGate_pair_le`).
- **Appendix B**: Triangle inequality for angles between unit quantum states via the `3 × 3`
  Gram matrix determinant and trigonometric factorization eq. (48) (`gram_trig_identity`,
  `gram_det_three_nonneg`, `stateAngle_triangle`).
- **POVM overlap bounds**: Exact relation between state overlap `|⟨ψ|φ⟩|` and worst-case
  POVM distinguishing error (`norm_inner_le_of_povm`, `norm_inner_sq_add_povm_diff_sq_le_one`,
  `norm_inner_le_two_sqrt_of_povm_error`, `stateAngle_ge_of_povm_error`).
- **Coherent adaptive lower bound** (Section 1.3 & Section 4): Any `AdaptiveCircuit`
  identifying phases in `F` with worst-case error `κ ∈ [0, 1/2]` satisfies
  `1/2 - (2/π) arcsin √κ ≤ N · circDist φ₁ φ₂` (`adaptive_circuit_lower_bound`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_05372

open scoped Matrix ComplexOrder Kronecker BigOperators
open Cslib.Quantum

section AppendixA

/-- Appendix A (eqs. (38)–(42)): for any normalized state `Ψ` on `(Bool × Bool) × W`,
`|⟨Ψ | C(U_φ) ⊗ I_W | Ψ⟩|² ≥ cos²(π φ)`. -/
theorem inner_ctrlPhaseGate_norm_sq_ge {W : Type*} [Fintype W] [DecidableEq W]
    (φ : ℝ) {Ψ : EuclideanSpace ℂ ((Bool × Bool) × W)} (hΨ : ‖Ψ‖ = 1) :
    Real.cos (Real.pi * φ) ^ 2 ≤
      ‖inner ℂ Ψ (applyMatrix (ctrlPhaseGate φ ⊗ₖ (1 : Matrix W W ℂ)) Ψ)‖ ^ 2 := by
  let z : ℝ := ∑ w : W, ‖Ψ.ofLp ((true, true), w)‖ ^ 2
  have hz_nn : 0 ≤ z := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_all : ∑ p : (Bool × Bool) × W, ‖Ψ.ofLp p‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hΨ, one_pow]
  have hz_le : z ≤ 1 := by
    rw [← hsum_all]
    have hsub : (Finset.univ.image (fun w : W ↦ ((true, true), w))) ⊆
        (Finset.univ : Finset ((Bool × Bool) × W)) := Finset.subset_univ _
    have hcard : z = ∑ p ∈ Finset.univ.image (fun w : W ↦ ((true, true), w)), ‖Ψ.ofLp p‖ ^ 2 := by
      rw [Finset.sum_image]
      intro a _ b _ h
      exact (Prod.mk.inj h).2
    rw [hcard]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
  have hdiag := ctrlPhaseGate_kronecker_one φ W
  have hinner : inner ℂ Ψ (applyMatrix (ctrlPhaseGate φ ⊗ₖ (1 : Matrix W W ℂ)) Ψ) =
      ((1 - z : ℝ) : ℂ) + (z : ℂ) * phaseExp φ := by
    rw [hdiag, PiLp.inner_apply]
    have hterm : ∀ p : (Bool × Bool) × W,
        inner ℂ (Ψ.ofLp p)
          ((applyMatrix (Matrix.diagonal fun q : (Bool × Bool) × W ↦
              if q.1.1 && q.1.2 then phaseExp φ else 1) Ψ).ofLp p) =
        ((‖Ψ.ofLp p‖ ^ 2 : ℝ) : ℂ) * (if p.1.1 && p.1.2 then phaseExp φ else 1) := by
      intro p
      rw [applyMatrix_diagonal, RCLike.inner_apply]
      calc
        ((if p.1.1 && p.1.2 then phaseExp φ else 1) * Ψ.ofLp p) * (starRingEnd ℂ) (Ψ.ofLp p)
          = ((starRingEnd ℂ) (Ψ.ofLp p) * Ψ.ofLp p) *
              (if p.1.1 && p.1.2 then phaseExp φ else 1) := by ring
        _ = ((‖Ψ.ofLp p‖ ^ 2 : ℝ) : ℂ) * (if p.1.1 && p.1.2 then phaseExp φ else 1) := by
            rw [Complex.conj_mul']
            push_cast
            rfl
    simp_rw [hterm]
    rw [Fintype.sum_prod_type]
    have hsplit : ∑ ab : Bool × Bool, ∑ w : W,
        ((‖Ψ.ofLp (ab, w)‖ ^ 2 : ℝ) : ℂ) * (if ab.1 && ab.2 then phaseExp φ else 1) =
        (∑ w : W, ((‖Ψ.ofLp ((true, true), w)‖ ^ 2 : ℝ) : ℂ)) * phaseExp φ +
        (∑ ab ∈ Finset.univ.erase (true, true),
          ∑ w : W, ((‖Ψ.ofLp (ab, w)‖ ^ 2 : ℝ) : ℂ)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (true, true))]
      congr 1
      · simp [Finset.sum_mul]
      · refine Finset.sum_congr rfl fun ab hab ↦ ?_
        have hne : ab ≠ (true, true) := (Finset.mem_erase.mp hab).1
        have hbf : (ab.1 && ab.2) = false := by
          rcases ab with ⟨a, b⟩
          cases a <;> cases b <;> simp_all
        simp [hbf]
    rw [hsplit]
    have hzC : (∑ w : W, ((‖Ψ.ofLp ((true, true), w)‖ ^ 2 : ℝ) : ℂ)) = (z : ℂ) := by
      simp [z]
    have hcomp : (∑ ab ∈ Finset.univ.erase (true, true),
        ∑ w : W, ((‖Ψ.ofLp (ab, w)‖ ^ 2 : ℝ) : ℂ)) = ((1 - z : ℝ) : ℂ) := by
      have hallC : ∑ ab : Bool × Bool, ∑ w : W, ((‖Ψ.ofLp (ab, w)‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← Fintype.sum_prod_type (fun p : (Bool × Bool) × W ↦ ((‖Ψ.ofLp p‖ ^ 2 : ℝ) : ℂ))]
        exact_mod_cast hsum_all
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (true, true))] at hallC
      rw [hzC] at hallC
      rw [Complex.ofReal_sub, Complex.ofReal_one]
      linear_combination hallC
    rw [hzC, hcomp, add_comm]
  rw [hinner]
  have hnorm_sq : ‖((1 - z : ℝ) : ℂ) + (z : ℂ) * phaseExp φ‖ ^ 2 =
      1 + 2 * z * (1 - z) * (Real.cos (2 * Real.pi * φ) - 1) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (((1 - z : ℝ) : ℂ) + (z : ℂ) * phaseExp φ).re =
        1 - z + z * Real.cos (2 * Real.pi * φ) := by
      simp [Complex.add_re, Complex.mul_re]
    have him : (((1 - z : ℝ) : ℂ) + (z : ℂ) * phaseExp φ).im =
        z * Real.sin (2 * Real.pi * φ) := by
      simp [Complex.add_im, Complex.mul_im]
    rw [hre, him]
    have hsc : Real.cos (2 * Real.pi * φ) ^ 2 + Real.sin (2 * Real.pi * φ) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    linear_combination z ^ 2 * hsc
  rw [hnorm_sq]
  have hcos_double : Real.cos (2 * Real.pi * φ) = 2 * Real.cos (Real.pi * φ) ^ 2 - 1 := by
    rw [show 2 * Real.pi * φ = 2 * (Real.pi * φ) by ring, Real.cos_two_mul]
  have hcos_le : Real.cos (2 * Real.pi * φ) - 1 ≤ 0 := by
    linarith [Real.cos_le_one (2 * Real.pi * φ)]
  have hz_quad : 2 * z * (1 - z) ≤ 1 / 2 := by nlinarith [sq_nonneg (z - 1 / 2)]
  nlinarith

/-- Appendix A (eq. (42)): the lower bound `cos²(π φ)` is attained at `z = 1/2`. -/
theorem inner_ctrlPhaseGate_norm_sq_attained {W : Type*} [Fintype W] [DecidableEq W]
    [Nonempty W] (φ : ℝ) :
    ∃ Ψ : EuclideanSpace ℂ ((Bool × Bool) × W), ‖Ψ‖ = 1 ∧
      ‖inner ℂ Ψ (applyMatrix (ctrlPhaseGate φ ⊗ₖ (1 : Matrix W W ℂ)) Ψ)‖ ^ 2 =
        Real.cos (Real.pi * φ) ^ 2 := by
  let w₀ : W := Classical.arbitrary W
  let Ψ : EuclideanSpace ℂ ((Bool × Bool) × W) :=
    ((Real.sqrt 2 : ℂ)⁻¹) • ket ((false, false), w₀) +
      ((Real.sqrt 2 : ℂ)⁻¹) • ket ((true, true), w₀)
  have hne : ((false, false), w₀) ≠ ((true, true), w₀) := by simp
  have hnorm_sq : ‖Ψ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ p : (Bool × Bool) × W, ‖Ψ.ofLp p‖ ^ 2 =
        if p = ((false, false), w₀) ∨ p = ((true, true), w₀) then (1 / 2 : ℝ) else 0 := by
      intro p
      simp only [Ψ, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        ket_apply]
      by_cases hp1 : p = ((false, false), w₀)
      · subst hp1
        simp only [↓reduceIte, hne, mul_one, mul_zero, add_zero, true_or, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      · by_cases hp2 : p = ((true, true), w₀)
        · subst hp2
          simp only [hp1, ↓reduceIte, mul_zero, mul_one, zero_add, or_true, norm_inv,
            Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        · simp [hp1, hp2]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
    have hfilt : (Finset.univ.filter fun p : (Bool × Bool) × W ↦
        p = ((false, false), w₀) ∨ p = ((true, true), w₀)) =
        {((false, false), w₀), ((true, true), w₀)} := by
      ext p; simp
    rw [hfilt, Finset.card_pair hne]
    norm_num
  have hΨ : ‖Ψ‖ = 1 := by nlinarith [norm_nonneg Ψ]
  refine ⟨Ψ, hΨ, ?_⟩
  have hdiag := ctrlPhaseGate_kronecker_one φ W
  have hinner : inner ℂ Ψ (applyMatrix (ctrlPhaseGate φ ⊗ₖ (1 : Matrix W W ℂ)) Ψ) =
      (1 / 2 : ℂ) + (1 / 2 : ℂ) * phaseExp φ := by
    rw [hdiag, PiLp.inner_apply]
    have h2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
      rw [← mul_inv, one_div]
      congr 1
      norm_cast
      exact Real.mul_self_sqrt (by norm_num)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ((false, false), w₀))]
    have hmem2 : ((true, true), w₀) ∈ Finset.univ.erase ((false, false), w₀) :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hmem2]
    have hrest : ∑ p ∈ (Finset.univ.erase ((false, false), w₀)).erase ((true, true), w₀),
        inner ℂ (Ψ.ofLp p) ((applyMatrix (Matrix.diagonal fun q : (Bool × Bool) × W ↦
          if q.1.1 && q.1.2 then phaseExp φ else 1) Ψ).ofLp p) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp2 : p ≠ ((true, true), w₀) := (Finset.mem_erase.mp hp).1
      have hp1 : p ≠ ((false, false), w₀) := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
      have hz : Ψ.ofLp p = 0 := by
        simp [Ψ, hp1, hp2]
      simp [hz]
    rw [hrest, add_zero]
    simp only [applyMatrix_diagonal, RCLike.inner_apply, Ψ, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, ket_apply, ↓reduceIte, hne, hne.symm,
      Bool.false_and, Bool.true_and, Bool.false_eq_true, mul_one, mul_zero, add_zero, zero_add,
      one_mul, map_inv₀, Complex.conj_ofReal]
    calc
      (↑√2)⁻¹ * (↑√2)⁻¹ + phaseExp φ * (↑√2)⁻¹ * (↑√2)⁻¹
        = ((↑√2)⁻¹ * (↑√2)⁻¹) + ((↑√2)⁻¹ * (↑√2)⁻¹) * phaseExp φ := by ring
      _ = (1 / 2 : ℂ) + (1 / 2 : ℂ) * phaseExp φ := by rw [h2]
  rw [hinner, Complex.sq_norm, Complex.normSq_apply]
  have hre : ((1 / 2 : ℂ) + (1 / 2 : ℂ) * phaseExp φ).re =
      1 / 2 + 1 / 2 * Real.cos (2 * Real.pi * φ) := by
    simp [Complex.add_re, Complex.mul_re]
  have him : ((1 / 2 : ℂ) + (1 / 2 : ℂ) * phaseExp φ).im =
      1 / 2 * Real.sin (2 * Real.pi * φ) := by
    simp [Complex.add_im, Complex.mul_im]
  rw [hre, him]
  have hsc : Real.cos (2 * Real.pi * φ) ^ 2 + Real.sin (2 * Real.pi * φ) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hcos_double : Real.cos (2 * Real.pi * φ) = 2 * Real.cos (Real.pi * φ) ^ 2 - 1 := by
    rw [show 2 * Real.pi * φ = 2 * (Real.pi * φ) by ring, Real.cos_two_mul]
  linear_combination (1 / 4 : ℝ) * hsc + (1 / 2 : ℝ) * hcos_double

/-- Appendix A: a single application of `C(U_φ) ⊗ I_W` induces angle at most `π · circDist φ 0`. -/
theorem stateAngle_ctrlPhaseGate_le {W : Type*} [Fintype W] [DecidableEq W]
    (φ : ℝ) {Ψ : EuclideanSpace ℂ ((Bool × Bool) × W)} (hΨ : ‖Ψ‖ = 1) :
    stateAngle Ψ (applyMatrix (ctrlPhaseGate φ ⊗ₖ (1 : Matrix W W ℂ)) Ψ) ≤
      Real.pi * circDist φ 0 := by
  have hsq := inner_ctrlPhaseGate_norm_sq_ge φ hΨ
  have hcos_eq : Real.cos (Real.pi * circDist φ 0) = |Real.cos (Real.pi * φ)| := by
    simpa [sub_zero] using cos_pi_circDist φ 0
  have hcos_le : Real.cos (Real.pi * circDist φ 0) ≤
      ‖inner ℂ Ψ (applyMatrix (ctrlPhaseGate φ ⊗ₖ (1 : Matrix W W ℂ)) Ψ)‖ := by
    rw [hcos_eq]
    have hnn : 0 ≤ ‖inner ℂ Ψ (applyMatrix (ctrlPhaseGate φ ⊗ₖ (1 : Matrix W W ℂ)) Ψ)‖ :=
      norm_nonneg _
    have hsq' : |Real.cos (Real.pi * φ)| ^ 2 ≤
        ‖inner ℂ Ψ (applyMatrix (ctrlPhaseGate φ ⊗ₖ (1 : Matrix W W ℂ)) Ψ)‖ ^ 2 := by
      rwa [sq_abs]
    nlinarith [abs_nonneg (Real.cos (Real.pi * φ))]
  have hangle_le_pi : Real.pi * circDist φ 0 ≤ Real.pi := by
    nlinarith [Real.pi_pos, circDist_le_half φ 0]
  have hangle_nn : 0 ≤ Real.pi * circDist φ 0 :=
    mul_nonneg Real.pi_pos.le (circDist_nonneg φ 0)
  exact stateAngle_le_of_cos_le hangle_nn hangle_le_pi hcos_le

/-- Appendix A (relative form): applying `C(U_{φ₁}) ⊗ I_W` versus `C(U_{φ₂}) ⊗ I_W` to the same
normalized state induces angle at most `π · circDist φ₁ φ₂`. -/
theorem stateAngle_ctrlPhaseGate_pair_le {W : Type*} [Fintype W] [DecidableEq W]
    (φ₁ φ₂ : ℝ) {Ψ : EuclideanSpace ℂ ((Bool × Bool) × W)} (hΨ : ‖Ψ‖ = 1) :
    stateAngle (applyMatrix (ctrlPhaseGate φ₁ ⊗ₖ (1 : Matrix W W ℂ)) Ψ)
        (applyMatrix (ctrlPhaseGate φ₂ ⊗ₖ (1 : Matrix W W ℂ)) Ψ) ≤
      Real.pi * circDist φ₁ φ₂ := by
  have hU1 := kronecker_mem_unitaryGroup (ctrlPhaseGate_mem_unitaryGroup (-φ₁))
    (one_mem (Matrix.unitaryGroup W ℂ))
  have hcomp : ∀ ψ : ℝ,
      (ctrlPhaseGate (-φ₁) ⊗ₖ (1 : Matrix W W ℂ)) * (ctrlPhaseGate ψ ⊗ₖ (1 : Matrix W W ℂ)) =
        ctrlPhaseGate (ψ - φ₁) ⊗ₖ (1 : Matrix W W ℂ) := by
    intro ψ
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ctrlPhaseGate_mul, neg_add_eq_sub]
  have hzero : ctrlPhaseGate (φ₁ - φ₁) ⊗ₖ (1 : Matrix W W ℂ) = 1 := by
    rw [sub_self, ctrlPhaseGate_zero, Matrix.one_kronecker_one]
  calc
    stateAngle (applyMatrix (ctrlPhaseGate φ₁ ⊗ₖ (1 : Matrix W W ℂ)) Ψ)
        (applyMatrix (ctrlPhaseGate φ₂ ⊗ₖ (1 : Matrix W W ℂ)) Ψ)
      = stateAngle
          (applyMatrix (ctrlPhaseGate (-φ₁) ⊗ₖ (1 : Matrix W W ℂ))
            (applyMatrix (ctrlPhaseGate φ₁ ⊗ₖ (1 : Matrix W W ℂ)) Ψ))
          (applyMatrix (ctrlPhaseGate (-φ₁) ⊗ₖ (1 : Matrix W W ℂ))
            (applyMatrix (ctrlPhaseGate φ₂ ⊗ₖ (1 : Matrix W W ℂ)) Ψ)) :=
        (stateAngle_applyMatrix_unitary hU1 _ _).symm
    _ = stateAngle Ψ (applyMatrix (ctrlPhaseGate (φ₂ - φ₁) ⊗ₖ (1 : Matrix W W ℂ)) Ψ) := by
        rw [← applyMatrix_mul, ← applyMatrix_mul, hcomp φ₁, hcomp φ₂, hzero, applyMatrix_one]
    _ ≤ Real.pi * circDist (φ₂ - φ₁) 0 := stateAngle_ctrlPhaseGate_le (φ₂ - φ₁) hΨ
    _ = Real.pi * circDist φ₁ φ₂ := by rw [circDist_sub_zero]

end AppendixA

section AppendixB

/-- Appendix B (eq. (48)): trigonometric factorization of the `3 × 3` spherical Gram determinant. -/
theorem gram_trig_identity (α β γ : ℝ) :
    let p := (α + β + γ) / 2
    1 - Real.cos α ^ 2 - Real.cos β ^ 2 - Real.cos γ ^ 2 +
        2 * Real.cos α * Real.cos β * Real.cos γ =
      4 * Real.sin p * Real.sin (p - α) * Real.sin (p - β) * Real.sin (p - γ) := by
  intro p
  have h1 : 2 * Real.sin p * Real.sin (p - α) = Real.cos α - Real.cos (β + γ) := by
    have ha : p - (p - α) = α := by ring
    have hb : p + (p - α) = β + γ := by dsimp only [p]; ring
    conv_rhs => rw [← ha, ← hb]
    rw [Real.cos_sub, Real.cos_add]
    ring
  have h2 : 2 * Real.sin (p - β) * Real.sin (p - γ) = Real.cos (β - γ) - Real.cos α := by
    have ha : (p - β) - (p - γ) = γ - β := by ring
    have hb : (p - β) + (p - γ) = α := by dsimp only [p]; ring
    have hneg : Real.cos (β - γ) = Real.cos (γ - β) := by
      rw [← Real.cos_neg (β - γ)]
      congr 1
      ring
    conv_rhs => rw [hneg, ← ha, ← hb]
    rw [Real.cos_sub, Real.cos_add]
    ring
  calc
    1 - Real.cos α ^ 2 - Real.cos β ^ 2 - Real.cos γ ^ 2 +
        2 * Real.cos α * Real.cos β * Real.cos γ
      = (Real.cos α - (Real.cos β * Real.cos γ - Real.sin β * Real.sin γ)) *
          ((Real.cos β * Real.cos γ + Real.sin β * Real.sin γ) - Real.cos α) := by
        have hsb := Real.cos_sq_add_sin_sq β
        have hsc := Real.cos_sq_add_sin_sq γ
        nlinarith
    _ = (Real.cos α - Real.cos (β + γ)) * (Real.cos (β - γ) - Real.cos α) := by
        rw [Real.cos_add, Real.cos_sub]
    _ = (2 * Real.sin p * Real.sin (p - α)) * (2 * Real.sin (p - β) * Real.sin (p - γ)) := by
        rw [h1, h2]
    _ = 4 * Real.sin p * Real.sin (p - α) * Real.sin (p - β) * Real.sin (p - γ) := by ring

/-- Appendix B (eq. (47)): nonnegativity of the upper bound on the `3 × 3` Gram determinant for
any three normalized quantum states `a`, `b`, `c`. -/
theorem gram_det_three_nonneg {ι : Type*} [Fintype ι] {a b c : EuclideanSpace ℂ ι}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    0 ≤ 1 - ‖inner ℂ a b‖ ^ 2 - ‖inner ℂ b c‖ ^ 2 - ‖inner ℂ c a‖ ^ 2 +
      2 * ‖inner ℂ a b‖ * ‖inner ℂ b c‖ * ‖inner ℂ c a‖ := by
  let v : Fin 3 → EuclideanSpace ℂ ι := ![a, b, c]
  have hpsd : (Matrix.gram ℂ v).PosSemidef := Matrix.posSemidef_gram ℂ v
  have hdet_nn : 0 ≤ (Matrix.gram ℂ v).det := hpsd.det_nonneg
  have hdet_re : 0 ≤ ((Matrix.gram ℂ v).det).re := (Complex.nonneg_iff.mp hdet_nn).1
  have hdiag : ∀ i : Fin 3, Matrix.gram ℂ v i i = 1 := by
    intro i
    rw [Matrix.gram_apply, inner_self_eq_norm_sq_to_K]
    fin_cases i <;> simp [v, ha, hb, hc]
  have h01 : Matrix.gram ℂ v 0 1 = inner ℂ a b := rfl
  have h10 : Matrix.gram ℂ v 1 0 = (starRingEnd ℂ) (inner ℂ a b) := by
    rw [Matrix.gram_apply, inner_conj_symm]; rfl
  have h12 : Matrix.gram ℂ v 1 2 = inner ℂ b c := rfl
  have h21 : Matrix.gram ℂ v 2 1 = (starRingEnd ℂ) (inner ℂ b c) := by
    rw [Matrix.gram_apply, inner_conj_symm]; rfl
  have h20 : Matrix.gram ℂ v 2 0 = inner ℂ c a := rfl
  have h02 : Matrix.gram ℂ v 0 2 = (starRingEnd ℂ) (inner ℂ c a) := by
    rw [Matrix.gram_apply, inner_conj_symm]; rfl
  have hdet_eq : (Matrix.gram ℂ v).det =
      1 - ((‖inner ℂ a b‖ ^ 2 : ℝ) : ℂ) - ((‖inner ℂ b c‖ ^ 2 : ℝ) : ℂ) -
        ((‖inner ℂ c a‖ ^ 2 : ℝ) : ℂ) +
        (inner ℂ a b * inner ℂ b c * inner ℂ c a +
          (starRingEnd ℂ) (inner ℂ a b * inner ℂ b c * inner ℂ c a)) := by
    rw [Matrix.det_fin_three, hdiag 0, hdiag 1, hdiag 2, h01, h10, h12, h21, h20, h02]
    have hmul : ∀ z : ℂ, z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      intro z
      rw [mul_comm, Complex.conj_mul']
      push_cast
      rfl
    have hconj : (starRingEnd ℂ) (inner ℂ a b * inner ℂ b c * inner ℂ c a) =
        (starRingEnd ℂ) (inner ℂ a b) * (starRingEnd ℂ) (inner ℂ b c) *
          (starRingEnd ℂ) (inner ℂ c a) := by
      simp only [map_mul]
    rw [hconj]
    have h1 := hmul (inner ℂ a b)
    have h2 := hmul (inner ℂ b c)
    have h3 := hmul (inner ℂ c a)
    linear_combination -h1 - h2 - h3
  have hre_eq : ((Matrix.gram ℂ v).det).re =
      1 - ‖inner ℂ a b‖ ^ 2 - ‖inner ℂ b c‖ ^ 2 - ‖inner ℂ c a‖ ^ 2 +
        2 * (inner ℂ a b * inner ℂ b c * inner ℂ c a).re := by
    rw [hdet_eq]
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.conj_re]
    ring
  have hre_le : (inner ℂ a b * inner ℂ b c * inner ℂ c a).re ≤
      ‖inner ℂ a b‖ * ‖inner ℂ b c‖ * ‖inner ℂ c a‖ := by
    calc
      (inner ℂ a b * inner ℂ b c * inner ℂ c a).re
        ≤ ‖inner ℂ a b * inner ℂ b c * inner ℂ c a‖ := Complex.re_le_norm _
      _ = ‖inner ℂ a b‖ * ‖inner ℂ b c‖ * ‖inner ℂ c a‖ := by rw [norm_mul, norm_mul]
  linarith

/-- Appendix B: triangle inequality for angles between normalized quantum states,
`stateAngle a c ≤ stateAngle a b + stateAngle b c`. -/
theorem stateAngle_triangle {ι : Type*} [Fintype ι] {a b c : EuclideanSpace ℂ ι}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    stateAngle a c ≤ stateAngle a b + stateAngle b c := by
  let α := stateAngle a b
  let β := stateAngle b c
  let γ := stateAngle c a
  have hγ_eq : stateAngle a c = γ := stateAngle_comm a c
  rw [hγ_eq]
  by_contra hlt
  push Not at hlt
  have hα0 : 0 ≤ α := stateAngle_nonneg a b
  have hβ0 : 0 ≤ β := stateAngle_nonneg b c
  have hγ0 : 0 ≤ γ := stateAngle_nonneg c a
  have hγ_le : γ ≤ Real.pi / 2 := stateAngle_le_pi_div_two c a
  let p := (α + β + γ) / 2
  have hp_pos : 0 < p := by dsimp [p]; linarith
  have hp_lt_pi : p < Real.pi := by dsimp [p]; linarith [Real.pi_pos]
  have hpa_pos : 0 < p - α := by dsimp [p]; linarith
  have hpa_lt_pi : p - α < Real.pi := by dsimp [p]; linarith [Real.pi_pos]
  have hpb_pos : 0 < p - β := by dsimp [p]; linarith
  have hpb_lt_pi : p - β < Real.pi := by dsimp [p]; linarith [Real.pi_pos]
  have hpg_neg : p - γ < 0 := by dsimp [p]; linarith
  have hpg_gt : -Real.pi < p - γ := by dsimp [p]; linarith [Real.pi_pos]
  have hsp : 0 < Real.sin p := Real.sin_pos_of_pos_of_lt_pi hp_pos hp_lt_pi
  have hspa : 0 < Real.sin (p - α) := Real.sin_pos_of_pos_of_lt_pi hpa_pos hpa_lt_pi
  have hspb : 0 < Real.sin (p - β) := Real.sin_pos_of_pos_of_lt_pi hpb_pos hpb_lt_pi
  have hspg : Real.sin (p - γ) < 0 := by
    have hpos := Real.sin_pos_of_pos_of_lt_pi (show 0 < -(p - γ) by linarith)
      (show -(p - γ) < Real.pi by linarith)
    rw [Real.sin_neg] at hpos
    linarith
  have hprod_neg : 4 * Real.sin p * Real.sin (p - α) * Real.sin (p - β) * Real.sin (p - γ) < 0 := by
    have h1 : 0 < 4 * Real.sin p * Real.sin (p - α) * Real.sin (p - β) := by positivity
    nlinarith
  have hgram := gram_det_three_nonneg ha hb hc
  rw [← cos_stateAngle ha hb, ← cos_stateAngle hb hc, ← cos_stateAngle hc ha] at hgram
  have hid := gram_trig_identity α β γ
  dsimp only at hid
  linarith

end AppendixB

section POVMOverlap

private theorem inner_eq_sum_outcomeVector {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (M : POVM A ι) (ψ φ : EuclideanSpace ℂ ι) :
    inner ℂ ψ φ = ∑ a : A, inner ℂ (M.outcomeVector ψ a) (M.outcomeVector φ a) := by
  have hterm : ∀ a : A,
      inner ℂ (M.outcomeVector ψ a) (M.outcomeVector φ a) =
        star ψ.ofLp ⬝ᵥ (M.effect a *ᵥ φ.ofLp) := by
    intro a
    simp only [POVM.outcomeVector, PiLp.inner_apply, RCLike.inner_apply]
    have h1 : ∑ i : ι, (M.sqrtEffect a *ᵥ φ.ofLp) i *
        (starRingEnd ℂ) ((M.sqrtEffect a *ᵥ ψ.ofLp) i) =
        star (M.sqrtEffect a *ᵥ ψ.ofLp) ⬝ᵥ (M.sqrtEffect a *ᵥ φ.ofLp) := by
      simp [dotProduct, mul_comm]
    rw [h1, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      M.conjTranspose_sqrtEffect, M.sqrtEffect_mul_self, Matrix.dotProduct_mulVec]
  simp_rw [hterm]
  have hsum : ∑ a : A, star ψ.ofLp ⬝ᵥ (M.effect a *ᵥ φ.ofLp) =
      star ψ.ofLp ⬝ᵥ ((∑ a : A, M.effect a) *ᵥ φ.ofLp) := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
  rw [hsum, M.sum_effect, Matrix.one_mulVec, PiLp.inner_apply]
  simp [dotProduct, RCLike.inner_apply, mul_comm]

/-- Fidelity-type upper bound on state overlap from any single outcome `a₀` of a POVM. -/
theorem norm_inner_le_of_povm {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (M : POVM A ι) {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (a₀ : A) :
    ‖inner ℂ ψ φ‖ ≤
      Real.sqrt (M.prob ψ a₀) * Real.sqrt (M.prob φ a₀) +
        Real.sqrt (1 - M.prob ψ a₀) * Real.sqrt (1 - M.prob φ a₀) := by
  classical
  rw [inner_eq_sum_outcomeVector M ψ φ]
  have htri : ‖∑ a : A, inner ℂ (M.outcomeVector ψ a) (M.outcomeVector φ a)‖ ≤
      ∑ a : A, Real.sqrt (M.prob ψ a) * Real.sqrt (M.prob φ a) := by
    calc
      ‖∑ a : A, inner ℂ (M.outcomeVector ψ a) (M.outcomeVector φ a)‖
        ≤ ∑ a : A, ‖inner ℂ (M.outcomeVector ψ a) (M.outcomeVector φ a)‖ := norm_sum_le _ _
      _ ≤ ∑ a : A, ‖M.outcomeVector ψ a‖ * ‖M.outcomeVector φ a‖ :=
          Finset.sum_le_sum fun a _ ↦ norm_inner_le_norm _ _
      _ = ∑ a : A, Real.sqrt (M.prob ψ a) * Real.sqrt (M.prob φ a) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← M.norm_outcomeVector_sq ψ a, ← M.norm_outcomeVector_sq φ a,
            Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  refine htri.trans ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
  gcongr
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase a₀)
    (fun a ↦ Real.sqrt (M.prob ψ a)) (fun a ↦ Real.sqrt (M.prob φ a))
  have hsqψ : ∑ a ∈ Finset.univ.erase a₀, Real.sqrt (M.prob ψ a) ^ 2 = 1 - M.prob ψ a₀ := by
    have h1 : ∀ a, Real.sqrt (M.prob ψ a) ^ 2 = M.prob ψ a := fun a ↦
      Real.sq_sqrt (M.prob_nonneg ψ a)
    simp_rw [h1]
    have htot := M.sum_prob ψ
    rw [hψ, one_pow, ← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)] at htot
    linarith
  have hsqφ : ∑ a ∈ Finset.univ.erase a₀, Real.sqrt (M.prob φ a) ^ 2 = 1 - M.prob φ a₀ := by
    have h1 : ∀ a, Real.sqrt (M.prob φ a) ^ 2 = M.prob φ a := fun a ↦
      Real.sq_sqrt (M.prob_nonneg φ a)
    simp_rw [h1]
    have htot := M.sum_prob φ
    rw [hφ, one_pow, ← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)] at htot
    linarith
  rw [hsqψ, hsqφ] at hcs
  have hnn : 0 ≤ ∑ a ∈ Finset.univ.erase a₀, Real.sqrt (M.prob ψ a) * Real.sqrt (M.prob φ a) :=
    Finset.sum_nonneg fun a _ ↦ by positivity
  have h1p : 0 ≤ 1 - M.prob ψ a₀ := by
    rw [← hsqψ]; exact Finset.sum_nonneg fun a _ ↦ sq_nonneg _
  have h1q : 0 ≤ 1 - M.prob φ a₀ := by
    rw [← hsqφ]; exact Finset.sum_nonneg fun a _ ↦ sq_nonneg _
  have hmul_sq : (Real.sqrt (1 - M.prob ψ a₀) * Real.sqrt (1 - M.prob φ a₀)) ^ 2 =
      (1 - M.prob ψ a₀) * (1 - M.prob φ a₀) := by
    rw [mul_pow, Real.sq_sqrt h1p, Real.sq_sqrt h1q]
  have hmul_nn : 0 ≤ Real.sqrt (1 - M.prob ψ a₀) * Real.sqrt (1 - M.prob φ a₀) := by positivity
  nlinarith

/-- Pure-state Helstrom-type tradeoff for arbitrary POVMs:
`|⟨ψ|φ⟩|² + (M.prob ψ a₀ - M.prob φ a₀)² ≤ 1`. -/
theorem norm_inner_sq_add_povm_diff_sq_le_one {A ι : Type*} [Fintype A] [Fintype ι]
    [DecidableEq ι] (M : POVM A ι) {ψ φ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (a₀ : A) :
    ‖inner ℂ ψ φ‖ ^ 2 + (M.prob ψ a₀ - M.prob φ a₀) ^ 2 ≤ 1 := by
  have hub := norm_inner_le_of_povm M hψ hφ a₀
  set p := M.prob ψ a₀
  set q := M.prob φ a₀
  have hp0 : 0 ≤ p := M.prob_nonneg ψ a₀
  have hq0 : 0 ≤ q := M.prob_nonneg φ a₀
  have hp1 : p ≤ 1 := by
    have hsum := M.sum_prob ψ
    rw [hψ, one_pow] at hsum
    have hle : M.prob ψ a₀ ≤ ∑ a : A, M.prob ψ a :=
      Finset.single_le_sum (fun a _ ↦ M.prob_nonneg ψ a) (Finset.mem_univ a₀)
    linarith
  have hq1 : q ≤ 1 := by
    have hsum := M.sum_prob φ
    rw [hφ, one_pow] at hsum
    have hle : M.prob φ a₀ ≤ ∑ a : A, M.prob φ a :=
      Finset.single_le_sum (fun a _ ↦ M.prob_nonneg φ a) (Finset.mem_univ a₀)
    linarith
  have hsq_bound : ‖inner ℂ ψ φ‖ ^ 2 ≤ (Real.sqrt p * Real.sqrt q +
      Real.sqrt (1 - p) * Real.sqrt (1 - q)) ^ 2 := by
    nlinarith [norm_nonneg (inner ℂ ψ φ)]
  have hexpand : (Real.sqrt p * Real.sqrt q + Real.sqrt (1 - p) * Real.sqrt (1 - q)) ^ 2 =
      p * q + (1 - p) * (1 - q) +
        2 * (Real.sqrt p * Real.sqrt (1 - p)) * (Real.sqrt q * Real.sqrt (1 - q)) := by
    have h1 : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0
    have h2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0
    have h3 : Real.sqrt (1 - p) ^ 2 = 1 - p := Real.sq_sqrt (by linarith)
    have h4 : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
    nlinarith
  have hamgm : 2 * (Real.sqrt p * Real.sqrt (1 - p)) * (Real.sqrt q * Real.sqrt (1 - q)) ≤
      p * (1 - p) + q * (1 - q) := by
    have hsq := sq_nonneg (Real.sqrt p * Real.sqrt (1 - p) - Real.sqrt q * Real.sqrt (1 - q))
    have h1 : (Real.sqrt p * Real.sqrt (1 - p)) ^ 2 = p * (1 - p) := by
      rw [mul_pow, Real.sq_sqrt hp0, Real.sq_sqrt (by linarith)]
    have h2 : (Real.sqrt q * Real.sqrt (1 - q)) ^ 2 = q * (1 - q) := by
      rw [mul_pow, Real.sq_sqrt hq0, Real.sq_sqrt (by linarith)]
    nlinarith
  nlinarith

/-- If a POVM distinguishes two normalized states `ψ` and `φ` with error at most `κ`
(putting mass `≥ 1 - κ` on distinct outcomes `a₀ ≠ a₁`), then `|⟨ψ|φ⟩| ≤ 2 √κ`. -/
theorem norm_inner_le_two_sqrt_of_povm_error {A ι : Type*} [Fintype A] [Fintype ι]
    [DecidableEq ι] (M : POVM A ι) {ψ φ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) {a₀ a₁ : A} (hne : a₀ ≠ a₁) {κ : ℝ}
    (h1 : 1 - κ ≤ M.prob ψ a₀) (h2 : 1 - κ ≤ M.prob φ a₁) :
    ‖inner ℂ ψ φ‖ ≤ 2 * Real.sqrt κ := by
  classical
  have hub := norm_inner_le_of_povm M hψ hφ a₀
  have hsum_φ := M.sum_prob φ
  rw [hφ, one_pow] at hsum_φ
  have hφ_le : M.prob φ a₀ + M.prob φ a₁ ≤ 1 := by
    rw [← hsum_φ]
    have hpair : ({a₀, a₁} : Finset A) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair fun a _ _ ↦ M.prob_nonneg φ a
    rwa [Finset.sum_pair hne] at hle
  have hq_le : M.prob φ a₀ ≤ κ := by linarith
  have hp_le1 : M.prob ψ a₀ ≤ 1 := by
    have hsum_ψ := M.sum_prob ψ
    rw [hψ, one_pow] at hsum_ψ
    have hle := Finset.single_le_sum (fun a _ ↦ M.prob_nonneg ψ a) (Finset.mem_univ a₀)
    linarith
  have h1q_le1 : 1 - M.prob φ a₀ ≤ 1 := by linarith [M.prob_nonneg φ a₀]
  have h1p_le : 1 - M.prob ψ a₀ ≤ κ := by linarith
  have ha : Real.sqrt (M.prob ψ a₀) ≤ 1 := by
    calc Real.sqrt (M.prob ψ a₀) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hp_le1
      _ = 1 := Real.sqrt_one
  have hb : Real.sqrt (M.prob φ a₀) ≤ Real.sqrt κ := Real.sqrt_le_sqrt hq_le
  have hc : Real.sqrt (1 - M.prob ψ a₀) ≤ Real.sqrt κ := Real.sqrt_le_sqrt h1p_le
  have hd : Real.sqrt (1 - M.prob φ a₀) ≤ 1 := by
    calc Real.sqrt (1 - M.prob φ a₀) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h1q_le1
      _ = 1 := Real.sqrt_one
  have hmul1 : Real.sqrt (M.prob ψ a₀) * Real.sqrt (M.prob φ a₀) ≤ Real.sqrt κ := by
    nlinarith [Real.sqrt_nonneg (M.prob ψ a₀), Real.sqrt_nonneg (M.prob φ a₀), Real.sqrt_nonneg κ]
  have hmul2 : Real.sqrt (1 - M.prob ψ a₀) * Real.sqrt (1 - M.prob φ a₀) ≤ Real.sqrt κ := by
    nlinarith [Real.sqrt_nonneg (1 - M.prob ψ a₀), Real.sqrt_nonneg (1 - M.prob φ a₀),
      Real.sqrt_nonneg κ]
  linarith

/-- Lower bound on `stateAngle ψ φ` when a POVM distinguishes `ψ` and `φ` with worst-case error
`κ ∈ [0, 1/2]`. -/
theorem stateAngle_ge_of_povm_error {A ι : Type*} [Fintype A] [Fintype ι]
    [DecidableEq ι] (M : POVM A ι) {ψ φ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) {a₀ a₁ : A} (hne : a₀ ≠ a₁) {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκhalf : κ ≤ 1 / 2)
    (h1 : 1 - κ ≤ M.prob ψ a₀) (h2 : 1 - κ ≤ M.prob φ a₁) :
    Real.pi / 2 - 2 * Real.arcsin (Real.sqrt κ) ≤ stateAngle ψ φ := by
  classical
  have htrade := norm_inner_sq_add_povm_diff_sq_le_one M hψ hφ a₀
  have hsum_φ := M.sum_prob φ
  rw [hφ, one_pow] at hsum_φ
  have hφ_le : M.prob φ a₀ + M.prob φ a₁ ≤ 1 := by
    rw [← hsum_φ]
    have hpair : ({a₀, a₁} : Finset A) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair fun a _ _ ↦ M.prob_nonneg φ a
    rwa [Finset.sum_pair hne] at hle
  have hdiff : 1 - 2 * κ ≤ M.prob ψ a₀ - M.prob φ a₀ := by linarith
  have hsin_nn : 0 ≤ Real.sin (stateAngle ψ φ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (stateAngle_nonneg ψ φ)
      (by linarith [stateAngle_le_pi_div_two ψ φ, Real.pi_pos])
  have hsin_sq : Real.sin (stateAngle ψ φ) ^ 2 = 1 - ‖inner ℂ ψ φ‖ ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq (stateAngle ψ φ)
    rw [cos_stateAngle hψ hφ] at hsc
    linarith
  have hsin_ge : 1 - 2 * κ ≤ Real.sin (stateAngle ψ φ) := by
    have hsq1 : (1 - 2 * κ) ^ 2 ≤ (M.prob ψ a₀ - M.prob φ a₀) ^ 2 := by nlinarith
    have hsq2 : (1 - 2 * κ) ^ 2 ≤ Real.sin (stateAngle ψ φ) ^ 2 := by linarith
    nlinarith
  have hsqrt_le : Real.sqrt κ ≤ 1 := by
    calc Real.sqrt κ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  have harcsin_nn : 0 ≤ Real.arcsin (Real.sqrt κ) :=
    Real.arcsin_nonneg.mpr (Real.sqrt_nonneg κ)
  have harcsin_le : Real.arcsin (Real.sqrt κ) ≤ Real.pi / 4 := by
    have hle : Real.sqrt κ ≤ Real.sqrt (1 / 2) := Real.sqrt_le_sqrt hκhalf
    have hsin_pi4 : Real.sin (Real.pi / 4) = Real.sqrt (1 / 2) := by
      rw [Real.sin_pi_div_four, Real.sqrt_div (by norm_num), Real.sqrt_one]
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      field_simp
      linarith
    rw [← hsin_pi4] at hle
    calc
      Real.arcsin (Real.sqrt κ) ≤ Real.arcsin (Real.sin (Real.pi / 4)) :=
        Real.arcsin_le_arcsin hle
      _ = Real.pi / 4 := Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hsin_rhs : Real.sin (Real.pi / 2 - 2 * Real.arcsin (Real.sqrt κ)) = 1 - 2 * κ := by
    rw [Real.sin_pi_div_two_sub, Real.cos_two_mul',
      Real.sin_arcsin (by linarith [Real.sqrt_nonneg κ]) hsqrt_le, Real.sq_sqrt hκ0]
    have hsc := Real.cos_sq_add_sin_sq (Real.arcsin (Real.sqrt κ))
    rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg κ]) hsqrt_le, Real.sq_sqrt hκ0] at hsc
    linarith
  have hle_sin : Real.sin (Real.pi / 2 - 2 * Real.arcsin (Real.sqrt κ)) ≤
      Real.sin (stateAngle ψ φ) := by linarith
  have hmono := Real.arcsin_le_arcsin hle_sin
  rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    Real.arcsin_sin (by linarith [stateAngle_nonneg ψ φ, Real.pi_pos])
      (stateAngle_le_pi_div_two ψ φ)] at hmono
  exact hmono

end POVMOverlap

section CoherentAdaptiveLowerBound

/-- Induction bound: after `t` controlled-`U_φ` queries, the states of an `AdaptiveCircuit` on
phases `φ₁` and `φ₂` have angle at most `t · π · circDist φ₁ φ₂` (Section 1.3). -/
theorem AdaptiveCircuit.stateAngle_stateAt_le {F : Finset ℝ} {N : ℕ} {W : Type*}
    [Fintype W] [DecidableEq W] (alg : AdaptiveCircuit F N W) (φ₁ φ₂ : ℝ) :
    ∀ (t : ℕ) (ht : t ≤ N),
      stateAngle (alg.stateAt φ₁ t ht) (alg.stateAt φ₂ t ht) ≤
        (t : ℝ) * Real.pi * circDist φ₁ φ₂
  | 0, h0 => by
      simp only [AdaptiveCircuit.stateAt_zero, Nat.cast_zero, zero_mul]
      rw [stateAngle_self alg.norm_initState]
  | t + 1, ht => by
      have ht' : t ≤ N := Nat.le_of_succ_le ht
      let ψ₁ := alg.stateAt φ₁ t ht'
      let ψ₂ := alg.stateAt φ₂ t ht'
      let Q₁ := ctrlPhaseGate φ₁ ⊗ₖ (1 : Matrix W W ℂ)
      let Q₂ := ctrlPhaseGate φ₂ ⊗ₖ (1 : Matrix W W ℂ)
      have hQ₁ : Q₁ ∈ Matrix.unitaryGroup ((Bool × Bool) × W) ℂ :=
        kronecker_mem_unitaryGroup (ctrlPhaseGate_mem_unitaryGroup φ₁) (one_mem _)
      have hQ₂ : Q₂ ∈ Matrix.unitaryGroup ((Bool × Bool) × W) ℂ :=
        kronecker_mem_unitaryGroup (ctrlPhaseGate_mem_unitaryGroup φ₂) (one_mem _)
      have hψ₁ : ‖ψ₁‖ = 1 := alg.norm_stateAt φ₁ t ht'
      have hψ₂ : ‖ψ₂‖ = 1 := alg.norm_stateAt φ₂ t ht'
      have h1 : ‖applyMatrix Q₁ ψ₁‖ = 1 := by
        rw [norm_applyMatrix_of_mem_unitaryGroup hQ₁, hψ₁]
      have h2 : ‖applyMatrix Q₂ ψ₁‖ = 1 := by
        rw [norm_applyMatrix_of_mem_unitaryGroup hQ₂, hψ₁]
      have h3 : ‖applyMatrix Q₂ ψ₂‖ = 1 := by
        rw [norm_applyMatrix_of_mem_unitaryGroup hQ₂, hψ₂]
      have hstep := stateAngle_ctrlPhaseGate_pair_le φ₁ φ₂ hψ₁
      have hih := alg.stateAngle_stateAt_le φ₁ φ₂ t ht'
      calc
        stateAngle (alg.stateAt φ₁ (t + 1) ht) (alg.stateAt φ₂ (t + 1) ht)
          = stateAngle (applyMatrix Q₁ ψ₁) (applyMatrix Q₂ ψ₂) := by
            rw [AdaptiveCircuit.stateAt_succ, AdaptiveCircuit.stateAt_succ]
            exact stateAngle_applyMatrix_unitary (alg.stepUnitary_mem ⟨t, ht⟩) _ _
        _ ≤ stateAngle (applyMatrix Q₁ ψ₁) (applyMatrix Q₂ ψ₁) +
              stateAngle (applyMatrix Q₂ ψ₁) (applyMatrix Q₂ ψ₂) :=
            stateAngle_triangle h1 h2 h3
        _ = stateAngle (applyMatrix Q₁ ψ₁) (applyMatrix Q₂ ψ₁) + stateAngle ψ₁ ψ₂ := by
            rw [stateAngle_applyMatrix_unitary hQ₂]
        _ ≤ Real.pi * circDist φ₁ φ₂ + (t : ℝ) * Real.pi * circDist φ₁ φ₂ := add_le_add hstep hih
        _ = ((t + 1 : ℕ) : ℝ) * Real.pi * circDist φ₁ φ₂ := by push_cast; ring

/-- After `N` queries, an `AdaptiveCircuit`'s final states on `φ₁` and `φ₂` have angle at most
`N · π · circDist φ₁ φ₂`. -/
theorem AdaptiveCircuit.stateAngle_finalState_le {F : Finset ℝ} {N : ℕ} {W : Type*}
    [Fintype W] [DecidableEq W] (alg : AdaptiveCircuit F N W) (φ₁ φ₂ : ℝ) :
    stateAngle (alg.finalState φ₁) (alg.finalState φ₂) ≤ (N : ℝ) * Real.pi * circDist φ₁ φ₂ := by
  rw [AdaptiveCircuit.finalState_eq_stateAt, AdaptiveCircuit.finalState_eq_stateAt]
  exact alg.stateAngle_stateAt_le φ₁ φ₂ N le_rfl

/-- **Adaptive lower bound for circuits** (Section 1.3 & Section 4): any coherent adaptive circuit
identifying phases in `F` with worst-case error `κ ∈ [0, 1/2]` satisfies
`1/2 - (2/π) arcsin √κ ≤ N · circDist φ₁ φ₂` for every pair of distinct phases `φ₁, φ₂ ∈ F`. -/
theorem adaptive_circuit_lower_bound {F : Finset ℝ} {N : ℕ} {W : Type*}
    [Fintype W] [DecidableEq W] (alg : AdaptiveCircuit F N W) {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκhalf : κ ≤ 1 / 2) (herr : alg.HasErrorAtMost κ)
    {φ₁ φ₂ : F} (hne : φ₁ ≠ φ₂) :
    1 / 2 - 2 / Real.pi * Real.arcsin (Real.sqrt κ) ≤ (N : ℝ) * circDist φ₁.1 φ₂.1 := by
  have h1 := alg.prob_ge_of_hasErrorAtMost herr φ₁
  have h2 := alg.prob_ge_of_hasErrorAtMost herr φ₂
  have hlb := stateAngle_ge_of_povm_error alg.measurement (alg.norm_finalState φ₁.1)
    (alg.norm_finalState φ₂.1) hne hκ0 hκhalf h1 h2
  have hub := alg.stateAngle_finalState_le φ₁.1 φ₂.1
  have hcomb : Real.pi / 2 - 2 * Real.arcsin (Real.sqrt κ) ≤
      (N : ℝ) * Real.pi * circDist φ₁.1 φ₂.1 := hlb.trans hub
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdiv := div_le_div_of_nonneg_right hcomb hpi.le
  have hL : (Real.pi / 2 - 2 * Real.arcsin (Real.sqrt κ)) / Real.pi =
      1 / 2 - 2 / Real.pi * Real.arcsin (Real.sqrt κ) := by field_simp
  have hR : (N : ℝ) * Real.pi * circDist φ₁.1 φ₂.1 / Real.pi = (N : ℝ) * circDist φ₁.1 φ₂.1 := by
    field_simp
  linarith

end CoherentAdaptiveLowerBound

end Papers.arxiv_2511_05372
