module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amira Abbas, Yanlin Chen, Tuyen Nguyen,
   Ronald de Wolf, "QuantumBoost: A lazy, yet fast, quantum algorithm for learning with weak
   hypotheses", arXiv:2510.05089v1, https://arxiv.org/abs/2510.05089v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Measurement
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Core Quantum Unitaries: Amplitude Amplification, QFT, and Controlled Iterates

This module builds the explicit unitary operators on `EuclideanSpace ℂ` needed for the quantum
subroutines of Section 2.4 of `arXiv:2510.05089`: flag-subspace embeddings and reflections, the
Grover amplitude-amplification iterate `Q = (2|ψ⟩⟨ψ| - I) ∘ S_b` with its exact 2D rotation and
eigenvector formulas, the Quantum Fourier Transform `QFT_M` and inverse `QFT_M†`, and the
controlled iterate `|j⟩ ⊗ |η⟩ ↦ |j⟩ ⊗ (Q^[j] |η⟩)`.

## Main definitions

- `embedFlag`, `flagReflect`, `aaIterate`: flag embedding, phase reflection, and Grover
  amplitude-amplification iterate.
- `qftOnFirst`, `qftInvOnFirst`: forward and inverse Quantum Fourier Transform on the first
  register of `EuclideanSpace ℂ (Fin M × α)`.
- `ctrlIterate`: controlled powers `Q^[j]` of a unitary `Q` on `EuclideanSpace ℂ (Fin M × α)`.

## Main results

- `aaIterate_eq_conj`: exact conjugation factorization `Q = (U ∘ R_0 ∘ U†) ∘ S_b` showing 1 call
  to `U` and 1 call to `U†` per iterate.
- `aaIterate_iter_ψ_sin_cos`, `aaIterate_iter_ψ_eigenvectors`: exact 2D rotation and eigenvector
  expansion of `Q^[k] (U |x₀, false⟩)`.
-/

public section

open Finset Real Cslib.Quantum
open scoped BigOperators

namespace Papers.arxiv_2510_05089

/-! ### Flag-register embeddings, reflections, and 2D amplitude-amplification rotation -/

section AmplitudeAmplification

variable {ι : Type*}

/-- Embed a state `φ : EuclideanSpace ℂ ι` into the `b`-flag subspace of
`EuclideanSpace ℂ (ι × Bool)`. -/
noncomputable def embedFlag (b : Bool) (φ : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ (ι × Bool) :=
  WithLp.toLp 2 fun p => if p.2 = b then φ.ofLp p.1 else 0

theorem embedFlag_apply (b : Bool) (φ : EuclideanSpace ℂ ι) (x : ι) (c : Bool) :
    (embedFlag b φ).ofLp (x, c) = if c = b then φ.ofLp x else 0 := by
  rw [embedFlag]

theorem norm_embedFlag [Fintype ι] (b : Bool) (φ : EuclideanSpace ℂ ι) :
    ‖embedFlag b φ‖ = ‖φ‖ := by
  have hsq : ‖embedFlag b φ‖ ^ 2 = ‖φ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    cases b <;> simp [embedFlag_apply]
  nlinarith [norm_nonneg (embedFlag b φ), norm_nonneg φ]

theorem inner_embedFlag_ne [Fintype ι] {b₁ b₂ : Bool} (hne : b₁ ≠ b₂)
    (φ₁ φ₂ : EuclideanSpace ℂ ι) :
    inner ℂ (embedFlag b₁ φ₁) (embedFlag b₂ φ₂) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun x _ => ?_
  cases b₁ <;> cases b₂ <;> simp [embedFlag_apply] at hne ⊢

/-- Phase reflection `S_b = I - 2 P_b` on the flag qubit: multiplies the `b`-subspace by `-1`
and fixes the `!b`-subspace. -/
noncomputable def flagReflect [Fintype ι] (b : Bool) :
    EuclideanSpace ℂ (ι × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι × Bool) where
  toLinearEquiv :=
    { toFun := fun ψ => WithLp.toLp 2 fun p => (if p.2 = b then (-1 : ℂ) else 1) * ψ.ofLp p
      map_add' := fun ψ φ => by ext p; simp [mul_add]
      map_smul' := fun c ψ => by
        ext p; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
      invFun := fun ψ => WithLp.toLp 2 fun p => (if p.2 = b then (-1 : ℂ) else 1) * ψ.ofLp p
      left_inv := fun ψ => by
        ext ⟨x, c⟩
        change (if c = b then (-1 : ℂ) else 1) * ((if c = b then (-1 : ℂ) else 1) * ψ.ofLp (x, c)) =
          ψ.ofLp (x, c)
        split_ifs <;> ring
      right_inv := fun ψ => by
        ext ⟨x, c⟩
        change (if c = b then (-1 : ℂ) else 1) * ((if c = b then (-1 : ℂ) else 1) * ψ.ofLp (x, c)) =
          ψ.ofLp (x, c)
        split_ifs <;> ring }
  norm_map' := fun ψ => by
    change ‖WithLp.toLp 2 (fun p : ι × Bool =>
      (if p.2 = b then (-1 : ℂ) else 1) * ψ.ofLp p)‖ = ‖ψ‖
    have hsq : ‖WithLp.toLp 2 (fun p : ι × Bool =>
        (if p.2 = b then (-1 : ℂ) else 1) * ψ.ofLp p)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun p _ => ?_
      change ‖(if p.2 = b then (-1 : ℂ) else 1) * ψ.ofLp p‖ ^ 2 = ‖ψ.ofLp p‖ ^ 2
      split_ifs <;> simp
    nlinarith [norm_nonneg ψ, norm_nonneg (WithLp.toLp 2 (fun p : ι × Bool =>
      (if p.2 = b then (-1 : ℂ) else 1) * ψ.ofLp p))]

theorem flagReflect_apply [Fintype ι] (b : Bool) (ψ : EuclideanSpace ℂ (ι × Bool))
    (x : ι) (c : Bool) :
    (flagReflect b ψ).ofLp (x, c) = (if c = b then (-1 : ℂ) else 1) * ψ.ofLp (x, c) := by
  rw [flagReflect]; rfl

theorem flagReflect_embedFlag_self [Fintype ι] (b : Bool) (φ : EuclideanSpace ℂ ι) :
    flagReflect b (embedFlag b φ) = -(embedFlag b φ) := by
  ext ⟨x, c⟩
  rw [flagReflect_apply, PiLp.neg_apply, embedFlag_apply]
  split_ifs <;> ring

theorem flagReflect_embedFlag_not [Fintype ι] (b : Bool) (φ : EuclideanSpace ℂ ι) :
    flagReflect b (embedFlag (!b) φ) = embedFlag (!b) φ := by
  ext ⟨x, c⟩
  rw [flagReflect_apply, embedFlag_apply]
  cases b <;> cases c <;> simp

/-- The **amplitude-amplification / Grover iterate** `Q = -U S_0 U† S_b = (2|ψ⟩⟨ψ| - I) ∘ S_b`
where `|ψ⟩ = U |x₀, false⟩` and `S_b = flagReflect b`. Each application uses 1 call to `U` and
1 call to `U†` (see `aaIterate_eq_conj`). -/
noncomputable def aaIterate [Fintype ι] [DecidableEq ι]
    (U : EuclideanSpace ℂ (ι × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι × Bool))
    (x₀ : ι) (b : Bool) :
    EuclideanSpace ℂ (ι × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι × Bool) :=
  (flagReflect b).trans (ℂ ∙ U (ket (x₀, false))).reflection

/-- Explicit conjugation factorization `Q = (U ∘ R_0 ∘ U†) ∘ S_b`, confirming that one application
of `aaIterate U x₀ b` invokes `U` once and `U†` once. -/
theorem aaIterate_eq_conj [Fintype ι] [DecidableEq ι]
    (U : EuclideanSpace ℂ (ι × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι × Bool))
    (x₀ : ι) (b : Bool) (v : EuclideanSpace ℂ (ι × Bool)) :
    aaIterate U x₀ b v =
      U ((ℂ ∙ ket (x₀, false)).reflection (U.symm (flagReflect b v))) := by
  have hnorm0 : ‖ket (x₀, false)‖ = 1 := norm_ket (x₀, false)
  have hnormU : ‖U (ket (x₀, false))‖ = 1 := by rw [U.norm_map, hnorm0]
  have hinner : inner ℂ (ket (x₀, false)) (U.symm (flagReflect b v)) =
      inner ℂ (U (ket (x₀, false))) (flagReflect b v) := by
    rw [← U.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  simp only [aaIterate, LinearIsometryEquiv.trans_apply, Submodule.reflection_apply,
    Submodule.starProjection_singleton, hnorm0, hnormU, one_pow, map_sub, map_nsmul, map_smul,
    LinearIsometryEquiv.apply_symm_apply, hinner]

/-- Action of `Q = aaIterate U x₀ b` on the good and bad basis states `ψ₀, ψ₁` when
`U |x₀, false⟩ = sin θ • ψ₀ + cos θ • ψ₁`. -/
private theorem aaIterate_on_basis [Fintype ι] [DecidableEq ι]
    (U : EuclideanSpace ℂ (ι × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι × Bool))
    (x₀ : ι) (b : Bool) {φ₀ φ₁ : EuclideanSpace ℂ ι} (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1)
    {θ : ℝ}
    (hU : U (ket (x₀, false)) =
      (Real.sin θ : ℂ) • embedFlag b φ₀ + (Real.cos θ : ℂ) • embedFlag (!b) φ₁) :
    let ψ₀ := embedFlag b φ₀
    let ψ₁ := embedFlag (!b) φ₁
    aaIterate U x₀ b ψ₀ = (Real.cos (2 * θ) : ℂ) • ψ₀ - (Real.sin (2 * θ) : ℂ) • ψ₁ ∧
      aaIterate U x₀ b ψ₁ = (Real.sin (2 * θ) : ℂ) • ψ₀ + (Real.cos (2 * θ) : ℂ) • ψ₁ := by
  intro ψ₀ ψ₁
  have h00 : inner ℂ ψ₀ ψ₀ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_embedFlag, hφ₀]; simp
  have h11 : inner ℂ ψ₁ ψ₁ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_embedFlag, hφ₁]; simp
  have h01 : inner ℂ ψ₀ ψ₁ = 0 := inner_embedFlag_ne (by cases b <;> decide) φ₀ φ₁
  have h10 : inner ℂ ψ₁ ψ₀ = 0 := inner_embedFlag_ne (by cases b <;> decide) φ₁ φ₀
  have hnormU : ‖U (ket (x₀, false))‖ = 1 := by rw [U.norm_map, norm_ket]
  have hin0 : inner ℂ (U (ket (x₀, false))) ψ₀ = (Real.sin θ : ℂ) := by
    rw [hU, inner_add_left, inner_smul_left, inner_smul_left, h00, h10]
    simp only [Complex.conj_ofReal, mul_one, mul_zero, add_zero]
  have hin1 : inner ℂ (U (ket (x₀, false))) ψ₁ = (Real.cos θ : ℂ) := by
    rw [hU, inner_add_left, inner_smul_left, inner_smul_left, h01, h11]
    simp only [Complex.conj_ofReal, mul_one, mul_zero, zero_add]
  have hsin2 : (Real.sin (2 * θ) : ℂ) = 2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) := by
    exact_mod_cast Real.sin_two_mul θ
  have hcos2_r : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
    linarith [Real.cos_two_mul θ, Real.sin_sq_add_cos_sq θ]
  have hcos2 : (Real.cos (2 * θ) : ℂ) = 1 - 2 * (Real.sin θ : ℂ) ^ 2 := by
    exact_mod_cast hcos2_r
  have hcos2' : (Real.cos (2 * θ) : ℂ) = 2 * (Real.cos θ : ℂ) ^ 2 - 1 := by
    exact_mod_cast Real.cos_two_mul θ
  have hflag0 : flagReflect b ψ₀ = -ψ₀ := flagReflect_embedFlag_self b φ₀
  have hflag1 : flagReflect b ψ₁ = ψ₁ := flagReflect_embedFlag_not b φ₁
  constructor
  · simp only [aaIterate, LinearIsometryEquiv.trans_apply, hflag0, Submodule.reflection_apply,
      Submodule.starProjection_singleton, hnormU, one_pow, map_one, div_one, inner_neg_right,
      hin0, neg_smul, sub_neg_eq_add]
    rw [hU]
    ext p
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat]
    rw [hcos2, hsin2]
    ring
  · simp only [aaIterate, LinearIsometryEquiv.trans_apply, hflag1, Submodule.reflection_apply,
      Submodule.starProjection_singleton, hnormU, one_pow, map_one, div_one, hin1]
    rw [hU]
    ext p
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat]
    rw [hcos2', hsin2]
    ring

/-- **2D rotation formula for `Q^[k] |ψ⟩`**: after `k` applications of the amplitude-amplification
iterate `Q = aaIterate U x₀ b`,
`Q^[k] |ψ⟩ = sin ((2k + 1) θ) |ψ₀⟩ + cos ((2k + 1) θ) |ψ₁⟩`. -/
theorem aaIterate_iter_ψ_sin_cos [Fintype ι] [DecidableEq ι]
    (U : EuclideanSpace ℂ (ι × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι × Bool))
    (x₀ : ι) (b : Bool) {φ₀ φ₁ : EuclideanSpace ℂ ι} (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1)
    {θ : ℝ}
    (hU : U (ket (x₀, false)) =
      (Real.sin θ : ℂ) • embedFlag b φ₀ + (Real.cos θ : ℂ) • embedFlag (!b) φ₁)
    (k : ℕ) :
    (aaIterate U x₀ b)^[k] (U (ket (x₀, false))) =
      (Real.sin ((2 * k + 1) * θ) : ℂ) • embedFlag b φ₀ +
        (Real.cos ((2 * k + 1) * θ) : ℂ) • embedFlag (!b) φ₁ := by
  obtain ⟨hQ0, hQ1⟩ := aaIterate_on_basis U x₀ b hφ₀ hφ₁ hU
  induction k with
  | zero => simpa using hU
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_add, map_smul, map_smul, hQ0, hQ1]
    have harg : (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ = (2 * k + 1) * θ + 2 * θ := by push_cast; ring
    have hs : (Real.sin ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) : ℂ) =
        (Real.sin ((2 * k + 1) * θ) : ℂ) * (Real.cos (2 * θ) : ℂ) +
          (Real.cos ((2 * k + 1) * θ) : ℂ) * (Real.sin (2 * θ) : ℂ) := by
      rw [harg, Real.sin_add]; push_cast; ring
    have hc : (Real.cos ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) : ℂ) =
        (Real.cos ((2 * k + 1) * θ) : ℂ) * (Real.cos (2 * θ) : ℂ) -
          (Real.sin ((2 * k + 1) * θ) : ℂ) * (Real.sin (2 * θ) : ℂ) := by
      rw [harg, Real.cos_add]; push_cast; ring
    ext p
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hs, hc]
    ring

/-- **Eigenvector decomposition of `Q^[k] |ψ⟩`**:
`Q^[k] |ψ⟩ = (1 / √2) (exp (i (2k+1) θ) |ψ₊⟩ + exp (-i (2k+1) θ) |ψ₋⟩)` where
`|ψ±⟩ = (1 / √2) (|ψ₁⟩ ∓ i |ψ₀⟩)`. -/
theorem aaIterate_iter_ψ_eigenvectors [Fintype ι] [DecidableEq ι]
    (U : EuclideanSpace ℂ (ι × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι × Bool))
    (x₀ : ι) (b : Bool) {φ₀ φ₁ : EuclideanSpace ℂ ι} (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1)
    {θ : ℝ}
    (hU : U (ket (x₀, false)) =
      (Real.sin θ : ℂ) • embedFlag b φ₀ + (Real.cos θ : ℂ) • embedFlag (!b) φ₁)
    (k : ℕ) :
    let ψ₀ := embedFlag b φ₀
    let ψ₁ := embedFlag (!b) φ₁
    let ψPlus := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ψ₁ - Complex.I • ψ₀)
    let ψMinus := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ψ₁ + Complex.I • ψ₀)
    (aaIterate U x₀ b)^[k] (U (ket (x₀, false))) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (Complex.exp (((2 * k + 1) * θ : ℝ) * Complex.I) • ψPlus +
          Complex.exp (-(((2 * k + 1) * θ : ℝ) * Complex.I)) • ψMinus) := by
  intro ψ₀ ψ₁ ψPlus ψMinus
  rw [aaIterate_iter_ψ_sin_cos U x₀ b hφ₀ hφ₁ hU k]
  set α : ℝ := (2 * k + 1) * θ
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hneg : Complex.exp (-((α : ℂ) * Complex.I)) =
      Complex.cos (α : ℂ) - Complex.sin (α : ℂ) * Complex.I := by
    rw [show -((α : ℂ) * Complex.I) = (-(α : ℂ)) * Complex.I by ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  ext p
  simp only [ψPlus, ψMinus, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hneg,
    Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hsq2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by rw [sq, hsq]
  linear_combination
    (2 * Complex.cos (α : ℂ) * ψ₁.ofLp p + 2 * Complex.sin (α : ℂ) * ψ₀.ofLp p) * (-hsq2) +
    (2 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 * Complex.sin (α : ℂ) * ψ₀.ofLp p) * hI2

end AmplitudeAmplification

/-! ### Quantum Fourier Transform and Controlled Iterates -/

section QFTAndControlled

/-- Roots-of-unity orthogonality sum on `Fin M`:
`∑ y : Fin M, exp (2π i y (j - k) / M) = if j = k then M else 0`. -/
private theorem sum_exp_root_of_unity {M : ℕ} (hM : 0 < M) (j k : Fin M) :
    ∑ y : Fin M, Complex.exp (2 * Real.pi * (y : ℝ) * ((j : ℝ) - (k : ℝ)) / M * Complex.I) =
      if j = k then (M : ℂ) else 0 := by
  split_ifs with hjk
  · subst hjk; simp
  · set ω : ℂ := Complex.exp (2 * Real.pi * ((j : ℝ) - (k : ℝ)) / M * Complex.I)
    have hpow : ∀ y : ℕ,
        Complex.exp (2 * Real.pi * (y : ℝ) * ((j : ℝ) - (k : ℝ)) / M * Complex.I) = ω ^ y := by
      intro y
      rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hsum : ∑ y : Fin M,
        Complex.exp (2 * Real.pi * (y : ℝ) * ((j : ℝ) - (k : ℝ)) / M * Complex.I) =
        ∑ y ∈ Finset.range M, ω ^ y := by
      rw [Fin.sum_univ_eq_sum_range (fun y : ℕ =>
        Complex.exp (2 * Real.pi * (y : ℝ) * ((j : ℝ) - (k : ℝ)) / M * Complex.I))]
      exact Finset.sum_congr rfl fun y _ => hpow y
    rw [hsum]
    have hωM : ω ^ M = 1 := by
      rw [← Complex.exp_nat_mul]
      let d : ℤ := (j : ℤ) - (k : ℤ)
      have harg : (M : ℂ) * (2 * Real.pi * ((j : ℝ) - (k : ℝ)) / M * Complex.I) =
          (d : ℂ) * (2 * Real.pi * Complex.I) := by
        have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
        simp only [d, Int.cast_sub, Int.cast_natCast]
        push_cast
        field_simp [hMne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I d
    have hω_ne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
      have harg_eq : ((2 * Real.pi * (((j : ℝ) - (k : ℝ)) / M) : ℝ) : ℂ) * Complex.I =
          ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I := by
        have hL : ((2 * Real.pi * (((j : ℝ) - (k : ℝ)) / M) : ℝ) : ℂ) * Complex.I =
            2 * Real.pi * ((j : ℝ) - (k : ℝ)) / M * Complex.I := by push_cast; ring
        have hR : ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I =
            (n : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [hL, hR]; exact hn
      have hreal_mul : 2 * Real.pi * (((j : ℝ) - (k : ℝ)) / M) = 2 * Real.pi * (n : ℝ) := by
        have hcancel := mul_right_cancel₀ Complex.I_ne_zero harg_eq
        exact Complex.ofReal_injective hcancel
      have hreal : ((j : ℝ) - (k : ℝ)) / M = (n : ℝ) :=
        mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) hreal_mul
      have hjk_eq : (j : ℤ) - (k : ℤ) = n * (M : ℤ) := by
        have h1 : (j : ℝ) - (k : ℝ) = n * M := (div_eq_iff hM0.ne').mp hreal
        exact_mod_cast h1
      have hjlt : (j : ℤ) < M := by exact_mod_cast j.isLt
      have hklt : (k : ℤ) < M := by exact_mod_cast k.isLt
      have hj0 : (0 : ℤ) ≤ j := Nat.cast_nonneg _
      have hk0 : (0 : ℤ) ≤ k := Nat.cast_nonneg _
      have hn0 : n = 0 := by nlinarith
      rw [hn0, zero_mul, sub_eq_zero] at hjk_eq
      exact hjk (Fin.ext (by exact_mod_cast hjk_eq))
    have hgeom := geom_sum_mul ω M
    rw [hωM, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω_ne)

/-- Forward Quantum Fourier Transform `QFT_M` on the first register of
`EuclideanSpace ℂ (Fin M × α)`. -/
noncomputable def qftOnFirst {α : Type*} [Fintype α] (M : ℕ) (hM : 0 < M) :
    EuclideanSpace ℂ (Fin M × α) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin M × α) := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hsq : (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * (((Real.sqrt M)⁻¹ : ℝ) : ℂ) = (M : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hM0.le]; simp
  let fwd : EuclideanSpace ℂ (Fin M × α) → EuclideanSpace ℂ (Fin M × α) := fun Ψ =>
    WithLp.toLp 2 fun p =>
      (((Real.sqrt M)⁻¹ : ℝ) : ℂ) *
        ∑ j : Fin M, Complex.exp (2 * Real.pi * (j : ℝ) * (p.1 : ℝ) / M * Complex.I) *
          Ψ.ofLp (j, p.2)
  let inv : EuclideanSpace ℂ (Fin M × α) → EuclideanSpace ℂ (Fin M × α) := fun Ψ =>
    WithLp.toLp 2 fun p =>
      (((Real.sqrt M)⁻¹ : ℝ) : ℂ) *
        ∑ y : Fin M, Complex.exp (-(2 * Real.pi * (p.1 : ℝ) * (y : ℝ) / M * Complex.I)) *
          Ψ.ofLp (y, p.2)
  refine
    { toLinearEquiv :=
        { toFun := fwd
          map_add' := fun Ψ Φ => by
            ext ⟨y, a⟩
            simp only [fwd, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c Ψ => by
            ext ⟨y, a⟩
            change (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * ∑ j : Fin M,
                Complex.exp (2 * Real.pi * (j : ℝ) * (y : ℝ) / M * Complex.I) *
                  (c * Ψ.ofLp (j, a)) =
              c * ((((Real.sqrt M)⁻¹ : ℝ) : ℂ) * ∑ j : Fin M,
                Complex.exp (2 * Real.pi * (j : ℝ) * (y : ℝ) / M * Complex.I) * Ψ.ofLp (j, a))
            rw [← mul_assoc, mul_comm c, mul_assoc]
            congr 1
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
          invFun := inv
          left_inv := fun Ψ => by
            ext ⟨j, a⟩
            change (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * ∑ y : Fin M,
                Complex.exp (-(2 * Real.pi * (j : ℝ) * (y : ℝ) / M * Complex.I)) *
                  ((((Real.sqrt M)⁻¹ : ℝ) : ℂ) * ∑ k : Fin M,
                    Complex.exp (2 * Real.pi * (k : ℝ) * (y : ℝ) / M * Complex.I) *
                      Ψ.ofLp (k, a)) = Ψ.ofLp (j, a)
            have h1 : ∑ y : Fin M,
                Complex.exp (-(2 * Real.pi * (j : ℝ) * (y : ℝ) / M * Complex.I)) *
                  ((((Real.sqrt M)⁻¹ : ℝ) : ℂ) * ∑ k : Fin M,
                    Complex.exp (2 * Real.pi * (k : ℝ) * (y : ℝ) / M * Complex.I) *
                      Ψ.ofLp (k, a)) =
                (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * ∑ k : Fin M,
                  (∑ y : Fin M,
                    Complex.exp (2 * Real.pi * (y : ℝ) * ((k : ℝ) - (j : ℝ)) / M * Complex.I)) *
                    Ψ.ofLp (k, a) := by
              rw [Finset.mul_sum]
              calc ∑ y : Fin M,
                    Complex.exp (-(2 * Real.pi * (j : ℝ) * (y : ℝ) / M * Complex.I)) *
                      ((((Real.sqrt M)⁻¹ : ℝ) : ℂ) * ∑ k : Fin M,
                        Complex.exp (2 * Real.pi * (k : ℝ) * (y : ℝ) / M * Complex.I) *
                          Ψ.ofLp (k, a))
                  = ∑ y : Fin M, ∑ k : Fin M, (((Real.sqrt M)⁻¹ : ℝ) : ℂ) *
                      (Complex.exp (2 * Real.pi * (y : ℝ) * ((k : ℝ) - (j : ℝ)) / M * Complex.I) *
                        Ψ.ofLp (k, a)) := by
                    refine Finset.sum_congr rfl fun y _ => ?_
                    rw [Finset.mul_sum, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun k _ => ?_
                    have hexp : Complex.exp (-(2 * Real.pi * (j : ℝ) * (y : ℝ) / M * Complex.I)) *
                        Complex.exp (2 * Real.pi * (k : ℝ) * (y : ℝ) / M * Complex.I) =
                        Complex.exp (2 * Real.pi * (y : ℝ) * ((k : ℝ) - (j : ℝ)) / M *
                          Complex.I) := by
                      rw [← Complex.exp_add]; congr 1; ring
                    linear_combination (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * Ψ.ofLp (k, a) * hexp
                _ = ∑ k : Fin M, ∑ y : Fin M, (((Real.sqrt M)⁻¹ : ℝ) : ℂ) *
                      (Complex.exp (2 * Real.pi * (y : ℝ) * ((k : ℝ) - (j : ℝ)) / M * Complex.I) *
                        Ψ.ofLp (k, a)) := Finset.sum_comm
                _ = ∑ k : Fin M, (((Real.sqrt M)⁻¹ : ℝ) : ℂ) *
                      ((∑ y : Fin M,
                        Complex.exp (2 * Real.pi * (y : ℝ) * ((k : ℝ) - (j : ℝ)) / M * Complex.I)) *
                        Ψ.ofLp (k, a)) :=
                    Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum, Finset.sum_mul]
            rw [h1, ← mul_assoc, hsq]
            have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
            simp only [sum_exp_root_of_unity hM, ite_mul, zero_mul, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte, ← mul_assoc, inv_mul_cancel₀ hMne, one_mul]
          right_inv := fun Ψ => by
            ext ⟨y, a⟩
            change (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * ∑ j : Fin M,
                Complex.exp (2 * Real.pi * (j : ℝ) * (y : ℝ) / M * Complex.I) *
                  ((((Real.sqrt M)⁻¹ : ℝ) : ℂ) * ∑ z : Fin M,
                    Complex.exp (-(2 * Real.pi * (j : ℝ) * (z : ℝ) / M * Complex.I)) *
                      Ψ.ofLp (z, a)) = Ψ.ofLp (y, a)
            have h1 : ∑ j : Fin M,
                Complex.exp (2 * Real.pi * (j : ℝ) * (y : ℝ) / M * Complex.I) *
                  ((((Real.sqrt M)⁻¹ : ℝ) : ℂ) * ∑ z : Fin M,
                    Complex.exp (-(2 * Real.pi * (j : ℝ) * (z : ℝ) / M * Complex.I)) *
                      Ψ.ofLp (z, a)) =
                (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * ∑ z : Fin M,
                  (∑ j : Fin M,
                    Complex.exp (2 * Real.pi * (j : ℝ) * ((y : ℝ) - (z : ℝ)) / M * Complex.I)) *
                    Ψ.ofLp (z, a) := by
              rw [Finset.mul_sum]
              calc ∑ j : Fin M,
                    Complex.exp (2 * Real.pi * (j : ℝ) * (y : ℝ) / M * Complex.I) *
                      ((((Real.sqrt M)⁻¹ : ℝ) : ℂ) * ∑ z : Fin M,
                        Complex.exp (-(2 * Real.pi * (j : ℝ) * (z : ℝ) / M * Complex.I)) *
                          Ψ.ofLp (z, a))
                  = ∑ j : Fin M, ∑ z : Fin M, (((Real.sqrt M)⁻¹ : ℝ) : ℂ) *
                      (Complex.exp (2 * Real.pi * (j : ℝ) * ((y : ℝ) - (z : ℝ)) / M * Complex.I) *
                        Ψ.ofLp (z, a)) := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [Finset.mul_sum, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun z _ => ?_
                    have hexp : Complex.exp (2 * Real.pi * (j : ℝ) * (y : ℝ) / M * Complex.I) *
                        Complex.exp (-(2 * Real.pi * (j : ℝ) * (z : ℝ) / M * Complex.I)) =
                        Complex.exp (2 * Real.pi * (j : ℝ) * ((y : ℝ) - (z : ℝ)) / M *
                          Complex.I) := by
                      rw [← Complex.exp_add]; congr 1; ring
                    linear_combination (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * Ψ.ofLp (z, a) * hexp
                _ = ∑ z : Fin M, ∑ j : Fin M, (((Real.sqrt M)⁻¹ : ℝ) : ℂ) *
                      (Complex.exp (2 * Real.pi * (j : ℝ) * ((y : ℝ) - (z : ℝ)) / M * Complex.I) *
                        Ψ.ofLp (z, a)) := Finset.sum_comm
                _ = ∑ z : Fin M, (((Real.sqrt M)⁻¹ : ℝ) : ℂ) *
                      ((∑ j : Fin M,
                        Complex.exp (2 * Real.pi * (j : ℝ) * ((y : ℝ) - (z : ℝ)) / M * Complex.I)) *
                        Ψ.ofLp (z, a)) :=
                    Finset.sum_congr rfl fun z _ => by rw [← Finset.mul_sum, Finset.sum_mul]
            rw [h1, ← mul_assoc, hsq]
            have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
            simp only [sum_exp_root_of_unity hM, ite_mul, zero_mul, Finset.sum_ite_eq,
              Finset.mem_univ, ↓reduceIte, ← mul_assoc, inv_mul_cancel₀ hMne, one_mul] }
      norm_map' := fun Ψ => by
        change ‖fwd Ψ‖ = ‖Ψ‖
        have hsq_c : ((‖fwd Ψ‖ ^ 2 : ℝ) : ℂ) = ((‖Ψ‖ ^ 2 : ℝ) : ℂ) := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          push_cast
          simp only [Fintype.sum_prod_type]
          rw [Finset.sum_comm]
          calc ∑ a : α, ∑ y : Fin M, (‖(fwd Ψ).ofLp (y, a)‖ : ℂ) ^ 2
              = ∑ a : α, ∑ j : Fin M, (‖Ψ.ofLp (j, a)‖ : ℂ) ^ 2 := by
                refine Finset.sum_congr rfl fun a _ => ?_
                have hnorm_c (z : ℂ) : (‖z‖ : ℂ) ^ 2 = starRingEnd ℂ z * z := by
                  rw [mul_comm, Complex.mul_conj']
                simp only [hnorm_c]
                have hf_eq (y : Fin M) : (fwd Ψ).ofLp (y, a) =
                    (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * ∑ j : Fin M,
                      Complex.exp (2 * Real.pi * (j : ℝ) * (y : ℝ) / M * Complex.I) *
                        Ψ.ofLp (j, a) := rfl
                simp only [hf_eq, map_mul, map_sum, Complex.conj_ofReal]
                have hstep : ∑ y : Fin M,
                    ((((Real.sqrt M)⁻¹ : ℝ) : ℂ) * ∑ k : Fin M,
                      starRingEnd ℂ (Complex.exp (2 * Real.pi * (k : ℝ) * (y : ℝ) / M *
                        Complex.I)) * starRingEnd ℂ (Ψ.ofLp (k, a))) *
                    ((((Real.sqrt M)⁻¹ : ℝ) : ℂ) * ∑ j : Fin M,
                      Complex.exp (2 * Real.pi * (j : ℝ) * (y : ℝ) / M * Complex.I) *
                        Ψ.ofLp (j, a)) =
                    (M : ℂ)⁻¹ * ∑ j : Fin M, ∑ k : Fin M,
                      (∑ y : Fin M, Complex.exp (2 * Real.pi * (y : ℝ) * ((j : ℝ) - (k : ℝ)) / M *
                        Complex.I)) * (starRingEnd ℂ (Ψ.ofLp (k, a)) * Ψ.ofLp (j, a)) := by
                  rw [Finset.mul_sum]
                  calc ∑ y : Fin M,
                        ((((Real.sqrt M)⁻¹ : ℝ) : ℂ) * ∑ k : Fin M,
                          starRingEnd ℂ (Complex.exp (2 * Real.pi * (k : ℝ) * (y : ℝ) / M *
                            Complex.I)) * starRingEnd ℂ (Ψ.ofLp (k, a))) *
                        ((((Real.sqrt M)⁻¹ : ℝ) : ℂ) * ∑ j : Fin M,
                          Complex.exp (2 * Real.pi * (j : ℝ) * (y : ℝ) / M * Complex.I) *
                            Ψ.ofLp (j, a))
                      = ∑ y : Fin M, ∑ j : Fin M, ∑ k : Fin M,
                          (M : ℂ)⁻¹ * (Complex.exp (2 * Real.pi * (y : ℝ) * ((j : ℝ) - (k : ℝ)) /
                            M * Complex.I) * (starRingEnd ℂ (Ψ.ofLp (k, a)) * Ψ.ofLp (j, a))) := by
                        refine Finset.sum_congr rfl fun y _ => ?_
                        have hrearr : ((((Real.sqrt M)⁻¹ : ℝ) : ℂ) * ∑ k : Fin M,
                              starRingEnd ℂ (Complex.exp (2 * Real.pi * (k : ℝ) * (y : ℝ) / M *
                                Complex.I)) * starRingEnd ℂ (Ψ.ofLp (k, a))) *
                            ((((Real.sqrt M)⁻¹ : ℝ) : ℂ) * ∑ j : Fin M,
                              Complex.exp (2 * Real.pi * (j : ℝ) * (y : ℝ) / M * Complex.I) *
                                Ψ.ofLp (j, a)) =
                            (M : ℂ)⁻¹ * ((∑ j : Fin M, Complex.exp (2 * Real.pi * (j : ℝ) *
                                (y : ℝ) / M * Complex.I) * Ψ.ofLp (j, a)) *
                              (∑ k : Fin M, starRingEnd ℂ (Complex.exp (2 * Real.pi * (k : ℝ) *
                                (y : ℝ) / M * Complex.I)) * starRingEnd ℂ (Ψ.ofLp (k, a)))) := by
                          rw [← hsq]; ring
                        rw [hrearr, Finset.sum_mul, Finset.mul_sum]
                        refine Finset.sum_congr rfl fun j _ => ?_
                        rw [Finset.mul_sum, Finset.mul_sum]
                        refine Finset.sum_congr rfl fun k _ => ?_
                        have hconj : starRingEnd ℂ (Complex.exp (2 * Real.pi * (k : ℝ) * (y : ℝ) /
                            M * Complex.I)) =
                            Complex.exp (-(2 * Real.pi * (k : ℝ) * (y : ℝ) / M * Complex.I)) := by
                          rw [← Complex.exp_conj]
                          congr 1
                          simp only [map_mul, map_div₀, map_ofNat, Complex.conj_ofReal,
                            Complex.conj_I, map_natCast]
                          ring
                        rw [hconj]
                        have hexp : Complex.exp (2 * Real.pi * (j : ℝ) * (y : ℝ) / M * Complex.I) *
                            Complex.exp (-(2 * Real.pi * (k : ℝ) * (y : ℝ) / M * Complex.I)) =
                            Complex.exp (2 * Real.pi * (y : ℝ) * ((j : ℝ) - (k : ℝ)) / M *
                              Complex.I) := by
                          rw [← Complex.exp_add]; congr 1; ring
                        linear_combination (M : ℂ)⁻¹ * Ψ.ofLp (j, a) *
                          starRingEnd ℂ (Ψ.ofLp (k, a)) * hexp
                    _ = ∑ j : Fin M, ∑ y : Fin M, ∑ k : Fin M,
                          (M : ℂ)⁻¹ * (Complex.exp (2 * Real.pi * (y : ℝ) * ((j : ℝ) - (k : ℝ)) /
                            M * Complex.I) * (starRingEnd ℂ (Ψ.ofLp (k, a)) * Ψ.ofLp (j, a))) :=
                        Finset.sum_comm
                    _ = ∑ j : Fin M, (M : ℂ)⁻¹ * ∑ k : Fin M,
                          (∑ y : Fin M, Complex.exp (2 * Real.pi * (y : ℝ) * ((j : ℝ) - (k : ℝ)) /
                            M * Complex.I)) * (starRingEnd ℂ (Ψ.ofLp (k, a)) * Ψ.ofLp (j, a)) := by
                        refine Finset.sum_congr rfl fun j _ => ?_
                        rw [Finset.sum_comm, Finset.mul_sum]
                        refine Finset.sum_congr rfl fun k _ => ?_
                        rw [← Finset.mul_sum, Finset.sum_mul]
                rw [hstep]
                have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
                simp only [sum_exp_root_of_unity hM, ite_mul, zero_mul, Finset.sum_ite_eq,
                  Finset.mem_univ, ↓reduceIte]
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [← mul_assoc, inv_mul_cancel₀ hMne, one_mul]
            _ = ∑ j : Fin M, ∑ a : α, (‖Ψ.ofLp (j, a)‖ : ℂ) ^ 2 := Finset.sum_comm
        have hsq_r : ‖fwd Ψ‖ ^ 2 = ‖Ψ‖ ^ 2 := Complex.ofReal_injective hsq_c
        nlinarith [norm_nonneg (fwd Ψ), norm_nonneg Ψ] }

/-- Inverse Quantum Fourier Transform `QFT_M†` on the first register. -/
noncomputable def qftInvOnFirst {α : Type*} [Fintype α] (M : ℕ) (hM : 0 < M) :
    EuclideanSpace ℂ (Fin M × α) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin M × α) :=
  (qftOnFirst M hM).symm

theorem qftOnFirst_apply {α : Type*} [Fintype α] (M : ℕ) (hM : 0 < M)
    (Ψ : EuclideanSpace ℂ (Fin M × α)) (y : Fin M) (a : α) :
    (qftOnFirst M hM Ψ).ofLp (y, a) =
      (((Real.sqrt M)⁻¹ : ℝ) : ℂ) *
        ∑ j : Fin M, Complex.exp (2 * Real.pi * (j : ℝ) * (y : ℝ) / M * Complex.I) *
          Ψ.ofLp (j, a) := by
  rw [qftOnFirst]; rfl

theorem qftInvOnFirst_apply {α : Type*} [Fintype α] (M : ℕ) (hM : 0 < M)
    (Ψ : EuclideanSpace ℂ (Fin M × α)) (y : Fin M) (a : α) :
    (qftInvOnFirst M hM Ψ).ofLp (y, a) =
      (((Real.sqrt M)⁻¹ : ℝ) : ℂ) *
        ∑ j : Fin M, Complex.exp (-(2 * Real.pi * (y : ℝ) * (j : ℝ) / M * Complex.I)) *
          Ψ.ofLp (j, a) := by
  rw [qftInvOnFirst, qftOnFirst]; rfl

private theorem iter_symm_iter {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (Q : E ≃ₗᵢ[ℂ] E) (k : ℕ) (v : E) : Q.symm^[k] (Q^[k] v) = v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
      LinearIsometryEquiv.symm_apply_apply, ih]

private theorem iter_iter_symm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (Q : E ≃ₗᵢ[ℂ] E) (k : ℕ) (v : E) : Q^[k] (Q.symm^[k] v) = v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
      LinearIsometryEquiv.apply_symm_apply, ih]

private theorem iter_map_add {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (Q : E ≃ₗᵢ[ℂ] E) (k : ℕ) (u v : E) : Q^[k] (u + v) = Q^[k] u + Q^[k] v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_add]

private theorem iter_map_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (Q : E ≃ₗᵢ[ℂ] E) (k : ℕ) (c : ℂ) (v : E) : Q^[k] (c • v) = c • Q^[k] v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]

private theorem iter_norm_map {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (Q : E ≃ₗᵢ[ℂ] E) (k : ℕ) (v : E) : ‖Q^[k] v‖ = ‖v‖ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Q.norm_map, ih]

/-- Controlled-`Q` unitary `|j⟩ ⊗ |η⟩ ↦ |j⟩ ⊗ (Q^[j] |η⟩)` on `EuclideanSpace ℂ (Fin M × α)`. -/
noncomputable def ctrlIterate {α : Type*} [Fintype α] (M : ℕ)
    (Q : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    EuclideanSpace ℂ (Fin M × α) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin M × α) := by
  let slice : Fin M → EuclideanSpace ℂ (Fin M × α) → EuclideanSpace ℂ α :=
    fun j Ψ => WithLp.toLp 2 fun a => Ψ.ofLp (j, a)
  let fwd : EuclideanSpace ℂ (Fin M × α) → EuclideanSpace ℂ (Fin M × α) :=
    fun Ψ => WithLp.toLp 2 fun p => (Q^[p.1.val] (slice p.1 Ψ)).ofLp p.2
  let inv : EuclideanSpace ℂ (Fin M × α) → EuclideanSpace ℂ (Fin M × α) :=
    fun Ψ => WithLp.toLp 2 fun p => (Q.symm^[p.1.val] (slice p.1 Ψ)).ofLp p.2
  have hslice_add : ∀ j Ψ Φ, slice j (Ψ + Φ) = slice j Ψ + slice j Φ := fun j Ψ Φ => by
    ext a; rfl
  have hslice_smul : ∀ j (c : ℂ) Ψ, slice j (c • Ψ) = c • slice j Ψ := fun j c Ψ => by
    ext a; rfl
  refine
    { toLinearEquiv :=
        { toFun := fwd
          map_add' := fun Ψ Φ => by
            ext ⟨j, a⟩
            change (Q^[j.val] (slice j (Ψ + Φ))).ofLp a =
              (Q^[j.val] (slice j Ψ)).ofLp a + (Q^[j.val] (slice j Φ)).ofLp a
            rw [hslice_add, iter_map_add]; rfl
          map_smul' := fun c Ψ => by
            ext ⟨j, a⟩
            change (Q^[j.val] (slice j (c • Ψ))).ofLp a = c * (Q^[j.val] (slice j Ψ)).ofLp a
            rw [hslice_smul, iter_map_smul]; rfl
          invFun := inv
          left_inv := fun Ψ => by
            ext ⟨j, a⟩
            have hsl : slice j (fwd Ψ) = Q^[j.val] (slice j Ψ) := by ext b; rfl
            change (Q.symm^[j.val] (slice j (fwd Ψ))).ofLp a = Ψ.ofLp (j, a)
            rw [hsl, iter_symm_iter]
          right_inv := fun Ψ => by
            ext ⟨j, a⟩
            have hsl : slice j (inv Ψ) = Q.symm^[j.val] (slice j Ψ) := by ext b; rfl
            change (Q^[j.val] (slice j (inv Ψ))).ofLp a = Ψ.ofLp (j, a)
            rw [hsl, iter_iter_symm] }
      norm_map' := fun Ψ => by
        change ‖fwd Ψ‖ = ‖Ψ‖
        have hsq : ‖fwd Ψ‖ ^ 2 = ‖Ψ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
            Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ => ?_
          have h2 : ‖Q^[j.val] (slice j Ψ)‖ ^ 2 = ‖slice j Ψ‖ ^ 2 := by rw [iter_norm_map]
          simpa only [EuclideanSpace.norm_sq_eq, fwd, slice] using h2
        nlinarith [norm_nonneg (fwd Ψ), norm_nonneg Ψ] }

theorem ctrlIterate_apply {α : Type*} [Fintype α] (M : ℕ)
    (Q : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (Ψ : EuclideanSpace ℂ (Fin M × α)) (j : Fin M) (a : α) :
    (ctrlIterate M Q Ψ).ofLp (j, a) =
      (Q^[j.val] (WithLp.toLp 2 fun b => Ψ.ofLp (j, b))).ofLp a := by
  rw [ctrlIterate]; rfl

end QFTAndControlled

end Papers.arxiv_2510_05089
