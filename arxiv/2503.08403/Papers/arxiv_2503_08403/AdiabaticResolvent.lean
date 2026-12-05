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

public import Papers.arxiv_2503_08403.AdiabaticSpectrum

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Projectors, Resolvents, and Perturbation Bounds

This module builds on `Papers.arxiv_2503_08403.AdiabaticSpectrum` to develop the spectral
projector and discrete-resolvent perturbation theory used to prove the discrete adiabatic theorem
and Equation (8) (`main.tex:279`) in `Papers.arxiv_2503_08403.AdiabaticQAOA`:

* Spectral projections `groundProj C s` and `excitedProj C s`, reduced resolvent
  `redResolvent C s`, discrete resolvent `discResolvent C s τ`, and step evolution unitary
  `stepUnitary C s τ = exp(-i τ H(s))`.
* Exact discrete commutator inversion (`commutator_solve_symm`), projector Lipschitz and
  second-order Taylor bounds (`norm_groundProj_sub_le`, `norm_groundProj_taylor_le`,
  `norm_groundProjDeriv_sub_le`), and resolvent Lipschitz bounds (`norm_discResolvent_le`,
  `norm_discResolvent_sub_le`).
-/

public section

namespace Papers.arxiv_2503_08403

open Matrix Finset Cslib.Quantum

private theorem clm_adjoint_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A B : E →L[ℂ] E) :
    (A * B).adjoint = B.adjoint * A.adjoint :=
  ContinuousLinearMap.adjoint_comp A B

private theorem clm_adjoint_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (c : ℂ) (A : E →L[ℂ] E) :
    (c • A).adjoint = starRingEnd ℂ c • A.adjoint :=
  map_smulₛₗ ContinuousLinearMap.adjoint c A

/-! ### Spectral projectors, resolvents, and discrete evolution unitaries -/

/-- Orthogonal projection `P(s)` onto the ground state of `interpHam C s`. -/
noncomputable def groundProj {n : ℕ} (C : (Fin n → Bool) → ℝ) (s : ℝ) :
    EuclideanSpace ℂ (Fin n → Bool) →L[ℂ] EuclideanSpace ℂ (Fin n → Bool) :=
  diagOp (hamBasis C s) (fun i => if i = groundIdx n then 1 else 0)

/-- Orthogonal projection `Q(s) = 1 - P(s)` onto the excited subspace of `interpHam C s`. -/
noncomputable def excitedProj {n : ℕ} (C : (Fin n → Bool) → ℝ) (s : ℝ) :
    EuclideanSpace ℂ (Fin n → Bool) →L[ℂ] EuclideanSpace ℂ (Fin n → Bool) :=
  diagOp (hamBasis C s) (fun i => if i = groundIdx n then 0 else 1)

/-- Reduced resolvent `R(s) = (H(s) - λ_0(s))⁻¹ Q(s)`. -/
noncomputable def redResolvent {n : ℕ} (C : (Fin n → Bool) → ℝ) (s : ℝ) :
    EuclideanSpace ℂ (Fin n → Bool) →L[ℂ] EuclideanSpace ℂ (Fin n → Bool) :=
  diagOp (hamBasis C s)
    (fun i => if i = groundIdx n then 0 else ((hamEigs C s i - groundEnergy C s : ℝ) : ℂ)⁻¹)

/-- Discrete resolvent `R̃(s, τ) = (exp(i τ (H(s) - λ_0(s))) - 1)⁻¹ Q(s)`. -/
noncomputable def discResolvent {n : ℕ} (C : (Fin n → Bool) → ℝ) (s τ : ℝ) :
    EuclideanSpace ℂ (Fin n → Bool) →L[ℂ] EuclideanSpace ℂ (Fin n → Bool) :=
  diagOp (hamBasis C s)
    (fun i => if i = groundIdx n then 0
      else (Complex.exp (Complex.I * (τ : ℂ) *
        ((hamEigs C s i - groundEnergy C s : ℝ) : ℂ)) - 1)⁻¹)

/-- Single-step adiabatic evolution unitary `W(s, τ) = exp(-i τ H(s))`. -/
noncomputable def stepUnitary {n : ℕ} (C : (Fin n → Bool) → ℝ) (s τ : ℝ) :
    EuclideanSpace ℂ (Fin n → Bool) →L[ℂ] EuclideanSpace ℂ (Fin n → Bool) :=
  NormedSpace.exp ((-Complex.I * (τ : ℂ)) • interpHam C s)

/-- Operator-exponential formula for `stepUnitary`. -/
theorem stepUnitary_eq_exp {n : ℕ} (C : (Fin n → Bool) → ℝ) (s τ : ℝ) :
    stepUnitary C s τ = NormedSpace.exp ((-Complex.I * (τ : ℂ)) • interpHam C s) := by
  rfl

/-- Action of `groundProj C s` on a vector `x`: projection onto `hamBasis C s (groundIdx n)`. -/
theorem groundProj_apply {n : ℕ} (C : (Fin n → Bool) → ℝ) (s : ℝ)
    (x : EuclideanSpace ℂ (Fin n → Bool)) :
    groundProj C s x = inner ℂ (hamBasis C s (groundIdx n)) x • hamBasis C s (groundIdx n) := by
  rw [groundProj, diagOp_apply, Finset.sum_eq_single (groundIdx n)]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Action of `excitedProj C s` in the eigenbasis `hamBasis C s`. -/
theorem excitedProj_apply {n : ℕ} (C : (Fin n → Bool) → ℝ) (s : ℝ)
    (x : EuclideanSpace ℂ (Fin n → Bool)) :
    excitedProj C s x =
      ∑ i : Fin (2 ^ n), ((if i = groundIdx n then (0 : ℂ) else 1) *
        inner ℂ (hamBasis C s i) x) • hamBasis C s i := by
  rw [excitedProj, diagOp_apply]

/-- Spectral diagonalization of `stepUnitary C s τ`. -/
theorem stepUnitary_eq_diagOp {n : ℕ} (C : (Fin n → Bool) → ℝ) (s τ : ℝ) :
    stepUnitary C s τ =
      diagOp (hamBasis C s)
        (fun i => Complex.exp (-Complex.I * (τ : ℂ) * (hamEigs C s i : ℂ))) := by
  rw [stepUnitary, interpHam_eq_diagOp, diagOp_smul, exp_diagOp]

private theorem stepUnitary_adjoint_eq_diagOp {n : ℕ} (C : (Fin n → Bool) → ℝ) (s τ : ℝ) :
    (stepUnitary C s τ).adjoint =
      diagOp (hamBasis C s)
        (fun i => Complex.exp (Complex.I * (τ : ℂ) * (hamEigs C s i : ℂ))) := by
  rw [stepUnitary_eq_diagOp, diagOp_adjoint]
  congr 1; funext i
  rw [Complex.star_def, ← Complex.exp_conj]
  simp [Complex.conj_I, Complex.conj_ofReal]

/-- Operator norm bound `‖stepUnitary C s τ‖ ≤ 1`. -/
theorem norm_stepUnitary_le {n : ℕ} (C : (Fin n → Bool) → ℝ) (s τ : ℝ) :
    ‖stepUnitary C s τ‖ ≤ 1 := by
  rw [stepUnitary_eq_diagOp]
  refine norm_diagOp_le _ _ zero_le_one fun i => ?_
  have harg : -Complex.I * (τ : ℂ) * (hamEigs C s i : ℂ) =
      ((-(τ * hamEigs C s i) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- `stepUnitary C s τ` preserves vector norms. -/
theorem norm_stepUnitary_apply {n : ℕ} (C : (Fin n → Bool) → ℝ) (s τ : ℝ)
    (x : EuclideanSpace ℂ (Fin n → Bool)) :
    ‖stepUnitary C s τ x‖ = ‖x‖ := by
  rw [stepUnitary_eq_diagOp]
  refine norm_diagOp_apply_eq_of_norm_eq_one _ _ (fun i => ?_) x
  have harg : -Complex.I * (τ : ℂ) * (hamEigs C s i : ℂ) =
      ((-(τ * hamEigs C s i) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Unitarity of `stepUnitary C s τ`: `W(s, τ)^* W(s, τ) = 1`. -/
theorem stepUnitary_adjoint_mul_self {n : ℕ} (C : (Fin n → Bool) → ℝ) (s τ : ℝ) :
    (stepUnitary C s τ).adjoint * stepUnitary C s τ = 1 := by
  rw [stepUnitary_adjoint_eq_diagOp, stepUnitary_eq_diagOp, diagOp_mul, ← diagOp_one (hamBasis C s)]
  congr 1; funext i
  rw [← Complex.exp_add]
  have h0 : Complex.I * (τ : ℂ) * (hamEigs C s i : ℂ) +
      -Complex.I * (τ : ℂ) * (hamEigs C s i : ℂ) = 0 := by ring
  rw [h0, Complex.exp_zero]

/-- `groundProj C s` commutes with `stepUnitary C s τ`. -/
theorem groundProj_mul_stepUnitary {n : ℕ} (C : (Fin n → Bool) → ℝ) (s τ : ℝ) :
    groundProj C s * stepUnitary C s τ = stepUnitary C s τ * groundProj C s := by
  simp only [groundProj, stepUnitary_eq_diagOp, diagOp_mul]
  congr 1; funext i; ring

/-- `groundProj C s + excitedProj C s = 1`. -/
theorem groundProj_add_excitedProj {n : ℕ} (C : (Fin n → Bool) → ℝ) (s : ℝ) :
    groundProj C s + excitedProj C s = 1 := by
  rw [groundProj, excitedProj, diagOp_add, ← diagOp_one (hamBasis C s)]
  congr 1; funext i; split_ifs <;> simp

/-- `groundProj C s` is idempotent. -/
theorem groundProj_mul_self {n : ℕ} (C : (Fin n → Bool) → ℝ) (s : ℝ) :
    groundProj C s * groundProj C s = groundProj C s := by
  rw [groundProj, diagOp_mul]
  congr 1; funext i; split_ifs <;> simp

/-- `groundProj C s` is self-adjoint. -/
theorem groundProj_adjoint {n : ℕ} (C : (Fin n → Bool) → ℝ) (s : ℝ) :
    (groundProj C s).adjoint = groundProj C s := by
  rw [groundProj, diagOp_adjoint]
  congr 1; funext i; split_ifs <;> simp

/-- `excitedProj C s` is self-adjoint. -/
theorem excitedProj_adjoint {n : ℕ} (C : (Fin n → Bool) → ℝ) (s : ℝ) :
    (excitedProj C s).adjoint = excitedProj C s := by
  rw [excitedProj, diagOp_adjoint]
  congr 1; funext i; split_ifs <;> simp

private theorem redResolvent_adjoint {n : ℕ} (C : (Fin n → Bool) → ℝ) (s : ℝ) :
    (redResolvent C s).adjoint = redResolvent C s := by
  rw [redResolvent, diagOp_adjoint]
  congr 1; funext i; split_ifs <;> simp

/-- `‖groundProj C s‖ ≤ 1`. -/
theorem norm_groundProj_le {n : ℕ} (C : (Fin n → Bool) → ℝ) (s : ℝ) :
    ‖groundProj C s‖ ≤ 1 := by
  rw [groundProj]
  refine norm_diagOp_le _ _ zero_le_one fun i => ?_
  split_ifs <;> simp

/-- `‖excitedProj C s‖ ≤ 1`. -/
theorem norm_excitedProj_le {n : ℕ} (C : (Fin n → Bool) → ℝ) (s : ℝ) :
    ‖excitedProj C s‖ ≤ 1 := by
  rw [excitedProj]
  refine norm_diagOp_le _ _ zero_le_one fun i => ?_
  split_ifs <;> simp

/-- `groundProj C s * excitedProj C s = 0`. -/
theorem groundProj_mul_excitedProj {n : ℕ} (C : (Fin n → Bool) → ℝ) (s : ℝ) :
    groundProj C s * excitedProj C s = 0 := by
  rw [groundProj, excitedProj, diagOp_mul]
  refine ext_of_orthonormalBasis (hamBasis C s) fun i => ?_
  rw [diagOp_basis]; split_ifs <;> simp

/-- `excitedProj C s * groundProj C s = 0`. -/
theorem excitedProj_mul_groundProj {n : ℕ} (C : (Fin n → Bool) → ℝ) (s : ℝ) :
    excitedProj C s * groundProj C s = 0 := by
  rw [groundProj, excitedProj, diagOp_mul]
  refine ext_of_orthonormalBasis (hamBasis C s) fun i => ?_
  rw [diagOp_basis]; split_ifs <;> simp

private theorem interpHam_mul_groundProj {n : ℕ} (C : (Fin n → Bool) → ℝ) (s : ℝ) :
    interpHam C s * groundProj C s = (groundEnergy C s : ℂ) • groundProj C s := by
  rw [interpHam_eq_diagOp, groundProj, diagOp_mul, diagOp_smul]
  congr 1; funext i
  split_ifs with hi
  · subst hi; simp [groundEnergy_eq_hamEigs]
  · simp

private theorem redResolvent_mul_excitedProj {n : ℕ} (C : (Fin n → Bool) → ℝ) (s : ℝ) :
    redResolvent C s * excitedProj C s = redResolvent C s := by
  rw [redResolvent, excitedProj, diagOp_mul]
  congr 1; funext i; split_ifs <;> simp

private theorem excitedProj_mul_redResolvent {n : ℕ} (C : (Fin n → Bool) → ℝ) (s : ℝ) :
    excitedProj C s * redResolvent C s = redResolvent C s := by
  rw [redResolvent, excitedProj, diagOp_mul]
  congr 1; funext i; split_ifs <;> simp

private theorem discResolvent_mul_excitedProj {n : ℕ} (C : (Fin n → Bool) → ℝ) (s τ : ℝ) :
    discResolvent C s τ * excitedProj C s = discResolvent C s τ := by
  rw [discResolvent, excitedProj, diagOp_mul]
  congr 1; funext i; split_ifs <;> simp

private theorem excitedProj_mul_discResolvent {n : ℕ} (C : (Fin n → Bool) → ℝ) (s τ : ℝ) :
    excitedProj C s * discResolvent C s τ = discResolvent C s τ := by
  rw [discResolvent, excitedProj, diagOp_mul]
  congr 1; funext i; split_ifs <;> simp

private theorem redResolvent_mul_ham_sub {n : ℕ} (C : (Fin n → Bool) → ℝ) (s : ℝ) {Δ : ℝ}
    (hΔ : 0 < Δ)
    (hgap : ∀ i : Fin (2 ^ n), i ≠ groundIdx n → Δ ≤ hamEigs C s i - groundEnergy C s) :
    redResolvent C s * (interpHam C s - (groundEnergy C s : ℂ) • 1) = excitedProj C s := by
  rw [redResolvent, interpHam_eq_diagOp, ← diagOp_one (hamBasis C s), diagOp_smul, diagOp_sub,
    diagOp_mul, excitedProj]
  congr 1; funext i
  split_ifs with hi
  · simp
  · have hpos : 0 < hamEigs C s i - groundEnergy C s := lt_of_lt_of_le hΔ (hgap i hi)
    have hne : ((hamEigs C s i - groundEnergy C s : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hpos.ne'
    have hsub : (hamEigs C s i : ℂ) - (groundEnergy C s : ℂ) * 1 =
        ((hamEigs C s i - groundEnergy C s : ℝ) : ℂ) := by push_cast; ring
    rw [hsub, inv_mul_cancel₀ hne]

private theorem ham_sub_mul_redResolvent {n : ℕ} (C : (Fin n → Bool) → ℝ) (s : ℝ) {Δ : ℝ}
    (hΔ : 0 < Δ)
    (hgap : ∀ i : Fin (2 ^ n), i ≠ groundIdx n → Δ ≤ hamEigs C s i - groundEnergy C s) :
    (interpHam C s - (groundEnergy C s : ℂ) • 1) * redResolvent C s = excitedProj C s := by
  have h := congrArg ContinuousLinearMap.adjoint (redResolvent_mul_ham_sub C s hΔ hgap)
  rw [clm_adjoint_mul, map_sub, clm_adjoint_smul, ContinuousLinearMap.adjoint_one,
    interpHam_adjoint, redResolvent_adjoint, excitedProj_adjoint] at h
  simpa using h

private theorem norm_redResolvent_le {n : ℕ} (C : (Fin n → Bool) → ℝ) (s : ℝ) {Δ : ℝ}
    (hΔ : 0 < Δ)
    (hgap : ∀ i : Fin (2 ^ n), i ≠ groundIdx n → Δ ≤ hamEigs C s i - groundEnergy C s) :
    ‖redResolvent C s‖ ≤ Δ⁻¹ := by
  rw [redResolvent]
  refine norm_diagOp_le _ _ (inv_nonneg.mpr hΔ.le) fun i => ?_
  split_ifs with hi
  · simp [inv_nonneg.mpr hΔ.le]
  · rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (lt_of_lt_of_le hΔ (hgap i hi))]
    exact inv_anti₀ hΔ (hgap i hi)

/-- Lower bound `‖exp(i θ) - 1‖ ≥ (2 / π) θ` for `0 ≤ θ ≤ π`. -/
private theorem two_div_pi_mul_le_norm_exp_I_sub_one {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
    2 / Real.pi * θ ≤ ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ := by
  have hsin_nonneg : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hnorm_eq : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ = 2 * Real.sin (θ / 2) := by
    have hsq : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hexp : Complex.exp (Complex.I * (θ : ℂ)) =
          Complex.cos θ + Complex.sin θ * Complex.I := by
        rw [mul_comm, Complex.exp_mul_I]
      rw [hexp]
      simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
        Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
        mul_one, sub_zero, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im,
        Complex.cos_ofReal_im, Complex.mul_im, zero_add, Complex.one_im]
      have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have h := Real.cos_two_mul' (θ / 2)
        have h2 : 2 * (θ / 2) = θ := by ring
        rw [h2] at h
        have hsc2 : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 :=
          Real.sin_sq_add_cos_sq (θ / 2)
        linarith
      nlinarith
    nlinarith [norm_nonneg (Complex.exp (Complex.I * (θ : ℂ)) - 1)]
  rw [hnorm_eq]
  have hle := Real.mul_le_sin (by linarith : 0 ≤ θ / 2) (by linarith : θ / 2 ≤ Real.pi / 2)
  linarith

private theorem hamEigs_sub_groundEnergy_le {n : ℕ} (C : (Fin n → Bool) → ℝ) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (i : Fin (2 ^ n)) :
    hamEigs C s i - groundEnergy C s ≤
      2 * (‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerHamiltonian n)‖ +
        ‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (costHamiltonian C)‖) := by
  have hnormH := norm_interpHam_le C hs0 hs1
  have heig_le : ∀ j : Fin (2 ^ n), |hamEigs C s j| ≤ ‖interpHam C s‖ := by
    intro j
    have heig := interpHam_hamBasis C s j
    have hnorm := congrArg norm heig
    have hv : ‖hamBasis C s j‖ = 1 := (hamBasis C s).orthonormal.1 j
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hv, mul_one] at hnorm
    rw [← hnorm]
    simpa [hv] using ContinuousLinearMap.le_opNorm (interpHam C s) (hamBasis C s j)
  have hg : groundEnergy C s = hamEigs C s (groundIdx n) := groundEnergy_eq_hamEigs C s
  have h1 := le_abs_self (hamEigs C s i)
  have h2 := neg_le_abs (hamEigs C s (groundIdx n))
  have hb1 := heig_le i
  have hb2 := heig_le (groundIdx n)
  rw [hg]
  linarith

/-- Operator-norm bound `‖discResolvent C s τ‖ ≤ π / (2 τ Δ)` under spectral gap `Δ`. -/
theorem norm_discResolvent_le {n : ℕ} (C : (Fin n → Bool) → ℝ) {s τ Δ : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hτ : 0 < τ) (hΔ : 0 < Δ)
    (hgap : ∀ i : Fin (2 ^ n), i ≠ groundIdx n → Δ ≤ hamEigs C s i - groundEnergy C s)
    (hsmall : τ * (2 * (‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerHamiltonian n)‖ +
      ‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (costHamiltonian C)‖) + 1) ≤ Real.pi) :
    ‖discResolvent C s τ‖ ≤ Real.pi / (2 * τ * Δ) := by
  rw [discResolvent]
  refine norm_diagOp_le _ _ (by positivity) fun i => ?_
  split_ifs with hi
  · rw [norm_zero]; positivity
  · set δ : ℝ := hamEigs C s i - groundEnergy C s
    have hδ_low : Δ ≤ δ := hgap i hi
    have hδ_high : δ ≤ 2 * (‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerHamiltonian n)‖ +
        ‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (costHamiltonian C)‖) :=
      hamEigs_sub_groundEnergy_le C hs0 hs1 i
    have hθ0 : 0 ≤ τ * δ := by nlinarith
    have hθpi : τ * δ ≤ Real.pi := by nlinarith
    have hlow : 2 / Real.pi * (τ * Δ) ≤ ‖Complex.exp (Complex.I * ((τ * δ : ℝ) : ℂ)) - 1‖ :=
      le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ_low hτ.le) (by positivity))
        (two_div_pi_mul_le_norm_exp_I_sub_one hθ0 hθpi)
    have harg : Complex.I * (τ : ℂ) * (δ : ℂ) = Complex.I * ((τ * δ : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, norm_inv]
    have hpos : 0 < 2 / Real.pi * (τ * Δ) := by positivity
    calc
      ‖Complex.exp (Complex.I * ((τ * δ : ℝ) : ℂ)) - 1‖⁻¹
        ≤ (2 / Real.pi * (τ * Δ))⁻¹ := inv_anti₀ hpos hlow
      _ = Real.pi / (2 * τ * Δ) := by field_simp

private theorem discResolvent_mul_phase_sub_one {n : ℕ} (C : (Fin n → Bool) → ℝ) {s τ Δ : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hτ : 0 < τ) (hΔ : 0 < Δ)
    (hgap : ∀ i : Fin (2 ^ n), i ≠ groundIdx n → Δ ≤ hamEigs C s i - groundEnergy C s)
    (hsmall : τ * (2 * (‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerHamiltonian n)‖ +
      ‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (costHamiltonian C)‖) + 1) ≤ Real.pi) :
    discResolvent C s τ *
        (NormedSpace.exp ((Complex.I * (τ : ℂ)) •
          (interpHam C s - (groundEnergy C s : ℂ) • 1)) - 1) =
      excitedProj C s := by
  have hexp_eq :
      NormedSpace.exp ((Complex.I * (τ : ℂ)) •
        (interpHam C s - (groundEnergy C s : ℂ) • 1)) =
      diagOp (hamBasis C s)
        (fun i => Complex.exp (Complex.I * (τ : ℂ) *
          ((hamEigs C s i - groundEnergy C s : ℝ) : ℂ))) := by
    rw [interpHam_eq_diagOp, ← diagOp_one (hamBasis C s), diagOp_smul, diagOp_sub, diagOp_smul,
      exp_diagOp]
    congr 1; funext i; congr 1; push_cast; ring
  rw [hexp_eq, ← diagOp_one (hamBasis C s), diagOp_sub, discResolvent, diagOp_mul, excitedProj]
  congr 1; funext i
  split_ifs with hi
  · simp
  · set δ : ℝ := hamEigs C s i - groundEnergy C s
    have hδ_low : Δ ≤ δ := hgap i hi
    have hδ_high : δ ≤ 2 * (‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerHamiltonian n)‖ +
        ‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (costHamiltonian C)‖) :=
      hamEigs_sub_groundEnergy_le C hs0 hs1 i
    have hlow := two_div_pi_mul_le_norm_exp_I_sub_one (by nlinarith : 0 ≤ τ * δ)
      (by nlinarith : τ * δ ≤ Real.pi)
    have harg : Complex.I * (τ : ℂ) * (δ : ℂ) = Complex.I * ((τ * δ : ℝ) : ℂ) := by
      push_cast; ring
    have hne : Complex.exp (Complex.I * (τ : ℂ) * (δ : ℂ)) - 1 ≠ 0 := by
      rw [harg]
      refine norm_pos_iff.mp (lt_of_lt_of_le ?_ hlow)
      have : 0 < τ * δ := mul_pos hτ (lt_of_lt_of_le hΔ hδ_low)
      positivity
    exact inv_mul_cancel₀ hne

private theorem phase_sub_one_mul_discResolvent {n : ℕ} (C : (Fin n → Bool) → ℝ) {s τ Δ : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hτ : 0 < τ) (hΔ : 0 < Δ)
    (hgap : ∀ i : Fin (2 ^ n), i ≠ groundIdx n → Δ ≤ hamEigs C s i - groundEnergy C s)
    (hsmall : τ * (2 * (‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerHamiltonian n)‖ +
      ‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (costHamiltonian C)‖) + 1) ≤ Real.pi) :
    (NormedSpace.exp ((Complex.I * (τ : ℂ)) •
        (interpHam C s - (groundEnergy C s : ℂ) • 1)) - 1) * discResolvent C s τ =
      excitedProj C s := by
  have hexp_eq :
      NormedSpace.exp ((Complex.I * (τ : ℂ)) •
        (interpHam C s - (groundEnergy C s : ℂ) • 1)) =
      diagOp (hamBasis C s)
        (fun i => Complex.exp (Complex.I * (τ : ℂ) *
          ((hamEigs C s i - groundEnergy C s : ℝ) : ℂ))) := by
    rw [interpHam_eq_diagOp, ← diagOp_one (hamBasis C s), diagOp_smul, diagOp_sub, diagOp_smul,
      exp_diagOp]
    congr 1; funext i; congr 1; push_cast; ring
  have hcomm :
      (NormedSpace.exp ((Complex.I * (τ : ℂ)) •
        (interpHam C s - (groundEnergy C s : ℂ) • 1)) - 1) * discResolvent C s τ =
      discResolvent C s τ *
        (NormedSpace.exp ((Complex.I * (τ : ℂ)) •
          (interpHam C s - (groundEnergy C s : ℂ) • 1)) - 1) := by
    rw [hexp_eq, ← diagOp_one (hamBasis C s), diagOp_sub, discResolvent, diagOp_mul, diagOp_mul]
    congr 1; funext i; ring
  rw [hcomm]
  exact discResolvent_mul_phase_sub_one C hs0 hs1 hτ hΔ hgap hsmall

private theorem commutator_solve_left {n : ℕ} (C : (Fin n → Bool) → ℝ) {s τ Δ : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hτ : 0 < τ) (hΔ : 0 < Δ)
    (hgap : ∀ i : Fin (2 ^ n), i ≠ groundIdx n → Δ ≤ hamEigs C s i - groundEnergy C s)
    (hsmall : τ * (2 * (‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerHamiltonian n)‖ +
      ‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (costHamiltonian C)‖) + 1) ≤ Real.pi)
    (A : EuclideanSpace ℂ (Fin n → Bool) →L[ℂ] EuclideanSpace ℂ (Fin n → Bool)) :
    (stepUnitary C s τ).adjoint * (discResolvent C s τ * A * groundProj C s) *
        stepUnitary C s τ - discResolvent C s τ * A * groundProj C s =
      excitedProj C s * A * groundProj C s := by
  have hP_W : groundProj C s * stepUnitary C s τ =
      Complex.exp (-Complex.I * (τ : ℂ) * (groundEnergy C s : ℂ)) • groundProj C s := by
    rw [groundProj, stepUnitary_eq_diagOp, diagOp_mul, diagOp_smul]
    congr 1; funext i
    split_ifs with hi
    · subst hi; simp [groundEnergy_eq_hamEigs]
    · simp
  have hW_R :
      Complex.exp (-Complex.I * (τ : ℂ) * (groundEnergy C s : ℂ)) •
          ((stepUnitary C s τ).adjoint * discResolvent C s τ) - discResolvent C s τ =
        excitedProj C s := by
    have hphase :
        NormedSpace.exp ((Complex.I * (τ : ℂ)) •
          (interpHam C s - (groundEnergy C s : ℂ) • 1)) =
        Complex.exp (-Complex.I * (τ : ℂ) * (groundEnergy C s : ℂ)) •
          (stepUnitary C s τ).adjoint := by
      rw [interpHam_eq_diagOp, ← diagOp_one (hamBasis C s), diagOp_smul, diagOp_sub, diagOp_smul,
        exp_diagOp, stepUnitary_adjoint_eq_diagOp, diagOp_smul]
      congr 1; funext i
      rw [← Complex.exp_add]
      congr 1; ring
    have hmul := phase_sub_one_mul_discResolvent C hs0 hs1 hτ hΔ hgap hsmall
    rw [hphase, sub_mul, one_mul, smul_mul_assoc] at hmul
    exact hmul
  calc
    (stepUnitary C s τ).adjoint * (discResolvent C s τ * A * groundProj C s) *
        stepUnitary C s τ - discResolvent C s τ * A * groundProj C s
      = ((stepUnitary C s τ).adjoint * discResolvent C s τ) * A *
          (groundProj C s * stepUnitary C s τ) - discResolvent C s τ * A * groundProj C s := by
        simp only [mul_assoc]
    _ = (Complex.exp (-Complex.I * (τ : ℂ) * (groundEnergy C s : ℂ)) •
          ((stepUnitary C s τ).adjoint * discResolvent C s τ) - discResolvent C s τ) * A *
          groundProj C s := by
        rw [hP_W, mul_smul_comm, sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc]
    _ = excitedProj C s * A * groundProj C s := by rw [hW_R]

/-- Exact symmetric discrete commutator inversion for self-adjoint operators `A`. -/
theorem commutator_solve_symm {n : ℕ} (C : (Fin n → Bool) → ℝ) {s τ Δ : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hτ : 0 < τ) (hΔ : 0 < Δ)
    (hgap : ∀ i : Fin (2 ^ n), i ≠ groundIdx n → Δ ≤ hamEigs C s i - groundEnergy C s)
    (hsmall : τ * (2 * (‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerHamiltonian n)‖ +
      ‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (costHamiltonian C)‖) + 1) ≤ Real.pi)
    {A : EuclideanSpace ℂ (Fin n → Bool) →L[ℂ] EuclideanSpace ℂ (Fin n → Bool)}
    (hA : A.adjoint = A) :
    let X := discResolvent C s τ * A * groundProj C s +
      groundProj C s * A * (discResolvent C s τ).adjoint
    (stepUnitary C s τ).adjoint * X * stepUnitary C s τ - X =
      excitedProj C s * A * groundProj C s + groundProj C s * A * excitedProj C s := by
  intro X
  have hL := commutator_solve_left C hs0 hs1 hτ hΔ hgap hsmall A
  have hR := congrArg ContinuousLinearMap.adjoint hL
  simp only [map_sub, clm_adjoint_mul, ContinuousLinearMap.adjoint_adjoint,
    groundProj_adjoint, excitedProj_adjoint, hA, mul_assoc] at hR
  have hX :
      (stepUnitary C s τ).adjoint * X * stepUnitary C s τ - X =
        ((stepUnitary C s τ).adjoint * (discResolvent C s τ * A * groundProj C s) *
            stepUnitary C s τ - discResolvent C s τ * A * groundProj C s) +
          ((stepUnitary C s τ).adjoint * (groundProj C s * A * (discResolvent C s τ).adjoint) *
            stepUnitary C s τ - groundProj C s * A * (discResolvent C s τ).adjoint) := by
    simp only [X, mul_add, add_mul]; abel
  rw [hX, hL]
  have hR' :
      (stepUnitary C s τ).adjoint * (groundProj C s * A * (discResolvent C s τ).adjoint) *
          stepUnitary C s τ - groundProj C s * A * (discResolvent C s τ).adjoint =
        groundProj C s * A * excitedProj C s := by
    simpa only [mul_assoc] using hR
  rw [hR']

/-! ### Projector and resolvent perturbation bounds -/

private theorem excitedProj_mul_groundProj_eq {n : ℕ} (C : (Fin n → Bool) → ℝ) {s₁ s₂ Δ : ℝ}
    (hΔ : 0 < Δ)
    (hgap₂ : ∀ i : Fin (2 ^ n), i ≠ groundIdx n → Δ ≤ hamEigs C s₂ i - groundEnergy C s₂) :
    excitedProj C s₂ * groundProj C s₁ =
      ((s₂ - s₁ : ℝ) : ℂ) • (redResolvent C s₂ * diffHam C * groundProj C s₁) +
        ((groundEnergy C s₁ - groundEnergy C s₂ : ℝ) : ℂ) •
          (redResolvent C s₂ * (excitedProj C s₂ * groundProj C s₁)) := by
  have h1 := redResolvent_mul_ham_sub C s₂ hΔ hgap₂
  have hsplit : interpHam C s₂ - (groundEnergy C s₂ : ℂ) • 1 =
      interpHam C s₁ + ((s₂ - s₁ : ℝ) : ℂ) • diffHam C - (groundEnergy C s₂ : ℂ) • 1 := by
    rw [eq_add_of_sub_eq' (interpHam_sub C s₁ s₂)]
  calc
    excitedProj C s₂ * groundProj C s₁
      = redResolvent C s₂ * (interpHam C s₂ - (groundEnergy C s₂ : ℂ) • 1) * groundProj C s₁ := by
        rw [h1]
    _ = redResolvent C s₂ * (interpHam C s₁ * groundProj C s₁) +
          redResolvent C s₂ * (((s₂ - s₁ : ℝ) : ℂ) • diffHam C) * groundProj C s₁ -
          redResolvent C s₂ * ((groundEnergy C s₂ : ℂ) • 1) * groundProj C s₁ := by
        rw [hsplit]; noncomm_ring
    _ = ((s₂ - s₁ : ℝ) : ℂ) • (redResolvent C s₂ * diffHam C * groundProj C s₁) +
          ((groundEnergy C s₁ - groundEnergy C s₂ : ℝ) : ℂ) •
            (redResolvent C s₂ * groundProj C s₁) := by
        rw [interpHam_mul_groundProj]
        have hsm1 : redResolvent C s₂ * (((s₂ - s₁ : ℝ) : ℂ) • diffHam C) * groundProj C s₁ =
            ((s₂ - s₁ : ℝ) : ℂ) • (redResolvent C s₂ * diffHam C * groundProj C s₁) := by
          rw [mul_smul_comm, smul_mul_assoc]
        have hsm2 : redResolvent C s₂ * ((groundEnergy C s₁ : ℂ) • groundProj C s₁) =
            (groundEnergy C s₁ : ℂ) • (redResolvent C s₂ * groundProj C s₁) :=
          mul_smul_comm _ _ _
        have hsm3 : redResolvent C s₂ * ((groundEnergy C s₂ : ℂ) • 1) * groundProj C s₁ =
            (groundEnergy C s₂ : ℂ) • (redResolvent C s₂ * groundProj C s₁) := by
          rw [mul_smul_comm, smul_mul_assoc, mul_one]
        rw [hsm1, hsm2, hsm3, Complex.ofReal_sub (groundEnergy C s₁), sub_smul]
        abel
    _ = ((s₂ - s₁ : ℝ) : ℂ) • (redResolvent C s₂ * diffHam C * groundProj C s₁) +
          ((groundEnergy C s₁ - groundEnergy C s₂ : ℝ) : ℂ) •
            (redResolvent C s₂ * (excitedProj C s₂ * groundProj C s₁)) := by
        rw [← mul_assoc, redResolvent_mul_excitedProj]

private theorem norm_excitedProj_mul_groundProj_le {n : ℕ} (C : (Fin n → Bool) → ℝ)
    {s₁ s₂ Δ : ℝ} (hΔ : 0 < Δ)
    (hgap₂ : ∀ i : Fin (2 ^ n), i ≠ groundIdx n → Δ ≤ hamEigs C s₂ i - groundEnergy C s₂) :
    ‖excitedProj C s₂ * groundProj C s₁‖ ≤ 2 * ‖diffHam C‖ / Δ * |s₂ - s₁| := by
  rw [excitedProj_mul_groundProj_eq C hΔ hgap₂]
  have hR := norm_redResolvent_le C s₂ hΔ hgap₂
  have hP := norm_groundProj_le C s₁
  have hQ := norm_excitedProj_le C s₂
  have hlam : |groundEnergy C s₁ - groundEnergy C s₂| ≤ ‖diffHam C‖ * |s₂ - s₁| := by
    rw [abs_sub_comm]; exact abs_groundEnergy_sub_le C s₁ s₂
  have hQP : ‖excitedProj C s₂ * groundProj C s₁‖ ≤ 1 :=
    (norm_mul_le _ _).trans
      (by nlinarith [norm_nonneg (excitedProj C s₂), norm_nonneg (groundProj C s₁)])
  have ht1 : ‖((s₂ - s₁ : ℝ) : ℂ) • (redResolvent C s₂ * diffHam C * groundProj C s₁)‖ ≤
      ‖diffHam C‖ / Δ * |s₂ - s₁| := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv]
    have hmul : ‖redResolvent C s₂ * diffHam C * groundProj C s₁‖ ≤ Δ⁻¹ * ‖diffHam C‖ := by
      calc
        ‖redResolvent C s₂ * diffHam C * groundProj C s₁‖
          ≤ ‖redResolvent C s₂ * diffHam C‖ * ‖groundProj C s₁‖ := norm_mul_le _ _
        _ ≤ (‖redResolvent C s₂‖ * ‖diffHam C‖) * 1 :=
            mul_le_mul (norm_mul_le _ _) hP (norm_nonneg _) (by positivity)
        _ ≤ Δ⁻¹ * ‖diffHam C‖ := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_right hR (norm_nonneg _)
    calc
      |s₂ - s₁| * ‖redResolvent C s₂ * diffHam C * groundProj C s₁‖
        ≤ |s₂ - s₁| * (Δ⁻¹ * ‖diffHam C‖) := mul_le_mul_of_nonneg_left hmul (abs_nonneg _)
      _ = ‖diffHam C‖ * Δ⁻¹ * |s₂ - s₁| := by ring
  have ht2 :
      ‖((groundEnergy C s₁ - groundEnergy C s₂ : ℝ) : ℂ) •
          (redResolvent C s₂ * (excitedProj C s₂ * groundProj C s₁))‖ ≤
        ‖diffHam C‖ / Δ * |s₂ - s₁| := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv]
    have hmul : ‖redResolvent C s₂ * (excitedProj C s₂ * groundProj C s₁)‖ ≤ Δ⁻¹ := by
      calc
        ‖redResolvent C s₂ * (excitedProj C s₂ * groundProj C s₁)‖
          ≤ ‖redResolvent C s₂‖ * ‖excitedProj C s₂ * groundProj C s₁‖ := norm_mul_le _ _
        _ ≤ Δ⁻¹ * 1 := mul_le_mul hR hQP (norm_nonneg _) (by positivity)
        _ = Δ⁻¹ := mul_one _
    calc
      |groundEnergy C s₁ - groundEnergy C s₂| *
          ‖redResolvent C s₂ * (excitedProj C s₂ * groundProj C s₁)‖
        ≤ (‖diffHam C‖ * |s₂ - s₁|) * Δ⁻¹ :=
          mul_le_mul hlam hmul (norm_nonneg _) (by positivity)
      _ = ‖diffHam C‖ * Δ⁻¹ * |s₂ - s₁| := by ring
  calc
    ‖((s₂ - s₁ : ℝ) : ℂ) • (redResolvent C s₂ * diffHam C * groundProj C s₁) +
        ((groundEnergy C s₁ - groundEnergy C s₂ : ℝ) : ℂ) •
          (redResolvent C s₂ * (excitedProj C s₂ * groundProj C s₁))‖
      ≤ ‖((s₂ - s₁ : ℝ) : ℂ) • (redResolvent C s₂ * diffHam C * groundProj C s₁)‖ +
        ‖((groundEnergy C s₁ - groundEnergy C s₂ : ℝ) : ℂ) •
          (redResolvent C s₂ * (excitedProj C s₂ * groundProj C s₁))‖ := norm_add_le _ _
    _ ≤ ‖diffHam C‖ / Δ * |s₂ - s₁| + ‖diffHam C‖ / Δ * |s₂ - s₁| := add_le_add ht1 ht2
    _ = 2 * ‖diffHam C‖ / Δ * |s₂ - s₁| := by ring

private theorem norm_groundProj_mul_excitedProj_le {n : ℕ} (C : (Fin n → Bool) → ℝ)
    {s₁ s₂ Δ : ℝ} (hΔ : 0 < Δ)
    (hgap₁ : ∀ i : Fin (2 ^ n), i ≠ groundIdx n → Δ ≤ hamEigs C s₁ i - groundEnergy C s₁) :
    ‖groundProj C s₂ * excitedProj C s₁‖ ≤ 2 * ‖diffHam C‖ / Δ * |s₂ - s₁| := by
  have hadj :
      (excitedProj C s₁ * groundProj C s₂).adjoint = groundProj C s₂ * excitedProj C s₁ := by
    rw [clm_adjoint_mul, groundProj_adjoint, excitedProj_adjoint]
  rw [← hadj, ContinuousLinearMap.adjoint.norm_map, abs_sub_comm]
  exact norm_excitedProj_mul_groundProj_le C hΔ hgap₁

private theorem groundProj_sub_eq {n : ℕ} (C : (Fin n → Bool) → ℝ) (s₁ s₂ : ℝ) :
    groundProj C s₂ - groundProj C s₁ =
      groundProj C s₂ * excitedProj C s₁ - excitedProj C s₂ * groundProj C s₁ := by
  have h1 : excitedProj C s₁ = 1 - groundProj C s₁ :=
    eq_sub_of_add_eq' (groundProj_add_excitedProj C s₁)
  have h2 : excitedProj C s₂ = 1 - groundProj C s₂ :=
    eq_sub_of_add_eq' (groundProj_add_excitedProj C s₂)
  rw [h1, h2]
  noncomm_ring

/-- Lipschitz bound on the ground-state projector `groundProj C`. -/
theorem norm_groundProj_sub_le {n : ℕ} (C : (Fin n → Bool) → ℝ) {s₁ s₂ Δ : ℝ}
    (hΔ : 0 < Δ)
    (hgap₁ : ∀ i : Fin (2 ^ n), i ≠ groundIdx n → Δ ≤ hamEigs C s₁ i - groundEnergy C s₁)
    (hgap₂ : ∀ i : Fin (2 ^ n), i ≠ groundIdx n → Δ ≤ hamEigs C s₂ i - groundEnergy C s₂) :
    ‖groundProj C s₂ - groundProj C s₁‖ ≤ 4 * ‖diffHam C‖ / Δ * |s₂ - s₁| := by
  rw [groundProj_sub_eq]
  calc
    ‖groundProj C s₂ * excitedProj C s₁ - excitedProj C s₂ * groundProj C s₁‖
      ≤ ‖groundProj C s₂ * excitedProj C s₁‖ + ‖excitedProj C s₂ * groundProj C s₁‖ :=
        norm_sub_le _ _
    _ ≤ 2 * ‖diffHam C‖ / Δ * |s₂ - s₁| + 2 * ‖diffHam C‖ / Δ * |s₂ - s₁| :=
        add_le_add (norm_groundProj_mul_excitedProj_le C hΔ hgap₁)
          (norm_excitedProj_mul_groundProj_le C hΔ hgap₂)
    _ = 4 * ‖diffHam C‖ / Δ * |s₂ - s₁| := by ring

private theorem norm_ham_sub_energy_diff_le {n : ℕ} (C : (Fin n → Bool) → ℝ) (s₁ s₂ : ℝ) :
    ‖((s₁ - s₂ : ℝ) : ℂ) • diffHam C +
        ((groundEnergy C s₂ - groundEnergy C s₁ : ℝ) : ℂ) •
          (1 : EuclideanSpace ℂ (Fin n → Bool) →L[ℂ] EuclideanSpace ℂ (Fin n → Bool))‖ ≤
      2 * ‖diffHam C‖ * |s₂ - s₁| := by
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖((s₁ - s₂ : ℝ) : ℂ) • diffHam C‖ ≤ ‖diffHam C‖ * |s₂ - s₁| := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, mul_comm]
  have h2 : ‖((groundEnergy C s₂ - groundEnergy C s₁ : ℝ) : ℂ) •
      (1 : EuclideanSpace ℂ (Fin n → Bool) →L[ℂ] EuclideanSpace ℂ (Fin n → Bool))‖ ≤
      ‖diffHam C‖ * |s₂ - s₁| := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc
      |groundEnergy C s₂ - groundEnergy C s₁| *
          ‖(1 : EuclideanSpace ℂ (Fin n → Bool) →L[ℂ] EuclideanSpace ℂ (Fin n → Bool))‖
        ≤ |groundEnergy C s₂ - groundEnergy C s₁| * 1 :=
          mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)
      _ ≤ ‖diffHam C‖ * |s₂ - s₁| := by rw [mul_one]; exact abs_groundEnergy_sub_le C s₁ s₂
  linarith

private theorem ham_sub_energy_sub {n : ℕ} (C : (Fin n → Bool) → ℝ) (s₁ s₂ : ℝ) :
    (interpHam C s₁ - (groundEnergy C s₁ : ℂ) • 1) -
        (interpHam C s₂ - (groundEnergy C s₂ : ℂ) • 1) =
      ((s₁ - s₂ : ℝ) : ℂ) • diffHam C +
        ((groundEnergy C s₂ - groundEnergy C s₁ : ℝ) : ℂ) • 1 := by
  have h := interpHam_sub C s₂ s₁
  have h2 : (interpHam C s₁ - (groundEnergy C s₁ : ℂ) • 1) -
      (interpHam C s₂ - (groundEnergy C s₂ : ℂ) • 1) =
      (interpHam C s₁ - interpHam C s₂) +
        ((groundEnergy C s₂ : ℂ) - (groundEnergy C s₁ : ℂ)) • 1 := by
    rw [sub_smul]; abel
  rw [h2, h, ← Complex.ofReal_sub]

private theorem norm_redResolvent_sub_le {n : ℕ} (C : (Fin n → Bool) → ℝ) {s₁ s₂ Δ : ℝ}
    (hΔ : 0 < Δ)
    (hgap₁ : ∀ i : Fin (2 ^ n), i ≠ groundIdx n → Δ ≤ hamEigs C s₁ i - groundEnergy C s₁)
    (hgap₂ : ∀ i : Fin (2 ^ n), i ≠ groundIdx n → Δ ≤ hamEigs C s₂ i - groundEnergy C s₂) :
    ‖redResolvent C s₂ - redResolvent C s₁‖ ≤ 6 * ‖diffHam C‖ / Δ ^ 2 * |s₂ - s₁| := by
  have hident :
      redResolvent C s₂ - redResolvent C s₁ =
        (groundProj C s₁ * excitedProj C s₂) * redResolvent C s₂ -
          redResolvent C s₁ * (excitedProj C s₁ * groundProj C s₂) +
          redResolvent C s₁ *
            (((s₁ - s₂ : ℝ) : ℂ) • diffHam C +
              ((groundEnergy C s₂ - groundEnergy C s₁ : ℝ) : ℂ) • 1) *
            redResolvent C s₂ := by
    have hP1 : groundProj C s₁ = 1 - excitedProj C s₁ :=
      eq_sub_of_add_eq (groundProj_add_excitedProj C s₁)
    have hP2 : groundProj C s₂ = 1 - excitedProj C s₂ :=
      eq_sub_of_add_eq (groundProj_add_excitedProj C s₂)
    have hR1 := redResolvent_mul_ham_sub C s₁ hΔ hgap₁
    have hR2 := ham_sub_mul_redResolvent C s₂ hΔ hgap₂
    calc
      redResolvent C s₂ - redResolvent C s₁
        = (1 - excitedProj C s₁) * redResolvent C s₂ -
            redResolvent C s₁ * (1 - excitedProj C s₂) +
            (excitedProj C s₁ * redResolvent C s₂ - redResolvent C s₁ * excitedProj C s₂) := by
          noncomm_ring
      _ = groundProj C s₁ * (excitedProj C s₂ * redResolvent C s₂) -
            (redResolvent C s₁ * excitedProj C s₁) * groundProj C s₂ +
            (redResolvent C s₁ * (interpHam C s₁ - (groundEnergy C s₁ : ℂ) • 1) *
                redResolvent C s₂ -
              redResolvent C s₁ * (interpHam C s₂ - (groundEnergy C s₂ : ℂ) • 1) *
                redResolvent C s₂) := by
          rw [← hP1, ← hP2, excitedProj_mul_redResolvent, redResolvent_mul_excitedProj, hR1,
            mul_assoc, hR2]
      _ = (groundProj C s₁ * excitedProj C s₂) * redResolvent C s₂ -
            redResolvent C s₁ * (excitedProj C s₁ * groundProj C s₂) +
            redResolvent C s₁ *
              (((s₁ - s₂ : ℝ) : ℂ) • diffHam C +
                ((groundEnergy C s₂ - groundEnergy C s₁ : ℝ) : ℂ) • 1) *
              redResolvent C s₂ := by
          rw [← ham_sub_energy_sub C s₁ s₂]; noncomm_ring
  rw [hident]
  have hR1 := norm_redResolvent_le C s₁ hΔ hgap₁
  have hR2 := norm_redResolvent_le C s₂ hΔ hgap₂
  have hPQ : ‖groundProj C s₁ * excitedProj C s₂‖ ≤ 2 * ‖diffHam C‖ / Δ * |s₂ - s₁| := by
    rw [abs_sub_comm]; exact norm_groundProj_mul_excitedProj_le C hΔ hgap₂
  have hQP : ‖excitedProj C s₁ * groundProj C s₂‖ ≤ 2 * ‖diffHam C‖ / Δ * |s₂ - s₁| := by
    rw [abs_sub_comm]; exact norm_excitedProj_mul_groundProj_le C hΔ hgap₁
  have hmid := norm_ham_sub_energy_diff_le C s₁ s₂
  have ht1 : ‖(groundProj C s₁ * excitedProj C s₂) * redResolvent C s₂‖ ≤
      2 * ‖diffHam C‖ / Δ ^ 2 * |s₂ - s₁| := by
    calc
      ‖(groundProj C s₁ * excitedProj C s₂) * redResolvent C s₂‖
        ≤ ‖groundProj C s₁ * excitedProj C s₂‖ * ‖redResolvent C s₂‖ := norm_mul_le _ _
      _ ≤ (2 * ‖diffHam C‖ / Δ * |s₂ - s₁|) * Δ⁻¹ :=
          mul_le_mul hPQ hR2 (norm_nonneg _) (by positivity)
      _ = 2 * ‖diffHam C‖ / Δ ^ 2 * |s₂ - s₁| := by field_simp
  have ht2 : ‖redResolvent C s₁ * (excitedProj C s₁ * groundProj C s₂)‖ ≤
      2 * ‖diffHam C‖ / Δ ^ 2 * |s₂ - s₁| := by
    calc
      ‖redResolvent C s₁ * (excitedProj C s₁ * groundProj C s₂)‖
        ≤ ‖redResolvent C s₁‖ * ‖excitedProj C s₁ * groundProj C s₂‖ := norm_mul_le _ _
      _ ≤ Δ⁻¹ * (2 * ‖diffHam C‖ / Δ * |s₂ - s₁|) :=
          mul_le_mul hR1 hQP (norm_nonneg _) (by positivity)
      _ = 2 * ‖diffHam C‖ / Δ ^ 2 * |s₂ - s₁| := by field_simp
  have ht3 :
      ‖redResolvent C s₁ *
          (((s₁ - s₂ : ℝ) : ℂ) • diffHam C +
            ((groundEnergy C s₂ - groundEnergy C s₁ : ℝ) : ℂ) • 1) *
          redResolvent C s₂‖ ≤ 2 * ‖diffHam C‖ / Δ ^ 2 * |s₂ - s₁| := by
    calc
      ‖redResolvent C s₁ * _ * redResolvent C s₂‖
        ≤ ‖redResolvent C s₁‖ * ‖((s₁ - s₂ : ℝ) : ℂ) • diffHam C +
            ((groundEnergy C s₂ - groundEnergy C s₁ : ℝ) : ℂ) • 1‖ * ‖redResolvent C s₂‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ Δ⁻¹ * (2 * ‖diffHam C‖ * |s₂ - s₁|) * Δ⁻¹ :=
          mul_le_mul (mul_le_mul hR1 hmid (norm_nonneg _) (by positivity)) hR2 (norm_nonneg _)
            (by positivity)
      _ = 2 * ‖diffHam C‖ / Δ ^ 2 * |s₂ - s₁| := by field_simp
  calc
    ‖(groundProj C s₁ * excitedProj C s₂) * redResolvent C s₂ -
        redResolvent C s₁ * (excitedProj C s₁ * groundProj C s₂) +
        redResolvent C s₁ *
          (((s₁ - s₂ : ℝ) : ℂ) • diffHam C +
            ((groundEnergy C s₂ - groundEnergy C s₁ : ℝ) : ℂ) • 1) *
          redResolvent C s₂‖
      ≤ ‖(groundProj C s₁ * excitedProj C s₂) * redResolvent C s₂ -
          redResolvent C s₁ * (excitedProj C s₁ * groundProj C s₂)‖ +
        ‖redResolvent C s₁ *
          (((s₁ - s₂ : ℝ) : ℂ) • diffHam C +
            ((groundEnergy C s₂ - groundEnergy C s₁ : ℝ) : ℂ) • 1) *
          redResolvent C s₂‖ := norm_add_le _ _
    _ ≤ (‖(groundProj C s₁ * excitedProj C s₂) * redResolvent C s₂‖ +
          ‖redResolvent C s₁ * (excitedProj C s₁ * groundProj C s₂)‖) +
        ‖redResolvent C s₁ *
          (((s₁ - s₂ : ℝ) : ℂ) • diffHam C +
            ((groundEnergy C s₂ - groundEnergy C s₁ : ℝ) : ℂ) • 1) *
          redResolvent C s₂‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ 2 * ‖diffHam C‖ / Δ ^ 2 * |s₂ - s₁| + 2 * ‖diffHam C‖ / Δ ^ 2 * |s₂ - s₁| +
        2 * ‖diffHam C‖ / Δ ^ 2 * |s₂ - s₁| := by linarith
    _ = 6 * ‖diffHam C‖ / Δ ^ 2 * |s₂ - s₁| := by ring

/-- First-order formal derivative `P'(s) = -(R(s) H' P(s) + P(s) H' R(s))` of `groundProj C`. -/
noncomputable def groundProjDeriv {n : ℕ} (C : (Fin n → Bool) → ℝ) (s : ℝ) :
    EuclideanSpace ℂ (Fin n → Bool) →L[ℂ] EuclideanSpace ℂ (Fin n → Bool) :=
  -(redResolvent C s * diffHam C * groundProj C s + groundProj C s * diffHam C * redResolvent C s)

/-- Second-order Taylor remainder bound for `groundProj C` with derivative `groundProjDeriv C`. -/
theorem norm_groundProj_taylor_le {n : ℕ} (C : (Fin n → Bool) → ℝ) {s₁ s₂ Δ : ℝ}
    (hΔ : 0 < Δ)
    (hgap₁ : ∀ i : Fin (2 ^ n), i ≠ groundIdx n → Δ ≤ hamEigs C s₁ i - groundEnergy C s₁)
    (hgap₂ : ∀ i : Fin (2 ^ n), i ≠ groundIdx n → Δ ≤ hamEigs C s₂ i - groundEnergy C s₂) :
    ‖(groundProj C s₂ - groundProj C s₁) - ((s₂ - s₁ : ℝ) : ℂ) • groundProjDeriv C s₁‖ ≤
      14 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * (s₂ - s₁) ^ 2 := by
  have hQP := excitedProj_mul_groundProj_eq C (s₁ := s₁) (s₂ := s₂) hΔ hgap₂
  have hPQ : groundProj C s₂ * excitedProj C s₁ =
      ((s₁ - s₂ : ℝ) : ℂ) • (groundProj C s₂ * diffHam C * redResolvent C s₁) +
        ((groundEnergy C s₂ - groundEnergy C s₁ : ℝ) : ℂ) •
          ((groundProj C s₂ * excitedProj C s₁) * redResolvent C s₁) := by
    have h := congrArg ContinuousLinearMap.adjoint
      (excitedProj_mul_groundProj_eq C (s₁ := s₂) (s₂ := s₁) hΔ hgap₁)
    simp only [map_add, clm_adjoint_smul, clm_adjoint_mul, excitedProj_adjoint,
      groundProj_adjoint, redResolvent_adjoint, diffHam_adjoint, Complex.conj_ofReal,
      mul_assoc] at h
    simpa only [mul_assoc] using h
  have hident :
      (groundProj C s₂ - groundProj C s₁) - ((s₂ - s₁ : ℝ) : ℂ) • groundProjDeriv C s₁ =
        -(((s₂ - s₁ : ℝ) : ℂ) •
            ((groundProj C s₂ - groundProj C s₁) * diffHam C * redResolvent C s₁)) +
        ((groundEnergy C s₂ - groundEnergy C s₁ : ℝ) : ℂ) •
          ((groundProj C s₂ * excitedProj C s₁) * redResolvent C s₁) -
        ((s₂ - s₁ : ℝ) : ℂ) •
          ((redResolvent C s₂ - redResolvent C s₁) * diffHam C * groundProj C s₁) -
        ((groundEnergy C s₁ - groundEnergy C s₂ : ℝ) : ℂ) •
          (redResolvent C s₂ * (excitedProj C s₂ * groundProj C s₁)) := by
    conv_lhs => rw [groundProj_sub_eq, groundProjDeriv, hPQ, hQP]
    have hneg_s : ((s₁ - s₂ : ℝ) : ℂ) = -((s₂ - s₁ : ℝ) : ℂ) := by push_cast; ring
    rw [hneg_s, neg_smul, smul_neg, sub_neg_eq_add, smul_add, sub_mul, sub_mul, sub_mul, sub_mul,
      smul_sub, smul_sub]
    abel
  rw [hident]
  have hR1 := norm_redResolvent_le C s₁ hΔ hgap₁
  have hR2 := norm_redResolvent_le C s₂ hΔ hgap₂
  have hP1 := norm_groundProj_le C s₁
  have hdP := norm_groundProj_sub_le C hΔ hgap₁ hgap₂
  have hdR := norm_redResolvent_sub_le C hΔ hgap₁ hgap₂
  have hPQn := norm_groundProj_mul_excitedProj_le C (s₂ := s₂) hΔ hgap₁
  have hQPn := norm_excitedProj_mul_groundProj_le C (s₁ := s₁) hΔ hgap₂
  have hlam := abs_groundEnergy_sub_le C s₁ s₂
  have hlam' : |groundEnergy C s₁ - groundEnergy C s₂| ≤ ‖diffHam C‖ * |s₂ - s₁| := by
    rw [abs_sub_comm]; exact hlam
  have hsq : |s₂ - s₁| * |s₂ - s₁| = (s₂ - s₁) ^ 2 := by rw [← sq, sq_abs]
  have ht1 :
      ‖-(((s₂ - s₁ : ℝ) : ℂ) • ((groundProj C s₂ - groundProj C s₁) * diffHam C *
          redResolvent C s₁))‖ ≤ 4 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * (s₂ - s₁) ^ 2 := by
    rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc
      |s₂ - s₁| * ‖(groundProj C s₂ - groundProj C s₁) * diffHam C * redResolvent C s₁‖
        ≤ |s₂ - s₁| * (‖groundProj C s₂ - groundProj C s₁‖ * ‖diffHam C‖ * ‖redResolvent C s₁‖) :=
          mul_le_mul_of_nonneg_left
            ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
            (abs_nonneg _)
      _ ≤ |s₂ - s₁| * ((4 * ‖diffHam C‖ / Δ * |s₂ - s₁|) * ‖diffHam C‖ * Δ⁻¹) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul_of_nonneg_right hdP (norm_nonneg _)) hR1 (norm_nonneg _)
              (by positivity))
            (abs_nonneg _)
      _ = 4 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * (|s₂ - s₁| * |s₂ - s₁|) := by field_simp
      _ = 4 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * (s₂ - s₁) ^ 2 := by rw [hsq]
  have ht2 :
      ‖((groundEnergy C s₂ - groundEnergy C s₁ : ℝ) : ℂ) •
          ((groundProj C s₂ * excitedProj C s₁) * redResolvent C s₁)‖ ≤
        2 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * (s₂ - s₁) ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc
      |groundEnergy C s₂ - groundEnergy C s₁| *
          ‖(groundProj C s₂ * excitedProj C s₁) * redResolvent C s₁‖
        ≤ (‖diffHam C‖ * |s₂ - s₁|) *
            (‖groundProj C s₂ * excitedProj C s₁‖ * ‖redResolvent C s₁‖) :=
          mul_le_mul hlam (norm_mul_le _ _) (norm_nonneg _) (by positivity)
      _ ≤ (‖diffHam C‖ * |s₂ - s₁|) * ((2 * ‖diffHam C‖ / Δ * |s₂ - s₁|) * Δ⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hPQn hR1 (norm_nonneg _) (by positivity))
            (by positivity)
      _ = 2 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * (|s₂ - s₁| * |s₂ - s₁|) := by field_simp
      _ = 2 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * (s₂ - s₁) ^ 2 := by rw [hsq]
  have ht3 :
      ‖((s₂ - s₁ : ℝ) : ℂ) • ((redResolvent C s₂ - redResolvent C s₁) * diffHam C *
          groundProj C s₁)‖ ≤ 6 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * (s₂ - s₁) ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc
      |s₂ - s₁| * ‖(redResolvent C s₂ - redResolvent C s₁) * diffHam C * groundProj C s₁‖
        ≤ |s₂ - s₁| *
            (‖redResolvent C s₂ - redResolvent C s₁‖ * ‖diffHam C‖ * ‖groundProj C s₁‖) :=
          mul_le_mul_of_nonneg_left
            ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
            (abs_nonneg _)
      _ ≤ |s₂ - s₁| * ((6 * ‖diffHam C‖ / Δ ^ 2 * |s₂ - s₁|) * ‖diffHam C‖ * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul_of_nonneg_right hdR (norm_nonneg _)) hP1 (norm_nonneg _)
              (by positivity))
            (abs_nonneg _)
      _ = 6 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * (|s₂ - s₁| * |s₂ - s₁|) := by field_simp
      _ = 6 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * (s₂ - s₁) ^ 2 := by rw [hsq]
  have ht4 :
      ‖((groundEnergy C s₁ - groundEnergy C s₂ : ℝ) : ℂ) •
          (redResolvent C s₂ * (excitedProj C s₂ * groundProj C s₁))‖ ≤
        2 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * (s₂ - s₁) ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc
      |groundEnergy C s₁ - groundEnergy C s₂| *
          ‖redResolvent C s₂ * (excitedProj C s₂ * groundProj C s₁)‖
        ≤ (‖diffHam C‖ * |s₂ - s₁|) *
            (‖redResolvent C s₂‖ * ‖excitedProj C s₂ * groundProj C s₁‖) :=
          mul_le_mul hlam' (norm_mul_le _ _) (norm_nonneg _) (by positivity)
      _ ≤ (‖diffHam C‖ * |s₂ - s₁|) * (Δ⁻¹ * (2 * ‖diffHam C‖ / Δ * |s₂ - s₁|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hR2 hQPn (norm_nonneg _) (by positivity))
            (by positivity)
      _ = 2 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * (|s₂ - s₁| * |s₂ - s₁|) := by field_simp
      _ = 2 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * (s₂ - s₁) ^ 2 := by rw [hsq]
  have htri : ∀ a b c d : EuclideanSpace ℂ (Fin n → Bool) →L[ℂ] EuclideanSpace ℂ (Fin n → Bool),
      ‖a + b - c - d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
    intro a b c d
    calc
      ‖a + b - c - d‖ ≤ ‖a + b - c‖ + ‖d‖ := norm_sub_le _ _
      _ ≤ (‖a + b‖ + ‖c‖) + ‖d‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ ((‖a‖ + ‖b‖) + ‖c‖) + ‖d‖ := by gcongr; exact norm_add_le _ _
  have hsum_eq :
      4 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * (s₂ - s₁) ^ 2 +
        2 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * (s₂ - s₁) ^ 2 +
        6 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * (s₂ - s₁) ^ 2 +
        2 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * (s₂ - s₁) ^ 2 =
      14 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * (s₂ - s₁) ^ 2 := by ring
  exact (htri _ _ _ _).trans (by linarith)

/-- Lipschitz bound on `groundProjDeriv C`. -/
theorem norm_groundProjDeriv_sub_le {n : ℕ} (C : (Fin n → Bool) → ℝ) {s₁ s₂ Δ : ℝ}
    (hΔ : 0 < Δ)
    (hgap₁ : ∀ i : Fin (2 ^ n), i ≠ groundIdx n → Δ ≤ hamEigs C s₁ i - groundEnergy C s₁)
    (hgap₂ : ∀ i : Fin (2 ^ n), i ≠ groundIdx n → Δ ≤ hamEigs C s₂ i - groundEnergy C s₂) :
    ‖groundProjDeriv C s₂ - groundProjDeriv C s₁‖ ≤
      20 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * |s₂ - s₁| := by
  have hR1 := norm_redResolvent_le C s₁ hΔ hgap₁
  have hP2 := norm_groundProj_le C s₂
  have hdP := norm_groundProj_sub_le C hΔ hgap₁ hgap₂
  have hdR := norm_redResolvent_sub_le C hΔ hgap₁ hgap₂
  have hhalf :
      ‖redResolvent C s₂ * diffHam C * groundProj C s₂ -
          redResolvent C s₁ * diffHam C * groundProj C s₁‖ ≤
        10 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * |s₂ - s₁| := by
    have hsp :
        redResolvent C s₂ * diffHam C * groundProj C s₂ -
          redResolvent C s₁ * diffHam C * groundProj C s₁ =
        (redResolvent C s₂ - redResolvent C s₁) * diffHam C * groundProj C s₂ +
          redResolvent C s₁ * diffHam C * (groundProj C s₂ - groundProj C s₁) := by
      noncomm_ring
    rw [hsp]
    have ha : ‖(redResolvent C s₂ - redResolvent C s₁) * diffHam C * groundProj C s₂‖ ≤
        6 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * |s₂ - s₁| := by
      calc
        ‖(redResolvent C s₂ - redResolvent C s₁) * diffHam C * groundProj C s₂‖
          ≤ ‖redResolvent C s₂ - redResolvent C s₁‖ * ‖diffHam C‖ * ‖groundProj C s₂‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (6 * ‖diffHam C‖ / Δ ^ 2 * |s₂ - s₁|) * ‖diffHam C‖ * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hdR (norm_nonneg _)) hP2 (norm_nonneg _)
              (by positivity)
        _ = 6 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * |s₂ - s₁| := by ring
    have hb : ‖redResolvent C s₁ * diffHam C * (groundProj C s₂ - groundProj C s₁)‖ ≤
        4 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * |s₂ - s₁| := by
      calc
        ‖redResolvent C s₁ * diffHam C * (groundProj C s₂ - groundProj C s₁)‖
          ≤ ‖redResolvent C s₁‖ * ‖diffHam C‖ * ‖groundProj C s₂ - groundProj C s₁‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ Δ⁻¹ * ‖diffHam C‖ * (4 * ‖diffHam C‖ / Δ * |s₂ - s₁|) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hR1 (norm_nonneg _)) hdP (norm_nonneg _)
              (by positivity)
        _ = 4 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * |s₂ - s₁| := by field_simp
    have h10 : 6 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * |s₂ - s₁| + 4 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * |s₂ - s₁| =
        10 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * |s₂ - s₁| := by ring
    exact (norm_add_le _ _).trans (by linarith)
  have hsymm :
      groundProjDeriv C s₂ - groundProjDeriv C s₁ =
        -((redResolvent C s₂ * diffHam C * groundProj C s₂ -
            redResolvent C s₁ * diffHam C * groundProj C s₁) +
          (redResolvent C s₂ * diffHam C * groundProj C s₂ -
            redResolvent C s₁ * diffHam C * groundProj C s₁).adjoint) := by
    simp only [groundProjDeriv, map_sub, clm_adjoint_mul, redResolvent_adjoint,
      groundProj_adjoint, diffHam_adjoint, mul_assoc]
    abel
  rw [hsymm, norm_neg]
  have h20 : 2 * (10 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * |s₂ - s₁|) =
      20 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * |s₂ - s₁| := by ring
  calc
    ‖(redResolvent C s₂ * diffHam C * groundProj C s₂ -
        redResolvent C s₁ * diffHam C * groundProj C s₁) +
      (redResolvent C s₂ * diffHam C * groundProj C s₂ -
        redResolvent C s₁ * diffHam C * groundProj C s₁).adjoint‖
      ≤ ‖redResolvent C s₂ * diffHam C * groundProj C s₂ -
          redResolvent C s₁ * diffHam C * groundProj C s₁‖ +
        ‖(redResolvent C s₂ * diffHam C * groundProj C s₂ -
          redResolvent C s₁ * diffHam C * groundProj C s₁).adjoint‖ := norm_add_le _ _
    _ = 2 * ‖redResolvent C s₂ * diffHam C * groundProj C s₂ -
          redResolvent C s₁ * diffHam C * groundProj C s₁‖ := by
        rw [ContinuousLinearMap.adjoint.norm_map, two_mul]
    _ ≤ 20 * ‖diffHam C‖ ^ 2 / Δ ^ 2 * |s₂ - s₁| := by linarith

/-- Lipschitz bound on `discResolvent C · τ` in the interpolation parameter `s`. -/
theorem norm_discResolvent_sub_le {n : ℕ} (C : (Fin n → Bool) → ℝ) {s₁ s₂ τ Δ : ℝ}
    (hs₁0 : 0 ≤ s₁) (hs₁1 : s₁ ≤ 1) (hs₂0 : 0 ≤ s₂) (hs₂1 : s₂ ≤ 1)
    (hτ : 0 < τ) (hΔ : 0 < Δ)
    (hgap₁ : ∀ i : Fin (2 ^ n), i ≠ groundIdx n → Δ ≤ hamEigs C s₁ i - groundEnergy C s₁)
    (hgap₂ : ∀ i : Fin (2 ^ n), i ≠ groundIdx n → Δ ≤ hamEigs C s₂ i - groundEnergy C s₂)
    (hsmall : τ * (2 * (‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (mixerHamiltonian n)‖ +
      ‖toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (costHamiltonian C)‖) + 1) ≤ Real.pi) :
    ‖discResolvent C s₂ τ - discResolvent C s₁ τ‖ ≤
      (2 * Real.pi * ‖diffHam C‖ / Δ ^ 2 +
        Real.pi ^ 2 * ‖diffHam C‖ * Real.exp Real.pi / (2 * Δ ^ 2)) * (|s₂ - s₁| / τ) := by
  let X₁ := (Complex.I * (τ : ℂ)) • (interpHam C s₁ - (groundEnergy C s₁ : ℂ) • 1)
  let X₂ := (Complex.I * (τ : ℂ)) • (interpHam C s₂ - (groundEnergy C s₂ : ℂ) • 1)
  have hident :
      discResolvent C s₂ τ - discResolvent C s₁ τ =
        (groundProj C s₁ * excitedProj C s₂) * discResolvent C s₂ τ -
          discResolvent C s₁ τ * (excitedProj C s₁ * groundProj C s₂) +
          discResolvent C s₁ τ * (NormedSpace.exp X₁ - NormedSpace.exp X₂) *
            discResolvent C s₂ τ := by
    have hP1 : groundProj C s₁ = 1 - excitedProj C s₁ :=
      eq_sub_of_add_eq (groundProj_add_excitedProj C s₁)
    have hP2 : groundProj C s₂ = 1 - excitedProj C s₂ :=
      eq_sub_of_add_eq (groundProj_add_excitedProj C s₂)
    have hR1 := discResolvent_mul_phase_sub_one C hs₁0 hs₁1 hτ hΔ hgap₁ hsmall
    have hR2 := phase_sub_one_mul_discResolvent C hs₂0 hs₂1 hτ hΔ hgap₂ hsmall
    calc
      discResolvent C s₂ τ - discResolvent C s₁ τ
        = (1 - excitedProj C s₁) * discResolvent C s₂ τ -
            discResolvent C s₁ τ * (1 - excitedProj C s₂) +
            (excitedProj C s₁ * discResolvent C s₂ τ -
              discResolvent C s₁ τ * excitedProj C s₂) := by
          noncomm_ring
      _ = groundProj C s₁ * (excitedProj C s₂ * discResolvent C s₂ τ) -
            (discResolvent C s₁ τ * excitedProj C s₁) * groundProj C s₂ +
            (discResolvent C s₁ τ * (NormedSpace.exp X₁ - 1) * discResolvent C s₂ τ -
              discResolvent C s₁ τ * (NormedSpace.exp X₂ - 1) * discResolvent C s₂ τ) := by
          rw [← hP1, ← hP2, excitedProj_mul_discResolvent, discResolvent_mul_excitedProj, hR1,
            mul_assoc, hR2]
      _ = (groundProj C s₁ * excitedProj C s₂) * discResolvent C s₂ τ -
            discResolvent C s₁ τ * (excitedProj C s₁ * groundProj C s₂) +
            discResolvent C s₁ τ * (NormedSpace.exp X₁ - NormedSpace.exp X₂) *
              discResolvent C s₂ τ := by
          noncomm_ring
  rw [hident]
  have hR1 := norm_discResolvent_le C hs₁0 hs₁1 hτ hΔ hgap₁ hsmall
  have hR2 := norm_discResolvent_le C hs₂0 hs₂1 hτ hΔ hgap₂ hsmall
  have hPQ : ‖groundProj C s₁ * excitedProj C s₂‖ ≤ 2 * ‖diffHam C‖ / Δ * |s₂ - s₁| := by
    rw [abs_sub_comm]; exact norm_groundProj_mul_excitedProj_le C hΔ hgap₂
  have hQP : ‖excitedProj C s₁ * groundProj C s₂‖ ≤ 2 * ‖diffHam C‖ / Δ * |s₂ - s₁| := by
    rw [abs_sub_comm]; exact norm_excitedProj_mul_groundProj_le C hΔ hgap₁
  have hX_le : ∀ s, 0 ≤ s → s ≤ 1 →
      ‖(Complex.I * (τ : ℂ)) • (interpHam C s - (groundEnergy C s : ℂ) • 1)‖ ≤ Real.pi := by
    intro s hs0 hs1
    have hdiag : (Complex.I * (τ : ℂ)) • (interpHam C s - (groundEnergy C s : ℂ) • 1) =
        diagOp (hamBasis C s)
          (fun i => Complex.I * (τ : ℂ) * ((hamEigs C s i - groundEnergy C s : ℝ) : ℂ)) := by
      rw [interpHam_eq_diagOp, ← diagOp_one (hamBasis C s), diagOp_smul, diagOp_sub, diagOp_smul]
      congr 1; funext i; push_cast; ring
    rw [hdiag]
    refine norm_diagOp_le _ _ Real.pi_pos.le fun i => ?_
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hτ,
      abs_of_nonneg (sub_nonneg.mpr (groundEnergy_le_hamEigs C s i))]
    have hhi := hamEigs_sub_groundEnergy_le C hs0 hs1 i
    nlinarith
  have hXsub : ‖X₁ - X₂‖ ≤ 2 * ‖diffHam C‖ * τ * |s₂ - s₁| := by
    have heq : X₁ - X₂ = (Complex.I * (τ : ℂ)) •
        (((s₁ - s₂ : ℝ) : ℂ) • diffHam C +
          ((groundEnergy C s₂ - groundEnergy C s₁ : ℝ) : ℂ) • 1) := by
      simp only [X₁, X₂, ← smul_sub, ham_sub_energy_sub C s₁ s₂]
    rw [heq, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hτ]
    calc
      τ * ‖((s₁ - s₂ : ℝ) : ℂ) • diffHam C +
          ((groundEnergy C s₂ - groundEnergy C s₁ : ℝ) : ℂ) • 1‖
        ≤ τ * (2 * ‖diffHam C‖ * |s₂ - s₁|) :=
          mul_le_mul_of_nonneg_left (norm_ham_sub_energy_diff_le C s₁ s₂) hτ.le
      _ = 2 * ‖diffHam C‖ * τ * |s₂ - s₁| := by ring
  have hexp_diff : ‖NormedSpace.exp X₁ - NormedSpace.exp X₂‖ ≤
      2 * ‖diffHam C‖ * Real.exp Real.pi * τ * |s₂ - s₁| := by
    have hmax : max ‖X₁‖ ‖X₂‖ ≤ Real.pi :=
      max_le (hX_le s₁ hs₁0 hs₁1) (hX_le s₂ hs₂0 hs₂1)
    calc
      ‖NormedSpace.exp X₁ - NormedSpace.exp X₂‖
        ≤ ‖X₁ - X₂‖ * Real.exp (max ‖X₁‖ ‖X₂‖) := norm_exp_sub_exp_le X₁ X₂
      _ ≤ (2 * ‖diffHam C‖ * τ * |s₂ - s₁|) * Real.exp Real.pi :=
          mul_le_mul hXsub (Real.exp_le_exp.mpr hmax) (Real.exp_pos _).le (by positivity)
      _ = 2 * ‖diffHam C‖ * Real.exp Real.pi * τ * |s₂ - s₁| := by ring
  have ht1 : ‖(groundProj C s₁ * excitedProj C s₂) * discResolvent C s₂ τ‖ ≤
      Real.pi * ‖diffHam C‖ / Δ ^ 2 * (|s₂ - s₁| / τ) := by
    calc
      ‖(groundProj C s₁ * excitedProj C s₂) * discResolvent C s₂ τ‖
        ≤ ‖groundProj C s₁ * excitedProj C s₂‖ * ‖discResolvent C s₂ τ‖ := norm_mul_le _ _
      _ ≤ (2 * ‖diffHam C‖ / Δ * |s₂ - s₁|) * (Real.pi / (2 * τ * Δ)) :=
          mul_le_mul hPQ hR2 (norm_nonneg _) (by positivity)
      _ = Real.pi * ‖diffHam C‖ / Δ ^ 2 * (|s₂ - s₁| / τ) := by field_simp
  have ht2 : ‖discResolvent C s₁ τ * (excitedProj C s₁ * groundProj C s₂)‖ ≤
      Real.pi * ‖diffHam C‖ / Δ ^ 2 * (|s₂ - s₁| / τ) := by
    calc
      ‖discResolvent C s₁ τ * (excitedProj C s₁ * groundProj C s₂)‖
        ≤ ‖discResolvent C s₁ τ‖ * ‖excitedProj C s₁ * groundProj C s₂‖ := norm_mul_le _ _
      _ ≤ (Real.pi / (2 * τ * Δ)) * (2 * ‖diffHam C‖ / Δ * |s₂ - s₁|) :=
          mul_le_mul hR1 hQP (norm_nonneg _) (by positivity)
      _ = Real.pi * ‖diffHam C‖ / Δ ^ 2 * (|s₂ - s₁| / τ) := by field_simp
  have ht3 :
      ‖discResolvent C s₁ τ * (NormedSpace.exp X₁ - NormedSpace.exp X₂) *
          discResolvent C s₂ τ‖ ≤
        Real.pi ^ 2 * ‖diffHam C‖ * Real.exp Real.pi / (2 * Δ ^ 2) * (|s₂ - s₁| / τ) := by
    calc
      ‖discResolvent C s₁ τ * (NormedSpace.exp X₁ - NormedSpace.exp X₂) * discResolvent C s₂ τ‖
        ≤ ‖discResolvent C s₁ τ‖ * ‖NormedSpace.exp X₁ - NormedSpace.exp X₂‖ *
            ‖discResolvent C s₂ τ‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (Real.pi / (2 * τ * Δ)) * (2 * ‖diffHam C‖ * Real.exp Real.pi * τ * |s₂ - s₁|) *
            (Real.pi / (2 * τ * Δ)) :=
          mul_le_mul (mul_le_mul hR1 hexp_diff (norm_nonneg _) (by positivity)) hR2 (norm_nonneg _)
            (by positivity)
      _ = Real.pi ^ 2 * ‖diffHam C‖ * Real.exp Real.pi / (2 * Δ ^ 2) * (|s₂ - s₁| / τ) := by
          field_simp
  calc
    ‖(groundProj C s₁ * excitedProj C s₂) * discResolvent C s₂ τ -
        discResolvent C s₁ τ * (excitedProj C s₁ * groundProj C s₂) +
        discResolvent C s₁ τ * (NormedSpace.exp X₁ - NormedSpace.exp X₂) *
          discResolvent C s₂ τ‖
      ≤ ‖(groundProj C s₁ * excitedProj C s₂) * discResolvent C s₂ τ -
          discResolvent C s₁ τ * (excitedProj C s₁ * groundProj C s₂)‖ +
        ‖discResolvent C s₁ τ * (NormedSpace.exp X₁ - NormedSpace.exp X₂) *
          discResolvent C s₂ τ‖ := norm_add_le _ _
    _ ≤ (‖(groundProj C s₁ * excitedProj C s₂) * discResolvent C s₂ τ‖ +
          ‖discResolvent C s₁ τ * (excitedProj C s₁ * groundProj C s₂)‖) +
        ‖discResolvent C s₁ τ * (NormedSpace.exp X₁ - NormedSpace.exp X₂) *
          discResolvent C s₂ τ‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ (Real.pi * ‖diffHam C‖ / Δ ^ 2 * (|s₂ - s₁| / τ) +
          Real.pi * ‖diffHam C‖ / Δ ^ 2 * (|s₂ - s₁| / τ)) +
        Real.pi ^ 2 * ‖diffHam C‖ * Real.exp Real.pi / (2 * Δ ^ 2) * (|s₂ - s₁| / τ) := by
          linarith
    _ = (2 * Real.pi * ‖diffHam C‖ / Δ ^ 2 +
          Real.pi ^ 2 * ‖diffHam C‖ * Real.exp Real.pi / (2 * Δ ^ 2)) * (|s₂ - s₁| / τ) := by
          ring

end Papers.arxiv_2503_08403
