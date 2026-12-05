module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darryl D. Holm, Ruiao Hu, Oliver D. Street,
   "Plasma dynamics in thin domains", arXiv:2501.19171, https://arxiv.org/abs/2501.19171.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
  Authors: Darryl D. Holm, Ruiao Hu, Oliver D. Street
  Title: Plasma dynamics in thin domains
  Identifier: arXiv:2501.19171 (arXiv:2501.19171v1)
  URL: https://arxiv.org/abs/2501.19171
  Copyright: Copyright (c) 2025 Darryl D. Holm, Ruiao Hu, Oliver D. Street
  License: Creative Commons Attribution 4.0 International (CC BY 4.0)
    https://creativecommons.org/licenses/by/4.0/
    https://creativecommons.org/licenses/by/4.0/legalcode
  Disclaimer of warranties: Provided "as-is" without warranties or conditions of any kind
    (CC BY 4.0 Section 5).
  Modification notice: This Lean 4 file is an AI-generated formalization adapted from
    arXiv:2501.19171v1.
  Non-endorsement notice: The original authors do not endorse this formalization.
-/

public import PaperLib.Probability.StochasticCalculus.Stratonovich
public import Papers.arxiv_2501_19171.RswMhdHamiltonian

/-!
# Stochastic Rotating Shallow Water Magnetohydrodynamics (SALT and SFLT)

This module formalizes Section 4 (`Stoch-RSW-MHD`) of Holm, Hu, and Street (`arXiv:2501.19171v1`),
covering:
- the Fisk–Stratonovich discrete product and chain rules on
  `PaperLib.Probability.StochasticCalculus.Stratonovich` justifying Stratonovich Leibniz
  calculus along semimartingale trajectories;
- **Subsection 4.1 (`sec:SALT`)**: Stochastic Advection by Lie Transport (SALT) RSW-MHD
  (`eqn:SALT RSWMHD PB`–`eq:SALT RSWMHD VC`), linear and energy-scaled stochastic Hamiltonians
  (`eqs. 867 & 886`), 2D Cartan identities (`eqs. 903–904`), preservation of weighted magnetic
  divergence `∇ · (η B) = 0` (`eq. 862`), conservation of Casimirs (`Remark 4.1`, eq. 914),
  and the SALT Kelvin–Noether circulation theorem (`Remark 4.2`, eq. 934);
- **Subsection 4.2 (`sec:SFLT`)**: Stochastic Forcing by Lie Transport (SFLT) RSW-MHD
  (`eqn:SFLT RSWMHD PB`–`eq:SFLT RSWMHD VC`), equivalence of coadjoint and Lorentz forcing terms,
  induced magnetic field dynamics with compressibility correction (`eq. 992`), skew-symmetry and
  Hamiltonian energy conservation (`Remark 4.3`), and the SFLT Kelvin–Noether circulation theorem
  (`Remark 4.4`, eq. 1004).
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2501_19171

private lemma partialX_inv {f : Vec2 → ℝ} {x : Vec2} (hf : DifferentiableAt ℝ f x) (hx : f x ≠ 0) :
    partialX (fun y ↦ (f y)⁻¹) x = -(partialX f x / f x ^ 2) := by
  have hev : Filter.EventuallyEq (nhds x) (fun y ↦ f y * (f y)⁻¹) (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hf.continuousAt.eventually_ne hx] with y hy
    exact mul_inv_cancel₀ hy
  have hf0 : fderiv ℝ (fun y ↦ f y * (f y)⁻¹) x = 0 := by
    rw [hev.fderiv_eq]; exact fderiv_const_apply (1 : ℝ)
  have hmul := congrArg (· basisX) (fderiv_mul hf (hf.inv hx))
  have hfeq : f * f⁻¹ = fun y ↦ f y * (f y)⁻¹ := rfl
  have hfinv : f⁻¹ = fun y ↦ (f y)⁻¹ := rfl
  rw [hfeq, hf0, hfinv] at hmul
  simp only [zero_apply, add_apply, smul_apply, smul_eq_mul, ← partialX_def] at hmul
  have hlin : f x * partialX (fun y ↦ (f y)⁻¹) x = -((f x)⁻¹ * partialX f x) := by linarith
  calc
    partialX (fun y ↦ (f y)⁻¹) x = (f x)⁻¹ * (f x * partialX (fun y ↦ (f y)⁻¹) x) := by
      rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul]
    _ = (f x)⁻¹ * (-((f x)⁻¹ * partialX f x)) := by rw [hlin]
    _ = -(partialX f x / f x ^ 2) := by field_simp [hx]

private lemma partialY_inv {f : Vec2 → ℝ} {x : Vec2} (hf : DifferentiableAt ℝ f x) (hx : f x ≠ 0) :
    partialY (fun y ↦ (f y)⁻¹) x = -(partialY f x / f x ^ 2) := by
  have hev : Filter.EventuallyEq (nhds x) (fun y ↦ f y * (f y)⁻¹) (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hf.continuousAt.eventually_ne hx] with y hy
    exact mul_inv_cancel₀ hy
  have hf0 : fderiv ℝ (fun y ↦ f y * (f y)⁻¹) x = 0 := by
    rw [hev.fderiv_eq]; exact fderiv_const_apply (1 : ℝ)
  have hmul := congrArg (· basisY) (fderiv_mul hf (hf.inv hx))
  have hfeq : f * f⁻¹ = fun y ↦ f y * (f y)⁻¹ := rfl
  have hfinv : f⁻¹ = fun y ↦ (f y)⁻¹ := rfl
  rw [hfeq, hf0, hfinv] at hmul
  simp only [zero_apply, add_apply, smul_apply, smul_eq_mul, ← partialY_def] at hmul
  have hlin : f x * partialY (fun y ↦ (f y)⁻¹) x = -((f x)⁻¹ * partialY f x) := by linarith
  calc
    partialY (fun y ↦ (f y)⁻¹) x = (f x)⁻¹ * (f x * partialY (fun y ↦ (f y)⁻¹) x) := by
      rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul]
    _ = (f x)⁻¹ * (-((f x)⁻¹ * partialY f x)) := by rw [hlin]
    _ = -(partialY f x / f x ^ 2) := by field_simp [hx]

section StratonovichProductRule

private lemma sum_fin_sub : ∀ (n : ℕ) (f : Fin (n + 1) → ℝ),
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0
  | 0, _ => by simp
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_fin_sub n (fun j : Fin (n + 1) ↦ f j.castSucc)
    have hsucc : ∀ i : Fin n, i.castSucc.succ = i.succ.castSucc := fun _ ↦ rfl
    simp_rw [hsucc]
    rw [ih]
    simp

/-- Discrete Fisk–Stratonovich product rule (`arXiv:2501.19171v1`, Section 4): for any two
trajectories `X Y : ℝ → ℝ` along a finite partition `τ : Fin (n + 1) → ℝ`, the midpoint
Stratonovich sums satisfy `∑ X ∘ ΔY + ∑ Y ∘ ΔX = X(τ_n) Y(τ_n) - X(τ_0) Y(τ_0)`. -/
theorem stratonovichDiscreteProductRule {n : ℕ} (X Y : ℝ → ℝ) (τ : Fin (n + 1) → ℝ) :
    ProbabilityTheory.stratonovichSum X Y τ + ProbabilityTheory.stratonovichSum Y X τ =
      X (τ (Fin.last n)) * Y (τ (Fin.last n)) - X (τ 0) * Y (τ 0) := by
  rw [ProbabilityTheory.stratonovichSum_eq_midpoint,
    ProbabilityTheory.stratonovichSum_eq_midpoint, ← Finset.sum_add_distrib]
  have hterm : ∀ i : Fin n,
      ((X (τ i.castSucc) + X (τ i.succ)) / 2) * (Y (τ i.succ) - Y (τ i.castSucc)) +
        ((Y (τ i.castSucc) + Y (τ i.succ)) / 2) * (X (τ i.succ) - X (τ i.castSucc)) =
      X (τ i.succ) * Y (τ i.succ) - X (τ i.castSucc) * Y (τ i.castSucc) := by
    intro i; ring
  simp_rw [hterm]
  exact sum_fin_sub n (fun j : Fin (n + 1) ↦ X (τ j) * Y (τ j))

/-- Discrete Fisk–Stratonovich quadratic chain rule (`ProbabilityTheory.stratonovichSum_self`). -/
theorem stratonovichDiscreteChainRuleSq {n : ℕ} (X : ℝ → ℝ) (τ : Fin (n + 1) → ℝ) :
    2 * ProbabilityTheory.stratonovichSum X X τ =
      X (τ (Fin.last n)) ^ 2 - X (τ 0) ^ 2 := by
  rw [ProbabilityTheory.stratonovichSum_self]
  ring

end StratonovichProductRule

section SaltRswMhd

/-- Linear SALT perturbation Hamiltonian density (`arXiv:2501.19171v1`, eq. 867):
`m · ξ_i + B · D_i + η γ_i`. -/
def saltLinearHamDensity (ξ D : Vec2 → Vec2) (γ : Vec2 → ℝ)
    (m B : Vec2 → Vec2) (η : Vec2 → ℝ) (x : Vec2) : ℝ :=
  inner ℝ (m x) (ξ x) + inner ℝ (B x) (D x) + η x * γ x

/-- Energy-scaled SALT perturbation Hamiltonian density (`arXiv:2501.19171v1`, eq. 886):
`(m / η) · ξ_i + η B · D_i + η γ_i`. -/
def saltScaledHamDensity (ξ D : Vec2 → Vec2) (γ : Vec2 → ℝ)
    (m B : Vec2 → Vec2) (η : Vec2 → ℝ) (x : Vec2) : ℝ :=
  inner ℝ ((η x)⁻¹ • m x) (ξ x) + inner ℝ (η x • B x) (D x) + η x * γ x

/-- Variational derivative `δH_i / δm = η⁻¹ ξ_i` (`arXiv:2501.19171v1`, eq. 891). -/
def saltScaledVarDerivM (ξ : Vec2 → Vec2) (η : Vec2 → ℝ) (x : Vec2) : Vec2 :=
  (η x)⁻¹ • ξ x

/-- Variational derivative `δH_i / δB = η D_i` (`arXiv:2501.19171v1`, eq. 891). -/
def saltScaledVarDerivB (D : Vec2 → Vec2) (η : Vec2 → ℝ) (x : Vec2) : Vec2 :=
  η x • D x

/-- Variational derivative `δH_i / δη` for the energy-scaled SALT Hamiltonian (`eqs. 886 & 891`):
`-(u + Ro⁻¹ R) · ξ̃_i + B · D_i + γ_i`. -/
def saltScaledVarDerivEta (p : RswParams) (R u B ξ D : Vec2 → Vec2)
    (γ η : Vec2 → ℝ) (x : Vec2) : ℝ :=
  -inner ℝ (u x + (1 / p.Ro) • R x) (saltScaledVarDerivM ξ η x) +
    inner ℝ (B x) (D x) + γ x

/-- Directional derivative of `saltScaledHamDensity` along `(δm, δB, δη)` when
`m = η(u + Ro⁻¹ R)` and `η(x) ≠ 0` (`arXiv:2501.19171v1`, eqs. 886 & 891). -/
theorem hasDerivAt_saltScaledHamDensity (p : RswParams) {R u B ξ D δm δB : Vec2 → Vec2}
    {γ η δη : Vec2 → ℝ} {x : Vec2} (hη : η x ≠ 0) :
    let m := rswMomentumMap p R u η
    HasDerivAt
      (fun ε : ℝ ↦
        saltScaledHamDensity ξ D γ
          (fun y ↦ m y + ε • δm y) (fun y ↦ B y + ε • δB y) (fun y ↦ η y + ε * δη y) x)
      (inner ℝ (saltScaledVarDerivM ξ η x) (δm x) +
        inner ℝ (saltScaledVarDerivB D η x) (δB x) +
        saltScaledVarDerivEta p R u B ξ D γ η x * δη x) 0 := by
  intro m
  have hid := hasDerivAt_id (0 : ℝ)
  have hη_at : HasDerivAt (fun ε : ℝ ↦ η x + ε * δη x) (δη x) 0 := by
    have heq : (fun ε : ℝ ↦ η x + ε * δη x) =
        (fun _ ↦ η x) + fun ε : ℝ ↦ id ε * δη x := by ext ε; simp
    rw [heq]
    convert (hasDerivAt_const 0 (η x)).add (hid.mul_const (δη x)) using 1
    simp
  have hinv : HasDerivAt (fun ε : ℝ ↦ (η x + ε * δη x)⁻¹) (-(δη x) / η x ^ 2) 0 := by
    have hη0 : (fun ε : ℝ ↦ η x + ε * δη x) 0 ≠ 0 := by simp [hη]
    have hinv0 := hη_at.inv hη0
    simp only [zero_mul, add_zero] at hinv0
    exact hinv0
  have hm_ξ : HasDerivAt (fun ε : ℝ ↦ inner ℝ (m x + ε • δm x) (ξ x))
      (inner ℝ (δm x) (ξ x)) 0 := by
    have heq : (fun ε : ℝ ↦ inner ℝ (m x + ε • δm x) (ξ x)) =
        (fun _ ↦ inner ℝ (m x) (ξ x)) + fun ε : ℝ ↦ id ε * inner ℝ (δm x) (ξ x) := by
      ext ε; simp [inner_add_left, inner_smul_left]
    rw [heq]
    convert (hasDerivAt_const 0 (inner ℝ (m x) (ξ x))).add
      (hid.mul_const (inner ℝ (δm x) (ξ x))) using 1
    simp
  have hB_D : HasDerivAt (fun ε : ℝ ↦ inner ℝ (B x + ε • δB x) (D x))
      (inner ℝ (δB x) (D x)) 0 := by
    have heq : (fun ε : ℝ ↦ inner ℝ (B x + ε • δB x) (D x)) =
        (fun _ ↦ inner ℝ (B x) (D x)) + fun ε : ℝ ↦ id ε * inner ℝ (δB x) (D x) := by
      ext ε; simp [inner_add_left, inner_smul_left]
    rw [heq]
    convert (hasDerivAt_const 0 (inner ℝ (B x) (D x))).add
      (hid.mul_const (inner ℝ (δB x) (D x))) using 1
    simp
  have h1 : HasDerivAt
      (fun ε : ℝ ↦ inner ℝ ((η x + ε * δη x)⁻¹ • (m x + ε • δm x)) (ξ x))
      ((-(δη x) / η x ^ 2) * inner ℝ (m x) (ξ x) + (η x)⁻¹ * inner ℝ (δm x) (ξ x)) 0 := by
    have heq : (fun ε : ℝ ↦ inner ℝ ((η x + ε * δη x)⁻¹ • (m x + ε • δm x)) (ξ x)) =
        (fun ε : ℝ ↦ (η x + ε * δη x)⁻¹) * fun ε : ℝ ↦ inner ℝ (m x + ε • δm x) (ξ x) := by
      ext ε; simp [inner_add_left, inner_smul_left]; ring
    rw [heq]
    simpa using hinv.mul hm_ξ
  have h2 : HasDerivAt
      (fun ε : ℝ ↦ inner ℝ ((η x + ε * δη x) • (B x + ε • δB x)) (D x))
      (δη x * inner ℝ (B x) (D x) + η x * inner ℝ (δB x) (D x)) 0 := by
    have heq : (fun ε : ℝ ↦ inner ℝ ((η x + ε * δη x) • (B x + ε • δB x)) (D x)) =
        (fun ε : ℝ ↦ η x + ε * δη x) * fun ε : ℝ ↦ inner ℝ (B x + ε • δB x) (D x) := by
      ext ε; simp [inner_add_left, inner_smul_left]; ring
    rw [heq]
    simpa using hη_at.mul hB_D
  have h3 : HasDerivAt (fun ε : ℝ ↦ (η x + ε * δη x) * γ x) (δη x * γ x) 0 :=
    hη_at.mul_const (γ x)
  have hsum := (h1.add h2).add h3
  have hval :
      ((-(δη x) / η x ^ 2) * inner ℝ (m x) (ξ x) + (η x)⁻¹ * inner ℝ (δm x) (ξ x)) +
        (δη x * inner ℝ (B x) (D x) + η x * inner ℝ (δB x) (D x)) + δη x * γ x =
      inner ℝ (saltScaledVarDerivM ξ η x) (δm x) +
        inner ℝ (saltScaledVarDerivB D η x) (δB x) +
        saltScaledVarDerivEta p R u B ξ D γ η x * δη x := by
    simp only [m, rswMomentumMap_def, saltScaledVarDerivM, saltScaledVarDerivB,
      saltScaledVarDerivEta, inner_add_left, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_comm (δm x) (ξ x), real_inner_comm (δB x) (D x)]
    field_simp [hη]
    ring
  rwa [hval] at hsum

/-- First 2D Cartan identity for SALT (`arXiv:2501.19171v1`, eq. 903):
`ℒ_{ξ̃}(v♭) - d(v · ξ̃) = ((∇⊥ · v) ξ̃⊥)♭`, i.e.
`v · ∇ξ̃ + (∇ξ̃)^T · v - ∇(v · ξ̃) = (∇⊥ · v) ξ̃⊥`. -/
theorem salt_lie_deriv_velocity_identity {v ξ : Vec2 → Vec2} {x : Vec2}
    (hv : DifferentiableAt ℝ v x) (hξ : DifferentiableAt ℝ ξ x) :
    !₂[advect ξ (fun y ↦ v y 0) x + v x 0 * partialX (fun y ↦ ξ y 0) x +
        v x 1 * partialX (fun y ↦ ξ y 1) x,
      advect ξ (fun y ↦ v y 1) x + v x 0 * partialY (fun y ↦ ξ y 0) x +
        v x 1 * partialY (fun y ↦ ξ y 1) x] -
      grad (fun y ↦ inner ℝ (v y) (ξ y)) x =
    curl2 v x • perp (ξ x) := by
  have hv0 : DifferentiableAt ℝ (fun y ↦ v y 0) x :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hv
  have hv1 : DifferentiableAt ℝ (fun y ↦ v y 1) x :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hv
  have hξ0 : DifferentiableAt ℝ (fun y ↦ ξ y 0) x :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hξ
  have hξ1 : DifferentiableAt ℝ (fun y ↦ ξ y 1) x :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hξ
  have hinner_eq : (fun y ↦ inner ℝ (v y) (ξ y)) = fun y ↦ v y 0 * ξ y 0 + v y 1 * ξ y 1 := by
    ext y; simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  ext i; fin_cases i
  · simp only [Fin.zero_eta, PiLp.sub_apply, PiLp.smul_apply, advect_def, grad_def, curl2_def,
      perp_apply_zero, hinner_eq, smul_eq_mul, Matrix.cons_val_zero]
    rw [partialX_add (f := fun y ↦ v y 0 * ξ y 0) (g := fun y ↦ v y 1 * ξ y 1)
          (hv0.mul hξ0) (hv1.mul hξ1),
        partialX_mul hv0 hξ0, partialX_mul hv1 hξ1]
    ring
  · simp only [Fin.mk_one, PiLp.sub_apply, PiLp.smul_apply, advect_def, grad_def, curl2_def,
      perp_apply_one, hinner_eq, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [partialY_add (f := fun y ↦ v y 0 * ξ y 0) (g := fun y ↦ v y 1 * ξ y 1)
          (hv0.mul hξ0) (hv1.mul hξ1),
        partialY_mul hv0 hξ0, partialY_mul hv1 hξ1]
    ring

/-- Second 2D Cartan identity for SALT (`arXiv:2501.19171v1`, eq. 904):
`ℒ_B D♭ - d(B · D) = ((∇⊥ · D) B⊥)♭`. -/
theorem salt_lie_deriv_magnetic_identity {B D : Vec2 → Vec2} {x : Vec2}
    (hB : DifferentiableAt ℝ B x) (hD : DifferentiableAt ℝ D x) :
    !₂[advect B (fun y ↦ D y 0) x + D x 0 * partialX (fun y ↦ B y 0) x +
        D x 1 * partialX (fun y ↦ B y 1) x,
      advect B (fun y ↦ D y 1) x + D x 0 * partialY (fun y ↦ B y 0) x +
        D x 1 * partialY (fun y ↦ B y 1) x] -
      grad (fun y ↦ inner ℝ (B y) (D y)) x =
    curl2 D x • perp (B x) := by
  have hcomm : (fun y ↦ inner ℝ (B y) (D y)) = fun y ↦ inner ℝ (D y) (B y) :=
    funext fun y ↦ real_inner_comm _ _
  rw [hcomm]
  exact salt_lie_deriv_velocity_identity hD hB

/-- Preservation of weighted magnetic divergence `∇ · (η B) = 0` under SALT stochastic transport
(`arXiv:2501.19171v1`, eq. 862): both the deterministic drift velocity `u` and each SALT
transport velocity `ξ̃_i = δH_i / δm` propagate `ρ = ∇ · (η B)` by the continuity operator
`div2 (ρ • ·)`. -/
theorem salt_weighted_mag_div_preservation {η η_drift η_noise : Vec2 → ℝ}
    {u ξ_tilde B B_drift B_noise : Vec2 → Vec2}
    (hη : ContDiff ℝ 2 η) (hη_drift : ContDiff ℝ 1 η_drift) (hη_noise : ContDiff ℝ 1 η_noise)
    (hu : ContDiff ℝ 2 u) (hξ : ContDiff ℝ 2 ξ_tilde)
    (hB : ContDiff ℝ 2 B) (hB_drift : ContDiff ℝ 1 B_drift) (hB_noise : ContDiff ℝ 1 B_noise)
    (h_drift_η : ∀ y, η_drift y + div2 (fun z ↦ η z • u z) y = 0)
    (h_noise_η : ∀ y, η_noise y + div2 (fun z ↦ η z • ξ_tilde z) y = 0)
    (h_drift_B : ∀ y, B_drift y + lieBracketVec2 u B y = 0)
    (h_noise_B : ∀ y, B_noise y + lieBracketVec2 ξ_tilde B y = 0) (x : Vec2) :
    (div2 (fun y ↦ η_drift y • B y + η y • B_drift y) x +
      div2 (fun y ↦ div2 (fun z ↦ η z • B z) y • u y) x) +
    (div2 (fun y ↦ η_noise y • B y + η y • B_noise y) x +
      div2 (fun y ↦ div2 (fun z ↦ η z • B z) y • ξ_tilde y) x) = 0 := by
  have h1 := div2_weighted_advection_preservation hη hη_drift hu hB hB_drift h_drift_η h_drift_B x
  have h2 := div2_weighted_advection_preservation hη hη_noise hξ hB hB_noise h_noise_η h_noise_B x
  linarith

/-- SALT Kelvin–Noether circulation theorem (`arXiv:2501.19171v1`, Remark 4.2, eq. 934):
around a closed `C¹` loop `γ : ℝ → Vec2` (`γ 1 = γ 0`), the stochastic noise increment of
circulation of `u + Ro⁻¹ R` along mode `i` equals `∮_γ ((∇⊥ · D_i) B⊥) · dγ`. -/
theorem salt_kelvinNoether_noise_circulation (p : RswParams) {R u B D_i ξ_tilde : Vec2 → Vec2}
    {γ_i : Vec2 → ℝ}
    (hR : ContDiff ℝ 2 R) (hu : ContDiff ℝ 2 u) (hB : ContDiff ℝ 2 B)
    (hD : ContDiff ℝ 2 D_i) (hξ : ContDiff ℝ 2 ξ_tilde) (hγ_i : ContDiff ℝ 2 γ_i)
    {γ : ℝ → Vec2} (hγ : ContDiff ℝ 1 γ) (hclosed : γ 1 = γ 0) :
    let v := fun y ↦ u y + (1 / p.Ro) • R y
    let δH_i_δη := fun y ↦ -inner ℝ (v y) (ξ_tilde y) + inner ℝ (B y) (D_i y) + γ_i y
    let noise_1form := fun y ↦
      curl2 v y • perp (ξ_tilde y) + grad (fun z ↦ inner ℝ (v z) (ξ_tilde z)) y +
        grad δH_i_δη y + curl2 D_i y • perp (B y) - grad (fun z ↦ inner ℝ (B z) (D_i z)) y
    ∫ s in (0 : ℝ)..1, inner ℝ (noise_1form (γ s)) (deriv γ s) =
    ∫ s in (0 : ℝ)..1,
      inner ℝ (curl2 v (γ s) • perp (ξ_tilde (γ s)) +
        curl2 D_i (γ s) • perp (B (γ s))) (deriv γ s) := by
  intro v δH_i_δη noise_1form
  have hpoint : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      inner ℝ (noise_1form (γ s)) (deriv γ s) =
      inner ℝ (curl2 v (γ s) • perp (ξ_tilde (γ s)) +
        curl2 D_i (γ s) • perp (B (γ s))) (deriv γ s) + deriv (γ_i ∘ γ) s := by
    intro s _
    set x := γ s
    have hR_d : DifferentiableAt ℝ R x := hR.differentiable (by norm_num) x
    have hu_d : DifferentiableAt ℝ u x := hu.differentiable (by norm_num) x
    have hB_d : DifferentiableAt ℝ B x := hB.differentiable (by norm_num) x
    have hD_d : DifferentiableAt ℝ D_i x := hD.differentiable (by norm_num) x
    have hξ_d : DifferentiableAt ℝ ξ_tilde x := hξ.differentiable (by norm_num) x
    have hγi_d : DifferentiableAt ℝ γ_i x := hγ_i.differentiable (by norm_num) x
    have hv_d : DifferentiableAt ℝ v x :=
      hu_d.add ((differentiableAt_const (1 / p.Ro)).smul hR_d)
    have hγ_d : DifferentiableAt ℝ γ s := hγ.differentiable (by norm_num) s
    have hderiv_γi : deriv (γ_i ∘ γ) s = inner ℝ (grad γ_i x) (deriv γ s) := by
      have hcomp : HasFDerivAt (γ_i ∘ γ) ((fderiv ℝ γ_i x).comp (fderiv ℝ γ s)) s :=
        hγi_d.hasFDerivAt.comp s hγ_d.hasFDerivAt
      have hd1 : deriv (γ_i ∘ γ) s = fderiv ℝ γ_i x (deriv γ s) := by
        rw [hcomp.hasDerivAt.deriv, ContinuousLinearMap.comp_apply,
          ← hγ_d.hasFDerivAt.hasDerivAt.deriv]
      rw [hd1]
      simp only [grad_def, PiLp.inner_apply, partialX_def, partialY_def, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, RCLike.conj_to_real]
      have hlin : fderiv ℝ γ_i x (deriv γ s) =
          deriv γ s 0 * fderiv ℝ γ_i x basisX + deriv γ s 1 * fderiv ℝ γ_i x basisY := by
        have hdecomp : deriv γ s = deriv γ s 0 • basisX + deriv γ s 1 • basisY := by
          ext i; fin_cases i <;> simp [basisX_def, basisY_def]
        conv_lhs => rw [hdecomp]
        simp [map_add, map_smul, smul_eq_mul]
      linarith
    have hgrad_δ : grad δH_i_δη x =
        -grad (fun z ↦ inner ℝ (v z) (ξ_tilde z)) x +
        grad (fun z ↦ inner ℝ (B z) (D_i z)) x + grad γ_i x := by
      have hv0 : DifferentiableAt ℝ (fun z ↦ v z 0) x :=
        (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hv_d
      have hv1 : DifferentiableAt ℝ (fun z ↦ v z 1) x :=
        (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hv_d
      have hξ0 : DifferentiableAt ℝ (fun z ↦ ξ_tilde z 0) x :=
        (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hξ_d
      have hξ1 : DifferentiableAt ℝ (fun z ↦ ξ_tilde z 1) x :=
        (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hξ_d
      have hB0 : DifferentiableAt ℝ (fun z ↦ B z 0) x :=
        (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hB_d
      have hB1 : DifferentiableAt ℝ (fun z ↦ B z 1) x :=
        (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hB_d
      have hD0 : DifferentiableAt ℝ (fun z ↦ D_i z 0) x :=
        (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hD_d
      have hD1 : DifferentiableAt ℝ (fun z ↦ D_i z 1) x :=
        (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hD_d
      have ha_eq : (fun z ↦ inner ℝ (v z) (ξ_tilde z)) =
          fun z ↦ v z 0 * ξ_tilde z 0 + v z 1 * ξ_tilde z 1 := by
        ext z; simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
      have hb_eq : (fun z ↦ inner ℝ (B z) (D_i z)) =
          fun z ↦ B z 0 * D_i z 0 + B z 1 * D_i z 1 := by
        ext z; simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
      have ha : DifferentiableAt ℝ (fun z ↦ inner ℝ (v z) (ξ_tilde z)) x := by
        rw [ha_eq]; exact (hv0.mul hξ0).add (hv1.mul hξ1)
      have hb : DifferentiableAt ℝ (fun z ↦ inner ℝ (B z) (D_i z)) x := by
        rw [hb_eq]; exact (hB0.mul hD0).add (hB1.mul hD1)
      ext i; fin_cases i
      · simp only [Fin.zero_eta, δH_i_δη, grad_def, PiLp.add_apply, PiLp.neg_apply,
          Matrix.cons_val_zero]
        rw [partialX_add (f := fun z ↦ -inner ℝ (v z) (ξ_tilde z) + inner ℝ (B z) (D_i z))
              (g := γ_i) (ha.neg.add hb) hγi_d,
          partialX_add (f := fun z ↦ -inner ℝ (v z) (ξ_tilde z))
              (g := fun z ↦ inner ℝ (B z) (D_i z)) ha.neg hb,
          partialX_neg (f := fun z ↦ inner ℝ (v z) (ξ_tilde z))]
      · simp only [Fin.mk_one, δH_i_δη, grad_def, PiLp.add_apply, PiLp.neg_apply,
          Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [partialY_add (f := fun z ↦ -inner ℝ (v z) (ξ_tilde z) + inner ℝ (B z) (D_i z))
              (g := γ_i) (ha.neg.add hb) hγi_d,
          partialY_add (f := fun z ↦ -inner ℝ (v z) (ξ_tilde z))
              (g := fun z ↦ inner ℝ (B z) (D_i z)) ha.neg hb,
          partialY_neg (f := fun z ↦ inner ℝ (v z) (ξ_tilde z))]
    have hvec : noise_1form x =
        (curl2 v x • perp (ξ_tilde x) + curl2 D_i x • perp (B x)) + grad γ_i x := by
      simp only [noise_1form, hgrad_δ]
      ext i; fin_cases i
      · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply]
        ring
      · simp only [Fin.mk_one, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply]
        ring
    rw [hvec, hderiv_γi, inner_add_left]
  rw [intervalIntegral.integral_congr hpoint]
  have hint_rhs : IntervalIntegrable
      (fun s ↦ inner ℝ (curl2 v (γ s) • perp (ξ_tilde (γ s)) +
        curl2 D_i (γ s) • perp (B (γ s))) (deriv γ s))
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    have hv_cd : ContDiff ℝ 2 v := hu.add (hR.const_smul (1 / p.Ro))
    have hv0 : ContDiff ℝ 2 (fun y ↦ v y 0) :=
      (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).contDiff.comp hv_cd
    have hv1 : ContDiff ℝ 2 (fun y ↦ v y 1) :=
      (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).contDiff.comp hv_cd
    have hc_curlv : Continuous (curl2 v) :=
      (((hv1.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).sub
        ((hv0.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)).continuous
    have hc_perpξ : Continuous (fun y ↦ perp (ξ_tilde y)) := by
      have hperp_eq : (fun y ↦ perp (ξ_tilde y)) =
          fun y ↦ (-ξ_tilde y 1) • basisX + (ξ_tilde y 0) • basisY := by
        ext y i; fin_cases i <;> simp [perp_def, basisX_def, basisY_def]
      rw [hperp_eq]
      have hcξ0 : Continuous (fun y ↦ ξ_tilde y 0) :=
        (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).continuous.comp hξ.continuous
      have hcξ1 : Continuous (fun y ↦ ξ_tilde y 1) :=
        (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).continuous.comp hξ.continuous
      exact (hcξ1.neg.smul continuous_const).add (hcξ0.smul continuous_const)
    have hD0 : ContDiff ℝ 2 (fun y ↦ D_i y 0) :=
      (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).contDiff.comp hD
    have hD1 : ContDiff ℝ 2 (fun y ↦ D_i y 1) :=
      (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).contDiff.comp hD
    have hc_curlD : Continuous (curl2 D_i) :=
      (((hD1.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).sub
        ((hD0.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)).continuous
    have hc_perpB : Continuous (fun y ↦ perp (B y)) := by
      have hperp_eq : (fun y ↦ perp (B y)) = fun y ↦ (-B y 1) • basisX + (B y 0) • basisY := by
        ext y i; fin_cases i <;> simp [perp_def, basisX_def, basisY_def]
      rw [hperp_eq]
      have hcB0 : Continuous (fun y ↦ B y 0) :=
        (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).continuous.comp hB.continuous
      have hcB1 : Continuous (fun y ↦ B y 1) :=
        (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).continuous.comp hB.continuous
      exact (hcB1.neg.smul continuous_const).add (hcB0.smul continuous_const)
    have hc_dγ : Continuous (deriv γ) := by
      have heq : deriv γ = fun s ↦ fderiv ℝ γ s 1 :=
        funext fun s ↦ (hγ.differentiable one_ne_zero s).hasFDerivAt.hasDerivAt.deriv
      rw [heq]
      exact ((hγ.fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous
    exact (((hc_curlv.comp hγ.continuous).smul (hc_perpξ.comp hγ.continuous)).add
      ((hc_curlD.comp hγ.continuous).smul (hc_perpB.comp hγ.continuous))).inner hc_dγ
  have hint_deriv : IntervalIntegrable (deriv (γ_i ∘ γ)) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    have hcomp1 : ContDiff ℝ 1 (γ_i ∘ γ) := (hγ_i.of_le (by norm_num)).comp hγ
    have heq : deriv (γ_i ∘ γ) = fun s ↦ fderiv ℝ (γ_i ∘ γ) s 1 :=
      funext fun s ↦ (hcomp1.differentiable one_ne_zero s).hasFDerivAt.hasDerivAt.deriv
    rw [heq]
    exact ((hcomp1.fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous
  rw [intervalIntegral.integral_add hint_rhs hint_deriv,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (((hγ_i.of_le (by norm_num)).comp hγ).differentiable one_ne_zero s).hasDerivAt)
      hint_deriv]
  simp [hclosed]

end SaltRswMhd

section SfltRswMhd

/-- SFLT Lie–Poisson forcing operator on `(m, ψ, η)` (`arXiv:2501.19171v1`, eq. 961) for
forcing tuple `(f^m_i, f^ψ_i, f^η_i)` acting on `(α, β, γ)`:
`-(ad*_α f^m_i - β ∇f^ψ_i + f^η_i ∇γ, ℒ_α f^ψ_i, ℒ_α(f^η_i d²x))`. -/
def sfltForcingOp (fm : Vec2 → Vec2) (fψ fη : Vec2 → ℝ)
    (α : Vec2 → Vec2) (β γ : Vec2 → ℝ) (x : Vec2) : Vec2 × ℝ × ℝ :=
  (coadjointAction2D α fm x - β x • grad fψ x + fη x • grad γ x,
    advect α fψ x,
    div2 (fun y ↦ fη y • α y) x)

/-- Coadjoint forcing identity for SFLT (`arXiv:2501.19171v1`, eq. 987):
`ad*_u f^m_i = (∇⊥ · f^m_i) u⊥ + ∇(u · f^m_i) + f^m_i (∇ · u)`. -/
theorem sflt_coadjoint_force_identity {u fm : Vec2 → Vec2} {x : Vec2}
    (hu : DifferentiableAt ℝ u x) (hfm : DifferentiableAt ℝ fm x) :
    coadjointAction2D u fm x =
      curl2 fm x • perp (u x) + grad (fun y ↦ inner ℝ (u y) (fm y)) x +
        div2 u x • fm x := by
  have hu0 : DifferentiableAt ℝ (fun y ↦ u y 0) x :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hu
  have hu1 : DifferentiableAt ℝ (fun y ↦ u y 1) x :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hu
  have hfm0 : DifferentiableAt ℝ (fun y ↦ fm y 0) x :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hfm
  have hfm1 : DifferentiableAt ℝ (fun y ↦ fm y 1) x :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hfm
  have hinner_eq : (fun y ↦ inner ℝ (u y) (fm y)) = fun y ↦ u y 0 * fm y 0 + u y 1 * fm y 1 := by
    ext y; simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  ext i; fin_cases i
  · simp only [Fin.zero_eta, coadjointAction2D_apply_zero, advect_def, div2_def, curl2_def,
      perp_apply_zero, grad_def, PiLp.add_apply, PiLp.smul_apply, hinner_eq, smul_eq_mul,
      Matrix.cons_val_zero]
    rw [partialX_add (f := fun y ↦ u y 0 * fm y 0) (g := fun y ↦ u y 1 * fm y 1)
          (hu0.mul hfm0) (hu1.mul hfm1),
        partialX_mul hu0 hfm0, partialX_mul hu1 hfm1]
    ring
  · simp only [Fin.mk_one, coadjointAction2D_apply_one, advect_def, div2_def, curl2_def,
      perp_apply_one, grad_def, PiLp.add_apply, PiLp.smul_apply, hinner_eq, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [partialY_add (f := fun y ↦ u y 0 * fm y 0) (g := fun y ↦ u y 1 * fm y 1)
          (hu0.mul hfm0) (hu1.mul hfm1),
        partialY_mul hu0 hfm0, partialY_mul hu1 hfm1]
    ring

/-- Magnetic SFLT forcing identity (`arXiv:2501.19171v1`, eqs. 987 & 990): when `η F_i = ∇⊥ f^ψ_i`
and `B = η⁻¹ ∇⊥ ψ`, `(δH̃ / δψ) ∇f^ψ_i = (η / μ²) (∇⊥ · B) F_i⊥`. -/
theorem sflt_lorentz_force_identity (p : RswParams) {η ψ fψ : Vec2 → ℝ} {x : Vec2}
    (hη : η x ≠ 0) :
    let B := magFieldOfStream η ψ
    let F_i := magFieldOfStream η fψ
    rswStreamHamVarDerivPsi p η ψ x • grad fψ x =
      ((η x / p.μ ^ 2) * curl2 B x) • perp (F_i x) := by
  intro B F_i
  ext i; fin_cases i
  · simp only [Fin.zero_eta, B, F_i, rswStreamHamVarDerivPsi_def, magFieldOfStream_def,
      PiLp.smul_apply, smul_eq_mul]
    simp only [grad_apply_zero, perp_apply_zero, PiLp.smul_apply, gradPerp_apply_one, smul_eq_mul]
    field_simp [hη, p.mu_ne_zero]
  · simp only [Fin.mk_one, B, F_i, rswStreamHamVarDerivPsi_def, magFieldOfStream_def,
      PiLp.smul_apply, smul_eq_mul]
    simp only [grad_apply_one, perp_apply_one, PiLp.smul_apply, gradPerp_apply_zero, smul_eq_mul]
    field_simp [hη, p.mu_ne_zero]

/-- Induced magnetic field `B` dynamics under SFLT (`arXiv:2501.19171v1`, eqs. 989 & 992):
when `f^η_i = 0` (`∂_t η + ∇ · (η u) = 0`) and `dψ + (u · ∇ψ) dt + (u · ∇f^ψ_i) ∘ dW_t^i = 0`,
with `B = η⁻¹ ∇⊥ ψ` and `F_i = η⁻¹ ∇⊥ f^ψ_i`, the noise coefficient `B_noise` of `dB` satisfies
`B_noise + [u, F_i] = -(F_i / η) ∇ · (η u)`
(i.e. `dB + [u, B] dt + ([u, F_i] + (F_i / η) ∇ · (η u)) ∘ dW_t^i = 0`). -/
theorem sflt_induced_mag_dynamics {u : Vec2 → Vec2} {η fψ ψ_noise : Vec2 → ℝ} {x : Vec2}
    (hη_ne : η x ≠ 0) (hu : DifferentiableAt ℝ u x) (hη : DifferentiableAt ℝ η x)
    (hfψ : ContDiff ℝ 2 fψ) (hψ_noise : DifferentiableAt ℝ ψ_noise x)
    (h_noise_ψ : ∀ y, ψ_noise y + advect u fψ y = 0) :
    let F_i : Vec2 → Vec2 := magFieldOfStream η fψ
    let B_noise : Vec2 → Vec2 := fun y ↦ (η y)⁻¹ • gradPerp ψ_noise y
    B_noise x + lieBracketVec2 u F_i x =
      -(div2 (fun y ↦ η y • u y) x / η x) • F_i x := by
  intro F_i B_noise
  have hd_zero : fderiv ℝ (fun y ↦ ψ_noise y + advect u fψ y) x = 0 := by
    have heq0 : (fun y ↦ ψ_noise y + advect u fψ y) = fun _ ↦ (0 : ℝ) := funext h_noise_ψ
    rw [heq0]; exact fderiv_const_apply (0 : ℝ)
  have hpx_zero : partialX (fun y ↦ ψ_noise y + advect u fψ y) x = 0 := by
    simp [partialX_def, hd_zero]
  have hpy_zero : partialY (fun y ↦ ψ_noise y + advect u fψ y) x = 0 := by
    simp [partialY_def, hd_zero]
  have hu0 : DifferentiableAt ℝ (fun y ↦ u y 0) x :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hu
  have hu1 : DifferentiableAt ℝ (fun y ↦ u y 1) x :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hu
  have hgx : DifferentiableAt ℝ (partialX fψ) x := differentiableAt_partialX hfψ x
  have hgy : DifferentiableAt ℝ (partialY fψ) x := differentiableAt_partialY hfψ x
  have hadv_eq : advect u fψ = fun y ↦ u y 0 * partialX fψ y + u y 1 * partialY fψ y := by
    ext y; simp [advect_def]
  have hdiff_adv : DifferentiableAt ℝ (advect u fψ) x := by
    rw [hadv_eq]; exact (hu0.mul hgx).add (hu1.mul hgy)
  have hpx_adv : partialX (advect u fψ) x =
      partialX (fun y ↦ u y 0) x * partialX fψ x + u x 0 * partialX (partialX fψ) x +
      (partialX (fun y ↦ u y 1) x * partialY fψ x + u x 1 * partialX (partialY fψ) x) := by
    rw [hadv_eq,
      partialX_add (f := fun y ↦ u y 0 * partialX fψ y) (g := fun y ↦ u y 1 * partialY fψ y)
        (hu0.mul hgx) (hu1.mul hgy),
      partialX_mul (f := fun y ↦ u y 0) (g := partialX fψ) hu0 hgx,
      partialX_mul (f := fun y ↦ u y 1) (g := partialY fψ) hu1 hgy]
    ring
  have hpy_adv : partialY (advect u fψ) x =
      partialY (fun y ↦ u y 0) x * partialX fψ x + u x 0 * partialY (partialX fψ) x +
      (partialY (fun y ↦ u y 1) x * partialY fψ x + u x 1 * partialY (partialY fψ) x) := by
    rw [hadv_eq,
      partialY_add (f := fun y ↦ u y 0 * partialX fψ y) (g := fun y ↦ u y 1 * partialY fψ y)
        (hu0.mul hgx) (hu1.mul hgy),
      partialY_mul (f := fun y ↦ u y 0) (g := partialX fψ) hu0 hgx,
      partialY_mul (f := fun y ↦ u y 1) (g := partialY fψ) hu1 hgy]
    ring
  have hpx_sum : partialX ψ_noise x + partialX (advect u fψ) x = 0 :=
    (partialX_add hψ_noise hdiff_adv).symm.trans hpx_zero
  have hpy_sum : partialY ψ_noise x + partialY (advect u fψ) x = 0 :=
    (partialY_add hψ_noise hdiff_adv).symm.trans hpy_zero
  have hF0_eq : (fun y ↦ F_i y 0) = fun y ↦ -((η y)⁻¹ * partialY fψ y) := by
    ext y; simp [F_i, magFieldOfStream_def, gradPerp_def]
  have hF1_eq : (fun y ↦ F_i y 1) = fun y ↦ (η y)⁻¹ * partialX fψ y := by
    ext y; simp [F_i, magFieldOfStream_def, gradPerp_def]
  have hpx_F0 : partialX (fun y ↦ F_i y 0) x =
      -(-(partialX η x / η x ^ 2) * partialY fψ x + (η x)⁻¹ * partialX (partialY fψ) x) := by
    rw [hF0_eq,
      partialX_neg (f := fun y ↦ (η y)⁻¹ * partialY fψ y),
      partialX_mul (f := fun y ↦ (η y)⁻¹) (g := partialY fψ) (hη.inv hη_ne) hgy,
      partialX_inv hη hη_ne]
    ring
  have hpy_F0 : partialY (fun y ↦ F_i y 0) x =
      -(-(partialY η x / η x ^ 2) * partialY fψ x + (η x)⁻¹ * partialY (partialY fψ) x) := by
    rw [hF0_eq,
      partialY_neg (f := fun y ↦ (η y)⁻¹ * partialY fψ y),
      partialY_mul (f := fun y ↦ (η y)⁻¹) (g := partialY fψ) (hη.inv hη_ne) hgy,
      partialY_inv hη hη_ne]
    ring
  have hpx_F1 : partialX (fun y ↦ F_i y 1) x =
      -(partialX η x / η x ^ 2) * partialX fψ x + (η x)⁻¹ * partialX (partialX fψ) x := by
    rw [hF1_eq,
      partialX_mul (f := fun y ↦ (η y)⁻¹) (g := partialX fψ) (hη.inv hη_ne) hgx,
      partialX_inv hη hη_ne]
    ring
  have hpy_F1 : partialY (fun y ↦ F_i y 1) x =
      -(partialY η x / η x ^ 2) * partialX fψ x + (η x)⁻¹ * partialY (partialX fψ) x := by
    rw [hF1_eq,
      partialY_mul (f := fun y ↦ (η y)⁻¹) (g := partialX fψ) (hη.inv hη_ne) hgx,
      partialY_inv hη hη_ne]
    ring
  have hdiv_ηu : div2 (fun y ↦ η y • u y) x =
      partialX η x * u x 0 + η x * partialX (fun y ↦ u y 0) x +
      (partialY η x * u x 1 + η x * partialY (fun y ↦ u y 1) x) := by
    have h1 : partialX (fun y ↦ (η y • u y) 0) x =
        partialX η x * u x 0 + η x * partialX (fun y ↦ u y 0) x := by
      simpa [PiLp.smul_apply, smul_eq_mul] using (partialX_mul hη hu0).trans (by ring)
    have h2 : partialY (fun y ↦ (η y • u y) 1) x =
        partialY η x * u x 1 + η x * partialY (fun y ↦ u y 1) x := by
      simpa [PiLp.smul_apply, smul_eq_mul] using (partialY_mul hη hu1).trans (by ring)
    simp only [div2_def, h1, h2]
  have hsymm : partialX (partialY fψ) x = partialY (partialX fψ) x :=
    partialX_partialY_eq hfψ x
  ext i; fin_cases i
  · simp only [Fin.zero_eta, B_noise, lieBracketVec2_def, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, hdiv_ηu]
    rw [vecAdvect_apply_zero, vecAdvect_apply_zero]
    simp only [advect_def]
    rw [hpx_F0, hpy_F0]
    simp only [F_i, magFieldOfStream_def, PiLp.smul_apply, gradPerp_apply_zero,
      gradPerp_apply_one, smul_eq_mul]
    have hpy_n : partialY ψ_noise x = -partialY (advect u fψ) x := by linarith
    rw [hpy_n, hpy_adv, hsymm]
    field_simp [hη_ne]; ring
  · simp only [Fin.mk_one, B_noise, lieBracketVec2_def, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, hdiv_ηu]
    rw [vecAdvect_apply_one, vecAdvect_apply_one]
    simp only [advect_def]
    rw [hpx_F1, hpy_F1]
    simp only [F_i, magFieldOfStream_def, PiLp.smul_apply, gradPerp_apply_zero,
      gradPerp_apply_one, smul_eq_mul]
    have hpx_n : partialX ψ_noise x = -partialX (advect u fψ) x := by linarith
    rw [hpx_n, hpx_adv, hsymm]
    field_simp [hη_ne]; ring

/-- Pointwise skew-symmetry / exact divergence identity for the SFLT Lie–Poisson operator
(`arXiv:2501.19171v1`, Remark 4.3): pairing `sfltForcingOp fm fψ fη α β γ` with `(α, β, γ)`
yields an exact spatial divergence `div2 ((fm · α + fη γ) • α) x` (with the `fψ β` magnetic-stream
transport pairing cancelling identically), implying energy conservation `dH̃ = 0` on boundaryless
domains when `(α, β, γ) = (δH̃/δm, δH̃/δψ, δH̃/δη)`. -/
theorem sfltForcingOp_skew_divergence {fm α : Vec2 → Vec2} {fψ fη β γ : Vec2 → ℝ} {x : Vec2}
    (hfm : DifferentiableAt ℝ fm x) (hfη : DifferentiableAt ℝ fη x)
    (hα : DifferentiableAt ℝ α x) (hγ : DifferentiableAt ℝ γ x) :
    let op := sfltForcingOp fm fψ fη α β γ x
    inner ℝ op.1 (α x) + op.2.1 * β x + op.2.2 * γ x =
      div2 (fun y ↦ (inner ℝ (fm y) (α y) + fη y * γ y) • α y) x := by
  intro op
  have hfm0 := (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hfm
  have hfm1 := (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hfm
  have hα0 := (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hα
  have hα1 := (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hα
  have hinner_eq : (fun y ↦ inner ℝ (fm y) (α y)) = fun y ↦ fm y 0 * α y 0 + fm y 1 * α y 1 := by
    ext y; simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  have hinner_d : DifferentiableAt ℝ (fun y ↦ inner ℝ (fm y) (α y)) x := by
    rw [hinner_eq]; exact (hfm0.mul hα0).add (hfm1.mul hα1)
  have hsc : DifferentiableAt ℝ (fun y ↦ inner ℝ (fm y) (α y) + fη y * γ y) x :=
    hinner_d.add (hfη.mul hγ)
  have hdiv := div2_smul_eq hsc hα
  have hpx_sc :
      partialX (fun y ↦ inner ℝ (fm y) (α y) + fη y * γ y) x =
      (partialX (fun y ↦ fm y 0) x * α x 0 + fm x 0 * partialX (fun y ↦ α y 0) x +
        (partialX (fun y ↦ fm y 1) x * α x 1 + fm x 1 * partialX (fun y ↦ α y 1) x)) +
      (partialX fη x * γ x + fη x * partialX γ x) := by
    rw [partialX_add (f := fun y ↦ inner ℝ (fm y) (α y)) (g := fun y ↦ fη y * γ y)
          hinner_d (hfη.mul hγ),
      partialX_mul (f := fη) (g := γ) hfη hγ]
    have hi : partialX (fun y ↦ inner ℝ (fm y) (α y)) x =
        partialX (fun y ↦ fm y 0) x * α x 0 + fm x 0 * partialX (fun y ↦ α y 0) x +
          (partialX (fun y ↦ fm y 1) x * α x 1 + fm x 1 * partialX (fun y ↦ α y 1) x) := by
      rw [hinner_eq,
        partialX_add (f := fun y ↦ fm y 0 * α y 0) (g := fun y ↦ fm y 1 * α y 1)
          (hfm0.mul hα0) (hfm1.mul hα1),
        partialX_mul (f := fun y ↦ fm y 0) (g := fun y ↦ α y 0) hfm0 hα0,
        partialX_mul (f := fun y ↦ fm y 1) (g := fun y ↦ α y 1) hfm1 hα1]
      ring
    rw [hi]
    ring
  have hpy_sc :
      partialY (fun y ↦ inner ℝ (fm y) (α y) + fη y * γ y) x =
      (partialY (fun y ↦ fm y 0) x * α x 0 + fm x 0 * partialY (fun y ↦ α y 0) x +
        (partialY (fun y ↦ fm y 1) x * α x 1 + fm x 1 * partialY (fun y ↦ α y 1) x)) +
      (partialY fη x * γ x + fη x * partialY γ x) := by
    rw [partialY_add (f := fun y ↦ inner ℝ (fm y) (α y)) (g := fun y ↦ fη y * γ y)
          hinner_d (hfη.mul hγ),
      partialY_mul (f := fη) (g := γ) hfη hγ]
    have hi : partialY (fun y ↦ inner ℝ (fm y) (α y)) x =
        partialY (fun y ↦ fm y 0) x * α x 0 + fm x 0 * partialY (fun y ↦ α y 0) x +
          (partialY (fun y ↦ fm y 1) x * α x 1 + fm x 1 * partialY (fun y ↦ α y 1) x) := by
      rw [hinner_eq,
        partialY_add (f := fun y ↦ fm y 0 * α y 0) (g := fun y ↦ fm y 1 * α y 1)
          (hfm0.mul hα0) (hfm1.mul hα1),
        partialY_mul (f := fun y ↦ fm y 0) (g := fun y ↦ α y 0) hfm0 hα0,
        partialY_mul (f := fun y ↦ fm y 1) (g := fun y ↦ α y 1) hfm1 hα1]
      ring
    rw [hi]
    ring
  rw [hdiv, advect_def, hpx_sc, hpy_sc]
  simp only [op, sfltForcingOp, advect_def, coadjointAction2D_apply_zero,
    coadjointAction2D_apply_one, div2_def, grad_apply_zero, grad_apply_one, PiLp.inner_apply,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_two,
    RCLike.inner_apply, RCLike.conj_to_real]
  rw [partialX_mul (f := fη) (g := fun y ↦ α y 0) hfη hα0,
    partialY_mul (f := fη) (g := fun y ↦ α y 1) hfη hα1]
  ring

end SfltRswMhd

end Papers.arxiv_2501_19171
