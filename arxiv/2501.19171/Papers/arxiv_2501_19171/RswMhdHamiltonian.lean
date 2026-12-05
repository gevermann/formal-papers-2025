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

public import Papers.arxiv_2501_19171.RswMhdVariational
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Lie–Poisson Hamiltonian Structure and Casimirs of RSW-MHD

This module formalizes Subsection 2.2 (`Ham-RSW-MHD-sec`) of Holm, Hu, and Street
(`arXiv:2501.19171v1`), including:
- the canonical momentum map `m = η(u + Ro⁻¹ R)` (`eqn:moment map`), velocity inversion, and
  Legendre-transformed Hamiltonian `H(m, η, B)` (`RSWMHD-Ham`);
- variational derivatives of `H` (`eq. 475`) and equivalence between the semidirect-product
  Lie–Poisson equations (`eqn:RSWMHD PB`) and the vector-calculus RSW-MHD system;
- the stream-function Hamiltonian `H̃(m, η, ψ)` (`eq. 498`), variational derivatives
  (`eqn:variational-derivatives-psi`), diamond operator `λ_ψ ◇ ψ = -λ_ψ dψ`
  (`eqn:diamond-psi`), and Lie–Poisson equations (`eq:psi LP bracket`);
- the Jacobian congruence `J ∘ 𝒥_{LP} ∘ J^T = 𝒥_{PV}` (`eqs. 553–591`) transforming the
  stream-function Lie–Poisson bracket to the potential-vorticity bracket and Dellar's `4 × 4`
  bracket (`Remark 2.5`, eq. 598);
- Proposition 2.1 (`prop:RSWMHS casimirs`, eq. `eq:RSWMHD casimirs`): potential vorticity
  transport and exact conservation-law form for `C(q, ψ, η) = ∫ (η φ₁(ψ) + η q φ₂(ψ)) d²x`
  with the corrected Coriolis sign `q = η⁻¹(∇⊥ · u + f / Ro)`.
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

private lemma partialX_div {f g : Vec2 → ℝ} {x : Vec2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hx : g x ≠ 0) :
    partialX (fun y ↦ f y / g y) x =
      (partialX f x * g x - f x * partialX g x) / g x ^ 2 := by
  change partialX (fun y ↦ f y * (g y)⁻¹) x = _
  rw [partialX_mul (f := f) (g := fun y ↦ (g y)⁻¹) hf (hg.inv hx), partialX_inv hg hx]
  field_simp [hx]; ring

private lemma partialY_div {f g : Vec2 → ℝ} {x : Vec2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hx : g x ≠ 0) :
    partialY (fun y ↦ f y / g y) x =
      (partialY f x * g x - f x * partialY g x) / g x ^ 2 := by
  change partialY (fun y ↦ f y * (g y)⁻¹) x = _
  rw [partialY_mul (f := f) (g := fun y ↦ (g y)⁻¹) hf (hg.inv hx), partialY_inv hg hx]
  field_simp [hx]; ring

private lemma diffAt_coord0 {v : Vec2 → Vec2} {x : Vec2} (hv : DifferentiableAt ℝ v x) :
    DifferentiableAt ℝ (fun y ↦ v y 0) x :=
  (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hv

private lemma diffAt_coord1 {v : Vec2 → Vec2} {x : Vec2} (hv : DifferentiableAt ℝ v x) :
    DifferentiableAt ℝ (fun y ↦ v y 1) x :=
  (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hv

section LegendreAndLiePoisson

/-- Canonical momentum density `m = η(u + Ro⁻¹ R)` (`arXiv:2501.19171v1`, eq. 463). -/
def rswMomentumMap (p : RswParams) (R u : Vec2 → Vec2) (η : Vec2 → ℝ) (x : Vec2) : Vec2 :=
  η x • (u x + (1 / p.Ro) • R x)

theorem rswMomentumMap_def (p : RswParams) (R u : Vec2 → Vec2) (η : Vec2 → ℝ) (x : Vec2) :
    rswMomentumMap p R u η x = η x • (u x + (1 / p.Ro) • R x) := rfl

/-- Velocity reconstructed from momentum density `m` and depth `η` (`arXiv:2501.19171v1`,
eqs. 463 & 471): `u = η⁻¹ m - Ro⁻¹ R`. -/
def rswVelocityOfMomentum (p : RswParams) (R m : Vec2 → Vec2) (η : Vec2 → ℝ) (x : Vec2) : Vec2 :=
  (η x)⁻¹ • m x - (1 / p.Ro) • R x

@[simp]
theorem rswVelocityOfMomentum_momentumMap (p : RswParams) {R u : Vec2 → Vec2} {η : Vec2 → ℝ}
    {x : Vec2} (hη : η x ≠ 0) :
    rswVelocityOfMomentum p R (rswMomentumMap p R u η) η x = u x := by
  simp [rswVelocityOfMomentum, rswMomentumMap, smul_add, smul_smul, ← mul_assoc,
    inv_mul_cancel₀ hη]

@[simp]
theorem rswMomentumMap_velocityOfMomentum (p : RswParams) {R m : Vec2 → Vec2} {η : Vec2 → ℝ}
    {x : Vec2} (hη : η x ≠ 0) :
    rswMomentumMap p R (rswVelocityOfMomentum p R m η) η x = m x := by
  simp [rswMomentumMap, rswVelocityOfMomentum, smul_smul, mul_inv_cancel₀ hη]

/-- RSW-MHD Hamiltonian density (`arXiv:2501.19171v1`, eq. 467):
`(2 η)⁻¹ |m - η R / Ro|² + (η / (2 μ²)) |B|² + (2 Fr²)⁻¹ (η² - 2 η h)`. -/
def rswHamiltonianDensity (p : RswParams) (R : Vec2 → Vec2) (h : Vec2 → ℝ)
    (m B : Vec2 → Vec2) (η : Vec2 → ℝ) (x : Vec2) : ℝ :=
  (1 / (2 * η x)) * ‖m x - (η x / p.Ro) • R x‖ ^ 2 +
    (η x / (2 * p.μ ^ 2)) * ‖B x‖ ^ 2 +
    (1 / (2 * p.Fr ^ 2)) * (η x ^ 2 - 2 * η x * h x)

theorem rswHamiltonianDensity_def (p : RswParams) (R : Vec2 → Vec2) (h : Vec2 → ℝ)
    (m B : Vec2 → Vec2) (η : Vec2 → ℝ) (x : Vec2) :
    rswHamiltonianDensity p R h m B η x =
      (1 / (2 * η x)) * ‖m x - (η x / p.Ro) • R x‖ ^ 2 +
        (η x / (2 * p.μ ^ 2)) * ‖B x‖ ^ 2 +
        (1 / (2 * p.Fr ^ 2)) * (η x ^ 2 - 2 * η x * h x) := rfl

/-- Pointwise Legendre transform identity `H(m, η, B) = ⟨m, u⟩ - ℓ(u, η, B)`
(`arXiv:2501.19171v1`, eq. 467). -/
theorem rswLegendre_identity (p : RswParams) {R u B : Vec2 → Vec2} {h η : Vec2 → ℝ}
    {x : Vec2} (hη : η x ≠ 0) :
    let m := rswMomentumMap p R u η
    rswHamiltonianDensity p R h m B η x =
      inner ℝ (m x) (u x) - rswLagrangianDensity p R h u B η x := by
  intro m
  have hm : m x - (η x / p.Ro) • R x = η x • u x := by
    simp only [m, rswMomentumMap, smul_add, smul_smul]
    abel_nf
    simp [div_eq_mul_inv, mul_comm]
  have hnorm : ‖η x • u x‖ ^ 2 = η x ^ 2 * ‖u x‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hinner : inner ℝ (m x) (u x) =
      η x * (‖u x‖ ^ 2 + (1 / p.Ro) * inner ℝ (u x) (R x)) := by
    simp only [m, rswMomentumMap, inner_smul_left, inner_add_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, real_inner_comm (R x) (u x)]
  simp only [rswHamiltonianDensity, rswLagrangianDensity_def]
  rw [hm, hnorm, hinner]
  field_simp [hη, p.mu_ne_zero, p.fr_ne_zero]
  ring

/-- Variational derivative `δH / δm = u` (`arXiv:2501.19171v1`, eq. 475). -/
def rswHamVarDerivM (p : RswParams) (R m : Vec2 → Vec2) (η : Vec2 → ℝ) (x : Vec2) : Vec2 :=
  rswVelocityOfMomentum p R m η x

/-- Variational derivative `δH / δB = μ⁻² η B` (`arXiv:2501.19171v1`, eq. 475). -/
def rswHamVarDerivB (p : RswParams) (B : Vec2 → Vec2) (η : Vec2 → ℝ) (x : Vec2) : Vec2 :=
  (η x / p.μ ^ 2) • B x

theorem rswHamVarDerivB_def (p : RswParams) (B : Vec2 → Vec2) (η : Vec2 → ℝ) (x : Vec2) :
    rswHamVarDerivB p B η x = (η x / p.μ ^ 2) • B x := rfl

/-- Variational derivative `δH / δη = -|u|²/2 - Ro⁻¹ u · R + |B|²/(2 μ²) + Fr⁻²(η - h)`
(`arXiv:2501.19171v1`, eq. 475). -/
def rswHamVarDerivEta (p : RswParams) (R : Vec2 → Vec2) (h : Vec2 → ℝ)
    (u B : Vec2 → Vec2) (η : Vec2 → ℝ) (x : Vec2) : ℝ :=
  -(1 / 2) * ‖u x‖ ^ 2 - (1 / p.Ro) * inner ℝ (u x) (R x) +
    (1 / (2 * p.μ ^ 2)) * ‖B x‖ ^ 2 + (1 / p.Fr ^ 2) * (η x - h x)

theorem rswHamVarDerivEta_def (p : RswParams) (R : Vec2 → Vec2) (h : Vec2 → ℝ)
    (u B : Vec2 → Vec2) (η : Vec2 → ℝ) (x : Vec2) :
    rswHamVarDerivEta p R h u B η x =
      -(1 / 2) * ‖u x‖ ^ 2 - (1 / p.Ro) * inner ℝ (u x) (R x) +
        (1 / (2 * p.μ ^ 2)) * ‖B x‖ ^ 2 + (1 / p.Fr ^ 2) * (η x - h x) := rfl

/-- Directional derivative of `rswHamiltonianDensity` along `(δm, δB, δη)` matching the
variational derivatives in `arXiv:2501.19171v1`, eq. 475. -/
theorem hasDerivAt_rswHamiltonianDensity (p : RswParams) {R m B δm δB : Vec2 → Vec2}
    {h η δη : Vec2 → ℝ} {x : Vec2} (hη : η x ≠ 0) :
    HasDerivAt
      (fun ε : ℝ ↦
        rswHamiltonianDensity p R h
          (fun y ↦ m y + ε • δm y) (fun y ↦ B y + ε • δB y) (fun y ↦ η y + ε * δη y) x)
      (inner ℝ (rswHamVarDerivM p R m η x) (δm x) +
        inner ℝ (rswHamVarDerivB p B η x) (δB x) +
        rswHamVarDerivEta p R h (rswVelocityOfMomentum p R m η) B η x * δη x) 0 := by
  let w : Vec2 := m x - (η x / p.Ro) • R x
  let dw : Vec2 := δm x - (δη x / p.Ro) • R x
  have hid := hasDerivAt_id (0 : ℝ)
  have hnorm_w : HasDerivAt (fun ε : ℝ ↦ ‖w + ε • dw‖ ^ 2) (2 * inner ℝ w dw) 0 := by
    have heq : (fun ε : ℝ ↦ ‖w + ε • dw‖ ^ 2) =
        ((fun _ ↦ ‖w‖ ^ 2) + fun ε : ℝ ↦ (2 * inner ℝ w dw) * id ε) +
          fun ε : ℝ ↦ ‖dw‖ ^ 2 * (id ^ 2) ε := by
      ext ε
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm dw w]
      simp only [Pi.add_apply, id_eq, Pi.pow_apply, RCLike.conj_to_real]
      ring
    have hd := ((hasDerivAt_const 0 (‖w‖ ^ 2)).add (hid.const_mul (2 * inner ℝ w dw))).add
      ((hid.pow 2).const_mul (‖dw‖ ^ 2))
    rw [heq]
    convert hd using 1
    simp
  have hden : HasDerivAt (fun ε : ℝ ↦ 2 * (η x + ε * δη x)) (2 * δη x) 0 := by
    have heq : (fun ε : ℝ ↦ 2 * (η x + ε * δη x)) =
        fun ε : ℝ ↦ 2 * ((fun _ ↦ η x) ε + (fun ε : ℝ ↦ id ε * δη x) ε) := by
      ext ε; simp
    rw [heq]
    convert ((hasDerivAt_const 0 (η x)).add (hid.mul_const (δη x))).const_mul (2 : ℝ) using 1
    simp
  have hne : 2 * (η x + 0 * δη x) ≠ 0 := by simp [hη]
  have hinv : HasDerivAt (fun ε : ℝ ↦ (2 * (η x + ε * δη x))⁻¹)
      (-(2 * δη x) / (2 * η x) ^ 2) 0 := by
    have hd_inv : DifferentiableAt ℝ (fun ε : ℝ ↦ (2 * (η x + ε * δη x))⁻¹) 0 :=
      hden.differentiableAt.inv hne
    have hprod := hden.mul hd_inv.hasDerivAt
    have hev : Filter.EventuallyEq (nhds (0 : ℝ))
        ((fun ε : ℝ ↦ 2 * (η x + ε * δη x)) * (fun ε : ℝ ↦ (2 * (η x + ε * δη x))⁻¹))
        (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [hden.continuousAt.eventually_ne hne] with ε hε
      exact mul_inv_cancel₀ hε
    have hd0 : deriv ((fun ε : ℝ ↦ 2 * (η x + ε * δη x)) *
        (fun ε : ℝ ↦ (2 * (η x + ε * δη x))⁻¹)) 0 = 0 := by
      rw [hev.deriv_eq, deriv_const]
    have hlin : (2 * δη x) * (2 * (η x + 0 * δη x))⁻¹ +
        (2 * (η x + 0 * δη x)) * deriv (fun ε : ℝ ↦ (2 * (η x + ε * δη x))⁻¹) 0 = 0 := by
      rw [hprod.deriv] at hd0
      exact hd0
    have hval : deriv (fun ε : ℝ ↦ (2 * (η x + ε * δη x))⁻¹) 0 = -(2 * δη x) / (2 * η x) ^ 2 := by
      simp only [zero_mul, add_zero] at hlin
      have h2η : 2 * η x ≠ 0 := mul_ne_zero two_ne_zero hη
      have hlin' : (2 * η x) * deriv (fun ε : ℝ ↦ (2 * (η x + ε * δη x))⁻¹) 0 =
          -((2 * δη x) * (2 * η x)⁻¹) := by linarith
      calc
        deriv (fun ε : ℝ ↦ (2 * (η x + ε * δη x))⁻¹) 0 =
            (2 * η x)⁻¹ * ((2 * η x) * deriv (fun ε : ℝ ↦ (2 * (η x + ε * δη x))⁻¹) 0) := by
          rw [← mul_assoc, inv_mul_cancel₀ h2η, one_mul]
        _ = (2 * η x)⁻¹ * (-((2 * δη x) * (2 * η x)⁻¹)) := by rw [hlin']
        _ = -(2 * δη x) / (2 * η x) ^ 2 := by field_simp [h2η]
    convert hd_inv.hasDerivAt using 1
    exact hval.symm
  have hterm1 : HasDerivAt
      (fun ε : ℝ ↦
        (1 / (2 * (η x + ε * δη x))) *
          ‖(m x + ε • δm x) - ((η x + ε * δη x) / p.Ro) • R x‖ ^ 2)
      ((-(2 * δη x) / (2 * η x) ^ 2) * ‖w‖ ^ 2 +
        (1 / (2 * η x)) * (2 * inner ℝ w dw)) 0 := by
    have heq : (fun ε : ℝ ↦
        (1 / (2 * (η x + ε * δη x))) *
          ‖(m x + ε • δm x) - ((η x + ε * δη x) / p.Ro) • R x‖ ^ 2) =
        (fun ε : ℝ ↦ (2 * (η x + ε * δη x))⁻¹) * fun ε : ℝ ↦ ‖w + ε • dw‖ ^ 2 := by
      ext ε
      have hv : (m x + ε • δm x) - ((η x + ε * δη x) / p.Ro) • R x = w + ε • dw := by
        simp only [w, dw, add_div, mul_div_assoc, add_smul, smul_sub, smul_smul]
        abel
      simp only [Pi.mul_apply, one_div, hv]
    rw [heq]
    convert hinv.mul hnorm_w using 1
    simp [div_eq_mul_inv]
  have hnorm_B : HasDerivAt (fun ε : ℝ ↦ ‖B x + ε • δB x‖ ^ 2)
      (2 * inner ℝ (B x) (δB x)) 0 := by
    have heq : (fun ε : ℝ ↦ ‖B x + ε • δB x‖ ^ 2) =
        ((fun _ ↦ ‖B x‖ ^ 2) + fun ε : ℝ ↦ (2 * inner ℝ (B x) (δB x)) * id ε) +
          fun ε : ℝ ↦ ‖δB x‖ ^ 2 * (id ^ 2) ε := by
      ext ε
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (δB x) (B x)]
      simp only [Pi.add_apply, id_eq, Pi.pow_apply, RCLike.conj_to_real]
      ring
    have hd := ((hasDerivAt_const 0 (‖B x‖ ^ 2)).add
      (hid.const_mul (2 * inner ℝ (B x) (δB x)))).add ((hid.pow 2).const_mul (‖δB x‖ ^ 2))
    rw [heq]
    convert hd using 1
    simp
  have hη_at : HasDerivAt (fun ε : ℝ ↦ η x + ε * δη x) (δη x) 0 := by
    have heq : (fun ε : ℝ ↦ η x + ε * δη x) =
        (fun _ ↦ η x) + fun ε : ℝ ↦ id ε * δη x := by ext ε; simp
    rw [heq]
    convert (hasDerivAt_const 0 (η x)).add (hid.mul_const (δη x)) using 1
    simp
  have hterm2 : HasDerivAt
      (fun ε : ℝ ↦ ((η x + ε * δη x) / (2 * p.μ ^ 2)) * ‖B x + ε • δB x‖ ^ 2)
      ((δη x / (2 * p.μ ^ 2)) * ‖B x‖ ^ 2 +
        (η x / (2 * p.μ ^ 2)) * (2 * inner ℝ (B x) (δB x))) 0 := by
    have heq : (fun ε : ℝ ↦ ((η x + ε * δη x) / (2 * p.μ ^ 2)) * ‖B x + ε • δB x‖ ^ 2) =
        (fun ε : ℝ ↦ (η x + ε * δη x) / (2 * p.μ ^ 2)) * fun ε : ℝ ↦ ‖B x + ε • δB x‖ ^ 2 := rfl
    rw [heq]
    convert (hη_at.div_const (2 * p.μ ^ 2)).mul hnorm_B using 1
    simp
  have hterm3 : HasDerivAt
      (fun ε : ℝ ↦ (1 / (2 * p.Fr ^ 2)) * ((η x + ε * δη x) ^ 2 - 2 * (η x + ε * δη x) * h x))
      ((1 / (2 * p.Fr ^ 2)) * (2 * η x * δη x - 2 * δη x * h x)) 0 := by
    have heq : (fun ε : ℝ ↦
        (1 / (2 * p.Fr ^ 2)) * ((η x + ε * δη x) ^ 2 - 2 * (η x + ε * δη x) * h x)) =
        fun ε : ℝ ↦ (1 / (2 * p.Fr ^ 2)) *
          (((fun y ↦ η x + y * δη x) ^ 2) ε - (fun y ↦ 2 * (η x + y * δη x) * h x) ε) := rfl
    rw [heq]
    convert (((hη_at.pow 2).sub ((hη_at.const_mul (2 : ℝ)).mul_const (h x))).const_mul
      (1 / (2 * p.Fr ^ 2))) using 1
    simp [mul_comm, mul_left_comm]
  have hsum := (hterm1.add hterm2).add hterm3
  have hw_eq : w = η x • rswVelocityOfMomentum p R m η x := by
    simp only [w, rswVelocityOfMomentum, smul_sub, smul_smul]
    congr 1
    · rw [mul_inv_cancel₀ hη, one_smul]
    · congr 1
      field_simp [hη, p.ro_ne_zero]
  have hval :
      ((-(2 * δη x) / (2 * η x) ^ 2) * ‖w‖ ^ 2 + (1 / (2 * η x)) * (2 * inner ℝ w dw)) +
        ((δη x / (2 * p.μ ^ 2)) * ‖B x‖ ^ 2 + (η x / (2 * p.μ ^ 2)) * (2 * inner ℝ (B x) (δB x))) +
        (1 / (2 * p.Fr ^ 2)) * (2 * η x * δη x - 2 * δη x * h x) =
      inner ℝ (rswHamVarDerivM p R m η x) (δm x) +
        inner ℝ (rswHamVarDerivB p B η x) (δB x) +
        rswHamVarDerivEta p R h (rswVelocityOfMomentum p R m η) B η x * δη x := by
    set u0 := rswVelocityOfMomentum p R m η x
    have hwnorm : ‖w‖ ^ 2 = η x ^ 2 * ‖u0‖ ^ 2 := by
      rw [hw_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hwdw : inner ℝ w dw =
        η x * (inner ℝ u0 (δm x) - (δη x / p.Ro) * inner ℝ u0 (R x)) := by
      rw [hw_eq]
      simp only [dw, inner_smul_left, inner_sub_right, inner_smul_right, RCLike.conj_to_real]
      ring
    rw [hwnorm, hwdw]
    simp only [rswHamVarDerivM, rswHamVarDerivB, rswHamVarDerivEta, inner_smul_left,
      RCLike.conj_to_real]
    field_simp [hη, p.mu_ne_zero, p.fr_ne_zero, p.ro_ne_zero]
    ring
  rwa [hval] at hsum

/-- Coadjoint action `ad*_v α` of a 2D vector field `v` on a 1-form density `α` in Cartesian
components: `(ad*_v α)_i = (v · ∇) α_i + (∇ · v) α_i + ∑_j α_j ∂_i v_j`
(`arXiv:2501.19171v1`, eqs. 363 & 484). -/
def coadjointAction2D (v α : Vec2 → Vec2) (x : Vec2) : Vec2 :=
  !₂[advect v (fun y ↦ α y 0) x + div2 v x * α x 0 +
      α x 0 * partialX (fun y ↦ v y 0) x + α x 1 * partialX (fun y ↦ v y 1) x,
    advect v (fun y ↦ α y 1) x + div2 v x * α x 1 +
      α x 0 * partialY (fun y ↦ v y 0) x + α x 1 * partialY (fun y ↦ v y 1) x]

@[simp]
theorem coadjointAction2D_apply_zero (v α : Vec2 → Vec2) (x : Vec2) :
    coadjointAction2D v α x 0 =
      advect v (fun y ↦ α y 0) x + div2 v x * α x 0 +
        α x 0 * partialX (fun y ↦ v y 0) x + α x 1 * partialX (fun y ↦ v y 1) x := rfl

@[simp]
theorem coadjointAction2D_apply_one (v α : Vec2 → Vec2) (x : Vec2) :
    coadjointAction2D v α x 1 =
      advect v (fun y ↦ α y 1) x + div2 v x * α x 1 +
        α x 0 * partialY (fun y ↦ v y 0) x + α x 1 * partialY (fun y ↦ v y 1) x := rfl

/-- Equivalence between the Lie–Poisson momentum equation (`arXiv:2501.19171v1`, eq. 491)
and the vector-calculus RSW-MHD momentum equation (`eq. 239`) when `m = η(u + Ro⁻¹ R)`,
`∂_t η + ∇ · (η u) = 0`, and `∇ · (η B) = 0`. -/
theorem rswLiePoisson_eq_momentum (p : RswParams) {R u u_t B : Vec2 → Vec2}
    {h η η_t : Vec2 → ℝ} {x : Vec2}
    (hu : DifferentiableAt ℝ u x) (hR : DifferentiableAt ℝ R x)
    (hB : DifferentiableAt ℝ B x) (hη : DifferentiableAt ℝ η x)
    (hh : DifferentiableAt ℝ h x)
    (hcurlR : curl2 R x = p.f)
    (hcont : continuityResidual η η_t u x = 0)
    (hdivB : weightedMagDiv η B x = 0) :
    let m := rswMomentumMap p R u η
    let m_t := fun y ↦ η_t y • (u y + (1 / p.Ro) • R y) + η y • u_t y
    m_t x + coadjointAction2D u m x -
        coadjointAction2D B (rswHamVarDerivB p B η) x +
        η x • grad (rswHamVarDerivEta p R h u B η) x =
      η x • rswMomentumResidual p h u u_t B η x := by
  intro m m_t
  have hu0 := diffAt_coord0 hu
  have hu1 := diffAt_coord1 hu
  have hR0 := diffAt_coord0 hR
  have hR1 := diffAt_coord1 hR
  have hB0 := diffAt_coord0 hB
  have hB1 := diffAt_coord1 hB
  have hv0 : DifferentiableAt ℝ (fun y ↦ u y 0 + (1 / p.Ro) * R y 0) x :=
    hu0.add (hR0.const_mul _)
  have hv1 : DifferentiableAt ℝ (fun y ↦ u y 1 + (1 / p.Ro) * R y 1) x :=
    hu1.add (hR1.const_mul _)
  have hm0_eq : (fun y ↦ m y 0) = fun y ↦ η y * (u y 0 + (1 / p.Ro) * R y 0) := by
    ext y; simp [m, rswMomentumMap]; ring
  have hm1_eq : (fun y ↦ m y 1) = fun y ↦ η y * (u y 1 + (1 / p.Ro) * R y 1) := by
    ext y; simp [m, rswMomentumMap]; ring
  have hδB0_eq : (fun y ↦ rswHamVarDerivB p B η y 0) =
      fun y ↦ (1 / p.μ ^ 2) * (η y * B y 0) := by
    ext y; simp [rswHamVarDerivB]; ring
  have hδB1_eq : (fun y ↦ rswHamVarDerivB p B η y 1) =
      fun y ↦ (1 / p.μ ^ 2) * (η y * B y 1) := by
    ext y; simp [rswHamVarDerivB]; ring
  have hη_t : η_t x = -(partialX η x * u x 0 + η x * partialX (fun y ↦ u y 0) x +
      (partialY η x * u x 1 + η x * partialY (fun y ↦ u y 1) x)) := by
    have h1 : partialX (fun y ↦ (η y • u y) 0) x =
        partialX η x * u x 0 + η x * partialX (fun y ↦ u y 0) x := by
      have hp := partialX_mul hη hu0
      simp only [PiLp.smul_apply, smul_eq_mul] at hp ⊢
      linarith
    have h2 : partialY (fun y ↦ (η y • u y) 1) x =
        partialY η x * u x 1 + η x * partialY (fun y ↦ u y 1) x := by
      have hp := partialY_mul hη hu1
      simp only [PiLp.smul_apply, smul_eq_mul] at hp ⊢
      linarith
    have hc : η_t x + (partialX (fun y ↦ (η y • u y) 0) x +
        partialY (fun y ↦ (η y • u y) 1) x) = 0 := by
      simpa [continuityResidual_def, div2_def] using hcont
    linarith
  have hdivB_exp : partialX η x * B x 0 + η x * partialX (fun y ↦ B y 0) x +
      (partialY η x * B x 1 + η x * partialY (fun y ↦ B y 1) x) = 0 := by
    have h1 : partialX (fun y ↦ (η y • B y) 0) x =
        partialX η x * B x 0 + η x * partialX (fun y ↦ B y 0) x := by
      have hp := partialX_mul hη hB0
      simp only [PiLp.smul_apply, smul_eq_mul] at hp ⊢
      linarith
    have h2 : partialY (fun y ↦ (η y • B y) 1) x =
        partialY η x * B x 1 + η x * partialY (fun y ↦ B y 1) x := by
      have hp := partialY_mul hη hB1
      simp only [PiLp.smul_apply, smul_eq_mul] at hp ⊢
      linarith
    have hd : partialX (fun y ↦ (η y • B y) 0) x + partialY (fun y ↦ (η y • B y) 1) x = 0 := by
      simpa [weightedMagDiv_def, div2_def] using hdivB
    linarith
  have hcurlR_exp : partialX (fun y ↦ R y 1) x - partialY (fun y ↦ R y 0) x = p.f := by
    simpa [curl2_def] using hcurlR
  have hu_sq_eq : (fun y ↦ ‖u y‖ ^ 2) = fun y ↦ u y 0 * u y 0 + u y 1 * u y 1 := by
    ext y; rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, sq]
  have hB_sq_eq : (fun y ↦ ‖B y‖ ^ 2) = fun y ↦ B y 0 * B y 0 + B y 1 * B y 1 := by
    ext y; rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, sq]
  have huR_eq : (fun y ↦ inner ℝ (u y) (R y)) = fun y ↦ u y 0 * R y 0 + u y 1 * R y 1 := by
    ext y; simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  have hdu2 : DifferentiableAt ℝ (fun y ↦ ‖u y‖ ^ 2) x := by
    rw [hu_sq_eq]; exact (hu0.mul hu0).add (hu1.mul hu1)
  have hdB2 : DifferentiableAt ℝ (fun y ↦ ‖B y‖ ^ 2) x := by
    rw [hB_sq_eq]; exact (hB0.mul hB0).add (hB1.mul hB1)
  have hduR : DifferentiableAt ℝ (fun y ↦ inner ℝ (u y) (R y)) x := by
    rw [huR_eq]; exact (hu0.mul hR0).add (hu1.mul hR1)
  have h1 : DifferentiableAt ℝ (fun y ↦ -(1 / 2 : ℝ) * ‖u y‖ ^ 2) x := hdu2.const_mul _
  have h2 : DifferentiableAt ℝ (fun y ↦ (1 / p.Ro) * inner ℝ (u y) (R y)) x := hduR.const_mul _
  have h3 : DifferentiableAt ℝ (fun y ↦ (1 / (2 * p.μ ^ 2)) * ‖B y‖ ^ 2) x := hdB2.const_mul _
  have h4 : DifferentiableAt ℝ (fun y ↦ (1 / p.Fr ^ 2) * (η y - h y)) x :=
    (hη.sub hh).const_mul _
  have hgrad_η : grad (rswHamVarDerivEta p R h u B η) x =
      -((1 / 2 : ℝ) • grad (fun y ↦ ‖u y‖ ^ 2) x) -
      (1 / p.Ro) • grad (fun y ↦ inner ℝ (u y) (R y)) x +
      (1 / (2 * p.μ ^ 2)) • grad (fun y ↦ ‖B y‖ ^ 2) x +
      (1 / p.Fr ^ 2) • grad (fun y ↦ η y - h y) x := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, grad_apply_zero, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
      unfold rswHamVarDerivEta
      rw [partialX_add (f := fun y ↦ -(1 / 2 : ℝ) * ‖u y‖ ^ 2 -
            (1 / p.Ro) * inner ℝ (u y) (R y) + (1 / (2 * p.μ ^ 2)) * ‖B y‖ ^ 2)
          (g := fun y ↦ (1 / p.Fr ^ 2) * (η y - h y)) ((h1.sub h2).add h3) h4,
        partialX_add (f := fun y ↦ -(1 / 2 : ℝ) * ‖u y‖ ^ 2 - (1 / p.Ro) * inner ℝ (u y) (R y))
          (g := fun y ↦ (1 / (2 * p.μ ^ 2)) * ‖B y‖ ^ 2) (h1.sub h2) h3,
        partialX_sub (f := fun y ↦ -(1 / 2 : ℝ) * ‖u y‖ ^ 2)
          (g := fun y ↦ (1 / p.Ro) * inner ℝ (u y) (R y)) h1 h2,
        partialX_const_mul (f := fun y ↦ ‖u y‖ ^ 2) (-(1 / 2 : ℝ)) hdu2,
        partialX_const_mul (f := fun y ↦ inner ℝ (u y) (R y)) (1 / p.Ro) hduR,
        partialX_const_mul (f := fun y ↦ ‖B y‖ ^ 2) (1 / (2 * p.μ ^ 2)) hdB2,
        partialX_const_mul (f := fun y ↦ η y - h y) (1 / p.Fr ^ 2) (hη.sub hh)]
      ring
    · simp only [Fin.mk_one, grad_apply_one, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
      unfold rswHamVarDerivEta
      rw [partialY_add (f := fun y ↦ -(1 / 2 : ℝ) * ‖u y‖ ^ 2 -
            (1 / p.Ro) * inner ℝ (u y) (R y) + (1 / (2 * p.μ ^ 2)) * ‖B y‖ ^ 2)
          (g := fun y ↦ (1 / p.Fr ^ 2) * (η y - h y)) ((h1.sub h2).add h3) h4,
        partialY_add (f := fun y ↦ -(1 / 2 : ℝ) * ‖u y‖ ^ 2 - (1 / p.Ro) * inner ℝ (u y) (R y))
          (g := fun y ↦ (1 / (2 * p.μ ^ 2)) * ‖B y‖ ^ 2) (h1.sub h2) h3,
        partialY_sub (f := fun y ↦ -(1 / 2 : ℝ) * ‖u y‖ ^ 2)
          (g := fun y ↦ (1 / p.Ro) * inner ℝ (u y) (R y)) h1 h2,
        partialY_const_mul (f := fun y ↦ ‖u y‖ ^ 2) (-(1 / 2 : ℝ)) hdu2,
        partialY_const_mul (f := fun y ↦ inner ℝ (u y) (R y)) (1 / p.Ro) hduR,
        partialY_const_mul (f := fun y ↦ ‖B y‖ ^ 2) (1 / (2 * p.μ ^ 2)) hdB2,
        partialY_const_mul (f := fun y ↦ η y - h y) (1 / p.Fr ^ 2) (hη.sub hh)]
      ring
  have hnorm_u : grad (fun y ↦ ‖u y‖ ^ 2) x =
      !₂[2 * u x 0 * partialX (fun y ↦ u y 0) x + 2 * u x 1 * partialX (fun y ↦ u y 1) x,
        2 * u x 0 * partialY (fun y ↦ u y 0) x + 2 * u x 1 * partialY (fun y ↦ u y 1) x] := by
    rw [hu_sq_eq]
    ext i; fin_cases i
    · simp only [Fin.zero_eta, grad_apply_zero, Matrix.cons_val_zero]
      rw [partialX_add (f := fun y ↦ u y 0 * u y 0) (g := fun y ↦ u y 1 * u y 1)
          (hu0.mul hu0) (hu1.mul hu1),
        partialX_mul (f := fun y ↦ u y 0) hu0 hu0, partialX_mul (f := fun y ↦ u y 1) hu1 hu1]
      ring
    · simp only [Fin.mk_one, grad_apply_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [partialY_add (f := fun y ↦ u y 0 * u y 0) (g := fun y ↦ u y 1 * u y 1)
          (hu0.mul hu0) (hu1.mul hu1),
        partialY_mul (f := fun y ↦ u y 0) hu0 hu0, partialY_mul (f := fun y ↦ u y 1) hu1 hu1]
      ring
  have hnorm_B : grad (fun y ↦ ‖B y‖ ^ 2) x =
      !₂[2 * B x 0 * partialX (fun y ↦ B y 0) x + 2 * B x 1 * partialX (fun y ↦ B y 1) x,
        2 * B x 0 * partialY (fun y ↦ B y 0) x + 2 * B x 1 * partialY (fun y ↦ B y 1) x] := by
    rw [hB_sq_eq]
    ext i; fin_cases i
    · simp only [Fin.zero_eta, grad_apply_zero, Matrix.cons_val_zero]
      rw [partialX_add (f := fun y ↦ B y 0 * B y 0) (g := fun y ↦ B y 1 * B y 1)
          (hB0.mul hB0) (hB1.mul hB1),
        partialX_mul (f := fun y ↦ B y 0) hB0 hB0, partialX_mul (f := fun y ↦ B y 1) hB1 hB1]
      ring
    · simp only [Fin.mk_one, grad_apply_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [partialY_add (f := fun y ↦ B y 0 * B y 0) (g := fun y ↦ B y 1 * B y 1)
          (hB0.mul hB0) (hB1.mul hB1),
        partialY_mul (f := fun y ↦ B y 0) hB0 hB0, partialY_mul (f := fun y ↦ B y 1) hB1 hB1]
      ring
  have hinner_uR : grad (fun y ↦ inner ℝ (u y) (R y)) x =
      !₂[partialX (fun y ↦ u y 0) x * R x 0 + u x 0 * partialX (fun y ↦ R y 0) x +
          (partialX (fun y ↦ u y 1) x * R x 1 + u x 1 * partialX (fun y ↦ R y 1) x),
        partialY (fun y ↦ u y 0) x * R x 0 + u x 0 * partialY (fun y ↦ R y 0) x +
          (partialY (fun y ↦ u y 1) x * R x 1 + u x 1 * partialY (fun y ↦ R y 1) x)] := by
    rw [huR_eq]
    ext i; fin_cases i
    · simp only [Fin.zero_eta, grad_apply_zero, Matrix.cons_val_zero]
      rw [partialX_add (f := fun y ↦ u y 0 * R y 0) (g := fun y ↦ u y 1 * R y 1)
          (hu0.mul hR0) (hu1.mul hR1),
        partialX_mul hu0 hR0, partialX_mul hu1 hR1]; ring
    · simp only [Fin.mk_one, grad_apply_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [partialY_add (f := fun y ↦ u y 0 * R y 0) (g := fun y ↦ u y 1 * R y 1)
          (hu0.mul hR0) (hu1.mul hR1),
        partialY_mul hu0 hR0, partialY_mul hu1 hR1]; ring
  ext i; fin_cases i
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul, m_t, coadjointAction2D_apply_zero, advect_def, div2_def, rswMomentumResidual_def,
      vecAdvect_apply_zero, perp_apply_zero, hgrad_η, hnorm_u, hnorm_B, hinner_uR,
      Matrix.cons_val_zero]
    rw [hm0_eq, hδB0_eq,
      partialX_mul hη hv0, partialY_mul hη hv0,
      partialX_add hu0 (hR0.const_mul _), partialY_add hu0 (hR0.const_mul _),
      partialX_const_mul (1 / p.Ro) hR0, partialY_const_mul (1 / p.Ro) hR0,
      partialX_const_mul (f := fun y ↦ η y * B y 0) (1 / p.μ ^ 2) (hη.mul hB0),
      partialY_const_mul (f := fun y ↦ η y * B y 0) (1 / p.μ ^ 2) (hη.mul hB0),
      partialX_mul hη hB0, partialY_mul hη hB0, hη_t]
    have hR_subst : partialX (fun y ↦ R y 1) x = p.f + partialY (fun y ↦ R y 0) x := by linarith
    have hB_subst : partialX η x * B x 0 + η x * partialX (fun y ↦ B y 0) x =
        -(partialY η x * B x 1 + η x * partialY (fun y ↦ B y 1) x) := by linarith
    rw [hR_subst]
    simp only [m, rswMomentumMap, rswHamVarDerivB, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -(1 / p.μ ^ 2) * B x 0 * hB_subst
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      PiLp.neg_apply, smul_eq_mul, m_t, coadjointAction2D_apply_one, advect_def, div2_def,
      rswMomentumResidual_def, vecAdvect_apply_one, perp_apply_one, hgrad_η, hnorm_u, hnorm_B,
      hinner_uR, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hm1_eq, hδB1_eq,
      partialX_mul hη hv1, partialY_mul hη hv1,
      partialX_add hu1 (hR1.const_mul _), partialY_add hu1 (hR1.const_mul _),
      partialX_const_mul (1 / p.Ro) hR1, partialY_const_mul (1 / p.Ro) hR1,
      partialX_const_mul (f := fun y ↦ η y * B y 1) (1 / p.μ ^ 2) (hη.mul hB1),
      partialY_const_mul (f := fun y ↦ η y * B y 1) (1 / p.μ ^ 2) (hη.mul hB1),
      partialX_mul hη hB1, partialY_mul hη hB1, hη_t]
    have hR_subst : partialX (fun y ↦ R y 1) x = p.f + partialY (fun y ↦ R y 0) x := by linarith
    have hB_subst : partialX η x * B x 0 + η x * partialX (fun y ↦ B y 0) x =
        -(partialY η x * B x 1 + η x * partialY (fun y ↦ B y 1) x) := by linarith
    rw [hR_subst]
    simp only [m, rswMomentumMap, rswHamVarDerivB, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -(1 / p.μ ^ 2) * B x 1 * hB_subst

end LegendreAndLiePoisson

section StreamHamiltonianAndBrackets

/-- Stream-function Hamiltonian density `H̃(m, η, ψ)` (`arXiv:2501.19171v1`, eq. 498). -/
def rswStreamHamiltonianDensity (p : RswParams) (R : Vec2 → Vec2) (h : Vec2 → ℝ)
    (m : Vec2 → Vec2) (η ψ : Vec2 → ℝ) (x : Vec2) : ℝ :=
  rswHamiltonianDensity p R h m (magFieldOfStream η ψ) η x

/-- Variational derivative `δH̃ / δψ = -μ⁻² ∇⊥ · (η⁻¹ ∇⊥ ψ)` (`arXiv:2501.19171v1`, eq. 502). -/
def rswStreamHamVarDerivPsi (p : RswParams) (η ψ : Vec2 → ℝ) (x : Vec2) : ℝ :=
  -(1 / p.μ ^ 2) * curl2 (magFieldOfStream η ψ) x

theorem rswStreamHamVarDerivPsi_def (p : RswParams) (η ψ : Vec2 → ℝ) (x : Vec2) :
    rswStreamHamVarDerivPsi p η ψ x = -(1 / p.μ ^ 2) * curl2 (magFieldOfStream η ψ) x := rfl

/-- Variational derivative `δH̃ / δη` (`arXiv:2501.19171v1`, eq. 502):
`-|u|²/2 - Ro⁻¹ u · R - |∇⊥ ψ|² / (2 η² μ²) + Fr⁻²(η - h)`. -/
def rswStreamHamVarDerivEta (p : RswParams) (R : Vec2 → Vec2) (h : Vec2 → ℝ)
    (u : Vec2 → Vec2) (η ψ : Vec2 → ℝ) (x : Vec2) : ℝ :=
  -(1 / 2) * ‖u x‖ ^ 2 - (1 / p.Ro) * inner ℝ (u x) (R x) -
    ‖gradPerp ψ x‖ ^ 2 / (2 * η x ^ 2 * p.μ ^ 2) + (1 / p.Fr ^ 2) * (η x - h x)

/-- Diamond operator on functions (`arXiv:2501.19171v1`, eq. 506): `λ_ψ ◇ ψ = -λ_ψ dψ`. -/
def scalarDiamond (lam ψ : Vec2 → ℝ) (x : Vec2) : Vec2 :=
  (-lam x) • grad ψ x

/-- Equivalence of the stream-function Lie–Poisson momentum equation (`arXiv:2501.19171v1`,
eq. 510) with `rswStreamMomentumResidual` (`eq. 450`) when `m = η(u + Ro⁻¹ R)` and
`∂_t η + ∇ · (η u) = 0`. -/
theorem rswStreamLiePoisson_eq_momentum (p : RswParams) {R u u_t : Vec2 → Vec2}
    {h η η_t ψ : Vec2 → ℝ} {x : Vec2}
    (hη_ne : η x ≠ 0) (hu : DifferentiableAt ℝ u x) (hR : DifferentiableAt ℝ R x)
    (hη : DifferentiableAt ℝ η x) (hh : DifferentiableAt ℝ h x) (hψ : ContDiff ℝ 2 ψ)
    (hcurlR : curl2 R x = p.f) (hcont : continuityResidual η η_t u x = 0) :
    let m := rswMomentumMap p R u η
    let m_t := fun y ↦ η_t y • (u y + (1 / p.Ro) • R y) + η y • u_t y
    m_t x + coadjointAction2D u m x +
        scalarDiamond (rswStreamHamVarDerivPsi p η ψ) ψ x +
        η x • grad (rswStreamHamVarDerivEta p R h u η ψ) x =
      η x • rswStreamMomentumResidual p h u u_t η ψ x := by
  intro m m_t
  let B := magFieldOfStream η ψ
  have hu0 := diffAt_coord0 hu
  have hu1 := diffAt_coord1 hu
  have hR0 := diffAt_coord0 hR
  have hR1 := diffAt_coord1 hR
  have hgx : DifferentiableAt ℝ (partialX ψ) x := differentiableAt_partialX hψ x
  have hgy : DifferentiableAt ℝ (partialY ψ) x := differentiableAt_partialY hψ x
  have hgp_eq : gradPerp ψ = fun y ↦ (-partialY ψ y) • basisX + (partialX ψ y) • basisY := by
    ext y i; fin_cases i <;> simp [gradPerp_def]
  have hgp : DifferentiableAt ℝ (gradPerp ψ) x := by
    rw [hgp_eq]
    exact (hgy.neg.smul_const basisX).add (hgx.smul_const basisY)
  have hB : DifferentiableAt ℝ B x := (hη.inv hη_ne).smul hgp
  have hB0 : DifferentiableAt ℝ (fun y ↦ B y 0) x :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hB
  have hB1 : DifferentiableAt ℝ (fun y ↦ B y 1) x :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hB
  have hdivB : weightedMagDiv η B x = 0 := by
    have h1 : partialX (fun y ↦ (η y • B y) 0) x =
        partialX η x * B x 0 + η x * partialX (fun y ↦ B y 0) x := by
      simpa [PiLp.smul_apply, smul_eq_mul] using (partialX_mul hη hB0).trans (by ring)
    have h2 : partialY (fun y ↦ (η y • B y) 1) x =
        partialY η x * B x 1 + η x * partialY (fun y ↦ B y 1) x := by
      simpa [PiLp.smul_apply, smul_eq_mul] using (partialY_mul hη hB1).trans (by ring)
    have hB0_eq : (fun y ↦ B y 0) = fun y ↦ -(η y)⁻¹ * partialY ψ y := by
      ext y; simp [B, magFieldOfStream_def, gradPerp_def]
    have hB1_eq : (fun y ↦ B y 1) = fun y ↦ (η y)⁻¹ * partialX ψ y := by
      ext y; simp [B, magFieldOfStream_def, gradPerp_def]
    have hpx_B0 : partialX (fun y ↦ B y 0) x =
        -((-(partialX η x / (η x) ^ 2)) * partialY ψ x + (η x)⁻¹ * partialX (partialY ψ) x) := by
      rw [hB0_eq,
        partialX_mul (f := fun y ↦ -(η y)⁻¹) (g := partialY ψ) (hη.inv hη_ne).neg hgy,
        partialX_neg (f := fun y ↦ (η y)⁻¹), partialX_inv hη hη_ne]; ring
    have hpy_B1 : partialY (fun y ↦ B y 1) x =
        -(partialY η x / (η x) ^ 2) * partialX ψ x + (η x)⁻¹ * partialY (partialX ψ) x := by
      rw [hB1_eq,
        partialY_mul (f := fun y ↦ (η y)⁻¹) (g := partialX ψ) (hη.inv hη_ne) hgx,
        partialY_inv hη hη_ne]; ring
    simp only [weightedMagDiv_def, div2_def]
    rw [h1, h2, hpx_B0, hpy_B1, partialX_partialY_eq hψ x]
    simp only [B, magFieldOfStream_def, gradPerp_apply_zero, gradPerp_apply_one,
      PiLp.smul_apply, smul_eq_mul]
    field_simp [hη_ne]
    ring
  have hlp := rswLiePoisson_eq_momentum p (u_t := u_t) hu hR hB hη hh hcurlR hcont hdivB
  have hmom_eq := rswStreamMomentum_eq_rswMomentum p (h := h) (u := u) (u_t := u_t)
    hη_ne hη hψ
  have hη_sq_ne : η x ^ 2 ≠ 0 := pow_ne_zero 2 hη_ne
  have hdiff_ηsq : DifferentiableAt ℝ (fun y ↦ 2 * η y ^ 2 * p.μ ^ 2) x :=
    ((hη.pow 2).const_mul 2).mul_const _
  have hne_den : 2 * η x ^ 2 * p.μ ^ 2 ≠ 0 := by
    simp [hη_sq_ne, p.mu_ne_zero]
  have hu_sq_eq : (fun y ↦ ‖u y‖ ^ 2) = fun y ↦ u y 0 * u y 0 + u y 1 * u y 1 := by
    ext y; rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, sq]
  have huR_eq : (fun y ↦ inner ℝ (u y) (R y)) = fun y ↦ u y 0 * R y 0 + u y 1 * R y 1 := by
    ext y; simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  have hgp_sq_eq : (fun y ↦ ‖gradPerp ψ y‖ ^ 2) =
      fun y ↦ (-partialY ψ y) * (-partialY ψ y) + partialX ψ y * partialX ψ y := by
    ext y; rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, gradPerp_def, sq]
  have hB_sq_eq : (fun y ↦ ‖B y‖ ^ 2) = fun y ↦ B y 0 * B y 0 + B y 1 * B y 1 := by
    ext y; rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, sq]
  have hdu2 : DifferentiableAt ℝ (fun y ↦ ‖u y‖ ^ 2) x := by
    rw [hu_sq_eq]; exact (hu0.mul hu0).add (hu1.mul hu1)
  have hduR : DifferentiableAt ℝ (fun y ↦ inner ℝ (u y) (R y)) x := by
    rw [huR_eq]; exact (hu0.mul hR0).add (hu1.mul hR1)
  have hdiff_gp : DifferentiableAt ℝ (fun y ↦ ‖gradPerp ψ y‖ ^ 2) x := by
    rw [hgp_sq_eq]; exact (hgy.neg.mul hgy.neg).add (hgx.mul hgx)
  have hdB2 : DifferentiableAt ℝ (fun y ↦ ‖B y‖ ^ 2) x := by
    rw [hB_sq_eq]; exact (hB0.mul hB0).add (hB1.mul hB1)
  have hgrad_diff :
      grad (rswStreamHamVarDerivEta p R h u η ψ) x - grad (rswHamVarDerivEta p R h u B η) x =
      -((1 / p.μ ^ 2) • grad (fun y ↦ ‖B y‖ ^ 2) x) := by
    have hdiff1 : DifferentiableAt ℝ
        (fun y ↦ -(1 / 2 : ℝ) * ‖u y‖ ^ 2 - (1 / p.Ro) * inner ℝ (u y) (R y)) x :=
      (hdu2.const_mul _).sub (hduR.const_mul _)
    have hdiff2 : DifferentiableAt ℝ (fun y ↦ (1 / p.Fr ^ 2) * (η y - h y)) x :=
      (hη.sub hh).const_mul _
    have hdiff_B : DifferentiableAt ℝ (fun y ↦ (1 / (2 * p.μ ^ 2)) * ‖B y‖ ^ 2) x :=
      hdB2.const_mul _
    have hdiff_gp_η2 : DifferentiableAt ℝ (fun y ↦ ‖gradPerp ψ y‖ ^ 2 / η y ^ 2) x :=
      hdiff_gp.mul ((hη.pow 2).inv hη_sq_ne)
    have hdiff_gp_den :
        DifferentiableAt ℝ (fun y ↦ ‖gradPerp ψ y‖ ^ 2 / (2 * η y ^ 2 * p.μ ^ 2)) x :=
      hdiff_gp.mul (hdiff_ηsq.inv hne_den)
    have hquot :
        grad (fun y ↦ ‖gradPerp ψ y‖ ^ 2 / (2 * η y ^ 2 * p.μ ^ 2)) x =
        (1 / (2 * p.μ ^ 2)) • grad (fun y ↦ ‖B y‖ ^ 2) x := by
      have hBnorm_eq : (fun y ↦ ‖B y‖ ^ 2) = fun y ↦ ‖gradPerp ψ y‖ ^ 2 / (η y ^ 2) := by
        ext y
        simp only [B, magFieldOfStream_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
          div_eq_inv_mul]
      have hquot_eq : (fun y ↦ ‖gradPerp ψ y‖ ^ 2 / (2 * η y ^ 2 * p.μ ^ 2)) =
          fun y ↦ (1 / (2 * p.μ ^ 2)) * (‖gradPerp ψ y‖ ^ 2 / (η y ^ 2)) := by
        ext y; ring
      rw [hBnorm_eq, hquot_eq]
      ext i; fin_cases i
      · simp only [Fin.zero_eta, grad_apply_zero, PiLp.smul_apply, smul_eq_mul]
        rw [partialX_const_mul (f := fun y ↦ ‖gradPerp ψ y‖ ^ 2 / η y ^ 2) (1 / (2 * p.μ ^ 2))
          hdiff_gp_η2]
      · simp only [Fin.mk_one, grad_apply_one, PiLp.smul_apply, smul_eq_mul]
        rw [partialY_const_mul (f := fun y ↦ ‖gradPerp ψ y‖ ^ 2 / η y ^ 2) (1 / (2 * p.μ ^ 2))
          hdiff_gp_η2]
    have hdiff_pt :
        (fun y ↦ rswStreamHamVarDerivEta p R h u η ψ y - rswHamVarDerivEta p R h u B η y) =
        fun y ↦ -(1 / (2 * p.μ ^ 2)) * ‖B y‖ ^ 2 -
          ‖gradPerp ψ y‖ ^ 2 / (2 * η y ^ 2 * p.μ ^ 2) := by
      ext y; simp [rswStreamHamVarDerivEta, rswHamVarDerivEta]; ring
    have hdiff_s : DifferentiableAt ℝ (rswStreamHamVarDerivEta p R h u η ψ) x :=
      (hdiff1.sub hdiff_gp_den).add hdiff2
    have hdiff_b : DifferentiableAt ℝ (rswHamVarDerivEta p R h u B η) x :=
      (hdiff1.add hdiff_B).add hdiff2
    ext i; fin_cases i
    · simp only [Fin.zero_eta, grad_apply_zero, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
        smul_eq_mul]
      rw [← partialX_sub hdiff_s hdiff_b, hdiff_pt,
        partialX_sub (f := fun y ↦ -(1 / (2 * p.μ ^ 2)) * ‖B y‖ ^ 2)
          (g := fun y ↦ ‖gradPerp ψ y‖ ^ 2 / (2 * η y ^ 2 * p.μ ^ 2))
          (hdB2.const_mul _) hdiff_gp_den,
        partialX_const_mul (f := fun y ↦ ‖B y‖ ^ 2) (-(1 / (2 * p.μ ^ 2))) hdB2]
      have hq0 := congrArg (fun v : Vec2 ↦ v 0) hquot
      simp only [grad_apply_zero, PiLp.smul_apply, smul_eq_mul] at hq0
      rw [hq0]; ring
    · simp only [Fin.mk_one, grad_apply_one, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
        smul_eq_mul]
      rw [← partialY_sub hdiff_s hdiff_b, hdiff_pt,
        partialY_sub (f := fun y ↦ -(1 / (2 * p.μ ^ 2)) * ‖B y‖ ^ 2)
          (g := fun y ↦ ‖gradPerp ψ y‖ ^ 2 / (2 * η y ^ 2 * p.μ ^ 2))
          (hdB2.const_mul _) hdiff_gp_den,
        partialY_const_mul (f := fun y ↦ ‖B y‖ ^ 2) (-(1 / (2 * p.μ ^ 2))) hdB2]
      have hq1 := congrArg (fun v : Vec2 ↦ v 1) hquot
      simp only [grad_apply_one, PiLp.smul_apply, smul_eq_mul] at hq1
      rw [hq1]; ring
  have hcoadj_B :
      coadjointAction2D B (rswHamVarDerivB p B η) x =
      (η x / p.μ ^ 2) • (vecAdvect B B x + (1 / 2 : ℝ) • grad (fun y ↦ ‖B y‖ ^ 2) x) := by
    have hdivB_exp : partialX η x * B x 0 + η x * partialX (fun y ↦ B y 0) x +
        (partialY η x * B x 1 + η x * partialY (fun y ↦ B y 1) x) = 0 := by
      have h1 := partialX_mul hη hB0
      have h2 := partialY_mul hη hB1
      have hd : partialX (fun y ↦ η y * B y 0) x + partialY (fun y ↦ η y * B y 1) x = 0 := by
        simpa [weightedMagDiv_def, div2_def] using hdivB
      linarith
    have hnorm_B : grad (fun y ↦ ‖B y‖ ^ 2) x =
        !₂[2 * B x 0 * partialX (fun y ↦ B y 0) x + 2 * B x 1 * partialX (fun y ↦ B y 1) x,
          2 * B x 0 * partialY (fun y ↦ B y 0) x + 2 * B x 1 * partialY (fun y ↦ B y 1) x] := by
      ext i; fin_cases i
      · simp only [Fin.zero_eta, grad_apply_zero, hB_sq_eq, Matrix.cons_val_zero]
        rw [partialX_add (f := fun y ↦ B y 0 * B y 0) (g := fun y ↦ B y 1 * B y 1)
          (hB0.mul hB0) (hB1.mul hB1), partialX_mul hB0 hB0, partialX_mul hB1 hB1]
        ring
      · simp only [Fin.mk_one, grad_apply_one, hB_sq_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [partialY_add (f := fun y ↦ B y 0 * B y 0) (g := fun y ↦ B y 1 * B y 1)
          (hB0.mul hB0) (hB1.mul hB1), partialY_mul hB0 hB0, partialY_mul hB1 hB1]
        ring
    have hδB0_eq : (fun y ↦ rswHamVarDerivB p B η y 0) = fun y ↦ (1 / p.μ ^ 2) * (η y * B y 0) := by
      ext y; simp [rswHamVarDerivB]; ring
    have hδB1_eq : (fun y ↦ rswHamVarDerivB p B η y 1) = fun y ↦ (1 / p.μ ^ 2) * (η y * B y 1) := by
      ext y; simp [rswHamVarDerivB]; ring
    ext i; fin_cases i
    · simp only [Fin.zero_eta, coadjointAction2D_apply_zero, advect_def, div2_def,
        PiLp.smul_apply, PiLp.add_apply, vecAdvect_apply_zero, hnorm_B,
        smul_eq_mul, Matrix.cons_val_zero]
      rw [hδB0_eq,
        partialX_const_mul (f := fun y ↦ η y * B y 0) (1 / p.μ ^ 2) (hη.mul hB0),
        partialY_const_mul (f := fun y ↦ η y * B y 0) (1 / p.μ ^ 2) (hη.mul hB0),
        partialX_mul hη hB0, partialY_mul hη hB0]
      simp only [rswHamVarDerivB, PiLp.smul_apply, smul_eq_mul]
      linear_combination (1 / p.μ ^ 2) * B x 0 * hdivB_exp
    · simp only [Fin.mk_one, coadjointAction2D_apply_one, advect_def, div2_def,
        PiLp.smul_apply, PiLp.add_apply, vecAdvect_apply_one, hnorm_B,
        smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hδB1_eq,
        partialX_const_mul (f := fun y ↦ η y * B y 1) (1 / p.μ ^ 2) (hη.mul hB1),
        partialY_const_mul (f := fun y ↦ η y * B y 1) (1 / p.μ ^ 2) (hη.mul hB1),
        partialX_mul hη hB1, partialY_mul hη hB1]
      simp only [rswHamVarDerivB, PiLp.smul_apply, smul_eq_mul]
      linear_combination (1 / p.μ ^ 2) * B x 1 * hdivB_exp
  have hgrad_psi : grad ψ x = -(η x • perp (B x)) := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, grad_apply_zero, PiLp.neg_apply, PiLp.smul_apply, perp_apply_zero,
        B, magFieldOfStream_def, gradPerp_apply_one, smul_eq_mul]
      field_simp [hη_ne]
    · simp only [Fin.mk_one, grad_apply_one, PiLp.neg_apply, PiLp.smul_apply, perp_apply_one,
        B, magFieldOfStream_def, gradPerp_apply_zero, smul_eq_mul]
      field_simp [hη_ne]
  have hself := vecAdvect_self_eq_curl2_perp_add_half_grad_normSq hB
  have hgrad_half : grad (fun y ↦ (1 / 2 : ℝ) * ‖B y‖ ^ 2) x =
      (1 / 2 : ℝ) • grad (fun y ↦ ‖B y‖ ^ 2) x := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, grad_apply_zero, PiLp.smul_apply, smul_eq_mul]
      exact partialX_const_mul (1 / 2 : ℝ) hdB2
    · simp only [Fin.mk_one, grad_apply_one, PiLp.smul_apply, smul_eq_mul]
      exact partialY_const_mul (1 / 2 : ℝ) hdB2
  have hstep1 :
      m_t x + coadjointAction2D u m x +
        scalarDiamond (rswStreamHamVarDerivPsi p η ψ) ψ x +
        η x • grad (rswStreamHamVarDerivEta p R h u η ψ) x =
      m_t x + coadjointAction2D u m x -
        coadjointAction2D B (rswHamVarDerivB p B η) x +
        η x • grad (rswHamVarDerivEta p R h u B η) x := by
    have hgrad_split :
        grad (rswStreamHamVarDerivEta p R h u η ψ) x =
        grad (rswHamVarDerivEta p R h u B η) x -
          (1 / p.μ ^ 2) • grad (fun y ↦ ‖B y‖ ^ 2) x := by
      have := congrArg (· + grad (rswHamVarDerivEta p R h u B η) x) hgrad_diff
      simpa [sub_add_cancel, add_comm, sub_eq_add_neg] using this
    rw [hgrad_split, hcoadj_B]
    simp only [scalarDiamond, rswStreamHamVarDerivPsi, hgrad_psi, hself, hgrad_half]
    ext i; fin_cases i <;>
      · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
        field_simp [hη_ne, p.mu_ne_zero]
        ring
  rw [hstep1, hlp, hmom_eq]

/-- Potential vorticity `q = η⁻¹(∇⊥ · u + f / Ro)` (`arXiv:2501.19171v1`, eqs. 545 & 584,
with the positive Coriolis vorticity sign matching eq. 239 and eq. 584). -/
def potentialVorticity (p : RswParams) (u : Vec2 → Vec2) (η : Vec2 → ℝ) (x : Vec2) : ℝ :=
  (η x)⁻¹ * (curl2 u x + p.f / p.Ro)

theorem potentialVorticity_def (p : RswParams) (u : Vec2 → Vec2) (η : Vec2 → ℝ) (x : Vec2) :
    potentialVorticity p u η x = (η x)⁻¹ * (curl2 u x + p.f / p.Ro) := rfl

/-- Jacobian operator `J` for `(m, ψ, η) ↦ (u, ψ, η)` (`arXiv:2501.19171v1`, eq. 553). -/
def jacTransform (m : Vec2 → Vec2) (η : Vec2 → ℝ)
    (dm : Vec2 → Vec2) (dψ dη : Vec2 → ℝ) (x : Vec2) : Vec2 × ℝ × ℝ :=
  ((η x)⁻¹ • dm x - (dη x / η x ^ 2) • m x, dψ x, dη x)

/-- Adjoint Jacobian operator `J^T` (`arXiv:2501.19171v1`, eq. 558). -/
def jacTransformAdj (m : Vec2 → Vec2) (η : Vec2 → ℝ)
    (α : Vec2 → Vec2) (β γ : Vec2 → ℝ) (x : Vec2) : Vec2 × ℝ × ℝ :=
  ((η x)⁻¹ • α x, β x, γ x - inner ℝ (m x) (α x) / η x ^ 2)

/-- Stream-function Lie–Poisson operator `𝒥_{LP}` (`arXiv:2501.19171v1`, eqs. 510 & 573). -/
def streamLiePoissonOp (m : Vec2 → Vec2) (ψ η : Vec2 → ℝ)
    (α : Vec2 → Vec2) (β γ : Vec2 → ℝ) (x : Vec2) : Vec2 × ℝ × ℝ :=
  (coadjointAction2D α m x - β x • grad ψ x + η x • grad γ x,
    advect α ψ x,
    div2 (fun y ↦ η y • α y) x)

/-- Potential-vorticity Poisson operator `𝒥_{PV}` (`arXiv:2501.19171v1`, eqs. 584 & 588). -/
def pvBracketOp (q : Vec2 → ℝ) (ψ η : Vec2 → ℝ)
    (α : Vec2 → Vec2) (β γ : Vec2 → ℝ) (x : Vec2) : Vec2 × ℝ × ℝ :=
  (q x • perp (α x) - ((η x)⁻¹ * β x) • grad ψ x + grad γ x,
    (η x)⁻¹ * inner ℝ (grad ψ x) (α x),
    div2 α x)

/-- Dellar's `4 × 4` RSW-MHD Poisson operator (`arXiv:2501.19171v1`, Remark 2.5, eq. 598),
with `B = η⁻¹ ∇⊥ ψ` so `(-B_2, B_1) = -η⁻¹ ∇ψ`. -/
def dellarPvBracketOp (q : Vec2 → ℝ) (B : Vec2 → Vec2)
    (α : Vec2 → Vec2) (β γ : Vec2 → ℝ) (x : Vec2) : Vec2 × ℝ × ℝ :=
  (!₂[-q x * α x 1 - B x 1 * β x + partialX γ x,
      q x * α x 0 + B x 0 * β x + partialY γ x],
    B x 1 * α x 0 - B x 0 * α x 1,
    div2 α x)

/-- Equivalence between `pvBracketOp` and Dellar's `4 × 4` operator `dellarPvBracketOp`
(`arXiv:2501.19171v1`, Remark 2.5, eq. 598) under `B = η⁻¹ ∇⊥ ψ`. -/
theorem pvBracketOp_eq_dellarPvBracketOp (q : Vec2 → ℝ) (ψ η : Vec2 → ℝ)
    (α : Vec2 → Vec2) (β γ : Vec2 → ℝ) (x : Vec2) :
    pvBracketOp q ψ η α β γ x =
      dellarPvBracketOp q (magFieldOfStream η ψ) α β γ x := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext i; fin_cases i <;> simp [pvBracketOp, dellarPvBracketOp, magFieldOfStream_def,
      gradPerp_def, grad_def, perp_def] <;> ring
  · simp [pvBracketOp, dellarPvBracketOp, magFieldOfStream_def, gradPerp_def, grad_def,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]; ring
  · rfl

/-- Jacobian congruence identity `J ∘ 𝒥_{LP} ∘ J^T = 𝒥_{PV}` (`arXiv:2501.19171v1`,
eqs. 566–591) transforming the stream-function Lie–Poisson operator to the potential-vorticity
bracket when `m = η(u + Ro⁻¹ R)` and `∇⊥ · R = f`. -/
theorem jac_congruence_lp_to_pv (p : RswParams) {R u : Vec2 → Vec2} {ψ η : Vec2 → ℝ}
    {α : Vec2 → Vec2} {β γ : Vec2 → ℝ} {x : Vec2}
    (hη_ne : η x ≠ 0) (hu : DifferentiableAt ℝ u x) (hR : DifferentiableAt ℝ R x)
    (hη : DifferentiableAt ℝ η x)
    (hα : DifferentiableAt ℝ α x) (hγ : DifferentiableAt ℝ γ x)
    (hcurlR : curl2 R x = p.f) :
    let m := rswMomentumMap p R u η
    let adj := jacTransformAdj m η α β γ
    let lp := streamLiePoissonOp m ψ η
      (fun y ↦ (adj y).1) (fun y ↦ (adj y).2.1) (fun y ↦ (adj y).2.2)
    jacTransform m η (fun y ↦ (lp y).1) (fun y ↦ (lp y).2.1) (fun y ↦ (lp y).2.2) x =
      pvBracketOp (potentialVorticity p u η) ψ η α β γ x := by
  intro m adj lp
  have hu0 := diffAt_coord0 hu
  have hu1 := diffAt_coord1 hu
  have hR0 := diffAt_coord0 hR
  have hR1 := diffAt_coord1 hR
  have hα0 := diffAt_coord0 hα
  have hα1 := diffAt_coord1 hα
  have hv0 : DifferentiableAt ℝ (fun y ↦ u y 0 + (1 / p.Ro) * R y 0) x :=
    hu0.add (hR0.const_mul _)
  have hv1 : DifferentiableAt ℝ (fun y ↦ u y 1 + (1 / p.Ro) * R y 1) x :=
    hu1.add (hR1.const_mul _)
  have hcurlR_exp : partialX (fun y ↦ R y 1) x - partialY (fun y ↦ R y 0) x = p.f := by
    simpa [curl2_def] using hcurlR
  have hadj0_eq : (fun y ↦ (adj y).1 0) = fun y ↦ (η y)⁻¹ * α y 0 := by
    ext y; simp [adj, jacTransformAdj]
  have hadj1_eq : (fun y ↦ (adj y).1 1) = fun y ↦ (η y)⁻¹ * α y 1 := by
    ext y; simp [adj, jacTransformAdj]
  have hm0_eq : (fun y ↦ m y 0) = fun y ↦ η y * (u y 0 + (1 / p.Ro) * R y 0) := by
    ext y; simp [m, rswMomentumMap]; ring
  have hm1_eq : (fun y ↦ m y 1) = fun y ↦ η y * (u y 1 + (1 / p.Ro) * R y 1) := by
    ext y; simp [m, rswMomentumMap]; ring
  have hadj_γ_eq : (fun y ↦ (adj y).2.2) =
      fun y ↦ γ y - ((u y 0 + (1 / p.Ro) * R y 0) * α y 0 +
        (u y 1 + (1 / p.Ro) * R y 1) * α y 1) / η y := by
    ext y
    simp only [adj, jacTransformAdj, m, rswMomentumMap, inner_smul_left,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Fin.sum_univ_two]
    by_cases hηy : η y = 0
    · simp [hηy]
    · field_simp [hηy]
  have hinv_x : partialX (fun y ↦ (η y)⁻¹) x = -(partialX η x / η x ^ 2) :=
    partialX_inv hη hη_ne
  have hinv_y : partialY (fun y ↦ (η y)⁻¹) x = -(partialY η x / η x ^ 2) :=
    partialY_inv hη hη_ne
  have hdiv_lp : (lp x).2.2 = div2 α x := by
    have h0 : partialX (fun y ↦ η y * (adj y).1 0) x = partialX (fun y ↦ α y 0) x := by
      have h1 : partialX (fun y ↦ η y * ((η y)⁻¹ * α y 0)) x =
          partialX η x * ((η x)⁻¹ * α x 0) + η x * partialX (fun y ↦ (η y)⁻¹ * α y 0) x :=
        (partialX_mul (f := η) (g := fun y ↦ (η y)⁻¹ * α y 0) hη
          ((hη.inv hη_ne).mul hα0)).trans (by ring)
      have h2 : partialX (fun y ↦ (η y)⁻¹ * α y 0) x =
          (-(partialX η x / η x ^ 2)) * α x 0 + (η x)⁻¹ * partialX (fun y ↦ α y 0) x := by
        rw [partialX_mul (f := fun y ↦ (η y)⁻¹) (g := fun y ↦ α y 0) (hη.inv hη_ne) hα0,
          hinv_x]; ring
      have h3 : (fun y ↦ η y * (adj y).1 0) = fun y ↦ η y * ((η y)⁻¹ * α y 0) := by
        ext y; simp [adj, jacTransformAdj]
      rw [h3, h1, h2]
      field_simp [hη_ne]; ring
    have h1 : partialY (fun y ↦ η y * (adj y).1 1) x = partialY (fun y ↦ α y 1) x := by
      have ha : partialY (fun y ↦ η y * ((η y)⁻¹ * α y 1)) x =
          partialY η x * ((η x)⁻¹ * α x 1) + η x * partialY (fun y ↦ (η y)⁻¹ * α y 1) x :=
        (partialY_mul (f := η) (g := fun y ↦ (η y)⁻¹ * α y 1) hη
          ((hη.inv hη_ne).mul hα1)).trans (by ring)
      have hb : partialY (fun y ↦ (η y)⁻¹ * α y 1) x =
          (-(partialY η x / η x ^ 2)) * α x 1 + (η x)⁻¹ * partialY (fun y ↦ α y 1) x := by
        rw [partialY_mul (f := fun y ↦ (η y)⁻¹) (g := fun y ↦ α y 1) (hη.inv hη_ne) hα1,
          hinv_y]; ring
      have hc : (fun y ↦ η y * (adj y).1 1) = fun y ↦ η y * ((η y)⁻¹ * α y 1) := by
        ext y; simp [adj, jacTransformAdj]
      rw [hc, ha, hb]
      field_simp [hη_ne]; ring
    simp only [lp, streamLiePoissonOp, div2_def, PiLp.smul_apply, smul_eq_mul, h0, h1]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · have hnum_diff : DifferentiableAt ℝ
        (fun y ↦ (u y 0 + (1 / p.Ro) * R y 0) * α y 0 +
          (u y 1 + (1 / p.Ro) * R y 1) * α y 1) x :=
      (hv0.mul hα0).add (hv1.mul hα1)
    have hdiv_diff : DifferentiableAt ℝ
        (fun y ↦ ((u y 0 + (1 / p.Ro) * R y 0) * α y 0 +
          (u y 1 + (1 / p.Ro) * R y 1) * α y 1) / η y) x :=
      hnum_diff.mul (hη.inv hη_ne)
    have hpx_adjγ : partialX (fun y ↦ (adj y).2.2) x =
        partialX γ x -
          (((partialX (fun y ↦ u y 0) x + (1 / p.Ro) * partialX (fun y ↦ R y 0) x) * α x 0 +
              (u x 0 + (1 / p.Ro) * R x 0) * partialX (fun y ↦ α y 0) x +
            ((partialX (fun y ↦ u y 1) x + (1 / p.Ro) * partialX (fun y ↦ R y 1) x) * α x 1 +
              (u x 1 + (1 / p.Ro) * R x 1) * partialX (fun y ↦ α y 1) x)) * η x -
            ((u x 0 + (1 / p.Ro) * R x 0) * α x 0 +
              (u x 1 + (1 / p.Ro) * R x 1) * α x 1) * partialX η x) / η x ^ 2 := by
      rw [hadj_γ_eq,
        partialX_sub (f := γ)
          (g := fun y ↦ ((u y 0 + (1 / p.Ro) * R y 0) * α y 0 +
            (u y 1 + (1 / p.Ro) * R y 1) * α y 1) / η y)
          hγ hdiv_diff,
        partialX_div hnum_diff hη hη_ne,
        partialX_add
          (f := fun y ↦ (u y 0 + (1 / p.Ro) * R y 0) * α y 0)
          (g := fun y ↦ (u y 1 + (1 / p.Ro) * R y 1) * α y 1)
          (hv0.mul hα0) (hv1.mul hα1),
        partialX_mul (f := fun y ↦ u y 0 + (1 / p.Ro) * R y 0) (g := fun y ↦ α y 0) hv0 hα0,
        partialX_mul (f := fun y ↦ u y 1 + (1 / p.Ro) * R y 1) (g := fun y ↦ α y 1) hv1 hα1,
        partialX_add (f := fun y ↦ u y 0) (g := fun y ↦ (1 / p.Ro) * R y 0)
          hu0 (hR0.const_mul _),
        partialX_add (f := fun y ↦ u y 1) (g := fun y ↦ (1 / p.Ro) * R y 1)
          hu1 (hR1.const_mul _),
        partialX_const_mul (f := fun y ↦ R y 0) (1 / p.Ro) hR0,
        partialX_const_mul (f := fun y ↦ R y 1) (1 / p.Ro) hR1]; ring
    have hpy_adjγ : partialY (fun y ↦ (adj y).2.2) x =
        partialY γ x -
          (((partialY (fun y ↦ u y 0) x + (1 / p.Ro) * partialY (fun y ↦ R y 0) x) * α x 0 +
              (u x 0 + (1 / p.Ro) * R x 0) * partialY (fun y ↦ α y 0) x +
            ((partialY (fun y ↦ u y 1) x + (1 / p.Ro) * partialY (fun y ↦ R y 1) x) * α x 1 +
              (u x 1 + (1 / p.Ro) * R x 1) * partialY (fun y ↦ α y 1) x)) * η x -
            ((u x 0 + (1 / p.Ro) * R x 0) * α x 0 +
              (u x 1 + (1 / p.Ro) * R x 1) * α x 1) * partialY η x) / η x ^ 2 := by
      rw [hadj_γ_eq,
        partialY_sub (f := γ)
          (g := fun y ↦ ((u y 0 + (1 / p.Ro) * R y 0) * α y 0 +
            (u y 1 + (1 / p.Ro) * R y 1) * α y 1) / η y)
          hγ hdiv_diff,
        partialY_div hnum_diff hη hη_ne,
        partialY_add
          (f := fun y ↦ (u y 0 + (1 / p.Ro) * R y 0) * α y 0)
          (g := fun y ↦ (u y 1 + (1 / p.Ro) * R y 1) * α y 1)
          (hv0.mul hα0) (hv1.mul hα1),
        partialY_mul (f := fun y ↦ u y 0 + (1 / p.Ro) * R y 0) (g := fun y ↦ α y 0) hv0 hα0,
        partialY_mul (f := fun y ↦ u y 1 + (1 / p.Ro) * R y 1) (g := fun y ↦ α y 1) hv1 hα1,
        partialY_add (f := fun y ↦ u y 0) (g := fun y ↦ (1 / p.Ro) * R y 0)
          hu0 (hR0.const_mul _),
        partialY_add (f := fun y ↦ u y 1) (g := fun y ↦ (1 / p.Ro) * R y 1)
          hu1 (hR1.const_mul _),
        partialY_const_mul (f := fun y ↦ R y 0) (1 / p.Ro) hR0,
        partialY_const_mul (f := fun y ↦ R y 1) (1 / p.Ro) hR1]; ring
    ext i; fin_cases i
    · simp only [Fin.zero_eta, jacTransform, pvBracketOp, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, potentialVorticity, curl2_def,
        perp_apply_zero, grad_apply_zero, hdiv_lp]
      simp only [lp, streamLiePoissonOp, coadjointAction2D_apply_zero, advect_def, div2_def,
        grad_apply_zero, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hm0_eq, hadj0_eq, hadj1_eq,
        partialX_mul (f := η) (g := fun y ↦ u y 0 + (1 / p.Ro) * R y 0) hη hv0,
        partialY_mul (f := η) (g := fun y ↦ u y 0 + (1 / p.Ro) * R y 0) hη hv0,
        partialX_mul (f := fun y ↦ (η y)⁻¹) (g := fun y ↦ α y 0) (hη.inv hη_ne) hα0,
        partialY_mul (f := fun y ↦ (η y)⁻¹) (g := fun y ↦ α y 1) (hη.inv hη_ne) hα1,
        partialX_mul (f := fun y ↦ (η y)⁻¹) (g := fun y ↦ α y 1) (hη.inv hη_ne) hα1,
        partialX_add (f := fun y ↦ u y 0) (g := fun y ↦ (1 / p.Ro) * R y 0)
          hu0 (hR0.const_mul _),
        partialY_add (f := fun y ↦ u y 0) (g := fun y ↦ (1 / p.Ro) * R y 0)
          hu0 (hR0.const_mul _),
        partialX_const_mul (f := fun y ↦ R y 0) (1 / p.Ro) hR0,
        partialY_const_mul (f := fun y ↦ R y 0) (1 / p.Ro) hR0,
        hinv_x, hinv_y, hpx_adjγ]
      simp only [adj, jacTransformAdj, m, rswMomentumMap, PiLp.smul_apply, PiLp.add_apply,
        smul_eq_mul]
      have hR_subst : partialX (fun y ↦ R y 1) x = p.f + partialY (fun y ↦ R y 0) x := by linarith
      rw [hR_subst]
      field_simp [hη_ne, p.ro_ne_zero]
      ring
    · simp only [Fin.mk_one, jacTransform, pvBracketOp, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, potentialVorticity, curl2_def,
        perp_apply_one, grad_apply_one, hdiv_lp]
      simp only [lp, streamLiePoissonOp, coadjointAction2D_apply_one, advect_def, div2_def,
        grad_apply_one, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hm1_eq, hadj0_eq, hadj1_eq,
        partialX_mul (f := η) (g := fun y ↦ u y 1 + (1 / p.Ro) * R y 1) hη hv1,
        partialY_mul (f := η) (g := fun y ↦ u y 1 + (1 / p.Ro) * R y 1) hη hv1,
        partialX_mul (f := fun y ↦ (η y)⁻¹) (g := fun y ↦ α y 0) (hη.inv hη_ne) hα0,
        partialY_mul (f := fun y ↦ (η y)⁻¹) (g := fun y ↦ α y 1) (hη.inv hη_ne) hα1,
        partialY_mul (f := fun y ↦ (η y)⁻¹) (g := fun y ↦ α y 0) (hη.inv hη_ne) hα0,
        partialX_add (f := fun y ↦ u y 1) (g := fun y ↦ (1 / p.Ro) * R y 1)
          hu1 (hR1.const_mul _),
        partialY_add (f := fun y ↦ u y 1) (g := fun y ↦ (1 / p.Ro) * R y 1)
          hu1 (hR1.const_mul _),
        partialX_const_mul (f := fun y ↦ R y 1) (1 / p.Ro) hR1,
        partialY_const_mul (f := fun y ↦ R y 1) (1 / p.Ro) hR1,
        hinv_x, hinv_y, hpy_adjγ]
      simp only [adj, jacTransformAdj, m, rswMomentumMap, PiLp.smul_apply, PiLp.add_apply,
        smul_eq_mul]
      have hR_subst : partialX (fun y ↦ R y 1) x = p.f + partialY (fun y ↦ R y 0) x := by linarith
      rw [hR_subst]
      field_simp [hη_ne, p.ro_ne_zero]
      ring
  · simp only [jacTransform, lp, streamLiePoissonOp, adj, jacTransformAdj, pvBracketOp,
      advect_def, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Fin.sum_univ_two, grad_apply_zero, grad_apply_one]
    ring
  · exact hdiv_lp

end StreamHamiltonianAndBrackets

section Casimirs

/-- Casimir integrand density `η φ₁(ψ) + η q φ₂(ψ)` for RSW-MHD (`arXiv:2501.19171v1`,
Proposition 2.1, eq. `eq:RSWMHD casimirs`). -/
def rswCasimirDensity (q ψ η : Vec2 → ℝ) (φ₁ φ₂ : ℝ → ℝ) (x : Vec2) : ℝ :=
  η x * φ₁ (ψ x) + η x * q x * φ₂ (ψ x)

/-- Potential vorticity transport equation derived from the RSW-MHD momentum and continuity
equations (`arXiv:2501.19171v1`, Proposition 2.1):
`∂_t (η q) + ∇ · (η q u) = μ⁻² ∇ · ((∇⊥ · B) B)`, where `η q = ∇⊥ · u + f / Ro`. -/
theorem rsw_pv_transport_eq (p : RswParams) {u u_t B : Vec2 → Vec2}
    {h η : Vec2 → ℝ} {x : Vec2}
    (hu : ContDiff ℝ 2 u) (hu_t : DifferentiableAt ℝ u_t x)
    (hB : ContDiff ℝ 2 B) (hη : ContDiff ℝ 2 η) (hh : ContDiff ℝ 2 h)
    (hmom : ∀ y, rswMomentumResidual p h u u_t B η y = 0) :
    let ω_t := curl2 u_t x
    let ηq := fun y ↦ curl2 u y + p.f / p.Ro
    ω_t + div2 (fun y ↦ ηq y • u y) x =
      (1 / p.μ ^ 2) * div2 (fun y ↦ curl2 B y • B y) x := by
  intro ω_t ηq
  have hu0 : ContDiff ℝ 2 (fun y ↦ u y 0) :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).contDiff.comp hu
  have hu1 : ContDiff ℝ 2 (fun y ↦ u y 1) :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).contDiff.comp hu
  have hB0 : ContDiff ℝ 2 (fun y ↦ B y 0) :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).contDiff.comp hB
  have hB1 : ContDiff ℝ 2 (fun y ↦ B y 1) :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).contDiff.comp hB
  have hu_sq_eq : (fun y ↦ ‖u y‖ ^ 2) = fun y ↦ u y 0 * u y 0 + u y 1 * u y 1 := by
    ext y; rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, sq]
  have hB_sq_eq : (fun y ↦ ‖B y‖ ^ 2) = fun y ↦ B y 0 * B y 0 + B y 1 * B y 1 := by
    ext y; rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, sq]
  let phi_u : Vec2 → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖u z‖ ^ 2 + (1 / p.Fr ^ 2) * (η z - h z)
  let phi_B : Vec2 → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖B z‖ ^ 2
  have hmom_grad : ∀ y,
      u_t y + ηq y • perp (u y) + grad phi_u y =
        (1 / p.μ ^ 2) • (curl2 B y • perp (B y) + grad phi_B y) := by
    intro y
    have h0 := hmom y
    have hu_d : DifferentiableAt ℝ u y := hu.differentiable (by norm_num) y
    have hB_d : DifferentiableAt ℝ B y := hB.differentiable (by norm_num) y
    have hη_d : DifferentiableAt ℝ η y := hη.differentiable (by norm_num) y
    have hh_d : DifferentiableAt ℝ h y := hh.differentiable (by norm_num) y
    have hu0_dy : DifferentiableAt ℝ (fun z ↦ u z 0) y := hu0.differentiable (by norm_num) y
    have hu1_dy : DifferentiableAt ℝ (fun z ↦ u z 1) y := hu1.differentiable (by norm_num) y
    have hdu2_y : DifferentiableAt ℝ (fun z ↦ ‖u z‖ ^ 2) y := by
      rw [hu_sq_eq]; exact (hu0_dy.mul hu0_dy).add (hu1_dy.mul hu1_dy)
    simp only [rswMomentumResidual_def] at h0
    rw [vecAdvect_self_eq_curl2_perp_add_half_grad_normSq hu_d,
      vecAdvect_self_eq_curl2_perp_add_half_grad_normSq hB_d] at h0
    have hg_sum : grad phi_u y =
        grad (fun z ↦ (1 / 2 : ℝ) * ‖u z‖ ^ 2) y +
          (1 / p.Fr ^ 2) • grad (fun z ↦ η z - h z) y := by
      have ha : DifferentiableAt ℝ (fun z ↦ (1 / 2 : ℝ) * ‖u z‖ ^ 2) y := hdu2_y.const_mul _
      have hb : DifferentiableAt ℝ (fun z ↦ (1 / p.Fr ^ 2) * (η z - h z)) y :=
        (hη_d.sub hh_d).const_mul _
      ext i; fin_cases i
      · simp only [Fin.zero_eta, phi_u, grad_apply_zero, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        rw [partialX_add (f := fun z ↦ (1 / 2 : ℝ) * ‖u z‖ ^ 2)
              (g := fun z ↦ (1 / p.Fr ^ 2) * (η z - h z)) ha hb,
          partialX_const_mul (f := fun z ↦ η z - h z) (1 / p.Fr ^ 2) (hη_d.sub hh_d)]
      · simp only [Fin.mk_one, phi_u, grad_apply_one, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        rw [partialY_add (f := fun z ↦ (1 / 2 : ℝ) * ‖u z‖ ^ 2)
              (g := fun z ↦ (1 / p.Fr ^ 2) * (η z - h z)) ha hb,
          partialY_const_mul (f := fun z ↦ η z - h z) (1 / p.Fr ^ 2) (hη_d.sub hh_d)]
    rw [hg_sum]
    ext i; fin_cases i
    · have hi := congrArg (fun v : Vec2 ↦ v 0) h0
      simp only [Fin.zero_eta, ηq, phi_B, PiLp.zero_apply, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul] at hi ⊢
      linarith
    · have hi := congrArg (fun v : Vec2 ↦ v 1) h0
      simp only [Fin.mk_one, ηq, phi_B, PiLp.zero_apply, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul] at hi ⊢
      linarith
  have hu_sq_c2 : ContDiff ℝ 2 (fun z ↦ ‖u z‖ ^ 2) := by
    rw [hu_sq_eq]; exact (hu0.mul hu0).add (hu1.mul hu1)
  have hB_sq_c2 : ContDiff ℝ 2 (fun z ↦ ‖B z‖ ^ 2) := by
    rw [hB_sq_eq]; exact (hB0.mul hB0).add (hB1.mul hB1)
  have hphi_u : ContDiff ℝ 2 phi_u :=
    (contDiff_const.mul hu_sq_c2).add (contDiff_const.mul (hη.sub hh))
  have hphi_B : ContDiff ℝ 2 phi_B :=
    contDiff_const.mul hB_sq_c2
  have hηq_c2 : ContDiff ℝ 1 ηq :=
    (((hu1.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).sub
      ((hu0.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)).add contDiff_const
  have hcurlB_c2 : ContDiff ℝ 1 (curl2 B) :=
    ((hB1.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).sub
      ((hB0.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)
  have hu_t0 : DifferentiableAt ℝ (fun y ↦ u_t y 0) x :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hu_t
  have hu_t1 : DifferentiableAt ℝ (fun y ↦ u_t y 1) x :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hu_t
  have hηq_d : DifferentiableAt ℝ ηq x := hηq_c2.differentiable (by norm_num) x
  have hcurlB_d : DifferentiableAt ℝ (curl2 B) x := hcurlB_c2.differentiable (by norm_num) x
  have hu0_d : DifferentiableAt ℝ (fun y ↦ u y 0) x := hu0.differentiable (by norm_num) x
  have hu1_d : DifferentiableAt ℝ (fun y ↦ u y 1) x := hu1.differentiable (by norm_num) x
  have hB0_d : DifferentiableAt ℝ (fun y ↦ B y 0) x := hB0.differentiable (by norm_num) x
  have hB1_d : DifferentiableAt ℝ (fun y ↦ B y 1) x := hB1.differentiable (by norm_num) x
  have hgu_x : DifferentiableAt ℝ (partialX phi_u) x := differentiableAt_partialX hphi_u x
  have hgu_y : DifferentiableAt ℝ (partialY phi_u) x := differentiableAt_partialY hphi_u x
  have hgB_x : DifferentiableAt ℝ (partialX phi_B) x := differentiableAt_partialX hphi_B x
  have hgB_y : DifferentiableAt ℝ (partialY phi_B) x := differentiableAt_partialY hphi_B x
  have hlhs0_eq : (fun y ↦ (u_t y + ηq y • perp (u y) + grad phi_u y) 0) =
      fun y ↦ (u_t y 0 + ηq y * (-u y 1)) + partialX phi_u y := by
    ext y; simp [perp_def, grad_def]
  have hlhs1_eq : (fun y ↦ (u_t y + ηq y • perp (u y) + grad phi_u y) 1) =
      fun y ↦ (u_t y 1 + ηq y * u y 0) + partialY phi_u y := by
    ext y; simp [perp_def, grad_def]
  have hrhs0_eq : (fun y ↦ ((1 / p.μ ^ 2) • (curl2 B y • perp (B y) + grad phi_B y)) 0) =
      fun y ↦ (1 / p.μ ^ 2) * (curl2 B y * (-B y 1) + partialX phi_B y) := by
    ext y; simp [perp_def, grad_def]; ring
  have hrhs1_eq : (fun y ↦ ((1 / p.μ ^ 2) • (curl2 B y • perp (B y) + grad phi_B y)) 1) =
      fun y ↦ (1 / p.μ ^ 2) * (curl2 B y * B y 0 + partialY phi_B y) := by
    ext y; simp [perp_def, grad_def]; ring
  have h_eq1 : partialX (fun y ↦ (u_t y + ηq y • perp (u y) + grad phi_u y) 1) x =
      partialX (fun y ↦ ((1 / p.μ ^ 2) • (curl2 B y • perp (B y) + grad phi_B y)) 1) x :=
    congrArg (fun f ↦ partialX f x) (funext fun y ↦ congrArg (fun v : Vec2 ↦ v 1) (hmom_grad y))
  have h_eq0 : partialY (fun y ↦ (u_t y + ηq y • perp (u y) + grad phi_u y) 0) x =
      partialY (fun y ↦ ((1 / p.μ ^ 2) • (curl2 B y • perp (B y) + grad phi_B y)) 0) x :=
    congrArg (fun f ↦ partialY f x) (funext fun y ↦ congrArg (fun v : Vec2 ↦ v 0) (hmom_grad y))
  rw [hlhs1_eq, hrhs1_eq] at h_eq1
  rw [hlhs0_eq, hrhs0_eq] at h_eq0
  rw [partialX_add (f := fun y ↦ u_t y 1 + ηq y * u y 0) (g := partialY phi_u)
        (hu_t1.add (hηq_d.mul hu0_d)) hgu_y,
    partialX_add (f := fun y ↦ u_t y 1) (g := fun y ↦ ηq y * u y 0)
        hu_t1 (hηq_d.mul hu0_d),
    partialX_mul (f := ηq) (g := fun y ↦ u y 0) hηq_d hu0_d,
    partialX_const_mul (f := fun y ↦ curl2 B y * B y 0 + partialY phi_B y) (1 / p.μ ^ 2)
        ((hcurlB_d.mul hB0_d).add hgB_y),
    partialX_add (f := fun y ↦ curl2 B y * B y 0) (g := partialY phi_B)
        (hcurlB_d.mul hB0_d) hgB_y,
    partialX_mul (f := curl2 B) (g := fun y ↦ B y 0) hcurlB_d hB0_d] at h_eq1
  rw [partialY_add (f := fun y ↦ u_t y 0 + ηq y * (-u y 1)) (g := partialX phi_u)
        (hu_t0.add (hηq_d.mul hu1_d.neg)) hgu_x,
    partialY_add (f := fun y ↦ u_t y 0) (g := fun y ↦ ηq y * (-u y 1))
        hu_t0 (hηq_d.mul hu1_d.neg),
    partialY_mul (f := ηq) (g := fun y ↦ -u y 1) hηq_d hu1_d.neg,
    partialY_neg (f := fun y ↦ u y 1),
    partialY_const_mul (f := fun y ↦ curl2 B y * (-B y 1) + partialX phi_B y) (1 / p.μ ^ 2)
        ((hcurlB_d.mul hB1_d.neg).add hgB_x),
    partialY_add (f := fun y ↦ curl2 B y * (-B y 1)) (g := partialX phi_B)
        (hcurlB_d.mul hB1_d.neg) hgB_x,
    partialY_mul (f := curl2 B) (g := fun y ↦ -B y 1) hcurlB_d hB1_d.neg,
    partialY_neg (f := fun y ↦ B y 1)] at h_eq0
  have h_sub := congrArg₂ (· - ·) h_eq1 h_eq0
  have hsymm_u : partialX (partialY phi_u) x = partialY (partialX phi_u) x :=
    partialX_partialY_eq hphi_u x
  have hsymm_B : partialX (partialY phi_B) x = partialY (partialX phi_B) x :=
    partialX_partialY_eq hphi_B x
  have hdiv_lhs : div2 (fun y ↦ ηq y • u y) x =
      partialX ηq x * u x 0 + ηq x * partialX (fun y ↦ u y 0) x +
      (partialY ηq x * u x 1 + ηq x * partialY (fun y ↦ u y 1) x) := by
    have h1 : partialX (fun y ↦ (ηq y • u y) 0) x =
        partialX ηq x * u x 0 + ηq x * partialX (fun y ↦ u y 0) x := by
      simpa [PiLp.smul_apply, smul_eq_mul] using (partialX_mul hηq_d hu0_d).trans (by ring)
    have h2 : partialY (fun y ↦ (ηq y • u y) 1) x =
        partialY ηq x * u x 1 + ηq x * partialY (fun y ↦ u y 1) x := by
      simpa [PiLp.smul_apply, smul_eq_mul] using (partialY_mul hηq_d hu1_d).trans (by ring)
    simp only [div2_def, h1, h2]
  have hdiv_rhs : div2 (fun y ↦ curl2 B y • B y) x =
      partialX (curl2 B) x * B x 0 + curl2 B x * partialX (fun y ↦ B y 0) x +
      (partialY (curl2 B) x * B x 1 + curl2 B x * partialY (fun y ↦ B y 1) x) := by
    have h1 : partialX (fun y ↦ (curl2 B y • B y) 0) x =
        partialX (curl2 B) x * B x 0 + curl2 B x * partialX (fun y ↦ B y 0) x := by
      simpa [PiLp.smul_apply, smul_eq_mul] using (partialX_mul hcurlB_d hB0_d).trans (by ring)
    have h2 : partialY (fun y ↦ (curl2 B y • B y) 1) x =
        partialY (curl2 B) x * B x 1 + curl2 B x * partialY (fun y ↦ B y 1) x := by
      simpa [PiLp.smul_apply, smul_eq_mul] using (partialY_mul hcurlB_d hB1_d).trans (by ring)
    simp only [div2_def, h1, h2]
  dsimp only [ω_t]
  rw [curl2_def, hdiv_lhs, hdiv_rhs]
  linear_combination h_sub - hsymm_u + (1 / p.μ ^ 2) * hsymm_B

/-- Local conservation-law form of Proposition 2.1 (`arXiv:2501.19171v1`, `prop:RSWMHS casimirs`,
eq. `eq:RSWMHD casimirs`): under the RSW-MHD equations with `B = η⁻¹ ∇⊥ ψ`, `∂_t ψ + u · ∇ψ = 0`,
and `q = η⁻¹(∇⊥ · u + f / Ro)`, the Casimir density `C_dens = η φ₁(ψ) + η q φ₂(ψ)` satisfies
`∂_t C_dens + ∇ · (C_dens u - μ⁻² φ₂(ψ) (∇⊥ · B) B) = 0`. -/
theorem rsw_casimir_conservation_flux (p : RswParams) {u u_t : Vec2 → Vec2}
    {h η η_t ψ ψ_t : Vec2 → ℝ} {φ₁ φ₂ : ℝ → ℝ} {x : Vec2}
    (hη_ne : ∀ y, η y ≠ 0)
    (hu : ContDiff ℝ 2 u) (hu_t : DifferentiableAt ℝ u_t x)
    (hη : ContDiff ℝ 2 η) (hh : ContDiff ℝ 2 h) (hψ : ContDiff ℝ 3 ψ)
    (hφ₁ : ContDiff ℝ 1 φ₁) (hφ₂ : ContDiff ℝ 1 φ₂)
    (hmom : ∀ y, rswMomentumResidual p h u u_t (magFieldOfStream η ψ) η y = 0)
    (hcont : continuityResidual η η_t u x = 0)
    (hadv_ψ : ψ_t x + advect u ψ x = 0) :
    let B := magFieldOfStream η ψ
    let ηq := fun y ↦ curl2 u y + p.f / p.Ro
    let C_dens := fun y ↦ η y * φ₁ (ψ y) + ηq y * φ₂ (ψ y)
    let C_t := η_t x * φ₁ (ψ x) + η x * (deriv φ₁ (ψ x) * ψ_t x) +
      (curl2 u_t x * φ₂ (ψ x) + ηq x * (deriv φ₂ (ψ x) * ψ_t x))
    C_t + div2 (fun y ↦ C_dens y • u y - ((1 / p.μ ^ 2) * φ₂ (ψ y) * curl2 B y) • B y) x = 0 := by
  intro B ηq C_dens C_t
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hη_d : DifferentiableAt ℝ η x := hη.differentiable (by norm_num) x
  have hψ_d : DifferentiableAt ℝ ψ x := hψ2.differentiable (by norm_num) x
  have hu0 : ContDiff ℝ 2 (fun y ↦ u y 0) :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).contDiff.comp hu
  have hu1 : ContDiff ℝ 2 (fun y ↦ u y 1) :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).contDiff.comp hu
  have hu0_d : DifferentiableAt ℝ (fun y ↦ u y 0) x := hu0.differentiable (by norm_num) x
  have hu1_d : DifferentiableAt ℝ (fun y ↦ u y 1) x := hu1.differentiable (by norm_num) x
  have hpx_c2 : ContDiff ℝ 2 (partialX ψ) :=
    (hψ.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hpy_c2 : ContDiff ℝ 2 (partialY ψ) :=
    (hψ.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hgp_eq : gradPerp ψ = fun y ↦ (-partialY ψ y) • basisX + (partialX ψ y) • basisY := by
    ext y i; fin_cases i <;> simp [gradPerp_def]
  have hgp_c2 : ContDiff ℝ 2 (gradPerp ψ) := by
    rw [hgp_eq]
    exact (hpy_c2.neg.smul contDiff_const).add (hpx_c2.smul contDiff_const)
  have hB_c2 : ContDiff ℝ 2 B := (hη.inv hη_ne).smul hgp_c2
  have hB0 : ContDiff ℝ 2 (fun y ↦ B y 0) :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).contDiff.comp hB_c2
  have hB1 : ContDiff ℝ 2 (fun y ↦ B y 1) :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).contDiff.comp hB_c2
  have hB0_d : DifferentiableAt ℝ (fun y ↦ B y 0) x := hB0.differentiable (by norm_num) x
  have hB1_d : DifferentiableAt ℝ (fun y ↦ B y 1) x := hB1.differentiable (by norm_num) x
  have hηq_c1 : ContDiff ℝ 1 ηq :=
    (((hu1.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).sub
      ((hu0.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)).add contDiff_const
  have hcurlB_c1 : ContDiff ℝ 1 (curl2 B) :=
    ((hB1.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).sub
      ((hB0.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)
  have hηq_d : DifferentiableAt ℝ ηq x := hηq_c1.differentiable (by norm_num) x
  have hcurlB_d : DifferentiableAt ℝ (curl2 B) x := hcurlB_c1.differentiable (by norm_num) x
  have hφ₁_d : DifferentiableAt ℝ φ₁ (ψ x) := hφ₁.differentiable (by norm_num) (ψ x)
  have hφ₂_d : DifferentiableAt ℝ φ₂ (ψ x) := hφ₂.differentiable (by norm_num) (ψ x)
  have hφ₁ψ_d : DifferentiableAt ℝ (fun y ↦ φ₁ (ψ y)) x := hφ₁_d.comp x hψ_d
  have hφ₂ψ_d : DifferentiableAt ℝ (fun y ↦ φ₂ (ψ y)) x := hφ₂_d.comp x hψ_d
  have hpx_φ₁ψ : partialX (fun y ↦ φ₁ (ψ y)) x = deriv φ₁ (ψ x) * partialX ψ x := by
    have hd : HasDerivAt φ₁ (deriv φ₁ (ψ x)) (ψ x) := hφ₁_d.hasDerivAt
    have hf : HasFDerivAt (fun y ↦ φ₁ (ψ y)) (deriv φ₁ (ψ x) • fderiv ℝ ψ x) x :=
      hd.comp_hasFDerivAt x hψ_d.hasFDerivAt
    simp [partialX_def, hf.fderiv]
  have hpy_φ₁ψ : partialY (fun y ↦ φ₁ (ψ y)) x = deriv φ₁ (ψ x) * partialY ψ x := by
    have hd : HasDerivAt φ₁ (deriv φ₁ (ψ x)) (ψ x) := hφ₁_d.hasDerivAt
    have hf : HasFDerivAt (fun y ↦ φ₁ (ψ y)) (deriv φ₁ (ψ x) • fderiv ℝ ψ x) x :=
      hd.comp_hasFDerivAt x hψ_d.hasFDerivAt
    simp [partialY_def, hf.fderiv]
  have hpx_φ₂ψ : partialX (fun y ↦ φ₂ (ψ y)) x = deriv φ₂ (ψ x) * partialX ψ x := by
    have hd : HasDerivAt φ₂ (deriv φ₂ (ψ x)) (ψ x) := hφ₂_d.hasDerivAt
    have hf : HasFDerivAt (fun y ↦ φ₂ (ψ y)) (deriv φ₂ (ψ x) • fderiv ℝ ψ x) x :=
      hd.comp_hasFDerivAt x hψ_d.hasFDerivAt
    simp [partialX_def, hf.fderiv]
  have hpy_φ₂ψ : partialY (fun y ↦ φ₂ (ψ y)) x = deriv φ₂ (ψ x) * partialY ψ x := by
    have hd : HasDerivAt φ₂ (deriv φ₂ (ψ x)) (ψ x) := hφ₂_d.hasDerivAt
    have hf : HasFDerivAt (fun y ↦ φ₂ (ψ y)) (deriv φ₂ (ψ x) • fderiv ℝ ψ x) x :=
      hd.comp_hasFDerivAt x hψ_d.hasFDerivAt
    simp [partialY_def, hf.fderiv]
  have hpv : curl2 u_t x + div2 (fun y ↦ ηq y • u y) x =
      (1 / p.μ ^ 2) * div2 (fun y ↦ curl2 B y • B y) x :=
    rsw_pv_transport_eq p hu hu_t hB_c2 hη hh hmom
  have hcont_exp : η_t x + (partialX η x * u x 0 + η x * partialX (fun y ↦ u y 0) x +
      (partialY η x * u x 1 + η x * partialY (fun y ↦ u y 1) x)) = 0 := by
    have h1 : partialX (fun y ↦ η y * u y 0) x =
        partialX η x * u x 0 + η x * partialX (fun y ↦ u y 0) x :=
      (partialX_mul hη_d hu0_d).trans (by ring)
    have h2 : partialY (fun y ↦ η y * u y 1) x =
        partialY η x * u x 1 + η x * partialY (fun y ↦ u y 1) x :=
      (partialY_mul hη_d hu1_d).trans (by ring)
    simpa [continuityResidual_def, div2_def, PiLp.smul_apply, smul_eq_mul, h1, h2] using hcont
  have hpv_exp : curl2 u_t x +
      (partialX ηq x * u x 0 + ηq x * partialX (fun y ↦ u y 0) x +
        (partialY ηq x * u x 1 + ηq x * partialY (fun y ↦ u y 1) x)) =
      (1 / p.μ ^ 2) *
        (partialX (curl2 B) x * B x 0 + curl2 B x * partialX (fun y ↦ B y 0) x +
          (partialY (curl2 B) x * B x 1 + curl2 B x * partialY (fun y ↦ B y 1) x)) := by
    have h1 : partialX (fun y ↦ ηq y * u y 0) x =
        partialX ηq x * u x 0 + ηq x * partialX (fun y ↦ u y 0) x :=
      (partialX_mul hηq_d hu0_d).trans (by ring)
    have h2 : partialY (fun y ↦ ηq y * u y 1) x =
        partialY ηq x * u x 1 + ηq x * partialY (fun y ↦ u y 1) x :=
      (partialY_mul hηq_d hu1_d).trans (by ring)
    have h3 : partialX (fun y ↦ curl2 B y * B y 0) x =
        partialX (curl2 B) x * B x 0 + curl2 B x * partialX (fun y ↦ B y 0) x :=
      (partialX_mul hcurlB_d hB0_d).trans (by ring)
    have h4 : partialY (fun y ↦ curl2 B y * B y 1) x =
        partialY (curl2 B) x * B x 1 + curl2 B x * partialY (fun y ↦ B y 1) x :=
      (partialY_mul hcurlB_d hB1_d).trans (by ring)
    simpa [div2_def, PiLp.smul_apply, smul_eq_mul, h1, h2, h3, h4] using hpv
  have hadv_exp : ψ_t x + (u x 0 * partialX ψ x + u x 1 * partialY ψ x) = 0 := by
    simpa [advect_def, grad_def] using hadv_ψ
  have hB_orth : B x 0 * partialX ψ x + B x 1 * partialY ψ x = 0 := by
    simp only [B, magFieldOfStream_def, gradPerp_apply_zero, gradPerp_apply_one,
      PiLp.smul_apply, smul_eq_mul]
    ring
  have hf0_eq :
      (fun y ↦ (C_dens y • u y - ((1 / p.μ ^ 2) * φ₂ (ψ y) * curl2 B y) • B y) 0) =
      fun y ↦ ((η y * φ₁ (ψ y)) * u y 0 + (ηq y * φ₂ (ψ y)) * u y 0) -
        ((1 / p.μ ^ 2) * (φ₂ (ψ y) * (curl2 B y * B y 0))) := by
    ext y; simp [C_dens]; ring
  have hf1_eq :
      (fun y ↦ (C_dens y • u y - ((1 / p.μ ^ 2) * φ₂ (ψ y) * curl2 B y) • B y) 1) =
      fun y ↦ ((η y * φ₁ (ψ y)) * u y 1 + (ηq y * φ₂ (ψ y)) * u y 1) -
        ((1 / p.μ ^ 2) * (φ₂ (ψ y) * (curl2 B y * B y 1))) := by
    ext y; simp [C_dens]; ring
  have hpx_f0 :
      partialX (fun y ↦ (C_dens y • u y - ((1 / p.μ ^ 2) * φ₂ (ψ y) * curl2 B y) • B y) 0) x =
      ((partialX η x * φ₁ (ψ x) + η x * (deriv φ₁ (ψ x) * partialX ψ x)) * u x 0 +
        (η x * φ₁ (ψ x)) * partialX (fun y ↦ u y 0) x +
        ((partialX ηq x * φ₂ (ψ x) + ηq x * (deriv φ₂ (ψ x) * partialX ψ x)) * u x 0 +
          (ηq x * φ₂ (ψ x)) * partialX (fun y ↦ u y 0) x)) -
      (1 / p.μ ^ 2) * ((deriv φ₂ (ψ x) * partialX ψ x) * (curl2 B x * B x 0) +
        φ₂ (ψ x) * (partialX (curl2 B) x * B x 0 + curl2 B x * partialX (fun y ↦ B y 0) x)) := by
    rw [hf0_eq,
      partialX_sub
        (f := fun y ↦ (η y * φ₁ (ψ y)) * u y 0 + (ηq y * φ₂ (ψ y)) * u y 0)
        (g := fun y ↦ (1 / p.μ ^ 2) * (φ₂ (ψ y) * (curl2 B y * B y 0)))
        (((hη_d.mul hφ₁ψ_d).mul hu0_d).add ((hηq_d.mul hφ₂ψ_d).mul hu0_d))
        ((hφ₂ψ_d.mul (hcurlB_d.mul hB0_d)).const_mul _),
      partialX_add
        (f := fun y ↦ (η y * φ₁ (ψ y)) * u y 0)
        (g := fun y ↦ (ηq y * φ₂ (ψ y)) * u y 0)
        ((hη_d.mul hφ₁ψ_d).mul hu0_d) ((hηq_d.mul hφ₂ψ_d).mul hu0_d),
      partialX_mul (f := fun y ↦ η y * φ₁ (ψ y)) (g := fun y ↦ u y 0)
        (hη_d.mul hφ₁ψ_d) hu0_d,
      partialX_mul (f := η) (g := fun y ↦ φ₁ (ψ y)) hη_d hφ₁ψ_d,
      partialX_mul (f := fun y ↦ ηq y * φ₂ (ψ y)) (g := fun y ↦ u y 0)
        (hηq_d.mul hφ₂ψ_d) hu0_d,
      partialX_mul (f := ηq) (g := fun y ↦ φ₂ (ψ y)) hηq_d hφ₂ψ_d,
      partialX_const_mul (f := fun y ↦ φ₂ (ψ y) * (curl2 B y * B y 0)) (1 / p.μ ^ 2)
        (hφ₂ψ_d.mul (hcurlB_d.mul hB0_d)),
      partialX_mul (f := fun y ↦ φ₂ (ψ y)) (g := fun y ↦ curl2 B y * B y 0)
        hφ₂ψ_d (hcurlB_d.mul hB0_d),
      partialX_mul (f := curl2 B) (g := fun y ↦ B y 0) hcurlB_d hB0_d,
      hpx_φ₁ψ, hpx_φ₂ψ]
    ring
  have hpy_f1 :
      partialY (fun y ↦ (C_dens y • u y - ((1 / p.μ ^ 2) * φ₂ (ψ y) * curl2 B y) • B y) 1) x =
      ((partialY η x * φ₁ (ψ x) + η x * (deriv φ₁ (ψ x) * partialY ψ x)) * u x 1 +
        (η x * φ₁ (ψ x)) * partialY (fun y ↦ u y 1) x +
        ((partialY ηq x * φ₂ (ψ x) + ηq x * (deriv φ₂ (ψ x) * partialY ψ x)) * u x 1 +
          (ηq x * φ₂ (ψ x)) * partialY (fun y ↦ u y 1) x)) -
      (1 / p.μ ^ 2) * ((deriv φ₂ (ψ x) * partialY ψ x) * (curl2 B x * B x 1) +
        φ₂ (ψ x) * (partialY (curl2 B) x * B x 1 + curl2 B x * partialY (fun y ↦ B y 1) x)) := by
    rw [hf1_eq,
      partialY_sub
        (f := fun y ↦ (η y * φ₁ (ψ y)) * u y 1 + (ηq y * φ₂ (ψ y)) * u y 1)
        (g := fun y ↦ (1 / p.μ ^ 2) * (φ₂ (ψ y) * (curl2 B y * B y 1)))
        (((hη_d.mul hφ₁ψ_d).mul hu1_d).add ((hηq_d.mul hφ₂ψ_d).mul hu1_d))
        ((hφ₂ψ_d.mul (hcurlB_d.mul hB1_d)).const_mul _),
      partialY_add
        (f := fun y ↦ (η y * φ₁ (ψ y)) * u y 1)
        (g := fun y ↦ (ηq y * φ₂ (ψ y)) * u y 1)
        ((hη_d.mul hφ₁ψ_d).mul hu1_d) ((hηq_d.mul hφ₂ψ_d).mul hu1_d),
      partialY_mul (f := fun y ↦ η y * φ₁ (ψ y)) (g := fun y ↦ u y 1)
        (hη_d.mul hφ₁ψ_d) hu1_d,
      partialY_mul (f := η) (g := fun y ↦ φ₁ (ψ y)) hη_d hφ₁ψ_d,
      partialY_mul (f := fun y ↦ ηq y * φ₂ (ψ y)) (g := fun y ↦ u y 1)
        (hηq_d.mul hφ₂ψ_d) hu1_d,
      partialY_mul (f := ηq) (g := fun y ↦ φ₂ (ψ y)) hηq_d hφ₂ψ_d,
      partialY_const_mul (f := fun y ↦ φ₂ (ψ y) * (curl2 B y * B y 1)) (1 / p.μ ^ 2)
        (hφ₂ψ_d.mul (hcurlB_d.mul hB1_d)),
      partialY_mul (f := fun y ↦ φ₂ (ψ y)) (g := fun y ↦ curl2 B y * B y 1)
        hφ₂ψ_d (hcurlB_d.mul hB1_d),
      partialY_mul (f := curl2 B) (g := fun y ↦ B y 1) hcurlB_d hB1_d,
      hpy_φ₁ψ, hpy_φ₂ψ]
    ring
  simp only [C_t, div2_def, hpx_f0, hpy_f1]
  linear_combination
    φ₁ (ψ x) * hcont_exp +
    φ₂ (ψ x) * hpv_exp +
    (η x * deriv φ₁ (ψ x) + ηq x * deriv φ₂ (ψ x)) * hadv_exp -
    (1 / p.μ ^ 2) * deriv φ₂ (ψ x) * curl2 B x * hB_orth

end Casimirs

end Papers.arxiv_2501_19171
