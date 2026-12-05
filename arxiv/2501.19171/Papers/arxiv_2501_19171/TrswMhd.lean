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

public import Papers.arxiv_2501_19171.RswMhdHamiltonian
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Thermal Rotating Shallow Water Magnetohydrodynamics (TRSW-MHD)

This module formalizes Section 3 (`TRSW-MHD-sec`) of Holm, Hu, and Street (`arXiv:2501.19171v1`),
covering:
- the non-dimensional TRSW-MHD momentum and advection equations (`eq:TRSWMHD-VC` through
  `eqn:advection-gamma-TVC`) and reduction to RSW-MHD at zero stratification `𝔰 = 0`;
- the TRSW-MHD Lagrangian (`eqn:TRSW-MHD-action`), variational derivatives (`eqs. 684–691`),
  and Euler–Poincaré equation (`TRSW-EPmotion`, eq. 723);
- the TRSW-MHD Kelvin–Noether circulation theorem (`Remark 3.1`, `TRSW-KNthm`, eq. 731);
- the Legendre-transformed Hamiltonian (`TRSW-MHD-Ham`, eq. 749), Lie–Poisson brackets in both
  magnetic-field (`eq:TRSW-MHD LP B bracket`, eq. 765) and magnetic-stream-function (`Remark 3.2`,
  eq. 797) representations;
- Proposition 3.1 (`main.tex:777–785`): exact potential vorticity transport with baroclinic
  source `(𝔰 / (2 Fr²)) ∇⊥(η - 2 h) · ∇b`, unconditional conservation of `∫ η(φ₁(ψ) + Φ(b))`,
  and the exact source balance for `∫ η q (φ₂(ψ) + Γ(b))`.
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

section TrswEquationsAndVariational

/-- Non-dimensional parameters for Thermal Rotating Shallow Water MHD (`arXiv:2501.19171v1`,
Section 3, eq. 652), extending `RswParams` with the stratification parameter `s = 𝔰`. -/
structure TrswParams extends RswParams where
  /-- Stratification parameter `𝔰`. -/
  s : ℝ

/-- Non-dimensional TRSW-MHD momentum residual (`arXiv:2501.19171v1`, eq. 652):
`∂_t u + u · ∇u + Ro⁻¹ (∇⊥ · R) u⊥ + Fr⁻² (1 + 𝔰 b) ∇(η - h) + (𝔰 / (2 Fr²)) η ∇b - μ⁻² B · ∇B`. -/
def trswMomentumResidual (p : TrswParams) (R : Vec2 → Vec2) (h : Vec2 → ℝ)
    (u u_t B : Vec2 → Vec2) (η b : Vec2 → ℝ) (x : Vec2) : Vec2 :=
  u_t x + vecAdvect u u x + ((1 / p.Ro) * curl2 R x) • perp (u x) +
    ((1 + p.s * b x) / p.Fr ^ 2) • grad (fun y ↦ η y - h y) x +
    ((p.s / (2 * p.Fr ^ 2)) * η x) • grad b x -
    (1 / p.μ ^ 2) • vecAdvect B B x

theorem trswMomentumResidual_def (p : TrswParams) (R : Vec2 → Vec2) (h : Vec2 → ℝ)
    (u u_t B : Vec2 → Vec2) (η b : Vec2 → ℝ) (x : Vec2) :
    trswMomentumResidual p R h u u_t B η b x =
      u_t x + vecAdvect u u x + ((1 / p.Ro) * curl2 R x) • perp (u x) +
        ((1 + p.s * b x) / p.Fr ^ 2) • grad (fun y ↦ η y - h y) x +
        ((p.s / (2 * p.Fr ^ 2)) * η x) • grad b x -
        (1 / p.μ ^ 2) • vecAdvect B B x := rfl

/-- Material advection residual for buoyancy `b` (`arXiv:2501.19171v1`, eq. 663):
`∂_t b + u · ∇b`. -/
def buoyancyAdvectionResidual (u : Vec2 → Vec2) (b b_t : Vec2 → ℝ) (x : Vec2) : ℝ :=
  b_t x + advect u b x

theorem buoyancyAdvectionResidual_def (u : Vec2 → Vec2) (b b_t : Vec2 → ℝ) (x : Vec2) :
    buoyancyAdvectionResidual u b b_t x = b_t x + advect u b x := rfl

/-- At zero stratification `𝔰 = 0` and `∇⊥ · R = f`, the TRSW-MHD momentum equation reduces
identically to the RSW-MHD momentum equation (`arXiv:2501.19171v1`, eqs. 239 & 652). -/
theorem trswMomentumResidual_zero_stratification (p : TrswParams) (hs : p.s = 0)
    {R : Vec2 → Vec2} {h : Vec2 → ℝ} {u u_t B : Vec2 → Vec2} {η b : Vec2 → ℝ} {x : Vec2}
    (hcurlR : curl2 R x = p.f) :
    trswMomentumResidual p R h u u_t B η b x =
      rswMomentumResidual p.toRswParams h u u_t B η x := by
  simp only [trswMomentumResidual, rswMomentumResidual_def, hs, hcurlR]
  ext i; fin_cases i <;>
    · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring

/-- Non-dimensional TRSW-MHD Lagrangian density (`arXiv:2501.19171v1`, eq. 677):
`((1/2)|u|² + Ro⁻¹ (u · R) - (2 μ²)⁻¹ |B|²) η - ((1 + 𝔰 b) / (2 Fr²)) (η² - 2 η h)`. -/
def trswLagrangianDensity (p : TrswParams) (R : Vec2 → Vec2) (h : Vec2 → ℝ)
    (u B : Vec2 → Vec2) (η b : Vec2 → ℝ) (x : Vec2) : ℝ :=
  ((1 / 2) * ‖u x‖ ^ 2 + (1 / p.Ro) * inner ℝ (u x) (R x) -
      (1 / (2 * p.μ ^ 2)) * ‖B x‖ ^ 2) * η x -
    ((1 + p.s * b x) / (2 * p.Fr ^ 2)) * (η x ^ 2 - 2 * η x * h x)

/-- Variational derivative `δℓ / δu = η(u + Ro⁻¹ R)` (`arXiv:2501.19171v1`, eq. 684). -/
def trswVarDerivU (p : TrswParams) (R u : Vec2 → Vec2) (η : Vec2 → ℝ) (x : Vec2) : Vec2 :=
  η x • (u x + (1 / p.Ro) • R x)

/-- Variational derivative `δℓ / δη` (`arXiv:2501.19171v1`, eq. 686). -/
def trswVarDerivEta (p : TrswParams) (R : Vec2 → Vec2) (h : Vec2 → ℝ)
    (u B : Vec2 → Vec2) (η b : Vec2 → ℝ) (x : Vec2) : ℝ :=
  (1 / 2) * ‖u x‖ ^ 2 + (1 / p.Ro) * inner ℝ (u x) (R x) -
    (1 / (2 * p.μ ^ 2)) * ‖B x‖ ^ 2 -
    ((1 + p.s * b x) / p.Fr ^ 2) * (η x - h x)

/-- Variational derivative `δℓ / δB = -μ⁻² η B` (`arXiv:2501.19171v1`, eq. 688). -/
def trswVarDerivB (p : TrswParams) (B : Vec2 → Vec2) (η : Vec2 → ℝ) (x : Vec2) : Vec2 :=
  -(η x / p.μ ^ 2) • B x

/-- Variational derivative `δℓ / δb = -(𝔰 / (2 Fr²)) η (η - 2 h)`
(`arXiv:2501.19171v1`, eq. 690). -/
def trswVarDerivBuoyancy (p : TrswParams) (h η : Vec2 → ℝ) (x : Vec2) : ℝ :=
  -((p.s / (2 * p.Fr ^ 2)) * η x * (η x - 2 * h x))

/-- Directional derivative of `trswLagrangianDensity` along `(δu, δB, δη, δb)` matching the
variational derivatives in `arXiv:2501.19171v1`, eqs. 684–691. -/
theorem hasDerivAt_trswLagrangianDensity (p : TrswParams) {R u B δu δB : Vec2 → Vec2}
    {h η b δη δb : Vec2 → ℝ} {x : Vec2} :
    HasDerivAt
      (fun ε : ℝ ↦
        trswLagrangianDensity p R h
          (fun y ↦ u y + ε • δu y) (fun y ↦ B y + ε • δB y)
          (fun y ↦ η y + ε * δη y) (fun y ↦ b y + ε * δb y) x)
      (inner ℝ (trswVarDerivU p R u η x) (δu x) +
        inner ℝ (trswVarDerivB p B η x) (δB x) +
        trswVarDerivEta p R h u B η b x * δη x +
        trswVarDerivBuoyancy p h η x * δb x) 0 := by
  have hid := hasDerivAt_id (0 : ℝ)
  have h1 : HasDerivAt (fun ε : ℝ ↦ (1 / 2) * ‖u x + ε • δu x‖ ^ 2)
      (inner ℝ (u x) (δu x)) 0 := by
    have hn : HasDerivAt (fun ε : ℝ ↦ ‖u x + ε • δu x‖ ^ 2) (2 * inner ℝ (u x) (δu x)) 0 := by
      have heq : (fun ε : ℝ ↦ ‖u x + ε • δu x‖ ^ 2) =
          ((fun _ ↦ ‖u x‖ ^ 2) + fun ε : ℝ ↦ (2 * inner ℝ (u x) (δu x)) * id ε) +
            fun ε : ℝ ↦ ‖δu x‖ ^ 2 * (id ^ 2) ε := by
        ext ε
        rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (δu x) (u x)]
        simp only [Pi.add_apply, id_eq, Pi.pow_apply, RCLike.conj_to_real]
        ring
      have hd := ((hasDerivAt_const 0 (‖u x‖ ^ 2)).add
        (hid.const_mul (2 * inner ℝ (u x) (δu x)))).add ((hid.pow 2).const_mul (‖δu x‖ ^ 2))
      rw [heq]
      convert hd using 1
      simp
    have hmul := hn.const_mul (1 / 2 : ℝ)
    have hsimp : (1 / 2 : ℝ) * (2 * inner ℝ (u x) (δu x)) = inner ℝ (u x) (δu x) := by ring
    rwa [hsimp] at hmul
  have h2 : HasDerivAt (fun ε : ℝ ↦ (1 / p.Ro) * inner ℝ (u x + ε • δu x) (R x))
      ((1 / p.Ro) * inner ℝ (δu x) (R x)) 0 := by
    have hin : HasDerivAt (fun ε : ℝ ↦ inner ℝ (u x + ε • δu x) (R x))
        (inner ℝ (δu x) (R x)) 0 := by
      have heq : (fun ε : ℝ ↦ inner ℝ (u x + ε • δu x) (R x)) =
          (fun _ ↦ inner ℝ (u x) (R x)) + fun ε : ℝ ↦ id ε * inner ℝ (δu x) (R x) := by
        ext ε; simp [inner_add_left, inner_smul_left]
      rw [heq]
      convert (hasDerivAt_const 0 (inner ℝ (u x) (R x))).add
        (hid.mul_const (inner ℝ (δu x) (R x))) using 1
      simp
    simpa using hin.const_mul (1 / p.Ro)
  have h3 : HasDerivAt (fun ε : ℝ ↦ (1 / (2 * p.μ ^ 2)) * ‖B x + ε • δB x‖ ^ 2)
      ((1 / p.μ ^ 2) * inner ℝ (B x) (δB x)) 0 := by
    have hn : HasDerivAt (fun ε : ℝ ↦ ‖B x + ε • δB x‖ ^ 2) (2 * inner ℝ (B x) (δB x)) 0 := by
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
    have hmul := hn.const_mul (1 / (2 * p.μ ^ 2))
    have hsimp : (1 / (2 * p.μ ^ 2)) * (2 * inner ℝ (B x) (δB x)) =
        (1 / p.μ ^ 2) * inner ℝ (B x) (δB x) := by ring
    rwa [hsimp] at hmul
  have hη_at : HasDerivAt (fun ε : ℝ ↦ η x + ε * δη x) (δη x) 0 := by
    have heq : (fun ε : ℝ ↦ η x + ε * δη x) =
        (fun _ ↦ η x) + fun ε : ℝ ↦ id ε * δη x := by ext ε; simp
    rw [heq]
    convert (hasDerivAt_const 0 (η x)).add (hid.mul_const (δη x)) using 1
    simp
  have hkin := ((h1.add h2).sub h3).mul hη_at
  have hpot_fac : HasDerivAt (fun ε : ℝ ↦ (1 + p.s * (b x + ε * δb x)) / (2 * p.Fr ^ 2))
      ((p.s * δb x) / (2 * p.Fr ^ 2)) 0 := by
    have heq : (fun ε : ℝ ↦ (1 + p.s * (b x + ε * δb x)) / (2 * p.Fr ^ 2)) =
        (fun _ ↦ (1 + p.s * b x) / (2 * p.Fr ^ 2)) +
          fun ε : ℝ ↦ id ε * ((p.s * δb x) / (2 * p.Fr ^ 2)) := by
      ext ε; simp; ring
    rw [heq]
    convert (hasDerivAt_const 0 ((1 + p.s * b x) / (2 * p.Fr ^ 2))).add
      (hid.mul_const ((p.s * δb x) / (2 * p.Fr ^ 2))) using 1
    simp
  have hpot_quad : HasDerivAt (fun ε : ℝ ↦ (η x + ε * δη x) ^ 2 - 2 * (η x + ε * δη x) * h x)
      (2 * η x * δη x - 2 * δη x * h x) 0 := by
    have hsq : HasDerivAt (fun ε : ℝ ↦ (η x + ε * δη x) ^ 2) (2 * η x * δη x) 0 := by
      have heq : (fun ε : ℝ ↦ (η x + ε * δη x) ^ 2) =
          ((fun _ ↦ η x ^ 2) + fun ε : ℝ ↦ (2 * η x * δη x) * id ε) +
            fun ε : ℝ ↦ δη x ^ 2 * (id ^ 2) ε := by
        ext ε; simp; ring
      rw [heq]
      convert ((hasDerivAt_const 0 (η x ^ 2)).add
        (hid.const_mul (2 * η x * δη x))).add ((hid.pow 2).const_mul (δη x ^ 2)) using 1
      simp
    have hlin : HasDerivAt (fun ε : ℝ ↦ 2 * (η x + ε * δη x) * h x) (2 * δη x * h x) 0 := by
      have heq : (fun ε : ℝ ↦ 2 * (η x + ε * δη x) * h x) =
          (fun _ ↦ 2 * η x * h x) + fun ε : ℝ ↦ id ε * (2 * δη x * h x) := by
        ext ε; simp; ring
      rw [heq]
      convert (hasDerivAt_const 0 (2 * η x * h x)).add
        (hid.mul_const (2 * δη x * h x)) using 1
      simp
    exact hsq.sub hlin
  have hdiff := hkin.sub (hpot_fac.mul hpot_quad)
  simp only [Pi.sub_apply, Pi.add_apply, zero_smul, zero_mul, add_zero] at hdiff
  have hval :
      ((inner ℝ (u x) (δu x) + (1 / p.Ro) * inner ℝ (δu x) (R x) -
          (1 / p.μ ^ 2) * inner ℝ (B x) (δB x)) * η x +
        ((1 / 2) * ‖u x‖ ^ 2 + (1 / p.Ro) * inner ℝ (u x) (R x) -
          (1 / (2 * p.μ ^ 2)) * ‖B x‖ ^ 2) * δη x) -
      (((p.s * δb x) / (2 * p.Fr ^ 2)) * (η x ^ 2 - 2 * η x * h x) +
        ((1 + p.s * b x) / (2 * p.Fr ^ 2)) * (2 * η x * δη x - 2 * δη x * h x)) =
      inner ℝ (trswVarDerivU p R u η x) (δu x) +
        inner ℝ (trswVarDerivB p B η x) (δB x) +
        trswVarDerivEta p R h u B η b x * δη x +
        trswVarDerivBuoyancy p h η x * δb x := by
    simp only [trswVarDerivU, trswVarDerivB, trswVarDerivEta, trswVarDerivBuoyancy,
      inner_smul_left, inner_add_left, RCLike.conj_to_real, real_inner_comm (R x) (δu x)]
    ring
  rwa [hval] at hdiff

/-- TRSW-MHD Euler–Poincaré equation residual (`arXiv:2501.19171v1`, eq. 723):
`(∂_t + ℒ_u)(u + Ro⁻¹ R) - ∇(δℓ/δη) - μ⁻² ℒ_B B♭ + η⁻¹ (δℓ/δb) ∇b`. -/
def trswEulerPoincareResidual (p : TrswParams) (R : Vec2 → Vec2) (h : Vec2 → ℝ)
    (u u_t B : Vec2 → Vec2) (η b : Vec2 → ℝ) (x : Vec2) : Vec2 :=
  let v := fun y ↦ u y + (1 / p.Ro) • R y
  (u_t x + curl2 v x • perp (u x) + grad (fun y ↦ inner ℝ (u y) (v y)) x) -
    grad (trswVarDerivEta p R h u B η b) x -
    (1 / p.μ ^ 2) • (vecAdvect B B x +
      (B x 0 • grad (fun y ↦ B y 0) x + B x 1 • grad (fun y ↦ B y 1) x)) +
    ((η x)⁻¹ * trswVarDerivBuoyancy p h η x) • grad b x

/-- Equivalence of the TRSW-MHD Euler–Poincaré equation (`arXiv:2501.19171v1`, eq. 723)
and the vector-calculus momentum equation (`eq. 652`) when `η(x) ≠ 0`. -/
theorem trswEulerPoincare_eq_momentumResidual (p : TrswParams) {R : Vec2 → Vec2} {h : Vec2 → ℝ}
    {u u_t B : Vec2 → Vec2} {η b : Vec2 → ℝ} {x : Vec2}
    (hη_ne : η x ≠ 0) (hu : DifferentiableAt ℝ u x) (hR : DifferentiableAt ℝ R x)
    (hB : DifferentiableAt ℝ B x) (hη : DifferentiableAt ℝ η x)
    (hh : DifferentiableAt ℝ h x) (hb : DifferentiableAt ℝ b x) :
    trswEulerPoincareResidual p R h u u_t B η b x =
      trswMomentumResidual p R h u u_t B η b x := by
  have hu0 : DifferentiableAt ℝ (fun y ↦ u y 0) x :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hu
  have hu1 : DifferentiableAt ℝ (fun y ↦ u y 1) x :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hu
  have hR0 : DifferentiableAt ℝ (fun y ↦ R y 0) x :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hR
  have hR1 : DifferentiableAt ℝ (fun y ↦ R y 1) x :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hR
  have hB0 : DifferentiableAt ℝ (fun y ↦ B y 0) x :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hB
  have hB1 : DifferentiableAt ℝ (fun y ↦ B y 1) x :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hB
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
  have hv_eq : (fun y ↦ inner ℝ (u y) (u y + (1 / p.Ro) • R y)) =
      fun y ↦ ‖u y‖ ^ 2 + (1 / p.Ro) * inner ℝ (u y) (R y) := by
    ext y
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have hcurl_v : curl2 (fun y ↦ u y + (1 / p.Ro) • R y) x =
      curl2 u x + (1 / p.Ro) * curl2 R x := by
    simp only [curl2_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [partialX_add (f := fun y ↦ u y 1) (g := fun y ↦ (1 / p.Ro) * R y 1)
          hu1 (hR1.const_mul _),
        partialY_add (f := fun y ↦ u y 0) (g := fun y ↦ (1 / p.Ro) * R y 0)
          hu0 (hR0.const_mul _),
        partialX_const_mul (f := fun y ↦ R y 1) (1 / p.Ro) hR1,
        partialY_const_mul (f := fun y ↦ R y 0) (1 / p.Ro) hR0]
    ring
  have hgrad_B_half : grad (fun y ↦ (1 / 2 : ℝ) * ‖B y‖ ^ 2) x =
      B x 0 • grad (fun y ↦ B y 0) x + B x 1 • grad (fun y ↦ B y 1) x := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, grad_apply_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [partialX_const_mul (f := fun y ↦ ‖B y‖ ^ 2) (1 / 2 : ℝ) hdB2]
      simp only [hB_sq_eq]
      rw [partialX_add (f := fun y ↦ B y 0 * B y 0) (g := fun y ↦ B y 1 * B y 1)
            (hB0.mul hB0) (hB1.mul hB1),
          partialX_mul (f := fun y ↦ B y 0) hB0 hB0,
          partialX_mul (f := fun y ↦ B y 1) hB1 hB1]
      ring
    · simp only [Fin.mk_one, grad_apply_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [partialY_const_mul (f := fun y ↦ ‖B y‖ ^ 2) (1 / 2 : ℝ) hdB2]
      simp only [hB_sq_eq]
      rw [partialY_add (f := fun y ↦ B y 0 * B y 0) (g := fun y ↦ B y 1 * B y 1)
            (hB0.mul hB0) (hB1.mul hB1),
          partialY_mul (f := fun y ↦ B y 0) hB0 hB0,
          partialY_mul (f := fun y ↦ B y 1) hB1 hB1]
      ring
  have hgrad_diff :
      grad (fun y ↦ inner ℝ (u y) (u y + (1 / p.Ro) • R y)) x -
        grad (trswVarDerivEta p R h u B η b) x =
      (1 / 2 : ℝ) • grad (fun y ↦ ‖u y‖ ^ 2) x +
      (1 / (2 * p.μ ^ 2)) • grad (fun y ↦ ‖B y‖ ^ 2) x +
      ((1 + p.s * b x) / p.Fr ^ 2) • grad (fun y ↦ η y - h y) x +
      ((p.s / p.Fr ^ 2) * (η x - h x)) • grad b x := by
    have ha : DifferentiableAt ℝ (fun y ↦ (1 / 2 : ℝ) * ‖u y‖ ^ 2) x := hdu2.const_mul _
    have hc : DifferentiableAt ℝ (fun y ↦ (1 / p.Ro) * inner ℝ (u y) (R y)) x :=
      hduR.const_mul _
    have hd : DifferentiableAt ℝ (fun y ↦ (1 / (2 * p.μ ^ 2)) * ‖B y‖ ^ 2) x :=
      hdB2.const_mul _
    have he1 : DifferentiableAt ℝ (fun y ↦ (1 + p.s * b y) / p.Fr ^ 2) x :=
      ((differentiableAt_const (1 : ℝ)).add (hb.const_mul p.s)).mul
        (differentiableAt_const (p.Fr ^ 2)⁻¹)
    have he2 : DifferentiableAt ℝ (fun y ↦ η y - h y) x := hη.sub hh
    have hveta : trswVarDerivEta p R h u B η b =
        fun y ↦ (1 / 2 : ℝ) * ‖u y‖ ^ 2 + (1 / p.Ro) * inner ℝ (u y) (R y) -
          (1 / (2 * p.μ ^ 2)) * ‖B y‖ ^ 2 - ((1 + p.s * b y) / p.Fr ^ 2) * (η y - h y) := rfl
    ext i; fin_cases i
    · simp only [Fin.zero_eta, hv_eq, hveta, grad_apply_zero, PiLp.sub_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [partialX_add (f := fun y ↦ ‖u y‖ ^ 2) (g := fun y ↦ (1 / p.Ro) * inner ℝ (u y) (R y))
            hdu2 hc,
        partialX_sub
            (f := fun y ↦ (1 / 2 : ℝ) * ‖u y‖ ^ 2 + (1 / p.Ro) * inner ℝ (u y) (R y) -
              (1 / (2 * p.μ ^ 2)) * ‖B y‖ ^ 2)
            (g := fun y ↦ ((1 + p.s * b y) / p.Fr ^ 2) * (η y - h y))
            ((ha.add hc).sub hd) (he1.mul he2),
        partialX_sub
            (f := fun y ↦ (1 / 2 : ℝ) * ‖u y‖ ^ 2 + (1 / p.Ro) * inner ℝ (u y) (R y))
            (g := fun y ↦ (1 / (2 * p.μ ^ 2)) * ‖B y‖ ^ 2)
            (ha.add hc) hd,
        partialX_add (f := fun y ↦ (1 / 2 : ℝ) * ‖u y‖ ^ 2)
            (g := fun y ↦ (1 / p.Ro) * inner ℝ (u y) (R y)) ha hc,
        partialX_const_mul (f := fun y ↦ ‖u y‖ ^ 2) (1 / 2 : ℝ) hdu2,
        partialX_const_mul (f := fun y ↦ ‖B y‖ ^ 2) (1 / (2 * p.μ ^ 2)) hdB2,
        partialX_mul (f := fun y ↦ (1 + p.s * b y) / p.Fr ^ 2) (g := fun y ↦ η y - h y) he1 he2,
        partialX_div (f := fun y ↦ 1 + p.s * b y) (g := fun _ : Vec2 ↦ p.Fr ^ 2)
          ((differentiableAt_const (1 : ℝ)).add (hb.const_mul p.s))
          (differentiableAt_const _) (pow_ne_zero 2 p.fr_ne_zero),
        partialX_add (f := fun _ : Vec2 ↦ (1 : ℝ)) (g := fun y ↦ p.s * b y)
          (differentiableAt_const (1 : ℝ)) (hb.const_mul p.s),
        partialX_const_mul (f := b) p.s hb]
      simp only [partialX_def, fderiv_const_apply, zero_apply]
      field_simp [p.fr_ne_zero]; ring
    · simp only [Fin.mk_one, hv_eq, hveta, grad_apply_one, PiLp.sub_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [partialY_add (f := fun y ↦ ‖u y‖ ^ 2) (g := fun y ↦ (1 / p.Ro) * inner ℝ (u y) (R y))
            hdu2 hc,
        partialY_sub
            (f := fun y ↦ (1 / 2 : ℝ) * ‖u y‖ ^ 2 + (1 / p.Ro) * inner ℝ (u y) (R y) -
              (1 / (2 * p.μ ^ 2)) * ‖B y‖ ^ 2)
            (g := fun y ↦ ((1 + p.s * b y) / p.Fr ^ 2) * (η y - h y))
            ((ha.add hc).sub hd) (he1.mul he2),
        partialY_sub
            (f := fun y ↦ (1 / 2 : ℝ) * ‖u y‖ ^ 2 + (1 / p.Ro) * inner ℝ (u y) (R y))
            (g := fun y ↦ (1 / (2 * p.μ ^ 2)) * ‖B y‖ ^ 2)
            (ha.add hc) hd,
        partialY_add (f := fun y ↦ (1 / 2 : ℝ) * ‖u y‖ ^ 2)
            (g := fun y ↦ (1 / p.Ro) * inner ℝ (u y) (R y)) ha hc,
        partialY_const_mul (f := fun y ↦ ‖u y‖ ^ 2) (1 / 2 : ℝ) hdu2,
        partialY_const_mul (f := fun y ↦ ‖B y‖ ^ 2) (1 / (2 * p.μ ^ 2)) hdB2,
        partialY_mul (f := fun y ↦ (1 + p.s * b y) / p.Fr ^ 2) (g := fun y ↦ η y - h y) he1 he2,
        partialY_div (f := fun y ↦ 1 + p.s * b y) (g := fun _ : Vec2 ↦ p.Fr ^ 2)
          ((differentiableAt_const (1 : ℝ)).add (hb.const_mul p.s))
          (differentiableAt_const _) (pow_ne_zero 2 p.fr_ne_zero),
        partialY_add (f := fun _ : Vec2 ↦ (1 : ℝ)) (g := fun y ↦ p.s * b y)
          (differentiableAt_const (1 : ℝ)) (hb.const_mul p.s),
        partialY_const_mul (f := b) p.s hb]
      simp only [partialY_def, fderiv_const_apply, zero_apply]
      field_simp [p.fr_ne_zero]; ring
  have hu_vec : curl2 u x • perp (u x) + (1 / 2 : ℝ) • grad (fun y ↦ ‖u y‖ ^ 2) x =
      vecAdvect u u x := by
    rw [vecAdvect_self_eq_curl2_perp_add_half_grad_normSq hu]
    congr 1
    ext i; fin_cases i
    · simp only [Fin.zero_eta, grad_apply_zero, PiLp.smul_apply, smul_eq_mul]
      exact (partialX_const_mul (1 / 2 : ℝ) hdu2).symm
    · simp only [Fin.mk_one, grad_apply_one, PiLp.smul_apply, smul_eq_mul]
      exact (partialY_const_mul (1 / 2 : ℝ) hdu2).symm
  simp only [trswEulerPoincareResidual, trswMomentumResidual, hcurl_v, trswVarDerivBuoyancy]
  have hgd := congrArg (· + grad (trswVarDerivEta p R h u B η b) x) hgrad_diff
  have hgd' : grad (fun y ↦ inner ℝ (u y) (u y + (1 / p.Ro) • R y)) x =
      ((1 / 2 : ℝ) • grad (fun y ↦ ‖u y‖ ^ 2) x +
        (1 / (2 * p.μ ^ 2)) • grad (fun y ↦ ‖B y‖ ^ 2) x +
        ((1 + p.s * b x) / p.Fr ^ 2) • grad (fun y ↦ η y - h y) x +
        ((p.s / p.Fr ^ 2) * (η x - h x)) • grad b x) +
        grad (trswVarDerivEta p R h u B η b) x := by
    simpa [sub_add_cancel] using hgd
  rw [hgd', ← hgrad_B_half]
  have hrearr :
      u_t x + (curl2 u x + 1 / p.Ro * curl2 R x) • perp (u x) +
        (((1 / 2 : ℝ) • grad (fun y ↦ ‖u y‖ ^ 2) x +
          (1 / (2 * p.μ ^ 2)) • grad (fun y ↦ ‖B y‖ ^ 2) x +
          ((1 + p.s * b x) / p.Fr ^ 2) • grad (fun y ↦ η y - h y) x +
          ((p.s / p.Fr ^ 2) * (η x - h x)) • grad b x) +
          grad (trswVarDerivEta p R h u B η b) x) -
        grad (trswVarDerivEta p R h u B η b) x -
        (1 / p.μ ^ 2) • (vecAdvect B B x + grad (fun y ↦ (1 / 2 : ℝ) * ‖B y‖ ^ 2) x) +
        ((η x)⁻¹ * -((p.s / (2 * p.Fr ^ 2)) * η x * (η x - 2 * h x))) • grad b x =
      u_t x + (curl2 u x • perp (u x) + (1 / 2 : ℝ) • grad (fun y ↦ ‖u y‖ ^ 2) x) +
        ((1 / p.Ro) * curl2 R x) • perp (u x) +
        ((1 + p.s * b x) / p.Fr ^ 2) • grad (fun y ↦ η y - h y) x +
        (((p.s / p.Fr ^ 2) * (η x - h x) +
          (η x)⁻¹ * -((p.s / (2 * p.Fr ^ 2)) * η x * (η x - 2 * h x))) • grad b x) -
        (1 / p.μ ^ 2) • vecAdvect B B x := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, grad_apply_zero, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, partialX_const_mul (f := fun y ↦ ‖B y‖ ^ 2) (1 / 2 : ℝ) hdB2]
      field_simp [p.mu_ne_zero]; ring
    · simp only [Fin.mk_one, grad_apply_one, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, partialY_const_mul (f := fun y ↦ ‖B y‖ ^ 2) (1 / 2 : ℝ) hdB2]
      field_simp [p.mu_ne_zero]; ring
  rw [hrearr, hu_vec]
  ext i; fin_cases i <;>
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hη_ne, p.fr_ne_zero]; ring

/-- Kelvin–Noether circulation theorem for TRSW-MHD (`arXiv:2501.19171v1`, Remark 3.1,
eq. 731): along a closed `C¹` loop `γ : ℝ → Vec2` (`γ 1 = γ 0`), the material rate of
circulation of `u + Ro⁻¹ R` equals the circulation of the Lorentz force `μ⁻² (B · ∇B)` plus
the baroclinic thermal torque `(𝔰 / (2 Fr²)) (η - 2 h) ∇b`. -/
theorem trsw_kelvinNoether_circulation (p : TrswParams) {R : Vec2 → Vec2} {h : Vec2 → ℝ}
    {u u_t B : Vec2 → Vec2} {η b : Vec2 → ℝ}
    (hu : ContDiff ℝ 2 u) (hR : ContDiff ℝ 2 R) (hB : ContDiff ℝ 2 B)
    (hη : ContDiff ℝ 2 η) (hh : ContDiff ℝ 2 h) (hb : ContDiff ℝ 2 b)
    (hmom : ∀ y, trswMomentumResidual p R h u u_t B η b y = 0)
    {γ : ℝ → Vec2} (hγ : ContDiff ℝ 1 γ) (hclosed : γ 1 = γ 0) :
    ∫ s in (0 : ℝ)..1,
      inner ℝ (u_t (γ s) + curl2 (fun y ↦ u y + (1 / p.Ro) • R y) (γ s) • perp (u (γ s)) +
        grad (fun y ↦ inner ℝ (u y) (u y + (1 / p.Ro) • R y)) (γ s)) (deriv γ s) =
    ∫ s in (0 : ℝ)..1,
      inner ℝ ((1 / p.μ ^ 2) • vecAdvect B B (γ s) +
        ((p.s / (2 * p.Fr ^ 2)) * (η (γ s) - 2 * h (γ s))) • grad b (γ s)) (deriv γ s) := by
  let Φ : Vec2 → ℝ := fun y ↦
    (1 / 2) * ‖u y‖ ^ 2 + (1 / p.Ro) * inner ℝ (u y) (R y) -
      ((1 + p.s * b y) / p.Fr ^ 2) * (η y - h y)
  have hu0_c2 : ContDiff ℝ 2 (fun y ↦ u y 0) :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).contDiff.comp hu
  have hu1_c2 : ContDiff ℝ 2 (fun y ↦ u y 1) :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).contDiff.comp hu
  have hR0_c2 : ContDiff ℝ 2 (fun y ↦ R y 0) :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).contDiff.comp hR
  have hR1_c2 : ContDiff ℝ 2 (fun y ↦ R y 1) :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).contDiff.comp hR
  have hu_sq_eq : (fun y ↦ ‖u y‖ ^ 2) = fun y ↦ u y 0 * u y 0 + u y 1 * u y 1 := by
    ext y; rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, sq]
  have huR_eq : (fun y ↦ inner ℝ (u y) (R y)) = fun y ↦ u y 0 * R y 0 + u y 1 * R y 1 := by
    ext y; simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  have hu_sq_c2 : ContDiff ℝ 2 (fun y ↦ ‖u y‖ ^ 2) := by
    rw [hu_sq_eq]; exact (hu0_c2.mul hu0_c2).add (hu1_c2.mul hu1_c2)
  have huR_c2 : ContDiff ℝ 2 (fun y ↦ inner ℝ (u y) (R y)) := by
    rw [huR_eq]; exact (hu0_c2.mul hR0_c2).add (hu1_c2.mul hR1_c2)
  have hΦ : ContDiff ℝ 2 Φ := by
    refine ((contDiff_const.mul hu_sq_c2).add (contDiff_const.mul huR_c2)).sub ?_
    exact ((contDiff_const.add (contDiff_const.mul hb)).div_const _).mul (hη.sub hh)
  have hpoint : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      inner ℝ (u_t (γ s) + curl2 (fun y ↦ u y + (1 / p.Ro) • R y) (γ s) • perp (u (γ s)) +
        grad (fun y ↦ inner ℝ (u y) (u y + (1 / p.Ro) • R y)) (γ s)) (deriv γ s) =
      inner ℝ ((1 / p.μ ^ 2) • vecAdvect B B (γ s) +
        ((p.s / (2 * p.Fr ^ 2)) * (η (γ s) - 2 * h (γ s))) • grad b (γ s)) (deriv γ s) +
      deriv (Φ ∘ γ) s := by
    intro s _
    set x := γ s
    have hu_d : DifferentiableAt ℝ u x := hu.differentiable (by norm_num) x
    have hR_d : DifferentiableAt ℝ R x := hR.differentiable (by norm_num) x
    have hη_d : DifferentiableAt ℝ η x := hη.differentiable (by norm_num) x
    have hh_d : DifferentiableAt ℝ h x := hh.differentiable (by norm_num) x
    have hb_d : DifferentiableAt ℝ b x := hb.differentiable (by norm_num) x
    have hu0 : DifferentiableAt ℝ (fun y ↦ u y 0) x :=
      (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hu_d
    have hu1 : DifferentiableAt ℝ (fun y ↦ u y 1) x :=
      (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hu_d
    have hR0 : DifferentiableAt ℝ (fun y ↦ R y 0) x :=
      (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hR_d
    have hR1 : DifferentiableAt ℝ (fun y ↦ R y 1) x :=
      (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hR_d
    have hdu2 : DifferentiableAt ℝ (fun y ↦ ‖u y‖ ^ 2) x := by
      rw [hu_sq_eq]; exact (hu0.mul hu0).add (hu1.mul hu1)
    have hduR : DifferentiableAt ℝ (fun y ↦ inner ℝ (u y) (R y)) x := by
      rw [huR_eq]; exact (hu0.mul hR0).add (hu1.mul hR1)
    have hΦ_d : DifferentiableAt ℝ Φ x := hΦ.differentiable (by norm_num) x
    have hγ_d : DifferentiableAt ℝ γ s := hγ.differentiable one_ne_zero s
    have hderiv_Φγ : deriv (Φ ∘ γ) s = inner ℝ (grad Φ x) (deriv γ s) := by
      have hcomp : HasFDerivAt (Φ ∘ γ) ((fderiv ℝ Φ x).comp (fderiv ℝ γ s)) s :=
        hΦ_d.hasFDerivAt.comp s hγ_d.hasFDerivAt
      have hd1 : deriv (Φ ∘ γ) s = fderiv ℝ Φ x (deriv γ s) := by
        rw [hcomp.hasDerivAt.deriv, ContinuousLinearMap.comp_apply,
          ← hγ_d.hasFDerivAt.hasDerivAt.deriv]
      rw [hd1]
      simp only [grad_def, PiLp.inner_apply, partialX_def, partialY_def, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, RCLike.conj_to_real]
      have hlin : fderiv ℝ Φ x (deriv γ s) =
          deriv γ s 0 * fderiv ℝ Φ x basisX + deriv γ s 1 * fderiv ℝ Φ x basisY := by
        have hdecomp : deriv γ s = deriv γ s 0 • basisX + deriv γ s 1 • basisY := by
          ext i; fin_cases i <;> simp
        conv_lhs => rw [hdecomp]
        simp [map_add, map_smul, smul_eq_mul]
      linarith
    have hcurl_v : curl2 (fun y ↦ u y + (1 / p.Ro) • R y) x =
        curl2 u x + (1 / p.Ro) * curl2 R x := by
      simp only [curl2_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [partialX_add (f := fun y ↦ u y 1) (g := fun y ↦ (1 / p.Ro) * R y 1)
            hu1 (hR1.const_mul _),
          partialY_add (f := fun y ↦ u y 0) (g := fun y ↦ (1 / p.Ro) * R y 0)
            hu0 (hR0.const_mul _),
          partialX_const_mul (f := fun y ↦ R y 1) (1 / p.Ro) hR1,
          partialY_const_mul (f := fun y ↦ R y 0) (1 / p.Ro) hR0]
      ring
    have hv_eq : (fun y ↦ inner ℝ (u y) (u y + (1 / p.Ro) • R y)) =
        fun y ↦ ‖u y‖ ^ 2 + (1 / p.Ro) * inner ℝ (u y) (R y) := by
      ext y
      simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hgrad_Φ :
        grad (fun y ↦ inner ℝ (u y) (u y + (1 / p.Ro) • R y)) x - grad Φ x =
        (1 / 2 : ℝ) • grad (fun y ↦ ‖u y‖ ^ 2) x +
        ((1 + p.s * b x) / p.Fr ^ 2) • grad (fun y ↦ η y - h y) x +
        ((p.s / p.Fr ^ 2) * (η x - h x)) • grad b x := by
      have ha : DifferentiableAt ℝ (fun y ↦ (1 / 2 : ℝ) * ‖u y‖ ^ 2) x := hdu2.const_mul _
      have hc : DifferentiableAt ℝ (fun y ↦ (1 / p.Ro) * inner ℝ (u y) (R y)) x :=
        hduR.const_mul _
      have he1 : DifferentiableAt ℝ (fun y ↦ (1 + p.s * b y) / p.Fr ^ 2) x :=
        ((differentiableAt_const (1 : ℝ)).add (hb_d.const_mul p.s)).mul
          (differentiableAt_const (p.Fr ^ 2)⁻¹)
      have he2 : DifferentiableAt ℝ (fun y ↦ η y - h y) x := hη_d.sub hh_d
      ext i; fin_cases i
      · simp only [Fin.zero_eta, hv_eq, Φ, grad_apply_zero, PiLp.sub_apply, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]
        rw [partialX_add (f := fun y ↦ ‖u y‖ ^ 2) (g := fun y ↦ (1 / p.Ro) * inner ℝ (u y) (R y))
              hdu2 hc,
          partialX_sub
              (f := fun y ↦ (1 / 2 : ℝ) * ‖u y‖ ^ 2 + (1 / p.Ro) * inner ℝ (u y) (R y))
              (g := fun y ↦ ((1 + p.s * b y) / p.Fr ^ 2) * (η y - h y))
              (ha.add hc) (he1.mul he2),
          partialX_add (f := fun y ↦ (1 / 2 : ℝ) * ‖u y‖ ^ 2)
              (g := fun y ↦ (1 / p.Ro) * inner ℝ (u y) (R y)) ha hc,
          partialX_const_mul (f := fun y ↦ ‖u y‖ ^ 2) (1 / 2 : ℝ) hdu2,
          partialX_mul (f := fun y ↦ (1 + p.s * b y) / p.Fr ^ 2) (g := fun y ↦ η y - h y)
            he1 he2,
          partialX_div (f := fun y ↦ 1 + p.s * b y) (g := fun _ : Vec2 ↦ p.Fr ^ 2)
            ((differentiableAt_const (1 : ℝ)).add (hb_d.const_mul p.s))
            (differentiableAt_const _) (pow_ne_zero 2 p.fr_ne_zero),
          partialX_add (f := fun _ : Vec2 ↦ (1 : ℝ)) (g := fun y ↦ p.s * b y)
            (differentiableAt_const (1 : ℝ)) (hb_d.const_mul p.s),
          partialX_const_mul (f := b) p.s hb_d]
        simp only [partialX_def, fderiv_const_apply, zero_apply]
        field_simp [p.fr_ne_zero]; ring
      · simp only [Fin.mk_one, hv_eq, Φ, grad_apply_one, PiLp.sub_apply, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]
        rw [partialY_add (f := fun y ↦ ‖u y‖ ^ 2) (g := fun y ↦ (1 / p.Ro) * inner ℝ (u y) (R y))
              hdu2 hc,
          partialY_sub
              (f := fun y ↦ (1 / 2 : ℝ) * ‖u y‖ ^ 2 + (1 / p.Ro) * inner ℝ (u y) (R y))
              (g := fun y ↦ ((1 + p.s * b y) / p.Fr ^ 2) * (η y - h y))
              (ha.add hc) (he1.mul he2),
          partialY_add (f := fun y ↦ (1 / 2 : ℝ) * ‖u y‖ ^ 2)
              (g := fun y ↦ (1 / p.Ro) * inner ℝ (u y) (R y)) ha hc,
          partialY_const_mul (f := fun y ↦ ‖u y‖ ^ 2) (1 / 2 : ℝ) hdu2,
          partialY_mul (f := fun y ↦ (1 + p.s * b y) / p.Fr ^ 2) (g := fun y ↦ η y - h y)
            he1 he2,
          partialY_div (f := fun y ↦ 1 + p.s * b y) (g := fun _ : Vec2 ↦ p.Fr ^ 2)
            ((differentiableAt_const (1 : ℝ)).add (hb_d.const_mul p.s))
            (differentiableAt_const _) (pow_ne_zero 2 p.fr_ne_zero),
          partialY_add (f := fun _ : Vec2 ↦ (1 : ℝ)) (g := fun y ↦ p.s * b y)
            (differentiableAt_const (1 : ℝ)) (hb_d.const_mul p.s),
          partialY_const_mul (f := b) p.s hb_d]
        simp only [partialY_def, fderiv_const_apply, zero_apply]
        field_simp [p.fr_ne_zero]; ring
    have hu_vec : curl2 u x • perp (u x) + (1 / 2 : ℝ) • grad (fun y ↦ ‖u y‖ ^ 2) x =
        vecAdvect u u x := by
      rw [vecAdvect_self_eq_curl2_perp_add_half_grad_normSq hu_d]
      congr 1
      ext i; fin_cases i
      · simp only [Fin.zero_eta, grad_apply_zero, PiLp.smul_apply, smul_eq_mul]
        exact (partialX_const_mul (1 / 2 : ℝ) hdu2).symm
      · simp only [Fin.mk_one, grad_apply_one, PiLp.smul_apply, smul_eq_mul]
        exact (partialY_const_mul (1 / 2 : ℝ) hdu2).symm
    have hvec :
        u_t x + curl2 (fun y ↦ u y + (1 / p.Ro) • R y) x • perp (u x) +
          grad (fun y ↦ inner ℝ (u y) (u y + (1 / p.Ro) • R y)) x =
        (1 / p.μ ^ 2) • vecAdvect B B x +
          ((p.s / (2 * p.Fr ^ 2)) * (η x - 2 * h x)) • grad b x + grad Φ x := by
      have hm0 := hmom x
      have hgd := congrArg (· + grad Φ x) hgrad_Φ
      have hgd' : grad (fun y ↦ inner ℝ (u y) (u y + (1 / p.Ro) • R y)) x =
          ((1 / 2 : ℝ) • grad (fun y ↦ ‖u y‖ ^ 2) x +
            ((1 + p.s * b x) / p.Fr ^ 2) • grad (fun y ↦ η y - h y) x +
            ((p.s / p.Fr ^ 2) * (η x - h x)) • grad b x) + grad Φ x := by
        simpa [sub_add_cancel] using hgd
      rw [hcurl_v, hgd']
      have hsplit :
          u_t x + (curl2 u x + 1 / p.Ro * curl2 R x) • perp (u x) +
            (((1 / 2 : ℝ) • grad (fun y ↦ ‖u y‖ ^ 2) x +
              ((1 + p.s * b x) / p.Fr ^ 2) • grad (fun y ↦ η y - h y) x +
              ((p.s / p.Fr ^ 2) * (η x - h x)) • grad b x) + grad Φ x) =
          (u_t x + (curl2 u x • perp (u x) + (1 / 2 : ℝ) • grad (fun y ↦ ‖u y‖ ^ 2) x) +
            ((1 / p.Ro) * curl2 R x) • perp (u x) +
            ((1 + p.s * b x) / p.Fr ^ 2) • grad (fun y ↦ η y - h y) x +
            ((p.s / (2 * p.Fr ^ 2)) * η x) • grad b x) +
          ((p.s / (2 * p.Fr ^ 2)) * (η x - 2 * h x)) • grad b x + grad Φ x := by
        ext i; fin_cases i <;>
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            ring
      rw [hsplit, hu_vec]
      ext i; fin_cases i
      · have hi := congrArg (fun v : Vec2 ↦ v 0) hm0
        simp only [Fin.zero_eta, trswMomentumResidual, PiLp.zero_apply, PiLp.add_apply,
          PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
        linarith
      · have hi := congrArg (fun v : Vec2 ↦ v 1) hm0
        simp only [Fin.mk_one, trswMomentumResidual, PiLp.zero_apply, PiLp.add_apply,
          PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
        linarith
    rw [hvec, hderiv_Φγ, inner_add_left]
  rw [intervalIntegral.integral_congr hpoint]
  have hint_rhs : IntervalIntegrable
      (fun s ↦ inner ℝ ((1 / p.μ ^ 2) • vecAdvect B B (γ s) +
        ((p.s / (2 * p.Fr ^ 2)) * (η (γ s) - 2 * h (γ s))) • grad b (γ s)) (deriv γ s))
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    have hB0_c2 : ContDiff ℝ 2 (fun y ↦ B y 0) :=
      (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).contDiff.comp hB
    have hB1_c2 : ContDiff ℝ 2 (fun y ↦ B y 1) :=
      (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).contDiff.comp hB
    have hc_B0 : Continuous (fun y ↦ B y 0) := hB0_c2.continuous
    have hc_B1 : Continuous (fun y ↦ B y 1) := hB1_c2.continuous
    have hc_pxB0 : Continuous (partialX (fun y ↦ B y 0)) :=
      ((hB0_c2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous
    have hc_pyB0 : Continuous (partialY (fun y ↦ B y 0)) :=
      ((hB0_c2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous
    have hc_pxB1 : Continuous (partialX (fun y ↦ B y 1)) :=
      ((hB1_c2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous
    have hc_pyB1 : Continuous (partialY (fun y ↦ B y 1)) :=
      ((hB1_c2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous
    have hc_pxb : Continuous (partialX b) :=
      ((hb.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous
    have hc_pyb : Continuous (partialY b) :=
      ((hb.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous
    have hadv_eq : vecAdvect B B =
        fun y ↦ (vecAdvect B B y 0) • basisX + (vecAdvect B B y 1) • basisY := by
      ext y i; fin_cases i <;> simp [vecAdvect_def]
    have hgb_eq : grad b = fun y ↦ (partialX b y) • basisX + (partialY b y) • basisY := by
      ext y i; fin_cases i <;> simp [grad_def]
    have hc_advB : Continuous (vecAdvect B B) := by
      rw [hadv_eq]
      exact (((hc_B0.mul hc_pxB0).add (hc_B1.mul hc_pyB0)).smul continuous_const).add
        (((hc_B0.mul hc_pxB1).add (hc_B1.mul hc_pyB1)).smul continuous_const)
    have hc_gb : Continuous (grad b) := by
      rw [hgb_eq]
      exact (hc_pxb.smul continuous_const).add (hc_pyb.smul continuous_const)
    have hc_γ : Continuous γ := hγ.continuous
    have hc_dγ : Continuous (deriv γ) := by
      have heq : deriv γ = fun s ↦ fderiv ℝ γ s 1 :=
        funext fun s ↦ (hγ.differentiable one_ne_zero s).hasFDerivAt.hasDerivAt.deriv
      rw [heq]
      exact ((hγ.fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous
    have hc1 : Continuous (fun s ↦ (1 / p.μ ^ 2) • vecAdvect B B (γ s)) :=
      (continuous_const : Continuous (fun _ : ℝ ↦ (1 / p.μ ^ 2 : ℝ))).smul (hc_advB.comp hc_γ)
    have hc2 : Continuous
        (fun s ↦ ((p.s / (2 * p.Fr ^ 2)) * (η (γ s) - 2 * h (γ s))) • grad b (γ s)) :=
      ((continuous_const : Continuous (fun _ : ℝ ↦ (p.s / (2 * p.Fr ^ 2) : ℝ))).mul
        ((hη.continuous.comp hc_γ).sub
          ((continuous_const : Continuous (fun _ : ℝ ↦ (2 : ℝ))).mul
            (hh.continuous.comp hc_γ)))).smul (hc_gb.comp hc_γ)
    exact (hc1.add hc2).inner hc_dγ
  have hint_deriv : IntervalIntegrable (deriv (Φ ∘ γ)) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    have hΦ1 : ContDiff ℝ 1 Φ := hΦ.of_le (by norm_num)
    have hcomp1 : ContDiff ℝ 1 (Φ ∘ γ) := hΦ1.comp hγ
    have heq : deriv (Φ ∘ γ) = fun s ↦ fderiv ℝ (Φ ∘ γ) s 1 :=
      funext fun s ↦ (hcomp1.differentiable one_ne_zero s).hasFDerivAt.hasDerivAt.deriv
    rw [heq]
    exact ((hcomp1.fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous
  rw [intervalIntegral.integral_add hint_rhs hint_deriv,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ ((hΦ.of_le (by norm_num)).comp hγ).differentiable one_ne_zero s |>.hasDerivAt)
      hint_deriv]
  simp [hclosed]

end TrswEquationsAndVariational

section TrswHamiltonianAndCasimirs

/-- TRSW-MHD Hamiltonian density (`arXiv:2501.19171v1`, eq. 749). -/
def trswHamiltonianDensity (p : TrswParams) (R : Vec2 → Vec2) (h : Vec2 → ℝ)
    (m B : Vec2 → Vec2) (η b : Vec2 → ℝ) (x : Vec2) : ℝ :=
  (1 / (2 * η x)) * ‖m x - (η x / p.Ro) • R x‖ ^ 2 +
    (η x / (2 * p.μ ^ 2)) * ‖B x‖ ^ 2 +
    ((1 + p.s * b x) / (2 * p.Fr ^ 2)) * (η x ^ 2 - 2 * η x * h x)

/-- Pointwise Legendre transform identity `𝔥(m, η, B, b) = ⟨m, u⟩ - ℓ(u, η, B, b)`
(`arXiv:2501.19171v1`, eq. 750). -/
theorem trswLegendre_identity (p : TrswParams) {R u B : Vec2 → Vec2} {h η b : Vec2 → ℝ}
    {x : Vec2} (hη : η x ≠ 0) :
    let m := rswMomentumMap p.toRswParams R u η
    trswHamiltonianDensity p R h m B η b x =
      inner ℝ (m x) (u x) - trswLagrangianDensity p R h u B η b x := by
  intro m
  have h0 := rswLegendre_identity p.toRswParams (R := R) (u := u) (B := B) (h := h) hη
  simp only [trswHamiltonianDensity, trswLagrangianDensity, rswHamiltonianDensity_def,
    rswLagrangianDensity_def] at h0 ⊢
  linarith

/-- Variational derivative `δ𝔥 / δb = (𝔰 / (2 Fr²)) (η² - 2 η h)`
(`arXiv:2501.19171v1`, eq. 759). -/
def trswHamVarDerivBuoyancy (p : TrswParams) (h η : Vec2 → ℝ) (x : Vec2) : ℝ :=
  (p.s / (2 * p.Fr ^ 2)) * (η x ^ 2 - 2 * η x * h x)

/-- Variational derivative `δ𝔥 / δη` (`arXiv:2501.19171v1`, eq. 760). -/
def trswHamVarDerivEta (p : TrswParams) (R : Vec2 → Vec2) (h : Vec2 → ℝ)
    (u B : Vec2 → Vec2) (η b : Vec2 → ℝ) (x : Vec2) : ℝ :=
  -(1 / 2) * ‖u x‖ ^ 2 - (1 / p.Ro) * inner ℝ (u x) (R x) +
    (1 / (2 * p.μ ^ 2)) * ‖B x‖ ^ 2 +
    ((1 + p.s * b x) / p.Fr ^ 2) * (η x - h x)

/-- Potential vorticity transport equation for TRSW-MHD (`arXiv:2501.19171v1`, Section 3):
`∂_t(η q) + ∇ · (η q u) = μ⁻² ∇ · ((∇⊥ · B) B) + (𝔰 / (2 Fr²)) (∇⊥(η - 2 h) · ∇b)`,
showing the baroclinic generation of potential vorticity by non-aligned depth/topography and
buoyancy gradients. -/
theorem trsw_pv_transport_eq (p : TrswParams) {R u u_t B : Vec2 → Vec2}
    {h η b : Vec2 → ℝ} {x : Vec2}
    (hu : ContDiff ℝ 2 u) (hu_t : DifferentiableAt ℝ u_t x)
    (hB : ContDiff ℝ 2 B) (hη : ContDiff ℝ 2 η) (hh : ContDiff ℝ 2 h) (hb : ContDiff ℝ 2 b)
    (hcurlR : ∀ y, curl2 R y = p.f)
    (hmom : ∀ y, trswMomentumResidual p R h u u_t B η b y = 0) :
    let ω_t := curl2 u_t x
    let ηq := fun y ↦ curl2 u y + p.f / p.Ro
    ω_t + div2 (fun y ↦ ηq y • u y) x =
      (1 / p.μ ^ 2) * div2 (fun y ↦ curl2 B y • B y) x +
      (p.s / (2 * p.Fr ^ 2)) *
        (gradPerp (fun y ↦ η y - 2 * h y) x 0 * grad b x 0 +
         gradPerp (fun y ↦ η y - 2 * h y) x 1 * grad b x 1) := by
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
  have hu_sq_c2 : ContDiff ℝ 2 (fun z ↦ ‖u z‖ ^ 2) := by
    rw [hu_sq_eq]; exact (hu0.mul hu0).add (hu1.mul hu1)
  have hB_sq_c2 : ContDiff ℝ 2 (fun z ↦ ‖B z‖ ^ 2) := by
    rw [hB_sq_eq]; exact (hB0.mul hB0).add (hB1.mul hB1)
  let phi_u : Vec2 → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖u z‖ ^ 2 +
      ((1 + p.s * b z) / p.Fr ^ 2) * (η z - h z)
  let phi_B : Vec2 → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖B z‖ ^ 2
  have hphi_u : ContDiff ℝ 2 phi_u :=
    (contDiff_const.mul hu_sq_c2).add
      (((contDiff_const.add (contDiff_const.mul hb)).div_const _).mul (hη.sub hh))
  have hphi_B : ContDiff ℝ 2 phi_B :=
    contDiff_const.mul hB_sq_c2
  have hmom_grad : ∀ y,
      u_t y + ηq y • perp (u y) + grad phi_u y -
        ((p.s / (2 * p.Fr ^ 2)) * (η y - 2 * h y)) • grad b y =
      (1 / p.μ ^ 2) • (curl2 B y • perp (B y) + grad phi_B y) := by
    intro y
    have h0 := hmom y
    have hu_d : DifferentiableAt ℝ u y := hu.differentiable (by norm_num) y
    have hB_d : DifferentiableAt ℝ B y := hB.differentiable (by norm_num) y
    have hη_d : DifferentiableAt ℝ η y := hη.differentiable (by norm_num) y
    have hh_d : DifferentiableAt ℝ h y := hh.differentiable (by norm_num) y
    have hb_d : DifferentiableAt ℝ b y := hb.differentiable (by norm_num) y
    have hu0_dy : DifferentiableAt ℝ (fun z ↦ u z 0) y := hu0.differentiable (by norm_num) y
    have hu1_dy : DifferentiableAt ℝ (fun z ↦ u z 1) y := hu1.differentiable (by norm_num) y
    have hB0_dy : DifferentiableAt ℝ (fun z ↦ B z 0) y := hB0.differentiable (by norm_num) y
    have hB1_dy : DifferentiableAt ℝ (fun z ↦ B z 1) y := hB1.differentiable (by norm_num) y
    have hdu2_y : DifferentiableAt ℝ (fun z ↦ ‖u z‖ ^ 2) y := by
      rw [hu_sq_eq]; exact (hu0_dy.mul hu0_dy).add (hu1_dy.mul hu1_dy)
    have hdB2_y : DifferentiableAt ℝ (fun z ↦ ‖B z‖ ^ 2) y := by
      rw [hB_sq_eq]; exact (hB0_dy.mul hB0_dy).add (hB1_dy.mul hB1_dy)
    simp only [trswMomentumResidual_def] at h0
    rw [vecAdvect_self_eq_curl2_perp_add_half_grad_normSq hu_d,
      vecAdvect_self_eq_curl2_perp_add_half_grad_normSq hB_d, hcurlR y] at h0
    have ha : DifferentiableAt ℝ (fun z ↦ (1 / 2 : ℝ) * ‖u z‖ ^ 2) y := hdu2_y.const_mul _
    have he1 : DifferentiableAt ℝ (fun z ↦ (1 + p.s * b z) / p.Fr ^ 2) y :=
      ((differentiableAt_const (1 : ℝ)).add (hb_d.const_mul p.s)).mul
        (differentiableAt_const (p.Fr ^ 2)⁻¹)
    have he2 : DifferentiableAt ℝ (fun z ↦ η z - h z) y := hη_d.sub hh_d
    have hg_u : grad phi_u y =
        (1 / 2 : ℝ) • grad (fun z ↦ ‖u z‖ ^ 2) y +
        ((1 + p.s * b y) / p.Fr ^ 2) • grad (fun z ↦ η z - h z) y +
        ((p.s / p.Fr ^ 2) * (η y - h y)) • grad b y := by
      ext i; fin_cases i
      · simp only [Fin.zero_eta, phi_u, grad_apply_zero, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        rw [partialX_add (f := fun z ↦ (1 / 2 : ℝ) * ‖u z‖ ^ 2)
              (g := fun z ↦ ((1 + p.s * b z) / p.Fr ^ 2) * (η z - h z)) ha (he1.mul he2),
          partialX_const_mul (f := fun z ↦ ‖u z‖ ^ 2) (1 / 2 : ℝ) hdu2_y,
          partialX_mul (f := fun z ↦ (1 + p.s * b z) / p.Fr ^ 2) (g := fun z ↦ η z - h z)
            he1 he2,
          partialX_div (f := fun z ↦ 1 + p.s * b z) (g := fun _ : Vec2 ↦ p.Fr ^ 2)
            ((differentiableAt_const (1 : ℝ)).add (hb_d.const_mul p.s))
            (differentiableAt_const _) (pow_ne_zero 2 p.fr_ne_zero),
          partialX_add (f := fun _ : Vec2 ↦ (1 : ℝ)) (g := fun z ↦ p.s * b z)
            (differentiableAt_const (1 : ℝ)) (hb_d.const_mul p.s),
          partialX_const_mul (f := b) p.s hb_d]
        simp only [partialX_def, fderiv_const_apply, zero_apply]
        field_simp [p.fr_ne_zero]; ring
      · simp only [Fin.mk_one, phi_u, grad_apply_one, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        rw [partialY_add (f := fun z ↦ (1 / 2 : ℝ) * ‖u z‖ ^ 2)
              (g := fun z ↦ ((1 + p.s * b z) / p.Fr ^ 2) * (η z - h z)) ha (he1.mul he2),
          partialY_const_mul (f := fun z ↦ ‖u z‖ ^ 2) (1 / 2 : ℝ) hdu2_y,
          partialY_mul (f := fun z ↦ (1 + p.s * b z) / p.Fr ^ 2) (g := fun z ↦ η z - h z)
            he1 he2,
          partialY_div (f := fun z ↦ 1 + p.s * b z) (g := fun _ : Vec2 ↦ p.Fr ^ 2)
            ((differentiableAt_const (1 : ℝ)).add (hb_d.const_mul p.s))
            (differentiableAt_const _) (pow_ne_zero 2 p.fr_ne_zero),
          partialY_add (f := fun _ : Vec2 ↦ (1 : ℝ)) (g := fun z ↦ p.s * b z)
            (differentiableAt_const (1 : ℝ)) (hb_d.const_mul p.s),
          partialY_const_mul (f := b) p.s hb_d]
        simp only [partialY_def, fderiv_const_apply, zero_apply]
        field_simp [p.fr_ne_zero]; ring
    have hg_B : grad phi_B y = (1 / 2 : ℝ) • grad (fun z ↦ ‖B z‖ ^ 2) y := by
      ext i; fin_cases i
      · simp only [Fin.zero_eta, phi_B, grad_apply_zero, PiLp.smul_apply, smul_eq_mul]
        rw [partialX_const_mul (f := fun z ↦ ‖B z‖ ^ 2) (1 / 2 : ℝ) hdB2_y]
      · simp only [Fin.mk_one, phi_B, grad_apply_one, PiLp.smul_apply, smul_eq_mul]
        rw [partialY_const_mul (f := fun z ↦ ‖B z‖ ^ 2) (1 / 2 : ℝ) hdB2_y]
    have hcoeff :
        (p.s / p.Fr ^ 2) * (η y - h y) - (p.s / (2 * p.Fr ^ 2)) * (η y - 2 * h y) =
        (p.s / (2 * p.Fr ^ 2)) * η y := by ring
    rw [hg_u, hg_B]
    ext i; fin_cases i
    · have hi := congrArg (fun v : Vec2 ↦ v 0) h0
      simp only [Fin.zero_eta, ηq, grad_apply_zero, PiLp.zero_apply, PiLp.add_apply,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        partialX_const_mul (f := fun z ↦ ‖u z‖ ^ 2) (1 / 2 : ℝ) hdu2_y,
        partialX_const_mul (f := fun z ↦ ‖B z‖ ^ 2) (1 / 2 : ℝ) hdB2_y] at hi ⊢
      linear_combination hi + hcoeff * (grad b y 0)
    · have hi := congrArg (fun v : Vec2 ↦ v 1) h0
      simp only [Fin.mk_one, ηq, grad_apply_one, PiLp.zero_apply, PiLp.add_apply,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        partialY_const_mul (f := fun z ↦ ‖u z‖ ^ 2) (1 / 2 : ℝ) hdu2_y,
        partialY_const_mul (f := fun z ↦ ‖B z‖ ^ 2) (1 / 2 : ℝ) hdB2_y] at hi ⊢
      linear_combination hi + hcoeff * (grad b y 1)
  have hηq_c1 : ContDiff ℝ 1 ηq :=
    (((hu1.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).sub
      ((hu0.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)).add contDiff_const
  have hcurlB_c1 : ContDiff ℝ 1 (curl2 B) :=
    ((hB1.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).sub
      ((hB0.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)
  have hu_t0 : DifferentiableAt ℝ (fun y ↦ u_t y 0) x :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hu_t
  have hu_t1 : DifferentiableAt ℝ (fun y ↦ u_t y 1) x :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hu_t
  have hηq_d : DifferentiableAt ℝ ηq x := hηq_c1.differentiable (by norm_num) x
  have hcurlB_d : DifferentiableAt ℝ (curl2 B) x := hcurlB_c1.differentiable (by norm_num) x
  have hu0_d : DifferentiableAt ℝ (fun y ↦ u y 0) x := hu0.differentiable (by norm_num) x
  have hu1_d : DifferentiableAt ℝ (fun y ↦ u y 1) x := hu1.differentiable (by norm_num) x
  have hB0_d : DifferentiableAt ℝ (fun y ↦ B y 0) x := hB0.differentiable (by norm_num) x
  have hB1_d : DifferentiableAt ℝ (fun y ↦ B y 1) x := hB1.differentiable (by norm_num) x
  have hη_d : DifferentiableAt ℝ η x := hη.differentiable (by norm_num) x
  have hh_d : DifferentiableAt ℝ h x := hh.differentiable (by norm_num) x
  have hgu_x : DifferentiableAt ℝ (partialX phi_u) x := differentiableAt_partialX hphi_u x
  have hgu_y : DifferentiableAt ℝ (partialY phi_u) x := differentiableAt_partialY hphi_u x
  have hgB_x : DifferentiableAt ℝ (partialX phi_B) x := differentiableAt_partialX hphi_B x
  have hgB_y : DifferentiableAt ℝ (partialY phi_B) x := differentiableAt_partialY hphi_B x
  have hgb_x : DifferentiableAt ℝ (partialX b) x := differentiableAt_partialX hb x
  have hgb_y : DifferentiableAt ℝ (partialY b) x := differentiableAt_partialY hb x
  have hbar_fac : DifferentiableAt ℝ (fun y ↦ (p.s / (2 * p.Fr ^ 2)) * (η y - 2 * h y)) x :=
    (hη_d.sub (hh_d.const_mul 2)).const_mul _
  have hlhs0_eq :
      (fun y ↦ (u_t y + ηq y • perp (u y) + grad phi_u y -
        ((p.s / (2 * p.Fr ^ 2)) * (η y - 2 * h y)) • grad b y) 0) =
      fun y ↦ (u_t y 0 + ηq y * (-u y 1)) + partialX phi_u y -
        ((p.s / (2 * p.Fr ^ 2)) * (η y - 2 * h y)) * partialX b y := by
    ext y; simp [perp_apply_zero, grad_apply_zero]
  have hlhs1_eq :
      (fun y ↦ (u_t y + ηq y • perp (u y) + grad phi_u y -
        ((p.s / (2 * p.Fr ^ 2)) * (η y - 2 * h y)) • grad b y) 1) =
      fun y ↦ (u_t y 1 + ηq y * u y 0) + partialY phi_u y -
        ((p.s / (2 * p.Fr ^ 2)) * (η y - 2 * h y)) * partialY b y := by
    ext y; simp [perp_apply_one, grad_apply_one]
  have hrhs0_eq : (fun y ↦ ((1 / p.μ ^ 2) • (curl2 B y • perp (B y) + grad phi_B y)) 0) =
      fun y ↦ (1 / p.μ ^ 2) * (curl2 B y * (-B y 1) + partialX phi_B y) := by
    ext y; simp [perp_apply_zero, grad_apply_zero]; ring
  have hrhs1_eq : (fun y ↦ ((1 / p.μ ^ 2) • (curl2 B y • perp (B y) + grad phi_B y)) 1) =
      fun y ↦ (1 / p.μ ^ 2) * (curl2 B y * B y 0 + partialY phi_B y) := by
    ext y; simp [perp_apply_one, grad_apply_one]; ring
  have h_eq1 :
      partialX (fun y ↦ (u_t y + ηq y • perp (u y) + grad phi_u y -
        ((p.s / (2 * p.Fr ^ 2)) * (η y - 2 * h y)) • grad b y) 1) x =
      partialX (fun y ↦ ((1 / p.μ ^ 2) • (curl2 B y • perp (B y) + grad phi_B y)) 1) x :=
    congrArg (fun f ↦ partialX f x) (funext fun y ↦ congrArg (fun v : Vec2 ↦ v 1) (hmom_grad y))
  have h_eq0 :
      partialY (fun y ↦ (u_t y + ηq y • perp (u y) + grad phi_u y -
        ((p.s / (2 * p.Fr ^ 2)) * (η y - 2 * h y)) • grad b y) 0) x =
      partialY (fun y ↦ ((1 / p.μ ^ 2) • (curl2 B y • perp (B y) + grad phi_B y)) 0) x :=
    congrArg (fun f ↦ partialY f x) (funext fun y ↦ congrArg (fun v : Vec2 ↦ v 0) (hmom_grad y))
  rw [hlhs1_eq, hrhs1_eq] at h_eq1
  rw [hlhs0_eq, hrhs0_eq] at h_eq0
  rw [partialX_sub
        (f := fun y ↦ u_t y 1 + ηq y * u y 0 + partialY phi_u y)
        (g := fun y ↦ ((p.s / (2 * p.Fr ^ 2)) * (η y - 2 * h y)) * partialY b y)
        ((hu_t1.add (hηq_d.mul hu0_d)).add hgu_y) (hbar_fac.mul hgb_y),
    partialX_add (f := fun y ↦ u_t y 1 + ηq y * u y 0) (g := partialY phi_u)
        (hu_t1.add (hηq_d.mul hu0_d)) hgu_y,
    partialX_add (f := fun y ↦ u_t y 1) (g := fun y ↦ ηq y * u y 0)
        hu_t1 (hηq_d.mul hu0_d),
    partialX_mul (f := ηq) (g := fun y ↦ u y 0) hηq_d hu0_d,
    partialX_mul (f := fun y ↦ (p.s / (2 * p.Fr ^ 2)) * (η y - 2 * h y))
        (g := partialY b) hbar_fac hgb_y,
    partialX_const_mul (f := fun y ↦ η y - 2 * h y) (p.s / (2 * p.Fr ^ 2))
        (hη_d.sub (hh_d.const_mul 2)),
    partialX_sub (f := η) (g := fun y ↦ 2 * h y) hη_d (hh_d.const_mul 2),
    partialX_const_mul (f := h) (2 : ℝ) hh_d,
    partialX_const_mul (f := fun y ↦ curl2 B y * B y 0 + partialY phi_B y) (1 / p.μ ^ 2)
        ((hcurlB_d.mul hB0_d).add hgB_y),
    partialX_add (f := fun y ↦ curl2 B y * B y 0) (g := partialY phi_B)
        (hcurlB_d.mul hB0_d) hgB_y,
    partialX_mul (f := curl2 B) (g := fun y ↦ B y 0) hcurlB_d hB0_d] at h_eq1
  rw [partialY_sub
        (f := fun y ↦ u_t y 0 + ηq y * (-u y 1) + partialX phi_u y)
        (g := fun y ↦ ((p.s / (2 * p.Fr ^ 2)) * (η y - 2 * h y)) * partialX b y)
        ((hu_t0.add (hηq_d.mul hu1_d.neg)).add hgu_x) (hbar_fac.mul hgb_x),
    partialY_add (f := fun y ↦ u_t y 0 + ηq y * (-u y 1)) (g := partialX phi_u)
        (hu_t0.add (hηq_d.mul hu1_d.neg)) hgu_x,
    partialY_add (f := fun y ↦ u_t y 0) (g := fun y ↦ ηq y * (-u y 1))
        hu_t0 (hηq_d.mul hu1_d.neg),
    partialY_mul (f := ηq) (g := fun y ↦ -u y 1) hηq_d hu1_d.neg,
    partialY_neg (f := fun y ↦ u y 1),
    partialY_mul (f := fun y ↦ (p.s / (2 * p.Fr ^ 2)) * (η y - 2 * h y))
        (g := partialX b) hbar_fac hgb_x,
    partialY_const_mul (f := fun y ↦ η y - 2 * h y) (p.s / (2 * p.Fr ^ 2))
        (hη_d.sub (hh_d.const_mul 2)),
    partialY_sub (f := η) (g := fun y ↦ 2 * h y) hη_d (hh_d.const_mul 2),
    partialY_const_mul (f := h) (2 : ℝ) hh_d,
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
  have hsymm_b : partialX (partialY b) x = partialY (partialX b) x :=
    partialX_partialY_eq hb x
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
  have hgp_bar :
      gradPerp (fun y ↦ η y - 2 * h y) x 0 * grad b x 0 +
      gradPerp (fun y ↦ η y - 2 * h y) x 1 * grad b x 1 =
      -(partialY η x - 2 * partialY h x) * partialX b x +
      (partialX η x - 2 * partialX h x) * partialY b x := by
    simp only [gradPerp_apply_zero, gradPerp_apply_one, grad_apply_zero, grad_apply_one]
    rw [partialY_sub (f := η) (g := fun y ↦ 2 * h y) hη_d (hh_d.const_mul 2),
      partialY_const_mul (f := h) (2 : ℝ) hh_d,
      partialX_sub (f := η) (g := fun y ↦ 2 * h y) hη_d (hh_d.const_mul 2),
      partialX_const_mul (f := h) (2 : ℝ) hh_d]
  rw [hdiv_rhs, hgp_bar]
  simp only [ω_t, curl2_def, hdiv_lhs]
  simp only [curl2_def] at h_sub
  linear_combination h_sub - hsymm_u + (1 / p.μ ^ 2) * hsymm_B +
    (p.s / (2 * p.Fr ^ 2)) * (η x - 2 * h x) * hsymm_b

/-- Unconditional conservation-law form for the pure advected-scalar Casimir family
`C₀(ψ, η, b) = ∫ η (φ₁(ψ) + Φ(b)) d²x` in TRSW-MHD (`arXiv:2501.19171v1`, Proposition 3.1):
when `∂_t η + ∇ · (η u) = 0`, `∂_t ψ + u · ∇ψ = 0`, and `∂_t b + u · ∇b = 0`, the density
`C₀_dens = η (φ₁(ψ) + Φ(b))` satisfies `∂_t C₀_dens + ∇ · (C₀_dens u) = 0`. -/
theorem trsw_pure_advected_casimir_flux {u : Vec2 → Vec2}
    {η η_t ψ ψ_t b b_t : Vec2 → ℝ} {φ₁ Φ : ℝ → ℝ} {x : Vec2}
    (hu : DifferentiableAt ℝ u x) (hη : DifferentiableAt ℝ η x)
    (hψ : DifferentiableAt ℝ ψ x) (hb : DifferentiableAt ℝ b x)
    (hφ₁ : ContDiff ℝ 1 φ₁) (hΦ : ContDiff ℝ 1 Φ)
    (hcont : continuityResidual η η_t u x = 0)
    (hadv_ψ : ψ_t x + advect u ψ x = 0)
    (hadv_b : buoyancyAdvectionResidual u b b_t x = 0) :
    let C₀_dens := fun y ↦ η y * (φ₁ (ψ y) + Φ (b y))
    let C₀_t := η_t x * (φ₁ (ψ x) + Φ (b x)) +
      η x * (deriv φ₁ (ψ x) * ψ_t x + deriv Φ (b x) * b_t x)
    C₀_t + div2 (fun y ↦ C₀_dens y • u y) x = 0 := by
  intro C₀_dens C₀_t
  have hu0 : DifferentiableAt ℝ (fun y ↦ u y 0) x :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hu
  have hu1 : DifferentiableAt ℝ (fun y ↦ u y 1) x :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hu
  have hφ₁_d : DifferentiableAt ℝ φ₁ (ψ x) := hφ₁.differentiable (by norm_num) (ψ x)
  have hΦ_d : DifferentiableAt ℝ Φ (b x) := hΦ.differentiable (by norm_num) (b x)
  have hφ₁ψ_d : DifferentiableAt ℝ (fun y ↦ φ₁ (ψ y)) x := hφ₁_d.comp x hψ
  have hΦb_d : DifferentiableAt ℝ (fun y ↦ Φ (b y)) x := hΦ_d.comp x hb
  have hpx_φ₁ : partialX (fun y ↦ φ₁ (ψ y)) x = deriv φ₁ (ψ x) * partialX ψ x := by
    have hf : HasFDerivAt (fun y ↦ φ₁ (ψ y)) (deriv φ₁ (ψ x) • fderiv ℝ ψ x) x :=
      hφ₁_d.hasDerivAt.comp_hasFDerivAt x hψ.hasFDerivAt
    simp [partialX_def, hf.fderiv]
  have hpy_φ₁ : partialY (fun y ↦ φ₁ (ψ y)) x = deriv φ₁ (ψ x) * partialY ψ x := by
    have hf : HasFDerivAt (fun y ↦ φ₁ (ψ y)) (deriv φ₁ (ψ x) • fderiv ℝ ψ x) x :=
      hφ₁_d.hasDerivAt.comp_hasFDerivAt x hψ.hasFDerivAt
    simp [partialY_def, hf.fderiv]
  have hpx_Φ : partialX (fun y ↦ Φ (b y)) x = deriv Φ (b x) * partialX b x := by
    have hf : HasFDerivAt (fun y ↦ Φ (b y)) (deriv Φ (b x) • fderiv ℝ b x) x :=
      hΦ_d.hasDerivAt.comp_hasFDerivAt x hb.hasFDerivAt
    simp [partialX_def, hf.fderiv]
  have hpy_Φ : partialY (fun y ↦ Φ (b y)) x = deriv Φ (b x) * partialY b x := by
    have hf : HasFDerivAt (fun y ↦ Φ (b y)) (deriv Φ (b x) • fderiv ℝ b x) x :=
      hΦ_d.hasDerivAt.comp_hasFDerivAt x hb.hasFDerivAt
    simp [partialY_def, hf.fderiv]
  have hcont_exp : η_t x + (partialX η x * u x 0 + η x * partialX (fun y ↦ u y 0) x +
      (partialY η x * u x 1 + η x * partialY (fun y ↦ u y 1) x)) = 0 := by
    have h1 : partialX (fun y ↦ (η y • u y) 0) x =
        partialX η x * u x 0 + η x * partialX (fun y ↦ u y 0) x := by
      simpa [PiLp.smul_apply, smul_eq_mul] using (partialX_mul hη hu0).trans (by ring)
    have h2 : partialY (fun y ↦ (η y • u y) 1) x =
        partialY η x * u x 1 + η x * partialY (fun y ↦ u y 1) x := by
      simpa [PiLp.smul_apply, smul_eq_mul] using (partialY_mul hη hu1).trans (by ring)
    rw [continuityResidual_def, div2_def, h1, h2] at hcont
    exact hcont
  have hadv_ψ_exp : ψ_t x + (u x 0 * partialX ψ x + u x 1 * partialY ψ x) = 0 := by
    simpa [advect_def, grad_def] using hadv_ψ
  have hadv_b_exp : b_t x + (u x 0 * partialX b x + u x 1 * partialY b x) = 0 := by
    simpa [buoyancyAdvectionResidual, advect_def, grad_def] using hadv_b
  have hf0_eq : (fun y ↦ (C₀_dens y • u y) 0) =
      fun y ↦ (η y * (φ₁ (ψ y) + Φ (b y))) * u y 0 := by
    ext y; simp [C₀_dens]
  have hf1_eq : (fun y ↦ (C₀_dens y • u y) 1) =
      fun y ↦ (η y * (φ₁ (ψ y) + Φ (b y))) * u y 1 := by
    ext y; simp [C₀_dens]
  simp only [C₀_t, div2_def]
  rw [hf0_eq, hf1_eq,
    partialX_mul (f := fun y ↦ η y * (φ₁ (ψ y) + Φ (b y))) (g := fun y ↦ u y 0)
      (hη.mul (hφ₁ψ_d.add hΦb_d)) hu0,
    partialX_mul (f := η) (g := fun y ↦ φ₁ (ψ y) + Φ (b y)) hη (hφ₁ψ_d.add hΦb_d),
    partialX_add (f := fun y ↦ φ₁ (ψ y)) (g := fun y ↦ Φ (b y)) hφ₁ψ_d hΦb_d,
    hpx_φ₁, hpx_Φ,
    partialY_mul (f := fun y ↦ η y * (φ₁ (ψ y) + Φ (b y))) (g := fun y ↦ u y 1)
      (hη.mul (hφ₁ψ_d.add hΦb_d)) hu1,
    partialY_mul (f := η) (g := fun y ↦ φ₁ (ψ y) + Φ (b y)) hη (hφ₁ψ_d.add hΦb_d),
    partialY_add (f := fun y ↦ φ₁ (ψ y)) (g := fun y ↦ Φ (b y)) hφ₁ψ_d hΦb_d,
    hpy_φ₁, hpy_Φ]
  linear_combination
    (φ₁ (ψ x) + Φ (b x)) * hcont_exp +
    (η x * deriv φ₁ (ψ x)) * hadv_ψ_exp +
    (η x * deriv Φ (b x)) * hadv_b_exp

end TrswHamiltonianAndCasimirs

end Papers.arxiv_2501_19171
