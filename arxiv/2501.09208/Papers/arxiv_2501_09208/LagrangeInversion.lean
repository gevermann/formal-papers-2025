module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krattenthaler, "Refined
   enumeration of two-rowed set-valued standard tableaux via two-coloured Motzkin paths",
   arXiv:2501.09208v2, https://arxiv.org/abs/2501.09208. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09208.MotzkinWords
public import TauCeti.RingTheory.LaurentSeries.Substitution.Basic

/-!
# Lagrange Inversion and Coordinate Substitutions for Motzkin Generating Functions

This file formalizes Section 4 (Theorem 11 and Eqs. (4.1)–(4.2)) of Krattenthaler's
*Refined enumeration of two-rowed set-valued standard tableaux via two-coloured Motzkin paths*
(`arXiv:2501.09208v2`), together with coordinate-substitution and series-expansion lemmas used in
Sections 5–9.

## Main declarations

* `Papers.arxiv_2501_09208.lagrangeInversion`: Theorem 11 (second form of Lagrange inversion) for
  formal coordinates over any field `K`.
* `Papers.arxiv_2501_09208.coeff_neg_one_substAlgEquiv_mul_derivative`,
  `Papers.arxiv_2501_09208.substAlgEquiv_C`,
  `Papers.arxiv_2501_09208.substAlgEquiv_single_one`: helper lemmas for
  `TauCeti.LaurentSeries.substAlgEquiv`.
* `Papers.arxiv_2501_09208.motzkinCoord`, `Papers.arxiv_2501_09208.motzkinInv`,
  `Papers.arxiv_2501_09208.motzkinCoord_inv_eq`,
  `Papers.arxiv_2501_09208.derivative_motzkinInv`,
  `Papers.arxiv_2501_09208.coeff_subst_z_mul_motzkinGF`: Eqs. (4.1)–(4.2) and the master
  coefficient-extraction formula for `z ↦ z * M(z)`.
* `Papers.arxiv_2501_09208.motzkinCoord_laurentSubst_div_one_sub_x`,
  `Papers.arxiv_2501_09208.motzkinCoord_laurentSubst_div_one_sub_y`,
  `Papers.arxiv_2501_09208.motzkinCoord_laurentSubst_single`: pullback identities under
  `z ↦ z * M(z)`.
* `Papers.arxiv_2501_09208.trinomCoord`: the formal coordinate `z / (1 + z + α z^2)` for
  the residue substitutions in Lemmas 16 and 18.
* `Papers.arxiv_2501_09208.coeff_trinom_pow_mul`: the `1 + z + z^2 = 1 + z (1 + z)` expansion
  used across Section 9.

## Source correspondence

In `main.tex`:
* Section 4, Theorem 11 (`\TK`): `lagrangeInversion`.
* Section 4, Eqs. (4.1)–(4.2) (`\Ahh`, `\Aii`): `motzkinCoord`, `motzkinInv`,
  `motzkinCoord_inv_eq`, `derivative_motzkinInv`, `coeff_subst_z_mul_motzkinGF`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2501_09208

open HahnSeries PowerSeries
open scoped LaurentSeries PowerSeries

/-! ### Section 4: Lagrange inversion (Theorem 11) -/

/-- Residue invariance under `TauCeti.LaurentSeries.substAlgEquiv`:
`[X^(-1)] f(φ(X)) * φ'(X) = [X^(-1)] f(X)`. -/
theorem coeff_neg_one_substAlgEquiv_mul_derivative {K : Type*} [Field K]
    (φ : TauCeti.FormalCoordinate K) (f : K⸨X⸩) :
    (TauCeti.LaurentSeries.substAlgEquiv φ f *
      _root_.LaurentSeries.derivative K (φ.toPowerSeries : K⸨X⸩)).coeff (-1) = f.coeff (-1) := by
  rw [TauCeti.LaurentSeries.coe_substAlgEquiv]
  exact TauCeti.LaurentSeries.coeff_neg_one_substAlgHom_mul_derivative
    φ.constantCoeff_toPowerSeries φ.toPowerSeries_ne_zero φ.order_toPowerSeries f

/-- Substitution by a formal coordinate fixes constant Laurent series `HahnSeries.C c`. -/
theorem substAlgEquiv_C {K : Type*} [Field K] (φ : TauCeti.FormalCoordinate K) (c : K) :
    TauCeti.LaurentSeries.substAlgEquiv φ (HahnSeries.C c) = HahnSeries.C c := by
  rw [← HahnSeries.ofPowerSeries_C, TauCeti.LaurentSeries.substAlgEquiv_coe]
  congr 1
  exact φ.substAlgEquiv.commutes c

/-- Substitution of `single 1 1` by a formal coordinate `φ` gives `(φ.toPowerSeries : K⸨X⸩)`. -/
theorem substAlgEquiv_single_one {K : Type*} [Field K] (φ : TauCeti.FormalCoordinate K) :
    TauCeti.LaurentSeries.substAlgEquiv φ (single 1 1) = (φ.toPowerSeries : K⸨X⸩) := by
  rw [TauCeti.LaurentSeries.coe_substAlgEquiv]
  exact TauCeti.LaurentSeries.substAlgHom_single_one
    φ.constantCoeff_toPowerSeries φ.toPowerSeries_ne_zero

/-- **Theorem 11 (Lagrange inversion)** over any field `K`: if `f` is a formal coordinate over
`K` and `F = f⁻¹` is its compositional inverse, then for every Laurent series `g : K⸨X⸩` and
`n : ℤ`, `[X^n] g(F(X)) = [X^(-1)] g(X) * f(X)^(-n-1) * f'(X)`. -/
theorem lagrangeInversion {K : Type*} [Field K] (f : TauCeti.FormalCoordinate K) (g : K⸨X⸩)
    (n : ℤ) :
    (TauCeti.LaurentSeries.substAlgEquiv f⁻¹ g).coeff n =
      (g * (f.toPowerSeries : K⸨X⸩) ^ (-n - 1) *
        _root_.LaurentSeries.derivative K (f.toPowerSeries : K⸨X⸩)).coeff (-1) := by
  have h1 : (TauCeti.LaurentSeries.substAlgEquiv f⁻¹ g).coeff n =
      (TauCeti.LaurentSeries.substAlgEquiv f⁻¹ g * single (-n - 1) (1 : K)).coeff (-1) := by
    rw [HahnSeries.coeff_mul_single, mul_one, show (-1 : ℤ) - (-n - 1) = n by omega]
  rw [h1, ← coeff_neg_one_substAlgEquiv_mul_derivative f]
  congr 2
  rw [map_mul, ← TauCeti.LaurentSeries.substAlgEquiv_symm, AlgEquiv.apply_symm_apply]
  congr 1
  rw [TauCeti.LaurentSeries.coe_substAlgEquiv, TauCeti.LaurentSeries.substAlgHom_single,
    HahnSeries.C_one, one_mul]

/-! ### Equations (4.1)–(4.2): the formal coordinate `F(z) = z * M(z)` and its inverse `f(z)` -/

/-- Formal coordinate `F(z) = z * M(z)` in `TauCeti.FormalCoordinate R`. -/
@[expose] noncomputable def motzkinCoord {R : Type*} [CommRing R] (x y α : R) :
    TauCeti.FormalCoordinate R where
  toPowerSeries := PowerSeries.X * motzkinGF x y α
  constantCoeff_toPowerSeries := by simp
  isUnit_coeff_one := by
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff,
      constantCoeff_motzkinGF]
    exact isUnit_one

@[simp, grind =]
theorem motzkinCoord_toPowerSeries {R : Type*} [CommRing R] (x y α : R) :
    (motzkinCoord x y α).toPowerSeries = PowerSeries.X * motzkinGF x y α := rfl

/-- The quadratic denominator `1 + (x + y) z + α z^2` in `R⟦X⟧`. -/
@[expose] noncomputable def motzkinDenom {R : Type*} [CommRing R] (x y α : R) : R⟦X⟧ :=
  1 + PowerSeries.C (x + y) * PowerSeries.X + PowerSeries.C α * PowerSeries.X ^ 2

theorem isUnit_motzkinDenom {R : Type*} [CommRing R] (x y α : R) :
    IsUnit (motzkinDenom x y α) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [motzkinDenom])

/-- Multiplicative inverse `(1 + (x + y) z + α z^2)⁻¹` in `R⟦X⟧`. -/
@[expose] noncomputable def motzkinInvFactor {R : Type*} [CommRing R] (x y α : R) : R⟦X⟧ :=
  ((isUnit_motzkinDenom x y α).unit⁻¹ : R⟦X⟧ˣ).val

private theorem motzkinInvFactor_mul_denom {R : Type*} [CommRing R] (x y α : R) :
    motzkinInvFactor x y α * motzkinDenom x y α = 1 := by
  have hs : ((isUnit_motzkinDenom x y α).unit : R⟦X⟧ˣ).val = motzkinDenom x y α :=
    (isUnit_motzkinDenom x y α).unit_spec
  change ((isUnit_motzkinDenom x y α).unit⁻¹ : R⟦X⟧ˣ).val * motzkinDenom x y α = 1
  conv_lhs => rhs; rw [← hs]
  exact Units.inv_mul _

/-- Explicit compositional inverse coordinate `f(z) = z / (1 + (x + y) z + α z^2)` of `z * M(z)`. -/
@[expose] noncomputable def motzkinInv {R : Type*} [CommRing R] (x y α : R) :
    TauCeti.FormalCoordinate R where
  toPowerSeries := PowerSeries.X * motzkinInvFactor x y α
  constantCoeff_toPowerSeries := by simp
  isUnit_coeff_one := by
    have hu : PowerSeries.constantCoeff (motzkinInvFactor x y α) = 1 := by
      have hmul := congrArg PowerSeries.constantCoeff (motzkinInvFactor_mul_denom x y α)
      rw [map_mul, map_one] at hmul; simpa [motzkinDenom] using hmul
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff, hu]
    exact isUnit_one

/-- **Equation (4.1)**: `motzkinInv x y α` is the compositional inverse `(motzkinCoord x y α)⁻¹`. -/
theorem motzkinCoord_inv_eq {R : Type*} [CommRing R] (x y α : R) :
    (motzkinCoord x y α)⁻¹ = motzkinInv x y α := by
  symm
  rw [_root_.eq_inv_iff_mul_eq_one]
  ext1
  rw [TauCeti.FormalCoordinate.toPowerSeries_mul, TauCeti.FormalCoordinate.toPowerSeries_one]
  have hsub : PowerSeries.HasSubst (PowerSeries.X * motzkinGF x y α) :=
    (motzkinCoord x y α).hasSubst
  dsimp only [motzkinInv, motzkinCoord]
  rw [PowerSeries.subst_mul hsub, PowerSeries.subst_X hsub]
  have hden : (motzkinDenom x y α).subst (PowerSeries.X * motzkinGF x y α) = motzkinGF x y α := by
    simp only [motzkinDenom, PowerSeries.subst_add hsub, PowerSeries.subst_mul hsub,
      PowerSeries.subst_pow hsub, PowerSeries.subst_C, PowerSeries.subst_X hsub,
      PowerSeries.subst_one]
    change 1 + PowerSeries.C (x + y) * (PowerSeries.X * motzkinGF x y α) +
      PowerSeries.C α * (PowerSeries.X * motzkinGF x y α) ^ 2 = motzkinGF x y α
    have hM := motzkinGF_eq x y α; linear_combination -hM
  have hinv_mul : (motzkinInvFactor x y α).subst (PowerSeries.X * motzkinGF x y α) *
      motzkinGF x y α = 1 := by
    conv_lhs => rhs; rw [← hden]
    rw [← PowerSeries.subst_mul hsub, motzkinInvFactor_mul_denom, PowerSeries.subst_one]
  calc PowerSeries.X * motzkinGF x y α *
        (motzkinInvFactor x y α).subst (PowerSeries.X * motzkinGF x y α)
      = PowerSeries.X * ((motzkinInvFactor x y α).subst (PowerSeries.X * motzkinGF x y α) *
          motzkinGF x y α) := by ring
    _ = PowerSeries.X := by rw [hinv_mul, mul_one]

/-- Inverse relation `(motzkinInv x y α)⁻¹ = motzkinCoord x y α`. -/
theorem motzkinInv_inv_eq {R : Type*} [CommRing R] (x y α : R) :
    (motzkinInv x y α)⁻¹ = motzkinCoord x y α := by rw [← motzkinCoord_inv_eq, inv_inv]

private theorem motzkinDenom_laurent_ne_zero {K : Type*} [Field K] (x y α : K) :
    (1 + HahnSeries.C (x + y) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2 : K⸨X⸩) ≠ 0 := by
  intro h0; have hc := congrArg (fun s : K⸨X⸩ ↦ s.coeff 0) h0
  simp [HahnSeries.C_apply, pow_two, add_mul, single_mul_single] at hc

/-- Explicit formula for `(motzkinInv x y α).toPowerSeries` in `K⸨X⸩`. -/
theorem motzkinInv_coe {K : Type*} [Field K] (x y α : K) :
    ((motzkinInv x y α).toPowerSeries : K⸨X⸩) =
      single 1 1 / (1 + HahnSeries.C (x + y) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) := by
  let D : K⸨X⸩ := 1 + HahnSeries.C (x + y) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2
  have hD_coe : (motzkinDenom x y α : K⸨X⸩) = D := by
    simp [motzkinDenom, D, HahnSeries.ofPowerSeries_C]
  have hU : (motzkinInvFactor x y α : K⸨X⸩) = D⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← hD_coe, ← PowerSeries.coe_mul, motzkinInvFactor_mul_denom, PowerSeries.coe_one]
  change ((PowerSeries.X * motzkinInvFactor x y α : K⟦X⟧) : K⸨X⸩) = single 1 1 / D
  rw [PowerSeries.coe_mul, PowerSeries.coe_X, hU, div_eq_mul_inv]

/-- **Equation (4.2)**: `f'(z) = (1 - α z^2) / (1 + (x + y) z + α z^2)^2` in `K⸨X⸩`. -/
theorem derivative_motzkinInv {K : Type*} [Field K] (x y α : K) :
    _root_.LaurentSeries.derivative K ((motzkinInv x y α).toPowerSeries : K⸨X⸩) =
      (1 - HahnSeries.C α * single 1 1 ^ 2) /
        (1 + HahnSeries.C (x + y) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ 2 := by
  let D : K⸨X⸩ := 1 + HahnSeries.C (x + y) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2
  have hD_coe : (motzkinDenom x y α : K⸨X⸩) = D := by
    simp [motzkinDenom, D, HahnSeries.ofPowerSeries_C]
  have hderD : _root_.LaurentSeries.derivative K D =
      HahnSeries.C (x + y) + 2 * HahnSeries.C α * single 1 1 := by
    rw [← hD_coe, ← PowerSeries.coe_derivative]
    have hps : d⁄dX (motzkinDenom x y α) =
        PowerSeries.C (x + y) + PowerSeries.C (2 * α) * PowerSeries.X := by
      rw [motzkinDenom, map_add, map_add, PowerSeries.derivative_one, zero_add,
        Derivation.leibniz, Derivation.leibniz, PowerSeries.derivative_C, PowerSeries.derivative_C,
        PowerSeries.derivative_X, pow_two, Derivation.leibniz, PowerSeries.derivative_X]
      simp only [smul_eq_mul, mul_zero, add_zero, mul_one, ← two_mul, map_mul, map_ofNat]
      ring
    rw [hps, PowerSeries.coe_add, PowerSeries.coe_mul, PowerSeries.coe_X,
      HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_C, map_mul, map_ofNat]
  have hder1 : _root_.LaurentSeries.derivative K (single 1 (1 : K)) = 1 := by
    rw [← PowerSeries.coe_X, ← PowerSeries.coe_derivative, PowerSeries.derivative_X,
      PowerSeries.coe_one]
  rw [motzkinInv_coe, _root_.LaurentSeries.derivative_div, hder1, hderD]
  field_simp [motzkinDenom_laurent_ne_zero x y α]; ring

/-- Coefficient extraction after substituting `z ↦ z * M(z)`:
`[z^n] g(z * M(z)) = [z^n] (g(z) * (1 + (x + y) z + α z^2)^(n - 1) * (1 - α z^2))`. -/
theorem coeff_subst_z_mul_motzkinGF {K : Type*} [Field K] (x y α : K) (g : K⸨X⸩) (n : ℤ) :
    (TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord x y α) g).coeff n =
      (g * (1 + HahnSeries.C (x + y) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ (n - 1) *
        (1 - HahnSeries.C α * single 1 1 ^ 2)).coeff n := by
  let D : K⸨X⸩ := 1 + HahnSeries.C (x + y) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2
  rw [← motzkinInv_inv_eq, lagrangeInversion, derivative_motzkinInv, motzkinInv_coe,
    div_eq_mul_inv]
  have hsingle : (single 1 (1 : K) : K⸨X⸩) ^ (-n - 1) = single (-n - 1) 1 :=
    (RatFunc.single_zpow (-n - 1)).symm
  have hpow : (single 1 (1 : K) * D⁻¹) ^ (-n - 1) = single (-n - 1) 1 * D ^ (n + 1) := by
    rw [mul_zpow, inv_zpow, ← zpow_neg, show -(-n - 1) = n + 1 by omega, hsingle]
  have hD2 : D ^ (n + 1) / D ^ 2 = D ^ (n - 1) := by
    rw [div_eq_mul_inv, ← zpow_natCast D 2, ← zpow_neg,
      ← zpow_add₀ (motzkinDenom_laurent_ne_zero x y α),
      show n + 1 + -((2 : ℕ) : ℤ) = n - 1 by omega]
  rw [hpow, show g * (single (-n - 1) 1 * D ^ (n + 1)) *
      ((1 - HahnSeries.C α * single 1 1 ^ 2) / D ^ 2) =
      single (-n - 1) 1 * (g * D ^ (n - 1) * (1 - HahnSeries.C α * single 1 1 ^ 2)) from by
    rw [← hD2]; ring, HahnSeries.coeff_single_mul, one_mul, show (-1 : ℤ) - (-n - 1) = n by omega]

/-! ### Substitution images of `z / (1 - x z)` and `z / (1 - y z)` -/

private theorem one_add_C_mul_single_add_sq_ne_zero {K : Type*} [Field K] (c α : K) :
    (1 + HahnSeries.C c * single 1 1 + HahnSeries.C α * single 1 1 ^ 2 : K⸨X⸩) ≠ 0 := by
  intro h0; have hc := congrArg (fun s : K⸨X⸩ ↦ s.coeff 0) h0
  simp [HahnSeries.C_apply, pow_two, single_mul_single] at hc

/-- Under `z ↦ z * M(z)`, the inverse image of `z / (1 - x z)` is `z / (1 + y z + α z^2)`. -/
theorem motzkinCoord_laurentSubst_div_one_sub_x {K : Type*} [Field K] (x y α : K) :
    TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord x y α)
      (single 1 1 / (1 + HahnSeries.C y * single 1 1 + HahnSeries.C α * single 1 1 ^ 2)) =
      single 1 1 / (1 - HahnSeries.C x * single 1 1) := by
  have hinv_img : TauCeti.LaurentSeries.substAlgEquiv (motzkinInv x y α)
      (single 1 1 / (1 - HahnSeries.C x * single 1 1)) =
      single 1 1 / (1 + HahnSeries.C y * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) := by
    rw [map_div₀, map_sub, map_one (TauCeti.LaurentSeries.substAlgEquiv (motzkinInv x y α)),
      map_mul, substAlgEquiv_C, substAlgEquiv_single_one, motzkinInv_coe]
    have hD := motzkinDenom_laurent_ne_zero x y α
    have hsub : (1 - HahnSeries.C x * (single 1 1 /
        (1 + HahnSeries.C (x + y) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2)) : K⸨X⸩) =
        (1 + HahnSeries.C y * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) /
        (1 + HahnSeries.C (x + y) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) := by
      rw [eq_div_iff hD, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hD, map_add]; ring
    rw [hsub, div_div_div_cancel_right₀ hD]
  rw [← hinv_img, ← motzkinCoord_inv_eq, ← TauCeti.LaurentSeries.substAlgEquiv_symm,
    AlgEquiv.apply_symm_apply]

/-- Under `z ↦ z * M(z)`, the inverse image of `z / (1 - y z)` is `z / (1 + x z + α z^2)`. -/
theorem motzkinCoord_laurentSubst_div_one_sub_y {K : Type*} [Field K] (x y α : K) :
    TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord x y α)
      (single 1 1 / (1 + HahnSeries.C x * single 1 1 + HahnSeries.C α * single 1 1 ^ 2)) =
      single 1 1 / (1 - HahnSeries.C y * single 1 1) := by
  have hinv_img : TauCeti.LaurentSeries.substAlgEquiv (motzkinInv x y α)
      (single 1 1 / (1 - HahnSeries.C y * single 1 1)) =
      single 1 1 / (1 + HahnSeries.C x * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) := by
    rw [map_div₀, map_sub, map_one (TauCeti.LaurentSeries.substAlgEquiv (motzkinInv x y α)),
      map_mul, substAlgEquiv_C, substAlgEquiv_single_one, motzkinInv_coe]
    have hD := motzkinDenom_laurent_ne_zero x y α
    have hsub : (1 - HahnSeries.C y * (single 1 1 /
        (1 + HahnSeries.C (x + y) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2)) : K⸨X⸩) =
        (1 + HahnSeries.C x * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) /
        (1 + HahnSeries.C (x + y) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) := by
      rw [eq_div_iff hD, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hD, map_add]; ring
    rw [hsub, div_div_div_cancel_right₀ hD]
  rw [← hinv_img, ← motzkinCoord_inv_eq, ← TauCeti.LaurentSeries.substAlgEquiv_symm,
    AlgEquiv.apply_symm_apply]

/-- Substitution of `single 1 1` under `motzkinCoord x y α` equals `z * M(z)`. -/
theorem motzkinCoord_laurentSubst_single {K : Type*} [Field K] (x y α : K) :
    TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord x y α) (single 1 1) =
      single 1 1 * (motzkinGF x y α : K⸨X⸩) := by
  rw [substAlgEquiv_single_one, motzkinCoord_toPowerSeries, PowerSeries.coe_mul, PowerSeries.coe_X]

/-! ### The trinomial coordinate `v(z) = z / (1 + z + α z^2)` for Lemmas 16 and 18 -/

/-- Formal coordinate `v(z) = z / (1 + z + α z^2) = motzkinInv 1 0 α`. -/
@[expose] noncomputable def trinomCoord {R : Type*} [CommRing R] (α : R) :
    TauCeti.FormalCoordinate R :=
  motzkinInv 1 0 α

/-- Explicit formula for `trinomCoord α` in `K⸨X⸩`. -/
theorem trinomCoord_coe {K : Type*} [Field K] (α : K) :
    ((trinomCoord α).toPowerSeries : K⸨X⸩) =
      single 1 1 / (1 + single 1 1 + HahnSeries.C α * single 1 1 ^ 2) := by
  simpa [trinomCoord] using motzkinInv_coe (1 : K) 0 α

/-- Derivative of `trinomCoord α` in `K⸨X⸩`. -/
theorem derivative_trinomCoord {K : Type*} [Field K] (α : K) :
    _root_.LaurentSeries.derivative K ((trinomCoord α).toPowerSeries : K⸨X⸩) =
      (1 - HahnSeries.C α * single 1 1 ^ 2) /
        (1 + single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ 2 := by
  simpa [trinomCoord] using derivative_motzkinInv (1 : K) 0 α

/-! ### Expansion of `(z / (1 + z + z^2))^m` for Section 9 -/

private theorem one_add_X_inv_pow_mul {K : Type*} [Field K] (m : ℕ) :
    (PowerSeries.mk fun j ↦ ((zchoose (-(m : ℤ)) (j : ℤ) : ℤ) : K)) *
      (1 + PowerSeries.X) ^ m = 1 := by
  let P : K⟦X⟧ := PowerSeries.mk fun j ↦ ((zchoose (-(m : ℤ)) (j : ℤ) : ℤ) : K)
  have h1X_ne : (1 + single 1 (1 : K) : K⸨X⸩) ≠ 0 := by
    intro h0; have hc := congrArg (fun s : K⸨X⸩ ↦ s.coeff 0) h0; simp at hc
  have hP_coe : (P : K⸨X⸩) = (1 + single 1 (1 : K)) ^ (-(m : ℤ)) := by
    ext t
    rcases lt_or_ge t 0 with ht | ht
    · rw [PowerSeries.coeff_coe, ite_eq_left ht]
      have h1X : ((1 + PowerSeries.X : K⟦X⟧) : K⸨X⸩) = 1 + single 1 1 := by simp
      rw [← h1X, zpow_neg, zpow_natCast, ← PowerSeries.coe_pow]
      have huX : IsUnit ((1 + PowerSeries.X : K⟦X⟧) ^ m) :=
        (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)).pow m
      have hmul_ps : (1 + PowerSeries.X : K⟦X⟧) ^ m * (huX.unit⁻¹ : K⟦X⟧ˣ).val = 1 := by
        have hspec := huX.unit_spec
        conv_lhs => lhs; rw [← hspec]
        exact Units.mul_inv _
      have hinv : (((1 + PowerSeries.X : K⟦X⟧) ^ m : K⟦X⟧) : K⸨X⸩)⁻¹ =
          (((huX.unit⁻¹ : K⟦X⟧ˣ).val : K⟦X⟧) : K⸨X⸩) := by
        refine inv_eq_of_mul_eq_one_right ?_
        rw [← PowerSeries.coe_mul, hmul_ps, PowerSeries.coe_one]
      rw [hinv, PowerSeries.coeff_coe, ite_eq_left ht]
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le ht
      rw [PowerSeries.coeff_coe, ite_eq_right (by omega), Int.natAbs_natCast, PowerSeries.coeff_mk]
      simpa [show ¬((k : ℤ) < 0) by omega] using
        (coeff_one_add_C_mul_X_zpow (1 : K) (-(m : ℤ)) (k : ℤ)).symm
  have hprod : ((P * (1 + PowerSeries.X) ^ m : K⟦X⟧) : K⸨X⸩) = ((1 : K⟦X⟧) : K⸨X⸩) := by
    rw [PowerSeries.coe_mul, PowerSeries.coe_pow, PowerSeries.coe_add, PowerSeries.coe_one,
      PowerSeries.coe_X, hP_coe, ← zpow_natCast (1 + single 1 1) m,
      ← zpow_add₀ h1X_ne, neg_add_cancel, zpow_zero]
  exact HahnSeries.ofPowerSeries_injective hprod

/-- Coefficient extraction for `(z / (1 + z + z^2))^m * F(z)` using `1 + z + z^2 = 1 + z (1 + z)`:
for any `m ≥ 1`, `N : ℕ`, and `F : K⸨X⸩` with vanishing negative-degree coefficients,
`[z^N] ((z / (1 + z + z^2))^m * F)` expands as the finite sum over `k ∈ Icc m N` of
`(-1)^(k - m) * C(k - 1, m - 1) * [z^N] (z^k (1 + z)^(k - m) * F)`. -/
theorem coeff_trinom_pow_mul {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m) (N : ℕ)
    (F : K⸨X⸩) (hF : ∀ r : ℤ, r < 0 → F.coeff r = 0) :
    ((single 1 1 / (1 + single 1 1 + single 1 1 ^ 2)) ^ m * F).coeff (N : ℤ) =
      ∑ k ∈ Finset.Icc m N,
        ((-1 : ℤ) ^ (k - m) * zchoose ((k : ℤ) - 1) ((m : ℤ) - 1) : K) *
          (single 1 1 ^ k * (1 + single 1 1) ^ (k - m) * F).coeff (N : ℤ) := by
  let w : K⟦X⟧ := PowerSeries.X * (1 + PowerSeries.X)
  have hw0 : PowerSeries.constantCoeff w = 0 := by simp [w]
  have h1w : (1 + w : K⟦X⟧) = 1 + PowerSeries.X + PowerSeries.X ^ 2 := by
    simp [w, pow_two]; ring
  have hunit : IsUnit (1 + w) := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hw0])
  let invM : K⟦X⟧ := ((hunit.unit⁻¹ : K⟦X⟧ˣ) ^ m).val
  have hinvM_mul : invM * (1 + w) ^ m = 1 := by
    have hs : (hunit.unit : K⟦X⟧ˣ).val = 1 + w := hunit.unit_spec
    change ((hunit.unit⁻¹ : K⟦X⟧ˣ) ^ m).val * (1 + w) ^ m = 1
    conv_lhs => rhs; arg 1; rw [← hs]
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow, inv_mul_cancel, one_pow]; rfl
  let S : K⟦X⟧ := ∑ j ∈ Finset.range (N + 1),
    PowerSeries.C ((zchoose (-(m : ℤ)) (j : ℤ) : ℤ) : K) * w ^ j
  have hS_invM : ∀ n ≤ N, PowerSeries.coeff n S = PowerSeries.coeff n invM := by
    let P : K⟦X⟧ := PowerSeries.mk fun j ↦ ((zchoose (-(m : ℤ)) (j : ℤ) : ℤ) : K)
    have hP_mul : P * (1 + PowerSeries.X) ^ m = 1 := one_add_X_inv_pow_mul m
    have hsub : PowerSeries.HasSubst w := PowerSeries.HasSubst.of_constantCoeff_zero hw0
    have hP_subst : P.subst w = invM := by
      have hmul_eq : P.subst w * (1 + w) ^ m = 1 := by
        have := congrArg (PowerSeries.subst w) hP_mul
        rwa [PowerSeries.subst_mul hsub, PowerSeries.subst_pow hsub, PowerSeries.subst_add hsub,
          PowerSeries.subst_one, PowerSeries.subst_X hsub] at this
      calc P.subst w = P.subst w * ((1 + w) ^ m * invM) := by
            rw [mul_comm _ invM, hinvM_mul, mul_one]
        _ = (P.subst w * (1 + w) ^ m) * invM := by ring
        _ = invM := by rw [hmul_eq, one_mul]
    let Ptail : K⟦X⟧ := PowerSeries.mk fun j ↦
      ((zchoose (-(m : ℤ)) ((j + (N + 1) : ℕ) : ℤ) : ℤ) : K)
    have hP_split : P = (∑ j ∈ Finset.range (N + 1),
        PowerSeries.C ((zchoose (-(m : ℤ)) (j : ℤ) : ℤ) : K) * PowerSeries.X ^ j) +
        PowerSeries.X ^ (N + 1) * Ptail := by
      ext k
      rw [map_add, map_sum, PowerSeries.coeff_X_pow_mul']
      simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero,
        P, Ptail, PowerSeries.coeff_mk]
      have hsum_k : (∑ x ∈ Finset.range (N + 1), if k = x then
          ((zchoose (-(m : ℤ)) (x : ℤ) : ℤ) : K) else 0) =
          if k < N + 1 then ((zchoose (-(m : ℤ)) (k : ℤ) : ℤ) : K) else 0 := by
        rw [Finset.sum_ite_eq]; simp
      rw [hsum_k]
      split_ifs with h1 h2
      · omega
      · simp
      · rw [zero_add]; congr 3; omega
      · omega
    have hsubst_eq : invM = S + w ^ (N + 1) * Ptail.subst w := by
      rw [← hP_subst, hP_split, PowerSeries.subst_add hsub, PowerSeries.subst_mul hsub,
        PowerSeries.subst_pow hsub, PowerSeries.subst_X hsub]
      congr 1
      have hsum_sub : ∀ s : Finset ℕ,
          (∑ j ∈ s, PowerSeries.C ((zchoose (-(m : ℤ)) (j : ℤ) : ℤ) : K) *
            PowerSeries.X ^ j).subst w =
          ∑ j ∈ s, PowerSeries.C ((zchoose (-(m : ℤ)) (j : ℤ) : ℤ) : K) * w ^ j := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simp [PowerSeries.subst_zero]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, PowerSeries.subst_add hsub, ih,
            PowerSeries.subst_mul hsub, PowerSeries.subst_C, PowerSeries.subst_pow hsub,
            PowerSeries.subst_X hsub]
          rfl
      exact hsum_sub _
    intro n hn
    rw [hsubst_eq, map_add]
    have htail0 : PowerSeries.coeff n (w ^ (N + 1) * Ptail.subst w) = 0 := by
      have hwpow : w ^ (N + 1) * Ptail.subst w =
          PowerSeries.X ^ (N + 1) * ((1 + PowerSeries.X) ^ (N + 1) * Ptail.subst w) := by
        simp only [w, mul_pow]; ring
      rw [hwpow, PowerSeries.coeff_X_pow_mul']
      simp [show ¬N + 1 ≤ n by omega]
    rw [htail0, add_zero]
  have hpow_coe : (single 1 (1 : K) / (1 + single 1 1 + single 1 1 ^ 2)) ^ m =
      ((PowerSeries.X ^ m * invM : K⟦X⟧) : K⸨X⸩) := by
    have h1w_coe : ((1 + w : K⟦X⟧) : K⸨X⸩) = 1 + single 1 1 + single 1 1 ^ 2 := by
      rw [h1w]; simp
    have hinv_coe : (invM : K⸨X⸩) = ((1 + single 1 1 + single 1 1 ^ 2) ^ m)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← h1w_coe, ← PowerSeries.coe_pow, ← PowerSeries.coe_mul, hinvM_mul, PowerSeries.coe_one]
    rw [PowerSeries.coe_mul, PowerSeries.coe_pow, PowerSeries.coe_X, hinv_coe, div_pow,
      div_eq_mul_inv]
  rw [hpow_coe]
  have hmatch : (((PowerSeries.X ^ m * invM : K⟦X⟧) : K⸨X⸩) * F).coeff (N : ℤ) =
      (((PowerSeries.X ^ m * S : K⟦X⟧) : K⸨X⸩) * F).coeff (N : ℤ) := by
    rw [← sub_eq_zero, ← HahnSeries.coeff_sub, ← sub_mul, ← map_sub, ← mul_sub]
    rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    have hij' := Finset.mem_antidiagonal.mp hij
    by_cases hneg2 : ij.2 < 0
    · rw [hF ij.2 hneg2, mul_zero]
    · by_cases hneg1 : ij.1 < 0
      · rw [PowerSeries.coeff_coe, ite_eq_left hneg1, zero_mul]
      · obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hneg1)
        obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hneg2)
        rw [ha, PowerSeries.coeff_coe, ite_eq_right (by omega), Int.natAbs_natCast,
          PowerSeries.coeff_X_pow_mul']
        split_ifs with hma
        · rw [map_sub, hS_invM (a - m) (by omega), sub_self, zero_mul]
        · rw [zero_mul]
  rw [hmatch]
  have hS_coe : ((PowerSeries.X ^ m * S : K⟦X⟧) : K⸨X⸩) =
      ∑ j ∈ Finset.range (N + 1),
        HahnSeries.C ((zchoose (-(m : ℤ)) (j : ℤ) : ℤ) : K) *
          (single 1 1 ^ (m + j) * (1 + single 1 1) ^ j) := by
    simp only [S, Finset.mul_sum, map_sum, map_mul, map_pow, PowerSeries.coe_X,
      HahnSeries.ofPowerSeries_C, w, map_add, map_one]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, pow_add]; ring
  rw [hS_coe, Finset.sum_mul, HahnSeries.coeff_sum]
  have hsingle_pow : ∀ k : ℕ, (single 1 (1 : K) : K⸨X⸩) ^ k = single (k : ℤ) 1 := by
    intro k; induction k with
    | zero => simp [HahnSeries.single_zero_one]
    | succ k ih =>
      rw [pow_succ, ih, single_mul_single, mul_one, Nat.cast_succ]
  have hzero_tail : ∀ j ∈ Finset.range (N + 1), N < m + j →
      (HahnSeries.C ((zchoose (-(m : ℤ)) (j : ℤ) : ℤ) : K) *
        (single 1 1 ^ (m + j) * (1 + single 1 1) ^ j) * F).coeff (N : ℤ) = 0 := by
    intro j _ hgt
    rw [mul_assoc, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
    suffices ((single 1 (1 : K) ^ (m + j) * (1 + single 1 1) ^ j) * F).coeff (N : ℤ) = 0 by
      rw [this, mul_zero]
    rw [mul_assoc, hsingle_pow, HahnSeries.coeff_single_mul, one_mul]
    rw [show (1 + single 1 (1 : K) : K⸨X⸩) ^ j = (((1 + PowerSeries.X : K⟦X⟧) ^ j : K⟦X⟧) : K⸨X⸩)
      by simp]
    rw [HahnSeries.coeff_mul, Finset.sum_eq_zero]
    intro ij hij
    have hij' := Finset.mem_antidiagonal.mp hij
    by_cases h1 : ij.1 < 0
    · rw [PowerSeries.coeff_coe, ite_eq_left h1, zero_mul]
    · rw [hF ij.2 (by omega), mul_zero]
  by_cases hNm : N < m
  · rw [show Finset.Icc m N = ∅ from Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact Finset.sum_eq_zero fun j hj ↦ hzero_tail j hj (by omega)
  · rw [← Finset.sum_subset (Finset.range_mono (by omega : N - m + 1 ≤ N + 1)) (fun j hj hnot ↦
      hzero_tail j hj (by simp only [Finset.mem_range] at hnot; omega))]
    refine Finset.sum_bij (fun j _ ↦ m + j)
      (fun j hj ↦ by simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ by
        simp only [Finset.mem_Icc] at hk
        exact ⟨k - m, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun j _ ↦ ?_)
    rw [mul_assoc, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
      Nat.add_sub_cancel_left]
    congr 1
    have hzc : zchoose (-(m : ℤ)) (j : ℤ) =
        (-1 : ℤ) ^ j * zchoose (((m + j : ℕ) : ℤ) - 1) ((m : ℤ) - 1) := by
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have h1 := zchoose_neg_upper m' j
      rw [show (-(m' + 1 : ℤ)) = -((m'.succ : ℕ) : ℤ) by omega] at h1
      rw [h1, show ((m'.succ + j : ℕ) : ℤ) - 1 = ((m' + j : ℕ) : ℤ) by omega,
        show ((m'.succ : ℕ) : ℤ) - 1 = (m' : ℤ) by omega, zchoose_natCast_natCast,
        Nat.choose_symm_add]
    rw [hzc]; push_cast; ring

end Papers.arxiv_2501_09208
