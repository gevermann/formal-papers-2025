module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Khare, Avadh Saxena, "Linear
   Superposition of Quadratic Functions in a Fifth Order KdV-Type Equation", arXiv:2512.12173
   (v1), https://arxiv.org/abs/2512.12173v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12173.QuadraticBasis
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Degeneration

import Mathlib.Topology.Order.Basic

/-!
# Six Single-Term Quadratic Elliptic and Hyperbolic Solutions (Section 2)

Formalizes Solutions I–VI from Section 2 of Avinash Khare and Avadh Saxena,
"Linear Superposition of Quadratic Functions in a Fifth Order KdV-Type Equation"
(`arXiv:2512.12173v1`), including their travelling-wave ODE and full PDE verification,
PT-symmetry eigenvalues, hyperbolic limits as $k \to 1^-$ ($m = k^2 \to 1^-$), and
parameter sign relations.

## Main declarations

- `Papers.arxiv_2512_12173.solutionI`, `Papers.arxiv_2512_12173.IsSolIParams`:
  Solution I, $u(y) = A\,\mathrm{dn}^2(y, m)$ (Eqs. (5)–(6)).
- `Papers.arxiv_2512_12173.solutionII`, `Papers.arxiv_2512_12173.IsSolIIParams`:
  Solution II, $u(y) = A \sqrt{m}\,\mathrm{cn}(y, m)\,\mathrm{dn}(y, m)$ (Eqs. (7)–(8)).
- `Papers.arxiv_2512_12173.solutionIII`, `Papers.arxiv_2512_12173.IsSolIIIParams`:
  Solution III, hyperbolic limit $u(y) = A\,\mathrm{sech}^2(y)$ (Eqs. (9)–(10)), with
  pointwise convergence from Solutions I and II as $k \to 1^-$ and sign relation.
- `Papers.arxiv_2512_12173.solutionIV`, `Papers.arxiv_2512_12173.IsSolIVParams`:
  Solution IV, $u(y) = A \sqrt{m}\,\mathrm{sn}(y, m)\,\mathrm{dn}(y, m)$ (Eqs. (11)–(12)).
- `Papers.arxiv_2512_12173.solutionV`, `Papers.arxiv_2512_12173.IsSolVParams`:
  Solution V, $u(y) = A m\,\mathrm{sn}(y, m)\,\mathrm{cn}(y, m)$ (Eqs. (13)–(14)).
- `Papers.arxiv_2512_12173.solutionVI`, `Papers.arxiv_2512_12173.IsSolVIParams`:
  Solution VI, hyperbolic limit $u(y) = A\,\mathrm{sech}(y)\tanh(y)$ (Eqs. (15)–(16)), with
  pointwise convergence from Solutions IV and V as $k \to 1^-$ and sign relation.
- `Papers.arxiv_2512_12173.sign_relation_solI_II_III`,
  `Papers.arxiv_2512_12173.sign_relation_solIV_V_VI` (and per-solution lemmas
  `sign_relation_solI`–`sign_relation_solVI`): exact parameter-sign relations instantiating
  `IsSolIParams`–`IsSolVIParams`.

## Source correspondence

- `quadsup3.tex`, Section 2, Eqs. (5)–(16), and parameter-sign remarks
  (`quadsup3.tex:155-156`, `quadsup3.tex:195-196`).

## Formalization Notes

- In Eq. (12) (`quadsup3.tex:167`, Solution IV), $\beta \eta^2 = 10(2m - 1)$ omits
  the factor $\gamma \eta^4$; `IsSolIVParams` uses $\beta \eta^2 = 10(2m - 1)\gamma \eta^4$.
- In Eq. (14) (`quadsup3.tex:179`, Solution V), $\beta \eta^2 = 10(2 - m)$ omits
  $\gamma \eta^4$ and $v = [11 - 64(1 - m)]\gamma \eta^4$ has $11$ in place of $11 m^2$;
  `IsSolVParams` uses $\beta \eta^2 = 10(2 - m)\gamma \eta^4$ and
  $v = [11 m^2 - 64(1 - m)]\gamma \eta^4$.
- In the prose sign remarks (`quadsup3.tex:155-156` and `quadsup3.tex:195-196`), the claim that
  $v$ has sign opposite to $\gamma$ in Solution II holds iff $m > (43 - 24\sqrt{3})/11$, and the
  claim that $v$ shares the sign of $\gamma$ in Solution V holds iff $m > (24\sqrt{3} - 32)/11$.
-/

public section

namespace Papers.arxiv_2512_12173

open Filter Topology

private lemma jacobi_dn_sq_complex {k : ℝ} (hk : k ^ 2 < 1) (y : ℝ) :
    (TauCeti.Real.jacobiDn k y : ℂ) ^ 2 =
      1 - (k : ℂ) ^ 2 * (TauCeti.Real.jacobiSn k y : ℂ) ^ 2 := by
  exact_mod_cast (isEllipticTriple_jacobi hk).d_sq y

private lemma jacobi_sn_sq_add_cn_sq_complex (k y : ℝ) :
    (TauCeti.Real.jacobiSn k y : ℂ) ^ 2 + (TauCeti.Real.jacobiCn k y : ℂ) ^ 2 = 1 := by
  exact_mod_cast TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq k y

/-! ### Solution I: $u(y) = A\,\mathrm{dn}^2(y, m)$ (Eqs. (5)–(6)) -/

/-- Solution I (Eq. (5)): $U(y) = A\,\mathrm{dn}^2(y, k)$ with elliptic parameter $m = k^2$. -/
@[expose] noncomputable def solutionI (A k y : ℝ) : ℂ :=
  ((A * TauCeti.Real.jacobiDn k y ^ 2 : ℝ) : ℂ)

@[simp]
lemma solutionI_apply (A k y : ℝ) :
    solutionI A k y =
  ((A * TauCeti.Real.jacobiDn k y ^ 2 : ℝ) : ℂ) :=
  rfl

lemma solutionI_eq_quadCombination (A k : ℝ) :
    solutionI A k = quadCombination (A : ℂ) 0 0 0
      (TauCeti.Real.jacobiSn k) (TauCeti.Real.jacobiCn k) (TauCeti.Real.jacobiDn k) := by
  ext y
  simp [solutionI]

/-- Parameter constraints (Eq. (6)) for Solution I with $m = k^2$. -/
def IsSolIParams (α β γ : ℂ) (A k η v : ℝ) : Prop :=
  let m := k ^ 2
  α * (A : ℂ) ^ 2 = -360 * γ * ((η : ℂ) ^ 4) ∧
    β * ((η : ℂ) ^ 2) = ((-20 * (2 - m) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) ∧
    (v : ℂ) = ((-8 * (8 * m ^ 2 + 23 * (1 - m)) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4)

lemma isSolIParams_iff (α β γ : ℂ) (A k η v : ℝ) :
    IsSolIParams α β γ A k η v ↔
      let m := k ^ 2
      α * (A : ℂ) ^ 2 = -360 * γ * ((η : ℂ) ^ 4) ∧
        β * ((η : ℂ) ^ 2) = ((-20 * (2 - m) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) ∧
        (v : ℂ) = ((-8 * (8 * m ^ 2 + 23 * (1 - m)) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) :=
  Iff.rfl

/-- Solution I satisfies the travelling-wave ODE (Eq. (3)) for all $k^2 < 1$. -/
theorem isTravellingWaveODESol_solutionI {α β γ : ℂ} {A k η v : ℝ}
    (hk : k ^ 2 < 1) (hp : IsSolIParams α β γ A k η v) :
    IsTravellingWaveODESol α β γ η v (solutionI A k) := by
  rw [solutionI_eq_quadCombination]
  set h := isEllipticTriple_jacobi hk
  refine ⟨contDiff_quadCombination h (A : ℂ) 0 0 0, fun y ↦ ?_⟩
  rw [travellingWaveODEOperator_quadCombination h]
  rcases iteratedDeriv_quadDD h y with ⟨hd1, hd3, hd5⟩
  rw [hd1, hd3, hd5]
  rcases hp with ⟨hα, hβ, hv⟩
  have hd2C := jacobi_dn_sq_complex hk y
  set s : ℂ := (TauCeti.Real.jacobiSn k y : ℂ)
  set c : ℂ := (TauCeti.Real.jacobiCn k y : ℂ)
  set d : ℂ := (TauCeti.Real.jacobiDn k y : ℂ)
  simp only [quadCombination_apply, quadDD_apply, zero_mul, add_zero, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_ofNat, Complex.ofReal_one] at *
  linear_combination
    (-2 * (A : ℂ) ^ 3 * α * c * d ^ 3 * (k : ℂ) ^ 2 * s -
      720 * (A : ℂ) * c * d * (η : ℂ) ^ 4 * γ * (k : ℂ) ^ 4 * s ^ 3 +
      720 * (A : ℂ) * c * d * (η : ℂ) ^ 4 * γ * (k : ℂ) ^ 2 * s) * hd2C +
    (2 * (A : ℂ) * c * d ^ 3 * (k : ℂ) ^ 4 * s ^ 3 -
      2 * (A : ℂ) * c * d ^ 3 * (k : ℂ) ^ 2 * s) * hα +
    (-24 * (A : ℂ) * c * d * (k : ℂ) ^ 4 * s ^ 3 + 8 * (A : ℂ) * c * d * (k : ℂ) ^ 4 * s +
      8 * (A : ℂ) * c * d * (k : ℂ) ^ 2 * s) * hβ +
    (2 * (A : ℂ) * c * d * (k : ℂ) ^ 2 * s) * hv

/-- Solution I yields an exact travelling-wave solution of the fifth-order KdV PDE (Eq. (1)). -/
theorem isFifthOrderKdVSol_solutionI {α β γ : ℂ} {A k η v : ℝ}
    (hk : k ^ 2 < 1) (hp : IsSolIParams α β γ A k η v) :
    IsFifthOrderKdVSol α β γ (travellingWaveProfile (solutionI A k) η v) :=
  isFifthOrderKdVSol_travellingWaveProfile (isTravellingWaveODESol_solutionI hk hp)

/-- Solution I is real and even, hence PT-invariant with PT-eigenvalue $+1$. -/
theorem isPTInvariant_solutionI (A k : ℝ) : IsPTInvariant 1 (solutionI A k) :=
  isPTInvariant_one_of_real_even (fun y ↦ by simp [TauCeti.Real.jacobiDn_neg])

/-! ### Solution II: $u(y) = A\sqrt{m}\,\mathrm{cn}(y, m)\,\mathrm{dn}(y, m)$ (Eqs. (7)–(8)) -/

/-- Solution II (Eq. (7)): $U(y) = A k\,\mathrm{cn}(y, k)\,\mathrm{dn}(y, k)$ with $m = k^2$. -/
@[expose] noncomputable def solutionII (A k y : ℝ) : ℂ :=
  ((A * k * TauCeti.Real.jacobiCn k y * TauCeti.Real.jacobiDn k y : ℝ) : ℂ)

@[simp]
lemma solutionII_apply (A k y : ℝ) :
    solutionII A k y =
  ((A * k * TauCeti.Real.jacobiCn k y * TauCeti.Real.jacobiDn k y : ℝ) : ℂ) :=
  rfl

lemma solutionII_eq_quadCombination (A k : ℝ) :
    solutionII A k = quadCombination 0 ((A * k : ℝ) : ℂ) 0 0
      (TauCeti.Real.jacobiSn k) (TauCeti.Real.jacobiCn k) (TauCeti.Real.jacobiDn k) := by
  ext y
  simp [solutionII, mul_assoc]

/-- Parameter constraints (Eq. (8)) for Solution II with $m = k^2$. -/
def IsSolIIParams (α β γ : ℂ) (A k η v : ℝ) : Prop :=
  let m := k ^ 2
  α * (A : ℂ) ^ 2 = -360 * γ * ((η : ℂ) ^ 4) ∧
    β * ((η : ℂ) ^ 2) = ((-10 * (1 + m) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) ∧
    (v : ℂ) = ((-(86 * m - 11 * (1 + m ^ 2)) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4)

lemma isSolIIParams_iff (α β γ : ℂ) (A k η v : ℝ) :
    IsSolIIParams α β γ A k η v ↔
      let m := k ^ 2
      α * (A : ℂ) ^ 2 = -360 * γ * ((η : ℂ) ^ 4) ∧
        β * ((η : ℂ) ^ 2) = ((-10 * (1 + m) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) ∧
        (v : ℂ) = ((-(86 * m - 11 * (1 + m ^ 2)) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) :=
  Iff.rfl

/-- Solution II satisfies the travelling-wave ODE (Eq. (3)) for all $k^2 < 1$. -/
theorem isTravellingWaveODESol_solutionII {α β γ : ℂ} {A k η v : ℝ}
    (hk : k ^ 2 < 1) (hp : IsSolIIParams α β γ A k η v) :
    IsTravellingWaveODESol α β γ η v (solutionII A k) := by
  rw [solutionII_eq_quadCombination]
  set h := isEllipticTriple_jacobi hk
  refine ⟨contDiff_quadCombination h 0 ((A * k : ℝ) : ℂ) 0 0, fun y ↦ ?_⟩
  rw [travellingWaveODEOperator_quadCombination h]
  rcases iteratedDeriv_quadCD h y with ⟨hd1, hd3, hd5⟩
  rw [hd1, hd3, hd5]
  rcases hp with ⟨hα, hβ, hv⟩
  have hs2c2C := jacobi_sn_sq_add_cn_sq_complex k y
  have hd2C := jacobi_dn_sq_complex hk y
  set s : ℂ := (TauCeti.Real.jacobiSn k y : ℂ)
  set c : ℂ := (TauCeti.Real.jacobiCn k y : ℂ)
  set d : ℂ := (TauCeti.Real.jacobiDn k y : ℂ)
  simp only [quadCombination_apply, quadCD_apply, zero_mul, add_zero, zero_add,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_one] at *
  linear_combination
    (2 * (A : ℂ) ^ 3 * α * c ^ 2 * (k : ℂ) ^ 5 * s ^ 3 - (A : ℂ) ^ 3 * α * c ^ 2 * (k : ℂ) ^ 5 * s
      - (A : ℂ) ^ 3 * α * c ^ 2 * (k : ℂ) ^ 3 * s) * hd2C +
    (-2 * (A : ℂ) ^ 3 * α * (k : ℂ) ^ 7 * s ^ 5 + (A : ℂ) ^ 3 * α * (k : ℂ) ^ 7 * s ^ 3 +
      3 * (A : ℂ) ^ 3 * α * (k : ℂ) ^ 5 * s ^ 3 - (A : ℂ) ^ 3 * α * (k : ℂ) ^ 5 * s -
      (A : ℂ) ^ 3 * α * (k : ℂ) ^ 3 * s) * hs2c2C +
    (2 * (A : ℂ) * (k : ℂ) ^ 7 * s ^ 7 - 3 * (A : ℂ) * (k : ℂ) ^ 7 * s ^ 5 +
      (A : ℂ) * (k : ℂ) ^ 7 * s ^ 3 - 3 * (A : ℂ) * (k : ℂ) ^ 5 * s ^ 5 +
      4 * (A : ℂ) * (k : ℂ) ^ 5 * s ^ 3 - (A : ℂ) * (k : ℂ) ^ 5 * s +
      (A : ℂ) * (k : ℂ) ^ 3 * s ^ 3 - (A : ℂ) * (k : ℂ) ^ 3 * s) * hα +
    (24 * (A : ℂ) * (k : ℂ) ^ 5 * s ^ 5 - 20 * (A : ℂ) * (k : ℂ) ^ 5 * s ^ 3 +
      (A : ℂ) * (k : ℂ) ^ 5 * s - 20 * (A : ℂ) * (k : ℂ) ^ 3 * s ^ 3 +
      14 * (A : ℂ) * (k : ℂ) ^ 3 * s + (A : ℂ) * (k : ℂ) * s) * hβ +
    (-2 * (A : ℂ) * (k : ℂ) ^ 3 * s ^ 3 + (A : ℂ) * (k : ℂ) ^ 3 * s + (A : ℂ) * (k : ℂ) * s) * hv

/-- Solution II yields an exact travelling-wave solution of the fifth-order KdV PDE (Eq. (1)). -/
theorem isFifthOrderKdVSol_solutionII {α β γ : ℂ} {A k η v : ℝ}
    (hk : k ^ 2 < 1) (hp : IsSolIIParams α β γ A k η v) :
    IsFifthOrderKdVSol α β γ (travellingWaveProfile (solutionII A k) η v) :=
  isFifthOrderKdVSol_travellingWaveProfile (isTravellingWaveODESol_solutionII hk hp)

/-- Solution II is real and even, hence PT-invariant with PT-eigenvalue $+1$. -/
theorem isPTInvariant_solutionII (A k : ℝ) : IsPTInvariant 1 (solutionII A k) :=
  isPTInvariant_one_of_real_even (fun y ↦ by
    simp [TauCeti.Real.jacobiCn_neg, TauCeti.Real.jacobiDn_neg])

/-! ### Solution III: Hyperbolic limit $u(y) = A\,\mathrm{sech}^2(y)$ (Eqs. (9)–(10)) -/

/-- Solution III (Eq. (9)): $U(y) = A\,\mathrm{sech}^2(y)$ where
$\mathrm{sech}(y) = (\cosh y)^{-1}$. -/
@[expose] noncomputable def solutionIII (A y : ℝ) : ℂ :=
  ((A * ((Real.cosh y)⁻¹) ^ 2 : ℝ) : ℂ)

@[simp]
lemma solutionIII_apply (A y : ℝ) :
    solutionIII A y =
  ((A * ((Real.cosh y)⁻¹) ^ 2 : ℝ) : ℂ) :=
  rfl

lemma solutionIII_eq_quadCombination (A : ℝ) :
    solutionIII A = quadCombination (A : ℂ) 0 0 0
      Real.tanh (fun y ↦ (Real.cosh y)⁻¹) (fun y ↦ (Real.cosh y)⁻¹) := by
  ext y
  simp [solutionIII]

/-- Parameter constraints (Eq. (10)) for Solution III. -/
def IsSolIIIParams (α β γ : ℂ) (A η v : ℝ) : Prop :=
  α * (A : ℂ) ^ 2 = -360 * γ * ((η : ℂ) ^ 4) ∧
    β * ((η : ℂ) ^ 2) = -20 * γ * ((η : ℂ) ^ 4) ∧
    (v : ℂ) = -64 * γ * ((η : ℂ) ^ 4)

lemma isSolIIIParams_iff (α β γ : ℂ) (A η v : ℝ) :
    IsSolIIIParams α β γ A η v ↔
      α * (A : ℂ) ^ 2 = -360 * γ * ((η : ℂ) ^ 4) ∧
        β * ((η : ℂ) ^ 2) = -20 * γ * ((η : ℂ) ^ 4) ∧
        (v : ℂ) = -64 * γ * ((η : ℂ) ^ 4) :=
  Iff.rfl

/-- Solution III satisfies the travelling-wave ODE (Eq. (3)). -/
theorem isTravellingWaveODESol_solutionIII {α β γ : ℂ} {A η v : ℝ}
    (hp : IsSolIIIParams α β γ A η v) :
    IsTravellingWaveODESol α β γ η v (solutionIII A) := by
  rw [solutionIII_eq_quadCombination]
  set h := isEllipticTriple_hyperbolic
  refine ⟨contDiff_quadCombination h (A : ℂ) 0 0 0, fun y ↦ ?_⟩
  rw [travellingWaveODEOperator_quadCombination h]
  rcases iteratedDeriv_quadDD h y with ⟨hd1, hd3, hd5⟩
  rw [hd1, hd3, hd5]
  rcases hp with ⟨hα, hβ, hv⟩
  have hd2C : (((Real.cosh y : ℂ)⁻¹) ^ 2 = 1 - (Real.tanh y : ℂ) ^ 2) := by
    have h1 := h.d_sq y
    rw [one_mul] at h1
    exact_mod_cast h1
  set t : ℂ := (Real.tanh y : ℂ)
  set c : ℂ := (Real.cosh y : ℂ)⁻¹
  simp only [quadCombination_apply, quadDD_apply, zero_mul, add_zero, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_inv] at *
  linear_combination
    (-2 * (A : ℂ) * t * ((A : ℂ) ^ 2 * α * c ^ 4 + 12 * β * (η : ℂ) ^ 2 * t ^ 2 -
      8 * β * (η : ℂ) ^ 2 + 360 * c ^ 2 * (η : ℂ) ^ 4 * γ * t ^ 2 - 360 * c ^ 2 * (η : ℂ) ^ 4 * γ
      + 240 * (η : ℂ) ^ 4 * γ * t ^ 2 - 224 * (η : ℂ) ^ 4 * γ - (v : ℂ))) * hd2C +
    (2 * (A : ℂ) * c ^ 4 * t ^ 3 - 2 * (A : ℂ) * c ^ 4 * t) * hα +
    (24 * (A : ℂ) * t ^ 5 - 40 * (A : ℂ) * t ^ 3 + 16 * (A : ℂ) * t) * hβ +
    (-2 * (A : ℂ) * t ^ 3 + 2 * (A : ℂ) * t) * hv

/-- Solution III yields an exact travelling-wave solution of the fifth-order KdV PDE (Eq. (1)). -/
theorem isFifthOrderKdVSol_solutionIII {α β γ : ℂ} {A η v : ℝ}
    (hp : IsSolIIIParams α β γ A η v) :
    IsFifthOrderKdVSol α β γ (travellingWaveProfile (solutionIII A) η v) :=
  isFifthOrderKdVSol_travellingWaveProfile (isTravellingWaveODESol_solutionIII hp)

/-- Solution III is real and even, hence PT-invariant with PT-eigenvalue $+1$. -/
theorem isPTInvariant_solutionIII (A : ℝ) : IsPTInvariant 1 (solutionIII A) :=
  isPTInvariant_one_of_real_even (fun y ↦ by simp [Real.cosh_neg])

/-- Pointwise hyperbolic limit ($k \to 1^-$) of Solution I equals Solution III. -/
theorem tendsto_solutionI_nhdsLT_one (A y : ℝ) :
    Tendsto (fun k ↦ solutionI A k y) (𝓝[<] 1) (𝓝 (solutionIII A y)) := by
  have h1 := ((TauCeti.Real.tendsto_jacobiDn_nhdsLT_one y).pow 2).const_mul A
  have h2 : Tendsto (fun k ↦ ((A * TauCeti.Real.jacobiDn k y ^ 2 : ℝ) : ℂ)) (𝓝[<] 1)
      (𝓝 ((A * (1 / Real.cosh y) ^ 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp h1
  simpa [solutionI, solutionIII, one_div] using h2

/-- Pointwise hyperbolic limit ($k \to 1^-$) of Solution II equals Solution III. -/
theorem tendsto_solutionII_nhdsLT_one (A y : ℝ) :
    Tendsto (fun k ↦ solutionII A k y) (𝓝[<] 1) (𝓝 (solutionIII A y)) := by
  have hk : Tendsto (fun k : ℝ ↦ A * k) (𝓝[<] 1) (𝓝 (A * 1)) :=
    (tendsto_const_nhds.mul tendsto_id).mono_left nhdsWithin_le_nhds
  have hcn := TauCeti.Real.tendsto_jacobiCn_nhdsLT_one y
  have hdn := TauCeti.Real.tendsto_jacobiDn_nhdsLT_one y
  have hprod := (hk.mul hcn).mul hdn
  have h2 := Complex.continuous_ofReal.continuousAt.tendsto.comp hprod
  have hlim :
      ((A * 1 * (1 / Real.cosh y) * (1 / Real.cosh y) : ℝ) : ℂ) = solutionIII A y := by
    simp only [solutionIII]
    push_cast
    ring
  rw [hlim] at h2
  exact h2

/-! ### Solution IV: $u(y) = A\sqrt{m}\,\mathrm{sn}(y, m)\,\mathrm{dn}(y, m)$ (Eqs. (11)–(12)) -/

/-- Solution IV (Eq. (11)): $U(y) = A k\,\mathrm{sn}(y, k)\,\mathrm{dn}(y, k)$ with $m = k^2$. -/
@[expose] noncomputable def solutionIV (A k y : ℝ) : ℂ :=
  ((A * k * TauCeti.Real.jacobiSn k y * TauCeti.Real.jacobiDn k y : ℝ) : ℂ)

@[simp]
lemma solutionIV_apply (A k y : ℝ) :
    solutionIV A k y =
  ((A * k * TauCeti.Real.jacobiSn k y * TauCeti.Real.jacobiDn k y : ℝ) : ℂ) :=
  rfl

lemma solutionIV_eq_quadCombination (A k : ℝ) :
    solutionIV A k = quadCombination 0 0 ((A * k : ℝ) : ℂ) 0
      (TauCeti.Real.jacobiSn k) (TauCeti.Real.jacobiCn k) (TauCeti.Real.jacobiDn k) := by
  ext y
  simp [solutionIV, mul_assoc]

/-- Parameter constraints (Eq. (12), with $\gamma \eta^4$ restored in $\beta \eta^2$) for
Solution IV with $m = k^2$. -/
def IsSolIVParams (α β γ : ℂ) (A k η v : ℝ) : Prop :=
  let m := k ^ 2
  α * (A : ℂ) ^ 2 = 360 * γ * ((η : ℂ) ^ 4) ∧
    β * ((η : ℂ) ^ 2) = ((10 * (2 * m - 1) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) ∧
    (v : ℂ) = ((11 + 64 * m * (1 - m) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4)

lemma isSolIVParams_iff (α β γ : ℂ) (A k η v : ℝ) :
    IsSolIVParams α β γ A k η v ↔
      let m := k ^ 2
      α * (A : ℂ) ^ 2 = 360 * γ * ((η : ℂ) ^ 4) ∧
        β * ((η : ℂ) ^ 2) = ((10 * (2 * m - 1) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) ∧
        (v : ℂ) = ((11 + 64 * m * (1 - m) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) :=
  Iff.rfl

/-- Solution IV satisfies the travelling-wave ODE (Eq. (3)) for all $k^2 < 1$. -/
theorem isTravellingWaveODESol_solutionIV {α β γ : ℂ} {A k η v : ℝ}
    (hk : k ^ 2 < 1) (hp : IsSolIVParams α β γ A k η v) :
    IsTravellingWaveODESol α β γ η v (solutionIV A k) := by
  rw [solutionIV_eq_quadCombination]
  set h := isEllipticTriple_jacobi hk
  refine ⟨contDiff_quadCombination h 0 0 ((A * k : ℝ) : ℂ) 0, fun y ↦ ?_⟩
  rw [travellingWaveODEOperator_quadCombination h]
  rcases iteratedDeriv_quadSD h y with ⟨hd1, hd3, hd5⟩
  rw [hd1, hd3, hd5]
  rcases hp with ⟨hα, hβ, hv⟩
  have hd2C := jacobi_dn_sq_complex hk y
  set s : ℂ := (TauCeti.Real.jacobiSn k y : ℂ)
  set c : ℂ := (TauCeti.Real.jacobiCn k y : ℂ)
  set d : ℂ := (TauCeti.Real.jacobiDn k y : ℂ)
  simp only [quadCombination_apply, quadSD_apply, zero_mul, add_zero, zero_add,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_one] at *
  linear_combination
    (-2 * (A : ℂ) ^ 3 * α * c * (k : ℂ) ^ 5 * s ^ 4 +
      (A : ℂ) ^ 3 * α * c * (k : ℂ) ^ 3 * s ^ 2) * hd2C +
    (2 * (A : ℂ) * c * (k : ℂ) ^ 7 * s ^ 6 - 3 * (A : ℂ) * c * (k : ℂ) ^ 5 * s ^ 4 +
      (A : ℂ) * c * (k : ℂ) ^ 3 * s ^ 2) * hα +
    (-24 * (A : ℂ) * c * (k : ℂ) ^ 5 * s ^ 4 + 8 * (A : ℂ) * c * (k : ℂ) ^ 5 * s ^ 2 +
      20 * (A : ℂ) * c * (k : ℂ) ^ 3 * s ^ 2 - 4 * (A : ℂ) * c * (k : ℂ) ^ 3 -
      (A : ℂ) * c * (k : ℂ)) * hβ +
    (2 * (A : ℂ) * c * (k : ℂ) ^ 3 * s ^ 2 - (A : ℂ) * c * (k : ℂ)) * hv

/-- Solution IV yields an exact travelling-wave solution of the fifth-order KdV PDE (Eq. (1)). -/
theorem isFifthOrderKdVSol_solutionIV {α β γ : ℂ} {A k η v : ℝ}
    (hk : k ^ 2 < 1) (hp : IsSolIVParams α β γ A k η v) :
    IsFifthOrderKdVSol α β γ (travellingWaveProfile (solutionIV A k) η v) :=
  isFifthOrderKdVSol_travellingWaveProfile (isTravellingWaveODESol_solutionIV hk hp)

/-- Solution IV is real and odd, hence PT-invariant with PT-eigenvalue $-1$. -/
theorem isPTInvariant_solutionIV (A k : ℝ) : IsPTInvariant (-1) (solutionIV A k) :=
  isPTInvariant_neg_one_of_real_odd (fun y ↦ by
    simp [TauCeti.Real.jacobiSn_neg, TauCeti.Real.jacobiDn_neg])

/-! ### Solution V: $u(y) = A m\,\mathrm{sn}(y, m)\,\mathrm{cn}(y, m)$ (Eqs. (13)–(14)) -/

/-- Solution V (Eq. (13)): $U(y) = A k^2\,\mathrm{sn}(y, k)\,\mathrm{cn}(y, k)$ with $m = k^2$. -/
@[expose] noncomputable def solutionV (A k y : ℝ) : ℂ :=
  ((A * k ^ 2 * TauCeti.Real.jacobiSn k y * TauCeti.Real.jacobiCn k y : ℝ) : ℂ)

@[simp]
lemma solutionV_apply (A k y : ℝ) :
    solutionV A k y =
  ((A * k ^ 2 * TauCeti.Real.jacobiSn k y * TauCeti.Real.jacobiCn k y : ℝ) : ℂ) :=
  rfl

lemma solutionV_eq_quadCombination (A k : ℝ) :
    solutionV A k = quadCombination 0 0 0 ((A * k ^ 2 : ℝ) : ℂ)
      (TauCeti.Real.jacobiSn k) (TauCeti.Real.jacobiCn k) (TauCeti.Real.jacobiDn k) := by
  ext y
  simp [solutionV, mul_assoc]

/-- Parameter constraints (Eq. (14), repaired with $\gamma \eta^4$ in $\beta \eta^2$ and
$11 m^2$ in $v$) for Solution V with $m = k^2$. -/
def IsSolVParams (α β γ : ℂ) (A k η v : ℝ) : Prop :=
  let m := k ^ 2
  α * (A : ℂ) ^ 2 = 360 * γ * ((η : ℂ) ^ 4) ∧
    β * ((η : ℂ) ^ 2) = ((10 * (2 - m) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) ∧
    (v : ℂ) = ((11 * m ^ 2 - 64 * (1 - m) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4)

lemma isSolVParams_iff (α β γ : ℂ) (A k η v : ℝ) :
    IsSolVParams α β γ A k η v ↔
      let m := k ^ 2
      α * (A : ℂ) ^ 2 = 360 * γ * ((η : ℂ) ^ 4) ∧
        β * ((η : ℂ) ^ 2) = ((10 * (2 - m) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) ∧
        (v : ℂ) = ((11 * m ^ 2 - 64 * (1 - m) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) :=
  Iff.rfl

/-- Solution V satisfies the travelling-wave ODE (Eq. (3)) for all $k^2 < 1$. -/
theorem isTravellingWaveODESol_solutionV {α β γ : ℂ} {A k η v : ℝ}
    (hk : k ^ 2 < 1) (hp : IsSolVParams α β γ A k η v) :
    IsTravellingWaveODESol α β γ η v (solutionV A k) := by
  rw [solutionV_eq_quadCombination]
  set h := isEllipticTriple_jacobi hk
  refine ⟨contDiff_quadCombination h 0 0 0 ((A * k ^ 2 : ℝ) : ℂ), fun y ↦ ?_⟩
  rw [travellingWaveODEOperator_quadCombination h]
  rcases iteratedDeriv_quadSC h y with ⟨hd1, hd3, hd5⟩
  rw [hd1, hd3, hd5]
  rcases hp with ⟨hα, hβ, hv⟩
  have hs2c2C := jacobi_sn_sq_add_cn_sq_complex k y
  set s : ℂ := (TauCeti.Real.jacobiSn k y : ℂ)
  set c : ℂ := (TauCeti.Real.jacobiCn k y : ℂ)
  set d : ℂ := (TauCeti.Real.jacobiDn k y : ℂ)
  simp only [quadCombination_apply, quadSC_apply, zero_mul, add_zero, zero_add,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_one] at *
  linear_combination
    (-2 * (A : ℂ) ^ 3 * α * d * (k : ℂ) ^ 6 * s ^ 4 +
      (A : ℂ) ^ 3 * α * d * (k : ℂ) ^ 6 * s ^ 2) * hs2c2C +
    (2 * (A : ℂ) * d * (k : ℂ) ^ 6 * s ^ 6 - 3 * (A : ℂ) * d * (k : ℂ) ^ 6 * s ^ 4 +
      (A : ℂ) * d * (k : ℂ) ^ 6 * s ^ 2) * hα +
    (-24 * (A : ℂ) * d * (k : ℂ) ^ 4 * s ^ 4 + 20 * (A : ℂ) * d * (k : ℂ) ^ 4 * s ^ 2 -
      (A : ℂ) * d * (k : ℂ) ^ 4 + 8 * (A : ℂ) * d * (k : ℂ) ^ 2 * s ^ 2 -
      4 * (A : ℂ) * d * (k : ℂ) ^ 2) * hβ +
    (2 * (A : ℂ) * d * (k : ℂ) ^ 2 * s ^ 2 - (A : ℂ) * d * (k : ℂ) ^ 2) * hv

/-- Solution V yields an exact travelling-wave solution of the fifth-order KdV PDE (Eq. (1)). -/
theorem isFifthOrderKdVSol_solutionV {α β γ : ℂ} {A k η v : ℝ}
    (hk : k ^ 2 < 1) (hp : IsSolVParams α β γ A k η v) :
    IsFifthOrderKdVSol α β γ (travellingWaveProfile (solutionV A k) η v) :=
  isFifthOrderKdVSol_travellingWaveProfile (isTravellingWaveODESol_solutionV hk hp)

/-- Solution V is real and odd, hence PT-invariant with PT-eigenvalue $-1$. -/
theorem isPTInvariant_solutionV (A k : ℝ) : IsPTInvariant (-1) (solutionV A k) :=
  isPTInvariant_neg_one_of_real_odd (fun y ↦ by
    simp [TauCeti.Real.jacobiSn_neg, TauCeti.Real.jacobiCn_neg])

/-! ### Solution VI: Hyperbolic limit $u(y) = A\,\mathrm{sech}(y)\tanh(y)$ (Eqs. (15)–(16)) -/

/-- Solution VI (Eq. (15)): $U(y) = A\,\mathrm{sech}(y)\tanh(y)$. -/
@[expose] noncomputable def solutionVI (A y : ℝ) : ℂ :=
  ((A * (Real.cosh y)⁻¹ * Real.tanh y : ℝ) : ℂ)

@[simp]
lemma solutionVI_apply (A y : ℝ) :
    solutionVI A y =
  ((A * (Real.cosh y)⁻¹ * Real.tanh y : ℝ) : ℂ) :=
  rfl

lemma solutionVI_eq_quadCombination (A : ℝ) :
    solutionVI A = quadCombination 0 0 (A : ℂ) 0
      Real.tanh (fun y ↦ (Real.cosh y)⁻¹) (fun y ↦ (Real.cosh y)⁻¹) := by
  ext y
  simp [solutionVI, mul_comm, mul_left_comm]

/-- Parameter constraints (Eq. (16)) for Solution VI. -/
def IsSolVIParams (α β γ : ℂ) (A η v : ℝ) : Prop :=
  α * (A : ℂ) ^ 2 = 360 * γ * ((η : ℂ) ^ 4) ∧
    β * ((η : ℂ) ^ 2) = 10 * γ * ((η : ℂ) ^ 4) ∧
    (v : ℂ) = 11 * γ * ((η : ℂ) ^ 4)

lemma isSolVIParams_iff (α β γ : ℂ) (A η v : ℝ) :
    IsSolVIParams α β γ A η v ↔
      α * (A : ℂ) ^ 2 = 360 * γ * ((η : ℂ) ^ 4) ∧
        β * ((η : ℂ) ^ 2) = 10 * γ * ((η : ℂ) ^ 4) ∧
        (v : ℂ) = 11 * γ * ((η : ℂ) ^ 4) :=
  Iff.rfl

/-- Solution VI satisfies the travelling-wave ODE (Eq. (3)). -/
theorem isTravellingWaveODESol_solutionVI {α β γ : ℂ} {A η v : ℝ}
    (hp : IsSolVIParams α β γ A η v) :
    IsTravellingWaveODESol α β γ η v (solutionVI A) := by
  rw [solutionVI_eq_quadCombination]
  set h := isEllipticTriple_hyperbolic
  refine ⟨contDiff_quadCombination h 0 0 (A : ℂ) 0, fun y ↦ ?_⟩
  rw [travellingWaveODEOperator_quadCombination h]
  rcases iteratedDeriv_quadSD h y with ⟨hd1, hd3, hd5⟩
  rw [hd1, hd3, hd5]
  rcases hp with ⟨hα, hβ, hv⟩
  have hd2C : (((Real.cosh y : ℂ)⁻¹) ^ 2 = 1 - (Real.tanh y : ℂ) ^ 2) := by
    have h1 := h.d_sq y
    rw [one_mul] at h1
    exact_mod_cast h1
  set t : ℂ := (Real.tanh y : ℂ)
  set c : ℂ := (Real.cosh y : ℂ)⁻¹
  simp only [quadCombination_apply, quadSD_apply, zero_mul, add_zero, zero_add,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_inv] at *
  linear_combination
    (-2 * (A : ℂ) ^ 3 * α * c * t ^ 4 + (A : ℂ) ^ 3 * α * c * t ^ 2) * hd2C +
    (2 * (A : ℂ) * c * t ^ 6 - 3 * (A : ℂ) * c * t ^ 4 + (A : ℂ) * c * t ^ 2) * hα +
    (-24 * (A : ℂ) * c * t ^ 4 + 28 * (A : ℂ) * c * t ^ 2 - 5 * (A : ℂ) * c) * hβ +
    (2 * (A : ℂ) * c * t ^ 2 - (A : ℂ) * c) * hv

/-- Solution VI yields an exact travelling-wave solution of the fifth-order KdV PDE (Eq. (1)). -/
theorem isFifthOrderKdVSol_solutionVI {α β γ : ℂ} {A η v : ℝ}
    (hp : IsSolVIParams α β γ A η v) :
    IsFifthOrderKdVSol α β γ (travellingWaveProfile (solutionVI A) η v) :=
  isFifthOrderKdVSol_travellingWaveProfile (isTravellingWaveODESol_solutionVI hp)

/-- Solution VI is real and odd, hence PT-invariant with PT-eigenvalue $-1$. -/
theorem isPTInvariant_solutionVI (A : ℝ) : IsPTInvariant (-1) (solutionVI A) :=
  isPTInvariant_neg_one_of_real_odd (fun y ↦ by simp [Real.cosh_neg, Real.tanh_neg])

/-- Pointwise hyperbolic limit ($k \to 1^-$) of Solution IV equals Solution VI. -/
theorem tendsto_solutionIV_nhdsLT_one (A y : ℝ) :
    Tendsto (fun k ↦ solutionIV A k y) (𝓝[<] 1) (𝓝 (solutionVI A y)) := by
  have hk : Tendsto (fun k : ℝ ↦ A * k) (𝓝[<] 1) (𝓝 (A * 1)) :=
    (tendsto_const_nhds.mul tendsto_id).mono_left nhdsWithin_le_nhds
  have hsn := TauCeti.Real.tendsto_jacobiSn_nhdsLT_one y
  have hdn := TauCeti.Real.tendsto_jacobiDn_nhdsLT_one y
  have hprod := (hk.mul hsn).mul hdn
  have h2 := Complex.continuous_ofReal.continuousAt.tendsto.comp hprod
  have hlim : ((A * 1 * Real.tanh y * (1 / Real.cosh y) : ℝ) : ℂ) = solutionVI A y := by
    simp only [solutionVI]
    push_cast
    ring
  rw [hlim] at h2
  exact h2

/-- Pointwise hyperbolic limit ($k \to 1^-$) of Solution V equals Solution VI. -/
theorem tendsto_solutionV_nhdsLT_one (A y : ℝ) :
    Tendsto (fun k ↦ solutionV A k y) (𝓝[<] 1) (𝓝 (solutionVI A y)) := by
  have hk : Tendsto (fun k : ℝ ↦ A * k ^ 2) (𝓝[<] 1) (𝓝 (A * 1 ^ 2)) :=
    (tendsto_const_nhds.mul (tendsto_id.pow 2)).mono_left nhdsWithin_le_nhds
  have hsn := TauCeti.Real.tendsto_jacobiSn_nhdsLT_one y
  have hcn := TauCeti.Real.tendsto_jacobiCn_nhdsLT_one y
  have hprod := (hk.mul hsn).mul hcn
  have h2 := Complex.continuous_ofReal.continuousAt.tendsto.comp hprod
  have hlim : ((A * 1 ^ 2 * Real.tanh y * (1 / Real.cosh y) : ℝ) : ℂ) = solutionVI A y := by
    simp only [solutionVI]
    push_cast
    ring
  rw [hlim] at h2
  exact h2

/-! ### Parameter Sign Relations (Section 2 Remarks) -/

private lemma neg_sign_relations_of_coeffs {α β γ A η v cβ cv : ℝ}
    (hA : A ≠ 0) (hη : η ≠ 0) (hγ : γ ≠ 0)
    (hα : α * A ^ 2 = -360 * γ * η ^ 4)
    (hβ : β * η ^ 2 = -cβ * γ * η ^ 4)
    (hv : v = -cv * γ * η ^ 4) :
    α * γ < 0 ∧ (β * γ < 0 ↔ 0 < cβ) ∧ (v * γ < 0 ↔ 0 < cv) := by
  have hA2 : 0 < A ^ 2 := sq_pos_of_ne_zero hA
  have hη2 : 0 < η ^ 2 := sq_pos_of_ne_zero hη
  have hη4 : 0 < η ^ 4 := by positivity
  have hγ2 : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ
  have hγη : 0 < γ ^ 2 * η ^ 4 := mul_pos hγ2 hη4
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (α * γ) * A ^ 2 = -360 * (γ ^ 2 * η ^ 4) := by
      calc (α * γ) * A ^ 2 = (α * A ^ 2) * γ := by ring
        _ = (-360 * γ * η ^ 4) * γ := by rw [hα]
        _ = -360 * (γ ^ 2 * η ^ 4) := by ring
    nlinarith
  · have h1 : (β * γ) * η ^ 2 = -(cβ * (γ ^ 2 * η ^ 4)) := by
      calc (β * γ) * η ^ 2 = (β * η ^ 2) * γ := by ring
        _ = (-cβ * γ * η ^ 4) * γ := by rw [hβ]
        _ = -(cβ * (γ ^ 2 * η ^ 4)) := by ring
    constructor
    · intro hβγ
      have hneg : (β * γ) * η ^ 2 < 0 := mul_neg_of_neg_of_pos hβγ hη2
      rw [h1] at hneg
      have hpos : 0 < cβ * (γ ^ 2 * η ^ 4) := by linarith
      exact (mul_pos_iff_of_pos_right hγη).mp hpos
    · intro hcβ
      have hpos : 0 < cβ * (γ ^ 2 * η ^ 4) := mul_pos hcβ hγη
      have hneg : (β * γ) * η ^ 2 < 0 := by rw [h1]; linarith
      nlinarith
  · have h1 : v * γ = -(cv * (γ ^ 2 * η ^ 4)) := by rw [hv]; ring
    constructor
    · intro hvγ
      rw [h1] at hvγ
      have hpos : 0 < cv * (γ ^ 2 * η ^ 4) := by linarith
      exact (mul_pos_iff_of_pos_right hγη).mp hpos
    · intro hcv
      have hpos : 0 < cv * (γ ^ 2 * η ^ 4) := mul_pos hcv hγη
      rw [h1]
      linarith

private lemma pos_sign_relations_of_coeffs {α β γ A η v cβ cv : ℝ}
    (hA : A ≠ 0) (hη : η ≠ 0) (hγ : γ ≠ 0)
    (hα : α * A ^ 2 = 360 * γ * η ^ 4)
    (hβ : β * η ^ 2 = cβ * γ * η ^ 4)
    (hv : v = cv * γ * η ^ 4) :
    0 < α * γ ∧ (0 < β * γ ↔ 0 < cβ) ∧ (0 < v * γ ↔ 0 < cv) := by
  have hA2 : 0 < A ^ 2 := sq_pos_of_ne_zero hA
  have hη2 : 0 < η ^ 2 := sq_pos_of_ne_zero hη
  have hη4 : 0 < η ^ 4 := by positivity
  have hγ2 : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ
  have hγη : 0 < γ ^ 2 * η ^ 4 := mul_pos hγ2 hη4
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (α * γ) * A ^ 2 = 360 * (γ ^ 2 * η ^ 4) := by
      calc (α * γ) * A ^ 2 = (α * A ^ 2) * γ := by ring
        _ = (360 * γ * η ^ 4) * γ := by rw [hα]
        _ = 360 * (γ ^ 2 * η ^ 4) := by ring
    nlinarith
  · have h1 : (β * γ) * η ^ 2 = cβ * (γ ^ 2 * η ^ 4) := by
      calc (β * γ) * η ^ 2 = (β * η ^ 2) * γ := by ring
        _ = (cβ * γ * η ^ 4) * γ := by rw [hβ]
        _ = cβ * (γ ^ 2 * η ^ 4) := by ring
    constructor
    · intro hβγ
      have hpos : 0 < (β * γ) * η ^ 2 := mul_pos hβγ hη2
      rw [h1] at hpos
      exact (mul_pos_iff_of_pos_right hγη).mp hpos
    · intro hcβ
      have hpos : 0 < cβ * (γ ^ 2 * η ^ 4) := mul_pos hcβ hγη
      rw [← h1] at hpos
      nlinarith
  · have h1 : v * γ = cv * (γ ^ 2 * η ^ 4) := by rw [hv]; ring
    rw [h1]
    exact mul_pos_iff_of_pos_right hγη

private lemma solII_vel_coeff_pos_iff {m : ℝ} (hm : m ≤ 1) :
    0 < 86 * m - 11 * (1 + m ^ 2) ↔ (43 - 24 * Real.sqrt 3) / 11 < m := by
  have hsqrt : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hfac :
      11 * (86 * m - 11 * (1 + m ^ 2)) =
        (43 + 24 * Real.sqrt 3 - 11 * m) * (11 * m - (43 - 24 * Real.sqrt 3)) := by
    calc 11 * (86 * m - 11 * (1 + m ^ 2))
        = 576 * 3 - (11 * m - 43) ^ 2 := by ring
      _ = 576 * (Real.sqrt 3) ^ 2 - (11 * m - 43) ^ 2 := by rw [hsqrt]
      _ = (43 + 24 * Real.sqrt 3 - 11 * m) * (11 * m - (43 - 24 * Real.sqrt 3)) := by ring
  have hpos_left : 0 < 43 + 24 * Real.sqrt 3 - 11 * m := by
    have hsqrt_nonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    linarith
  constructor
  · intro h
    have hmul : 0 < (43 + 24 * Real.sqrt 3 - 11 * m) * (11 * m - (43 - 24 * Real.sqrt 3)) := by
      rw [← hfac]; linarith
    have hright : 0 < 11 * m - (43 - 24 * Real.sqrt 3) :=
      (mul_pos_iff_of_pos_left hpos_left).mp hmul
    linarith
  · intro hm_gt
    have hright : 0 < 11 * m - (43 - 24 * Real.sqrt 3) := by linarith
    have hmul : 0 < 11 * (86 * m - 11 * (1 + m ^ 2)) := by
      rw [hfac]
      exact mul_pos hpos_left hright
    linarith

private lemma solV_vel_coeff_pos_iff {m : ℝ} (hm : 0 ≤ m) :
    0 < 11 * m ^ 2 - 64 * (1 - m) ↔ (24 * Real.sqrt 3 - 32) / 11 < m := by
  have hsqrt : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hfac :
      11 * (11 * m ^ 2 - 64 * (1 - m)) =
        (11 * m + 32 + 24 * Real.sqrt 3) * (11 * m - (24 * Real.sqrt 3 - 32)) := by
    calc 11 * (11 * m ^ 2 - 64 * (1 - m))
        = (11 * m + 32) ^ 2 - 576 * 3 := by ring
      _ = (11 * m + 32) ^ 2 - 576 * (Real.sqrt 3) ^ 2 := by rw [hsqrt]
      _ = (11 * m + 32 + 24 * Real.sqrt 3) * (11 * m - (24 * Real.sqrt 3 - 32)) := by ring
  have hpos_left : 0 < 11 * m + 32 + 24 * Real.sqrt 3 := by
    have hsqrt_nonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    linarith
  constructor
  · intro h
    have hmul : 0 < (11 * m + 32 + 24 * Real.sqrt 3) * (11 * m - (24 * Real.sqrt 3 - 32)) := by
      rw [← hfac]; linarith
    have hright : 0 < 11 * m - (24 * Real.sqrt 3 - 32) :=
      (mul_pos_iff_of_pos_left hpos_left).mp hmul
    linarith
  · intro hm_gt
    have hright : 0 < 11 * m - (24 * Real.sqrt 3 - 32) := by linarith
    have hmul : 0 < 11 * (11 * m ^ 2 - 64 * (1 - m)) := by
      rw [hfac]
      exact mul_pos hpos_left hright
    linarith

/-- For real parameters in Solution I (`IsSolIParams`) with $A \ne 0$, $\eta \ne 0$,
$\gamma \ne 0$, and $0 \le m \le 1$ ($m = k^2$), $\alpha$, $\beta$, and $v$ share the same sign,
opposite to $\gamma$. -/
theorem sign_relation_solI {α β γ A k η v : ℝ}
    (hA : A ≠ 0) (hη : η ≠ 0) (hγ : γ ≠ 0) (hk : k ^ 2 ≤ 1)
    (hp : IsSolIParams (α : ℂ) (β : ℂ) (γ : ℂ) A k η v) :
    α * γ < 0 ∧ β * γ < 0 ∧ v * γ < 0 := by
  rcases hp with ⟨hαC, hβC, hvC⟩
  have hα : α * A ^ 2 = -360 * γ * η ^ 4 := by exact_mod_cast hαC
  have hβ : β * η ^ 2 = -(20 * (2 - k ^ 2)) * γ * η ^ 4 := by
    apply Complex.ofReal_inj.mp
    push_cast at hβC ⊢
    linear_combination hβC
  have hv : v = -(8 * (8 * (k ^ 2) ^ 2 + 23 * (1 - k ^ 2))) * γ * η ^ 4 := by
    apply Complex.ofReal_inj.mp
    push_cast at hvC ⊢
    linear_combination hvC
  rcases neg_sign_relations_of_coeffs hA hη hγ hα hβ hv with ⟨h1, h2, h3⟩
  have hcβ : 0 < 20 * (2 - k ^ 2) := by linarith
  have hcv : 0 < 8 * (8 * (k ^ 2) ^ 2 + 23 * (1 - k ^ 2)) := by
    nlinarith [sq_nonneg (k ^ 2 - 23 / 16)]
  exact ⟨h1, h2.mpr hcβ, h3.mpr hcv⟩

/-- For real parameters in Solution II (`IsSolIIParams`) with $A \ne 0$, $\eta \ne 0$,
$\gamma \ne 0$, and $0 \le m \le 1$ ($m = k^2$), $\alpha$ and $\beta$ always have sign opposite
to $\gamma$, while $v$ has sign opposite to $\gamma$ if and only if
$m > (43 - 24\sqrt{3}) / 11$. -/
theorem sign_relation_solII {α β γ A k η v : ℝ}
    (hA : A ≠ 0) (hη : η ≠ 0) (hγ : γ ≠ 0) (hk : k ^ 2 ≤ 1)
    (hp : IsSolIIParams (α : ℂ) (β : ℂ) (γ : ℂ) A k η v) :
    α * γ < 0 ∧ β * γ < 0 ∧ (v * γ < 0 ↔ (43 - 24 * Real.sqrt 3) / 11 < k ^ 2) := by
  rcases hp with ⟨hαC, hβC, hvC⟩
  have hα : α * A ^ 2 = -360 * γ * η ^ 4 := by exact_mod_cast hαC
  have hβ : β * η ^ 2 = -(10 * (1 + k ^ 2)) * γ * η ^ 4 := by
    apply Complex.ofReal_inj.mp
    push_cast at hβC ⊢
    linear_combination hβC
  have hv : v = -(86 * k ^ 2 - 11 * (1 + (k ^ 2) ^ 2)) * γ * η ^ 4 := by
    apply Complex.ofReal_inj.mp
    push_cast at hvC ⊢
    linear_combination hvC
  rcases neg_sign_relations_of_coeffs hA hη hγ hα hβ hv with ⟨h1, h2, h3⟩
  have hcβ : 0 < 10 * (1 + k ^ 2) := by positivity
  exact ⟨h1, h2.mpr hcβ, h3.trans (solII_vel_coeff_pos_iff hk)⟩

/-- For real parameters in Solution III (`IsSolIIIParams`) with $A \ne 0$, $\eta \ne 0$,
$\gamma \ne 0$, $\alpha$, $\beta$, and $v$ share the same sign, opposite to $\gamma$. -/
theorem sign_relation_solIII {α β γ A η v : ℝ}
    (hA : A ≠ 0) (hη : η ≠ 0) (hγ : γ ≠ 0)
    (hp : IsSolIIIParams (α : ℂ) (β : ℂ) (γ : ℂ) A η v) :
    α * γ < 0 ∧ β * γ < 0 ∧ v * γ < 0 := by
  rcases hp with ⟨hαC, hβC, hvC⟩
  have hα : α * A ^ 2 = -360 * γ * η ^ 4 := by exact_mod_cast hαC
  have hβ : β * η ^ 2 = -20 * γ * η ^ 4 := by exact_mod_cast hβC
  have hv : v = -64 * γ * η ^ 4 := by exact_mod_cast hvC
  rcases neg_sign_relations_of_coeffs hA hη hγ hα hβ hv with ⟨h1, h2, h3⟩
  exact ⟨h1, h2.mpr (by norm_num), h3.mpr (by norm_num)⟩

/-- Section 2 parameter-sign summary for Solutions I, II, and III (`quadsup3.tex:155-156`),
instantiating `IsSolIParams`, `IsSolIIParams`, and `IsSolIIIParams` for real parameters
($A \ne 0$, $\eta \ne 0$, $\gamma \ne 0$, $0 \le m \le 1$ with $m = k^2$). For Solutions I and
III, $\alpha$, $\beta$, and $v$ unconditionally share the opposite sign to $\gamma$; for
Solution II, $\alpha$ and $\beta$ have opposite sign to $\gamma$, whereas $v$ has opposite sign
to $\gamma$ if and only if $m > (43 - 24\sqrt{3}) / 11$. -/
theorem sign_relation_solI_II_III {α β γ A k η v : ℝ}
    (hA : A ≠ 0) (hη : η ≠ 0) (hγ : γ ≠ 0) (hk : k ^ 2 ≤ 1) :
    (IsSolIParams (α : ℂ) (β : ℂ) (γ : ℂ) A k η v →
      α * γ < 0 ∧ β * γ < 0 ∧ v * γ < 0) ∧
    (IsSolIIParams (α : ℂ) (β : ℂ) (γ : ℂ) A k η v →
      α * γ < 0 ∧ β * γ < 0 ∧ (v * γ < 0 ↔ (43 - 24 * Real.sqrt 3) / 11 < k ^ 2)) ∧
    (IsSolIIIParams (α : ℂ) (β : ℂ) (γ : ℂ) A η v →
      α * γ < 0 ∧ β * γ < 0 ∧ v * γ < 0) :=
  ⟨sign_relation_solI hA hη hγ hk, sign_relation_solII hA hη hγ hk,
    sign_relation_solIII hA hη hγ⟩

/-- For real parameters in Solution IV (`IsSolIVParams`) with $A \ne 0$, $\eta \ne 0$,
$\gamma \ne 0$, and $0 \le m \le 1$ ($m = k^2$), $\alpha$ and $v$ always share the sign of
$\gamma$, while $\beta$ shares the sign of $\gamma$ if and only if $m > 1 / 2$. -/
theorem sign_relation_solIV {α β γ A k η v : ℝ}
    (hA : A ≠ 0) (hη : η ≠ 0) (hγ : γ ≠ 0) (hk : k ^ 2 ≤ 1)
    (hp : IsSolIVParams (α : ℂ) (β : ℂ) (γ : ℂ) A k η v) :
    0 < α * γ ∧ (0 < β * γ ↔ 1 / 2 < k ^ 2) ∧ 0 < v * γ := by
  rcases hp with ⟨hαC, hβC, hvC⟩
  have hα : α * A ^ 2 = 360 * γ * η ^ 4 := by exact_mod_cast hαC
  have hβ : β * η ^ 2 = (10 * (2 * k ^ 2 - 1)) * γ * η ^ 4 := by
    apply Complex.ofReal_inj.mp
    push_cast at hβC ⊢
    linear_combination hβC
  have hv : v = (11 + 64 * k ^ 2 * (1 - k ^ 2)) * γ * η ^ 4 := by
    apply Complex.ofReal_inj.mp
    push_cast at hvC ⊢
    linear_combination hvC
  rcases pos_sign_relations_of_coeffs hA hη hγ hα hβ hv with ⟨h1, h2, h3⟩
  have hm0 : 0 ≤ k ^ 2 := sq_nonneg k
  have hcv : 0 < 11 + 64 * k ^ 2 * (1 - k ^ 2) := by
    have hprod : 0 ≤ k ^ 2 * (1 - k ^ 2) := mul_nonneg hm0 (sub_nonneg.mpr hk)
    linarith
  have hcβ_iff : 0 < 10 * (2 * k ^ 2 - 1) ↔ 1 / 2 < k ^ 2 := by
    constructor <;> intro h <;> linarith
  exact ⟨h1, h2.trans hcβ_iff, h3.mpr hcv⟩

/-- For real parameters in Solution V (`IsSolVParams`) with $A \ne 0$, $\eta \ne 0$,
$\gamma \ne 0$, and $0 \le m \le 1$ ($m = k^2$), $\alpha$ and $\beta$ always share the sign of
$\gamma$, while $v$ shares the sign of $\gamma$ if and only if
$m > (24\sqrt{3} - 32) / 11$. -/
theorem sign_relation_solV {α β γ A k η v : ℝ}
    (hA : A ≠ 0) (hη : η ≠ 0) (hγ : γ ≠ 0) (hk : k ^ 2 ≤ 1)
    (hp : IsSolVParams (α : ℂ) (β : ℂ) (γ : ℂ) A k η v) :
    0 < α * γ ∧ 0 < β * γ ∧ (0 < v * γ ↔ (24 * Real.sqrt 3 - 32) / 11 < k ^ 2) := by
  rcases hp with ⟨hαC, hβC, hvC⟩
  have hα : α * A ^ 2 = 360 * γ * η ^ 4 := by exact_mod_cast hαC
  have hβ : β * η ^ 2 = (10 * (2 - k ^ 2)) * γ * η ^ 4 := by
    apply Complex.ofReal_inj.mp
    push_cast at hβC ⊢
    linear_combination hβC
  have hv : v = (11 * (k ^ 2) ^ 2 - 64 * (1 - k ^ 2)) * γ * η ^ 4 := by
    apply Complex.ofReal_inj.mp
    push_cast at hvC ⊢
    linear_combination hvC
  rcases pos_sign_relations_of_coeffs hA hη hγ hα hβ hv with ⟨h1, h2, h3⟩
  have hcβ : 0 < 10 * (2 - k ^ 2) := by linarith
  exact ⟨h1, h2.mpr hcβ, h3.trans (solV_vel_coeff_pos_iff (sq_nonneg k))⟩

/-- For real parameters in Solution VI (`IsSolVIParams`) with $A \ne 0$, $\eta \ne 0$,
$\gamma \ne 0$, $\alpha$, $\beta$, $\gamma$, and $v$ all share the same sign. -/
theorem sign_relation_solVI {α β γ A η v : ℝ}
    (hA : A ≠ 0) (hη : η ≠ 0) (hγ : γ ≠ 0)
    (hp : IsSolVIParams (α : ℂ) (β : ℂ) (γ : ℂ) A η v) :
    0 < α * γ ∧ 0 < β * γ ∧ 0 < v * γ := by
  rcases hp with ⟨hαC, hβC, hvC⟩
  have hα : α * A ^ 2 = 360 * γ * η ^ 4 := by exact_mod_cast hαC
  have hβ : β * η ^ 2 = 10 * γ * η ^ 4 := by exact_mod_cast hβC
  have hv : v = 11 * γ * η ^ 4 := by exact_mod_cast hvC
  rcases pos_sign_relations_of_coeffs hA hη hγ hα hβ hv with ⟨h1, h2, h3⟩
  exact ⟨h1, h2.mpr (by norm_num), h3.mpr (by norm_num)⟩

/-- Section 2 parameter-sign summary for Solutions IV, V, and VI (`quadsup3.tex:195-196`),
instantiating `IsSolIVParams`, `IsSolVParams`, and `IsSolVIParams` for real parameters
($A \ne 0$, $\eta \ne 0$, $\gamma \ne 0$, $0 \le m \le 1$ with $m = k^2$). For Solution VI,
$\alpha$, $\beta$, $\gamma$, and $v$ unconditionally share the same sign; for Solution IV, they
share the same sign if and only if $m > 1 / 2$; for Solution V, $\alpha$ and $\beta$ share the
sign of $\gamma$, whereas $v$ shares the sign of $\gamma$ if and only if
$m > (24\sqrt{3} - 32) / 11$. -/
theorem sign_relation_solIV_V_VI {α β γ A k η v : ℝ}
    (hA : A ≠ 0) (hη : η ≠ 0) (hγ : γ ≠ 0) (hk : k ^ 2 ≤ 1) :
    (IsSolIVParams (α : ℂ) (β : ℂ) (γ : ℂ) A k η v →
      0 < α * γ ∧ (0 < β * γ ↔ 1 / 2 < k ^ 2) ∧ 0 < v * γ) ∧
    (IsSolVParams (α : ℂ) (β : ℂ) (γ : ℂ) A k η v →
      0 < α * γ ∧ 0 < β * γ ∧ (0 < v * γ ↔ (24 * Real.sqrt 3 - 32) / 11 < k ^ 2)) ∧
    (IsSolVIParams (α : ℂ) (β : ℂ) (γ : ℂ) A η v →
      0 < α * γ ∧ 0 < β * γ ∧ 0 < v * γ) :=
  ⟨sign_relation_solIV hA hη hγ hk, sign_relation_solV hA hη hγ hk,
    sign_relation_solVI hA hη hγ⟩

end Papers.arxiv_2512_12173
