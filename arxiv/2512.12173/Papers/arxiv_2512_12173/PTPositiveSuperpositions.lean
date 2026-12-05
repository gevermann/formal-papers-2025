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
# Complex PT-Invariant Superposed Solutions with PT-Eigenvalue +1 (Section 4, Part 1)

Formalizes Solutions IX–XIII from Section 4 of Avinash Khare and Avadh Saxena,
"Linear Superposition of Quadratic Functions in a Fifth Order KdV-Type Equation"
(`arXiv:2512.12173v1`), proving that each complex linear superposition ($B = \pm A$)
satisfies the travelling-wave ODE (Eq. (3)), the full fifth-order KdV-type PDE (Eq. (1)),
and PT-invariance with PT-eigenvalue $+1$, and that Solutions IX–XII converge pointwise
as $k \to 1^-$ ($m = k^2 \to 1^-$) to the hyperbolic Solution XIII.

## Main declarations

- `Papers.arxiv_2512_12173.solutionIX`, `Papers.arxiv_2512_12173.IsSolIXParams`:
  Solution IX, $u(y) = A\,\mathrm{dn}^2(y, m) + i B m\,\mathrm{cn}(y, m)\,\mathrm{sn}(y, m)$
  (Eqs. (21)–(22)).
- `Papers.arxiv_2512_12173.solutionX`, `Papers.arxiv_2512_12173.IsSolXParams`:
  Solution X, $u(y) = A\,\mathrm{dn}^2(y, m) + i B\sqrt{m}\,\mathrm{dn}(y, m)\,\mathrm{sn}(y, m)$
  (Eqs. (23)–(24)).
- `Papers.arxiv_2512_12173.solutionXI`, `Papers.arxiv_2512_12173.IsSolXIParams`:
  Solution XI,
  $u(y) = A\sqrt{m}\,\mathrm{cn}(y, m)\,\mathrm{dn}(y, m)
    + i B m\,\mathrm{sn}(y, m)\,\mathrm{cn}(y, m)$
  (Eqs. (25)–(26)).
- `Papers.arxiv_2512_12173.solutionXII`, `Papers.arxiv_2512_12173.IsSolXIIParams`:
  Solution XII,
  $u(y) = \sqrt{m}[A\,\mathrm{cn}(y, m)\,\mathrm{dn}(y, m)
    + i B\,\mathrm{sn}(y, m)\,\mathrm{dn}(y, m)]$
  (Eqs. (27)–(28)).
- `Papers.arxiv_2512_12173.solutionXIII`, `Papers.arxiv_2512_12173.IsSolXIIIParams`:
  Solution XIII, hyperbolic limit $u(y) = A\,\mathrm{sech}^2(y) + i B\,\mathrm{sech}(y)\tanh(y)$
  (Eqs. (29)–(30)), with pointwise convergence from Solutions IX–XII as $k \to 1^-$.

## Source correspondence

- `quadsup3.tex`, Section 4, Eqs.–.

## Formalization Notes

- In Eq. (`quadsup3.tex:277`, Solution XI), the wave velocity is printed as
  $v = -[4 - 11 m (1 - m)]\gamma \eta^4$ with a minus sign before $11 m(1 - m)$;
  `IsSolXIParams` uses the true velocity $v = -[4 + 11 m (1 - m)]\gamma \eta^4$.
-/

public section

namespace Papers.arxiv_2512_12173

open Filter Topology

private lemma complex_params_and_jacobi {k A B : ℝ} (hk : k ^ 2 < 1) (hB2 : B ^ 2 = A ^ 2) (y : ℝ) :
    (B : ℂ) ^ 2 = (A : ℂ) ^ 2 ∧
      (TauCeti.Real.jacobiSn k y : ℂ) ^ 2 + (TauCeti.Real.jacobiCn k y : ℂ) ^ 2 = 1 ∧
      (TauCeti.Real.jacobiDn k y : ℂ) ^ 2 =
        1 - (k : ℂ) ^ 2 * (TauCeti.Real.jacobiSn k y : ℂ) ^ 2 :=
  ⟨by exact_mod_cast hB2,
    by exact_mod_cast TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq k y,
    by exact_mod_cast (isEllipticTriple_jacobi hk).d_sq y⟩

/-! ### Solution IX:
$u(y) = A\,\mathrm{dn}^2(y, m) + i B m\,\mathrm{cn}(y, m)\,\mathrm{sn}(y, m)$ (Eqs. (21)–(22)) -/

/-- Solution IX (Eq. (21)):
$U(y) = A\,\mathrm{dn}^2(y, k) + i B k^2\,\mathrm{cn}(y, k)\,\mathrm{sn}(y, k)$ with $m = k^2$. -/
@[expose] noncomputable def solutionIX (A B k y : ℝ) : ℂ :=
  ((A * TauCeti.Real.jacobiDn k y ^ 2 : ℝ) : ℂ) +
    Complex.I * ((B * k ^ 2 * TauCeti.Real.jacobiCn k y * TauCeti.Real.jacobiSn k y : ℝ) : ℂ)

@[simp]
lemma solutionIX_apply (A B k y : ℝ) :
    solutionIX A B k y =
  ((A * TauCeti.Real.jacobiDn k y ^ 2 : ℝ) : ℂ) +
    Complex.I * ((B * k ^ 2 * TauCeti.Real.jacobiCn k y * TauCeti.Real.jacobiSn k y : ℝ) : ℂ) :=
  rfl

lemma solutionIX_eq_quadCombination (A B k : ℝ) :
    solutionIX A B k = quadCombination (A : ℂ) 0 0 (Complex.I * ((B * k ^ 2 : ℝ) : ℂ))
      (TauCeti.Real.jacobiSn k) (TauCeti.Real.jacobiCn k) (TauCeti.Real.jacobiDn k) := by
  ext y
  simp [solutionIX]
  ring

/-- Parameter constraints (Eq. (22)) for Solution IX with $B = \pm A$ ($B^2 = A^2$) and
$m = k^2$. -/
def IsSolIXParams (α β γ : ℂ) (A B k η v : ℝ) : Prop :=
  let m := k ^ 2
  B ^ 2 = A ^ 2 ∧
    α * (A : ℂ) ^ 2 = -90 * γ * ((η : ℂ) ^ 4) ∧
    β * ((η : ℂ) ^ 2) = ((-5 * (2 - m) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) ∧
    (v : ℂ) = ((-(4 * m ^ 2 + 34 * (1 - m)) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4)

lemma isSolIXParams_iff (α β γ : ℂ) (A B k η v : ℝ) :
    IsSolIXParams α β γ A B k η v ↔
      let m := k ^ 2
      B ^ 2 = A ^ 2 ∧
        α * (A : ℂ) ^ 2 = -90 * γ * ((η : ℂ) ^ 4) ∧
        β * ((η : ℂ) ^ 2) = ((-5 * (2 - m) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) ∧
        (v : ℂ) = ((-(4 * m ^ 2 + 34 * (1 - m)) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) :=
  Iff.rfl

/-- Solution IX satisfies the travelling-wave ODE (Eq. (3)) for both $B = A$ and $B = -A$
whenever $k^2 < 1$. -/
theorem isTravellingWaveODESol_solutionIX {α β γ : ℂ} {A B k η v : ℝ}
    (hk : k ^ 2 < 1) (hp : IsSolIXParams α β γ A B k η v) :
    IsTravellingWaveODESol α β γ η v (solutionIX A B k) := by
  rw [solutionIX_eq_quadCombination]
  set h := isEllipticTriple_jacobi hk
  refine ⟨contDiff_quadCombination h (A : ℂ) 0 0 (Complex.I * ((B * k ^ 2 : ℝ) : ℂ)), fun y ↦ ?_⟩
  rw [travellingWaveODEOperator_quadCombination h]
  rcases iteratedDeriv_quadDD h y with ⟨hd1_1, hd3_1, hd5_1⟩
  rcases iteratedDeriv_quadSC h y with ⟨hd1_4, hd3_4, hd5_4⟩
  rw [hd1_1, hd3_1, hd5_1, hd1_4, hd3_4, hd5_4]
  rcases hp with ⟨hB2, hα, hβ, hv⟩
  rcases complex_params_and_jacobi hk hB2 y with ⟨hB2C, hs2c2C, hd2C⟩
  set s : ℂ := (TauCeti.Real.jacobiSn k y : ℂ); set c : ℂ := (TauCeti.Real.jacobiCn k y : ℂ)
  set d : ℂ := (TauCeti.Real.jacobiDn k y : ℂ)
  simp only [quadCombination_apply, quadDD_apply, quadSC_apply, zero_mul, add_zero,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_one] at *
  linear_combination
    (-(B : ℂ) ^ 2 * α * c * d * (k : ℂ) ^ 4 * s * (2 * (A : ℂ) * c ^ 2 * (k : ℂ) ^ 2 * s ^ 2 +
      4 * (A : ℂ) * d ^ 2 * s ^ 2 - 2 * (A : ℂ) * d ^ 2 +
      2 * (B : ℂ) * Complex.I * c * (k : ℂ) ^ 2 * s ^ 3 -
      (B : ℂ) * Complex.I * c * (k : ℂ) ^ 2 * s)) * Complex.I_sq +
    (2 * (A : ℂ) * α * c ^ 3 * d * (k : ℂ) ^ 6 * s ^ 3 +
      4 * (A : ℂ) * α * c * d ^ 3 * (k : ℂ) ^ 4 * s ^ 3 -
      2 * (A : ℂ) * α * c * d ^ 3 * (k : ℂ) ^ 4 * s +
      2 * (B : ℂ) * Complex.I * α * c ^ 2 * d * (k : ℂ) ^ 6 * s ^ 4 -
      (B : ℂ) * Complex.I * α * c ^ 2 * d * (k : ℂ) ^ 6 * s ^ 2) * hB2C +
    (-d * (k : ℂ) ^ 2 * (2 * (A : ℂ) ^ 3 * α * c * d ^ 2 * s -
      4 * (A : ℂ) ^ 3 * α * c * (k : ℂ) ^ 2 * s ^ 3 + 2 * (A : ℂ) ^ 3 * α * c * (k : ℂ) ^ 2 * s +
      4 * (A : ℂ) ^ 2 * (B : ℂ) * Complex.I * α * c ^ 2 * (k : ℂ) ^ 2 * s ^ 2 +
      2 * (A : ℂ) ^ 2 * (B : ℂ) * Complex.I * α * d ^ 2 * s ^ 2 -
      (A : ℂ) ^ 2 * (B : ℂ) * Complex.I * α * d ^ 2 +
      180 * (A : ℂ) * c * (η : ℂ) ^ 4 * γ * (k : ℂ) ^ 2 * s ^ 3 -
      180 * (A : ℂ) * c * (η : ℂ) ^ 4 * γ * s +
      180 * (B : ℂ) * Complex.I * (η : ℂ) ^ 4 * γ * (k : ℂ) ^ 2 * s ^ 4 -
      90 * (B : ℂ) * Complex.I * (η : ℂ) ^ 4 * γ * (k : ℂ) ^ 2 * s ^ 2 -
      180 * (B : ℂ) * Complex.I * (η : ℂ) ^ 4 * γ * s ^ 2 +
      90 * (B : ℂ) * Complex.I * (η : ℂ) ^ 4 * γ)) * hd2C +
    (2 * (A : ℂ) ^ 3 * α * c * d * (k : ℂ) ^ 6 * s ^ 3 +
      6 * (A : ℂ) ^ 2 * (B : ℂ) * Complex.I * α * d * (k : ℂ) ^ 6 * s ^ 4 -
      (A : ℂ) ^ 2 * (B : ℂ) * Complex.I * α * d * (k : ℂ) ^ 6 * s ^ 2 -
      4 * (A : ℂ) ^ 2 * (B : ℂ) * Complex.I * α * d * (k : ℂ) ^ 4 * s ^ 2) * hs2c2C +
    (-d * (k : ℂ) ^ 2 * (-2 * (A : ℂ) * c * d ^ 2 * (k : ℂ) ^ 2 * s ^ 3 +
      2 * (A : ℂ) * c * d ^ 2 * s + 6 * (A : ℂ) * c * (k : ℂ) ^ 4 * s ^ 5 -
      4 * (A : ℂ) * c * (k : ℂ) ^ 4 * s ^ 3 - 4 * (A : ℂ) * c * (k : ℂ) ^ 2 * s ^ 3 +
      2 * (A : ℂ) * c * (k : ℂ) ^ 2 * s - 2 * (B : ℂ) * Complex.I * d ^ 2 * (k : ℂ) ^ 2 * s ^ 4 +
      (B : ℂ) * Complex.I * d ^ 2 * (k : ℂ) ^ 2 * s ^ 2 + 2 * (B : ℂ) * Complex.I * d ^ 2 * s ^ 2
      - (B : ℂ) * Complex.I * d ^ 2 + 6 * (B : ℂ) * Complex.I * (k : ℂ) ^ 4 * s ^ 6 -
      7 * (B : ℂ) * Complex.I * (k : ℂ) ^ 4 * s ^ 4 + (B : ℂ) * Complex.I * (k : ℂ) ^ 4 * s ^ 2 -
      4 * (B : ℂ) * Complex.I * (k : ℂ) ^ 2 * s ^ 4 +
      4 * (B : ℂ) * Complex.I * (k : ℂ) ^ 2 * s ^ 2)) * hα +
    (-24 * (A : ℂ) * c * d * (k : ℂ) ^ 4 * s ^ 3 + 8 * (A : ℂ) * c * d * (k : ℂ) ^ 4 * s +
      8 * (A : ℂ) * c * d * (k : ℂ) ^ 2 * s - 24 * (B : ℂ) * Complex.I * d * (k : ℂ) ^ 4 * s ^ 4
      + 20 * (B : ℂ) * Complex.I * d * (k : ℂ) ^ 4 * s ^ 2 - (B : ℂ) * Complex.I * d * (k : ℂ) ^ 4
      + 8 * (B : ℂ) * Complex.I * d * (k : ℂ) ^ 2 * s ^ 2 -
      4 * (B : ℂ) * Complex.I * d * (k : ℂ) ^ 2) * hβ +
    (2 * (A : ℂ) * c * d * (k : ℂ) ^ 2 * s + 2 * (B : ℂ) * Complex.I * d * (k : ℂ) ^ 2 * s ^ 2 -
      (B : ℂ) * Complex.I * d * (k : ℂ) ^ 2) * hv

/-- Solution IX yields an exact travelling-wave solution of the fifth-order KdV PDE (Eq. (1)). -/
theorem isFifthOrderKdVSol_solutionIX {α β γ : ℂ} {A B k η v : ℝ}
    (hk : k ^ 2 < 1) (hp : IsSolIXParams α β γ A B k η v) :
    IsFifthOrderKdVSol α β γ (travellingWaveProfile (solutionIX A B k) η v) :=
  isFifthOrderKdVSol_travellingWaveProfile (isTravellingWaveODESol_solutionIX hk hp)

/-- Solution IX is PT-invariant with PT-eigenvalue $+1$. -/
theorem isPTInvariant_solutionIX (A B k : ℝ) : IsPTInvariant 1 (solutionIX A B k) :=
  isPTInvariant_one_of_even_odd
    (fun y ↦ by simp [TauCeti.Real.jacobiDn_neg])
    (fun y ↦ by simp [TauCeti.Real.jacobiSn_neg, TauCeti.Real.jacobiCn_neg])

/-! ### Solution X:
$u(y) = A\,\mathrm{dn}^2(y, m) + i B\sqrt{m}\,\mathrm{dn}(y, m)\,\mathrm{sn}(y, m)$
(Eqs. (23)–(24)) -/

/-- Solution X (Eq. (23)):
$U(y) = A\,\mathrm{dn}^2(y, k) + i B k\,\mathrm{dn}(y, k)\,\mathrm{sn}(y, k)$ with $m = k^2$. -/
@[expose] noncomputable def solutionX (A B k y : ℝ) : ℂ :=
  ((A * TauCeti.Real.jacobiDn k y ^ 2 : ℝ) : ℂ) +
    Complex.I * ((B * k * TauCeti.Real.jacobiDn k y * TauCeti.Real.jacobiSn k y : ℝ) : ℂ)

@[simp]
lemma solutionX_apply (A B k y : ℝ) :
    solutionX A B k y =
  ((A * TauCeti.Real.jacobiDn k y ^ 2 : ℝ) : ℂ) +
    Complex.I * ((B * k * TauCeti.Real.jacobiDn k y * TauCeti.Real.jacobiSn k y : ℝ) : ℂ) :=
  rfl

lemma solutionX_eq_quadCombination (A B k : ℝ) :
    solutionX A B k = quadCombination (A : ℂ) 0 (Complex.I * ((B * k : ℝ) : ℂ)) 0
      (TauCeti.Real.jacobiSn k) (TauCeti.Real.jacobiCn k) (TauCeti.Real.jacobiDn k) := by
  ext y
  simp [solutionX]
  ring

/-- Parameter constraints (Eq. (24)) for Solution X with $B = \pm A$ ($B^2 = A^2$) and
$m = k^2$. -/
def IsSolXParams (α β γ : ℂ) (A B k η v : ℝ) : Prop :=
  let m := k ^ 2
  B ^ 2 = A ^ 2 ∧
    α * (A : ℂ) ^ 2 = -90 * γ * ((η : ℂ) ^ 4) ∧
    β * ((η : ℂ) ^ 2) = ((-5 * (5 - 4 * m) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) ∧
    (v : ℂ) = ((-(64 * (1 + m ^ 2) - 124 * m) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4)

lemma isSolXParams_iff (α β γ : ℂ) (A B k η v : ℝ) :
    IsSolXParams α β γ A B k η v ↔
      let m := k ^ 2
      B ^ 2 = A ^ 2 ∧
        α * (A : ℂ) ^ 2 = -90 * γ * ((η : ℂ) ^ 4) ∧
        β * ((η : ℂ) ^ 2) = ((-5 * (5 - 4 * m) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) ∧
        (v : ℂ) = ((-(64 * (1 + m ^ 2) - 124 * m) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) :=
  Iff.rfl

/-- Solution X satisfies the travelling-wave ODE (Eq. (3)) for both $B = A$ and $B = -A$
whenever $k^2 < 1$. -/
theorem isTravellingWaveODESol_solutionX {α β γ : ℂ} {A B k η v : ℝ}
    (hk : k ^ 2 < 1) (hp : IsSolXParams α β γ A B k η v) :
    IsTravellingWaveODESol α β γ η v (solutionX A B k) := by
  rw [solutionX_eq_quadCombination]
  set h := isEllipticTriple_jacobi hk
  refine ⟨contDiff_quadCombination h (A : ℂ) 0 (Complex.I * ((B * k : ℝ) : ℂ)) 0, fun y ↦ ?_⟩
  rw [travellingWaveODEOperator_quadCombination h]
  rcases iteratedDeriv_quadDD h y with ⟨hd1_1, hd3_1, hd5_1⟩
  rcases iteratedDeriv_quadSD h y with ⟨hd1_3, hd3_3, hd5_3⟩
  rw [hd1_1, hd3_1, hd5_1, hd1_3, hd3_3, hd5_3]
  rcases hp with ⟨hB2, hα, hβ, hv⟩
  rcases complex_params_and_jacobi hk hB2 y with ⟨hB2C, _, hd2C⟩
  set s : ℂ := (TauCeti.Real.jacobiSn k y : ℂ)
  set c : ℂ := (TauCeti.Real.jacobiCn k y : ℂ)
  set d : ℂ := (TauCeti.Real.jacobiDn k y : ℂ)
  simp only [quadCombination_apply, quadDD_apply, quadSD_apply, zero_mul, add_zero,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_one] at *
  linear_combination
    (-6 * (A : ℂ) * (B : ℂ) ^ 2 * α * c * d ^ 3 * (k : ℂ) ^ 4 * s ^ 3 +
      2 * (A : ℂ) * (B : ℂ) ^ 2 * α * c * d ^ 3 * (k : ℂ) ^ 2 * s -
      2 * (B : ℂ) ^ 3 * Complex.I * α * c * d ^ 2 * (k : ℂ) ^ 5 * s ^ 4 +
      (B : ℂ) ^ 3 * Complex.I * α * c * d ^ 2 * (k : ℂ) ^ 3 * s ^ 2) * Complex.I_sq +
    (6 * (A : ℂ) * α * c * d ^ 3 * (k : ℂ) ^ 4 * s ^ 3 -
      2 * (A : ℂ) * α * c * d ^ 3 * (k : ℂ) ^ 2 * s +
      2 * (B : ℂ) * Complex.I * α * c * d ^ 2 * (k : ℂ) ^ 5 * s ^ 4 -
      (B : ℂ) * Complex.I * α * c * d ^ 2 * (k : ℂ) ^ 3 * s ^ 2) * hB2C +
    (c * (k : ℂ) * (-2 * (A : ℂ) ^ 3 * α * d ^ 3 * (k : ℂ) * s +
      6 * (A : ℂ) ^ 3 * α * d * (k : ℂ) ^ 3 * s ^ 3 - 2 * (A : ℂ) ^ 3 * α * d * (k : ℂ) * s -
      6 * (A : ℂ) ^ 2 * (B : ℂ) * Complex.I * α * d ^ 2 * (k : ℂ) ^ 2 * s ^ 2 +
      (A : ℂ) ^ 2 * (B : ℂ) * Complex.I * α * d ^ 2 +
      2 * (A : ℂ) ^ 2 * (B : ℂ) * Complex.I * α * (k : ℂ) ^ 4 * s ^ 4 -
      (A : ℂ) ^ 2 * (B : ℂ) * Complex.I * α * (k : ℂ) ^ 2 * s ^ 2 -
      180 * (A : ℂ) * d * (η : ℂ) ^ 4 * γ * (k : ℂ) ^ 3 * s ^ 3 +
      180 * (A : ℂ) * d * (η : ℂ) ^ 4 * γ * (k : ℂ) * s -
      540 * (B : ℂ) * Complex.I * (η : ℂ) ^ 4 * γ * (k : ℂ) ^ 4 * s ^ 4 +
      630 * (B : ℂ) * Complex.I * (η : ℂ) ^ 4 * γ * (k : ℂ) ^ 2 * s ^ 2 -
      90 * (B : ℂ) * Complex.I * (η : ℂ) ^ 4 * γ)) * hd2C +
    (-c * (k : ℂ) * ((k : ℂ) * s - 1) * ((k : ℂ) * s + 1) * (-2 * (A : ℂ) * d ^ 3 * (k : ℂ) * s +
      6 * (A : ℂ) * d * (k : ℂ) ^ 3 * s ^ 3 - 2 * (A : ℂ) * d * (k : ℂ) * s -
      6 * (B : ℂ) * Complex.I * d ^ 2 * (k : ℂ) ^ 2 * s ^ 2 + (B : ℂ) * Complex.I * d ^ 2 +
      2 * (B : ℂ) * Complex.I * (k : ℂ) ^ 4 * s ^ 4 -
      (B : ℂ) * Complex.I * (k : ℂ) ^ 2 * s ^ 2)) * hα +
    (-24 * (A : ℂ) * c * d * (k : ℂ) ^ 4 * s ^ 3 + 8 * (A : ℂ) * c * d * (k : ℂ) ^ 4 * s +
      8 * (A : ℂ) * c * d * (k : ℂ) ^ 2 * s - 24 * (B : ℂ) * Complex.I * c * (k : ℂ) ^ 5 * s ^ 4
      + 8 * (B : ℂ) * Complex.I * c * (k : ℂ) ^ 5 * s ^ 2 +
      20 * (B : ℂ) * Complex.I * c * (k : ℂ) ^ 3 * s ^ 2 -
      4 * (B : ℂ) * Complex.I * c * (k : ℂ) ^ 3 - (B : ℂ) * Complex.I * c * (k : ℂ)) * hβ +
    (2 * (A : ℂ) * c * d * (k : ℂ) ^ 2 * s + 2 * (B : ℂ) * Complex.I * c * (k : ℂ) ^ 3 * s ^ 2 -
      (B : ℂ) * Complex.I * c * (k : ℂ)) * hv

/-- Solution X yields an exact travelling-wave solution of the fifth-order KdV PDE (Eq. (1)). -/
theorem isFifthOrderKdVSol_solutionX {α β γ : ℂ} {A B k η v : ℝ}
    (hk : k ^ 2 < 1) (hp : IsSolXParams α β γ A B k η v) :
    IsFifthOrderKdVSol α β γ (travellingWaveProfile (solutionX A B k) η v) :=
  isFifthOrderKdVSol_travellingWaveProfile (isTravellingWaveODESol_solutionX hk hp)

/-- Solution X is PT-invariant with PT-eigenvalue $+1$. -/
theorem isPTInvariant_solutionX (A B k : ℝ) : IsPTInvariant 1 (solutionX A B k) :=
  isPTInvariant_one_of_even_odd
    (fun y ↦ by simp [TauCeti.Real.jacobiDn_neg])
    (fun y ↦ by simp [TauCeti.Real.jacobiSn_neg, TauCeti.Real.jacobiDn_neg])

/-! ### Solution XI:
$u(y) = A\sqrt{m}\,\mathrm{cn}(y, m)\,\mathrm{dn}(y, m)
  + i B m\,\mathrm{sn}(y, m)\,\mathrm{cn}(y, m)$ (Eqs. (25)–(26)) -/

/-- Solution XI (Eq. (25)):
$U(y) = A k\,\mathrm{cn}(y, k)\,\mathrm{dn}(y, k) + i B k^2\,\mathrm{sn}(y, k)\,\mathrm{cn}(y, k)$
with $m = k^2$. -/
@[expose] noncomputable def solutionXI (A B k y : ℝ) : ℂ :=
  ((A * k * TauCeti.Real.jacobiCn k y * TauCeti.Real.jacobiDn k y : ℝ) : ℂ) +
    Complex.I * ((B * k ^ 2 * TauCeti.Real.jacobiSn k y * TauCeti.Real.jacobiCn k y : ℝ) : ℂ)

@[simp]
lemma solutionXI_apply (A B k y : ℝ) :
    solutionXI A B k y =
  ((A * k * TauCeti.Real.jacobiCn k y * TauCeti.Real.jacobiDn k y : ℝ) : ℂ) +
    Complex.I * ((B * k ^ 2 * TauCeti.Real.jacobiSn k y * TauCeti.Real.jacobiCn k y : ℝ) : ℂ) :=
  rfl

lemma solutionXI_eq_quadCombination (A B k : ℝ) :
    solutionXI A B k = quadCombination 0 ((A * k : ℝ) : ℂ) 0 (Complex.I * ((B * k ^ 2 : ℝ) : ℂ))
      (TauCeti.Real.jacobiSn k) (TauCeti.Real.jacobiCn k) (TauCeti.Real.jacobiDn k) := by
  ext y
  simp [solutionXI]
  ring

/-- Parameter constraints (Eq. (26), repaired with $v = -[4 + 11 m(1 - m)]\gamma\eta^4$) for
Solution XI with $B = \pm A$ ($B^2 = A^2$) and $m = k^2$. -/
def IsSolXIParams (α β γ : ℂ) (A B k η v : ℝ) : Prop :=
  let m := k ^ 2
  B ^ 2 = A ^ 2 ∧
    α * (A : ℂ) ^ 2 = -90 * γ * ((η : ℂ) ^ 4) ∧
    β * ((η : ℂ) ^ 2) = ((-5 * (2 * m - 1) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) ∧
    (v : ℂ) = ((-(4 + 11 * m * (1 - m)) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4)

lemma isSolXIParams_iff (α β γ : ℂ) (A B k η v : ℝ) :
    IsSolXIParams α β γ A B k η v ↔
      let m := k ^ 2
      B ^ 2 = A ^ 2 ∧
        α * (A : ℂ) ^ 2 = -90 * γ * ((η : ℂ) ^ 4) ∧
        β * ((η : ℂ) ^ 2) = ((-5 * (2 * m - 1) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) ∧
        (v : ℂ) = ((-(4 + 11 * m * (1 - m)) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) :=
  Iff.rfl

/-- Solution XI satisfies the travelling-wave ODE (Eq. (3)) for both $B = A$ and $B = -A$
whenever $k^2 < 1$. -/
theorem isTravellingWaveODESol_solutionXI {α β γ : ℂ} {A B k η v : ℝ}
    (hk : k ^ 2 < 1) (hp : IsSolXIParams α β γ A B k η v) :
    IsTravellingWaveODESol α β γ η v (solutionXI A B k) := by
  rw [solutionXI_eq_quadCombination]
  set h := isEllipticTriple_jacobi hk
  refine ⟨contDiff_quadCombination h 0 ((A * k : ℝ) : ℂ) 0
    (Complex.I * ((B * k ^ 2 : ℝ) : ℂ)), fun y ↦ ?_⟩
  rw [travellingWaveODEOperator_quadCombination h]
  rcases iteratedDeriv_quadCD h y with ⟨hd1_2, hd3_2, hd5_2⟩
  rcases iteratedDeriv_quadSC h y with ⟨hd1_4, hd3_4, hd5_4⟩
  rw [hd1_2, hd3_2, hd5_2, hd1_4, hd3_4, hd5_4]
  rcases hp with ⟨hB2, hα, hβ, hv⟩
  rcases complex_params_and_jacobi hk hB2 y with ⟨hB2C, hs2c2C, hd2C⟩
  set s : ℂ := (TauCeti.Real.jacobiSn k y : ℂ); set c : ℂ := (TauCeti.Real.jacobiCn k y : ℂ)
  set d : ℂ := (TauCeti.Real.jacobiDn k y : ℂ)
  simp only [quadCombination_apply, quadCD_apply, quadSC_apply, zero_mul, add_zero,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_one] at *
  linear_combination
    ((B : ℂ) ^ 2 * α * c ^ 2 * (k : ℂ) ^ 5 * s * (-4 * (A : ℂ) * d ^ 2 * s ^ 2 +
      2 * (A : ℂ) * d ^ 2 + 2 * (A : ℂ) * (k : ℂ) ^ 2 * s ^ 4 - (A : ℂ) * (k : ℂ) ^ 2 * s ^ 2 -
      (A : ℂ) * s ^ 2 - 2 * (B : ℂ) * Complex.I * d * (k : ℂ) * s ^ 3 +
      (B : ℂ) * Complex.I * d * (k : ℂ) * s)) * Complex.I_sq +
    (-α * c ^ 2 * (k : ℂ) ^ 5 * s * (-4 * (A : ℂ) * d ^ 2 * s ^ 2 + 2 * (A : ℂ) * d ^ 2 +
      2 * (A : ℂ) * (k : ℂ) ^ 2 * s ^ 4 - (A : ℂ) * (k : ℂ) ^ 2 * s ^ 2 - (A : ℂ) * s ^ 2 -
      2 * (B : ℂ) * Complex.I * d * (k : ℂ) * s ^ 3 +
      (B : ℂ) * Complex.I * d * (k : ℂ) * s)) * hB2C +
    (6 * (A : ℂ) ^ 3 * α * c ^ 2 * (k : ℂ) ^ 5 * s ^ 3 -
      3 * (A : ℂ) ^ 3 * α * c ^ 2 * (k : ℂ) ^ 5 * s - (A : ℂ) ^ 3 * α * c ^ 2 * (k : ℂ) ^ 3 * s -
      2 * (A : ℂ) ^ 2 * (B : ℂ) * Complex.I * α * c ^ 2 * d * (k : ℂ) ^ 4 * s ^ 2 +
      (A : ℂ) ^ 2 * (B : ℂ) * Complex.I * α * c ^ 2 * d * (k : ℂ) ^ 4) * hd2C +
    (-(A : ℂ) ^ 2 * α * (k : ℂ) ^ 3 * (8 * (A : ℂ) * (k : ℂ) ^ 4 * s ^ 5 -
      4 * (A : ℂ) * (k : ℂ) ^ 4 * s ^ 3 - 8 * (A : ℂ) * (k : ℂ) ^ 2 * s ^ 3 +
      3 * (A : ℂ) * (k : ℂ) ^ 2 * s + (A : ℂ) * s -
      8 * (B : ℂ) * Complex.I * d * (k : ℂ) ^ 3 * s ^ 4 +
      4 * (B : ℂ) * Complex.I * d * (k : ℂ) ^ 3 * s ^ 2 +
      4 * (B : ℂ) * Complex.I * d * (k : ℂ) * s ^ 2 -
      (B : ℂ) * Complex.I * d * (k : ℂ))) * hs2c2C +
    ((k : ℂ) ^ 3 * (s - 1) * (s + 1) * (8 * (A : ℂ) * (k : ℂ) ^ 4 * s ^ 5 -
      4 * (A : ℂ) * (k : ℂ) ^ 4 * s ^ 3 - 8 * (A : ℂ) * (k : ℂ) ^ 2 * s ^ 3 +
      3 * (A : ℂ) * (k : ℂ) ^ 2 * s + (A : ℂ) * s -
      8 * (B : ℂ) * Complex.I * d * (k : ℂ) ^ 3 * s ^ 4 +
      4 * (B : ℂ) * Complex.I * d * (k : ℂ) ^ 3 * s ^ 2 +
      4 * (B : ℂ) * Complex.I * d * (k : ℂ) * s ^ 2 - (B : ℂ) * Complex.I * d * (k : ℂ))) * hα +
    ((k : ℂ) * (24 * (A : ℂ) * (k : ℂ) ^ 4 * s ^ 5 - 20 * (A : ℂ) * (k : ℂ) ^ 4 * s ^ 3 +
      (A : ℂ) * (k : ℂ) ^ 4 * s - 20 * (A : ℂ) * (k : ℂ) ^ 2 * s ^ 3 +
      14 * (A : ℂ) * (k : ℂ) ^ 2 * s + (A : ℂ) * s -
      24 * (B : ℂ) * Complex.I * d * (k : ℂ) ^ 3 * s ^ 4 +
      20 * (B : ℂ) * Complex.I * d * (k : ℂ) ^ 3 * s ^ 2 - (B : ℂ) * Complex.I * d * (k : ℂ) ^ 3
      + 8 * (B : ℂ) * Complex.I * d * (k : ℂ) * s ^ 2 -
      4 * (B : ℂ) * Complex.I * d * (k : ℂ))) * hβ +
    (-2 * (A : ℂ) * (k : ℂ) ^ 3 * s ^ 3 + (A : ℂ) * (k : ℂ) ^ 3 * s + (A : ℂ) * (k : ℂ) * s +
      2 * (B : ℂ) * Complex.I * d * (k : ℂ) ^ 2 * s ^ 2 -
      (B : ℂ) * Complex.I * d * (k : ℂ) ^ 2) * hv

/-- Solution XI yields an exact travelling-wave solution of the fifth-order KdV PDE (Eq. (1)). -/
theorem isFifthOrderKdVSol_solutionXI {α β γ : ℂ} {A B k η v : ℝ}
    (hk : k ^ 2 < 1) (hp : IsSolXIParams α β γ A B k η v) :
    IsFifthOrderKdVSol α β γ (travellingWaveProfile (solutionXI A B k) η v) :=
  isFifthOrderKdVSol_travellingWaveProfile (isTravellingWaveODESol_solutionXI hk hp)

/-- Solution XI is PT-invariant with PT-eigenvalue $+1$. -/
theorem isPTInvariant_solutionXI (A B k : ℝ) : IsPTInvariant 1 (solutionXI A B k) :=
  isPTInvariant_one_of_even_odd
    (fun y ↦ by simp [TauCeti.Real.jacobiCn_neg, TauCeti.Real.jacobiDn_neg])
    (fun y ↦ by simp [TauCeti.Real.jacobiSn_neg, TauCeti.Real.jacobiCn_neg])

/-! ### Solution XII:
$u(y) = \sqrt{m}[A\,\mathrm{cn}(y, m)\,\mathrm{dn}(y, m)
  + i B\,\mathrm{sn}(y, m)\,\mathrm{dn}(y, m)]$ (Eqs. (27)–(28)) -/

/-- Solution XII (Eq. (27)):
$U(y) = k [A\,\mathrm{cn}(y, k)\,\mathrm{dn}(y, k) + i B\,\mathrm{sn}(y, k)\,\mathrm{dn}(y, k)]$
with $m = k^2$. -/
@[expose] noncomputable def solutionXII (A B k y : ℝ) : ℂ :=
  ((k : ℂ) * (((A * TauCeti.Real.jacobiCn k y * TauCeti.Real.jacobiDn k y : ℝ) : ℂ) +
    Complex.I * ((B * TauCeti.Real.jacobiSn k y * TauCeti.Real.jacobiDn k y : ℝ) : ℂ)))

@[simp]
lemma solutionXII_apply (A B k y : ℝ) :
    solutionXII A B k y =
  ((k : ℂ) * (((A * TauCeti.Real.jacobiCn k y * TauCeti.Real.jacobiDn k y : ℝ) : ℂ) +
    Complex.I * ((B * TauCeti.Real.jacobiSn k y * TauCeti.Real.jacobiDn k y : ℝ) : ℂ))) :=
  rfl

lemma solutionXII_eq_quadCombination (A B k : ℝ) :
    solutionXII A B k = quadCombination 0 ((A * k : ℝ) : ℂ) (Complex.I * ((B * k : ℝ) : ℂ)) 0
      (TauCeti.Real.jacobiSn k) (TauCeti.Real.jacobiCn k) (TauCeti.Real.jacobiDn k) := by
  ext y
  simp only [solutionXII, quadCombination_apply, quadCD_apply, quadSD_apply, zero_mul,
    zero_add, add_zero, Complex.ofReal_mul]
  ring

/-- Parameter constraints (Eq. (28)) for Solution XII with $B = \pm A$ ($B^2 = A^2$) and
$m = k^2$. -/
def IsSolXIIParams (α β γ : ℂ) (A B k η v : ℝ) : Prop :=
  let m := k ^ 2
  B ^ 2 = A ^ 2 ∧
    α * (A : ℂ) ^ 2 = -90 * γ * ((η : ℂ) ^ 4) ∧
    β * ((η : ℂ) ^ 2) = ((-5 * (2 - m) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) ∧
    (v : ℂ) = ((-(4 * m ^ 2 - 11 * (1 - m)) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4)

lemma isSolXIIParams_iff (α β γ : ℂ) (A B k η v : ℝ) :
    IsSolXIIParams α β γ A B k η v ↔
      let m := k ^ 2
      B ^ 2 = A ^ 2 ∧
        α * (A : ℂ) ^ 2 = -90 * γ * ((η : ℂ) ^ 4) ∧
        β * ((η : ℂ) ^ 2) = ((-5 * (2 - m) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) ∧
        (v : ℂ) = ((-(4 * m ^ 2 - 11 * (1 - m)) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) :=
  Iff.rfl

/-- Solution XII satisfies the travelling-wave ODE (Eq. (3)) for both $B = A$ and $B = -A$
whenever $k^2 < 1$. -/
theorem isTravellingWaveODESol_solutionXII {α β γ : ℂ} {A B k η v : ℝ}
    (hk : k ^ 2 < 1) (hp : IsSolXIIParams α β γ A B k η v) :
    IsTravellingWaveODESol α β γ η v (solutionXII A B k) := by
  rw [solutionXII_eq_quadCombination]
  set h := isEllipticTriple_jacobi hk
  refine ⟨contDiff_quadCombination h 0 ((A * k : ℝ) : ℂ)
    (Complex.I * ((B * k : ℝ) : ℂ)) 0, fun y ↦ ?_⟩
  rw [travellingWaveODEOperator_quadCombination h]
  rcases iteratedDeriv_quadCD h y with ⟨hd1_2, hd3_2, hd5_2⟩
  rcases iteratedDeriv_quadSD h y with ⟨hd1_3, hd3_3, hd5_3⟩
  rw [hd1_2, hd3_2, hd5_2, hd1_3, hd3_3, hd5_3]
  rcases hp with ⟨hB2, hα, hβ, hv⟩
  rcases complex_params_and_jacobi hk hB2 y with ⟨hB2C, hs2c2C, hd2C⟩
  set s : ℂ := (TauCeti.Real.jacobiSn k y : ℂ); set c : ℂ := (TauCeti.Real.jacobiCn k y : ℂ)
  set d : ℂ := (TauCeti.Real.jacobiDn k y : ℂ)
  simp only [quadCombination_apply, quadCD_apply, quadSD_apply, zero_mul, add_zero,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_one] at *
  linear_combination
    ((B : ℂ) ^ 2 * α * d ^ 2 * (k : ℂ) ^ 3 * s * (-4 * (A : ℂ) * c ^ 2 * (k : ℂ) ^ 2 * s ^ 2 +
      2 * (A : ℂ) * c ^ 2 + 2 * (A : ℂ) * (k : ℂ) ^ 2 * s ^ 4 - (A : ℂ) * (k : ℂ) ^ 2 * s ^ 2 -
      (A : ℂ) * s ^ 2 - 2 * (B : ℂ) * Complex.I * c * (k : ℂ) ^ 2 * s ^ 3 +
      (B : ℂ) * Complex.I * c * s)) * Complex.I_sq +
    (-α * d ^ 2 * (k : ℂ) ^ 3 * s * (-4 * (A : ℂ) * c ^ 2 * (k : ℂ) ^ 2 * s ^ 2 +
      2 * (A : ℂ) * c ^ 2 + 2 * (A : ℂ) * (k : ℂ) ^ 2 * s ^ 4 - (A : ℂ) * (k : ℂ) ^ 2 * s ^ 2 -
      (A : ℂ) * s ^ 2 - 2 * (B : ℂ) * Complex.I * c * (k : ℂ) ^ 2 * s ^ 3 +
      (B : ℂ) * Complex.I * c * s)) * hB2C +
    (-(A : ℂ) ^ 2 * α * (k : ℂ) ^ 3 * (-6 * (A : ℂ) * c ^ 2 * (k : ℂ) ^ 2 * s ^ 3 +
      (A : ℂ) * c ^ 2 * (k : ℂ) ^ 2 * s + 3 * (A : ℂ) * c ^ 2 * s +
      2 * (A : ℂ) * (k : ℂ) ^ 2 * s ^ 5 - (A : ℂ) * (k : ℂ) ^ 2 * s ^ 3 - (A : ℂ) * s ^ 3 +
      2 * (B : ℂ) * Complex.I * c ^ 3 * (k : ℂ) ^ 2 * s ^ 2 - (B : ℂ) * Complex.I * c ^ 3 -
      6 * (B : ℂ) * Complex.I * c * (k : ℂ) ^ 2 * s ^ 4 +
      2 * (B : ℂ) * Complex.I * c * (k : ℂ) ^ 2 * s ^ 2 +
      3 * (B : ℂ) * Complex.I * c * s ^ 2)) * hd2C +
    (-(A : ℂ) ^ 2 * α * (k : ℂ) ^ 3 * ((k : ℂ) * s - 1) * ((k : ℂ) * s +
      1) * (6 * (A : ℂ) * (k : ℂ) ^ 2 * s ^ 3 - (A : ℂ) * (k : ℂ) ^ 2 * s - 3 * (A : ℂ) * s -
      2 * (B : ℂ) * Complex.I * c * (k : ℂ) ^ 2 * s ^ 2 + (B : ℂ) * Complex.I * c)) * hs2c2C +
    ((k : ℂ) ^ 3 * ((k : ℂ) * s - 1) * ((k : ℂ) * s + 1) * (8 * (A : ℂ) * (k : ℂ) ^ 2 * s ^ 5 -
      8 * (A : ℂ) * (k : ℂ) ^ 2 * s ^ 3 + (A : ℂ) * (k : ℂ) ^ 2 * s - 4 * (A : ℂ) * s ^ 3 +
      3 * (A : ℂ) * s - 8 * (B : ℂ) * Complex.I * c * (k : ℂ) ^ 2 * s ^ 4 +
      4 * (B : ℂ) * Complex.I * c * (k : ℂ) ^ 2 * s ^ 2 + 4 * (B : ℂ) * Complex.I * c * s ^ 2 -
      (B : ℂ) * Complex.I * c)) * hα +
    ((k : ℂ) * (24 * (A : ℂ) * (k : ℂ) ^ 4 * s ^ 5 - 20 * (A : ℂ) * (k : ℂ) ^ 4 * s ^ 3 +
      (A : ℂ) * (k : ℂ) ^ 4 * s - 20 * (A : ℂ) * (k : ℂ) ^ 2 * s ^ 3 +
      14 * (A : ℂ) * (k : ℂ) ^ 2 * s + (A : ℂ) * s -
      24 * (B : ℂ) * Complex.I * c * (k : ℂ) ^ 4 * s ^ 4 +
      8 * (B : ℂ) * Complex.I * c * (k : ℂ) ^ 4 * s ^ 2 +
      20 * (B : ℂ) * Complex.I * c * (k : ℂ) ^ 2 * s ^ 2 -
      4 * (B : ℂ) * Complex.I * c * (k : ℂ) ^ 2 - (B : ℂ) * Complex.I * c)) * hβ +
    (-2 * (A : ℂ) * (k : ℂ) ^ 3 * s ^ 3 + (A : ℂ) * (k : ℂ) ^ 3 * s + (A : ℂ) * (k : ℂ) * s +
      2 * (B : ℂ) * Complex.I * c * (k : ℂ) ^ 3 * s ^ 2 - (B : ℂ) * Complex.I * c * (k : ℂ)) * hv

/-- Solution XII yields an exact travelling-wave solution of the fifth-order KdV PDE (Eq. (1)). -/
theorem isFifthOrderKdVSol_solutionXII {α β γ : ℂ} {A B k η v : ℝ}
    (hk : k ^ 2 < 1) (hp : IsSolXIIParams α β γ A B k η v) :
    IsFifthOrderKdVSol α β γ (travellingWaveProfile (solutionXII A B k) η v) :=
  isFifthOrderKdVSol_travellingWaveProfile (isTravellingWaveODESol_solutionXII hk hp)

/-- Solution XII is PT-invariant with PT-eigenvalue $+1$. -/
theorem isPTInvariant_solutionXII (A B k : ℝ) : IsPTInvariant 1 (solutionXII A B k) := by
  have h1 := isPTInvariant_one_of_even_odd
    (f := fun y ↦ k * A * TauCeti.Real.jacobiCn k y * TauCeti.Real.jacobiDn k y)
    (g := fun y ↦ k * B * TauCeti.Real.jacobiSn k y * TauCeti.Real.jacobiDn k y)
    (fun y ↦ by simp [TauCeti.Real.jacobiCn_neg, TauCeti.Real.jacobiDn_neg])
    (fun y ↦ by simp [TauCeti.Real.jacobiSn_neg, TauCeti.Real.jacobiDn_neg])
  intro y
  have hy := h1 y
  simp only [solutionXII, ptConjugate_apply, map_add, map_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_mul, one_mul] at hy ⊢
  linear_combination hy

/-! ### Solution XIII: Hyperbolic PT-invariant limit with eigenvalue $+1$ (Eqs. (29)–(30)) -/

/-- Solution XIII (Eq. (29)): $U(y) = A\,\mathrm{sech}^2(y) + i B\,\mathrm{sech}(y)\tanh(y)$. -/
@[expose] noncomputable def solutionXIII (A B y : ℝ) : ℂ :=
  ((A * ((Real.cosh y)⁻¹) ^ 2 : ℝ) : ℂ) +
    Complex.I * ((B * (Real.cosh y)⁻¹ * Real.tanh y : ℝ) : ℂ)

@[simp]
lemma solutionXIII_apply (A B y : ℝ) :
    solutionXIII A B y =
  ((A * ((Real.cosh y)⁻¹) ^ 2 : ℝ) : ℂ) +
    Complex.I * ((B * (Real.cosh y)⁻¹ * Real.tanh y : ℝ) : ℂ) :=
  rfl

lemma solutionXIII_eq_quadCombination (A B : ℝ) :
    solutionXIII A B = quadCombination (A : ℂ) 0 (Complex.I * (B : ℂ)) 0
      Real.tanh (fun y ↦ (Real.cosh y)⁻¹) (fun y ↦ (Real.cosh y)⁻¹) := by
  ext y
  simp [solutionXIII, mul_assoc, mul_left_comm, mul_comm]

/-- Parameter constraints (Eq. (30)) for Solution XIII with $B = \pm A$ ($B^2 = A^2$). -/
def IsSolXIIIParams (α β γ : ℂ) (A B η v : ℝ) : Prop :=
  B ^ 2 = A ^ 2 ∧
    α * (A : ℂ) ^ 2 = -90 * γ * ((η : ℂ) ^ 4) ∧
    β * ((η : ℂ) ^ 2) = -5 * γ * ((η : ℂ) ^ 4) ∧
    (v : ℂ) = -4 * γ * ((η : ℂ) ^ 4)

lemma isSolXIIIParams_iff (α β γ : ℂ) (A B η v : ℝ) :
    IsSolXIIIParams α β γ A B η v ↔
      B ^ 2 = A ^ 2 ∧
        α * (A : ℂ) ^ 2 = -90 * γ * ((η : ℂ) ^ 4) ∧
        β * ((η : ℂ) ^ 2) = -5 * γ * ((η : ℂ) ^ 4) ∧
        (v : ℂ) = -4 * γ * ((η : ℂ) ^ 4) :=
  Iff.rfl

/-- Solution XIII satisfies the travelling-wave ODE (Eq. (3)) for both $B = A$ and $B = -A$. -/
theorem isTravellingWaveODESol_solutionXIII {α β γ : ℂ} {A B η v : ℝ}
    (hp : IsSolXIIIParams α β γ A B η v) :
    IsTravellingWaveODESol α β γ η v (solutionXIII A B) := by
  rw [solutionXIII_eq_quadCombination]
  set h := isEllipticTriple_hyperbolic
  refine ⟨contDiff_quadCombination h (A : ℂ) 0 (Complex.I * (B : ℂ)) 0, fun y ↦ ?_⟩
  rw [travellingWaveODEOperator_quadCombination h]
  rcases iteratedDeriv_quadDD h y with ⟨hd1_1, hd3_1, hd5_1⟩
  rcases iteratedDeriv_quadSD h y with ⟨hd1_3, hd3_3, hd5_3⟩
  rw [hd1_1, hd3_1, hd5_1, hd1_3, hd3_3, hd5_3]
  rcases hp with ⟨hB2, hα, hβ, hv⟩
  have hB2C : (B : ℂ) ^ 2 = (A : ℂ) ^ 2 := by exact_mod_cast hB2
  have hd2C : (((Real.cosh y : ℂ)⁻¹) ^ 2 = 1 - (Real.tanh y : ℂ) ^ 2) := by
    have h1 := h.d_sq y
    rw [one_mul] at h1
    exact_mod_cast h1
  set t : ℂ := (Real.tanh y : ℂ)
  set c : ℂ := (Real.cosh y : ℂ)⁻¹
  simp only [quadCombination_apply, quadDD_apply, quadSD_apply, zero_mul, add_zero,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_inv] at *
  linear_combination
    (-6 * (A : ℂ) * (B : ℂ) ^ 2 * α * c ^ 4 * t ^ 3 + 2 * (A : ℂ) * (B : ℂ) ^ 2 * α * c ^ 4 * t -
      2 * (B : ℂ) ^ 3 * Complex.I * α * c ^ 3 * t ^ 4 +
      (B : ℂ) ^ 3 * Complex.I * α * c ^ 3 * t ^ 2) * Complex.I_sq +
    (6 * (A : ℂ) * α * c ^ 4 * t ^ 3 - 2 * (A : ℂ) * α * c ^ 4 * t +
      2 * (B : ℂ) * Complex.I * α * c ^ 3 * t ^ 4 -
      (B : ℂ) * Complex.I * α * c ^ 3 * t ^ 2) * hB2C +
    (-2 * (A : ℂ) ^ 3 * α * c ^ 4 * t + 6 * (A : ℂ) ^ 3 * α * c ^ 2 * t ^ 3 -
      2 * (A : ℂ) ^ 3 * α * c ^ 2 * t - 6 * (A : ℂ) ^ 2 * (B : ℂ) * Complex.I * α * c ^ 3 * t ^ 2
      + (A : ℂ) ^ 2 * (B : ℂ) * Complex.I * α * c ^ 3 +
      2 * (A : ℂ) ^ 2 * (B : ℂ) * Complex.I * α * c * t ^ 4 -
      (A : ℂ) ^ 2 * (B : ℂ) * Complex.I * α * c * t ^ 2 - 24 * (A : ℂ) * β * (η : ℂ) ^ 2 * t ^ 3
      + 16 * (A : ℂ) * β * (η : ℂ) ^ 2 * t - 180 * (A : ℂ) * c ^ 2 * (η : ℂ) ^ 4 * γ * t ^ 3 +
      180 * (A : ℂ) * c ^ 2 * (η : ℂ) ^ 4 * γ * t - 120 * (A : ℂ) * (η : ℂ) ^ 4 * γ * t ^ 3 +
      88 * (A : ℂ) * (η : ℂ) ^ 4 * γ * t + 2 * (A : ℂ) * t * (v : ℂ) -
      540 * (B : ℂ) * Complex.I * c * (η : ℂ) ^ 4 * γ * t ^ 4 +
      630 * (B : ℂ) * Complex.I * c * (η : ℂ) ^ 4 * γ * t ^ 2 -
      90 * (B : ℂ) * Complex.I * c * (η : ℂ) ^ 4 * γ) * hd2C +
    (-c * (t - 1) * (t + 1) * (-2 * (A : ℂ) * c ^ 3 * t + 6 * (A : ℂ) * c * t ^ 3 -
      2 * (A : ℂ) * c * t - 6 * (B : ℂ) * Complex.I * c ^ 2 * t ^ 2 + (B : ℂ) * Complex.I * c ^ 2
      + 2 * (B : ℂ) * Complex.I * t ^ 4 - (B : ℂ) * Complex.I * t ^ 2)) * hα +
    (24 * (A : ℂ) * t ^ 5 - 40 * (A : ℂ) * t ^ 3 + 16 * (A : ℂ) * t -
      24 * (B : ℂ) * Complex.I * c * t ^ 4 + 28 * (B : ℂ) * Complex.I * c * t ^ 2 -
      5 * (B : ℂ) * Complex.I * c) * hβ +
    (-2 * (A : ℂ) * t ^ 3 + 2 * (A : ℂ) * t + 2 * (B : ℂ) * Complex.I * c * t ^ 2 -
      (B : ℂ) * Complex.I * c) * hv

/-- Solution XIII yields an exact travelling-wave solution of the fifth-order KdV PDE (Eq. (1)). -/
theorem isFifthOrderKdVSol_solutionXIII {α β γ : ℂ} {A B η v : ℝ}
    (hp : IsSolXIIIParams α β γ A B η v) :
    IsFifthOrderKdVSol α β γ (travellingWaveProfile (solutionXIII A B) η v) :=
  isFifthOrderKdVSol_travellingWaveProfile (isTravellingWaveODESol_solutionXIII hp)

/-- Solution XIII is PT-invariant with PT-eigenvalue $+1$. -/
theorem isPTInvariant_solutionXIII (A B : ℝ) : IsPTInvariant 1 (solutionXIII A B) :=
  isPTInvariant_one_of_even_odd
    (fun y ↦ by simp [Real.cosh_neg])
    (fun y ↦ by simp [Real.cosh_neg, Real.tanh_neg])

/-- Pointwise hyperbolic limit ($k \to 1^-$) of Solution IX equals Solution XIII. -/
theorem tendsto_solutionIX_nhdsLT_one (A B y : ℝ) :
    Tendsto (fun k ↦ solutionIX A B k y) (𝓝[<] 1) (𝓝 (solutionXIII A B y)) := by
  have h1 := ((TauCeti.Real.tendsto_jacobiDn_nhdsLT_one y).pow 2).const_mul A
  have hk : Tendsto (fun k : ℝ ↦ B * k ^ 2) (𝓝[<] 1) (𝓝 (B * 1 ^ 2)) :=
    (tendsto_const_nhds.mul (tendsto_id.pow 2)).mono_left nhdsWithin_le_nhds
  have h2 := (hk.mul (TauCeti.Real.tendsto_jacobiCn_nhdsLT_one y)).mul
    (TauCeti.Real.tendsto_jacobiSn_nhdsLT_one y)
  have hc1 := Complex.continuous_ofReal.continuousAt.tendsto.comp h1
  have hc2 := (Complex.continuous_ofReal.continuousAt.tendsto.comp h2).const_mul Complex.I
  have hadd := hc1.add hc2
  have hlim :
      ((A * (1 / Real.cosh y) ^ 2 : ℝ) : ℂ) +
          Complex.I * ((B * 1 ^ 2 * (1 / Real.cosh y) * Real.tanh y : ℝ) : ℂ) =
        solutionXIII A B y := by
    simp only [solutionXIII]
    push_cast
    ring
  rw [hlim] at hadd
  exact hadd

/-- Pointwise hyperbolic limit ($k \to 1^-$) of Solution X equals Solution XIII. -/
theorem tendsto_solutionX_nhdsLT_one (A B y : ℝ) :
    Tendsto (fun k ↦ solutionX A B k y) (𝓝[<] 1) (𝓝 (solutionXIII A B y)) := by
  have h1 := ((TauCeti.Real.tendsto_jacobiDn_nhdsLT_one y).pow 2).const_mul A
  have hk : Tendsto (fun k : ℝ ↦ B * k) (𝓝[<] 1) (𝓝 (B * 1)) :=
    (tendsto_const_nhds.mul tendsto_id).mono_left nhdsWithin_le_nhds
  have h2 := (hk.mul (TauCeti.Real.tendsto_jacobiDn_nhdsLT_one y)).mul
    (TauCeti.Real.tendsto_jacobiSn_nhdsLT_one y)
  have hc1 := Complex.continuous_ofReal.continuousAt.tendsto.comp h1
  have hc2 := (Complex.continuous_ofReal.continuousAt.tendsto.comp h2).const_mul Complex.I
  have hadd := hc1.add hc2
  have hlim :
      ((A * (1 / Real.cosh y) ^ 2 : ℝ) : ℂ) +
          Complex.I * ((B * 1 * (1 / Real.cosh y) * Real.tanh y : ℝ) : ℂ) =
        solutionXIII A B y := by
    simp only [solutionXIII]
    push_cast
    ring
  rw [hlim] at hadd
  exact hadd

/-- Pointwise hyperbolic limit ($k \to 1^-$) of Solution XI equals Solution XIII. -/
theorem tendsto_solutionXI_nhdsLT_one (A B y : ℝ) :
    Tendsto (fun k ↦ solutionXI A B k y) (𝓝[<] 1) (𝓝 (solutionXIII A B y)) := by
  have hkA : Tendsto (fun k : ℝ ↦ A * k) (𝓝[<] 1) (𝓝 (A * 1)) :=
    (tendsto_const_nhds.mul tendsto_id).mono_left nhdsWithin_le_nhds
  have hkB : Tendsto (fun k : ℝ ↦ B * k ^ 2) (𝓝[<] 1) (𝓝 (B * 1 ^ 2)) :=
    (tendsto_const_nhds.mul (tendsto_id.pow 2)).mono_left nhdsWithin_le_nhds
  have h1 := (hkA.mul (TauCeti.Real.tendsto_jacobiCn_nhdsLT_one y)).mul
    (TauCeti.Real.tendsto_jacobiDn_nhdsLT_one y)
  have h2 := (hkB.mul (TauCeti.Real.tendsto_jacobiSn_nhdsLT_one y)).mul
    (TauCeti.Real.tendsto_jacobiCn_nhdsLT_one y)
  have hc1 := Complex.continuous_ofReal.continuousAt.tendsto.comp h1
  have hc2 := (Complex.continuous_ofReal.continuousAt.tendsto.comp h2).const_mul Complex.I
  have hadd := hc1.add hc2
  have hlim :
      ((A * 1 * (1 / Real.cosh y) * (1 / Real.cosh y) : ℝ) : ℂ) +
          Complex.I * ((B * 1 ^ 2 * Real.tanh y * (1 / Real.cosh y) : ℝ) : ℂ) =
        solutionXIII A B y := by
    simp only [solutionXIII]
    push_cast
    ring
  rw [hlim] at hadd
  exact hadd

/-- Pointwise hyperbolic limit ($k \to 1^-$) of Solution XII equals Solution XIII. -/
theorem tendsto_solutionXII_nhdsLT_one (A B y : ℝ) :
    Tendsto (fun k ↦ solutionXII A B k y) (𝓝[<] 1) (𝓝 (solutionXIII A B y)) := by
  have hk : Tendsto (fun k : ℝ ↦ (k : ℂ)) (𝓝[<] 1) (𝓝 (1 : ℂ)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_id).mono_left nhdsWithin_le_nhds
  have h1 := ((TauCeti.Real.tendsto_jacobiCn_nhdsLT_one y).mul
    (TauCeti.Real.tendsto_jacobiDn_nhdsLT_one y)).const_mul A
  have h2 := ((TauCeti.Real.tendsto_jacobiSn_nhdsLT_one y).mul
    (TauCeti.Real.tendsto_jacobiDn_nhdsLT_one y)).const_mul B
  have hc1 := Complex.continuous_ofReal.continuousAt.tendsto.comp h1
  have hc2 := (Complex.continuous_ofReal.continuousAt.tendsto.comp h2).const_mul Complex.I
  have hprod := hk.mul (hc1.add hc2)
  have hlim :
      (1 : ℂ) * (((A * (1 / Real.cosh y * (1 / Real.cosh y)) : ℝ) : ℂ) +
          Complex.I * ((B * (Real.tanh y * (1 / Real.cosh y)) : ℝ) : ℂ)) =
        solutionXIII A B y := by
    simp only [solutionXIII]
    push_cast
    ring
  rw [hlim] at hprod
  simpa [solutionXII, mul_assoc] using hprod

end Papers.arxiv_2512_12173
