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

/-!
# Real Quadratically Superposed Periodic Solutions (Section 3)

Formalizes Solutions VII and VIII from Section 3 of Avinash Khare and Avadh Saxena,
"Linear Superposition of Quadratic Functions in a Fifth Order KdV-Type Equation"
(`arXiv:2512.12173v1`), proving that both real linear superpositions ($B = \pm A$) satisfy
the travelling-wave ODE (Eq. (3)), the full fifth-order KdV-type PDE (Eq. (1)), and
PT-invariance with eigenvalue $+1$.

## Main declarations

- `Papers.arxiv_2512_12173.solutionVII`, `Papers.arxiv_2512_12173.IsSolVIIParams`:
  Solution VII, $u(y) = A\,\mathrm{dn}^2(y, m) + B\sqrt{m}\,\mathrm{cn}(y, m)\,\mathrm{dn}(y, m)$
  with $B = \pm A$ (Eqs. (17)–(18)).
- `Papers.arxiv_2512_12173.solutionVIII`, `Papers.arxiv_2512_12173.IsSolVIIIParams`:
  Solution VIII,
  $u(y) = A\sqrt{m}\,\mathrm{sn}(y, m)\,\mathrm{dn}(y, m)
    + B m\,\mathrm{sn}(y, m)\,\mathrm{cn}(y, m)$
  with $B = \pm A$ (Eqs. (19)–(20)).

## Source correspondence

- `quadsup3.tex`, Section 3, Eqs.–.
-/

public section

namespace Papers.arxiv_2512_12173

private lemma jacobi_dn_sq_complex {k : ℝ} (hk : k ^ 2 < 1) (y : ℝ) :
    (TauCeti.Real.jacobiDn k y : ℂ) ^ 2 =
      1 - (k : ℂ) ^ 2 * (TauCeti.Real.jacobiSn k y : ℂ) ^ 2 := by
  exact_mod_cast (isEllipticTriple_jacobi hk).d_sq y

/-! ### Solution VII:
$u(y) = A\,\mathrm{dn}^2(y, m)
  + B\sqrt{m}\,\mathrm{cn}(y, m)\,\mathrm{dn}(y, m)$ (Eqs. (17)–(18)) -/

/-- Solution VII (Eq. (17)):
$U(y) = A\,\mathrm{dn}^2(y, k) + B k\,\mathrm{cn}(y, k)\,\mathrm{dn}(y, k)$
with $m = k^2$. -/
@[expose] noncomputable def solutionVII (A B k y : ℝ) : ℂ :=
  ((A * TauCeti.Real.jacobiDn k y ^ 2 +
    B * k * TauCeti.Real.jacobiCn k y * TauCeti.Real.jacobiDn k y : ℝ) : ℂ)

@[simp]
lemma solutionVII_apply (A B k y : ℝ) :
    solutionVII A B k y =
  ((A * TauCeti.Real.jacobiDn k y ^ 2 +
    B * k * TauCeti.Real.jacobiCn k y * TauCeti.Real.jacobiDn k y : ℝ) : ℂ) :=
  rfl

lemma solutionVII_eq_quadCombination (A B k : ℝ) :
    solutionVII A B k = quadCombination (A : ℂ) ((B * k : ℝ) : ℂ) 0 0
      (TauCeti.Real.jacobiSn k) (TauCeti.Real.jacobiCn k) (TauCeti.Real.jacobiDn k) := by
  ext y
  simp [solutionVII, mul_assoc]

/-- Parameter constraints (Eq. (18)) for Solution VII with $B = \pm A$ ($B^2 = A^2$) and
$m = k^2$. -/
def IsSolVIIParams (α β γ : ℂ) (A B k η v : ℝ) : Prop :=
  let m := k ^ 2
  B ^ 2 = A ^ 2 ∧
    α * (A : ℂ) ^ 2 = -90 * γ * ((η : ℂ) ^ 4) ∧
    β * ((η : ℂ) ^ 2) = ((-5 * (5 - m) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) ∧
    (v : ℂ) = ((-4 * (16 - m * (1 - m)) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4)

lemma isSolVIIParams_iff (α β γ : ℂ) (A B k η v : ℝ) :
    IsSolVIIParams α β γ A B k η v ↔
      let m := k ^ 2
      B ^ 2 = A ^ 2 ∧
        α * (A : ℂ) ^ 2 = -90 * γ * ((η : ℂ) ^ 4) ∧
        β * ((η : ℂ) ^ 2) = ((-5 * (5 - m) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) ∧
        (v : ℂ) = ((-4 * (16 - m * (1 - m)) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) :=
  Iff.rfl

/-- Solution VII satisfies the travelling-wave ODE (Eq. (3)) for both $B = A$ and $B = -A$
whenever $k^2 < 1$. -/
theorem isTravellingWaveODESol_solutionVII {α β γ : ℂ} {A B k η v : ℝ}
    (hk : k ^ 2 < 1) (hp : IsSolVIIParams α β γ A B k η v) :
    IsTravellingWaveODESol α β γ η v (solutionVII A B k) := by
  rw [solutionVII_eq_quadCombination]
  set h := isEllipticTriple_jacobi hk
  refine ⟨contDiff_quadCombination h (A : ℂ) ((B * k : ℝ) : ℂ) 0 0, fun y ↦ ?_⟩
  rw [travellingWaveODEOperator_quadCombination h]
  rcases iteratedDeriv_quadDD h y with ⟨hd1_1, hd3_1, hd5_1⟩
  rcases iteratedDeriv_quadCD h y with ⟨hd1_2, hd3_2, hd5_2⟩
  rw [hd1_1, hd3_1, hd5_1, hd1_2, hd3_2, hd5_2]
  rcases hp with ⟨hB2, hα, hβ, hv⟩
  have hB2C : (B : ℂ) ^ 2 = (A : ℂ) ^ 2 := by exact_mod_cast hB2
  have hs2c2C :
      (TauCeti.Real.jacobiSn k y : ℂ) ^ 2 + (TauCeti.Real.jacobiCn k y : ℂ) ^ 2 = 1 := by
    exact_mod_cast h.s_sq_add_c_sq y
  have hd2C := jacobi_dn_sq_complex hk y
  set s : ℂ := (TauCeti.Real.jacobiSn k y : ℂ)
  set c : ℂ := (TauCeti.Real.jacobiCn k y : ℂ)
  set d : ℂ := (TauCeti.Real.jacobiDn k y : ℂ)
  simp only [quadCombination_apply, quadDD_apply, quadCD_apply, zero_mul, add_zero,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_one] at *
  linear_combination
    (α * c * d ^ 2 * (k : ℂ) ^ 2 * s * (-2 * (A : ℂ) * c ^ 2 * d * (k : ℂ) ^ 2 +
      4 * (A : ℂ) * d * (k : ℂ) ^ 2 * s ^ 2 - 2 * (A : ℂ) * d * (k : ℂ) ^ 2 - 2 * (A : ℂ) * d +
      2 * (B : ℂ) * c * (k : ℂ) ^ 3 * s ^ 2 - (B : ℂ) * c * (k : ℂ) ^ 3 -
      (B : ℂ) * c * (k : ℂ))) * hB2C +
    ((k : ℂ) * s * (-2 * (A : ℂ) ^ 3 * α * c ^ 3 * d * (k : ℂ) ^ 3 -
      2 * (A : ℂ) ^ 3 * α * c * d ^ 3 * (k : ℂ) +
      4 * (A : ℂ) ^ 3 * α * c * d * (k : ℂ) ^ 3 * s ^ 2 -
      2 * (A : ℂ) ^ 3 * α * c * d * (k : ℂ) ^ 3 - 2 * (A : ℂ) ^ 3 * α * c * d * (k : ℂ) -
      4 * (A : ℂ) ^ 2 * (B : ℂ) * α * c ^ 2 * d ^ 2 * (k : ℂ) ^ 2 +
      2 * (A : ℂ) ^ 2 * (B : ℂ) * α * c ^ 2 * (k : ℂ) ^ 4 * s ^ 2 -
      (A : ℂ) ^ 2 * (B : ℂ) * α * c ^ 2 * (k : ℂ) ^ 4 -
      (A : ℂ) ^ 2 * (B : ℂ) * α * c ^ 2 * (k : ℂ) ^ 2 +
      2 * (A : ℂ) ^ 2 * (B : ℂ) * α * d ^ 2 * (k : ℂ) ^ 2 * s ^ 2 -
      (A : ℂ) ^ 2 * (B : ℂ) * α * d ^ 2 * (k : ℂ) ^ 2 - (A : ℂ) ^ 2 * (B : ℂ) * α * d ^ 2 -
      180 * (A : ℂ) * c * d * (η : ℂ) ^ 4 * γ * (k : ℂ) ^ 3 * s ^ 2 +
      180 * (A : ℂ) * c * d * (η : ℂ) ^ 4 * γ * (k : ℂ) +
      540 * (B : ℂ) * (η : ℂ) ^ 4 * γ * (k : ℂ) ^ 4 * s ^ 4 -
      450 * (B : ℂ) * (η : ℂ) ^ 4 * γ * (k : ℂ) ^ 4 * s ^ 2 -
      630 * (B : ℂ) * (η : ℂ) ^ 4 * γ * (k : ℂ) ^ 2 * s ^ 2 +
      450 * (B : ℂ) * (η : ℂ) ^ 4 * γ * (k : ℂ) ^ 2 + 90 * (B : ℂ) * (η : ℂ) ^ 4 * γ)) * hd2C +
    (-(A : ℂ) ^ 2 * α * (k : ℂ) ^ 3 * s * ((k : ℂ) * s - 1) * ((k : ℂ) * s +
      1) * (-2 * (A : ℂ) * c * d * (k : ℂ) - 4 * (B : ℂ) * d ^ 2 +
      2 * (B : ℂ) * (k : ℂ) ^ 2 * s ^ 2 - (B : ℂ) * (k : ℂ) ^ 2 - (B : ℂ))) * hs2c2C +
    ((k : ℂ) * s * ((k : ℂ) * s - 1) * ((k : ℂ) * s + 1) * (2 * (A : ℂ) * c * d ^ 3 * (k : ℂ) -
      6 * (A : ℂ) * c * d * (k : ℂ) ^ 3 * s ^ 2 + 4 * (A : ℂ) * c * d * (k : ℂ) ^ 3 +
      2 * (A : ℂ) * c * d * (k : ℂ) - 6 * (B : ℂ) * d ^ 2 * (k : ℂ) ^ 2 * s ^ 2 +
      5 * (B : ℂ) * d ^ 2 * (k : ℂ) ^ 2 + (B : ℂ) * d ^ 2 + 2 * (B : ℂ) * (k : ℂ) ^ 4 * s ^ 4 -
      3 * (B : ℂ) * (k : ℂ) ^ 4 * s ^ 2 + (B : ℂ) * (k : ℂ) ^ 4 - (B : ℂ) * (k : ℂ) ^ 2 * s ^ 2 +
      (B : ℂ) * (k : ℂ) ^ 2)) * hα +
    (-24 * (A : ℂ) * c * d * (k : ℂ) ^ 4 * s ^ 3 + 8 * (A : ℂ) * c * d * (k : ℂ) ^ 4 * s +
      8 * (A : ℂ) * c * d * (k : ℂ) ^ 2 * s + 24 * (B : ℂ) * (k : ℂ) ^ 5 * s ^ 5 -
      20 * (B : ℂ) * (k : ℂ) ^ 5 * s ^ 3 + (B : ℂ) * (k : ℂ) ^ 5 * s -
      20 * (B : ℂ) * (k : ℂ) ^ 3 * s ^ 3 + 14 * (B : ℂ) * (k : ℂ) ^ 3 * s +
      (B : ℂ) * (k : ℂ) * s) * hβ +
    (2 * (A : ℂ) * c * d * (k : ℂ) ^ 2 * s - 2 * (B : ℂ) * (k : ℂ) ^ 3 * s ^ 3 +
      (B : ℂ) * (k : ℂ) ^ 3 * s + (B : ℂ) * (k : ℂ) * s) * hv

/-- Solution VII yields an exact travelling-wave solution of the fifth-order KdV PDE (Eq. (1)). -/
theorem isFifthOrderKdVSol_solutionVII {α β γ : ℂ} {A B k η v : ℝ}
    (hk : k ^ 2 < 1) (hp : IsSolVIIParams α β γ A B k η v) :
    IsFifthOrderKdVSol α β γ (travellingWaveProfile (solutionVII A B k) η v) :=
  isFifthOrderKdVSol_travellingWaveProfile (isTravellingWaveODESol_solutionVII hk hp)

/-- Solution VII is real and even, hence PT-invariant with PT-eigenvalue $+1$. -/
theorem isPTInvariant_solutionVII (A B k : ℝ) : IsPTInvariant 1 (solutionVII A B k) :=
  isPTInvariant_one_of_real_even (fun y ↦ by
    simp [TauCeti.Real.jacobiCn_neg, TauCeti.Real.jacobiDn_neg])

/-! ### Solution VIII:
$u(y) = A\sqrt{m}\,\mathrm{sn}(y, m)\,\mathrm{dn}(y, m) + B m\,\mathrm{sn}(y, m)\,\mathrm{cn}(y, m)$
(Eqs. (19)–(20)) -/

/-- Solution VIII (Eq. (19)):
$U(y) = A k\,\mathrm{sn}(y, k)\,\mathrm{dn}(y, k) + B k^2\,\mathrm{sn}(y, k)\,\mathrm{cn}(y, k)$
with $m = k^2$. -/
@[expose] noncomputable def solutionVIII (A B k y : ℝ) : ℂ :=
  ((A * k * TauCeti.Real.jacobiSn k y * TauCeti.Real.jacobiDn k y +
    B * k ^ 2 * TauCeti.Real.jacobiSn k y * TauCeti.Real.jacobiCn k y : ℝ) : ℂ)

@[simp]
lemma solutionVIII_apply (A B k y : ℝ) :
    solutionVIII A B k y =
  ((A * k * TauCeti.Real.jacobiSn k y * TauCeti.Real.jacobiDn k y +
    B * k ^ 2 * TauCeti.Real.jacobiSn k y * TauCeti.Real.jacobiCn k y : ℝ) : ℂ) :=
  rfl

lemma solutionVIII_eq_quadCombination (A B k : ℝ) :
    solutionVIII A B k = quadCombination 0 0 ((A * k : ℝ) : ℂ) ((B * k ^ 2 : ℝ) : ℂ)
      (TauCeti.Real.jacobiSn k) (TauCeti.Real.jacobiCn k) (TauCeti.Real.jacobiDn k) := by
  ext y
  simp [solutionVIII, mul_assoc]

/-- Parameter constraints (Eq. (20)) for Solution VIII with $B = \pm A$ ($B^2 = A^2$) and
$m = k^2$. -/
def IsSolVIIIParams (α β γ : ℂ) (A B k η v : ℝ) : Prop :=
  let m := k ^ 2
  B ^ 2 = A ^ 2 ∧
    α * (A : ℂ) ^ 2 = 90 * γ * ((η : ℂ) ^ 4) ∧
    β * ((η : ℂ) ^ 2) = ((5 * (1 + m) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) ∧
    (v : ℂ) = ((19 * m - 4 * (1 + m ^ 2) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4)

lemma isSolVIIIParams_iff (α β γ : ℂ) (A B k η v : ℝ) :
    IsSolVIIIParams α β γ A B k η v ↔
      let m := k ^ 2
      B ^ 2 = A ^ 2 ∧
        α * (A : ℂ) ^ 2 = 90 * γ * ((η : ℂ) ^ 4) ∧
        β * ((η : ℂ) ^ 2) = ((5 * (1 + m) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) ∧
        (v : ℂ) = ((19 * m - 4 * (1 + m ^ 2) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) :=
  Iff.rfl

/-- Solution VIII satisfies the travelling-wave ODE (Eq. (3)) for both $B = A$ and $B = -A$
whenever $k^2 < 1$. -/
theorem isTravellingWaveODESol_solutionVIII {α β γ : ℂ} {A B k η v : ℝ}
    (hk : k ^ 2 < 1) (hp : IsSolVIIIParams α β γ A B k η v) :
    IsTravellingWaveODESol α β γ η v (solutionVIII A B k) := by
  rw [solutionVIII_eq_quadCombination]
  set h := isEllipticTriple_jacobi hk
  refine ⟨contDiff_quadCombination h 0 0 ((A * k : ℝ) : ℂ) ((B * k ^ 2 : ℝ) : ℂ), fun y ↦ ?_⟩
  rw [travellingWaveODEOperator_quadCombination h]
  rcases iteratedDeriv_quadSD h y with ⟨hd1_3, hd3_3, hd5_3⟩
  rcases iteratedDeriv_quadSC h y with ⟨hd1_4, hd3_4, hd5_4⟩
  rw [hd1_3, hd3_3, hd5_3, hd1_4, hd3_4, hd5_4]
  rcases hp with ⟨hB2, hα, hβ, hv⟩
  have hB2C : (B : ℂ) ^ 2 = (A : ℂ) ^ 2 := by exact_mod_cast hB2
  have hs2c2C :
      (TauCeti.Real.jacobiSn k y : ℂ) ^ 2 + (TauCeti.Real.jacobiCn k y : ℂ) ^ 2 = 1 := by
    exact_mod_cast h.s_sq_add_c_sq y
  have hd2C := jacobi_dn_sq_complex hk y
  set s : ℂ := (TauCeti.Real.jacobiSn k y : ℂ)
  set c : ℂ := (TauCeti.Real.jacobiCn k y : ℂ)
  set d : ℂ := (TauCeti.Real.jacobiDn k y : ℂ)
  simp only [quadCombination_apply, quadSD_apply, quadSC_apply, zero_mul, add_zero, zero_add,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_one] at *
  linear_combination
    (-α * c * (k : ℂ) ^ 5 * s ^ 2 * (2 * (A : ℂ) * c ^ 2 * (k : ℂ) ^ 2 * s ^ 2 - (A : ℂ) * c ^ 2
      + 4 * (A : ℂ) * d ^ 2 * s ^ 2 - 2 * (A : ℂ) * d ^ 2 + 2 * (B : ℂ) * c * d * (k : ℂ) * s ^ 2
      - (B : ℂ) * c * d * (k : ℂ))) * hB2C +
    (-6 * (A : ℂ) ^ 3 * α * c * (k : ℂ) ^ 5 * s ^ 4 +
      2 * (A : ℂ) ^ 3 * α * c * (k : ℂ) ^ 5 * s ^ 2 + (A : ℂ) ^ 3 * α * c * (k : ℂ) ^ 3 * s ^ 2 -
      2 * (A : ℂ) ^ 2 * (B : ℂ) * α * d * (k : ℂ) ^ 4 * s ^ 4 +
      (A : ℂ) ^ 2 * (B : ℂ) * α * d * (k : ℂ) ^ 4 * s ^ 2) * hd2C +
    (-2 * (A : ℂ) ^ 3 * α * c * (k : ℂ) ^ 7 * s ^ 4 + (A : ℂ) ^ 3 * α * c * (k : ℂ) ^ 5 * s ^ 2 -
      6 * (A : ℂ) ^ 2 * (B : ℂ) * α * d * (k : ℂ) ^ 6 * s ^ 4 +
      (A : ℂ) ^ 2 * (B : ℂ) * α * d * (k : ℂ) ^ 6 * s ^ 2 +
      2 * (A : ℂ) ^ 2 * (B : ℂ) * α * d * (k : ℂ) ^ 4 * s ^ 2) * hs2c2C +
    ((k : ℂ) ^ 3 * s ^ 2 * (8 * (A : ℂ) * c * (k : ℂ) ^ 4 * s ^ 4 -
      4 * (A : ℂ) * c * (k : ℂ) ^ 4 * s ^ 2 - 8 * (A : ℂ) * c * (k : ℂ) ^ 2 * s ^ 2 +
      3 * (A : ℂ) * c * (k : ℂ) ^ 2 + (A : ℂ) * c + 8 * (B : ℂ) * d * (k : ℂ) ^ 3 * s ^ 4 -
      8 * (B : ℂ) * d * (k : ℂ) ^ 3 * s ^ 2 + (B : ℂ) * d * (k : ℂ) ^ 3 -
      4 * (B : ℂ) * d * (k : ℂ) * s ^ 2 + 3 * (B : ℂ) * d * (k : ℂ))) * hα +
    (-(k : ℂ) * (24 * (A : ℂ) * c * (k : ℂ) ^ 4 * s ^ 4 - 8 * (A : ℂ) * c * (k : ℂ) ^ 4 * s ^ 2 -
      20 * (A : ℂ) * c * (k : ℂ) ^ 2 * s ^ 2 + 4 * (A : ℂ) * c * (k : ℂ) ^ 2 + (A : ℂ) * c +
      24 * (B : ℂ) * d * (k : ℂ) ^ 3 * s ^ 4 - 20 * (B : ℂ) * d * (k : ℂ) ^ 3 * s ^ 2 +
      (B : ℂ) * d * (k : ℂ) ^ 3 - 8 * (B : ℂ) * d * (k : ℂ) * s ^ 2 +
      4 * (B : ℂ) * d * (k : ℂ))) * hβ +
    (2 * (A : ℂ) * c * (k : ℂ) ^ 3 * s ^ 2 - (A : ℂ) * c * (k : ℂ) +
      2 * (B : ℂ) * d * (k : ℂ) ^ 2 * s ^ 2 - (B : ℂ) * d * (k : ℂ) ^ 2) * hv

/-- Solution VIII yields an exact travelling-wave solution of the fifth-order KdV PDE (Eq. (1)). -/
theorem isFifthOrderKdVSol_solutionVIII {α β γ : ℂ} {A B k η v : ℝ}
    (hk : k ^ 2 < 1) (hp : IsSolVIIIParams α β γ A B k η v) :
    IsFifthOrderKdVSol α β γ (travellingWaveProfile (solutionVIII A B k) η v) :=
  isFifthOrderKdVSol_travellingWaveProfile (isTravellingWaveODESol_solutionVIII hk hp)

/-- Solution VIII is real and odd, hence PT-invariant with PT-eigenvalue $-1$. -/
theorem isPTInvariant_solutionVIII (A B k : ℝ) : IsPTInvariant (-1) (solutionVIII A B k) :=
  isPTInvariant_neg_one_of_real_odd (fun y ↦ by
    simp only [TauCeti.Real.jacobiSn_neg, TauCeti.Real.jacobiCn_neg, TauCeti.Real.jacobiDn_neg]
    ring)

end Papers.arxiv_2512_12173
