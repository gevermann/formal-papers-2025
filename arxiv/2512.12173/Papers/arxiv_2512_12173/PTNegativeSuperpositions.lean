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

public import Papers.arxiv_2512_12173.PTPositiveSuperpositions

/-!
# Complex PT-Invariant Superposed Solutions with PT-Eigenvalue -1 (Section 4, Part 2)

Formalizes Solutions XIV–XVIII (Solution XIV is labeled "Solution IXV" in the preprint)
from Section 4 of Avinash Khare and Avadh Saxena, "Linear Superposition of Quadratic
Functions in a Fifth Order KdV-Type Equation" (`arXiv:2512.12173v1`), proving that each
complex linear superposition ($B = \pm A$) satisfies the travelling-wave ODE (Eq. (3)),
the full fifth-order KdV-type PDE (Eq. (1)), and PT-invariance with PT-eigenvalue $-1$,
that Solutions XIV–XVII converge pointwise as $k \to 1^-$ ($m = k^2 \to 1^-$) to the
hyperbolic Solution XVIII, and that Solutions XIV–XVIII are related to Solutions IX–XIII
by reversing the sign of $\alpha A^2$ while keeping $\beta \eta^2$ and $v$ unchanged.

## Main declarations

- `Papers.arxiv_2512_12173.solutionXIV`, `Papers.arxiv_2512_12173.IsSolXIVParams`:
  Solution XIV (labeled "Solution IXV"),
  $u(y) = A m\,\mathrm{cn}(y, m)\,\mathrm{sn}(y, m) + i B\,\mathrm{dn}^2(y, m)$ (Eqs. (31)–(32)).
- `Papers.arxiv_2512_12173.solutionXV`, `Papers.arxiv_2512_12173.IsSolXVParams`:
  Solution XV,
  $u(y) = A\sqrt{m}\,\mathrm{sn}(y, m)\,\mathrm{dn}(y, m) + i B\,\mathrm{dn}^2(y, m)$
  (Eqs. (33)–(34)).
- `Papers.arxiv_2512_12173.solutionXVI`, `Papers.arxiv_2512_12173.IsSolXVIParams`:
  Solution XVI,
  $u(y) = A m\,\mathrm{sn}(y, m)\,\mathrm{cn}(y, m)
    + i B\sqrt{m}\,\mathrm{cn}(y, m)\,\mathrm{dn}(y, m)$
  (Eqs. (35)–(36)).
- `Papers.arxiv_2512_12173.solutionXVII`, `Papers.arxiv_2512_12173.IsSolXVIIParams`:
  Solution XVII,
  $u(y) = \sqrt{m}[A\,\mathrm{sn}(y, m)\,\mathrm{dn}(y, m)
    + i B\,\mathrm{cn}(y, m)\,\mathrm{dn}(y, m)]$
  (Eqs. (37)–(38)).
- `Papers.arxiv_2512_12173.solutionXVIII`, `Papers.arxiv_2512_12173.IsSolXVIIIParams`:
  Solution XVIII, hyperbolic limit $u(y) = A\,\mathrm{sech}(y)\tanh(y) + i B\,\mathrm{sech}^2(y)$
  (Eqs. (39)–(40)), with pointwise convergence from Solutions XIV–XVII as $k \to 1^-$.

## Source correspondence

- `quadsup3.tex`, Section 4, Eqs.–.

## Formalization Notes

- Solution XIV is mislabeled "Solution IXV" at `quadsup3.tex:307` (while `quadsup3.tex:371`
  correctly refers to "solutions XIV to XVII").
- In Eq. (`quadsup3.tex:352`, Solution XVI), the wave velocity is printed as
  $v = -[4 - 11 m (1 - m)]\gamma \eta^4$ with a minus sign before $11 m(1 - m)$;
  `IsSolXVIParams` uses the true velocity $v = -[4 + 11 m (1 - m)]\gamma \eta^4$.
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

private lemma isParams_neg_alpha_iff {α β γ : ℂ} {A B η v : ℝ}
    {cβ cv : ℂ} :
    (B ^ 2 = A ^ 2 ∧ α * (A : ℂ) ^ 2 = 90 * γ * ((η : ℂ) ^ 4) ∧
      β * ((η : ℂ) ^ 2) = cβ * γ * ((η : ℂ) ^ 4) ∧
      (v : ℂ) = cv * γ * ((η : ℂ) ^ 4)) ↔
    (B ^ 2 = A ^ 2 ∧ (-α) * (A : ℂ) ^ 2 = -90 * γ * ((η : ℂ) ^ 4) ∧
      β * ((η : ℂ) ^ 2) = cβ * γ * ((η : ℂ) ^ 4) ∧
      (v : ℂ) = cv * γ * ((η : ℂ) ^ 4)) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, ?_, h3, h4⟩
    linear_combination -h2
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, ?_, h3, h4⟩
    linear_combination -h2

/-! ### Solution XIV ("IXV"):
$u(y) = A m\,\mathrm{cn}(y, m)\,\mathrm{sn}(y, m) + i B\,\mathrm{dn}^2(y, m)$ (Eqs. (31)–(32)) -/

/-- Solution XIV (Eq. (31), labeled "Solution IXV" in the preprint):
$U(y) = A k^2\,\mathrm{cn}(y, k)\,\mathrm{sn}(y, k) + i B\,\mathrm{dn}^2(y, k)$ with $m = k^2$. -/
@[expose] noncomputable def solutionXIV (A B k y : ℝ) : ℂ :=
  ((A * k ^ 2 * TauCeti.Real.jacobiCn k y * TauCeti.Real.jacobiSn k y : ℝ) : ℂ) +
    Complex.I * ((B * TauCeti.Real.jacobiDn k y ^ 2 : ℝ) : ℂ)

@[simp]
lemma solutionXIV_apply (A B k y : ℝ) :
    solutionXIV A B k y =
  ((A * k ^ 2 * TauCeti.Real.jacobiCn k y * TauCeti.Real.jacobiSn k y : ℝ) : ℂ) +
    Complex.I * ((B * TauCeti.Real.jacobiDn k y ^ 2 : ℝ) : ℂ) :=
  rfl

lemma solutionXIV_eq_quadCombination (A B k : ℝ) :
    solutionXIV A B k = quadCombination (Complex.I * (B : ℂ)) 0 0 ((A * k ^ 2 : ℝ) : ℂ)
      (TauCeti.Real.jacobiSn k) (TauCeti.Real.jacobiCn k) (TauCeti.Real.jacobiDn k) := by
  ext y
  simp [solutionXIV]
  ring

/-- Parameter constraints (Eq. (32)) for Solution XIV with $B = \pm A$ ($B^2 = A^2$) and
$m = k^2$. -/
def IsSolXIVParams (α β γ : ℂ) (A B k η v : ℝ) : Prop :=
  let m := k ^ 2
  B ^ 2 = A ^ 2 ∧
    α * (A : ℂ) ^ 2 = 90 * γ * ((η : ℂ) ^ 4) ∧
    β * ((η : ℂ) ^ 2) = ((-5 * (2 - m) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) ∧
    (v : ℂ) = ((-(4 * m ^ 2 + 34 * (1 - m)) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4)

lemma isSolXIVParams_iff (α β γ : ℂ) (A B k η v : ℝ) :
    IsSolXIVParams α β γ A B k η v ↔
      let m := k ^ 2
      B ^ 2 = A ^ 2 ∧
        α * (A : ℂ) ^ 2 = 90 * γ * ((η : ℂ) ^ 4) ∧
        β * ((η : ℂ) ^ 2) = ((-5 * (2 - m) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) ∧
        (v : ℂ) = ((-(4 * m ^ 2 + 34 * (1 - m)) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) :=
  Iff.rfl

/-- Parameter duality between Solutions XIV and IX: only the sign of $\alpha A^2$ reverses. -/
theorem isSolXIVParams_iff_isSolIXParams (α β γ : ℂ) (A B k η v : ℝ) :
    IsSolXIVParams α β γ A B k η v ↔ IsSolIXParams (-α) β γ A B k η v := by
  rw [isSolXIVParams_iff, isSolIXParams_iff]
  exact isParams_neg_alpha_iff

/-- Solution XIV satisfies the travelling-wave ODE (Eq. (3)) for both $B = A$ and $B = -A$
whenever $k^2 < 1$. -/
theorem isTravellingWaveODESol_solutionXIV {α β γ : ℂ} {A B k η v : ℝ}
    (hk : k ^ 2 < 1) (hp : IsSolXIVParams α β γ A B k η v) :
    IsTravellingWaveODESol α β γ η v (solutionXIV A B k) := by
  rw [solutionXIV_eq_quadCombination]
  set h := isEllipticTriple_jacobi hk
  refine ⟨contDiff_quadCombination h (Complex.I * (B : ℂ)) 0 0 ((A * k ^ 2 : ℝ) : ℂ), fun y ↦ ?_⟩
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
    (-4 * (A : ℂ) * (B : ℂ) ^ 2 * α * c ^ 2 * d ^ 3 * (k : ℂ) ^ 4 * s ^ 2 -
      2 * (A : ℂ) * (B : ℂ) ^ 2 * α * d ^ 5 * (k : ℂ) ^ 2 * s ^ 2 +
      (A : ℂ) * (B : ℂ) ^ 2 * α * d ^ 5 * (k : ℂ) ^ 2 -
      2 * (B : ℂ) ^ 3 * Complex.I * α * c * d ^ 5 * (k : ℂ) ^ 2 * s) * Complex.I_sq +
    (4 * (A : ℂ) * α * c ^ 2 * d ^ 3 * (k : ℂ) ^ 4 * s ^ 2 +
      2 * (A : ℂ) * α * d ^ 5 * (k : ℂ) ^ 2 * s ^ 2 - (A : ℂ) * α * d ^ 5 * (k : ℂ) ^ 2 +
      2 * (B : ℂ) * Complex.I * α * c * d ^ 5 * (k : ℂ) ^ 2 * s) * hB2C +
    (-d * (k : ℂ) ^ 2 * (-4 * (A : ℂ) ^ 3 * α * c ^ 2 * (k : ℂ) ^ 2 * s ^ 2 -
      2 * (A : ℂ) ^ 3 * α * d ^ 2 * s ^ 2 + (A : ℂ) ^ 3 * α * d ^ 2 -
      2 * (A : ℂ) ^ 2 * (B : ℂ) * Complex.I * α * c * d ^ 2 * s +
      4 * (A : ℂ) ^ 2 * (B : ℂ) * Complex.I * α * c * (k : ℂ) ^ 2 * s ^ 3 -
      2 * (A : ℂ) ^ 2 * (B : ℂ) * Complex.I * α * c * (k : ℂ) ^ 2 * s +
      180 * (A : ℂ) * (η : ℂ) ^ 4 * γ * (k : ℂ) ^ 2 * s ^ 4 -
      90 * (A : ℂ) * (η : ℂ) ^ 4 * γ * (k : ℂ) ^ 2 * s ^ 2 -
      180 * (A : ℂ) * (η : ℂ) ^ 4 * γ * s ^ 2 + 90 * (A : ℂ) * (η : ℂ) ^ 4 * γ +
      180 * (B : ℂ) * Complex.I * c * (η : ℂ) ^ 4 * γ * (k : ℂ) ^ 2 * s ^ 3 -
      180 * (B : ℂ) * Complex.I * c * (η : ℂ) ^ 4 * γ * s)) * hd2C +
    (-6 * (A : ℂ) ^ 3 * α * d * (k : ℂ) ^ 6 * s ^ 4 + (A : ℂ) ^ 3 * α * d * (k : ℂ) ^ 6 * s ^ 2 +
      4 * (A : ℂ) ^ 3 * α * d * (k : ℂ) ^ 4 * s ^ 2 -
      2 * (A : ℂ) ^ 2 * (B : ℂ) * Complex.I * α * c * d * (k : ℂ) ^ 6 * s ^ 3) * hs2c2C +
    (d * (k : ℂ) ^ 2 * (-2 * (A : ℂ) * d ^ 2 * (k : ℂ) ^ 2 * s ^ 4 +
      (A : ℂ) * d ^ 2 * (k : ℂ) ^ 2 * s ^ 2 + 2 * (A : ℂ) * d ^ 2 * s ^ 2 - (A : ℂ) * d ^ 2 +
      6 * (A : ℂ) * (k : ℂ) ^ 4 * s ^ 6 - 7 * (A : ℂ) * (k : ℂ) ^ 4 * s ^ 4 +
      (A : ℂ) * (k : ℂ) ^ 4 * s ^ 2 - 4 * (A : ℂ) * (k : ℂ) ^ 2 * s ^ 4 +
      4 * (A : ℂ) * (k : ℂ) ^ 2 * s ^ 2 -
      2 * (B : ℂ) * Complex.I * c * d ^ 2 * (k : ℂ) ^ 2 * s ^ 3 +
      2 * (B : ℂ) * Complex.I * c * d ^ 2 * s + 6 * (B : ℂ) * Complex.I * c * (k : ℂ) ^ 4 * s ^ 5
      - 4 * (B : ℂ) * Complex.I * c * (k : ℂ) ^ 4 * s ^ 3 -
      4 * (B : ℂ) * Complex.I * c * (k : ℂ) ^ 2 * s ^ 3 +
      2 * (B : ℂ) * Complex.I * c * (k : ℂ) ^ 2 * s)) * hα +
    (-24 * (A : ℂ) * d * (k : ℂ) ^ 4 * s ^ 4 + 20 * (A : ℂ) * d * (k : ℂ) ^ 4 * s ^ 2 -
      (A : ℂ) * d * (k : ℂ) ^ 4 + 8 * (A : ℂ) * d * (k : ℂ) ^ 2 * s ^ 2 -
      4 * (A : ℂ) * d * (k : ℂ) ^ 2 - 24 * (B : ℂ) * Complex.I * c * d * (k : ℂ) ^ 4 * s ^ 3 +
      8 * (B : ℂ) * Complex.I * c * d * (k : ℂ) ^ 4 * s +
      8 * (B : ℂ) * Complex.I * c * d * (k : ℂ) ^ 2 * s) * hβ +
    (2 * (A : ℂ) * d * (k : ℂ) ^ 2 * s ^ 2 - (A : ℂ) * d * (k : ℂ) ^ 2 +
      2 * (B : ℂ) * Complex.I * c * d * (k : ℂ) ^ 2 * s) * hv

/-- Solution XIV yields an exact travelling-wave solution of the fifth-order KdV PDE (Eq. (1)). -/
theorem isFifthOrderKdVSol_solutionXIV {α β γ : ℂ} {A B k η v : ℝ}
    (hk : k ^ 2 < 1) (hp : IsSolXIVParams α β γ A B k η v) :
    IsFifthOrderKdVSol α β γ (travellingWaveProfile (solutionXIV A B k) η v) :=
  isFifthOrderKdVSol_travellingWaveProfile (isTravellingWaveODESol_solutionXIV hk hp)

/-- Solution XIV is PT-invariant with PT-eigenvalue $-1$. -/
theorem isPTInvariant_solutionXIV (A B k : ℝ) : IsPTInvariant (-1) (solutionXIV A B k) :=
  isPTInvariant_neg_one_of_odd_even
    (fun y ↦ by simp [TauCeti.Real.jacobiSn_neg, TauCeti.Real.jacobiCn_neg])
    (fun y ↦ by simp [TauCeti.Real.jacobiDn_neg])

/-! ### Solution XV:
$u(y) = A\sqrt{m}\,\mathrm{sn}(y, m)\,\mathrm{dn}(y, m)
  + i B\,\mathrm{dn}^2(y, m)$ (Eqs. (33)–(34)) -/

/-- Solution XV (Eq. (33)):
$U(y) = A k\,\mathrm{sn}(y, k)\,\mathrm{dn}(y, k) + i B\,\mathrm{dn}^2(y, k)$ with $m = k^2$. -/
@[expose] noncomputable def solutionXV (A B k y : ℝ) : ℂ :=
  ((A * k * TauCeti.Real.jacobiSn k y * TauCeti.Real.jacobiDn k y : ℝ) : ℂ) +
    Complex.I * ((B * TauCeti.Real.jacobiDn k y ^ 2 : ℝ) : ℂ)

@[simp]
lemma solutionXV_apply (A B k y : ℝ) :
    solutionXV A B k y =
  ((A * k * TauCeti.Real.jacobiSn k y * TauCeti.Real.jacobiDn k y : ℝ) : ℂ) +
    Complex.I * ((B * TauCeti.Real.jacobiDn k y ^ 2 : ℝ) : ℂ) :=
  rfl

lemma solutionXV_eq_quadCombination (A B k : ℝ) :
    solutionXV A B k = quadCombination (Complex.I * (B : ℂ)) 0 ((A * k : ℝ) : ℂ) 0
      (TauCeti.Real.jacobiSn k) (TauCeti.Real.jacobiCn k) (TauCeti.Real.jacobiDn k) := by
  ext y
  simp [solutionXV]
  ring

/-- Parameter constraints (Eq. (34)) for Solution XV with $B = \pm A$ ($B^2 = A^2$) and
$m = k^2$. -/
def IsSolXVParams (α β γ : ℂ) (A B k η v : ℝ) : Prop :=
  let m := k ^ 2
  B ^ 2 = A ^ 2 ∧
    α * (A : ℂ) ^ 2 = 90 * γ * ((η : ℂ) ^ 4) ∧
    β * ((η : ℂ) ^ 2) = ((-5 * (5 - 4 * m) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) ∧
    (v : ℂ) = ((-(64 * (1 + m ^ 2) - 124 * m) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4)

lemma isSolXVParams_iff (α β γ : ℂ) (A B k η v : ℝ) :
    IsSolXVParams α β γ A B k η v ↔
      let m := k ^ 2
      B ^ 2 = A ^ 2 ∧
        α * (A : ℂ) ^ 2 = 90 * γ * ((η : ℂ) ^ 4) ∧
        β * ((η : ℂ) ^ 2) = ((-5 * (5 - 4 * m) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) ∧
        (v : ℂ) = ((-(64 * (1 + m ^ 2) - 124 * m) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) :=
  Iff.rfl

/-- Parameter duality between Solutions XV and X: only the sign of $\alpha A^2$ reverses. -/
theorem isSolXVParams_iff_isSolXParams (α β γ : ℂ) (A B k η v : ℝ) :
    IsSolXVParams α β γ A B k η v ↔ IsSolXParams (-α) β γ A B k η v := by
  rw [isSolXVParams_iff, isSolXParams_iff]
  exact isParams_neg_alpha_iff

/-- Solution XV satisfies the travelling-wave ODE (Eq. (3)) for both $B = A$ and $B = -A$
whenever $k^2 < 1$. -/
theorem isTravellingWaveODESol_solutionXV {α β γ : ℂ} {A B k η v : ℝ}
    (hk : k ^ 2 < 1) (hp : IsSolXVParams α β γ A B k η v) :
    IsTravellingWaveODESol α β γ η v (solutionXV A B k) := by
  rw [solutionXV_eq_quadCombination]
  set h := isEllipticTriple_jacobi hk
  refine ⟨contDiff_quadCombination h (Complex.I * (B : ℂ)) 0 ((A * k : ℝ) : ℂ) 0, fun y ↦ ?_⟩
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
    (-6 * (A : ℂ) * (B : ℂ) ^ 2 * α * c * d ^ 4 * (k : ℂ) ^ 3 * s ^ 2 +
      (A : ℂ) * (B : ℂ) ^ 2 * α * c * d ^ 4 * (k : ℂ) -
      2 * (B : ℂ) ^ 3 * Complex.I * α * c * d ^ 5 * (k : ℂ) ^ 2 * s) * Complex.I_sq +
    (6 * (A : ℂ) * α * c * d ^ 4 * (k : ℂ) ^ 3 * s ^ 2 - (A : ℂ) * α * c * d ^ 4 * (k : ℂ) +
      2 * (B : ℂ) * Complex.I * α * c * d ^ 5 * (k : ℂ) ^ 2 * s) * hB2C +
    (-c * (k : ℂ) * (-6 * (A : ℂ) ^ 3 * α * d ^ 2 * (k : ℂ) ^ 2 * s ^ 2 + (A : ℂ) ^ 3 * α * d ^ 2
      + 2 * (A : ℂ) ^ 3 * α * (k : ℂ) ^ 4 * s ^ 4 - (A : ℂ) ^ 3 * α * (k : ℂ) ^ 2 * s ^ 2 -
      2 * (A : ℂ) ^ 2 * (B : ℂ) * Complex.I * α * d ^ 3 * (k : ℂ) * s +
      6 * (A : ℂ) ^ 2 * (B : ℂ) * Complex.I * α * d * (k : ℂ) ^ 3 * s ^ 3 -
      2 * (A : ℂ) ^ 2 * (B : ℂ) * Complex.I * α * d * (k : ℂ) * s +
      540 * (A : ℂ) * (η : ℂ) ^ 4 * γ * (k : ℂ) ^ 4 * s ^ 4 -
      630 * (A : ℂ) * (η : ℂ) ^ 4 * γ * (k : ℂ) ^ 2 * s ^ 2 + 90 * (A : ℂ) * (η : ℂ) ^ 4 * γ +
      180 * (B : ℂ) * Complex.I * d * (η : ℂ) ^ 4 * γ * (k : ℂ) ^ 3 * s ^ 3 -
      180 * (B : ℂ) * Complex.I * d * (η : ℂ) ^ 4 * γ * (k : ℂ) * s)) * hd2C +
    (c * (k : ℂ) * ((k : ℂ) * s - 1) * ((k : ℂ) * s +
      1) * (-6 * (A : ℂ) * d ^ 2 * (k : ℂ) ^ 2 * s ^ 2 + (A : ℂ) * d ^ 2 +
      2 * (A : ℂ) * (k : ℂ) ^ 4 * s ^ 4 - (A : ℂ) * (k : ℂ) ^ 2 * s ^ 2 -
      2 * (B : ℂ) * Complex.I * d ^ 3 * (k : ℂ) * s +
      6 * (B : ℂ) * Complex.I * d * (k : ℂ) ^ 3 * s ^ 3 -
      2 * (B : ℂ) * Complex.I * d * (k : ℂ) * s)) * hα +
    (-24 * (A : ℂ) * c * (k : ℂ) ^ 5 * s ^ 4 + 8 * (A : ℂ) * c * (k : ℂ) ^ 5 * s ^ 2 +
      20 * (A : ℂ) * c * (k : ℂ) ^ 3 * s ^ 2 - 4 * (A : ℂ) * c * (k : ℂ) ^ 3 -
      (A : ℂ) * c * (k : ℂ) - 24 * (B : ℂ) * Complex.I * c * d * (k : ℂ) ^ 4 * s ^ 3 +
      8 * (B : ℂ) * Complex.I * c * d * (k : ℂ) ^ 4 * s +
      8 * (B : ℂ) * Complex.I * c * d * (k : ℂ) ^ 2 * s) * hβ +
    (2 * (A : ℂ) * c * (k : ℂ) ^ 3 * s ^ 2 - (A : ℂ) * c * (k : ℂ) +
      2 * (B : ℂ) * Complex.I * c * d * (k : ℂ) ^ 2 * s) * hv

/-- Solution XV yields an exact travelling-wave solution of the fifth-order KdV PDE (Eq. (1)). -/
theorem isFifthOrderKdVSol_solutionXV {α β γ : ℂ} {A B k η v : ℝ}
    (hk : k ^ 2 < 1) (hp : IsSolXVParams α β γ A B k η v) :
    IsFifthOrderKdVSol α β γ (travellingWaveProfile (solutionXV A B k) η v) :=
  isFifthOrderKdVSol_travellingWaveProfile (isTravellingWaveODESol_solutionXV hk hp)

/-- Solution XV is PT-invariant with PT-eigenvalue $-1$. -/
theorem isPTInvariant_solutionXV (A B k : ℝ) : IsPTInvariant (-1) (solutionXV A B k) :=
  isPTInvariant_neg_one_of_odd_even
    (fun y ↦ by simp [TauCeti.Real.jacobiSn_neg, TauCeti.Real.jacobiDn_neg])
    (fun y ↦ by simp [TauCeti.Real.jacobiDn_neg])

/-! ### Solution XVI:
$u(y) = A m\,\mathrm{sn}(y, m)\,\mathrm{cn}(y, m)
  + i B\sqrt{m}\,\mathrm{cn}(y, m)\,\mathrm{dn}(y, m)$ (Eqs. (35)–(36)) -/

/-- Solution XVI (Eq. (35)):
$U(y) = A k^2\,\mathrm{sn}(y, k)\,\mathrm{cn}(y, k) + i B k\,\mathrm{cn}(y, k)\,\mathrm{dn}(y, k)$
with $m = k^2$. -/
@[expose] noncomputable def solutionXVI (A B k y : ℝ) : ℂ :=
  ((A * k ^ 2 * TauCeti.Real.jacobiSn k y * TauCeti.Real.jacobiCn k y : ℝ) : ℂ) +
    Complex.I * ((B * k * TauCeti.Real.jacobiCn k y * TauCeti.Real.jacobiDn k y : ℝ) : ℂ)

@[simp]
lemma solutionXVI_apply (A B k y : ℝ) :
    solutionXVI A B k y =
  ((A * k ^ 2 * TauCeti.Real.jacobiSn k y * TauCeti.Real.jacobiCn k y : ℝ) : ℂ) +
    Complex.I * ((B * k * TauCeti.Real.jacobiCn k y * TauCeti.Real.jacobiDn k y : ℝ) : ℂ) :=
  rfl

lemma solutionXVI_eq_quadCombination (A B k : ℝ) :
    solutionXVI A B k = quadCombination 0 (Complex.I * ((B * k : ℝ) : ℂ)) 0 ((A * k ^ 2 : ℝ) : ℂ)
      (TauCeti.Real.jacobiSn k) (TauCeti.Real.jacobiCn k) (TauCeti.Real.jacobiDn k) := by
  ext y
  simp [solutionXVI]
  ring

/-- Parameter constraints (Eq. (36), repaired with $v = -[4 + 11 m(1 - m)]\gamma\eta^4$) for
Solution XVI with $B = \pm A$ ($B^2 = A^2$) and $m = k^2$. -/
def IsSolXVIParams (α β γ : ℂ) (A B k η v : ℝ) : Prop :=
  let m := k ^ 2
  B ^ 2 = A ^ 2 ∧
    α * (A : ℂ) ^ 2 = 90 * γ * ((η : ℂ) ^ 4) ∧
    β * ((η : ℂ) ^ 2) = ((-5 * (2 * m - 1) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) ∧
    (v : ℂ) = ((-(4 + 11 * m * (1 - m)) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4)

lemma isSolXVIParams_iff (α β γ : ℂ) (A B k η v : ℝ) :
    IsSolXVIParams α β γ A B k η v ↔
      let m := k ^ 2
      B ^ 2 = A ^ 2 ∧
        α * (A : ℂ) ^ 2 = 90 * γ * ((η : ℂ) ^ 4) ∧
        β * ((η : ℂ) ^ 2) = ((-5 * (2 * m - 1) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) ∧
        (v : ℂ) = ((-(4 + 11 * m * (1 - m)) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) :=
  Iff.rfl

/-- Parameter duality between Solutions XVI and XI: only the sign of $\alpha A^2$ reverses. -/
theorem isSolXVIParams_iff_isSolXIParams (α β γ : ℂ) (A B k η v : ℝ) :
    IsSolXVIParams α β γ A B k η v ↔ IsSolXIParams (-α) β γ A B k η v := by
  rw [isSolXVIParams_iff, isSolXIParams_iff]
  exact isParams_neg_alpha_iff

/-- Solution XVI satisfies the travelling-wave ODE (Eq. (3)) for both $B = A$ and $B = -A$
whenever $k^2 < 1$. -/
theorem isTravellingWaveODESol_solutionXVI {α β γ : ℂ} {A B k η v : ℝ}
    (hk : k ^ 2 < 1) (hp : IsSolXVIParams α β γ A B k η v) :
    IsTravellingWaveODESol α β γ η v (solutionXVI A B k) := by
  rw [solutionXVI_eq_quadCombination]
  set h := isEllipticTriple_jacobi hk
  refine ⟨contDiff_quadCombination h 0 (Complex.I * ((B * k : ℝ) : ℂ)) 0
    ((A * k ^ 2 : ℝ) : ℂ), fun y ↦ ?_⟩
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
    ((B : ℂ) ^ 2 * α * c ^ 2 * d * (k : ℂ) ^ 3 * (-2 * (A : ℂ) * d ^ 2 * (k : ℂ) * s ^ 2 +
      (A : ℂ) * d ^ 2 * (k : ℂ) + 4 * (A : ℂ) * (k : ℂ) ^ 3 * s ^ 4 -
      2 * (A : ℂ) * (k : ℂ) ^ 3 * s ^ 2 - 2 * (A : ℂ) * (k : ℂ) * s ^ 2 +
      2 * (B : ℂ) * Complex.I * d * (k : ℂ) ^ 2 * s ^ 3 -
      (B : ℂ) * Complex.I * d * (k : ℂ) ^ 2 * s - (B : ℂ) * Complex.I * d * s)) * Complex.I_sq +
    (-α * c ^ 2 * d * (k : ℂ) ^ 3 * (-2 * (A : ℂ) * d ^ 2 * (k : ℂ) * s ^ 2 +
      (A : ℂ) * d ^ 2 * (k : ℂ) + 4 * (A : ℂ) * (k : ℂ) ^ 3 * s ^ 4 -
      2 * (A : ℂ) * (k : ℂ) ^ 3 * s ^ 2 - 2 * (A : ℂ) * (k : ℂ) * s ^ 2 +
      2 * (B : ℂ) * Complex.I * d * (k : ℂ) ^ 2 * s ^ 3 -
      (B : ℂ) * Complex.I * d * (k : ℂ) ^ 2 * s - (B : ℂ) * Complex.I * d * s)) * hB2C +
    (2 * (A : ℂ) ^ 3 * α * c ^ 2 * d * (k : ℂ) ^ 4 * s ^ 2 -
      (A : ℂ) ^ 3 * α * c ^ 2 * d * (k : ℂ) ^ 4 -
      6 * (A : ℂ) ^ 2 * (B : ℂ) * Complex.I * α * c ^ 2 * (k : ℂ) ^ 5 * s ^ 3 +
      3 * (A : ℂ) ^ 2 * (B : ℂ) * Complex.I * α * c ^ 2 * (k : ℂ) ^ 5 * s +
      (A : ℂ) ^ 2 * (B : ℂ) * Complex.I * α * c ^ 2 * (k : ℂ) ^ 3 * s) * hd2C +
    ((A : ℂ) ^ 2 * α * (k : ℂ) ^ 3 * (-8 * (A : ℂ) * d * (k : ℂ) ^ 3 * s ^ 4 +
      4 * (A : ℂ) * d * (k : ℂ) ^ 3 * s ^ 2 + 4 * (A : ℂ) * d * (k : ℂ) * s ^ 2 -
      (A : ℂ) * d * (k : ℂ) + 8 * (B : ℂ) * Complex.I * (k : ℂ) ^ 4 * s ^ 5 -
      4 * (B : ℂ) * Complex.I * (k : ℂ) ^ 4 * s ^ 3 -
      8 * (B : ℂ) * Complex.I * (k : ℂ) ^ 2 * s ^ 3 + 3 * (B : ℂ) * Complex.I * (k : ℂ) ^ 2 * s +
      (B : ℂ) * Complex.I * s)) * hs2c2C +
    (-(k : ℂ) ^ 3 * (s - 1) * (s + 1) * (-8 * (A : ℂ) * d * (k : ℂ) ^ 3 * s ^ 4 +
      4 * (A : ℂ) * d * (k : ℂ) ^ 3 * s ^ 2 + 4 * (A : ℂ) * d * (k : ℂ) * s ^ 2 -
      (A : ℂ) * d * (k : ℂ) + 8 * (B : ℂ) * Complex.I * (k : ℂ) ^ 4 * s ^ 5 -
      4 * (B : ℂ) * Complex.I * (k : ℂ) ^ 4 * s ^ 3 -
      8 * (B : ℂ) * Complex.I * (k : ℂ) ^ 2 * s ^ 3 + 3 * (B : ℂ) * Complex.I * (k : ℂ) ^ 2 * s +
      (B : ℂ) * Complex.I * s)) * hα +
    ((k : ℂ) * (-24 * (A : ℂ) * d * (k : ℂ) ^ 3 * s ^ 4 + 20 * (A : ℂ) * d * (k : ℂ) ^ 3 * s ^ 2
      - (A : ℂ) * d * (k : ℂ) ^ 3 + 8 * (A : ℂ) * d * (k : ℂ) * s ^ 2 - 4 * (A : ℂ) * d * (k : ℂ)
      + 24 * (B : ℂ) * Complex.I * (k : ℂ) ^ 4 * s ^ 5 -
      20 * (B : ℂ) * Complex.I * (k : ℂ) ^ 4 * s ^ 3 + (B : ℂ) * Complex.I * (k : ℂ) ^ 4 * s -
      20 * (B : ℂ) * Complex.I * (k : ℂ) ^ 2 * s ^ 3 + 14 * (B : ℂ) * Complex.I * (k : ℂ) ^ 2 * s
      + (B : ℂ) * Complex.I * s)) * hβ +
    (2 * (A : ℂ) * d * (k : ℂ) ^ 2 * s ^ 2 - (A : ℂ) * d * (k : ℂ) ^ 2 -
      2 * (B : ℂ) * Complex.I * (k : ℂ) ^ 3 * s ^ 3 + (B : ℂ) * Complex.I * (k : ℂ) ^ 3 * s +
      (B : ℂ) * Complex.I * (k : ℂ) * s) * hv

/-- Solution XVI yields an exact travelling-wave solution of the fifth-order KdV PDE (Eq. (1)). -/
theorem isFifthOrderKdVSol_solutionXVI {α β γ : ℂ} {A B k η v : ℝ}
    (hk : k ^ 2 < 1) (hp : IsSolXVIParams α β γ A B k η v) :
    IsFifthOrderKdVSol α β γ (travellingWaveProfile (solutionXVI A B k) η v) :=
  isFifthOrderKdVSol_travellingWaveProfile (isTravellingWaveODESol_solutionXVI hk hp)

/-- Solution XVI is PT-invariant with PT-eigenvalue $-1$. -/
theorem isPTInvariant_solutionXVI (A B k : ℝ) : IsPTInvariant (-1) (solutionXVI A B k) :=
  isPTInvariant_neg_one_of_odd_even
    (fun y ↦ by simp [TauCeti.Real.jacobiSn_neg, TauCeti.Real.jacobiCn_neg])
    (fun y ↦ by simp [TauCeti.Real.jacobiCn_neg, TauCeti.Real.jacobiDn_neg])

/-! ### Solution XVII:
$u(y) = \sqrt{m}[A\,\mathrm{sn}(y, m)\,\mathrm{dn}(y, m)
  + i B\,\mathrm{cn}(y, m)\,\mathrm{dn}(y, m)]$ (Eqs. (37)–(38)) -/

/-- Solution XVII (Eq. (37)):
$U(y) = k [A\,\mathrm{sn}(y, k)\,\mathrm{dn}(y, k) + i B\,\mathrm{cn}(y, k)\,\mathrm{dn}(y, k)]$
with $m = k^2$. -/
@[expose] noncomputable def solutionXVII (A B k y : ℝ) : ℂ :=
  ((k : ℂ) * (((A * TauCeti.Real.jacobiSn k y * TauCeti.Real.jacobiDn k y : ℝ) : ℂ) +
    Complex.I * ((B * TauCeti.Real.jacobiCn k y * TauCeti.Real.jacobiDn k y : ℝ) : ℂ)))

@[simp]
lemma solutionXVII_apply (A B k y : ℝ) :
    solutionXVII A B k y =
  ((k : ℂ) * (((A * TauCeti.Real.jacobiSn k y * TauCeti.Real.jacobiDn k y : ℝ) : ℂ) +
    Complex.I * ((B * TauCeti.Real.jacobiCn k y * TauCeti.Real.jacobiDn k y : ℝ) : ℂ))) :=
  rfl

lemma solutionXVII_eq_quadCombination (A B k : ℝ) :
    solutionXVII A B k = quadCombination 0 (Complex.I * ((B * k : ℝ) : ℂ)) ((A * k : ℝ) : ℂ) 0
      (TauCeti.Real.jacobiSn k) (TauCeti.Real.jacobiCn k) (TauCeti.Real.jacobiDn k) := by
  ext y
  simp only [solutionXVII, quadCombination_apply, quadCD_apply, quadSD_apply, zero_mul,
    zero_add, add_zero, Complex.ofReal_mul]
  ring

/-- Parameter constraints (Eq. (38)) for Solution XVII with $B = \pm A$ ($B^2 = A^2$) and
$m = k^2$. -/
def IsSolXVIIParams (α β γ : ℂ) (A B k η v : ℝ) : Prop :=
  let m := k ^ 2
  B ^ 2 = A ^ 2 ∧
    α * (A : ℂ) ^ 2 = 90 * γ * ((η : ℂ) ^ 4) ∧
    β * ((η : ℂ) ^ 2) = ((-5 * (2 - m) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) ∧
    (v : ℂ) = ((-(4 * m ^ 2 - 11 * (1 - m)) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4)

lemma isSolXVIIParams_iff (α β γ : ℂ) (A B k η v : ℝ) :
    IsSolXVIIParams α β γ A B k η v ↔
      let m := k ^ 2
      B ^ 2 = A ^ 2 ∧
        α * (A : ℂ) ^ 2 = 90 * γ * ((η : ℂ) ^ 4) ∧
        β * ((η : ℂ) ^ 2) = ((-5 * (2 - m) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) ∧
        (v : ℂ) = ((-(4 * m ^ 2 - 11 * (1 - m)) : ℝ) : ℂ) * γ * ((η : ℂ) ^ 4) :=
  Iff.rfl

/-- Parameter duality between Solutions XVII and XII: only the sign of $\alpha A^2$ reverses. -/
theorem isSolXVIIParams_iff_isSolXIIParams (α β γ : ℂ) (A B k η v : ℝ) :
    IsSolXVIIParams α β γ A B k η v ↔ IsSolXIIParams (-α) β γ A B k η v := by
  rw [isSolXVIIParams_iff, isSolXIIParams_iff]
  exact isParams_neg_alpha_iff

/-- Solution XVII satisfies the travelling-wave ODE (Eq. (3)) for both $B = A$ and $B = -A$
whenever $k^2 < 1$. -/
theorem isTravellingWaveODESol_solutionXVII {α β γ : ℂ} {A B k η v : ℝ}
    (hk : k ^ 2 < 1) (hp : IsSolXVIIParams α β γ A B k η v) :
    IsTravellingWaveODESol α β γ η v (solutionXVII A B k) := by
  rw [solutionXVII_eq_quadCombination]
  set h := isEllipticTriple_jacobi hk
  refine ⟨contDiff_quadCombination h 0 (Complex.I * ((B * k : ℝ) : ℂ))
    ((A * k : ℝ) : ℂ) 0, fun y ↦ ?_⟩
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
    ((B : ℂ) ^ 2 * α * c * d ^ 2 * (k : ℂ) ^ 3 * (-2 * (A : ℂ) * c ^ 2 * (k : ℂ) ^ 2 * s ^ 2 +
      (A : ℂ) * c ^ 2 + 4 * (A : ℂ) * (k : ℂ) ^ 2 * s ^ 4 - 2 * (A : ℂ) * (k : ℂ) ^ 2 * s ^ 2 -
      2 * (A : ℂ) * s ^ 2 + 2 * (B : ℂ) * Complex.I * c * (k : ℂ) ^ 2 * s ^ 3 -
      (B : ℂ) * Complex.I * c * (k : ℂ) ^ 2 * s - (B : ℂ) * Complex.I * c * s)) * Complex.I_sq +
    (-α * c * d ^ 2 * (k : ℂ) ^ 3 * (-2 * (A : ℂ) * c ^ 2 * (k : ℂ) ^ 2 * s ^ 2 + (A : ℂ) * c ^ 2
      + 4 * (A : ℂ) * (k : ℂ) ^ 2 * s ^ 4 - 2 * (A : ℂ) * (k : ℂ) ^ 2 * s ^ 2 -
      2 * (A : ℂ) * s ^ 2 + 2 * (B : ℂ) * Complex.I * c * (k : ℂ) ^ 2 * s ^ 3 -
      (B : ℂ) * Complex.I * c * (k : ℂ) ^ 2 * s - (B : ℂ) * Complex.I * c * s)) * hB2C +
    ((A : ℂ) ^ 2 * α * (k : ℂ) ^ 3 * (2 * (A : ℂ) * c ^ 3 * (k : ℂ) ^ 2 * s ^ 2 - (A : ℂ) * c ^ 3
      - 6 * (A : ℂ) * c * (k : ℂ) ^ 2 * s ^ 4 + 2 * (A : ℂ) * c * (k : ℂ) ^ 2 * s ^ 2 +
      3 * (A : ℂ) * c * s ^ 2 - 6 * (B : ℂ) * Complex.I * c ^ 2 * (k : ℂ) ^ 2 * s ^ 3 +
      (B : ℂ) * Complex.I * c ^ 2 * (k : ℂ) ^ 2 * s + 3 * (B : ℂ) * Complex.I * c ^ 2 * s +
      2 * (B : ℂ) * Complex.I * (k : ℂ) ^ 2 * s ^ 5 - (B : ℂ) * Complex.I * (k : ℂ) ^ 2 * s ^ 3 -
      (B : ℂ) * Complex.I * s ^ 3)) * hd2C +
    ((A : ℂ) ^ 2 * α * (k : ℂ) ^ 3 * ((k : ℂ) * s - 1) * ((k : ℂ) * s +
      1) * (-2 * (A : ℂ) * c * (k : ℂ) ^ 2 * s ^ 2 + (A : ℂ) * c +
      6 * (B : ℂ) * Complex.I * (k : ℂ) ^ 2 * s ^ 3 - (B : ℂ) * Complex.I * (k : ℂ) ^ 2 * s -
      3 * (B : ℂ) * Complex.I * s)) * hs2c2C +
    (-(k : ℂ) ^ 3 * ((k : ℂ) * s - 1) * ((k : ℂ) * s +
      1) * (-8 * (A : ℂ) * c * (k : ℂ) ^ 2 * s ^ 4 + 4 * (A : ℂ) * c * (k : ℂ) ^ 2 * s ^ 2 +
      4 * (A : ℂ) * c * s ^ 2 - (A : ℂ) * c + 8 * (B : ℂ) * Complex.I * (k : ℂ) ^ 2 * s ^ 5 -
      8 * (B : ℂ) * Complex.I * (k : ℂ) ^ 2 * s ^ 3 + (B : ℂ) * Complex.I * (k : ℂ) ^ 2 * s -
      4 * (B : ℂ) * Complex.I * s ^ 3 + 3 * (B : ℂ) * Complex.I * s)) * hα +
    ((k : ℂ) * (-24 * (A : ℂ) * c * (k : ℂ) ^ 4 * s ^ 4 + 8 * (A : ℂ) * c * (k : ℂ) ^ 4 * s ^ 2 +
      20 * (A : ℂ) * c * (k : ℂ) ^ 2 * s ^ 2 - 4 * (A : ℂ) * c * (k : ℂ) ^ 2 - (A : ℂ) * c +
      24 * (B : ℂ) * Complex.I * (k : ℂ) ^ 4 * s ^ 5 -
      20 * (B : ℂ) * Complex.I * (k : ℂ) ^ 4 * s ^ 3 + (B : ℂ) * Complex.I * (k : ℂ) ^ 4 * s -
      20 * (B : ℂ) * Complex.I * (k : ℂ) ^ 2 * s ^ 3 + 14 * (B : ℂ) * Complex.I * (k : ℂ) ^ 2 * s
      + (B : ℂ) * Complex.I * s)) * hβ +
    (2 * (A : ℂ) * c * (k : ℂ) ^ 3 * s ^ 2 - (A : ℂ) * c * (k : ℂ) -
      2 * (B : ℂ) * Complex.I * (k : ℂ) ^ 3 * s ^ 3 + (B : ℂ) * Complex.I * (k : ℂ) ^ 3 * s +
      (B : ℂ) * Complex.I * (k : ℂ) * s) * hv

/-- Solution XVII yields an exact travelling-wave solution of the fifth-order KdV PDE (Eq. (1)). -/
theorem isFifthOrderKdVSol_solutionXVII {α β γ : ℂ} {A B k η v : ℝ}
    (hk : k ^ 2 < 1) (hp : IsSolXVIIParams α β γ A B k η v) :
    IsFifthOrderKdVSol α β γ (travellingWaveProfile (solutionXVII A B k) η v) :=
  isFifthOrderKdVSol_travellingWaveProfile (isTravellingWaveODESol_solutionXVII hk hp)

/-- Solution XVII is PT-invariant with PT-eigenvalue $-1$. -/
theorem isPTInvariant_solutionXVII (A B k : ℝ) : IsPTInvariant (-1) (solutionXVII A B k) := by
  have h1 := isPTInvariant_neg_one_of_odd_even
    (f := fun y ↦ k * A * TauCeti.Real.jacobiSn k y * TauCeti.Real.jacobiDn k y)
    (g := fun y ↦ k * B * TauCeti.Real.jacobiCn k y * TauCeti.Real.jacobiDn k y)
    (fun y ↦ by simp [TauCeti.Real.jacobiSn_neg, TauCeti.Real.jacobiDn_neg])
    (fun y ↦ by simp [TauCeti.Real.jacobiCn_neg, TauCeti.Real.jacobiDn_neg])
  intro y
  have hy := h1 y
  simp only [solutionXVII, ptConjugate_apply, map_add, map_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_mul, neg_one_mul] at hy ⊢
  linear_combination hy

/-! ### Solution XVIII: Hyperbolic PT-invariant limit with eigenvalue $-1$ (Eqs. (39)–(40)) -/

/-- Solution XVIII (Eq. (39)): $U(y) = A\,\mathrm{sech}(y)\tanh(y) + i B\,\mathrm{sech}^2(y)$. -/
@[expose] noncomputable def solutionXVIII (A B y : ℝ) : ℂ :=
  ((A * (Real.cosh y)⁻¹ * Real.tanh y : ℝ) : ℂ) +
    Complex.I * ((B * ((Real.cosh y)⁻¹) ^ 2 : ℝ) : ℂ)

@[simp]
lemma solutionXVIII_apply (A B y : ℝ) :
    solutionXVIII A B y =
  ((A * (Real.cosh y)⁻¹ * Real.tanh y : ℝ) : ℂ) +
    Complex.I * ((B * ((Real.cosh y)⁻¹) ^ 2 : ℝ) : ℂ) :=
  rfl

lemma solutionXVIII_eq_quadCombination (A B : ℝ) :
    solutionXVIII A B = quadCombination (Complex.I * (B : ℂ)) 0 (A : ℂ) 0
      Real.tanh (fun y ↦ (Real.cosh y)⁻¹) (fun y ↦ (Real.cosh y)⁻¹) := by
  ext y
  simp [solutionXVIII]
  ring

/-- Parameter constraints (Eq. (40)) for Solution XVIII with $B = \pm A$ ($B^2 = A^2$). -/
def IsSolXVIIIParams (α β γ : ℂ) (A B η v : ℝ) : Prop :=
  B ^ 2 = A ^ 2 ∧
    α * (A : ℂ) ^ 2 = 90 * γ * ((η : ℂ) ^ 4) ∧
    β * ((η : ℂ) ^ 2) = -5 * γ * ((η : ℂ) ^ 4) ∧
    (v : ℂ) = -4 * γ * ((η : ℂ) ^ 4)

lemma isSolXVIIIParams_iff (α β γ : ℂ) (A B η v : ℝ) :
    IsSolXVIIIParams α β γ A B η v ↔
      B ^ 2 = A ^ 2 ∧
        α * (A : ℂ) ^ 2 = 90 * γ * ((η : ℂ) ^ 4) ∧
        β * ((η : ℂ) ^ 2) = -5 * γ * ((η : ℂ) ^ 4) ∧
        (v : ℂ) = -4 * γ * ((η : ℂ) ^ 4) :=
  Iff.rfl

/-- Parameter duality between Solutions XVIII and XIII: only the sign of $\alpha A^2$ reverses. -/
theorem isSolXVIIIParams_iff_isSolXIIIParams (α β γ : ℂ) (A B η v : ℝ) :
    IsSolXVIIIParams α β γ A B η v ↔ IsSolXIIIParams (-α) β γ A B η v := by
  rw [isSolXVIIIParams_iff, isSolXIIIParams_iff]
  exact isParams_neg_alpha_iff

/-- Solution XVIII satisfies the travelling-wave ODE (Eq. (3)) for both $B = A$ and $B = -A$. -/
theorem isTravellingWaveODESol_solutionXVIII {α β γ : ℂ} {A B η v : ℝ}
    (hp : IsSolXVIIIParams α β γ A B η v) :
    IsTravellingWaveODESol α β γ η v (solutionXVIII A B) := by
  rw [solutionXVIII_eq_quadCombination]
  set h := isEllipticTriple_hyperbolic
  refine ⟨contDiff_quadCombination h (Complex.I * (B : ℂ)) 0 (A : ℂ) 0, fun y ↦ ?_⟩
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
    (-6 * (A : ℂ) * (B : ℂ) ^ 2 * α * c ^ 5 * t ^ 2 + (A : ℂ) * (B : ℂ) ^ 2 * α * c ^ 5 -
      2 * (B : ℂ) ^ 3 * Complex.I * α * c ^ 6 * t) * Complex.I_sq +
    (6 * (A : ℂ) * α * c ^ 5 * t ^ 2 - (A : ℂ) * α * c ^ 5 +
      2 * (B : ℂ) * Complex.I * α * c ^ 6 * t) * hB2C +
    (6 * (A : ℂ) ^ 3 * α * c ^ 3 * t ^ 2 - (A : ℂ) ^ 3 * α * c ^ 3 -
      2 * (A : ℂ) ^ 3 * α * c * t ^ 4 + (A : ℂ) ^ 3 * α * c * t ^ 2 +
      2 * (A : ℂ) ^ 2 * (B : ℂ) * Complex.I * α * c ^ 4 * t -
      6 * (A : ℂ) ^ 2 * (B : ℂ) * Complex.I * α * c ^ 2 * t ^ 3 +
      2 * (A : ℂ) ^ 2 * (B : ℂ) * Complex.I * α * c ^ 2 * t -
      540 * (A : ℂ) * c * (η : ℂ) ^ 4 * γ * t ^ 4 + 630 * (A : ℂ) * c * (η : ℂ) ^ 4 * γ * t ^ 2 -
      90 * (A : ℂ) * c * (η : ℂ) ^ 4 * γ - 24 * (B : ℂ) * Complex.I * β * (η : ℂ) ^ 2 * t ^ 3 +
      16 * (B : ℂ) * Complex.I * β * (η : ℂ) ^ 2 * t -
      180 * (B : ℂ) * Complex.I * c ^ 2 * (η : ℂ) ^ 4 * γ * t ^ 3 +
      180 * (B : ℂ) * Complex.I * c ^ 2 * (η : ℂ) ^ 4 * γ * t -
      120 * (B : ℂ) * Complex.I * (η : ℂ) ^ 4 * γ * t ^ 3 +
      88 * (B : ℂ) * Complex.I * (η : ℂ) ^ 4 * γ * t +
      2 * (B : ℂ) * Complex.I * t * (v : ℂ)) * hd2C +
    (c * (t - 1) * (t + 1) * (-6 * (A : ℂ) * c ^ 2 * t ^ 2 + (A : ℂ) * c ^ 2 + 2 * (A : ℂ) * t ^ 4
      - (A : ℂ) * t ^ 2 - 2 * (B : ℂ) * Complex.I * c ^ 3 * t +
      6 * (B : ℂ) * Complex.I * c * t ^ 3 - 2 * (B : ℂ) * Complex.I * c * t)) * hα +
    (-24 * (A : ℂ) * c * t ^ 4 + 28 * (A : ℂ) * c * t ^ 2 - 5 * (A : ℂ) * c +
      24 * (B : ℂ) * Complex.I * t ^ 5 - 40 * (B : ℂ) * Complex.I * t ^ 3 +
      16 * (B : ℂ) * Complex.I * t) * hβ +
    (2 * (A : ℂ) * c * t ^ 2 - (A : ℂ) * c - 2 * (B : ℂ) * Complex.I * t ^ 3 +
      2 * (B : ℂ) * Complex.I * t) * hv

/-- Solution XVIII yields an exact travelling-wave solution of the fifth-order KdV PDE (Eq. (1)). -/
theorem isFifthOrderKdVSol_solutionXVIII {α β γ : ℂ} {A B η v : ℝ}
    (hp : IsSolXVIIIParams α β γ A B η v) :
    IsFifthOrderKdVSol α β γ (travellingWaveProfile (solutionXVIII A B) η v) :=
  isFifthOrderKdVSol_travellingWaveProfile (isTravellingWaveODESol_solutionXVIII hp)

/-- Solution XVIII is PT-invariant with PT-eigenvalue $-1$. -/
theorem isPTInvariant_solutionXVIII (A B : ℝ) : IsPTInvariant (-1) (solutionXVIII A B) :=
  isPTInvariant_neg_one_of_odd_even
    (fun y ↦ by simp [Real.cosh_neg, Real.tanh_neg])
    (fun y ↦ by simp [Real.cosh_neg])

/-- Pointwise hyperbolic limit ($k \to 1^-$) of Solution XIV equals Solution XVIII. -/
theorem tendsto_solutionXIV_nhdsLT_one (A B y : ℝ) :
    Tendsto (fun k ↦ solutionXIV A B k y) (𝓝[<] 1) (𝓝 (solutionXVIII A B y)) := by
  have hk : Tendsto (fun k : ℝ ↦ A * k ^ 2) (𝓝[<] 1) (𝓝 (A * 1 ^ 2)) :=
    (tendsto_const_nhds.mul (tendsto_id.pow 2)).mono_left nhdsWithin_le_nhds
  have h1 := (hk.mul (TauCeti.Real.tendsto_jacobiCn_nhdsLT_one y)).mul
    (TauCeti.Real.tendsto_jacobiSn_nhdsLT_one y)
  have h2 := ((TauCeti.Real.tendsto_jacobiDn_nhdsLT_one y).pow 2).const_mul B
  have hc1 := Complex.continuous_ofReal.continuousAt.tendsto.comp h1
  have hc2 := (Complex.continuous_ofReal.continuousAt.tendsto.comp h2).const_mul Complex.I
  have hadd := hc1.add hc2
  have hlim :
      ((A * 1 ^ 2 * (1 / Real.cosh y) * Real.tanh y : ℝ) : ℂ) +
          Complex.I * ((B * (1 / Real.cosh y) ^ 2 : ℝ) : ℂ) =
        solutionXVIII A B y := by
    simp only [solutionXVIII]
    push_cast
    ring
  rw [hlim] at hadd
  exact hadd

/-- Pointwise hyperbolic limit ($k \to 1^-$) of Solution XV equals Solution XVIII. -/
theorem tendsto_solutionXV_nhdsLT_one (A B y : ℝ) :
    Tendsto (fun k ↦ solutionXV A B k y) (𝓝[<] 1) (𝓝 (solutionXVIII A B y)) := by
  have hk : Tendsto (fun k : ℝ ↦ A * k) (𝓝[<] 1) (𝓝 (A * 1)) :=
    (tendsto_const_nhds.mul tendsto_id).mono_left nhdsWithin_le_nhds
  have h1 := (hk.mul (TauCeti.Real.tendsto_jacobiSn_nhdsLT_one y)).mul
    (TauCeti.Real.tendsto_jacobiDn_nhdsLT_one y)
  have h2 := ((TauCeti.Real.tendsto_jacobiDn_nhdsLT_one y).pow 2).const_mul B
  have hc1 := Complex.continuous_ofReal.continuousAt.tendsto.comp h1
  have hc2 := (Complex.continuous_ofReal.continuousAt.tendsto.comp h2).const_mul Complex.I
  have hadd := hc1.add hc2
  have hlim :
      ((A * 1 * Real.tanh y * (1 / Real.cosh y) : ℝ) : ℂ) +
          Complex.I * ((B * (1 / Real.cosh y) ^ 2 : ℝ) : ℂ) =
        solutionXVIII A B y := by
    simp only [solutionXVIII]
    push_cast
    ring
  rw [hlim] at hadd
  exact hadd

/-- Pointwise hyperbolic limit ($k \to 1^-$) of Solution XVI equals Solution XVIII. -/
theorem tendsto_solutionXVI_nhdsLT_one (A B y : ℝ) :
    Tendsto (fun k ↦ solutionXVI A B k y) (𝓝[<] 1) (𝓝 (solutionXVIII A B y)) := by
  have hkA : Tendsto (fun k : ℝ ↦ A * k ^ 2) (𝓝[<] 1) (𝓝 (A * 1 ^ 2)) :=
    (tendsto_const_nhds.mul (tendsto_id.pow 2)).mono_left nhdsWithin_le_nhds
  have hkB : Tendsto (fun k : ℝ ↦ B * k) (𝓝[<] 1) (𝓝 (B * 1)) :=
    (tendsto_const_nhds.mul tendsto_id).mono_left nhdsWithin_le_nhds
  have h1 := (hkA.mul (TauCeti.Real.tendsto_jacobiSn_nhdsLT_one y)).mul
    (TauCeti.Real.tendsto_jacobiCn_nhdsLT_one y)
  have h2 := (hkB.mul (TauCeti.Real.tendsto_jacobiCn_nhdsLT_one y)).mul
    (TauCeti.Real.tendsto_jacobiDn_nhdsLT_one y)
  have hc1 := Complex.continuous_ofReal.continuousAt.tendsto.comp h1
  have hc2 := (Complex.continuous_ofReal.continuousAt.tendsto.comp h2).const_mul Complex.I
  have hadd := hc1.add hc2
  have hlim :
      ((A * 1 ^ 2 * Real.tanh y * (1 / Real.cosh y) : ℝ) : ℂ) +
          Complex.I * ((B * 1 * (1 / Real.cosh y) * (1 / Real.cosh y) : ℝ) : ℂ) =
        solutionXVIII A B y := by
    simp only [solutionXVIII]
    push_cast
    ring
  rw [hlim] at hadd
  exact hadd

/-- Pointwise hyperbolic limit ($k \to 1^-$) of Solution XVII equals Solution XVIII. -/
theorem tendsto_solutionXVII_nhdsLT_one (A B y : ℝ) :
    Tendsto (fun k ↦ solutionXVII A B k y) (𝓝[<] 1) (𝓝 (solutionXVIII A B y)) := by
  have hk : Tendsto (fun k : ℝ ↦ (k : ℂ)) (𝓝[<] 1) (𝓝 (1 : ℂ)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_id).mono_left nhdsWithin_le_nhds
  have h1 := ((TauCeti.Real.tendsto_jacobiSn_nhdsLT_one y).mul
    (TauCeti.Real.tendsto_jacobiDn_nhdsLT_one y)).const_mul A
  have h2 := ((TauCeti.Real.tendsto_jacobiCn_nhdsLT_one y).mul
    (TauCeti.Real.tendsto_jacobiDn_nhdsLT_one y)).const_mul B
  have hc1 := Complex.continuous_ofReal.continuousAt.tendsto.comp h1
  have hc2 := (Complex.continuous_ofReal.continuousAt.tendsto.comp h2).const_mul Complex.I
  have hprod := hk.mul (hc1.add hc2)
  have hlim :
      (1 : ℂ) * (((A * (Real.tanh y * (1 / Real.cosh y)) : ℝ) : ℂ) +
          Complex.I * ((B * (1 / Real.cosh y * (1 / Real.cosh y)) : ℝ) : ℂ)) =
        solutionXVIII A B y := by
    simp only [solutionXVIII]
    push_cast
    ring
  rw [hlim] at hprod
  simpa [solutionXVII, mul_assoc] using hprod

end Papers.arxiv_2512_12173
