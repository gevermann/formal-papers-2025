module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton A. Gerasimov, Dmitry R. Lebedev,
   and Sergey V. Oblezin, "Global $GL_2$ Hecke-Baxter operator", arXiv:2507.09979 (v2),
   https://arxiv.org/abs/2507.09979. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Int.GCD
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable

/-!
# $GL_2$-Automorphic Forms and $GL_2$-Eisenstein Functions

Formalization of Section 3 (`$GL_2$-automorphic forms`) of Anton A. Gerasimov, Dmitry R. Lebedev,
and Sergey V. Oblezin, *Global $GL_2$ Hecke-Baxter operator* (`arXiv:2507.09979v2`), covering the
spherical principal series representation $(\pi_\gamma, \mathcal{V}_\gamma)$, the unique
$O_2$-invariant spherical vector $\phi_{O_2}$, the $GL_2(\mathbb{Z})$-invariant distribution
$\phi^\vee_{GL_2(\mathbb{Z})}$, the $GL_2$-Eisenstein series $\Phi_\gamma(g)$ with absolute
convergence for $\mathrm{Im}(\gamma_1 - \gamma_2) > 1$, and its upper-half-plane reduction
$\Phi_\gamma(\tau, t)$.

## Main declarations

- **Principal series representation (eq. (3.8)–(3.12))**: `HeckeBaxter.gl2Mobius`,
  `HeckeBaxter.gl2Mobius_one`, `HeckeBaxter.gl2Mobius_mul`,
  `HeckeBaxter.principalSeriesAction`, `HeckeBaxter.principalSeriesAction_one`,
  `HeckeBaxter.principalSeriesAction_mul`, `HeckeBaxter.borelChar`,
  `HeckeBaxter.IsInPrincipalSeries`, `HeckeBaxter.unipotentGL2R`,
  `HeckeBaxter.isInPrincipalSeries_unipotent_mul`.
- **Spherical vector and uniqueness (Lemma 3.1, Part 1)**: `HeckeBaxter.sphericalVector`,
  `HeckeBaxter.sphericalInduced`, `HeckeBaxter.one_add_sq_gl2Mobius_orthogonal`,
  `HeckeBaxter.principalSeriesAction_orthogonal_sphericalVector`,
  `HeckeBaxter.eq_const_mul_sphericalVector_of_orthogonal_invariant`,
  `HeckeBaxter.isInPrincipalSeries_sphericalInduced`,
  `HeckeBaxter.sphericalInduced_mul_orthogonal`, `HeckeBaxter.sphericalInduced_unipotent`,
  `HeckeBaxter.sphericalInduced_unipotent_mul`,
  `HeckeBaxter.eq_const_mul_sphericalInduced_of_orthogonal_invariant`.
- **$GL_2(\mathbb{Z})$ generators and invariant distribution (Lemma 3.1, Part 2 &
  Corollary 3.1)**: `HeckeBaxter.gl2ZGenT`, `HeckeBaxter.gl2ZGenS`, `HeckeBaxter.gl2ZGenR`,
  `HeckeBaxter.principalSeriesAction_gl2ZGenT`, `HeckeBaxter.principalSeriesAction_gl2ZGenR`,
  `HeckeBaxter.principalSeriesAction_gl2ZGenS`, `HeckeBaxter.gl2ZDistTerm`,
  `HeckeBaxter.gl2ZDistTerm_sphericalInduced`, `HeckeBaxter.gl2ZDistTerm_neg_sphericalInduced`,
  `HeckeBaxter.gl2ZDistTerm_principalSeriesAction_sphericalVector`,
  `HeckeBaxter.tendsto_cusp_principalSeriesAction_sphericalVector`.
- **$GL_2$-Eisenstein function (Proposition 3.1)**: `HeckeBaxter.IsPrimitiveRep`,
  `HeckeBaxter.gl2EisensteinTerm`, `HeckeBaxter.gl2Eisenstein`,
  `HeckeBaxter.summable_gl2EisensteinTerm`, `HeckeBaxter.primitiveRowRep`,
  `HeckeBaxter.sphericalInduced_gl2Z_mul_eq_gl2EisensteinTerm`,
  `HeckeBaxter.gl2Eisenstein_eq_tsum_sphericalInduced`,
  `HeckeBaxter.gl2Eisenstein_mul_orthogonal`, `HeckeBaxter.gl2Eisenstein_gl2Z_mul`,
  `HeckeBaxter.gl2Eisenstein_gl2ZGenT_mul`, `HeckeBaxter.gl2Eisenstein_gl2ZGenS_mul`,
  `HeckeBaxter.gl2Eisenstein_gl2ZGenR_mul`, `HeckeBaxter.gl2Eisenstein_pos_of_imag`,
  `HeckeBaxter.gl2Eisenstein_ne_zero_of_imag`.
- **Upper-half-plane reduction (eq. (3.36)–(3.38) & Proposition 3.2)**:
  `HeckeBaxter.upperHalfPlaneRep`, `HeckeBaxter.gl2Eisenstein_upperHalfPlaneRep`,
  `HeckeBaxter.gl2MobiusC`, `HeckeBaxter.im_gl2MobiusC`, `HeckeBaxter.abs_im_gl2MobiusC`,
  `HeckeBaxter.primitiveColRep`, `HeckeBaxter.primitiveColRep_det`,
  `HeckeBaxter.gl2Eisenstein_upperHalfPlaneRep_eq_im`,
  `HeckeBaxter.gl2Eisenstein_upperHalfPlaneRep_eq_im_of_det_one`,
  `HeckeBaxter.swapCuspColRep`, `HeckeBaxter.literal_prop32_swap_cusp_ne`.

## Source correspondence (`HBGL2Qv2.tex`, lines 971–1497)

- Section 3, eq. (3.7)–(3.12): `borelChar`, `IsInPrincipalSeries`, `unipotentGL2R`, `gl2Mobius`,
  `principalSeriesAction`, `isInPrincipalSeries_unipotent_mul`.
- Lemma 3.1 (`\label{SphVect1}`–`\label{Tr123}`): `sphericalVector`, `sphericalInduced`,
  `one_add_sq_gl2Mobius_orthogonal`, `principalSeriesAction_orthogonal_sphericalVector`,
  `eq_const_mul_sphericalVector_of_orthogonal_invariant`,
  `eq_const_mul_sphericalInduced_of_orthogonal_invariant`, `gl2ZGenT`, `gl2ZGenS`, `gl2ZGenR`,
  `principalSeriesAction_gl2ZGenT`, `principalSeriesAction_gl2ZGenR`,
  `principalSeriesAction_gl2ZGenS`.
- Corollary 3.1 (`\label{Dec45}`) & Proposition 3.1 (`\label{Eisen}`): `IsPrimitiveRep`,
  `gl2ZDistTerm`, `gl2ZDistTerm_sphericalInduced`, `gl2EisensteinTerm`, `gl2Eisenstein`,
  `summable_gl2EisensteinTerm`, `gl2Eisenstein_eq_tsum_sphericalInduced`,
  `gl2Eisenstein_mul_orthogonal`, `gl2Eisenstein_gl2Z_mul`, `gl2Eisenstein_pos_of_imag`.
- Eq. (3.36)–(3.38) & Proposition 3.2 (`\label{EisenInv}`): `upperHalfPlaneRep`,
  `gl2Eisenstein_upperHalfPlaneRep`, `gl2MobiusC`, `im_gl2MobiusC`, `abs_im_gl2MobiusC`,
  `primitiveColRep_det`, `gl2Eisenstein_upperHalfPlaneRep_eq_im`,
  `gl2Eisenstein_upperHalfPlaneRep_eq_im_of_det_one`, `swapCuspColRep`,
  `literal_prop32_swap_cusp_ne`.
-/

@[expose] public section

namespace Papers.arxiv_2507_09979
namespace HeckeBaxter

/-! ### Auxiliary algebra and orthogonal-group identities -/

private lemma ofReal_sq_cpow_div_two (x : ℝ) (s : ℂ) :
    ((x ^ 2 : ℝ) : ℂ) ^ (s / 2) = ((|x| : ℝ) : ℂ) ^ s := by
  by_cases hx : x = 0
  · by_cases hs : s = 0 <;> simp [hx, hs]
  · have hpos : (0 : ℝ) < |x| := abs_pos.mpr hx
    have hx_ne : ((|x| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    have hsq : x ^ 2 = |x| * |x| := by rw [← sq, sq_abs]
    rw [hsq, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hpos.le hpos.le,
      ← Complex.cpow_add _ _ hx_ne, add_halves]

private lemma ofReal_sq_cpow_div_two_of_nonneg {x : ℝ} (hx : 0 ≤ x) (s : ℂ) :
    ((x ^ 2 : ℝ) : ℂ) ^ (s / 2) = (x : ℂ) ^ s := by
  rw [ofReal_sq_cpow_div_two, abs_of_nonneg hx]

private lemma gl2Z_det_abs_eq_one (γ : GL (Fin 2) ℤ) :
    |(γ : Matrix (Fin 2) (Fin 2) ℤ).det| = 1 := by
  rcases Int.units_eq_one_or γ.det with h | h <;>
    simpa [Matrix.GeneralLinearGroup.val_det_apply] using
      congrArg (fun u : ℤˣ ↦ |(u : ℤ)|) h

private lemma gl2Z_cast_det_abs_eq_one (γ : GL (Fin 2) ℤ) :
    |((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ).det| = 1 := by
  have hmap : ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ).det = (((γ : Matrix (Fin 2) (Fin 2) ℤ).det : ℤ) : ℝ) := by
    change ((Int.castRingHom ℝ).mapMatrix (γ : Matrix (Fin 2) (Fin 2) ℤ)).det = _
    rw [← RingHom.map_det]
    rfl
  rw [hmap, ← Int.cast_abs, gl2Z_det_abs_eq_one, Int.cast_one]

private lemma orthogonal_det_abs_eq_one {k : Matrix (Fin 2) (Fin 2) ℝ}
    (hk : k ∈ Matrix.orthogonalGroup (Fin 2) ℝ) : |k.det| = 1 := by
  have hmul : k * k.transpose = 1 := by rw [Matrix.mem_orthogonalGroup_iff] at hk; exact hk
  have hdet : k.det ^ 2 = 1 := by
    calc
      k.det ^ 2 = k.det * k.det := sq k.det
      _ = k.det * k.transpose.det := by rw [Matrix.det_transpose]
      _ = (k * k.transpose).det := (Matrix.det_mul k k.transpose).symm
      _ = 1 := by rw [hmul, Matrix.det_one]
  rcases sq_eq_one_iff.mp hdet with h | h <;> simp [h]

private lemma orthogonal_entries {k : Matrix (Fin 2) (Fin 2) ℝ}
    (hk : k ∈ Matrix.orthogonalGroup (Fin 2) ℝ) :
    k 0 0 ^ 2 + k 0 1 ^ 2 = 1 ∧
      k 1 0 ^ 2 + k 1 1 ^ 2 = 1 ∧
      k 0 0 * k 1 0 + k 0 1 * k 1 1 = 0 := by
  have h1 : k * k.transpose = 1 := by rw [Matrix.mem_orthogonalGroup_iff] at hk; exact hk
  have e00 : (k * k.transpose) 0 0 = 1 := by rw [h1]; rfl
  have e11 : (k * k.transpose) 1 1 = 1 := by rw [h1]; rfl
  have e01 : (k * k.transpose) 0 1 = 0 := by rw [h1]; rfl
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] at e00 e11 e01
  refine ⟨?_, ?_, ?_⟩ <;> linarith

private lemma sq_add_sq_orthogonal_row {k : Matrix (Fin 2) (Fin 2) ℝ}
    (hk : k ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (a b : ℝ) :
    (a * k 0 0 + b * k 1 0) ^ 2 + (a * k 0 1 + b * k 1 1) ^ 2 = a ^ 2 + b ^ 2 := by
  obtain ⟨h00, h11, h01⟩ := orthogonal_entries hk
  calc
    (a * k 0 0 + b * k 1 0) ^ 2 + (a * k 0 1 + b * k 1 1) ^ 2
      = a ^ 2 * (k 0 0 ^ 2 + k 0 1 ^ 2) + 2 * a * b * (k 0 0 * k 1 0 + k 0 1 * k 1 1) +
          b ^ 2 * (k 1 0 ^ 2 + k 1 1 ^ 2) := by ring
    _ = a ^ 2 * 1 + 2 * a * b * 0 + b ^ 2 * 1 := by rw [h00, h01, h11]
    _ = a ^ 2 + b ^ 2 := by ring

private noncomputable def rotMatrix (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt (a ^ 2 + b ^ 2))⁻¹ • Matrix.of ![![a, b], ![-b, a]]

private lemma rotMatrix_mem_orthogonalGroup {a b : ℝ} (hab : 0 < a ^ 2 + b ^ 2) :
    rotMatrix a b ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  have hr : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hab.le
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [rotMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.one_apply_eq, Fin.sum_univ_two, Fin.isValue]
  · calc
      ((Real.sqrt (a ^ 2 + b ^ 2))⁻¹ * a) * ((Real.sqrt (a ^ 2 + b ^ 2))⁻¹ * a) +
          ((Real.sqrt (a ^ 2 + b ^ 2))⁻¹ * b) * ((Real.sqrt (a ^ 2 + b ^ 2))⁻¹ * b)
        = (a ^ 2 + b ^ 2) / Real.sqrt (a ^ 2 + b ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hr, div_self hab.ne']
  · simp [Matrix.one_apply_ne]; ring
  · simp [Matrix.one_apply_ne]; ring
  · calc
      ((Real.sqrt (a ^ 2 + b ^ 2))⁻¹ * -b) * ((Real.sqrt (a ^ 2 + b ^ 2))⁻¹ * -b) +
          ((Real.sqrt (a ^ 2 + b ^ 2))⁻¹ * a) * ((Real.sqrt (a ^ 2 + b ^ 2))⁻¹ * a)
        = (a ^ 2 + b ^ 2) / Real.sqrt (a ^ 2 + b ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hr, div_self hab.ne']

private noncomputable def orthogonalGL2R (k : Matrix (Fin 2) (Fin 2) ℝ)
    (hk : k ∈ Matrix.orthogonalGroup (Fin 2) ℝ) : GL (Fin 2) ℝ :=
  ⟨k, k.transpose,
    by rw [Matrix.mem_orthogonalGroup_iff] at hk; exact hk,
    by rw [Matrix.mem_orthogonalGroup_iff'] at hk; exact hk⟩

/-! ### 1. Principal series action on `ℝ` and on `GL₂(ℝ)` (eq. (3.8)–(3.12)) -/

/-- Right fractional linear (Möbius) action of `2 × 2` real matrices on `ℝ`, given by
`gl2Mobius g x = (g 0 1 + x * g 1 1) / (g 0 0 + x * g 1 0)`. -/
noncomputable def gl2Mobius (g : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) : ℝ :=
  (g 0 1 + x * g 1 1) / (g 0 0 + x * g 1 0)

/-- Unfolding lemma for `gl2Mobius`. -/
theorem gl2Mobius_def (g : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) :
    gl2Mobius g x = (g 0 1 + x * g 1 1) / (g 0 0 + x * g 1 0) := rfl

/-- The identity matrix acts trivially under `gl2Mobius`. -/
@[simp] theorem gl2Mobius_one (x : ℝ) : gl2Mobius 1 x = x := by simp [gl2Mobius]

private lemma gl2Mobius_mul_denom (g₁ g₂ : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ)
    (h₁ : g₁ 0 0 + x * g₁ 1 0 ≠ 0) :
    (g₁ * g₂) 0 0 + x * (g₁ * g₂) 1 0 =
      (g₁ 0 0 + x * g₁ 1 0) * (g₂ 0 0 + gl2Mobius g₁ x * g₂ 1 0) := by
  simp only [gl2Mobius, Matrix.mul_apply, Fin.sum_univ_two]; field_simp [h₁]; ring

private lemma gl2Mobius_mul_num (g₁ g₂ : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ)
    (h₁ : g₁ 0 0 + x * g₁ 1 0 ≠ 0) :
    (g₁ * g₂) 0 1 + x * (g₁ * g₂) 1 1 =
      (g₁ 0 0 + x * g₁ 1 0) * (g₂ 0 1 + gl2Mobius g₁ x * g₂ 1 1) := by
  simp only [gl2Mobius, Matrix.mul_apply, Fin.sum_univ_two]; field_simp [h₁]; ring

/-- Associativity of the right Möbius action `gl2Mobius` when both denominators are nonzero. -/
theorem gl2Mobius_mul (g₁ g₂ : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ)
    (h₁ : g₁ 0 0 + x * g₁ 1 0 ≠ 0) (h₂ : g₂ 0 0 + gl2Mobius g₁ x * g₂ 1 0 ≠ 0) :
    gl2Mobius (g₁ * g₂) x = gl2Mobius g₂ (gl2Mobius g₁ x) := by
  have h₁₂ : (g₁ * g₂) 0 0 + x * (g₁ * g₂) 1 0 ≠ 0 := by
    rw [gl2Mobius_mul_denom g₁ g₂ x h₁]; exact mul_ne_zero h₁ h₂
  rw [gl2Mobius_def, gl2Mobius_def, div_eq_div_iff h₁₂ h₂,
    gl2Mobius_mul_num g₁ g₂ x h₁, gl2Mobius_mul_denom g₁ g₂ x h₁]
  ring

/-- Principal series action `π_γ(g)` on functions `f : ℝ → ℂ` for spectral parameters
`γ₁, γ₂ : ℂ`. -/
noncomputable def principalSeriesAction (γ₁ γ₂ : ℂ) (g : Matrix (Fin 2) (Fin 2) ℝ)
    (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((|g.det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
    ((|g 0 0 + x * g 1 0| : ℝ) : ℂ) ^ (Complex.I * (γ₁ - γ₂) - 1) * f (gl2Mobius g x)

/-- Unfolding lemma for `principalSeriesAction`. -/
theorem principalSeriesAction_def (γ₁ γ₂ : ℂ) (g : Matrix (Fin 2) (Fin 2) ℝ)
    (f : ℝ → ℂ) (x : ℝ) :
    principalSeriesAction γ₁ γ₂ g f x =
      ((|g.det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
        ((|g 0 0 + x * g 1 0| : ℝ) : ℂ) ^ (Complex.I * (γ₁ - γ₂) - 1) *
        f (gl2Mobius g x) := rfl

/-- The identity matrix acts trivially under `principalSeriesAction`. -/
@[simp] theorem principalSeriesAction_one (γ₁ γ₂ : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    principalSeriesAction γ₁ γ₂ 1 f x = f x := by simp [principalSeriesAction]

/-- Multiplicativity of the principal series action `principalSeriesAction` when both
Möbius denominators are nonzero and both matrices are invertible. -/
theorem principalSeriesAction_mul (γ₁ γ₂ : ℂ) (g₁ g₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (f : ℝ → ℂ) (x : ℝ)
    (hg₁ : g₁.det ≠ 0) (hg₂ : g₂.det ≠ 0)
    (h₁ : g₁ 0 0 + x * g₁ 1 0 ≠ 0)
    (h₂ : g₂ 0 0 + gl2Mobius g₁ x * g₂ 1 0 ≠ 0) :
    principalSeriesAction γ₁ γ₂ (g₁ * g₂) f x =
      principalSeriesAction γ₁ γ₂ g₁ (principalSeriesAction γ₁ γ₂ g₂ f) x := by
  have hd₁ : (0 : ℝ) < |g₁.det| := abs_pos.mpr hg₁
  have hd₂ : (0 : ℝ) < |g₂.det| := abs_pos.mpr hg₂
  simp only [principalSeriesAction]
  rw [Matrix.det_mul, abs_mul, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hd₁.le hd₂.le,
    gl2Mobius_mul_denom g₁ g₂ x h₁, abs_mul, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (abs_nonneg _) (abs_nonneg _),
    gl2Mobius_mul g₁ g₂ x h₁ h₂]
  ring

/-- Spherical Borel character `χ_γ^B(b)` on lower triangular matrices `b ∈ B ⊂ GL₂(ℝ)`. -/
noncomputable def borelChar (γ₁ γ₂ : ℂ) (b : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  ((|b 0 0| : ℝ) : ℂ) ^ (Complex.I * γ₁ - 1 / 2) *
    ((|b 1 1| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2)

/-- Unfolding lemma for `borelChar`. -/
theorem borelChar_def (γ₁ γ₂ : ℂ) (b : Matrix (Fin 2) (Fin 2) ℝ) :
    borelChar γ₁ γ₂ b =
      ((|b 0 0| : ℝ) : ℂ) ^ (Complex.I * γ₁ - 1 / 2) *
        ((|b 1 1| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) := rfl

/-- Evaluation of `borelChar` at the identity matrix. -/
@[simp] theorem borelChar_one (γ₁ γ₂ : ℂ) : borelChar γ₁ γ₂ 1 = 1 := by simp [borelChar]

/-- Membership predicate for the induced principal series representation
`V_γ = Ind_B^{GL₂(ℝ)} χ_γ^B` on `GL₂(ℝ)`. -/
def IsInPrincipalSeries (γ₁ γ₂ : ℂ) (F : GL (Fin 2) ℝ → ℂ) : Prop :=
  ∀ (b : GL (Fin 2) ℝ), (b : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 →
    ∀ g : GL (Fin 2) ℝ, F (b * g) = borelChar γ₁ γ₂ b * F g

/-- Characterization lemma for `IsInPrincipalSeries`. -/
theorem isInPrincipalSeries_iff (γ₁ γ₂ : ℂ) (F : GL (Fin 2) ℝ → ℂ) :
    IsInPrincipalSeries γ₁ γ₂ F ↔
      ∀ (b : GL (Fin 2) ℝ), (b : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 →
        ∀ g : GL (Fin 2) ℝ, F (b * g) = borelChar γ₁ γ₂ b * F g := Iff.rfl

/-- Upper unipotent matrix `n_x = [[1, x], [0, 1]]` in `GL (Fin 2) ℝ`. -/
noncomputable def unipotentGL2R (x : ℝ) : GL (Fin 2) ℝ where
  val := Matrix.of ![![1, x], ![0, 1]]
  inv := Matrix.of ![![1, -x], ![0, 1]]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Matrix entries of `unipotentGL2R x`. -/
@[simp] theorem unipotentGL2R_coe (x : ℝ) :
    (unipotentGL2R x : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![1, x], ![0, 1]] := rfl

/-- `unipotentGL2R 0` is the identity in `GL (Fin 2) ℝ`. -/
@[simp] theorem unipotentGL2R_zero : unipotentGL2R 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Multiplicativity of `unipotentGL2R` under addition. -/
theorem unipotentGL2R_add (x y : ℝ) :
    unipotentGL2R (x + y) = unipotentGL2R x * unipotentGL2R y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- Inverse of `unipotentGL2R x`. -/
@[simp] theorem unipotentGL2R_inv (x : ℝ) : (unipotentGL2R x)⁻¹ = unipotentGL2R (-x) := by
  rw [inv_eq_iff_mul_eq_one, ← unipotentGL2R_add, add_neg_cancel, unipotentGL2R_zero]

/-- Restricting a function `F ∈ Ind_B^{GL₂(ℝ)} χ_γ^B` to the opposite unipotent subgroup
`x ↦ F (unipotentGL2R x)` intertwines right translation by `g` with `principalSeriesAction`. -/
theorem isInPrincipalSeries_unipotent_mul (γ₁ γ₂ : ℂ) {F : GL (Fin 2) ℝ → ℂ}
    (hF : IsInPrincipalSeries γ₁ γ₂ F) (x : ℝ) (g : GL (Fin 2) ℝ)
    (hx : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 +
      x * (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ≠ 0) :
    F (unipotentGL2R x * g) =
      principalSeriesAction γ₁ γ₂ g (fun y ↦ F (unipotentGL2R y)) x := by
  set y : ℝ := gl2Mobius (g : Matrix (Fin 2) (Fin 2) ℝ) x
  set b : GL (Fin 2) ℝ := unipotentGL2R x * g * (unipotentGL2R y)⁻¹
  have hb_eq : (b : Matrix (Fin 2) (Fin 2) ℝ) =
      (unipotentGL2R x : Matrix (Fin 2) (Fin 2) ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ) *
        (unipotentGL2R (-y) : Matrix (Fin 2) (Fin 2) ℝ) := by simp [b]
  have hx' : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 +
      (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * x ≠ 0 := by simpa [mul_comm] using hx
  have hb01 : (b : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by
    rw [hb_eq]
    simp only [unipotentGL2R_coe, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.sum_univ_two, Fin.isValue, y, gl2Mobius]
    field_simp [hx]; ring
  have hb00 : (b : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
      (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 + x * (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 := by
    rw [hb_eq]
    simp only [unipotentGL2R_coe, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.sum_univ_two, Fin.isValue]; ring
  have hb11 : (b : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
      (g : Matrix (Fin 2) (Fin 2) ℝ).det /
        ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 + x * (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0) := by
    rw [hb_eq]
    simp only [unipotentGL2R_coe, Matrix.det_fin_two, Matrix.mul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Fin.isValue, y, gl2Mobius]
    field_simp [hx']; ring
  have hmul : unipotentGL2R x * g = b * unipotentGL2R y :=
    (inv_mul_cancel_right (unipotentGL2R x * g) (unipotentGL2R y)).symm
  rw [hmul, hF b hb01 (unipotentGL2R y)]
  simp only [principalSeriesAction, borelChar, hb00, hb11, y]
  set u : ℝ := |(g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 + x * (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0|
  have hu_pos : 0 < u := abs_pos.mpr hx
  have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
  rw [abs_div, Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg (abs_nonneg _) hu_pos.le]
  have hpow : (u : ℂ) ^ (Complex.I * γ₁ - 1 / 2) *
      ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) /
        (u : ℂ) ^ (Complex.I * γ₂ + 1 / 2) =
      ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
        (u : ℂ) ^ (Complex.I * (γ₁ - γ₂) - 1) := by
    calc _ = ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
            ((u : ℂ) ^ (Complex.I * γ₁ - 1 / 2) / (u : ℂ) ^ (Complex.I * γ₂ + 1 / 2)) := by ring
      _ = ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
            (u : ℂ) ^ ((Complex.I * γ₁ - 1 / 2) - (Complex.I * γ₂ + 1 / 2)) := by
          rw [← Complex.cpow_sub _ _ hu_ne]
      _ = _ := by congr 2; ring
  simpa [mul_assoc, mul_div_assoc] using congrArg (· * F (unipotentGL2R y)) hpow

/-! ### 2. Spherical vector `φ_{O_2}` and its uniqueness (Lemma 3.1, Part 1) -/

/-- The `O₂`-invariant spherical vector `φ_{O₂}(x) = (1 + x^2)^{(i(γ₁ - γ₂) - 1)/2}` in the
`ℝ`-realization of the spherical principal series representation. -/
noncomputable def sphericalVector (γ₁ γ₂ : ℂ) (x : ℝ) : ℂ :=
  ((1 + x ^ 2 : ℝ) : ℂ) ^ ((Complex.I * (γ₁ - γ₂) - 1) / 2)

/-- Unfolding lemma for `sphericalVector`. -/
theorem sphericalVector_def (γ₁ γ₂ : ℂ) (x : ℝ) :
    sphericalVector γ₁ γ₂ x = ((1 + x ^ 2 : ℝ) : ℂ) ^ ((Complex.I * (γ₁ - γ₂) - 1) / 2) := rfl

/-- Value of `sphericalVector` at `0`. -/
@[simp] theorem sphericalVector_zero (γ₁ γ₂ : ℂ) : sphericalVector γ₁ γ₂ 0 = 1 := by
  simp [sphericalVector]

/-- The `O₂`-invariant spherical vector realized as a function on `GL (Fin 2) ℝ` in the induced
model `Ind_B^{GL₂(ℝ)} χ_γ^B`. -/
noncomputable def sphericalInduced (γ₁ γ₂ : ℂ) (g : GL (Fin 2) ℝ) : ℂ :=
  ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
    ((((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0) ^ 2 +
      ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) ^ 2 : ℝ) : ℂ) ^ ((Complex.I * (γ₁ - γ₂) - 1) / 2)

/-- Unfolding lemma for `sphericalInduced`. -/
theorem sphericalInduced_def (γ₁ γ₂ : ℂ) (g : GL (Fin 2) ℝ) :
    sphericalInduced γ₁ γ₂ g =
      ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
        ((((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0) ^ 2 +
          ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) ^ 2 : ℝ) : ℂ) ^
            ((Complex.I * (γ₁ - γ₂) - 1) / 2) := rfl

/-- Normalization of `sphericalInduced` at the identity matrix. -/
@[simp] theorem sphericalInduced_one (γ₁ γ₂ : ℂ) : sphericalInduced γ₁ γ₂ 1 = 1 := by
  simp [sphericalInduced]

/-- Transformation identity for `1 + (k · x)^2` under `k ∈ O₂(ℝ)` (eq. (3.18)). -/
theorem one_add_sq_gl2Mobius_orthogonal {k : Matrix (Fin 2) (Fin 2) ℝ}
    (hk : k ∈ Matrix.orthogonalGroup (Fin 2) ℝ) {x : ℝ}
    (hx : k 0 0 + x * k 1 0 ≠ 0) :
    1 + (gl2Mobius k x) ^ 2 = (1 + x ^ 2) / (k 0 0 + x * k 1 0) ^ 2 := by
  obtain ⟨h00, h11, h01⟩ := orthogonal_entries hk
  rw [gl2Mobius_def, div_pow, one_add_div (pow_ne_zero 2 hx)]
  congr 1
  calc
    (k 0 0 + x * k 1 0) ^ 2 + (k 0 1 + x * k 1 1) ^ 2
      = (k 0 0 ^ 2 + k 0 1 ^ 2) + 2 * x * (k 0 0 * k 1 0 + k 0 1 * k 1 1) +
          x ^ 2 * (k 1 0 ^ 2 + k 1 1 ^ 2) := by ring
    _ = 1 + 2 * x * 0 + x ^ 2 * 1 := by rw [h00, h01, h11]
    _ = 1 + x ^ 2 := by ring

/-- Right `O₂(ℝ)`-invariance of `sphericalVector` under `principalSeriesAction`
(Lemma 3.1, Part 1). -/
theorem principalSeriesAction_orthogonal_sphericalVector (γ₁ γ₂ : ℂ)
    {k : Matrix (Fin 2) (Fin 2) ℝ} (hk : k ∈ Matrix.orthogonalGroup (Fin 2) ℝ)
    {x : ℝ} (hx : k 0 0 + x * k 1 0 ≠ 0) :
    principalSeriesAction γ₁ γ₂ k (sphericalVector γ₁ γ₂) x = sphericalVector γ₁ γ₂ x := by
  set s : ℂ := Complex.I * (γ₁ - γ₂) - 1
  set u : ℝ := k 0 0 + x * k 1 0
  have hu_ne : ((|u| : ℝ) : ℂ) ^ s ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (abs_pos.mpr hx).ne'))
  simp only [principalSeriesAction, sphericalVector, orthogonal_det_abs_eq_one hk,
    Complex.ofReal_one, Complex.one_cpow, one_mul]
  rw [one_add_sq_gl2Mobius_orthogonal hk hx, Complex.ofReal_div,
    Complex.div_cpow_ofReal_nonneg (by positivity) (sq_nonneg _)]
  change ((|u| : ℝ) : ℂ) ^ s *
      (((1 + x ^ 2 : ℝ) : ℂ) ^ (s / 2) / ((u ^ 2 : ℝ) : ℂ) ^ (s / 2)) =
    ((1 + x ^ 2 : ℝ) : ℂ) ^ (s / 2)
  rw [ofReal_sq_cpow_div_two u s, mul_div_cancel₀ _ hu_ne]

/-- Uniqueness of the `O₂(ℝ)`-invariant spherical vector in the `ℝ`-realization of the
principal series representation: any `O₂(ℝ)`-invariant function is a constant multiple of
`sphericalVector` (Lemma 3.1, Part 1). -/
theorem eq_const_mul_sphericalVector_of_orthogonal_invariant (γ₁ γ₂ : ℂ) (f : ℝ → ℂ)
    (hf : ∀ k ∈ Matrix.orthogonalGroup (Fin 2) ℝ, ∀ x : ℝ,
      k 0 0 + x * k 1 0 ≠ 0 → principalSeriesAction γ₁ γ₂ k f x = f x) :
    ∀ x : ℝ, f x = f 0 * sphericalVector γ₁ γ₂ x := by
  intro x; set r : ℝ := Real.sqrt (1 + x ^ 2)
  have h1x : 0 < 1 ^ 2 + x ^ 2 := by positivity
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hk_orth : rotMatrix 1 x ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
    rotMatrix_mem_orthogonalGroup h1x
  have h00_eq : (rotMatrix 1 x) 0 0 + 0 * (rotMatrix 1 x) 1 0 = r⁻¹ := by simp [rotMatrix, r]
  have h0_ne : (rotMatrix 1 x) 0 0 + 0 * (rotMatrix 1 x) 1 0 ≠ 0 := by
    rw [h00_eq]; exact inv_ne_zero hr_pos.ne'
  have hmob : gl2Mobius (rotMatrix 1 x) 0 = x := by
    have hnum : (rotMatrix 1 x) 0 1 + 0 * (rotMatrix 1 x) 1 1 = r⁻¹ * x := by simp [rotMatrix, r]
    rw [gl2Mobius_def, hnum, h00_eq, mul_div_cancel_left₀ _ (inv_ne_zero hr_pos.ne')]
  have hinv := hf (rotMatrix 1 x) hk_orth 0 h0_ne
  simp only [principalSeriesAction, orthogonal_det_abs_eq_one hk_orth, Complex.ofReal_one,
    Complex.one_cpow, one_mul, h00_eq, abs_of_pos (inv_pos.mpr hr_pos), hmob] at hinv
  set s : ℂ := Complex.I * (γ₁ - γ₂) - 1
  have hr_ne : (r : ℂ) ^ s ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hr_pos.ne'))
  have hsph : sphericalVector γ₁ γ₂ x = (r : ℂ) ^ s := by
    rw [sphericalVector, (Real.sq_sqrt (by positivity) : r ^ 2 = 1 + x ^ 2).symm]
    exact ofReal_sq_cpow_div_two_of_nonneg hr_pos.le s
  have hinv' : ((r : ℂ) ^ s)⁻¹ * f x = f 0 := by
    simpa [Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg hr_pos.le] using hinv
  rw [hsph, ← hinv']; field_simp [hr_ne]

/-- The function `sphericalInduced` belongs to the induced principal series representation
`Ind_B^{GL₂(ℝ)} χ_γ^B`. -/
theorem isInPrincipalSeries_sphericalInduced (γ₁ γ₂ : ℂ) :
    IsInPrincipalSeries γ₁ γ₂ (sphericalInduced γ₁ γ₂) := by
  intro b hb g
  have hdet_b : (b : Matrix (Fin 2) (Fin 2) ℝ).det =
      (b : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (b : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by
    rw [Matrix.det_fin_two, hb, zero_mul, sub_zero]
  have h00_ne : (b : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≠ 0 := fun h0 ↦ b.det_ne_zero <| by
    change (b : Matrix (Fin 2) (Fin 2) ℝ).det = 0; rw [hdet_b, h0, zero_mul]
  have hb_ne : ((|(b : Matrix (Fin 2) (Fin 2) ℝ) 0 0| : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (abs_pos.mpr h00_ne).ne'
  have hrow0 : (b * g : GL (Fin 2) ℝ) 0 0 =
      (b : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, hb]
  have hrow1 : (b * g : GL (Fin 2) ℝ) 0 1 =
      (b : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 +
      (b : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hsum_sq : ((b * g : GL (Fin 2) ℝ) 0 0) ^ 2 + ((b * g : GL (Fin 2) ℝ) 0 1) ^ 2 =
      ((b : Matrix (Fin 2) (Fin 2) ℝ) 0 0) ^ 2 *
        (((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0) ^ 2 +
          ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) ^ 2) := by rw [hrow0, hrow1, hb]; ring
  simp only [sphericalInduced, borelChar]
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul, hdet_b, abs_mul, abs_mul,
    Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _),
    Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (abs_nonneg _) (abs_nonneg _),
    ← Matrix.GeneralLinearGroup.coe_mul, hsum_sq, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)),
    ofReal_sq_cpow_div_two]
  have hpow : ((|(b : Matrix (Fin 2) (Fin 2) ℝ) 0 0| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
      ((|(b : Matrix (Fin 2) (Fin 2) ℝ) 0 0| : ℝ) : ℂ) ^ (Complex.I * (γ₁ - γ₂) - 1) =
      ((|(b : Matrix (Fin 2) (Fin 2) ℝ) 0 0| : ℝ) : ℂ) ^ (Complex.I * γ₁ - 1 / 2) := by
    rw [← Complex.cpow_add _ _ hb_ne]; congr 1; ring
  calc _ = (((|(b : Matrix (Fin 2) (Fin 2) ℝ) 0 0| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
            ((|(b : Matrix (Fin 2) (Fin 2) ℝ) 0 0| : ℝ) : ℂ) ^ (Complex.I * (γ₁ - γ₂) - 1)) *
          ((|(b : Matrix (Fin 2) (Fin 2) ℝ) 1 1| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
          (((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
            ((((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0) ^ 2 +
              ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) ^ 2 : ℝ) : ℂ) ^
                ((Complex.I * (γ₁ - γ₂) - 1) / 2)) := by ring
    _ = _ := by rw [hpow]

/-- Right `O₂(ℝ)`-invariance of `sphericalInduced`. -/
theorem sphericalInduced_mul_orthogonal (γ₁ γ₂ : ℂ) (g k : GL (Fin 2) ℝ)
    (hk : (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ) :
    sphericalInduced γ₁ γ₂ (g * k) = sphericalInduced γ₁ γ₂ g := by
  simp only [sphericalInduced, Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul, abs_mul,
    orthogonal_det_abs_eq_one hk, mul_one]
  congr 2; simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact congrArg ((↑) : ℝ → ℂ) <| sq_add_sq_orthogonal_row hk
    ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0) ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1)

/-- Restricting `sphericalInduced` to `unipotentGL2R x` recovers `sphericalVector`. -/
@[simp] theorem sphericalInduced_unipotent (γ₁ γ₂ : ℂ) (x : ℝ) :
    sphericalInduced γ₁ γ₂ (unipotentGL2R x) = sphericalVector γ₁ γ₂ x := by
  simp [sphericalInduced, sphericalVector, Matrix.det_fin_two]

/-- Right translation of `sphericalInduced` on `unipotentGL2R x * g` matches
`principalSeriesAction γ₁ γ₂ g (sphericalVector γ₁ γ₂) x` whenever the denominator is nonzero. -/
theorem sphericalInduced_unipotent_mul (γ₁ γ₂ : ℂ) (x : ℝ) (g : GL (Fin 2) ℝ)
    (hx : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 +
      x * (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ≠ 0) :
    sphericalInduced γ₁ γ₂ (unipotentGL2R x * g) =
      principalSeriesAction γ₁ γ₂ g (sphericalVector γ₁ γ₂) x := by
  rw [isInPrincipalSeries_unipotent_mul γ₁ γ₂ (isInPrincipalSeries_sphericalInduced γ₁ γ₂) x g hx]
  simp_rw [sphericalInduced_unipotent]

/-- Uniqueness of the `O₂(ℝ)`-invariant spherical vector in `Ind_B^{GL₂(ℝ)} χ_γ^B` via the
Iwasawa factorization `GL₂(ℝ) = B(ℝ) · O₂(ℝ)` (Lemma 3.1, Part 1). -/
theorem eq_const_mul_sphericalInduced_of_orthogonal_invariant (γ₁ γ₂ : ℂ)
    {F : GL (Fin 2) ℝ → ℂ} (hF : IsInPrincipalSeries γ₁ γ₂ F)
    (hO : ∀ g k : GL (Fin 2) ℝ,
      (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ → F (g * k) = F g) :
    ∀ g : GL (Fin 2) ℝ, F g = F 1 * sphericalInduced γ₁ γ₂ g := by
  intro g; set a : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  set b : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  have hab : 0 < a ^ 2 + b ^ 2 := by
    by_contra hle
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    apply g.det_ne_zero; change (g : Matrix (Fin 2) (Fin 2) ℝ).det = 0
    rw [Matrix.det_fin_two]
    change a * (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 - b * (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0
    rw [ha, hb, zero_mul, zero_mul, sub_zero]
  have hk_orth : rotMatrix a b ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
    rotMatrix_mem_orthogonalGroup hab
  set k : GL (Fin 2) ℝ := orthogonalGL2R (rotMatrix a b) hk_orth
  set b₀ : GL (Fin 2) ℝ := g * k⁻¹
  have hk_inv_coe : ((k⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (rotMatrix a b).transpose := rfl
  have hb01 : (b₀ : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by
    simp only [b₀, Matrix.GeneralLinearGroup.coe_mul, hk_inv_coe, rotMatrix, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Fin.isValue]
    change a * ((Real.sqrt (a ^ 2 + b ^ 2))⁻¹ * -b) +
        b * ((Real.sqrt (a ^ 2 + b ^ 2))⁻¹ * a) = 0; ring
  have hg_eq : g = b₀ * k := by simp [b₀]
  have hFg : F g = borelChar γ₁ γ₂ b₀ * F 1 := by
    rw [hg_eq, hO b₀ k hk_orth]; nth_rw 1 [← mul_one b₀]; exact hF b₀ hb01 1
  have hSg : sphericalInduced γ₁ γ₂ g = borelChar γ₁ γ₂ b₀ := by
    rw [hg_eq, sphericalInduced_mul_orthogonal γ₁ γ₂ b₀ k hk_orth]; nth_rw 1 [← mul_one b₀]
    rw [isInPrincipalSeries_sphericalInduced γ₁ γ₂ b₀ hb01 1, sphericalInduced_one, mul_one]
  rw [hFg, hSg, mul_comm]

/-! ### 3. `GL₂(ℤ)` generators `T, S, R` and invariant distribution (Lemma 3.1, Part 2) -/

/-- The `GL₂(ℤ)` shear generator `T = [[1, 1], [0, 1]]` (eq. (3.20)). -/
def gl2ZGenT : GL (Fin 2) ℤ where
  val := Matrix.of ![![1, 1], ![0, 1]]
  inv := Matrix.of ![![1, -1], ![0, 1]]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Matrix entries of `gl2ZGenT`. -/
@[simp] theorem gl2ZGenT_coe :
    (gl2ZGenT : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![1, 1], ![0, 1]] := rfl

/-- The `GL₂(ℤ)` Weyl-reflection generator `S = [[0, 1], [1, 0]]` (eq. (3.20)). -/
def gl2ZGenS : GL (Fin 2) ℤ where
  val := Matrix.of ![![0, 1], ![1, 0]]
  inv := Matrix.of ![![0, 1], ![1, 0]]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Matrix entries of `gl2ZGenS`. -/
@[simp] theorem gl2ZGenS_coe :
    (gl2ZGenS : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![0, 1], ![1, 0]] := rfl

/-- The `GL₂(ℤ)` sign-reversal generator `R = [[-1, 0], [0, 1]]` (eq. (3.20)). -/
def gl2ZGenR : GL (Fin 2) ℤ where
  val := Matrix.of ![![-1, 0], ![0, 1]]
  inv := Matrix.of ![![-1, 0], ![0, 1]]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Matrix entries of `gl2ZGenR`. -/
@[simp] theorem gl2ZGenR_coe :
    (gl2ZGenR : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![-1, 0], ![0, 1]] := rfl

/-- Explicit principal series action of `T` (eq. (3.21)): `[π_γ(T) f](x) = f(x + 1)`. -/
theorem principalSeriesAction_gl2ZGenT (γ₁ γ₂ : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    principalSeriesAction γ₁ γ₂
      ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) gl2ZGenT : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) f x = f (x + 1) := by
  simp [principalSeriesAction, gl2Mobius, Matrix.det_fin_two, add_comm]

/-- Explicit principal series action of the generator `R` (eq. (3.21)): `[π_γ(R) f](x) = f(-x)`. -/
theorem principalSeriesAction_gl2ZGenR (γ₁ γ₂ : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    principalSeriesAction γ₁ γ₂
      ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) gl2ZGenR : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) f x = f (-x) := by
  simp [principalSeriesAction, gl2Mobius, Matrix.det_fin_two, div_neg, div_one]

/-- Explicit principal series action of the generator `S` (eq. (3.21)):
`[π_γ(S) f](x) = |x|^{i(γ₁ - γ₂) - 1} f(x⁻¹)` for `x ≠ 0`. -/
theorem principalSeriesAction_gl2ZGenS (γ₁ γ₂ : ℂ) (f : ℝ → ℂ) {x : ℝ} (hx : x ≠ 0) :
    principalSeriesAction γ₁ γ₂
      ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) gl2ZGenS : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) f x =
      ((|x| : ℝ) : ℂ) ^ (Complex.I * (γ₁ - γ₂) - 1) * f x⁻¹ := by
  have hdet : |((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) gl2ZGenS : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ).det| = 1 := by simp [Matrix.det_fin_two]
  have hden : ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) gl2ZGenS : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) 0 0 +
      x * ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) gl2ZGenS : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) 1 0 = x := by simp
  have hmob : gl2Mobius
      ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) gl2ZGenS : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) x = x⁻¹ := by
    have hnum : ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) gl2ZGenS : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) 0 1 +
        x * ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) gl2ZGenS : GL (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 := by simp
    rw [gl2Mobius_def, hnum, hden]; exact (div_eq_iff hx).mpr (inv_mul_cancel₀ hx).symm
  rw [principalSeriesAction_def, hdet, hden, hmob, Complex.ofReal_one, Complex.one_cpow, one_mul]

/-- Canonical representative predicate for primitive integer pairs `(m, n) ∈ ℤ² \ {(0, 0)}`
modulo `(m, n) ∼ (-m, -n)`: `gcd(m, n) = 1` with `n > 0`, or `(n = 0 ∧ m = 1)`. -/
def IsPrimitiveRep (m n : ℤ) : Prop :=
  Int.gcd m n = 1 ∧ (0 < n ∨ (n = 0 ∧ m = 1))

/-- Characterization lemma for `IsPrimitiveRep`. -/
theorem isPrimitiveRep_iff (m n : ℤ) :
    IsPrimitiveRep m n ↔ Int.gcd m n = 1 ∧ (0 < n ∨ (n = 0 ∧ m = 1)) := Iff.rfl

/-- The cusp pair `(1, 0)` satisfies `IsPrimitiveRep`. -/
@[simp] theorem isPrimitiveRep_one_zero : IsPrimitiveRep 1 0 := ⟨by decide, Or.inr ⟨rfl, rfl⟩⟩

/-- Negating a canonical primitive pair never yields a canonical primitive pair. -/
theorem not_isPrimitiveRep_neg_self {m n : ℤ} (h : IsPrimitiveRep m n) :
    ¬ IsPrimitiveRep (-m) (-n) := by
  rintro ⟨_, hn | ⟨hn0, hm⟩⟩ <;> rcases h.2 with hpos | ⟨h0, hm1⟩ <;> lia

/-- The `(n, m)` summand of the `GL₂`-Eisenstein series `Φ_γ(g)` (eq. (3.34)). -/
noncomputable def gl2EisensteinTerm (γ₁ γ₂ : ℂ) (g : Matrix (Fin 2) (Fin 2) ℝ) (n m : ℤ) : ℂ :=
  ((|g.det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
    (((n * g 0 0 + m * g 1 0) ^ 2 + (n * g 0 1 + m * g 1 1) ^ 2 : ℝ) : ℂ) ^
      ((Complex.I * (γ₁ - γ₂) - 1) / 2)

/-- Unfolding lemma for `gl2EisensteinTerm`. -/
theorem gl2EisensteinTerm_def (γ₁ γ₂ : ℂ) (g : Matrix (Fin 2) (Fin 2) ℝ) (n m : ℤ) :
    gl2EisensteinTerm γ₁ γ₂ g n m =
      ((|g.det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
        (((n * g 0 0 + m * g 1 0) ^ 2 + (n * g 0 1 + m * g 1 1) ^ 2 : ℝ) : ℂ) ^
          ((Complex.I * (γ₁ - γ₂) - 1) / 2) := rfl

/-- Negating `(n, m)` leaves `gl2EisensteinTerm` unchanged. -/
@[simp] theorem gl2EisensteinTerm_neg (γ₁ γ₂ : ℂ) (g : Matrix (Fin 2) (Fin 2) ℝ) (n m : ℤ) :
    gl2EisensteinTerm γ₁ γ₂ g (-n) (-m) = gl2EisensteinTerm γ₁ γ₂ g n m := by
  simp only [gl2EisensteinTerm, Int.cast_neg]; congr 3; ring

/-- The `(m, n)` delta-distribution term `|n|^{i(γ₁ - γ₂) - 1} f(-m / n)` for `n ≠ 0`
arising from the `GL₂(ℤ)`-invariant distribution `φ^∨_{GL₂(ℤ)}`. -/
noncomputable def gl2ZDistTerm (γ₁ γ₂ : ℂ) (m n : ℤ) (f : ℝ → ℂ) : ℂ :=
  ((|n| : ℝ) : ℂ) ^ (Complex.I * (γ₁ - γ₂) - 1) * f (-(m : ℝ) / n)

/-- Unfolding lemma for `gl2ZDistTerm`. -/
theorem gl2ZDistTerm_def (γ₁ γ₂ : ℂ) (m n : ℤ) (f : ℝ → ℂ) :
    gl2ZDistTerm γ₁ γ₂ m n f =
      ((|n| : ℝ) : ℂ) ^ (Complex.I * (γ₁ - γ₂) - 1) * f (-(m : ℝ) / n) := rfl

/-- Evaluating `gl2ZDistTerm` at `x ↦ sphericalInduced γ₁ γ₂ (unipotentGL2R x * g)` for `n ≠ 0`
gives `gl2EisensteinTerm γ₁ γ₂ g n (-m)`. -/
theorem gl2ZDistTerm_sphericalInduced (γ₁ γ₂ : ℂ) (g : GL (Fin 2) ℝ) {m n : ℤ}
    (hn : n ≠ 0) :
    gl2ZDistTerm γ₁ γ₂ m n (fun x ↦ sphericalInduced γ₁ γ₂ (unipotentGL2R x * g)) =
      gl2EisensteinTerm γ₁ γ₂ g n (-m) := by
  set s : ℂ := Complex.I * (γ₁ - γ₂) - 1
  have hn_real : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have habs_ne : ((|(n : ℝ)| : ℝ) : ℂ) ^ s ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (abs_pos.mpr hn_real).ne'))
  have hdet : ((unipotentGL2R (-(m : ℝ) / n) * g : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ).det = (g : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul, unipotentGL2R_coe,
      Matrix.det_fin_two]
    simp [Matrix.of_apply]
  have hrow0 : (unipotentGL2R (-(m : ℝ) / n) * g : GL (Fin 2) ℝ) 0 0 =
      ((n : ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 +
        ((-m : ℤ) : ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0) / n := by
    simp only [Matrix.GeneralLinearGroup.coe_mul, unipotentGL2R_coe, Matrix.mul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Fin.isValue,
      Int.cast_neg]
    field_simp [hn_real]
  have hrow1 : (unipotentGL2R (-(m : ℝ) / n) * g : GL (Fin 2) ℝ) 0 1 =
      ((n : ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 +
        ((-m : ℤ) : ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1) / n := by
    simp only [Matrix.GeneralLinearGroup.coe_mul, unipotentGL2R_coe, Matrix.mul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Fin.isValue,
      Int.cast_neg]
    field_simp [hn_real]
  have hsq : ((unipotentGL2R (-(m : ℝ) / n) * g : GL (Fin 2) ℝ) 0 0) ^ 2 +
      ((unipotentGL2R (-(m : ℝ) / n) * g : GL (Fin 2) ℝ) 0 1) ^ 2 =
      (((n : ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 +
          ((-m : ℤ) : ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0) ^ 2 +
        ((n : ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 +
          ((-m : ℤ) : ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1) ^ 2) / (n : ℝ) ^ 2 := by
    rw [hrow0, hrow1]
    ring
  simp only [gl2ZDistTerm, sphericalInduced, gl2EisensteinTerm, hdet, hsq]
  rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg (by positivity) (sq_nonneg _),
    ofReal_sq_cpow_div_two (n : ℝ) s]
  calc
    _ = ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
          ((((n : ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 +
              ((-m : ℤ) : ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0) ^ 2 +
            ((n : ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 +
              ((-m : ℤ) : ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1) ^ 2 : ℝ) : ℂ) ^ (s / 2) *
          (((|(n : ℝ)| : ℝ) : ℂ) ^ s / ((|(n : ℝ)| : ℝ) : ℂ) ^ s) := by
          simp [s]; ring
    _ = _ := by rw [div_self habs_ne, mul_one]

/-- Re-indexed form of `gl2ZDistTerm_sphericalInduced` with `m ↦ -m`, matching the `(n, m)`
Eisenstein summand directly. -/
theorem gl2ZDistTerm_neg_sphericalInduced (γ₁ γ₂ : ℂ) (g : GL (Fin 2) ℝ) {m n : ℤ}
    (hn : n ≠ 0) :
    gl2ZDistTerm γ₁ γ₂ (-m) n (fun x ↦ sphericalInduced γ₁ γ₂ (unipotentGL2R x * g)) =
      gl2EisensteinTerm γ₁ γ₂ g n m := by
  simpa using gl2ZDistTerm_sphericalInduced γ₁ γ₂ g (m := -m) hn

/-- Evaluating `gl2ZDistTerm` on `principalSeriesAction γ₁ γ₂ g (sphericalVector γ₁ γ₂)` when
`n ≠ 0` and the Möbius denominator at `x = -m / n` is nonzero. -/
theorem gl2ZDistTerm_principalSeriesAction_sphericalVector (γ₁ γ₂ : ℂ) (g : GL (Fin 2) ℝ)
    {m n : ℤ} (hn : n ≠ 0)
    (hdenom : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 +
      (-(m : ℝ) / n) * (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ≠ 0) :
    gl2ZDistTerm γ₁ γ₂ m n (principalSeriesAction γ₁ γ₂ g (sphericalVector γ₁ γ₂)) =
      gl2EisensteinTerm γ₁ γ₂ g n (-m) := by
  rw [gl2ZDistTerm_def, ← sphericalInduced_unipotent_mul γ₁ γ₂ (-(m : ℝ) / n) g hdenom]
  exact gl2ZDistTerm_sphericalInduced γ₁ γ₂ g hn

/-- The cusp `(m, n) = (1, 0)` Eisenstein term arises as the `x → +∞` asymptotic of
`|x|^{1 - i(γ₁ - γ₂)} [π_γ(g) φ_{O₂}](x)`. -/
theorem tendsto_cusp_principalSeriesAction_sphericalVector (γ₁ γ₂ : ℂ) (g : GL (Fin 2) ℝ) :
    Filter.Tendsto
      (fun x : ℝ ↦ ((|x| : ℝ) : ℂ) ^ (1 - Complex.I * (γ₁ - γ₂)) *
        principalSeriesAction γ₁ γ₂ g (sphericalVector γ₁ γ₂) x)
      Filter.atTop (nhds (gl2EisensteinTerm γ₁ γ₂ g 0 1)) := by
  set a : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0; set b : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  set c : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0; set d : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  set s : ℂ := Complex.I * (γ₁ - γ₂) - 1
  have hcd_pos : 0 < c ^ 2 + d ^ 2 := by
    by_contra hle
    have hc : c = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
    have hd : d = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
    have hdet0 : a * d - b * c = 0 := by rw [hc, hd, mul_zero, mul_zero, sub_zero]
    exact g.det_ne_zero (by rwa [← Matrix.det_fin_two g.val] at hdet0)
  have hev_denom : ∀ᶠ x : ℝ in Filter.atTop, a + x * c ≠ 0 := by
    by_cases hc : c = 0
    · have ha : a ≠ 0 := fun ha0 ↦ g.det_ne_zero <| by
        have hdet0 : a * d - b * c = 0 := by rw [ha0, hc, zero_mul, mul_zero, sub_zero]
        rwa [← Matrix.det_fin_two (g : Matrix (Fin 2) (Fin 2) ℝ)] at hdet0
      exact Filter.Eventually.of_forall fun x ↦ by simpa [hc] using ha
    · have hc_abs : 0 < |c| := abs_pos.mpr hc
      refine Filter.eventually_atTop.mpr ⟨(|a| + 1) / |c|, fun x hx hax ↦ ?_⟩
      have h1 : |a| + 1 ≤ x * |c| := (div_le_iff₀ hc_abs).mp hx
      have h2 : |x * c| = |a| := by rw [eq_neg_of_add_eq_zero_right hax, abs_neg]
      rw [abs_mul, abs_of_nonneg (le_trans (by positivity) hx)] at h2; linarith
  have hev_eq :
      (fun x : ℝ ↦ ((|x| : ℝ) : ℂ) ^ (1 - Complex.I * (γ₁ - γ₂)) *
        principalSeriesAction γ₁ γ₂ g (sphericalVector γ₁ γ₂) x) =ᶠ[Filter.atTop]
      (fun x : ℝ ↦ ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
        ((((a / x + c) ^ 2 + (b / x + d) ^ 2 : ℝ) : ℂ)) ^ (s / 2)) := by
    filter_upwards [Filter.eventually_gt_atTop 0, hev_denom] with x hx_pos hx_den
    have hx_ne : x ≠ 0 := hx_pos.ne'
    have hxa_ne : ((|a + x * c| : ℝ) : ℂ) ^ s ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (abs_pos.mpr hx_den).ne'))
    have hmob : 1 + (gl2Mobius (g : Matrix (Fin 2) (Fin 2) ℝ) x) ^ 2 =
        ((a + x * c) ^ 2 + (b + x * d) ^ 2) / (a + x * c) ^ 2 := by
      rw [gl2Mobius_def, div_pow, one_add_div (pow_ne_zero 2 hx_den)]
    have hps : principalSeriesAction γ₁ γ₂ g (sphericalVector γ₁ γ₂) x =
        ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
          ((((a + x * c) ^ 2 + (b + x * d) ^ 2 : ℝ) : ℂ)) ^ (s / 2) := by
      simp only [principalSeriesAction, sphericalVector]
      change ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
          ((|a + x * c| : ℝ) : ℂ) ^ s *
          ((1 + (gl2Mobius (g : Matrix (Fin 2) (Fin 2) ℝ) x) ^ 2 : ℝ) : ℂ) ^ (s / 2) = _
      rw [hmob, Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg (by positivity) (sq_nonneg _),
        ofReal_sq_cpow_div_two (a + x * c) s, mul_assoc, mul_div_cancel₀ _ hxa_ne]
    have hratio : ((a + x * c) ^ 2 + (b + x * d) ^ 2) / x ^ 2 =
        (a / x + c) ^ 2 + (b / x + d) ^ 2 := by field_simp [hx_ne]
    rw [hps, abs_of_pos hx_pos, show (1 - Complex.I * (γ₁ - γ₂)) = -s by ring, Complex.cpow_neg]
    calc (((x : ℝ) : ℂ) ^ s)⁻¹ *
          (((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
            ((((a + x * c) ^ 2 + (b + x * d) ^ 2 : ℝ) : ℂ)) ^ (s / 2))
        = ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
            (((((a + x * c) ^ 2 + (b + x * d) ^ 2 : ℝ) : ℂ)) ^ (s / 2) /
              ((x ^ 2 : ℝ) : ℂ) ^ (s / 2)) := by
          rw [ofReal_sq_cpow_div_two_of_nonneg hx_pos.le s]; ring
      _ = ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
            ((((a / x + c) ^ 2 + (b / x + d) ^ 2 : ℝ) : ℂ)) ^ (s / 2) := by
          rw [← Complex.div_cpow_ofReal_nonneg (by positivity) (sq_nonneg _), ← Complex.ofReal_div,
            hratio]
  refine Filter.Tendsto.congr' hev_eq.symm ?_
  have hlim_a : Filter.Tendsto (fun x : ℝ ↦ a / x + c) Filter.atTop (nhds c) := by
    simpa using (tendsto_const_nhds.div_atTop Filter.tendsto_id).add_const c
  have hlim_b : Filter.Tendsto (fun x : ℝ ↦ b / x + d) Filter.atTop (nhds d) := by
    simpa using (tendsto_const_nhds.div_atTop Filter.tendsto_id).add_const d
  have hlim_cplx : Filter.Tendsto (fun x : ℝ ↦ (((a / x + c) ^ 2 + (b / x + d) ^ 2 : ℝ) : ℂ))
      Filter.atTop (nhds ((c ^ 2 + d ^ 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp ((hlim_a.pow 2).add (hlim_b.pow 2))
  have hlim_full := (hlim_cplx.cpow (tendsto_const_nhds (x := s / 2))
    (Complex.ofReal_mem_slitPlane.mpr hcd_pos)).const_mul
      (((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2))
  have hlim_eq : ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
      ((c ^ 2 + d ^ 2 : ℝ) : ℂ) ^ (s / 2) = gl2EisensteinTerm γ₁ γ₂ g 0 1 := by
    rw [gl2EisensteinTerm_def]; simp [c, d, s]
  rwa [hlim_eq] at hlim_full

/-! ### 4. `GL₂`-Eisenstein function `Φ_γ(g)` (Proposition 3.1, eq. (3.34)) -/

/-- The `GL₂`-Eisenstein series `Φ_γ(g)` defined by summing `gl2EisensteinTerm` over canonical
primitive pairs `(m, n)` (Proposition 3.1, eq. (3.34)). -/
noncomputable def gl2Eisenstein (γ₁ γ₂ : ℂ) (g : GL (Fin 2) ℝ) : ℂ :=
  ∑' p : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 }, gl2EisensteinTerm γ₁ γ₂ g p.1.2 p.1.1

/-- Unfolding lemma for `gl2Eisenstein`. -/
theorem gl2Eisenstein_def (γ₁ γ₂ : ℂ) (g : GL (Fin 2) ℝ) :
    gl2Eisenstein γ₁ γ₂ g =
      ∑' p : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 }, gl2EisensteinTerm γ₁ γ₂ g p.1.2 p.1.1 := rfl

/-- Absolute convergence of the `GL₂`-Eisenstein series for `1 < (γ₁ - γ₂).im` and every
`g : GL (Fin 2) ℝ` (Proposition 3.1). -/
theorem summable_gl2EisensteinTerm (γ₁ γ₂ : ℂ) (hγ : 1 < (γ₁ - γ₂).im) (g : GL (Fin 2) ℝ) :
    Summable fun p : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 } ↦
      gl2EisensteinTerm γ₁ γ₂ g p.1.2 p.1.1 := by
  set h : GL (Fin 2) ℝ := g⁻¹
  set M : ℝ := (h 0 0) ^ 2 + (h 1 0) ^ 2 + (h 0 1) ^ 2 + (h 1 1) ^ 2
  have hM_pos : 0 < M := by
    by_contra hle
    have hM0 : M = 0 := le_antisymm (not_lt.mp hle) (by positivity)
    have h00 : h 0 0 = 0 := by
      nlinarith [hM0, sq_nonneg (h 0 0), sq_nonneg (h 1 0), sq_nonneg (h 0 1), sq_nonneg (h 1 1)]
    have h10 : h 1 0 = 0 := by
      nlinarith [hM0, sq_nonneg (h 0 0), sq_nonneg (h 1 0), sq_nonneg (h 0 1), sq_nonneg (h 1 1)]
    apply h.det_ne_zero
    change (h : Matrix (Fin 2) (Fin 2) ℝ).det = 0
    rw [Matrix.det_fin_two]
    change h 0 0 * h 1 1 - h 0 1 * h 1 0 = 0
    rw [h00, h10, zero_mul, mul_zero, sub_zero]
  set k : ℝ := (γ₁ - γ₂).im + 1
  have hk_gt : 2 < k := by linarith
  set C : ℝ :=
    ‖((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2)‖ *
      M ^ (k / 2)
  have hinj : Function.Injective
      (fun p : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 } ↦ ![p.1.1, p.1.2]) := by
    intro p q hpq
    exact Subtype.ext (Prod.ext (congrFun hpq 0) (congrFun hpq 1))
  have hmaj : Summable fun p : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 } ↦
      C * ‖![p.1.1, p.1.2]‖ ^ (-k) :=
    ((EisensteinSeries.summable_one_div_norm_rpow hk_gt).comp_injective hinj).mul_left C
  refine hmaj.of_norm_bounded fun p ↦ ?_
  set m : ℝ := (p.1.1 : ℝ)
  set n : ℝ := (p.1.2 : ℝ)
  set w₀ : ℝ := n * g 0 0 + m * g 1 0
  set w₁ : ℝ := n * g 0 1 + m * g 1 1
  have hgh : (g : Matrix (Fin 2) (Fin 2) ℝ) * (h : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
  have e00 : g 0 0 * h 0 0 + g 0 1 * h 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hgh 0) 0
  have e01 : g 0 0 * h 0 1 + g 0 1 * h 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hgh 0) 1
  have e10 : g 1 0 * h 0 0 + g 1 1 * h 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hgh 1) 0
  have e11 : g 1 0 * h 0 1 + g 1 1 * h 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hgh 1) 1
  have hn_rec : n = w₀ * h 0 0 + w₁ * h 1 0 := by
    calc
      n = n * (g 0 0 * h 0 0 + g 0 1 * h 1 0) + m * (g 1 0 * h 0 0 + g 1 1 * h 1 0) := by
        rw [e00, e10, mul_one, mul_zero, add_zero]
      _ = w₀ * h 0 0 + w₁ * h 1 0 := by dsimp only [w₀, w₁]; ring
  have hm_rec : m = w₀ * h 0 1 + w₁ * h 1 1 := by
    calc
      m = n * (g 0 0 * h 0 1 + g 0 1 * h 1 1) + m * (g 1 0 * h 0 1 + g 1 1 * h 1 1) := by
        rw [e01, e11, mul_zero, mul_one, zero_add]
      _ = w₀ * h 0 1 + w₁ * h 1 1 := by dsimp only [w₀, w₁]; ring
  have hcs_n : n ^ 2 ≤ (w₀ ^ 2 + w₁ ^ 2) * (h 0 0 ^ 2 + h 1 0 ^ 2) := by
    rw [hn_rec]; nlinarith [sq_nonneg (w₀ * h 1 0 - w₁ * h 0 0)]
  have hcs_m : m ^ 2 ≤ (w₀ ^ 2 + w₁ ^ 2) * (h 0 1 ^ 2 + h 1 1 ^ 2) := by
    rw [hm_rec]; nlinarith [sq_nonneg (w₀ * h 1 1 - w₁ * h 0 1)]
  have hlower_mn : m ^ 2 + n ^ 2 ≤ M * (w₀ ^ 2 + w₁ ^ 2) := by dsimp only [M]; linarith
  have hv_ne : ![p.1.1, p.1.2] ≠ 0 := by
    intro hv
    have hm0 : p.1.1 = 0 := congrFun hv 0
    have hn0 : p.1.2 = 0 := congrFun hv 1
    have hgcd := p.2.1
    rw [hm0, hn0] at hgcd
    simp at hgcd
  have hv_pos : 0 < ‖![p.1.1, p.1.2]‖ := norm_pos_iff.mpr hv_ne
  have hnorm_sq : ‖![p.1.1, p.1.2]‖ ^ 2 ≤ m ^ 2 + n ^ 2 := by
    rw [EisensteinSeries.norm_eq_max_natAbs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_max]
    have hm_abs : ((p.1.1.natAbs : ℕ) : ℝ) ^ 2 = m ^ 2 := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
    have hn_abs : ((p.1.2.natAbs : ℕ) : ℝ) ^ 2 = n ^ 2 := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
    rcases max_choice (p.1.1.natAbs : ℝ) (p.1.2.natAbs : ℝ) with hmax | hmax <;>
      change (max (p.1.1.natAbs : ℝ) (p.1.2.natAbs : ℝ)) ^ 2 ≤ m ^ 2 + n ^ 2
    · rw [hmax, hm_abs]; exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [hmax, hn_abs]; exact le_add_of_nonneg_left (sq_nonneg _)
  have hw_lower : ‖![p.1.1, p.1.2]‖ ^ 2 / M ≤ w₀ ^ 2 + w₁ ^ 2 := by
    rw [div_le_iff₀ hM_pos]; linarith
  have hw_pos : 0 < w₀ ^ 2 + w₁ ^ 2 := lt_of_lt_of_le (by positivity) hw_lower
  have hre_exp : ((Complex.I * (γ₁ - γ₂) - 1) / 2).re = -k / 2 := by
    simp only [Complex.div_ofNat, Complex.sub_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, zero_mul, zero_sub, Complex.one_re, k]
    ring
  rw [gl2EisensteinTerm_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hw_pos, hre_exp]
  dsimp only [C]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hpow1 : (w₀ ^ 2 + w₁ ^ 2) ^ (-k / 2) ≤ (‖![p.1.1, p.1.2]‖ ^ 2 / M) ^ (-k / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hw_lower (by linarith)
  have hpow2 : (‖![p.1.1, p.1.2]‖ ^ 2 / M) ^ (-k / 2) =
      M ^ (k / 2) * ‖![p.1.1, p.1.2]‖ ^ (-k) := by
    rw [Real.div_rpow (sq_nonneg _) hM_pos.le, ← Real.rpow_natCast ‖![p.1.1, p.1.2]‖ 2,
      ← Real.rpow_mul hv_pos.le, div_eq_mul_inv, ← Real.rpow_neg hM_pos.le]
    ring_nf
  exact hpow1.trans_eq hpow2

/-- Canonical lift of a primitive pair `p = (m, n)` to an element of `GL (Fin 2) ℤ` with first
row `(n, m)`, constructed explicitly via Bézout's identity. -/
def primitiveRowRep (p : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 }) : GL (Fin 2) ℤ where
  val := Matrix.of ![![p.1.2, p.1.1], ![-Int.gcdA p.1.1 p.1.2, Int.gcdB p.1.1 p.1.2]]
  inv := Matrix.of ![![Int.gcdB p.1.1 p.1.2, -p.1.1], ![Int.gcdA p.1.1 p.1.2, p.1.2]]
  val_inv := by
    have hbez : p.1.1 * Int.gcdA p.1.1 p.1.2 + p.1.2 * Int.gcdB p.1.1 p.1.2 = 1 := by
      rw [← Int.gcd_eq_gcd_ab p.1.1 p.1.2, p.2.1]; rfl
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [hbez]
  inv_val := by
    have hbez : p.1.1 * Int.gcdA p.1.1 p.1.2 + p.1.2 * Int.gcdB p.1.1 p.1.2 = 1 := by
      rw [← Int.gcd_eq_gcd_ab p.1.1 p.1.2, p.2.1]; rfl
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [hbez]

/-- First-row entries of `primitiveRowRep p`. -/
@[simp] theorem primitiveRowRep_entries (p : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 }) :
    primitiveRowRep p 0 0 = p.1.2 ∧ primitiveRowRep p 0 1 = p.1.1 := ⟨rfl, rfl⟩

/-- Any `α ∈ GL₂(ℤ)` with first row `(n, m)` satisfies
`sphericalInduced γ₁ γ₂ (α * g) = gl2EisensteinTerm γ₁ γ₂ g n m`. -/
theorem sphericalInduced_gl2Z_mul_eq_gl2EisensteinTerm (γ₁ γ₂ : ℂ) (g : GL (Fin 2) ℝ)
    (α : GL (Fin 2) ℤ) {n m : ℤ} (hα0 : α 0 0 = n) (hα1 : α 0 1 = m) :
    sphericalInduced γ₁ γ₂ (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) α * g) =
      gl2EisensteinTerm γ₁ γ₂ g n m := by
  have hdet : |((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) α * g : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ).det| = |(g : Matrix (Fin 2) (Fin 2) ℝ).det| := by
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul, abs_mul, gl2Z_cast_det_abs_eq_one α,
      one_mul]
  have hr0 : (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) α * g : GL (Fin 2) ℝ) 0 0 =
      (n : ℝ) * g 0 0 + (m : ℝ) * g 1 0 := by simp [Matrix.mul_apply, Fin.sum_univ_two, hα0, hα1]
  have hr1 : (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) α * g : GL (Fin 2) ℝ) 0 1 =
      (n : ℝ) * g 0 1 + (m : ℝ) * g 1 1 := by simp [Matrix.mul_apply, Fin.sum_univ_two, hα0, hα1]
  simp only [sphericalInduced, gl2EisensteinTerm, hdet]; rw [hr0, hr1]

/-- Matrix-element representation of the `GL₂`-Eisenstein series (Proposition 3.1): `gl2Eisenstein`
equals the sum of `sphericalInduced γ₁ γ₂ (rep p * g)` over any choice of `rep p ∈ GL₂(ℤ)` with
first row `(p.1.2, p.1.1)`. -/
theorem gl2Eisenstein_eq_tsum_sphericalInduced (γ₁ γ₂ : ℂ) (g : GL (Fin 2) ℝ)
    (rep : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 } → GL (Fin 2) ℤ)
    (hrep : ∀ p, rep p 0 0 = p.1.2 ∧ rep p 0 1 = p.1.1) :
    gl2Eisenstein γ₁ γ₂ g =
      ∑' p : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 },
        sphericalInduced γ₁ γ₂ (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (rep p) * g) := by
  rw [gl2Eisenstein_def]
  exact tsum_congr fun p ↦ (sphericalInduced_gl2Z_mul_eq_gl2EisensteinTerm γ₁ γ₂ g (rep p)
    (hrep p).1 (hrep p).2).symm

/-- Right `O₂(ℝ)`-invariance of the `GL₂`-Eisenstein function `gl2Eisenstein`. -/
theorem gl2Eisenstein_mul_orthogonal (γ₁ γ₂ : ℂ) (g k : GL (Fin 2) ℝ)
    (hk : (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ) :
    gl2Eisenstein γ₁ γ₂ (g * k) = gl2Eisenstein γ₁ γ₂ g := by
  rw [gl2Eisenstein_eq_tsum_sphericalInduced γ₁ γ₂ (g * k) primitiveRowRep primitiveRowRep_entries,
    gl2Eisenstein_eq_tsum_sphericalInduced γ₁ γ₂ g primitiveRowRep primitiveRowRep_entries]
  exact tsum_congr fun p ↦ by rw [← mul_assoc]; exact sphericalInduced_mul_orthogonal γ₁ γ₂ _ k hk

private def gl2ZRawAct (α : GL (Fin 2) ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.2 * α 0 1 + p.1 * α 1 1, p.2 * α 0 0 + p.1 * α 1 0)

private lemma gl2ZRawAct_mul (α β : GL (Fin 2) ℤ) (p : ℤ × ℤ) :
    gl2ZRawAct β (gl2ZRawAct α p) = gl2ZRawAct (α * β) p := by
  ext <;> simp [gl2ZRawAct, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma gl2ZRawAct_one (p : ℤ × ℤ) : gl2ZRawAct 1 p = p := by simp [gl2ZRawAct]

private lemma gl2ZRawAct_neg (α : GL (Fin 2) ℤ) (p : ℤ × ℤ) :
    gl2ZRawAct α (-p.1, -p.2) = (-(gl2ZRawAct α p).1, -(gl2ZRawAct α p).2) := by
  ext <;> simp [gl2ZRawAct] <;> ring

private lemma gl2ZRawAct_gcd (α : GL (Fin 2) ℤ) {p : ℤ × ℤ} (hp : Int.gcd p.1 p.2 = 1) :
    Int.gcd (gl2ZRawAct α p).1 (gl2ZRawAct α p).2 = 1 := by
  set q := gl2ZRawAct α p
  have hback : gl2ZRawAct α⁻¹ q = p := by rw [gl2ZRawAct_mul, mul_inv_cancel, gl2ZRawAct_one]
  refine Nat.eq_one_of_dvd_one ?_; rw [← hp]
  have h1 : ((Int.gcd q.1 q.2 : ℕ) : ℤ) ∣ q.1 := Int.gcd_dvd_left q.1 q.2
  have h2 : ((Int.gcd q.1 q.2 : ℕ) : ℤ) ∣ q.2 := Int.gcd_dvd_right q.1 q.2
  refine Int.dvd_gcd ?_ ?_
  · rw [congrArg Prod.fst hback.symm]
    exact dvd_add (dvd_mul_of_dvd_left h2 _) (dvd_mul_of_dvd_left h1 _)
  · rw [congrArg Prod.snd hback.symm]
    exact dvd_add (dvd_mul_of_dvd_left h2 _) (dvd_mul_of_dvd_left h1 _)

private def normalizePrimitive (q : ℤ × ℤ) : ℤ × ℤ :=
  if 0 < q.2 ∨ (q.2 = 0 ∧ q.1 = 1) then q else (-q.1, -q.2)

private lemma isPrimitiveRep_normalizePrimitive {q : ℤ × ℤ} (hq : Int.gcd q.1 q.2 = 1) :
    IsPrimitiveRep (normalizePrimitive q).1 (normalizePrimitive q).2 := by
  unfold normalizePrimitive; split_ifs with h
  · exact ⟨hq, h⟩
  · refine ⟨by simpa using hq, ?_⟩; push Not at h
    rcases lt_or_eq_of_le h.1 with hlt | h0
    · exact Or.inl (neg_pos.mpr hlt)
    · have hne1 : q.1 ≠ 1 := h.2 h0
      rw [h0, Int.gcd_zero_right] at hq
      rcases Int.natAbs_eq_iff.mp hq with h1 | hm1
      · exact absurd h1 hne1
      · exact Or.inr ⟨by simp [h0], by simp [hm1]⟩

private lemma normalizePrimitive_self {p : ℤ × ℤ} (hp : IsPrimitiveRep p.1 p.2) :
    normalizePrimitive p = p := by simp [normalizePrimitive, hp.2]

private lemma normalizePrimitive_neg_self {p : ℤ × ℤ} (hp : IsPrimitiveRep p.1 p.2) :
    normalizePrimitive (-p.1, -p.2) = p := by
  have hnot : ¬ (0 < -p.2 ∨ (-p.2 = 0 ∧ -p.1 = 1)) := by
    rintro (hn | ⟨hn0, hm1⟩) <;> rcases hp.2 with hpos | ⟨h0, hm⟩ <;> lia
  rw [normalizePrimitive]; split_ifs with h
  · exact absurd h hnot
  · ext <;> simp

private lemma normalizePrimitive_gl2ZRawAct_inv (α : GL (Fin 2) ℤ)
    {p : ℤ × ℤ} (hp : IsPrimitiveRep p.1 p.2) :
    normalizePrimitive (gl2ZRawAct α⁻¹ (normalizePrimitive (gl2ZRawAct α p))) = p := by
  by_cases h : 0 < (gl2ZRawAct α p).2 ∨ ((gl2ZRawAct α p).2 = 0 ∧ (gl2ZRawAct α p).1 = 1)
  · have h1 : normalizePrimitive (gl2ZRawAct α p) = gl2ZRawAct α p := by
      simp [normalizePrimitive, h]
    rw [h1, gl2ZRawAct_mul, mul_inv_cancel, gl2ZRawAct_one, normalizePrimitive_self hp]
  · have h1 : normalizePrimitive (gl2ZRawAct α p) =
        (-(gl2ZRawAct α p).1, -(gl2ZRawAct α p).2) := by simp [normalizePrimitive, h]
    rw [h1, gl2ZRawAct_neg, gl2ZRawAct_mul, mul_inv_cancel, gl2ZRawAct_one,
      normalizePrimitive_neg_self hp]

private def gl2ZPrimitiveEquiv (α : GL (Fin 2) ℤ) :
    { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 } ≃ { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 } where
  toFun p := ⟨normalizePrimitive (gl2ZRawAct α p.1),
    isPrimitiveRep_normalizePrimitive (gl2ZRawAct_gcd α p.2.1)⟩
  invFun p := ⟨normalizePrimitive (gl2ZRawAct α⁻¹ p.1),
    isPrimitiveRep_normalizePrimitive (gl2ZRawAct_gcd α⁻¹ p.2.1)⟩
  left_inv p := Subtype.ext (normalizePrimitive_gl2ZRawAct_inv α p.2)
  right_inv p := by simpa using Subtype.ext (normalizePrimitive_gl2ZRawAct_inv α⁻¹ p.2)

/-- Left `GL₂(ℤ)`-invariance of the `GL₂`-Eisenstein function `gl2Eisenstein`
(Proposition 3.1). -/
theorem gl2Eisenstein_gl2Z_mul (γ₁ γ₂ : ℂ) (γ : GL (Fin 2) ℤ) (g : GL (Fin 2) ℝ) :
    gl2Eisenstein γ₁ γ₂ (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ * g) =
      gl2Eisenstein γ₁ γ₂ g := by
  rw [gl2Eisenstein_def, gl2Eisenstein_def,
    ← (gl2ZPrimitiveEquiv γ).tsum_eq (fun q ↦ gl2EisensteinTerm γ₁ γ₂ g q.1.2 q.1.1)]
  refine tsum_congr fun p ↦ ?_
  set γR : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ
  have hdet : |((γR * g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det| =
      |(g : Matrix (Fin 2) (Fin 2) ℝ).det| := by
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul, abs_mul, gl2Z_cast_det_abs_eq_one γ,
      one_mul]
  have hr0 : (p.1.2 : ℝ) * ((γR * g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 +
      (p.1.1 : ℝ) * ((γR * g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
      ((gl2ZRawAct γ p.1).2 : ℝ) * g 0 0 + ((gl2ZRawAct γ p.1).1 : ℝ) * g 1 0 := by
    simp [γR, gl2ZRawAct, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hr1 : (p.1.2 : ℝ) * ((γR * g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 +
      (p.1.1 : ℝ) * ((γR * g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
      ((gl2ZRawAct γ p.1).2 : ℝ) * g 0 1 + ((gl2ZRawAct γ p.1).1 : ℝ) * g 1 1 := by
    simp [γR, gl2ZRawAct, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hterm : gl2EisensteinTerm γ₁ γ₂ ((γR * g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
      p.1.2 p.1.1 = gl2EisensteinTerm γ₁ γ₂ g (gl2ZRawAct γ p.1).2 (gl2ZRawAct γ p.1).1 := by
    rw [gl2EisensteinTerm_def, gl2EisensteinTerm_def, hdet, hr0, hr1]
  rw [hterm]
  change _ = gl2EisensteinTerm γ₁ γ₂ g
    (normalizePrimitive (gl2ZRawAct γ p.1)).2 (normalizePrimitive (gl2ZRawAct γ p.1)).1
  unfold normalizePrimitive
  split_ifs with h
  · rfl
  · exact (gl2EisensteinTerm_neg γ₁ γ₂ g _ _).symm

/-- Left invariance of `gl2Eisenstein` under the `GL₂(ℤ)` generator `T`. -/
theorem gl2Eisenstein_gl2ZGenT_mul (γ₁ γ₂ : ℂ) (g : GL (Fin 2) ℝ) :
    gl2Eisenstein γ₁ γ₂ (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) gl2ZGenT * g) =
      gl2Eisenstein γ₁ γ₂ g := gl2Eisenstein_gl2Z_mul γ₁ γ₂ gl2ZGenT g

/-- Left invariance of `gl2Eisenstein` under the `GL₂(ℤ)` generator `S`. -/
theorem gl2Eisenstein_gl2ZGenS_mul (γ₁ γ₂ : ℂ) (g : GL (Fin 2) ℝ) :
    gl2Eisenstein γ₁ γ₂ (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) gl2ZGenS * g) =
      gl2Eisenstein γ₁ γ₂ g := gl2Eisenstein_gl2Z_mul γ₁ γ₂ gl2ZGenS g

/-- Left invariance of `gl2Eisenstein` under the `GL₂(ℤ)` generator `R`. -/
theorem gl2Eisenstein_gl2ZGenR_mul (γ₁ γ₂ : ℂ) (g : GL (Fin 2) ℝ) :
    gl2Eisenstein γ₁ γ₂ (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) gl2ZGenR * g) =
      gl2Eisenstein γ₁ γ₂ g := gl2Eisenstein_gl2Z_mul γ₁ γ₂ gl2ZGenR g

/-- Non-vacuity check: at `γ₁ = 2 * I`, `γ₂ = 0`, `g = 1`, every Eisenstein summand is positive
real and the cusp term `(1, 0)` contributes `1`, so `1 ≤ (gl2Eisenstein (2 * I) 0 1).re`. -/
theorem gl2Eisenstein_pos_of_imag :
    1 ≤ (gl2Eisenstein (2 * Complex.I) 0 1).re := by
  have him : 1 < (2 * Complex.I - (0 : ℂ)).im := by simp
  have hsum := summable_gl2EisensteinTerm (2 * Complex.I) 0 him 1
  set r : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 } → ℝ :=
    fun p ↦ ((p.1.2 : ℝ) ^ 2 + (p.1.1 : ℝ) ^ 2) ^ (-3 / 2 : ℝ)
  have hterm_eq : ∀ p, ((r p : ℝ) : ℂ) =
      gl2EisensteinTerm (2 * Complex.I) 0 1 p.1.2 p.1.1 := by
    intro p
    have hexp : (Complex.I * (2 * Complex.I - 0) - 1) / 2 = ((-3 / 2 : ℝ) : ℂ) := by
      calc
        _ = (-3 : ℂ) / 2 := by linear_combination 1 * Complex.I_sq
        _ = ((-3 / 2 : ℝ) : ℂ) := by push_cast; ring
    have hnonneg : 0 ≤ (p.1.2 : ℝ) ^ 2 + (p.1.1 : ℝ) ^ 2 := by positivity
    simp only [gl2EisensteinTerm, Matrix.det_one, abs_one, Complex.ofReal_one,
      Complex.one_cpow, one_mul, Matrix.one_apply_eq, Matrix.one_apply_ne, Fin.isValue, ne_eq,
      zero_ne_one, not_false_eq_true, one_ne_zero, mul_one, mul_zero, add_zero, zero_add, hexp,
      ← Complex.ofReal_cpow hnonneg, r]
  have hhas_real : HasSum r (gl2Eisenstein (2 * Complex.I) 0 1).re := by
    rw [gl2Eisenstein_def]
    simpa [Function.comp_def, Complex.reCLM_apply, ← hterm_eq] using
      hsum.hasSum.map Complex.reCLM Complex.reCLM.continuous
  let p₀ : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 } := ⟨(1, 0), isPrimitiveRep_one_zero⟩
  have hp₀ : r p₀ = 1 := by simp [r, p₀]
  rw [← hhas_real.tsum_eq, ← hp₀]
  simpa using hhas_real.summable.sum_le_tsum {p₀}
    (fun p _ ↦ Real.rpow_nonneg (by positivity) _)

/-- Non-vanishing sanity check: `gl2Eisenstein (2 * I) 0 1 ≠ 0`. -/
theorem gl2Eisenstein_ne_zero_of_imag : gl2Eisenstein (2 * Complex.I) 0 1 ≠ 0 := by
  intro h0
  have hre := gl2Eisenstein_pos_of_imag
  rw [h0, Complex.zero_re] at hre
  linarith

/-! ### 5. Upper-half-plane coordinates `g(τ, t)` and Proposition 3.2 (eq. (3.36)–(3.42)) -/

/-- Upper-half-plane coset representative `g(τ, t) = √t / √τ.im • [[τ.im, τ.re], [0, 1]]`
in `GL (Fin 2) ℝ` for `τ : UpperHalfPlane` and `0 < t` (eq. (3.36)). -/
noncomputable def upperHalfPlaneRep (τ : UpperHalfPlane) (t : ℝ) (ht : 0 < t) : GL (Fin 2) ℝ where
  val := (Real.sqrt t / Real.sqrt τ.im) • Matrix.of ![![τ.im, τ.re], ![0, 1]]
  inv := (Real.sqrt t * Real.sqrt τ.im)⁻¹ • Matrix.of ![![1, -τ.re], ![0, τ.im]]
  val_inv := by
    have ht_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have him_ne : Real.sqrt τ.im ≠ 0 := (Real.sqrt_pos.mpr τ.im_pos).ne'
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp [ht_ne, him_ne]; simp [Real.sq_sqrt τ.im_pos.le]
    · ring
    · field_simp [ht_ne, him_ne]; simp [Real.sq_sqrt τ.im_pos.le]
  inv_val := by
    have ht_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have him_ne : Real.sqrt τ.im ≠ 0 := (Real.sqrt_pos.mpr τ.im_pos).ne'
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp [ht_ne, him_ne]; simp [Real.sq_sqrt τ.im_pos.le]
    · ring
    · field_simp [ht_ne, him_ne]; simp [Real.sq_sqrt τ.im_pos.le]

/-- Matrix entries of `upperHalfPlaneRep τ t ht`. -/
@[simp] theorem upperHalfPlaneRep_coe (τ : UpperHalfPlane) (t : ℝ) (ht : 0 < t) :
    (upperHalfPlaneRep τ t ht : Matrix (Fin 2) (Fin 2) ℝ) =
      (Real.sqrt t / Real.sqrt τ.im) • Matrix.of ![![τ.im, τ.re], ![0, 1]] := rfl

/-- Determinant of `upperHalfPlaneRep τ t ht` equals `t`. -/
theorem upperHalfPlaneRep_det (τ : UpperHalfPlane) (t : ℝ) (ht : 0 < t) :
    (upperHalfPlaneRep τ t ht : Matrix (Fin 2) (Fin 2) ℝ).det = t := by
  rw [upperHalfPlaneRep_coe, Matrix.det_fin_two]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.isValue]
  calc _ = Real.sqrt t ^ 2 * (τ.im / Real.sqrt τ.im ^ 2) := by ring
    _ = t * (τ.im / τ.im) := by rw [Real.sq_sqrt ht.le, Real.sq_sqrt τ.im_pos.le]
    _ = t := by rw [div_self τ.im_ne_zero, mul_one]

private lemma gl2EisensteinTerm_upperHalfPlaneRep (γ₁ γ₂ : ℂ) (τ : UpperHalfPlane) (t : ℝ)
    (ht : 0 < t) (p : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 }) :
    gl2EisensteinTerm γ₁ γ₂ (upperHalfPlaneRep τ t ht) p.1.2 p.1.1 =
      (t : ℂ) ^ (Complex.I * (γ₁ + γ₂) / 2) *
        (((τ.im : ℂ) ^ ((Complex.I * (γ₂ - γ₁) + 1) / 2)) /
          ((‖(p.1.1 : ℂ) + (p.1.2 : ℂ) * (τ : ℂ)‖ : ℝ) : ℂ) ^
            (Complex.I * (γ₂ - γ₁) + 1)) := by
  set m : ℤ := p.1.1; set n : ℤ := p.1.2
  set s : ℂ := (Complex.I * (γ₁ - γ₂) - 1) / 2
  set R : ℝ := ‖(m : ℂ) + (n : ℂ) * (τ : ℂ)‖
  have hR_pos : 0 < R := by
    rw [norm_pos_iff]; intro h0
    have him0 : ((m : ℂ) + (n : ℂ) * (τ : ℂ)).im = 0 := by rw [h0, Complex.zero_im]
    simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re,
      UpperHalfPlane.coe_im, zero_mul, add_zero, zero_add] at him0
    have hn0 : n = 0 :=
      (mul_eq_zero.mp him0).elim Int.cast_eq_zero.mp fun h ↦ absurd h τ.im_ne_zero
    have hm0 : m = 0 := by simpa [hn0] using h0
    have hgcd : Int.gcd m n = 1 := p.2.1
    rw [hm0, hn0] at hgcd; simp at hgcd
  have hR_sq : ((n : ℝ) * (Real.sqrt t / Real.sqrt τ.im * τ.im)) ^ 2 +
      ((n : ℝ) * (Real.sqrt t / Real.sqrt τ.im * τ.re) +
        (m : ℝ) * (Real.sqrt t / Real.sqrt τ.im)) ^ 2 = (t / τ.im) * R ^ 2 := by
    have hR2 : R ^ 2 = ((m : ℝ) + (n : ℝ) * τ.re) ^ 2 + ((n : ℝ) * τ.im) ^ 2 := by
      dsimp only [R]; rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    rw [hR2]
    calc _ = (Real.sqrt t ^ 2 / Real.sqrt τ.im ^ 2) *
            (((m : ℝ) + (n : ℝ) * τ.re) ^ 2 + ((n : ℝ) * τ.im) ^ 2) := by ring
      _ = (t / τ.im) * (((m : ℝ) + (n : ℝ) * τ.re) ^ 2 + ((n : ℝ) * τ.im) ^ 2) := by
          rw [Real.sq_sqrt ht.le, Real.sq_sqrt τ.im_pos.le]
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have ht_exp : (Complex.I * γ₂ + 1 / 2) + s = Complex.I * (γ₁ + γ₂) / 2 := by dsimp [s]; ring
  have hneg_s : -s = (Complex.I * (γ₂ - γ₁) + 1) / 2 := by dsimp [s]; ring
  have htwo_neg_s : -(2 * s) = Complex.I * (γ₂ - γ₁) + 1 := by dsimp [s]; ring
  rw [gl2EisensteinTerm_def, upperHalfPlaneRep_det, abs_of_pos ht, upperHalfPlaneRep_coe]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.isValue, mul_one, mul_zero, add_zero]
  change (t : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
      ((((n : ℝ) * (Real.sqrt t / Real.sqrt τ.im * τ.im)) ^ 2 +
        ((n : ℝ) * (Real.sqrt t / Real.sqrt τ.im * τ.re) +
          (m : ℝ) * (Real.sqrt t / Real.sqrt τ.im)) ^ 2 : ℝ) : ℂ) ^ s = _
  rw [hR_sq, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (div_nonneg ht.le τ.im_pos.le) (sq_nonneg _),
    Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg ht.le τ.im_pos.le]
  have hR_pow : ((R ^ 2 : ℝ) : ℂ) ^ s = (((R : ℂ) ^ (Complex.I * (γ₂ - γ₁) + 1)))⁻¹ := by
    rw [show s = (2 * s) / 2 by ring, ofReal_sq_cpow_div_two_of_nonneg hR_pos.le (2 * s),
      ← htwo_neg_s, Complex.cpow_neg, inv_inv]
  have him_pow : ((τ.im : ℂ) ^ s)⁻¹ = (τ.im : ℂ) ^ ((Complex.I * (γ₂ - γ₁) + 1) / 2) := by
    rw [← Complex.cpow_neg, hneg_s]
  calc (t : ℂ) ^ (Complex.I * γ₂ + 1 / 2) * (((t : ℂ) ^ s / (τ.im : ℂ) ^ s) * ((R ^ 2 : ℝ) : ℂ) ^ s)
      = ((t : ℂ) ^ (Complex.I * γ₂ + 1 / 2) * (t : ℂ) ^ s) *
          (((τ.im : ℂ) ^ s)⁻¹ * ((R ^ 2 : ℝ) : ℂ) ^ s) := by ring
    _ = _ := by rw [← Complex.cpow_add _ _ ht_ne, ht_exp, him_pow, hR_pow, ← div_eq_mul_inv]

/-- Evaluation of the `GL₂`-Eisenstein function on upper-half-plane coordinates `g(τ, t)`
(eq. (3.38)). -/
theorem gl2Eisenstein_upperHalfPlaneRep (γ₁ γ₂ : ℂ) (τ : UpperHalfPlane) (t : ℝ) (ht : 0 < t) :
    gl2Eisenstein γ₁ γ₂ (upperHalfPlaneRep τ t ht) =
      (t : ℂ) ^ (Complex.I * (γ₁ + γ₂) / 2) *
        ∑' p : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 },
          ((τ.im : ℂ) ^ ((Complex.I * (γ₂ - γ₁) + 1) / 2)) /
            ((‖(p.1.1 : ℂ) + (p.1.2 : ℂ) * (τ : ℂ)‖ : ℝ) : ℂ) ^
              (Complex.I * (γ₂ - γ₁) + 1) := by
  rw [gl2Eisenstein_def, ← tsum_mul_left]
  exact tsum_congr (gl2EisensteinTerm_upperHalfPlaneRep γ₁ γ₂ τ t ht)

/-- Complex fractional linear action of an integer matrix `α` on `τ : UpperHalfPlane`,
given by `gl2MobiusC α τ = (α 0 1 + τ * α 1 1) / (α 0 0 + τ * α 1 0)` (eq. (3.41)). -/
noncomputable def gl2MobiusC (α : Matrix (Fin 2) (Fin 2) ℤ) (τ : UpperHalfPlane) : ℂ :=
  ((α 0 1 : ℂ) + (τ : ℂ) * (α 1 1 : ℂ)) / ((α 0 0 : ℂ) + (τ : ℂ) * (α 1 0 : ℂ))

/-- Unfolding lemma for `gl2MobiusC`. -/
theorem gl2MobiusC_def (α : Matrix (Fin 2) (Fin 2) ℤ) (τ : UpperHalfPlane) :
    gl2MobiusC α τ =
      ((α 0 1 : ℂ) + (τ : ℂ) * (α 1 1 : ℂ)) / ((α 0 0 : ℂ) + (τ : ℂ) * (α 1 0 : ℂ)) := rfl

/-- Imaginary part of `gl2MobiusC α τ` for `α : GL (Fin 2) ℤ` (eq. (3.42)). -/
theorem im_gl2MobiusC (α : GL (Fin 2) ℤ) (τ : UpperHalfPlane) :
    (gl2MobiusC α τ).im =
      ((α : Matrix (Fin 2) (Fin 2) ℤ).det : ℝ) * τ.im /
        ‖(α 0 0 : ℂ) + (τ : ℂ) * (α 1 0 : ℂ)‖ ^ 2 := by
  rw [gl2MobiusC_def, Complex.div_im, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re,
    UpperHalfPlane.coe_im, mul_zero, zero_add, Complex.add_re, Complex.mul_re,
    UpperHalfPlane.coe_re, sub_zero, ← sub_div, Matrix.det_fin_two, Int.cast_sub, Int.cast_mul]
  congr 1; ring

/-- Absolute value of the imaginary part of `gl2MobiusC α τ` for `α : GL (Fin 2) ℤ`. -/
theorem abs_im_gl2MobiusC (α : GL (Fin 2) ℤ) (τ : UpperHalfPlane) :
    |(gl2MobiusC α τ).im| = τ.im / ‖(α 0 0 : ℂ) + (τ : ℂ) * (α 1 0 : ℂ)‖ ^ 2 := by
  rw [im_gl2MobiusC, abs_div, abs_mul, ← Int.cast_abs, gl2Z_det_abs_eq_one α, Int.cast_one,
    one_mul, abs_of_pos τ.im_pos, abs_of_nonneg (sq_nonneg _)]

/-- Canonical lift of a primitive pair `p = (m, n)` to an element of `GL (Fin 2) ℤ` with first
column `(m, n)`, constructed explicitly via Bézout's identity. -/
def primitiveColRep (p : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 }) : GL (Fin 2) ℤ where
  val := Matrix.of ![![p.1.1, -Int.gcdB p.1.1 p.1.2], ![p.1.2, Int.gcdA p.1.1 p.1.2]]
  inv := Matrix.of ![![Int.gcdA p.1.1 p.1.2, Int.gcdB p.1.1 p.1.2], ![-p.1.2, p.1.1]]
  val_inv := by
    have hbez : p.1.1 * Int.gcdA p.1.1 p.1.2 + p.1.2 * Int.gcdB p.1.1 p.1.2 = 1 := by
      rw [← Int.gcd_eq_gcd_ab p.1.1 p.1.2, p.2.1]; rfl
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [hbez]
  inv_val := by
    have hbez : p.1.1 * Int.gcdA p.1.1 p.1.2 + p.1.2 * Int.gcdB p.1.1 p.1.2 = 1 := by
      rw [← Int.gcd_eq_gcd_ab p.1.1 p.1.2, p.2.1]; rfl
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [hbez]

/-- First-column entries of `primitiveColRep p`. -/
@[simp] theorem primitiveColRep_entries (p : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 }) :
    primitiveColRep p 0 0 = p.1.1 ∧ primitiveColRep p 1 0 = p.1.2 := ⟨rfl, rfl⟩

/-- Every `primitiveColRep p` has determinant `1`. -/
@[simp] theorem primitiveColRep_det (p : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 }) :
    (primitiveColRep p : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
  have hbez : p.1.1 * Int.gcdA p.1.1 p.1.2 + p.1.2 * Int.gcdB p.1.1 p.1.2 = 1 := by
    rw [← Int.gcd_eq_gcd_ab p.1.1 p.1.2, p.2.1]; rfl
  simp only [primitiveColRep, Matrix.det_fin_two_of]; linarith

private lemma abs_im_gl2MobiusC_cpow_eq (γ₁ γ₂ : ℂ) (τ : UpperHalfPlane)
    (rep : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 } → GL (Fin 2) ℤ)
    (hrep : ∀ p, rep p 0 0 = p.1.1 ∧ rep p 1 0 = p.1.2)
    (p : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 }) :
    ((τ.im : ℂ) ^ ((Complex.I * (γ₂ - γ₁) + 1) / 2)) /
        ((‖(p.1.1 : ℂ) + (p.1.2 : ℂ) * (τ : ℂ)‖ : ℝ) : ℂ) ^ (Complex.I * (γ₂ - γ₁) + 1) =
      ((|(gl2MobiusC (rep p) τ).im| : ℝ) : ℂ) ^ ((Complex.I * (γ₂ - γ₁) + 1) / 2) := by
  set w : ℂ := (Complex.I * (γ₂ - γ₁) + 1) / 2
  set A : ℝ := ‖(p.1.1 : ℂ) + (p.1.2 : ℂ) * (τ : ℂ)‖
  have him_eq : |(gl2MobiusC (rep p) τ).im| = τ.im / A ^ 2 := by
    rw [abs_im_gl2MobiusC (rep p) τ]
    have h00 : (rep p 0 0 : ℂ) = (p.1.1 : ℂ) := by rw [(hrep p).1]
    have h10 : (rep p 1 0 : ℂ) = (p.1.2 : ℂ) := by rw [(hrep p).2]
    change τ.im / ‖((rep p 0 0 : ℤ) : ℂ) + (τ : ℂ) * ((rep p 1 0 : ℤ) : ℂ)‖ ^ 2 = τ.im / A ^ 2
    rw [h00, h10, mul_comm (τ : ℂ)]
  rw [him_eq, Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg τ.im_pos.le (sq_nonneg _)]
  have hw2 : 2 * w = Complex.I * (γ₂ - γ₁) + 1 := by dsimp only [w]; ring
  rw [show w = (2 * w) / 2 by ring, ofReal_sq_cpow_div_two_of_nonneg (norm_nonneg _) (2 * w), hw2]

/-- `GL₂(ℤ)`-invariant upper-half-plane presentation of the `GL₂`-Eisenstein function
(Proposition 3.2, eq. (3.40)): for any choice of `rep p ∈ GL₂(ℤ)` with first column
`(p.1.1, p.1.2)`, `Φ_γ(τ, t)` is expressed in terms of `|Im (rep p · τ)|`. -/
theorem gl2Eisenstein_upperHalfPlaneRep_eq_im (γ₁ γ₂ : ℂ) (τ : UpperHalfPlane) (t : ℝ)
    (ht : 0 < t)
    (rep : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 } → GL (Fin 2) ℤ)
    (hrep : ∀ p, rep p 0 0 = p.1.1 ∧ rep p 1 0 = p.1.2) :
    gl2Eisenstein γ₁ γ₂ (upperHalfPlaneRep τ t ht) =
      (t : ℂ) ^ (Complex.I * (γ₁ + γ₂) / 2) *
        ∑' p : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 },
          ((|(gl2MobiusC (rep p) τ).im| : ℝ) : ℂ) ^ ((Complex.I * (γ₂ - γ₁) + 1) / 2) := by
  rw [gl2Eisenstein_upperHalfPlaneRep γ₁ γ₂ τ t ht]
  congr 1; exact tsum_congr (abs_im_gl2MobiusC_cpow_eq γ₁ γ₂ τ rep hrep)

/-- Literal Proposition 3.2 upper-half-plane presentation (`\label{EisenInv}`, eq. (3.40))
for `SL₂(ℤ)` representatives: when `det (rep p) = 1` for all `p` (in particular for
`primitiveColRep`), `Im (rep p · τ) > 0` and no absolute value is needed. -/
theorem gl2Eisenstein_upperHalfPlaneRep_eq_im_of_det_one (γ₁ γ₂ : ℂ) (τ : UpperHalfPlane)
    (t : ℝ) (ht : 0 < t)
    (rep : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 } → GL (Fin 2) ℤ)
    (hrep : ∀ p, rep p 0 0 = p.1.1 ∧ rep p 1 0 = p.1.2)
    (hdet : ∀ p, (rep p : Matrix (Fin 2) (Fin 2) ℤ).det = 1) :
    gl2Eisenstein γ₁ γ₂ (upperHalfPlaneRep τ t ht) =
      (t : ℂ) ^ (Complex.I * (γ₁ + γ₂) / 2) *
        ∑' p : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 },
          ((gl2MobiusC (rep p) τ).im : ℂ) ^ ((Complex.I * (γ₂ - γ₁) + 1) / 2) := by
  rw [gl2Eisenstein_upperHalfPlaneRep_eq_im γ₁ γ₂ τ t ht rep hrep]
  congr 1; refine tsum_congr fun p ↦ ?_
  have him_nn : 0 ≤ (gl2MobiusC (rep p) τ).im := by
    rw [im_gl2MobiusC, hdet p, Int.cast_one, one_mul]; exact div_nonneg τ.im_pos.le (sq_nonneg _)
  rw [abs_of_nonneg him_nn]

/-- `GL₂(ℤ)` column-representative family agreeing with `primitiveColRep` except at `(0, 1)`,
where it uses the determinant-`-1` swap matrix `[[0, 1], [1, 0]]` (`gl2ZGenS`). -/
def swapCuspColRep (p : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 }) : GL (Fin 2) ℤ :=
  if p.1 = (0, 1) then gl2ZGenS else primitiveColRep p

/-- Unfolding lemma for `swapCuspColRep`. -/
theorem swapCuspColRep_def (p : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 }) :
    swapCuspColRep p = if p.1 = (0, 1) then gl2ZGenS else primitiveColRep p := rfl

/-- Every `swapCuspColRep p` has first column `(p.1.1, p.1.2)`. -/
@[simp] theorem swapCuspColRep_entries (p : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 }) :
    swapCuspColRep p 0 0 = p.1.1 ∧ swapCuspColRep p 1 0 = p.1.2 := by
  rw [swapCuspColRep_def]; split_ifs with hp
  · rw [Prod.ext_iff] at hp; simp [hp.1, hp.2]
  · exact primitiveColRep_entries p

/-- Counterexample to the literal Proposition 3.2 display (`HBGL2Qv2.tex:1445-1452`,
`\label{EisenInv}`, eq. (3.40)) over general `GL₂(ℤ) / B(ℤ)` representatives: using the
determinant-`-1` swap matrix at `(0, 1)` makes `(Im (α · i))^{(i(γ₂ - γ₁) + 1)/2}` evaluate to
`(-1)^{3/2} = -i ≠ 1` at the in-domain parameter `γ₁ = 3i`, `γ₂ = i`, `τ = i`, `t = 1`. -/
theorem literal_prop32_swap_cusp_ne :
    ((1 : ℝ) : ℂ) ^ (Complex.I * ((3 * Complex.I) + Complex.I) / 2) *
        (∑' p : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 },
          (((gl2MobiusC (swapCuspColRep p) UpperHalfPlane.I).im : ℝ) : ℂ) ^
            ((Complex.I * (Complex.I - 3 * Complex.I) + 1) / 2)) ≠
      gl2Eisenstein (3 * Complex.I) Complex.I
        (upperHalfPlaneRep UpperHalfPlane.I 1 zero_lt_one) := by
  set p₀ : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 } := ⟨(0, 1), ⟨by decide, Or.inl zero_lt_one⟩⟩
  set w : ℂ := (Complex.I * (Complex.I - 3 * Complex.I) + 1) / 2
  have hw : w = (3 / 2 : ℂ) := by dsimp only [w]; linear_combination -Complex.I_sq
  set f : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 } → ℂ := fun p ↦
    (((gl2MobiusC (swapCuspColRep p) UpperHalfPlane.I).im : ℝ) : ℂ) ^ w
  set g : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 } → ℂ := fun p ↦
    ((|(gl2MobiusC (swapCuspColRep p) UpperHalfPlane.I).im| : ℝ) : ℂ) ^ w
  have hg_term : ∀ p, g p = gl2EisensteinTerm (3 * Complex.I) Complex.I
      (upperHalfPlaneRep UpperHalfPlane.I 1 zero_lt_one) p.1.2 p.1.1 := fun p ↦ by
    rw [gl2EisensteinTerm_upperHalfPlaneRep, Complex.ofReal_one, Complex.one_cpow, one_mul]
    exact (abs_im_gl2MobiusC_cpow_eq (3 * Complex.I) Complex.I UpperHalfPlane.I
      swapCuspColRep swapCuspColRep_entries p).symm
  have hg_sum : Summable g :=
    (summable_gl2EisensteinTerm (3 * Complex.I) Complex.I (by simp; norm_num)
      (upperHalfPlaneRep UpperHalfPlane.I 1 zero_lt_one)).congr fun p ↦ (hg_term p).symm
  have hdiff_zero : ∀ p, p ≠ p₀ → f p - g p = 0 := fun p hp ↦ by
    have hp1 : p.1 ≠ (0, 1) := fun h ↦ hp (Subtype.ext h)
    have him_nn : 0 ≤ (gl2MobiusC (swapCuspColRep p) UpperHalfPlane.I).im := by
      rw [im_gl2MobiusC, swapCuspColRep_def, ite_eq_right hp1, primitiveColRep_det, Int.cast_one,
        one_mul]
      exact div_nonneg UpperHalfPlane.I.im_pos.le (sq_nonneg _)
    simp only [f, g, abs_of_nonneg him_nn, sub_self]
  have htsum_eq : ∑' p, f p = ∑' p, g p + (f p₀ - g p₀) := by
    have hadd := hg_sum.hasSum.add (hasSum_single p₀ hdiff_zero)
    simpa only [add_sub_cancel] using hadd.tsum_eq
  rw [gl2Eisenstein_upperHalfPlaneRep_eq_im (3 * Complex.I) Complex.I UpperHalfPlane.I 1
    zero_lt_one swapCuspColRep swapCuspColRep_entries]
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul]
  change ∑' p, f p ≠ ∑' p, g p
  intro heq
  have hp0_eq : f p₀ = g p₀ := by linear_combination heq - htsum_eq
  have him_p0 : (gl2MobiusC (swapCuspColRep p₀) UpperHalfPlane.I).im = -1 := by
    have h0 : swapCuspColRep p₀ = gl2ZGenS := ite_eq_left rfl
    have hc : gl2MobiusC gl2ZGenS UpperHalfPlane.I = -Complex.I := by
      rw [gl2MobiusC_def]
      change (((1 : ℤ) : ℂ) + Complex.I * ((0 : ℤ) : ℂ)) /
        (((0 : ℤ) : ℂ) + Complex.I * ((1 : ℤ) : ℂ)) = -Complex.I
      simp
    rw [h0, hc, Complex.neg_im, Complex.I_im]
  have hneg1 : ((-1 : ℝ) : ℂ) ^ (3 / 2 : ℂ) = 1 := by simpa [f, g, him_p0, hw] using hp0_eq
  have hsq : (((-1 : ℝ) : ℂ) ^ (3 / 2 : ℂ)) ^ (2 : ℕ) = -1 := by
    have hne : ((-1 : ℝ) : ℂ) ≠ 0 := by norm_num
    rw [Complex.cpow_def_of_ne_zero hne, ← Complex.exp_nat_mul,
      show (2 : ℕ) * (Complex.log ((-1 : ℝ) : ℂ) * (3 / 2 : ℂ)) =
        (3 : ℕ) * Complex.log ((-1 : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_nat_mul, Complex.exp_log hne]
    norm_num
  rw [hneg1, one_pow] at hsq
  norm_num at hsq

end HeckeBaxter
end Papers.arxiv_2507_09979
