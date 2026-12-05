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

public import Papers.arxiv_2507_09979.GL2HaarMeasure
public import Papers.arxiv_2507_09979.GL2ZDistContinuity

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Smooth Principal Series Vectors and Finite-Order Distribution Differentiation

This module develops the smooth test-function space `HeckeBaxter.IsSmoothPrincipalSeries γ₁ γ₂`
corresponding to $\mathcal{V}_\gamma^{(t)}$ in Section 3 of Anton A. Gerasimov, Dmitry R. Lebedev,
and Sergey V. Oblezin, *Global $\mathrm{GL}_2$ Hecke-Baxter operator* (`arXiv:2507.09979v2`),
the finite-order $C^k(O_2(\mathbb{R}))$ tempered-distribution continuity predicate
`HeckeBaxter.IsSmoothPSBounded`, global continuity and right-translation invariance in
$\mathcal{V}_\gamma^{(t)}$, and differentiation along smooth families under finite-order
distributions. All declarations are verified under standard Lean axioms.

## Main declarations

- `HeckeBaxter.IsSmoothPrincipalSeries`: smooth principal series test space
  $\mathcal{V}_\gamma^{(t)}$.
- `HeckeBaxter.IsSmoothPrincipalSeries.continuous`,
  `HeckeBaxter.contDiffOn_comp_isSmoothPrincipalSeries`,
  `HeckeBaxter.isSmoothPrincipalSeries_right_mul`: continuity and smooth transfer along smooth
  maps into $\mathrm{GL}_2(\mathbb{R})$.
- `HeckeBaxter.IsSmoothPSBounded`, `HeckeBaxter.gl2ZDist_finiteOrder_bound`: finite-order
  $C^k(O_2(\mathbb{R}))$ continuity and order-0 bound for `gl2ZDist`.
- `HeckeBaxter.smoothPS_hasDerivAt_param`: differentiation of finite-order distributions along
  smooth families in $\mathcal{V}_\gamma^{(t)}$.

## Source correspondence

- `HBGL2Qv2.tex` (`arXiv:2507.09979v2`):
  - Section 3 (`HBGL2Qv2.tex:1095-1107, 1119-1142`, `\label{SphVect2}`): rigged Hilbert space
    test functions $\mathcal{V}_\gamma^{(t)}$ and finite-order dual distributions
    $\mathcal{V}_{\bar\gamma}^{(g)}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_09979
namespace HeckeBaxter

open Matrix Filter
open scoped Topology

/-! ### 1. Smooth principal series vectors `IsSmoothPrincipalSeries` and `O₂(ℝ)` identities -/

/-- Smooth test-function space
$\mathcal{V}_\gamma^{(t)} \subset \mathrm{Ind}_B^{\mathrm{GL}_2(\mathbb{R})} \chi_\gamma^B$:
principal series vectors whose restriction to $\mathrm{SO}_2(\mathbb{R})$ (`θ ↦ F (rotO2 false θ)`)
is $C^\infty$. -/
@[expose] def IsSmoothPrincipalSeries (γ₁ γ₂ : ℂ) (F : GL (Fin 2) ℝ → ℂ) : Prop :=
  IsInPrincipalSeries γ₁ γ₂ F ∧ ContDiff ℝ ⊤ (fun θ : ℝ ↦ F (rotO2 false θ))

/-- Unfolding lemma for `IsSmoothPrincipalSeries`. -/
theorem isSmoothPrincipalSeries_iff (γ₁ γ₂ : ℂ) (F : GL (Fin 2) ℝ → ℂ) :
    IsSmoothPrincipalSeries γ₁ γ₂ F ↔
      IsInPrincipalSeries γ₁ γ₂ F ∧ ContDiff ℝ ⊤ (fun θ : ℝ ↦ F (rotO2 false θ)) :=
  Iff.rfl

/-- Zero lies in `IsSmoothPrincipalSeries γ₁ γ₂`. -/
theorem isSmoothPrincipalSeries_zero (γ₁ γ₂ : ℂ) :
    IsSmoothPrincipalSeries γ₁ γ₂ (0 : GL (Fin 2) ℝ → ℂ) :=
  ⟨fun _ _ _ ↦ by simp, contDiff_const⟩

/-- Addition preserves `IsSmoothPrincipalSeries γ₁ γ₂`. -/
theorem isSmoothPrincipalSeries_add {γ₁ γ₂ : ℂ} {F₁ F₂ : GL (Fin 2) ℝ → ℂ}
    (hF₁ : IsSmoothPrincipalSeries γ₁ γ₂ F₁) (hF₂ : IsSmoothPrincipalSeries γ₁ γ₂ F₂) :
    IsSmoothPrincipalSeries γ₁ γ₂ (F₁ + F₂) :=
  ⟨isInPrincipalSeries_add hF₁.1 hF₂.1, hF₁.2.add hF₂.2⟩

/-- Negation preserves `IsSmoothPrincipalSeries γ₁ γ₂`. -/
theorem isSmoothPrincipalSeries_neg {γ₁ γ₂ : ℂ} {F : GL (Fin 2) ℝ → ℂ}
    (hF : IsSmoothPrincipalSeries γ₁ γ₂ F) : IsSmoothPrincipalSeries γ₁ γ₂ (-F) :=
  ⟨fun b hb g ↦ by simp [hF.1 b hb g], hF.2.neg⟩

/-- Subtraction preserves `IsSmoothPrincipalSeries γ₁ γ₂`. -/
theorem isSmoothPrincipalSeries_sub {γ₁ γ₂ : ℂ} {F₁ F₂ : GL (Fin 2) ℝ → ℂ}
    (hF₁ : IsSmoothPrincipalSeries γ₁ γ₂ F₁) (hF₂ : IsSmoothPrincipalSeries γ₁ γ₂ F₂) :
    IsSmoothPrincipalSeries γ₁ γ₂ (F₁ - F₂) :=
  ⟨fun b hb g ↦ by simp [hF₁.1 b hb g, hF₂.1 b hb g, mul_sub], hF₁.2.sub hF₂.2⟩

/-- Scalar multiplication preserves `IsSmoothPrincipalSeries γ₁ γ₂`. -/
theorem isSmoothPrincipalSeries_smul {γ₁ γ₂ : ℂ} (a : ℂ) {F : GL (Fin 2) ℝ → ℂ}
    (hF : IsSmoothPrincipalSeries γ₁ γ₂ F) : IsSmoothPrincipalSeries γ₁ γ₂ (a • F) :=
  ⟨isInPrincipalSeries_smul a hF.1, hF.2.const_smul a⟩

/-- Finite sums preserve `IsSmoothPrincipalSeries γ₁ γ₂`. -/
theorem isSmoothPrincipalSeries_sum {ι : Type*} (γ₁ γ₂ : ℂ) (s : Finset ι)
    (f : ι → GL (Fin 2) ℝ → ℂ) (hf : ∀ i ∈ s, IsSmoothPrincipalSeries γ₁ γ₂ (f i)) :
    IsSmoothPrincipalSeries γ₁ γ₂ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSmoothPrincipalSeries_zero γ₁ γ₂
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact isSmoothPrincipalSeries_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- The spherical vector `sphericalInduced γ₁ γ₂` belongs to `IsSmoothPrincipalSeries γ₁ γ₂`. -/
theorem isSmoothPrincipalSeries_sphericalInduced (γ₁ γ₂ : ℂ) :
    IsSmoothPrincipalSeries γ₁ γ₂ (sphericalInduced γ₁ γ₂) := by
  refine ⟨isInPrincipalSeries_sphericalInduced γ₁ γ₂, ?_⟩
  have heq : (fun θ : ℝ ↦ sphericalInduced γ₁ γ₂ (rotO2 false θ)) = fun _ ↦ 1 := by
    ext θ
    simpa only [one_mul, sphericalInduced_one] using
      sphericalInduced_mul_orthogonal γ₁ γ₂ 1 (rotO2 false θ) (rotO2_mem_orthogonalGroup false θ)
  rw [heq]
  exact contDiff_const

/-- `rotO2 false 0 = 1`. -/
theorem rotO2_false_zero : rotO2 false 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotO2_false_coe]

/-- Group multiplication law `rotO2 false θ₁ * rotO2 false θ₂ = rotO2 false (θ₁ + θ₂)`. -/
theorem rotO2_false_add (θ₁ θ₂ : ℝ) :
    rotO2 false θ₁ * rotO2 false θ₂ = rotO2 false (θ₁ + θ₂) := by
  ext i j
  rw [Matrix.GeneralLinearGroup.coe_mul, rotO2_false_coe, rotO2_false_coe, rotO2_false_coe,
    Matrix.mul_fin_two]
  fin_cases i <;> fin_cases j <;> simp [Real.cos_add, Real.sin_add] <;> ring

/-- Inverse of `rotO2 false θ` is `rotO2 false (-θ)`. -/
theorem rotO2_false_inv (θ : ℝ) : (rotO2 false θ)⁻¹ = rotO2 false (-θ) := by
  apply inv_eq_of_mul_eq_one_right
  rw [rotO2_false_add, add_neg_cancel, rotO2_false_zero]

/-- Shift by `π`: `rotO2 false (θ + π) = (-1) * rotO2 false θ`. -/
theorem rotO2_false_add_pi (θ : ℝ) :
    rotO2 false (θ + Real.pi) = (-1 : GL (Fin 2) ℝ) * rotO2 false θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotO2_false_coe, Real.cos_add_pi, Real.sin_add_pi]

private def diagSignPosNegGL : GL (Fin 2) ℝ where
  val := Matrix.of ![![1, 0], ![0, -1]]
  inv := Matrix.of ![![1, 0], ![0, -1]]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma rotO2_true_eq_diag_mul (θ : ℝ) :
    rotO2 true θ = diagSignPosNegGL * rotO2 false (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagSignPosNegGL, rotO2_true_coe, rotO2_false_coe, Matrix.mul_apply, Fin.sum_univ_two]

/-- Any principal series vector is `π`-periodic in the `SO₂(ℝ)` angle `θ`. -/
theorem isInPrincipalSeries_rotO2_periodic {γ₁ γ₂ : ℂ} {F : GL (Fin 2) ℝ → ℂ}
    (hF : IsInPrincipalSeries γ₁ γ₂ F) :
    Function.Periodic (fun θ : ℝ ↦ F (rotO2 false θ)) Real.pi := fun θ ↦ by
  have hb01 : ((-1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by simp
  have hchar : borelChar γ₁ γ₂ (-1 : GL (Fin 2) ℝ) = 1 := by simp [borelChar_def]
  dsimp only
  rw [rotO2_false_add_pi, hF (-1) hb01 (rotO2 false θ), hchar, one_mul]

/-- Any principal series vector satisfies `F (rotO2 true θ) = F (rotO2 false (-θ))`. -/
theorem isInPrincipalSeries_rotO2_true_eq {γ₁ γ₂ : ℂ} {F : GL (Fin 2) ℝ → ℂ}
    (hF : IsInPrincipalSeries γ₁ γ₂ F) (θ : ℝ) :
    F (rotO2 true θ) = F (rotO2 false (-θ)) := by
  have hb01 : (diagSignPosNegGL : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := rfl
  have hchar : borelChar γ₁ γ₂ diagSignPosNegGL = 1 := by
    simp [borelChar_def, diagSignPosNegGL]
  rw [rotO2_true_eq_diag_mul, hF diagSignPosNegGL hb01 (rotO2 false (-θ)), hchar, one_mul]

/-- Every element of `O₂(ℝ)` (`Matrix.orthogonalGroup (Fin 2) ℝ`) equals `rotO2 false θ` or
`rotO2 true θ` for some `θ : ℝ`. -/
theorem orthogonal_eq_rotO2 {k : GL (Fin 2) ℝ}
    (hk : (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ) :
    ∃ (refl : Bool) (θ : ℝ), k = rotO2 refl θ := by
  set M : Matrix (Fin 2) (Fin 2) ℝ := (k : Matrix (Fin 2) (Fin 2) ℝ)
  obtain ⟨h00, _, h01⟩ := orthogonal_entries hk
  have hdet_sq : M.det ^ 2 = 1 := by
    have hmul : M * Mᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hk
    calc M.det ^ 2 = M.det * Mᵀ.det := by rw [Matrix.det_transpose, sq]
      _ = (M * Mᵀ).det := (Matrix.det_mul M Mᵀ).symm
      _ = 1 := by rw [hmul, Matrix.det_one]
  set z : ℂ := ⟨M 0 0, -M 0 1⟩
  have hz_norm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    dsimp only [z]
    rw [show M 0 0 * M 0 0 + -M 0 1 * -M 0 1 = M 0 0 ^ 2 + M 0 1 ^ 2 by ring, h00, Real.sqrt_one]
  set θ : ℝ := z.arg
  have hz_exp : Complex.exp ((θ : ℂ) * Complex.I) = z := by
    simpa [hz_norm] using Complex.norm_mul_exp_arg_mul_I z
  have hcos : Real.cos θ = M 0 0 := by
    have := congrArg Complex.re hz_exp
    simpa [Complex.exp_ofReal_mul_I_re, z] using this
  have hsin : Real.sin θ = -M 0 1 := by
    have := congrArg Complex.im hz_exp
    simpa [Complex.exp_ofReal_mul_I_im, z] using this
  have hM01 : M 0 1 = -Real.sin θ := by linarith
  have hdet_eq : M 0 0 * M 1 1 - M 0 1 * M 1 0 = M.det := (Matrix.det_fin_two M).symm
  have hm10 : M 1 0 = M.det * Real.sin θ := by
    have h1 : (M 0 0 ^ 2 + M 0 1 ^ 2) * M 1 0 =
        M 0 0 * (M 0 0 * M 1 0 + M 0 1 * M 1 1) -
          M 0 1 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by ring
    rw [h00, one_mul, h01, mul_zero, zero_sub, hdet_eq, hM01] at h1
    linarith
  have hm11 : M 1 1 = M.det * Real.cos θ := by
    have h1 : (M 0 0 ^ 2 + M 0 1 ^ 2) * M 1 1 =
        M 0 1 * (M 0 0 * M 1 0 + M 0 1 * M 1 1) +
          M 0 0 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by ring
    rw [h00, one_mul, h01, mul_zero, zero_add, hdet_eq] at h1
    rw [hcos]; linarith
  rcases sq_eq_one_iff.mp hdet_sq with hdet | hdet
  · refine ⟨false, θ, Units.ext ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, rotO2_false_coe, hcos, hM01, hm10, hm11, hdet]
  · refine ⟨true, -θ, Units.ext ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, rotO2_true_coe, hcos, hM01, hm10, hm11, hdet]

/-! ### 2. Local `arcsin` chart and smooth / continuous compositions -/

private lemma exists_unit_dir (a₀ b₀ : ℝ) (hab : 0 < a₀ ^ 2 + b₀ ^ 2) :
    ∃ (u₀ v₀ θ₀ : ℝ), u₀ ^ 2 + v₀ ^ 2 = 1 ∧ 0 < u₀ * a₀ + v₀ * b₀ ∧
      Real.cos θ₀ = u₀ ∧ Real.sin θ₀ = -v₀ := by
  set r₀ : ℝ := Real.sqrt (a₀ ^ 2 + b₀ ^ 2)
  have hr₀ : 0 < r₀ := Real.sqrt_pos.mpr hab
  have hr₀_sq : r₀ ^ 2 = a₀ ^ 2 + b₀ ^ 2 := Real.sq_sqrt hab.le
  set u₀ : ℝ := a₀ / r₀
  set v₀ : ℝ := b₀ / r₀
  have huv : u₀ ^ 2 + v₀ ^ 2 = 1 := by
    dsimp [u₀, v₀]; rw [div_pow, div_pow, ← add_div, hr₀_sq, div_self hab.ne']
  have hpos : 0 < u₀ * a₀ + v₀ * b₀ := by
    have heq : u₀ * a₀ + v₀ * b₀ = (a₀ ^ 2 + b₀ ^ 2) / r₀ := by dsimp [u₀, v₀]; ring
    rw [heq]; exact div_pos hab hr₀
  set z : ℂ := ⟨u₀, -v₀⟩
  have hz_norm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    dsimp only [z]
    rw [show u₀ * u₀ + -v₀ * -v₀ = u₀ ^ 2 + v₀ ^ 2 by ring, huv, Real.sqrt_one]
  set θ₀ : ℝ := z.arg
  have hz_exp : Complex.exp ((θ₀ : ℂ) * Complex.I) = z := by
    simpa [hz_norm] using Complex.norm_mul_exp_arg_mul_I z
  refine ⟨u₀, v₀, θ₀, huv, hpos, ?_, ?_⟩
  · simpa [Complex.exp_ofReal_mul_I_re, z] using congrArg Complex.re hz_exp
  · simpa [Complex.exp_ofReal_mul_I_im, z] using congrArg Complex.im hz_exp

private lemma chart_identities {u₀ v₀ θ₀ a b : ℝ} (huv : u₀ ^ 2 + v₀ ^ 2 = 1)
    (hcos0 : Real.cos θ₀ = u₀) (hsin0 : Real.sin θ₀ = -v₀)
    (hpos : 0 < u₀ * a + v₀ * b) :
    0 < a ^ 2 + b ^ 2 ∧
      |(v₀ * a - u₀ * b) / Real.sqrt (a ^ 2 + b ^ 2)| < 1 ∧
      Real.cos (θ₀ + Real.arcsin ((v₀ * a - u₀ * b) / Real.sqrt (a ^ 2 + b ^ 2))) =
        a / Real.sqrt (a ^ 2 + b ^ 2) ∧
      Real.sin (θ₀ + Real.arcsin ((v₀ * a - u₀ * b) / Real.sqrt (a ^ 2 + b ^ 2))) =
        -b / Real.sqrt (a ^ 2 + b ^ 2) := by
  have hab : 0 < a ^ 2 + b ^ 2 := by
    have hid : (u₀ * a + v₀ * b) ^ 2 + (v₀ * a - u₀ * b) ^ 2 =
        (u₀ ^ 2 + v₀ ^ 2) * (a ^ 2 + b ^ 2) := by ring
    rw [huv, one_mul] at hid
    nlinarith [sq_nonneg (v₀ * a - u₀ * b)]
  set r : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr hab
  have hrsq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hab.le
  set c : ℝ := (u₀ * a + v₀ * b) / r
  set s : ℝ := (v₀ * a - u₀ * b) / r
  have hc_pos : 0 < c := div_pos hpos hr
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have hnum : (u₀ * a + v₀ * b) ^ 2 + (v₀ * a - u₀ * b) ^ 2 =
        (u₀ ^ 2 + v₀ ^ 2) * (a ^ 2 + b ^ 2) := by ring
    dsimp [c, s]; rw [div_pow, div_pow, ← add_div, hnum, huv, one_mul, hrsq, div_self hab.ne']
  have hs_lt : |s| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one]; linarith [sq_pos_of_pos hc_pos]
  have hcos_arc : Real.cos (Real.arcsin s) = c := by
    rw [Real.cos_arcsin, show 1 - s ^ 2 = c ^ 2 by linarith, Real.sqrt_sq hc_pos.le]
  have hsin_arc : Real.sin (Real.arcsin s) = s :=
    Real.sin_arcsin (abs_le.mp hs_lt.le).1 (abs_le.mp hs_lt.le).2
  have hcos_sum : Real.cos (θ₀ + Real.arcsin s) = a / r := by
    rw [Real.cos_add, hcos0, hsin0, hcos_arc, hsin_arc]
    dsimp [c, s]
    linear_combination (a / r) * huv
  have hsin_sum : Real.sin (θ₀ + Real.arcsin s) = -b / r := by
    rw [Real.sin_add, hcos0, hsin0, hcos_arc, hsin_arc]
    dsimp [c, s]
    linear_combination -(b / r) * huv
  exact ⟨hab, hs_lt, hcos_sum, hsin_sum⟩

private lemma eq_sphericalInduced_mul_rotO2 {γ₁ γ₂ : ℂ} {F : GL (Fin 2) ℝ → ℂ}
    (hF : IsInPrincipalSeries γ₁ γ₂ F) (g : GL (Fin 2) ℝ) {θ : ℝ}
    (hcos : Real.cos θ =
      (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 /
        Real.sqrt ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 +
          (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2))
    (hsin : Real.sin θ =
      -(g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 /
        Real.sqrt ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 +
          (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2)) :
    F g = sphericalInduced γ₁ γ₂ g * F (rotO2 false θ) := by
  set k : GL (Fin 2) ℝ := rotO2 false θ
  set b₀ : GL (Fin 2) ℝ := g * k⁻¹
  have hk_inv : ((k⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (rotO2 false (-θ) : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [rotO2_false_inv]
  have hb01 : (b₀ : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by
    simp only [b₀, Matrix.GeneralLinearGroup.coe_mul, hk_inv, rotO2_false_coe, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      Real.sin_neg, neg_neg, Real.cos_neg]
    rw [hsin, hcos]; ring
  have hg_eq : g = b₀ * k := by simp [b₀]
  have hSg : sphericalInduced γ₁ γ₂ g = borelChar γ₁ γ₂ b₀ := by
    rw [hg_eq, sphericalInduced_mul_orthogonal γ₁ γ₂ b₀ k (rotO2_mem_orthogonalGroup false θ)]
    nth_rw 1 [← mul_one b₀]
    rw [isInPrincipalSeries_sphericalInduced γ₁ γ₂ b₀ hb01 1, sphericalInduced_one, mul_one]
  conv_lhs => rw [hg_eq]
  rw [hF b₀ hb01 k, ← hSg]

/-- Two principal series vectors agreeing on `SO₂(ℝ)` (`rotO2 false θ`) are identically equal on
`GL (Fin 2) ℝ`. -/
theorem eq_of_isInPrincipalSeries_rotO2_eq {γ₁ γ₂ : ℂ} {F₁ F₂ : GL (Fin 2) ℝ → ℂ}
    (hF₁ : IsInPrincipalSeries γ₁ γ₂ F₁) (hF₂ : IsInPrincipalSeries γ₁ γ₂ F₂)
    (heq : ∀ θ : ℝ, F₁ (rotO2 false θ) = F₂ (rotO2 false θ)) (g : GL (Fin 2) ℝ) :
    F₁ g = F₂ g := by
  set a : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  set b : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  obtain ⟨u₀, v₀, θ₀, huv, hpos0, hcos0, hsin0⟩ := exists_unit_dir a b (row_sq_sum_pos g)
  set θ : ℝ := θ₀ + Real.arcsin ((v₀ * a - u₀ * b) / Real.sqrt (a ^ 2 + b ^ 2))
  have hc := chart_identities huv hcos0 hsin0 hpos0
  rw [eq_sphericalInduced_mul_rotO2 hF₁ g hc.2.2.1 hc.2.2.2,
    eq_sphericalInduced_mul_rotO2 hF₂ g hc.2.2.1 hc.2.2.2, heq θ]

/-- Every vector in `IsSmoothPrincipalSeries γ₁ γ₂` is globally continuous on `GL (Fin 2) ℝ`. -/
theorem IsSmoothPrincipalSeries.continuous {γ₁ γ₂ : ℂ} {F : GL (Fin 2) ℝ → ℂ}
    (hF : IsSmoothPrincipalSeries γ₁ γ₂ F) : Continuous F := by
  rw [continuous_iff_continuousAt]
  intro g₀
  set a₀ : ℝ := (g₀ : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  set b₀ : ℝ := (g₀ : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  obtain ⟨u₀, v₀, θ₀, huv, hpos0, hcos0, hsin0⟩ :=
    exists_unit_dir a₀ b₀ (row_sq_sum_pos g₀)
  let θ_fn : GL (Fin 2) ℝ → ℝ := fun g ↦
    θ₀ + Real.arcsin ((v₀ * (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 -
      u₀ * (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) /
      Real.sqrt ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 +
        (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2))
  let U : Set (GL (Fin 2) ℝ) :=
    { g | 0 < u₀ * (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 +
      v₀ * (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 }
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const ((continuous_const.mul (gl2R_entry_continuous 0 0)).add
      (continuous_const.mul (gl2R_entry_continuous 0 1)))
  have hU_nhds : U ∈ 𝓝 g₀ := hU_open.mem_nhds hpos0
  have heq : (fun g ↦ F g) =ᶠ[𝓝 g₀]
      fun g ↦ sphericalInduced γ₁ γ₂ g * F (rotO2 false (θ_fn g)) := by
    filter_upwards [hU_nhds] with g hg
    have hc := chart_identities huv hcos0 hsin0 hg
    exact eq_sphericalInduced_mul_rotO2 hF.1 g hc.2.2.1 hc.2.2.2
  have hcont_rhs : ContinuousAt
      (fun g ↦ sphericalInduced γ₁ γ₂ g * F (rotO2 false (θ_fn g))) g₀ := by
    refine (continuous_sphericalInduced γ₁ γ₂).continuousAt.mul ?_
    refine hF.2.continuous.continuousAt.comp ?_
    refine ContinuousAt.add continuousAt_const (Real.continuous_arcsin.continuousAt.comp ?_)
    refine (((continuous_const.mul (gl2R_entry_continuous 0 0)).sub
      (continuous_const.mul (gl2R_entry_continuous 0 1))).continuousAt).div ?_ ?_
    · exact (((gl2R_entry_continuous 0 0).pow 2).add
        ((gl2R_entry_continuous 0 1).pow 2)).sqrt.continuousAt
    · exact (Real.sqrt_pos.mpr (row_sq_sum_pos g₀)).ne'
  exact hcont_rhs.congr heq.symm

lemma contDiffAt_ofReal_cpow_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {x₀ : E} (hu : ContDiffAt ℝ ⊤ u x₀) (hu_pos : 0 < u x₀) (w : ℂ) :
    ContDiffAt ℝ ⊤ (fun x ↦ ((u x : ℝ) : ℂ) ^ w) x₀ := by
  have heq : (fun x ↦ ((u x : ℝ) : ℂ) ^ w) =ᶠ[𝓝 x₀]
      fun x ↦ Complex.exp (w * (Real.log (u x) : ℂ)) := by
    filter_upwards [hu.continuousAt.eventually (Ioi_mem_nhds hu_pos)] with x hx
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
      ← Complex.ofReal_log hx.le, mul_comm]
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  have hlog : ContDiffAt ℝ ⊤ (fun x ↦ Real.log (u x)) x₀ :=
    (Real.contDiffAt_log.mpr hu_pos.ne').comp x₀ hu
  have hcomp : ContDiffAt ℝ ⊤ (fun x ↦ w * (Real.log (u x) : ℂ)) x₀ :=
    contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x₀ hlog)
  exact Complex.contDiff_exp.contDiffAt.comp x₀ hcomp

/-- Smoothness transfer along any smooth map into `GL (Fin 2) ℝ`: if `U ⊆ E` is open and each
matrix entry of `G : E → GL (Fin 2) ℝ` is `ContDiffOn ℝ ⊤` on `U`, then `x ↦ F (G x)` is
`ContDiffOn ℝ ⊤` on `U` for every `F ∈ IsSmoothPrincipalSeries γ₁ γ₂`. -/
theorem contDiffOn_comp_isSmoothPrincipalSeries {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U) {G : E → GL (Fin 2) ℝ}
    (hG : ∀ i j : Fin 2, ContDiffOn ℝ ⊤ (fun x ↦ (G x : Matrix (Fin 2) (Fin 2) ℝ) i j) U)
    {γ₁ γ₂ : ℂ} {F : GL (Fin 2) ℝ → ℂ} (hF : IsSmoothPrincipalSeries γ₁ γ₂ F) :
    ContDiffOn ℝ ⊤ (fun x ↦ F (G x)) U := by
  rw [hU.contDiffOn_iff]
  intro x₀ hx₀
  have hU_nhds : U ∈ 𝓝 x₀ := hU.mem_nhds hx₀
  have hG_at : ∀ i j : Fin 2,
      ContDiffAt ℝ ⊤ (fun x ↦ (G x : Matrix (Fin 2) (Fin 2) ℝ) i j) x₀ :=
    fun i j ↦ (hG i j).contDiffAt hU_nhds
  set a₀ : ℝ := (G x₀ : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  set b₀ : ℝ := (G x₀ : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  obtain ⟨u₀, v₀, θ₀, huv, hpos0, hcos0, hsin0⟩ :=
    exists_unit_dir a₀ b₀ (row_sq_sum_pos (G x₀))
  let a : E → ℝ := fun x ↦ (G x : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  let b : E → ℝ := fun x ↦ (G x : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  let detG : E → ℝ := fun x ↦ (G x : Matrix (Fin 2) (Fin 2) ℝ).det
  have ha_cd : ContDiffAt ℝ ⊤ a x₀ := hG_at 0 0
  have hb_cd : ContDiffAt ℝ ⊤ b x₀ := hG_at 0 1
  have hdet_cd : ContDiffAt ℝ ⊤ detG x₀ := by
    have heq_det : detG = fun x ↦ (G x : Matrix (Fin 2) (Fin 2) ℝ) 0 0 *
        (G x : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
        (G x : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (G x : Matrix (Fin 2) (Fin 2) ℝ) 1 0 := by
      ext x; simp [detG, Matrix.det_fin_two]
    rw [heq_det]
    exact ((hG_at 0 0).mul (hG_at 1 1)).sub ((hG_at 0 1).mul (hG_at 1 0))
  have hpos_ev : ∀ᶠ x in 𝓝 x₀, 0 < u₀ * a x + v₀ * b x :=
    ((ha_cd.continuousAt.const_mul u₀).add (hb_cd.continuousAt.const_mul v₀)).eventually
      (Ioi_mem_nhds hpos0)
  let θ_fn : E → ℝ := fun x ↦
    θ₀ + Real.arcsin ((v₀ * a x - u₀ * b x) / Real.sqrt (a x ^ 2 + b x ^ 2))
  have heq : (fun x ↦ F (G x)) =ᶠ[𝓝 x₀]
      fun x ↦ sphericalInduced γ₁ γ₂ (G x) * F (rotO2 false (θ_fn x)) := by
    filter_upwards [hpos_ev] with x hx
    have hc := chart_identities huv hcos0 hsin0 hx
    exact eq_sphericalInduced_mul_rotO2 hF.1 (G x) hc.2.2.1 hc.2.2.2
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  have hs_cd : ContDiffAt ℝ ⊤
      (fun x ↦ (v₀ * a x - u₀ * b x) / Real.sqrt (a x ^ 2 + b x ^ 2)) x₀ := by
    have hsq_pos : 0 < a x₀ ^ 2 + b x₀ ^ 2 := row_sq_sum_pos (G x₀)
    have hnum_cd : ContDiffAt ℝ ⊤ (fun x ↦ v₀ * a x - u₀ * b x) x₀ :=
      (ha_cd.const_smul v₀).sub (hb_cd.const_smul u₀)
    have hrad_cd : ContDiffAt ℝ ⊤ (fun x ↦ Real.sqrt (a x ^ 2 + b x ^ 2)) x₀ :=
      ((ha_cd.pow 2).add (hb_cd.pow 2)).sqrt hsq_pos.ne'
    exact hnum_cd.div hrad_cd (Real.sqrt_pos.mpr hsq_pos).ne'
  have hs_lt : |(v₀ * a x₀ - u₀ * b x₀) / Real.sqrt (a x₀ ^ 2 + b x₀ ^ 2)| < 1 :=
    (chart_identities huv hcos0 hsin0 hpos0).2.1
  have hs_ne : (v₀ * a x₀ - u₀ * b x₀) / Real.sqrt (a x₀ ^ 2 + b x₀ ^ 2) ≠ -1 ∧
      (v₀ * a x₀ - u₀ * b x₀) / Real.sqrt (a x₀ ^ 2 + b x₀ ^ 2) ≠ 1 := by
    have := abs_lt.mp hs_lt; exact ⟨by linarith, by linarith⟩
  have hθ_cd : ContDiffAt ℝ ⊤ θ_fn x₀ := by
    have harc : ContDiffAt ℝ ⊤ Real.arcsin
        ((v₀ * a x₀ - u₀ * b x₀) / Real.sqrt (a x₀ ^ 2 + b x₀ ^ 2)) :=
      Real.contDiffAt_arcsin hs_ne.1 hs_ne.2
    have hcomp : ContDiffAt ℝ ⊤
        (Real.arcsin ∘ fun x ↦ (v₀ * a x - u₀ * b x) / Real.sqrt (a x ^ 2 + b x ^ 2)) x₀ :=
      harc.comp x₀ hs_cd
    exact contDiffAt_const.add hcomp
  have hF_rot_cd : ContDiffAt ℝ ⊤ (fun x ↦ F (rotO2 false (θ_fn x))) x₀ :=
    hF.2.contDiffAt.comp x₀ hθ_cd
  have hrow_cd : ContDiffAt ℝ ⊤
      (fun x ↦ ((a x ^ 2 + b x ^ 2 : ℝ) : ℂ) ^ ((Complex.I * (γ₁ - γ₂) - 1) / 2)) x₀ :=
    contDiffAt_ofReal_cpow_const ((ha_cd.pow 2).add (hb_cd.pow 2)) (row_sq_sum_pos (G x₀)) _
  have hdet_cpow_cd : ContDiffAt ℝ ⊤
      (fun x ↦ ((|detG x| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2)) x₀ := by
    rcases (G x₀).det_ne_zero.lt_or_gt with hneg | hpos
    · have hev : (fun x ↦ ((|detG x| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2)) =ᶠ[𝓝 x₀]
          fun x ↦ (((-detG x : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2)) := by
        filter_upwards [hdet_cd.continuousAt.eventually (Iio_mem_nhds hneg)] with x hx
        rw [abs_of_neg hx]
      exact (contDiffAt_ofReal_cpow_const hdet_cd.neg (neg_pos.mpr hneg) _).congr_of_eventuallyEq
        hev
    · have hev : (fun x ↦ ((|detG x| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2)) =ᶠ[𝓝 x₀]
          fun x ↦ ((detG x : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) := by
        filter_upwards [hdet_cd.continuousAt.eventually (Ioi_mem_nhds hpos)] with x hx
        rw [abs_of_pos hx]
      exact (contDiffAt_ofReal_cpow_const hdet_cd hpos _).congr_of_eventuallyEq hev
  have hsph_cd : ContDiffAt ℝ ⊤ (fun x ↦ sphericalInduced γ₁ γ₂ (G x)) x₀ := by
    have heq_s : (fun x ↦ sphericalInduced γ₁ γ₂ (G x)) = fun x ↦
        ((|detG x| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
          ((a x ^ 2 + b x ^ 2 : ℝ) : ℂ) ^ ((Complex.I * (γ₁ - γ₂) - 1) / 2) := by
      ext x; simp [sphericalInduced_def, detG, a, b]
    rw [heq_s]
    exact hdet_cpow_cd.mul hrow_cd
  exact hsph_cd.mul hF_rot_cd

/-- Right translation by any `h : GL (Fin 2) ℝ` preserves `IsSmoothPrincipalSeries γ₁ γ₂`. -/
theorem isSmoothPrincipalSeries_right_mul {γ₁ γ₂ : ℂ} {F : GL (Fin 2) ℝ → ℂ}
    (hF : IsSmoothPrincipalSeries γ₁ γ₂ F) (h : GL (Fin 2) ℝ) :
    IsSmoothPrincipalSeries γ₁ γ₂ (fun g ↦ F (g * h)) := by
  refine ⟨isInPrincipalSeries_right_mul γ₁ γ₂ hF.1 h, ?_⟩
  rw [← contDiffOn_univ]
  refine contDiffOn_comp_isSmoothPrincipalSeries isOpen_univ (fun i j ↦ ?_) hF
  have heq : (fun θ : ℝ ↦ ((rotO2 false θ * h : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) i j) =
      fun θ ↦ ∑ l : Fin 2, (rotO2 false θ : Matrix (Fin 2) (Fin 2) ℝ) i l *
        (h : Matrix (Fin 2) (Fin 2) ℝ) l j := by
    ext θ; simp [Matrix.mul_apply]
  rw [heq]
  refine ContDiffOn.sum fun l _ ↦ ContDiffOn.mul ?_ contDiffOn_const
  fin_cases i <;> fin_cases l <;>
    simp only [rotO2_false_coe, Matrix.of_apply]
  · exact Real.contDiff_cos.contDiffOn
  · exact Real.contDiff_sin.neg.contDiffOn
  · exact Real.contDiff_sin.contDiffOn
  · exact Real.contDiff_cos.contDiffOn

/-! ### 3. Finite-order `C^k(O₂(ℝ))` tempered-distribution bounds and `gl2ZDist` -/

/-- Finite-order continuity bound of order `k : ℕ` on $\mathcal{V}_\gamma^{(t)}$:
`‖Λ F‖ ≤ C * M` whenever all derivatives of order `j ≤ k` of `θ ↦ F (rotO2 false θ)` are bounded
by `M`. -/
@[expose] def IsSmoothPSBounded (γ₁ γ₂ : ℂ) (k : ℕ) (C : ℝ) (Λ : (GL (Fin 2) ℝ → ℂ) → ℂ) : Prop :=
  ∀ {F : GL (Fin 2) ℝ → ℂ}, IsSmoothPrincipalSeries γ₁ γ₂ F → ∀ M : ℝ,
    (∀ j ≤ k, ∀ θ : ℝ, ‖iteratedDeriv j (fun θ ↦ F (rotO2 false θ)) θ‖ ≤ M) →
    ‖Λ F‖ ≤ C * M

/-- Every order-`0` bound extends to an order-`k` `IsSmoothPSBounded` bound for all `k : ℕ`, and in
particular `gl2ZDist γ₁ γ₂` satisfies `IsSmoothPSBounded γ₁ γ₂ k C` whenever `1 < (γ₁ - γ₂).im`. -/
theorem gl2ZDist_finiteOrder_bound {γ₁ γ₂ : ℂ} (hγ : 1 < (γ₁ - γ₂).im) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : (GL (Fin 2) ℝ → ℂ) → ℂ),
      (∀ {F : GL (Fin 2) ℝ → ℂ} (hF : IsInPrincipalSeries γ₁ γ₂ F),
        Λ F = gl2ZDist γ₁ γ₂ F hF) →
      IsSmoothPSBounded γ₁ γ₂ k C Λ := by
  obtain ⟨C, hC0, hC⟩ := gl2ZDist_o2_bound hγ
  refine ⟨C, hC0, fun Λ hΛ {F} hF M hM ↦ ?_⟩
  rw [hΛ hF.1]
  refine hC hF.continuous hF.1 M fun m hm ↦ ?_
  obtain ⟨refl, θ, rfl⟩ := orthogonal_eq_rotO2 hm
  cases refl
  · simpa using hM 0 (Nat.zero_le k) θ
  · rw [isInPrincipalSeries_rotO2_true_eq hF.1]
    simpa using hM 0 (Nat.zero_le k) (-θ)

/-! ### 4. Smooth parameter differentiation under finite-order distributions -/

private def partialT (g : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := fderiv ℝ g p (1, 0)
private def partialTheta (g : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := fderiv ℝ g p (0, 1)

private lemma contDiffOn_partial {f : ℝ × ℝ → ℂ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ⊤ f (U ×ˢ Set.univ)) (v : ℝ × ℝ) :
    ContDiffOn ℝ ⊤ (fun p ↦ fderiv ℝ f p v) (U ×ˢ Set.univ) := by
  have hf_fderiv : ContDiffOn ℝ ⊤ (fderiv ℝ f) (U ×ˢ Set.univ) :=
    hf.fderiv_of_isOpen (hU.prod isOpen_univ) le_top
  exact (ContinuousLinearMap.apply ℝ ℂ v).contDiff.comp_contDiffOn hf_fderiv

private lemma hasDerivAt_partialT {g : ℝ × ℝ → ℂ} {U : Set ℝ} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ⊤ g (U ×ˢ Set.univ)) {t θ : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun s ↦ g (s, θ)) (partialT g (t, θ)) t := by
  have hg_diff : DifferentiableAt ℝ g (t, θ) :=
    (hg.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)).differentiableAt (by simp)
  have hline : HasDerivAt (fun s : ℝ ↦ (s, θ)) ((1 : ℝ), (0 : ℝ)) t := by
    simpa using ((hasDerivAt_id t).hasFDerivAt.prodMk (hasDerivAt_const t θ).hasFDerivAt).hasDerivAt
  exact hg_diff.hasFDerivAt.comp_hasDerivAt t hline

private lemma hasDerivAt_partialTheta {g : ℝ × ℝ → ℂ} {U : Set ℝ} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ⊤ g (U ×ˢ Set.univ)) {t θ : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun ψ ↦ g (t, ψ)) (partialTheta g (t, θ)) θ := by
  have hg_diff : DifferentiableAt ℝ g (t, θ) :=
    (hg.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)).differentiableAt (by simp)
  have hline : HasDerivAt (fun ψ : ℝ ↦ (t, ψ)) ((0 : ℝ), (1 : ℝ)) θ := by
    simpa using ((hasDerivAt_const θ t).hasFDerivAt.prodMk (hasDerivAt_id θ).hasFDerivAt).hasDerivAt
  exact hg_diff.hasFDerivAt.comp_hasDerivAt θ hline

private lemma partialT_partialTheta_comm {g : ℝ × ℝ → ℂ} {U : Set ℝ} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ⊤ g (U ×ˢ Set.univ)) {t θ : ℝ} (ht : t ∈ U) :
    partialTheta (partialT g) (t, θ) = partialT (partialTheta g) (t, θ) := by
  have hopen : IsOpen (U ×ˢ (Set.univ : Set ℝ)) := hU.prod isOpen_univ
  have hmem : (t, θ) ∈ U ×ˢ (Set.univ : Set ℝ) := ⟨ht, trivial⟩
  have hg1 : ∀ᶠ p in 𝓝 (t, θ), HasFDerivAt g (fderiv ℝ g p) p := by
    filter_upwards [hopen.mem_nhds hmem] with p hp
    exact ((hg.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hg_fderiv : ContDiffOn ℝ ⊤ (fderiv ℝ g) (U ×ˢ Set.univ) :=
    hg.fderiv_of_isOpen (m := ⊤) hopen (by simp)
  have hg2 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) (t, θ)) (t, θ) :=
    ((hg_fderiv.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
  have hsymm := second_derivative_symmetric_of_eventually_of_real hg1 hg2 (0, 1) (1, 0)
  have hL : partialTheta (partialT g) (t, θ) = fderiv ℝ (fderiv ℝ g) (t, θ) (0, 1) (1, 0) := by
    have hfd : HasFDerivAt (ContinuousLinearMap.apply ℝ ℂ (1, 0) ∘ fderiv ℝ g)
        ((ContinuousLinearMap.apply ℝ ℂ (1, 0)).comp (fderiv ℝ (fderiv ℝ g) (t, θ))) (t, θ) :=
      (ContinuousLinearMap.apply ℝ ℂ (1, 0)).hasFDerivAt.comp (t, θ) hg2
    change HasFDerivAt (partialT g) _ (t, θ) at hfd
    simp [partialTheta, hfd.fderiv]
  have hR : partialT (partialTheta g) (t, θ) = fderiv ℝ (fderiv ℝ g) (t, θ) (1, 0) (0, 1) := by
    have hfd : HasFDerivAt (ContinuousLinearMap.apply ℝ ℂ (0, 1) ∘ fderiv ℝ g)
        ((ContinuousLinearMap.apply ℝ ℂ (0, 1)).comp (fderiv ℝ (fderiv ℝ g) (t, θ))) (t, θ) :=
      (ContinuousLinearMap.apply ℝ ℂ (0, 1)).hasFDerivAt.comp (t, θ) hg2
    change HasFDerivAt (partialTheta g) _ (t, θ) at hfd
    simp [partialT, hfd.fderiv]
  rw [hL, hR, hsymm]

private lemma contDiffOn_partialTheta_iterate {f : ℝ × ℝ → ℂ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ⊤ f (U ×ˢ Set.univ)) :
    ∀ j : ℕ, ContDiffOn ℝ ⊤ ((partialTheta^[j]) f) (U ×ˢ Set.univ)
  | 0 => hf
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    exact contDiffOn_partial hU (contDiffOn_partialTheta_iterate hU hf j) (0, 1)

private lemma iteratedDeriv_eq_partialTheta_iterate {f : ℝ × ℝ → ℂ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ⊤ f (U ×ˢ Set.univ)) :
    ∀ j : ℕ, ∀ {t θ : ℝ}, t ∈ U →
      iteratedDeriv j (fun ψ ↦ f (t, ψ)) θ = (partialTheta^[j]) f (t, θ)
  | 0, _, _, _ => by simp
  | j + 1, t, θ, ht => by
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have hcongr : (iteratedDeriv j fun ψ' ↦ f (t, ψ')) =
        fun ψ ↦ (partialTheta^[j]) f (t, ψ) :=
      funext fun ψ ↦ iteratedDeriv_eq_partialTheta_iterate hU hf j ht
    rw [hcongr]
    exact (hasDerivAt_partialTheta hU (contDiffOn_partialTheta_iterate hU hf j) ht).deriv

private lemma partialTheta_iterate_partialT {f : ℝ × ℝ → ℂ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ⊤ f (U ×ˢ Set.univ)) :
    ∀ j : ℕ, ∀ {t θ : ℝ}, t ∈ U →
      (partialTheta^[j]) (partialT f) (t, θ) = partialT ((partialTheta^[j]) f) (t, θ)
  | 0, _, _, _ => rfl
  | j + 1, t, θ, ht => by
    have hcongr : (fun p ↦ (partialTheta^[j]) (partialT f) p) =ᶠ[𝓝 (t, θ)]
        fun p ↦ partialT ((partialTheta^[j]) f) p := by
      filter_upwards [(hU.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩] with p hp
      exact partialTheta_iterate_partialT hU hf j hp.1
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    calc partialTheta ((partialTheta^[j]) (partialT f)) (t, θ)
        = fderiv ℝ ((partialTheta^[j]) (partialT f)) (t, θ) (0, 1) := rfl
      _ = fderiv ℝ (partialT ((partialTheta^[j]) f)) (t, θ) (0, 1) := by
          rw [hcongr.fderiv_eq]
      _ = partialTheta (partialT ((partialTheta^[j]) f)) (t, θ) := rfl
      _ = partialT (partialTheta ((partialTheta^[j]) f)) (t, θ) :=
          partialT_partialTheta_comm hU (contDiffOn_partialTheta_iterate hU hf j) ht

/-- Smooth parameter differentiation under any finite-order linear functional `ν` on
`IsSmoothPrincipalSeries γ₁ γ₂`. -/
theorem smoothPS_hasDerivAt_param {γ₁ γ₂ : ℂ} {k : ℕ} {C : ℝ}
    {ν : (GL (Fin 2) ℝ → ℂ) → ℂ}
    (hν_add : ∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F₁ → IsSmoothPrincipalSeries γ₁ γ₂ F₂ →
      ν (F₁ + F₂) = ν F₁ + ν F₂)
    (hν_smul : ∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F → ν (a • F) = a * ν F)
    (hν_bd : IsSmoothPSBounded γ₁ γ₂ k C ν)
    {U : Set ℝ} (hU : IsOpen U) {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    {G : ℝ → GL (Fin 2) ℝ → ℂ} {G' : GL (Fin 2) ℝ → ℂ}
    (hG_ps : ∀ t ∈ U, IsSmoothPrincipalSeries γ₁ γ₂ (G t))
    (hG_smooth : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ G p.1 (rotO2 false p.2)) (U ×ˢ Set.univ))
    (hG_deriv : ∀ g : GL (Fin 2) ℝ, HasDerivAt (fun t ↦ G t g) (G' g) t₀) :
    HasDerivAt (fun t ↦ ν (G t)) (ν G') t₀ := by
  let f : ℝ × ℝ → ℂ := fun p ↦ G p.1 (rotO2 false p.2)
  have hG'_ps : IsSmoothPrincipalSeries γ₁ γ₂ G' := by
    refine ⟨fun b hb g ↦ ?_, ?_⟩
    · have h1 := hG_deriv (b * g)
      have h2 := (hG_deriv g).const_mul (borelChar γ₁ γ₂ b)
      have hev : (fun t ↦ G t (b * g)) =ᶠ[𝓝 t₀] fun t ↦ borelChar γ₁ γ₂ b * G t g := by
        filter_upwards [hU.mem_nhds ht₀] with t ht
        exact (hG_ps t ht).1 b hb g
      exact h1.unique (h2.congr_of_eventuallyEq hev)
    · have hpt_cd : ContDiffOn ℝ ⊤ (partialT f) (U ×ˢ Set.univ) :=
        contDiffOn_partial hU hG_smooth (1, 0)
      have hG'_rot : (fun θ : ℝ ↦ G' (rotO2 false θ)) = fun θ ↦ partialT f (t₀, θ) := by
        ext θ
        exact (hG_deriv (rotO2 false θ)).unique (hasDerivAt_partialT hU hG_smooth ht₀)
      rw [hG'_rot, ← contDiffOn_univ]
      exact hpt_cd.comp ((contDiffOn_const).prodMk contDiffOn_id) fun θ _ ↦ ⟨ht₀, trivial⟩
  have hν_sub : ∀ {F₁ F₂}, IsSmoothPrincipalSeries γ₁ γ₂ F₁ → IsSmoothPrincipalSeries γ₁ γ₂ F₂ →
      ν (F₁ - F₂) = ν F₁ - ν F₂ := fun h1 h2 ↦ by
    have h := hν_add h1 (isSmoothPrincipalSeries_smul (-1) h2)
    rw [hν_smul (-1) h2] at h
    simpa only [sub_eq_add_neg, neg_smul, one_smul, neg_one_mul] using h
  have hC_nn : 0 ≤ C := by
    have h0 : ‖ν (0 : GL (Fin 2) ℝ → ℂ)‖ ≤ C * 1 :=
      hν_bd (isSmoothPrincipalSeries_zero γ₁ γ₂) 1 fun _ _ _ ↦ by simp
    have hν0 : ν (0 : GL (Fin 2) ℝ → ℂ) = 0 := by
      simpa using hν_smul 0 (isSmoothPrincipalSeries_zero γ₁ γ₂)
    rw [hν0, norm_zero, mul_one] at h0
    exact h0
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set η : ℝ := ε / (2 * (C + 1))
  have hη : 0 < η := by positivity
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hU t₀ ht₀
  have h_unif : ∀ j : ℕ, ∃ δ > 0, δ ≤ δ₀ / 2 ∧
      ∀ s ∈ Metric.ball t₀ δ, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
        ‖partialT ((partialTheta^[j]) f) (s, θ) -
          partialT ((partialTheta^[j]) f) (t₀, θ)‖ ≤ η := fun j ↦ by
    have hK : IsCompact (Set.Icc (t₀ - δ₀ / 2) (t₀ + δ₀ / 2) ×ˢ Set.Icc (0 : ℝ) Real.pi) :=
      isCompact_Icc.prod isCompact_Icc
    have hsub : Set.Icc (t₀ - δ₀ / 2) (t₀ + δ₀ / 2) ×ˢ Set.Icc (0 : ℝ) Real.pi ⊆ U ×ˢ Set.univ := by
      rintro ⟨s, θ⟩ ⟨hs, _⟩
      refine ⟨hball ?_, trivial⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hcont : ContinuousOn (partialT ((partialTheta^[j]) f))
        (Set.Icc (t₀ - δ₀ / 2) (t₀ + δ₀ / 2) ×ˢ Set.Icc (0 : ℝ) Real.pi) :=
      (contDiffOn_partial hU (contDiffOn_partialTheta_iterate hU hG_smooth j)
        (1, 0)).continuousOn.mono hsub
    obtain ⟨r, hr, hunif⟩ := Metric.uniformContinuousOn_iff.mp
      (hK.uniformContinuousOn_of_continuous hcont) η hη
    refine ⟨min r (δ₀ / 2), lt_min hr (half_pos hδ₀), min_le_right _ _, fun s hs θ hθ ↦ ?_⟩
    have hs_mem : s ∈ Set.Icc (t₀ - δ₀ / 2) (t₀ + δ₀ / 2) := by
      have h1 := lt_of_lt_of_le (Metric.mem_ball.mp hs) (min_le_right _ _)
      rw [Real.dist_eq, abs_lt] at h1
      exact ⟨by linarith, by linarith⟩
    have ht₀_mem : t₀ ∈ Set.Icc (t₀ - δ₀ / 2) (t₀ + δ₀ / 2) :=
      ⟨by linarith, by linarith⟩
    have hdist := hunif ⟨s, θ⟩ ⟨hs_mem, hθ⟩ ⟨t₀, θ⟩ ⟨ht₀_mem, hθ⟩ <| by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero, max_eq_left (abs_nonneg _)]
      exact lt_of_lt_of_le (Metric.mem_ball.mp hs) (min_le_left _ _)
    rw [← dist_eq_norm]
    exact hdist.le
  choose δ_fn hδ_pos hδ_le hδ_bound using h_unif
  let S : Finset ℕ := Finset.range (k + 1)
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩
  set δ : ℝ := S.inf' hS_ne δ_fn
  have hδ : 0 < δ := (Finset.lt_inf'_iff hS_ne).mpr fun j _ ↦ hδ_pos j
  refine ⟨δ, hδ, fun {t} ht_ne ht_dist ↦ ?_⟩
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at ht_ne
  have ht_ball : t ∈ Metric.ball t₀ δ := Metric.mem_ball.mpr ht_dist
  have ht_U : t ∈ U := by
    refine hball ?_
    rw [Metric.mem_ball] at ht_ball ⊢
    have hle : δ ≤ δ₀ / 2 :=
      le_trans (Finset.inf'_le δ_fn (Finset.mem_range.mpr (Nat.zero_lt_succ k))) (hδ_le 0)
    linarith
  let H : GL (Fin 2) ℝ → ℂ := ((t - t₀ : ℝ) : ℂ)⁻¹ • (G t - G t₀) - G'
  have hH_ps : IsSmoothPrincipalSeries γ₁ γ₂ H :=
    isSmoothPrincipalSeries_sub
      (isSmoothPrincipalSeries_smul _ (isSmoothPrincipalSeries_sub (hG_ps t ht_U) (hG_ps t₀ ht₀)))
      hG'_ps
  have hslope : slope (fun x ↦ ν (G x)) t₀ t - ν G' = ν H := by
    have hdiff_ps : IsSmoothPrincipalSeries γ₁ γ₂ (G t - G t₀) :=
      isSmoothPrincipalSeries_sub (hG_ps t ht_U) (hG_ps t₀ ht₀)
    have hsmul_ps : IsSmoothPrincipalSeries γ₁ γ₂ (((t - t₀ : ℝ) : ℂ)⁻¹ • (G t - G t₀)) :=
      isSmoothPrincipalSeries_smul _ hdiff_ps
    rw [slope_def_module, Complex.real_smul, Complex.ofReal_inv,
      ← hν_sub (hG_ps t ht_U) (hG_ps t₀ ht₀), ← hν_smul _ hdiff_ps, ← hν_sub hsmul_ps hG'_ps]
  rw [dist_eq_norm, hslope]
  have hderiv_le : ∀ j ≤ k, ∀ θ : ℝ, ‖iteratedDeriv j (fun ψ ↦ H (rotO2 false ψ)) θ‖ ≤ η := by
    intro j hj θ
    have hper : Function.Periodic (fun ψ ↦ H (rotO2 false ψ)) Real.pi :=
      isInPrincipalSeries_rotO2_periodic hH_ps.1
    have hper_j : Function.Periodic (iteratedDeriv j (fun ψ ↦ H (rotO2 false ψ))) Real.pi :=
      hper.iteratedDeriv j
    set m : ℤ := ⌊θ / Real.pi⌋
    set θ' : ℝ := θ - m * Real.pi
    have hθ'_mem : θ' ∈ Set.Icc (0 : ℝ) Real.pi := by
      have h1 : (m : ℝ) ≤ θ / Real.pi := Int.floor_le (θ / Real.pi)
      have h2 : θ / Real.pi < m + 1 := Int.lt_floor_add_one (θ / Real.pi)
      rw [le_div_iff₀ Real.pi_pos] at h1
      rw [div_lt_iff₀ Real.pi_pos] at h2
      exact ⟨by linarith, by linarith⟩
    have hθ_eq : iteratedDeriv j (fun ψ ↦ H (rotO2 false ψ)) θ =
        iteratedDeriv j (fun ψ ↦ H (rotO2 false ψ)) θ' := by
      have hid : θ = θ' + m • Real.pi := by simp [θ', zsmul_eq_mul]
      rw [hid, hper_j.zsmul m θ']
    rw [hθ_eq]
    have hpt_f : ContDiffOn ℝ ⊤ (partialT f) (U ×ˢ Set.univ) :=
      contDiffOn_partial hU hG_smooth (1, 0)
    have hG'_rot : (fun ψ ↦ G' (rotO2 false ψ)) = fun ψ ↦ partialT f (t₀, ψ) := by
      ext ψ; exact (hG_deriv (rotO2 false ψ)).unique (hasDerivAt_partialT hU hG_smooth ht₀)
    have hH_rot : (fun ψ ↦ H (rotO2 false ψ)) =
        ((t - t₀ : ℝ) : ℂ)⁻¹ • ((fun ψ ↦ f (t, ψ)) - (fun ψ ↦ f (t₀, ψ))) -
          (fun ψ ↦ partialT f (t₀, ψ)) := by
      ext ψ
      dsimp only [H]
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, congrFun hG'_rot ψ]
      rfl
    have hcd_t : ContDiff ℝ ⊤ (fun ψ ↦ f (t, ψ)) := by
      rw [← contDiffOn_univ]
      exact hG_smooth.comp (contDiffOn_const.prodMk contDiffOn_id) fun ψ _ ↦ ⟨ht_U, trivial⟩
    have hcd_t0 : ContDiff ℝ ⊤ (fun ψ ↦ f (t₀, ψ)) := by
      rw [← contDiffOn_univ]
      exact hG_smooth.comp (contDiffOn_const.prodMk contDiffOn_id) fun ψ _ ↦ ⟨ht₀, trivial⟩
    have hcd_d0 : ContDiff ℝ ⊤ (fun ψ ↦ partialT f (t₀, ψ)) := by
      rw [← contDiffOn_univ]
      exact hpt_f.comp (contDiffOn_const.prodMk contDiffOn_id) fun ψ _ ↦ ⟨ht₀, trivial⟩
    have hderiv_split : iteratedDeriv j (fun ψ ↦ H (rotO2 false ψ)) θ' =
        ((t - t₀ : ℝ) : ℂ)⁻¹ *
          ((partialTheta^[j]) f (t, θ') - (partialTheta^[j]) f (t₀, θ')) -
          partialT ((partialTheta^[j]) f) (t₀, θ') := by
      have h1 : ContDiffAt ℝ (j : WithTop ℕ∞)
          (((t - t₀ : ℝ) : ℂ)⁻¹ • ((fun ψ ↦ f (t, ψ)) - (fun ψ ↦ f (t₀, ψ)))) θ' :=
        (((hcd_t.sub hcd_t0).const_smul (((t - t₀ : ℝ) : ℂ)⁻¹)).contDiffAt).of_le le_top
      have h2 : ContDiffAt ℝ (j : WithTop ℕ∞) (fun ψ ↦ partialT f (t₀, ψ)) θ' :=
        hcd_d0.contDiffAt.of_le le_top
      rw [hH_rot, iteratedDeriv_sub h1 h2, iteratedDeriv_const_smul_field,
        iteratedDeriv_sub (hcd_t.contDiffAt.of_le le_top) (hcd_t0.contDiffAt.of_le le_top),
        iteratedDeriv_eq_partialTheta_iterate hU hG_smooth j ht_U,
        iteratedDeriv_eq_partialTheta_iterate hU hG_smooth j ht₀,
        iteratedDeriv_eq_partialTheta_iterate hU hpt_f j ht₀,
        partialTheta_iterate_partialT hU hG_smooth j ht₀, smul_eq_mul]
    rw [hderiv_split]
    have hj_mem : j ∈ S := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    have hδ_j : δ ≤ δ_fn j := Finset.inf'_le δ_fn hj_mem
    have h_seg : ∀ s ∈ Set.uIcc t₀ t, s ∈ Metric.ball t₀ (δ_fn j) := fun s hs ↦ by
      rw [Metric.mem_ball, Real.dist_eq] at ht_ball ⊢
      have habs : |s - t₀| ≤ |t - t₀| := by
        rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rw [abs_le] <;> constructor <;>
          linarith [abs_le.mp (le_refl |t - t₀|), abs_nonneg (t - t₀)]
      linarith
    let φ : ℝ → ℂ := fun s ↦ (partialTheta^[j]) f (s, θ') -
      ((s - t₀ : ℝ) : ℂ) * partialT ((partialTheta^[j]) f) (t₀, θ')
    have hφ_deriv : ∀ s ∈ Set.uIcc t₀ t, HasDerivAt φ
        (partialT ((partialTheta^[j]) f) (s, θ') - partialT ((partialTheta^[j]) f) (t₀, θ')) s :=
      fun s hs ↦ by
      have hs_U : s ∈ U := by
        refine hball ?_
        have hle : δ_fn j ≤ δ₀ / 2 := hδ_le j
        have hb := h_seg s hs
        rw [Metric.mem_ball] at hb ⊢; linarith
      have h1 : HasDerivAt (fun x ↦ (partialTheta^[j]) f (x, θ'))
          (partialT ((partialTheta^[j]) f) (s, θ')) s :=
        hasDerivAt_partialT hU (contDiffOn_partialTheta_iterate hU hG_smooth j) hs_U
      have h2 : HasDerivAt (fun x : ℝ ↦ ((x - t₀ : ℝ) : ℂ) *
          partialT ((partialTheta^[j]) f) (t₀, θ'))
          (partialT ((partialTheta^[j]) f) (t₀, θ')) s := by
        simpa using ((hasDerivAt_id s).sub_const t₀).ofReal_comp.mul_const
          (partialT ((partialTheta^[j]) f) (t₀, θ'))
      exact h1.sub h2
    have hmv : ‖φ t - φ t₀‖ ≤ η * ‖t - t₀‖ := by
      refine Convex.norm_image_sub_le_of_norm_deriv_le
        (fun s hs ↦ (hφ_deriv s hs).differentiableAt)
        (fun s hs ↦ ?_) (convex_uIcc t₀ t) Set.left_mem_uIcc Set.right_mem_uIcc
      rw [(hφ_deriv s hs).deriv]
      exact hδ_bound j s (h_seg s hs) θ' hθ'_mem
    have hφ_sub : φ t - φ t₀ =
        ((partialTheta^[j]) f (t, θ') - (partialTheta^[j]) f (t₀, θ')) -
          ((t - t₀ : ℝ) : ℂ) * partialT ((partialTheta^[j]) f) (t₀, θ') := by
      simp [φ]; ring
    have hsub_ne : t - t₀ ≠ 0 := sub_ne_zero.mpr ht_ne
    have hsub_cne : ((t - t₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsub_ne
    calc ‖((t - t₀ : ℝ) : ℂ)⁻¹ *
            ((partialTheta^[j]) f (t, θ') - (partialTheta^[j]) f (t₀, θ')) -
            partialT ((partialTheta^[j]) f) (t₀, θ')‖
        = ‖((t - t₀ : ℝ) : ℂ)⁻¹ * (φ t - φ t₀)‖ := by
            congr 1; rw [hφ_sub]; field_simp [hsub_cne]
      _ = |t - t₀|⁻¹ * ‖φ t - φ t₀‖ := by
            rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |t - t₀|⁻¹ * (η * |t - t₀|) := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (abs_nonneg _))
            simpa [Real.norm_eq_abs] using hmv
      _ = η := by field_simp [abs_ne_zero.mpr hsub_ne]
  have hν_le : ‖ν H‖ ≤ C * η := hν_bd hH_ps η hderiv_le
  calc ‖ν H‖ ≤ C * η := hν_le
    _ = (C / (2 * (C + 1))) * ε := by dsimp [η]; ring
    _ < ε := by
        have hlt : C / (2 * (C + 1)) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        nlinarith

end HeckeBaxter
end Papers.arxiv_2507_09979
