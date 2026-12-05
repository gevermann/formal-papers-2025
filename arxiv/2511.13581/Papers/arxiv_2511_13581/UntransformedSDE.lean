module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Detlef Lehmann, "Thermodynamics of the
   Fermi-Hubbard Model through Stochastic Calculus and Girsanov Transformation",
   arXiv:2511.13581 (v1), https://arxiv.org/abs/2511.13581v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13581.UntransformedEvolution

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Untransformed Stochastic Differential Equations for $G$ and $Z$

Formalizes the second half of Section 5.2 (Theorem 5.3(c, d) and the Hubbard–Stratonovich
drift-dependence Remark, lines 2050–2425, eqs. 3.34, 3.37–3.38) of Lehmann (2025),
*Thermodynamics of the Fermi-Hubbard Model through Stochastic Calculus and Girsanov
Transformation* (`arXiv:2511.13581v1`).

All stochastic expectations and second-order expansions are proved under standard Lean axioms.

## Main declarations

- `untransformedStepG`, `theorem_5_3_c_one_factor_isBigO`, `theorem_5_3_c_four_factor_isBigO`,
  `theorem_5_3_c_integral_step`: untransformed Euler–Itô increment, pathwise $O(\tau^3)$ Cayley
  expansions (for both the single-factor and four-factor Trotter updates), and Gaussian
  expectation identity for the Majorana correlation matrix $G = 2(I + U)^{-1} - I$.
- `untransformed_drift_depends_on_hs_params`: non-constancy of the untransformed quadratic
  variation drift $w_1 D_1 G + w_2 D_2 G + w_3 D_3 G$ across valid Hubbard–Stratonovich sign and
  weight parameters $(\varepsilon_i, w_i)$.
- `blockPfaffian_eq_blockPfMat_pfaffian`, `matTanh_half_smul_isBigO`,
  `sqrt_two_matSinh_quarter_smul_isBigO`, `pfaffianStepFactor`, `untransformedStepZ`,
  `theorem_5_3_d_pfaffianStep_isBigO`, `theorem_5_3_d_fockPartition_isBigO`: hyperbolic-matrix
  $O(z^3)$ expansions, Han–Wan–Yao single-step Pfaffian factor expansion, and untransformed SDE
  expansion for the Pfaffian partition weight $Z_k$.

## Source correspondence

- **Section 5.2, Theorem 5.3(c)** (`arXiv:2511.13581v1`, eqs. `eq:3.34`, `eq:3.37`,
  lines 2070–2131, 2244–2282): `untransformedStepG`, `theorem_5_3_c_one_factor_isBigO`,
  `theorem_5_3_c_four_factor_isBigO`, `theorem_5_3_c_integral_step`.
- **Section 5.2, Remark on $(w_i, \varepsilon_i)$-dependence** (`arXiv:2511.13581v1`,
  lines 2132–2138): `untransformed_drift_depends_on_hs_params`.
- **Section 5.2, Theorem 5.3(d)** (`arXiv:2511.13581v1`, eq. `eq:3.38`, lines 2310–2425):
  `matTanh_half_smul_isBigO`, `sqrt_two_matSinh_quarter_smul_isBigO`, `pfaffianStepFactor`,
  `untransformedStepZ`, `theorem_5_3_d_pfaffianStep_isBigO`, `theorem_5_3_d_fockPartition_isBigO`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_13581

open scoped Matrix Matrix.Norms.Operator
open Filter Topology MeasureTheory ProbabilityTheory

/-- Local `ENormedAddCommMonoid` instance on matrices from the operator norm. -/
noncomputable local instance instENormedAddCommMonoidUntransformedSDE {m n : Type*} [Fintype m]
    [Fintype n] : ENormedAddCommMonoid (Matrix m n ℂ) :=
  NormedAddCommGroup.toENormedAddCommMonoid

private lemma isBigO_norm_pow_of_isBigO_id {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : Asymptotics.IsBigO (𝓝 (0 : ℝ)) f (fun τ : ℝ ↦ τ)) (k : ℕ) :
    Asymptotics.IsBigO (𝓝 (0 : ℝ)) (fun τ : ℝ ↦ ‖f τ‖ ^ k) (fun τ : ℝ ↦ τ ^ k) := by
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hf
  refine Asymptotics.isBigO_iff.mpr ⟨(max c 0) ^ k, hc.mono fun τ hτ ↦ ?_⟩
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k), norm_pow, Real.norm_eq_abs]
  have hle : ‖f τ‖ ≤ max c 0 * |τ| :=
    hτ.trans (mul_le_mul_of_nonneg_right (le_max_left c 0) (norm_nonneg τ))
  simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle k

private lemma tendsto_zero_of_isBigO_pow {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {k : ℕ} (hk : 0 < k)
    (hf : Asymptotics.IsBigO (𝓝 (0 : ℝ)) f (fun τ : ℝ ↦ τ ^ k)) :
    Tendsto f (𝓝 (0 : ℝ)) (𝓝 0) :=
  hf.trans_tendsto ((continuous_pow k : Continuous fun τ : ℝ ↦ τ ^ k).tendsto' 0 0
    (zero_pow hk.ne'))

private lemma isBigO_mul_left_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ℝ → Matrix ι ι ℂ} {g : ℝ → ℝ} (U : Matrix ι ι ℂ)
    (hf : Asymptotics.IsBigO (𝓝 (0 : ℝ)) f g) :
    Asymptotics.IsBigO (𝓝 (0 : ℝ)) (fun τ ↦ U * f τ) g := by
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hf
  exact Asymptotics.isBigO_iff.mpr ⟨‖U‖ * c, hc.mono fun τ hτ ↦ (norm_mul_le U _).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hτ (norm_nonneg U))⟩

private lemma isBigO_pow_succ_pow (k : ℕ) :
    Asymptotics.IsBigO (𝓝 (0 : ℝ)) (fun τ : ℝ ↦ τ ^ (k + 1)) (fun τ : ℝ ↦ τ ^ k) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with τ hτ
  have hlt : |τ| ≤ 1 := (by simpa [Metric.mem_ball, Real.dist_eq] using hτ : |τ| < 1).le
  rw [norm_pow, norm_pow, Real.norm_eq_abs, one_mul, pow_succ']
  exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg τ) k) hlt

private lemma matrix_exp_sub_quad_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Asymptotics.IsBigO (𝓝 (0 : Matrix ι ι ℂ))
      (fun M : Matrix ι ι ℂ ↦ NormedSpace.exp M - (1 + M + (1 / 2 : ℂ) • (M * M)))
      (fun M ↦ ‖M‖ ^ 3) := by
  have hps := (NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℂ)
    (𝔸 := Matrix ι ι ℂ)).isBigO_sub_partialSum_pow 3
  refine hps.congr' (Filter.Eventually.of_forall fun M ↦ ?_) Filter.EventuallyEq.rfl
  dsimp only [FormalMultilinearSeries.partialSum]
  rw [zero_add, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  refine congrArg₂ (· - ·) rfl ?_
  ext i j
  simp [NormedSpace.expSeries_apply_eq, sq]

private def leftMulCLM {m : Type*} [Fintype m] (L : Matrix m m ℂ) :
    Matrix m m ℂ →L[ℝ] Matrix m m ℂ where
  toFun M := L * M
  map_add' _ _ := Matrix.mul_add L _ _
  map_smul' _ _ := by simp
  cont := continuous_const.mul continuous_id

private def rightMulCLM {m : Type*} [Fintype m] (R : Matrix m m ℂ) :
    Matrix m m ℂ →L[ℝ] Matrix m m ℂ where
  toFun M := M * R
  map_add' _ _ := Matrix.add_mul _ _ R
  map_smul' _ _ := by simp
  cont := continuous_id.mul continuous_const

private def sandwichCLM {m : Type*} [Fintype m] (L R : Matrix m m ℂ) :
    Matrix m m ℂ →L[ℝ] Matrix m m ℂ where
  toFun M := L * M * R
  map_add' _ _ := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp
  cont := (continuous_const.mul continuous_id).mul continuous_const

private lemma isBigO_sandwich {m : Type*} [Fintype m]
    (L R : Matrix m m ℂ) {f : ℝ → Matrix m m ℂ} {g : ℝ → ℝ}
    (hf : Asymptotics.IsBigO (𝓝 (0 : ℝ)) f g) :
    Asymptotics.IsBigO (𝓝 (0 : ℝ)) (fun τ ↦ L * f τ * R) g :=
  ((sandwichCLM L R).isBigO_comp f (𝓝 0)).trans hf

private lemma isBigO_mul_right_const {m : Type*} [Fintype m]
    (R : Matrix m m ℂ) {f : ℝ → Matrix m m ℂ} {g : ℝ → ℝ}
    (hf : Asymptotics.IsBigO (𝓝 (0 : ℝ)) f g) :
    Asymptotics.IsBigO (𝓝 (0 : ℝ)) (fun τ ↦ f τ * R) g :=
  ((rightMulCLM R).isBigO_comp f (𝓝 0)).trans hf

private lemma integrable_mul_left {Ω m : Type*} [MeasurableSpace Ω] [Fintype m]
    {μ : Measure Ω} (L : Matrix m m ℂ) {F : Ω → Matrix m m ℂ} (hF : Integrable F μ) :
    Integrable (fun ω ↦ L * F ω) μ :=
  (leftMulCLM L).integrable_comp hF

private lemma integral_mul_left {Ω m : Type*} [MeasurableSpace Ω] [Fintype m]
    {μ : Measure Ω} (L : Matrix m m ℂ) {F : Ω → Matrix m m ℂ} (hF : Integrable F μ) :
    ∫ ω, L * F ω ∂μ = L * ∫ ω, F ω ∂μ :=
  (leftMulCLM L).integral_comp_comm hF

private lemma integrable_mul_right {Ω m : Type*} [MeasurableSpace Ω] [Fintype m]
    {μ : Measure Ω} (R : Matrix m m ℂ) {F : Ω → Matrix m m ℂ} (hF : Integrable F μ) :
    Integrable (fun ω ↦ F ω * R) μ :=
  (rightMulCLM R).integrable_comp hF

private lemma integral_mul_right {Ω m : Type*} [MeasurableSpace Ω] [Fintype m]
    {μ : Measure Ω} (R : Matrix m m ℂ) {F : Ω → Matrix m m ℂ} (hF : Integrable F μ) :
    ∫ ω, F ω * R ∂μ = (∫ ω, F ω ∂μ) * R :=
  (rightMulCLM R).integral_comp_comm hF

private lemma integrable_sandwich {Ω m : Type*} [MeasurableSpace Ω] [Fintype m]
    {μ : Measure Ω} (L R : Matrix m m ℂ) {F : Ω → Matrix m m ℂ} (hF : Integrable F μ) :
    Integrable (fun ω ↦ L * F ω * R) μ :=
  (sandwichCLM L R).integrable_comp hF

private lemma integral_sandwich {Ω m : Type*} [MeasurableSpace Ω] [Fintype m]
    {μ : Measure Ω} (L R : Matrix m m ℂ) {F : Ω → Matrix m m ℂ} (hF : Integrable F μ) :
    ∫ ω, L * F ω * R ∂μ = L * (∫ ω, F ω ∂μ) * R :=
  (sandwichCLM L R).integral_comp_comm hF

/-! ### Section 4: Theorem 5.3(c) and Remark — Untransformed SDE for $G$ -/

section Theorem53c

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- Untransformed Euler–Itô increment `dG` for the Majorana correlation matrix
$G = 2(I + U)^{-1} - I$. -/
noncomputable def untransformedStepG (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ : ℝ)
    (sqrtU ν₁ ν₂ ν₃ : ℂ) (dt : ℝ) (st : HubbardStepNoise Γ)
    (G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ :=
  (1 / 2 : ℂ) • ((1 - G) *
    (Complex.I • ((dt : ℂ) • h0Matrix ε μ r s) +
      Complex.I • (sqrtU • stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st) +
      ((u * dt / 2 : ℝ) : ℂ) •
        ((w₁ : ℂ) • D1G (ε₁ : ℂ) G + (w₂ : ℂ) • D2G (ε₂ : ℂ) G + (w₃ : ℂ) • D3G (ε₃ : ℂ) G)) *
    (1 + G))

theorem untransformedStepG_def (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ : ℝ)
    (sqrtU ν₁ ν₂ ν₃ : ℂ) (dt : ℝ) (st : HubbardStepNoise Γ)
    (G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    untransformedStepG ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ sqrtU ν₁ ν₂ ν₃ dt st G =
      (1 / 2 : ℂ) • ((1 - G) *
        (Complex.I • ((dt : ℂ) • h0Matrix ε μ r s) +
          Complex.I • (sqrtU • stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st) +
          ((u * dt / 2 : ℝ) : ℂ) •
            ((w₁ : ℂ) • D1G (ε₁ : ℂ) G + (w₂ : ℂ) • D2G (ε₂ : ℂ) G +
              (w₃ : ℂ) • D3G (ε₃ : ℂ) G)) *
        (1 + G)) := by rfl

@[simp]
theorem untransformedStepG_apply (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ : ℝ)
    (sqrtU ν₁ ν₂ ν₃ : ℂ) (dt : ℝ) (st : HubbardStepNoise Γ)
    (G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) (x y : MajoranaIdx Γ) :
    untransformedStepG ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ sqrtU ν₁ ν₂ ν₃ dt st G x y =
      ((1 / 2 : ℂ) • ((1 - G) *
        (Complex.I • ((dt : ℂ) • h0Matrix ε μ r s) +
          Complex.I • (sqrtU • stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st) +
          ((u * dt / 2 : ℝ) : ℂ) •
            ((w₁ : ℂ) • D1G (ε₁ : ℂ) G + (w₂ : ℂ) • D2G (ε₂ : ℂ) G +
              (w₃ : ℂ) • D3G (ε₃ : ℂ) G)) *
        (1 + G))) x y := by rfl

private lemma cayley_perturbation_isBigO {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (h1U : IsUnit (1 + U).det)
    {dU dh R₂ : ℝ → Matrix n n ℂ}
    (hdh : Asymptotics.IsBigO (𝓝 (0 : ℝ)) dh (fun τ : ℝ ↦ τ))
    (hR₂ : Asymptotics.IsBigO (𝓝 (0 : ℝ)) R₂ (fun τ : ℝ ↦ τ ^ 2))
    (hdU : Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun τ ↦ dU τ - U * (-dh τ + R₂ τ + (1 / 2 : ℂ) • (dh τ * dh τ)))
      (fun τ : ℝ ↦ τ ^ 3)) :
    let G := (2 : ℂ) • (1 + U)⁻¹ - 1
    Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun τ ↦ ((2 : ℂ) • (1 + (U + dU τ))⁻¹ - 1) - G -
        (1 / 2 : ℂ) • ((1 - G) * (dh τ - R₂ τ - (1 / 2 : ℂ) • (dh τ * G * dh τ)) * (1 + G)))
      (fun τ : ℝ ↦ τ ^ 3) := by
  intro G
  let As := 1 + U
  have hdh2 : Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun τ ↦ (1 / 2 : ℂ) • (dh τ * dh τ)) (fun τ : ℝ ↦ τ ^ 2) :=
    ((hdh.mul hdh).congr_right fun τ ↦ (sq τ).symm).const_smul_left (1 / 2 : ℂ)
  have hdU_sub_lin : Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun τ ↦ dU τ - U * (-dh τ)) (fun τ : ℝ ↦ τ ^ 2) := by
    refine ((hdU.trans (isBigO_pow_succ_pow 2)).add
      (isBigO_mul_left_const U (hR₂.add hdh2))).congr' (Filter.Eventually.of_forall fun τ ↦ ?_)
      Filter.EventuallyEq.rfl
    simp only [Matrix.mul_add]; abel
  have hdU_O1 : Asymptotics.IsBigO (𝓝 (0 : ℝ)) dU (fun τ : ℝ ↦ τ) := by
    simpa using (hdU_sub_lin.trans (by simpa using isBigO_pow_succ_pow 1)).add
      (isBigO_mul_left_const U hdh.neg_left)
  have hinv := ((inv_sub_inv_isBigO_cube h1U).comp_tendsto
    (tendsto_zero_of_isBigO_pow zero_lt_one (by simpa using hdU_O1))).trans
    (isBigO_norm_pow_of_isBigO_id hdU_O1 3)
  have hlin_rep : Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun τ ↦ -(As⁻¹ * dU τ * As⁻¹) -
        (-(As⁻¹ * (U * (-dh τ + R₂ τ + (1 / 2 : ℂ) • (dh τ * dh τ))) * As⁻¹)))
      (fun τ : ℝ ↦ τ ^ 3) := by
    have h1 := isBigO_sandwich As⁻¹ As⁻¹ hdU
    refine h1.neg_left.congr' (Filter.Eventually.of_forall fun τ ↦ ?_) Filter.EventuallyEq.rfl
    dsimp only
    simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
  have hquad_rep : Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun τ ↦ As⁻¹ * dU τ * As⁻¹ * dU τ * As⁻¹ -
        As⁻¹ * (U * (-dh τ)) * As⁻¹ * (U * (-dh τ)) * As⁻¹)
      (fun τ : ℝ ↦ τ ^ 3) := by
    let D₁ := fun τ ↦ dU τ - U * (-dh τ)
    have hsplit (τ : ℝ) : As⁻¹ * dU τ * As⁻¹ * dU τ * As⁻¹ -
        As⁻¹ * (U * (-dh τ)) * As⁻¹ * (U * (-dh τ)) * As⁻¹ =
        (As⁻¹ * dU τ * As⁻¹) * (D₁ τ * As⁻¹) +
        (As⁻¹ * D₁ τ * As⁻¹) * (U * (-dh τ) * As⁻¹) := by
      dsimp only [D₁]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    simp_rw [hsplit]
    have hA1 := isBigO_sandwich As⁻¹ As⁻¹ hdU_O1
    have hB1 := isBigO_mul_right_const As⁻¹ hdU_sub_lin
    have hA2 := isBigO_sandwich As⁻¹ As⁻¹ hdU_sub_lin
    have hB2 := isBigO_sandwich U As⁻¹ hdh.neg_left
    exact ((hA1.mul hB1).congr_right fun τ ↦ by ring).add
      ((hA2.mul hB2).congr_right fun τ ↦ by ring)
  have hsum := (hinv.add (hlin_rep.add hquad_rep)).const_smul_left (2 : ℂ)
  obtain ⟨hinv1, hinvU⟩ := cayley_inv_identities h1U
  refine hsum.congr' (Filter.Eventually.of_forall fun τ ↦ ?_) Filter.EventuallyEq.rfl
  dsimp only [Pi.smul_apply, Function.comp_apply, As]
  have h1 : (1 + U)⁻¹ * (U * (-dh τ + R₂ τ + (1 / 2 : ℂ) • (dh τ * dh τ))) * (1 + U)⁻¹ =
      (1 / 4 : ℂ) • ((1 - G) * (-dh τ + (1 / 2 : ℂ) • (dh τ * dh τ)) * (1 + G)) +
      (1 / 4 : ℂ) • ((1 - G) * R₂ τ * (1 + G)) := by
    calc (1 + U)⁻¹ * (U * (-dh τ + R₂ τ + (1 / 2 : ℂ) • (dh τ * dh τ))) * (1 + U)⁻¹
        = (((1 + U)⁻¹ * U) * (-dh τ + R₂ τ + (1 / 2 : ℂ) • (dh τ * dh τ))) * (1 + U)⁻¹ := by
            rw [← Matrix.mul_assoc (1 + U)⁻¹ U]
      _ = (((1 / 2 : ℂ) • (1 - G)) * (-dh τ + R₂ τ + (1 / 2 : ℂ) • (dh τ * dh τ))) *
            ((1 / 2 : ℂ) • (1 + G)) :=
          congr_arg₂ (· * ·) (congr_arg (· * _) hinvU) hinv1
      _ = (1 / 4 : ℂ) • ((1 - G) * (-dh τ + (1 / 2 : ℂ) • (dh τ * dh τ)) * (1 + G)) +
            (1 / 4 : ℂ) • ((1 - G) * R₂ τ * (1 + G)) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_add, Matrix.add_mul,
            smul_add]
          norm_num; abel
  have h2 : (1 + U)⁻¹ * (U * (-dh τ)) * (1 + U)⁻¹ * (U * (-dh τ)) * (1 + U)⁻¹ =
      (1 / 8 : ℂ) • ((1 - G) * dh τ * (1 - G) * dh τ * (1 + G)) := by
    calc (1 + U)⁻¹ * (U * (-dh τ)) * (1 + U)⁻¹ * (U * (-dh τ)) * (1 + U)⁻¹
        = (((1 + U)⁻¹ * U) * (-dh τ) * ((1 + U)⁻¹ * U) * (-dh τ)) * (1 + U)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = (((1 / 2 : ℂ) • (1 - G)) * (-dh τ) * ((1 / 2 : ℂ) • (1 - G)) * (-dh τ)) *
            ((1 / 2 : ℂ) • (1 + G)) :=
          congr_arg₂ (· * ·) (by rw [hinvU]) hinv1
      _ = (1 / 8 : ℂ) • ((1 - G) * dh τ * (1 - G) * dh τ * (1 + G)) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul, smul_neg,
            neg_neg, smul_smul]
          norm_num
  have hcay := cayley_second_order_step G (dh τ)
  have hGdef : (2 : ℂ) • (1 + U)⁻¹ = G + 1 := sub_eq_iff_eq_add.mp rfl
  rw [show 1 + (U + dU τ) = 1 + U + dU τ by abel, h1, h2]
  rw [neg_smul] at hcay
  rw [show dh τ - R₂ τ - (1 / 2 : ℂ) • (dh τ * G * dh τ) =
      (dh τ - (1 / 2 : ℂ) • (dh τ * G * dh τ)) - R₂ τ by abel,
    Matrix.mul_sub (1 - G), Matrix.sub_mul _ _ (1 + G), smul_sub (1 / 2 : ℂ), ← hcay]
  simp only [smul_add, smul_sub, smul_neg, smul_smul, hGdef]
  norm_num; abel

/-- Single-exponential pathwise Cayley expansion for $G = 2(I + U)^{-1} - I$: when $\det(I + U)$
is invertible, along $U_1(\tau) = U e^{-dh(\tau^2)}$ we have
$(2(I + U_1(\tau))^{-1} - I) - G =
\frac{1}{2}(I - G)(dh - \frac{1}{2} dh\,G\,dh)(I + G) + O(\tau^3)$ as $\tau \to 0$. -/
theorem theorem_5_3_c_one_factor_isBigO (ε : Matrix Γ Γ ℝ) (μ r s : ℝ)
    (sqrtU ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ : ℝ) (st : HubbardStepNoise Γ)
    {U : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ} (h1U : IsUnit (1 + U).det) :
    let G := (2 : ℂ) • (1 + U)⁻¹ - 1
    let dh := fun τ : ℝ ↦ hubbardStepDh ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (τ ^ 2) st.1 st.2.1 st.2.2
    Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun τ : ℝ ↦ ((2 : ℂ) • (1 + U * NormedSpace.exp (-dh τ))⁻¹ - 1) - G -
        (1 / 2 : ℂ) • ((1 - G) * (dh τ - (1 / 2 : ℂ) • (dh τ * G * dh τ)) * (1 + G)))
      (fun τ : ℝ ↦ τ ^ 3) := by
  intro G dh
  have h := cayley_perturbation_isBigO h1U
    (hubbardStepDh_isBigO_id ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ st)
    (Asymptotics.isBigO_zero (fun τ : ℝ ↦ τ ^ 2) (𝓝 0))
    (by simpa [add_zero] using
      theorem_5_3_a_one_factor_isBigO ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ st U)
  refine h.congr' (Filter.Eventually.of_forall fun τ ↦ ?_) Filter.EventuallyEq.rfl; simp [G, dh]

/-- Four-factor pathwise Cayley expansion for $G = 2(I + U)^{-1} - I$: when $\det(I + U)$ is
invertible, along the four-factor Trotter step $U_4(\tau) = U E_0 E_1 E_2 E_3$ we have
$(2(I + U_4(\tau))^{-1} - I) - G =
\frac{1}{2}(I - G)(dh + \frac{1}{2}\mathrm{stepChannelComm} - \frac{1}{2} dh\,G\,dh)(I + G) +
O(\tau^3)$ as $\tau \to 0$. -/
theorem theorem_5_3_c_four_factor_isBigO (ε : Matrix Γ Γ ℝ) (μ r s : ℝ)
    (sqrtU ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ : ℝ) (st : HubbardStepNoise Γ)
    {U : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ} (h1U : IsUnit (1 + U).det) :
    let G := (2 : ℂ) • (1 + U)⁻¹ - 1
    let dh := fun τ : ℝ ↦ hubbardStepDh ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (τ ^ 2) st.1 st.2.1 st.2.2
    let comm := fun τ : ℝ ↦ stepChannelComm sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (τ ^ 2) st
    let U₄ := fun τ : ℝ ↦
      U * NormedSpace.exp (-(Complex.I • (((τ ^ 2 : ℝ) : ℂ) • h0Matrix ε μ r s))) *
        NormedSpace.exp (-(Complex.I • dh1Mat sqrtU ν₁ ε₁ (τ ^ 2) st.1)) *
        NormedSpace.exp (-(Complex.I • dh2Mat sqrtU ν₂ ε₂ (τ ^ 2) st.2.1)) *
        NormedSpace.exp (-(Complex.I • dh3Mat sqrtU ν₃ ε₃ (τ ^ 2) st.2.2))
    Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun τ : ℝ ↦ ((2 : ℂ) • (1 + U₄ τ)⁻¹ - 1) - G -
        (1 / 2 : ℂ) • ((1 - G) *
          (dh τ + (1 / 2 : ℂ) • comm τ - (1 / 2 : ℂ) • (dh τ * G * dh τ)) * (1 + G)))
      (fun τ : ℝ ↦ τ ^ 3) := by
  intro G dh comm U₄
  have h := cayley_perturbation_isBigO h1U
    (hubbardStepDh_isBigO_id ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ st)
    (((stepChannelComm_isBigO_sq sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ st).const_smul_left (1 / 2 : ℂ)).neg_left)
    (by simpa [sub_eq_add_neg] using
      theorem_5_3_a_four_factor_isBigO ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ st U)
  refine h.congr' (Filter.Eventually.of_forall fun τ ↦ ?_) Filter.EventuallyEq.rfl
  simp [G, dh, comm, U₄, sub_neg_eq_add]

/-- Conditional Gaussian expectation identity for skew-symmetric $G^T = -G$: integrating
$\frac{1}{2}(I - G)(dh - \frac{1}{2}dh\,G\,dh)(I + G)$ against `hubbardStepMeasure Γ` equals the
expectation of `untransformedStepG` plus the deterministic $O(dt^2)$ term
$\frac{dt^2}{4}(I - G) h_0 G h_0 (I + G)$. -/
theorem theorem_5_3_c_integral_step (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ : ℝ)
    (sqrtU ν₁ ν₂ ν₃ : ℂ) {dt : ℝ} (hdt : 0 ≤ dt)
    (h1 : ε₁ ^ 2 = 1) (h2 : ε₂ ^ 2 = 1) (h3 : ε₃ ^ 2 = 1)
    (hsqrtU : sqrtU ^ 2 = (u : ℂ))
    (hν₁ : ν₁ ^ 2 = ((w₁ * ε₁ : ℝ) : ℂ)) (hν₂ : ν₂ ^ 2 = ((w₂ * ε₂ : ℝ) : ℂ))
    (hν₃ : ν₃ ^ 2 = ((w₃ * ε₃ : ℝ) : ℂ))
    {G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ} (hG : Gᵀ = -G) :
    let dh := fun st : HubbardStepNoise Γ ↦
      hubbardStepDh ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st.1 st.2.1 st.2.2
    ∫ st, (1 / 2 : ℂ) • ((1 - G) * (dh st - (1 / 2 : ℂ) • (dh st * G * dh st)) * (1 + G))
        ∂hubbardStepMeasure Γ =
      (∫ st, untransformedStepG ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ sqrtU ν₁ ν₂ ν₃ dt st G
        ∂hubbardStepMeasure Γ) +
      ((dt ^ 2 / 4 : ℝ) : ℂ) • ((1 - G) * h0Matrix ε μ r s * G * h0Matrix ε μ r s * (1 + G)) := by
  intro dh
  let h₀ := h0Matrix ε μ r s
  let B := stepDB (Γ := Γ) ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt
  let L₀ := (1 / 2 : ℂ) • (1 - G)
  let R₀ := 1 + G
  have hIB : Integrable B (hubbardStepMeasure Γ) := integrable_stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt
  have hVB : ∫ st, B st ∂hubbardStepMeasure Γ = 0 := integral_stepDB_eq_zero ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt
  obtain ⟨hIBG, _⟩ := integrable_and_integral_stepDB_mul_mat_mul_stepDB ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ hdt G
  have hVBG := integral_stepDB_mul_G_mul_stepDB hdt h1 h2 h3 hν₁ hν₂ hν₃ hG
  let Dsum := (w₁ : ℂ) • D1G (ε₁ : ℂ) G + (w₂ : ℂ) • D2G (ε₂ : ℂ) G + (w₃ : ℂ) • D3G (ε₃ : ℂ) G
  have h_untr : ∫ st, untransformedStepG ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ sqrtU ν₁ ν₂ ν₃ dt st G
      ∂hubbardStepMeasure Γ =
      L₀ * (Complex.I • ((dt : ℂ) • h₀) + ((u * dt / 2 : ℝ) : ℂ) • Dsum) * R₀ := by
    have heq (st : HubbardStepNoise Γ) :
        untransformedStepG ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ sqrtU ν₁ ν₂ ν₃ dt st G =
          L₀ * (Complex.I • ((dt : ℂ) • h₀) + ((u * dt / 2 : ℝ) : ℂ) • Dsum) * R₀ +
          L₀ * ((Complex.I * sqrtU) • B st) * R₀ := by
      rw [untransformedStepG_def, ← Matrix.smul_mul, ← Matrix.smul_mul,
        ← Matrix.add_mul, ← Matrix.mul_add]
      change L₀ * (Complex.I • ((dt : ℂ) • h₀) + Complex.I • (sqrtU • B st) +
          ((u * dt / 2 : ℝ) : ℂ) • Dsum) * R₀ = _
      congr 2; simp only [smul_smul]; abel
    have hcB : Integrable (fun st ↦ (Complex.I * sqrtU) • B st) (hubbardStepMeasure Γ) :=
      hIB.smul (Complex.I * sqrtU)
    have hSB : Integrable (fun st ↦ L₀ * ((Complex.I * sqrtU) • B st) * R₀)
        (hubbardStepMeasure Γ) :=
      integrable_sandwich L₀ R₀ hcB
    simp_rw [heq]
    rw [integral_add (integrable_const _) hSB, integral_const, probReal_univ, one_smul,
      integral_sandwich L₀ R₀ hcB, integral_smul, hVB]
    simp
  let Llin := fun st : HubbardStepNoise Γ ↦
    (Complex.I * sqrtU) • B st +
      ((1 / 2 : ℂ) * (dt : ℂ) * sqrtU) • ((h₀ * G) * B st + B st * (G * h₀))
  have hL1 : Integrable (fun st ↦ (Complex.I * sqrtU) • B st) (hubbardStepMeasure Γ) :=
    hIB.smul (Complex.I * sqrtU)
  have hL2_inner : Integrable (fun st ↦ (h₀ * G) * B st + B st * (G * h₀))
      (hubbardStepMeasure Γ) :=
    (integrable_mul_left (h₀ * G) hIB).add (integrable_mul_right (G * h₀) hIB)
  have hL2 : Integrable (fun st ↦
      ((1 / 2 : ℂ) * (dt : ℂ) * sqrtU) • ((h₀ * G) * B st + B st * (G * h₀)))
      (hubbardStepMeasure Γ) :=
    hL2_inner.smul ((1 / 2 : ℂ) * (dt : ℂ) * sqrtU)
  have hL_int : Integrable Llin (hubbardStepMeasure Γ) := hL1.add hL2
  have hL_zero : ∫ st, Llin st ∂hubbardStepMeasure Γ = 0 := by
    dsimp only [Llin]
    rw [integral_add hL1 hL2, integral_smul, integral_smul,
      integral_add (integrable_mul_left (h₀ * G) hIB) (integrable_mul_right (G * h₀) hIB),
      integral_mul_left (h₀ * G) hIB, integral_mul_right (G * h₀) hIB, hVB]
    simp
  have h_inner (st : HubbardStepNoise Γ) :
      (1 / 2 : ℂ) • ((1 - G) * (dh st - (1 / 2 : ℂ) • (dh st * G * dh st)) * (1 + G)) =
        L₀ * (Complex.I • ((dt : ℂ) • h₀) + ((dt ^ 2 / 2 : ℝ) : ℂ) • (h₀ * G * h₀) +
          ((u : ℂ) / 2) • (B st * G * B st) + Llin st) * R₀ := by
    have hdh : dh st = Complex.I • ((dt : ℂ) • h₀) + (Complex.I * sqrtU) • B st := by
      simpa [dh, h₀, B, smul_smul] using
        hubbardStepDh_eq_h0_add_stepDB ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st
    rw [← Matrix.smul_mul, ← Matrix.smul_mul]
    change L₀ * (dh st - (1 / 2 : ℂ) • (dh st * G * dh st)) * R₀ = _
    congr 2; rw [hdh]
    ext x y
    simp only [Llin, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
      Matrix.mul_add, smul_add, smul_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
    linear_combination (1 / 2 : ℂ) * (B st * (G * B st)) x y * hsqrtU -
      ((1 / 2 : ℂ) * ((dt : ℂ) ^ 2 * (h₀ * (G * h₀)) x y) +
        (1 / 2 : ℂ) * ((dt : ℂ) * sqrtU * ((h₀ * (G * B st)) x y + (B st * (G * h₀)) x y)) +
        (1 / 2 : ℂ) * (sqrtU ^ 2 * (B st * (G * B st)) x y)) * Complex.I_sq
  have hBGs : Integrable (fun st ↦ ((u : ℂ) / 2) • (B st * G * B st)) (hubbardStepMeasure Γ) :=
    hIBG.smul ((u : ℂ) / 2)
  have hcBGs : Integrable (fun st ↦
      (Complex.I • ((dt : ℂ) • h₀) + ((dt ^ 2 / 2 : ℝ) : ℂ) • (h₀ * G * h₀)) +
        ((u : ℂ) / 2) • (B st * G * B st)) (hubbardStepMeasure Γ) :=
    (integrable_const _).add hBGs
  have htot_int : Integrable (fun st ↦
      Complex.I • ((dt : ℂ) • h₀) + ((dt ^ 2 / 2 : ℝ) : ℂ) • (h₀ * G * h₀) +
        ((u : ℂ) / 2) • (B st * G * B st) + Llin st) (hubbardStepMeasure Γ) :=
    hcBGs.add hL_int
  simp_rw [h_inner]
  rw [integral_sandwich L₀ R₀ htot_int, integral_add hcBGs hL_int, hL_zero, add_zero,
    integral_add (integrable_const _) hBGs, integral_const, probReal_univ, one_smul,
    integral_smul, hVBG, h_untr]
  ext x y
  simp only [L₀, R₀, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, smul_add,
    smul_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat, h₀, Dsum, Matrix.mul_assoc]
  ring

omit [Fintype Γ] in
private lemma D1G_zero_up_one_up (ε₁ : ℂ)
    (G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) (i : Γ) :
    D1G ε₁ G (0, .up, i) (1, .up, i) = -ε₁ * G (0, .up, i) (1, .up, i) := by
  change (-(ε₁ • diagExtract (subBlock G 0 .up 1 .up))) i i = _
  simp

omit [Fintype Γ] in
private lemma D2G_zero_up_one_up (ε₂ : ℂ)
    (G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) (i : Γ) :
    D2G ε₂ G (0, .up, i) (1, .up, i) = -G (0, .down, i) (1, .down, i) := by
  change (-diagExtract (subBlock G 0 .down 1 .down)) i i = _
  simp

omit [Fintype Γ] in
/-- The untransformed drift combination $w_1 D_1 G + w_2 D_2 G + w_3 D_3 G$ depends genuinely on
both the signs $\varepsilon_i \in \{\pm 1\}$ and the channel weights $w_i$ ($w_1 + w_2 + w_3 = 1$)
for skew-symmetric Majorana correlation matrices $G^T = -G$ on any nonempty lattice $\Gamma$. -/
theorem untransformed_drift_depends_on_hs_params [Nonempty Γ] :
    ∃ G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ, Gᵀ = -G ∧
      ((1 : ℂ) • D1G (1 : ℂ) G + (0 : ℂ) • D2G (1 : ℂ) G + (0 : ℂ) • D3G (1 : ℂ) G ≠
        (1 : ℂ) • D1G (-1 : ℂ) G + (0 : ℂ) • D2G (1 : ℂ) G + (0 : ℂ) • D3G (1 : ℂ) G) ∧
      ((1 : ℂ) • D1G (1 : ℂ) G + (0 : ℂ) • D2G (1 : ℂ) G + (0 : ℂ) • D3G (1 : ℂ) G ≠
        (0 : ℂ) • D1G (1 : ℂ) G + (1 : ℂ) • D2G (1 : ℂ) G + (0 : ℂ) • D3G (1 : ℂ) G) := by
  obtain ⟨i₀⟩ := ‹Nonempty Γ›
  let p : MajoranaIdx Γ := (0, .up, i₀)
  let q : MajoranaIdx Γ := (1, .up, i₀)
  let G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ :=
    Matrix.single p q (1 : ℂ) - Matrix.single q p (1 : ℂ)
  have hskew : Gᵀ = -G := by
    rw [Matrix.transpose_sub, Matrix.transpose_single, Matrix.transpose_single, neg_sub]
  refine ⟨G, hskew, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hval := congr_fun (congr_fun heq p) q
    simp only [one_smul, zero_smul, add_zero, p, q, D1G_zero_up_one_up, G, Matrix.sub_apply,
      Matrix.single_apply, Prod.mk.injEq, and_self, ↓reduceIte, zero_ne_one, one_ne_zero,
      false_and, sub_zero] at hval
    norm_num at hval
  · have hval := congr_fun (congr_fun heq p) q
    simp only [one_smul, zero_smul, zero_add, add_zero, p, q, D1G_zero_up_one_up,
      D2G_zero_up_one_up, G, Matrix.sub_apply, Matrix.single_apply, Prod.mk.injEq, and_self,
      ↓reduceIte, zero_ne_one, one_ne_zero, reduceCtorEq, false_and, sub_zero] at hval
    norm_num at hval

end Theorem53c

/-! ### Section 5: Theorem 5.3(d) — Untransformed SDE for Pfaffian Weight $Z$ -/

section Theorem53d

private lemma blockPfMat_apply_raw {n : ℕ}
    (A B C D : Matrix (Fin (4 * n)) (Fin (4 * n)) ℂ) (i j : Fin (2 * (4 * n))) :
    blockPfMat A B C D i j =
      Matrix.fromBlocks A B C D ((blockReindex n).symm i) ((blockReindex n).symm j) := rfl

/-- Bridge relating `blockPfaffian A B` to the Pfaffian of `blockPfMat` under `majoranaEquiv Γ`. -/
theorem blockPfaffian_eq_blockPfMat_pfaffian {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (A B : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    blockPfaffian A B =
      (blockPfMat (A.reindex (majoranaEquiv Γ) (majoranaEquiv Γ)) (-1) 1
        (B.reindex (majoranaEquiv Γ) (majoranaEquiv Γ))).pfaffian := by
  refine congrArg Matrix.pfaffian ?_
  ext i j
  change Matrix.fromBlocks A (-1) 1 B
      ((Equiv.sumCongr (majoranaEquiv Γ).symm (majoranaEquiv Γ).symm)
        ((blockReindex (Fintype.card Γ)).symm i))
      ((Equiv.sumCongr (majoranaEquiv Γ).symm (majoranaEquiv Γ).symm)
        ((blockReindex (Fintype.card Γ)).symm j)) =
    Matrix.fromBlocks (A.reindex (majoranaEquiv Γ) (majoranaEquiv Γ)) (-1) 1
      (B.reindex (majoranaEquiv Γ) (majoranaEquiv Γ))
      ((blockReindex (Fintype.card Γ)).symm i) ((blockReindex (Fintype.card Γ)).symm j)
  rcases (blockReindex (Fintype.card Γ)).symm i with a | a <;>
    rcases (blockReindex (Fintype.card Γ)).symm j with b | b <;>
    simp [Matrix.one_apply, (majoranaEquiv Γ).symm.injective.eq_iff]

private lemma matrix_exp_neg_sub_quad_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Asymptotics.IsBigO (𝓝 (0 : Matrix ι ι ℂ))
      (fun M : Matrix ι ι ℂ ↦ NormedSpace.exp (-M) - (1 - M + (1 / 2 : ℂ) • (M * M)))
      (fun M ↦ ‖M‖ ^ 3) := by
  have hn := (matrix_exp_sub_quad_isBigO (ι := ι)).comp_tendsto
    (continuous_neg.tendsto' (0 : Matrix ι ι ℂ) 0 neg_zero)
  refine hn.congr' (Filter.Eventually.of_forall fun M ↦ ?_)
    (Filter.Eventually.of_forall fun M ↦ by simp)
  dsimp only [Function.comp_apply]; rw [neg_mul_neg]; abel

private lemma matSinh_sub_id_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Asymptotics.IsBigO (𝓝 (0 : Matrix ι ι ℂ))
      (fun M : Matrix ι ι ℂ ↦ matSinh M - M) (fun M ↦ ‖M‖ ^ 3) := by
  have hdiff := ((matrix_exp_sub_quad_isBigO (ι := ι)).sub
    matrix_exp_neg_sub_quad_isBigO).const_smul_left (2⁻¹ : ℂ)
  refine hdiff.congr' (Filter.Eventually.of_forall fun M ↦ ?_) Filter.EventuallyEq.rfl
  change (2⁻¹ : ℂ) • ((NormedSpace.exp M - (1 + M + (1 / 2 : ℂ) • (M * M))) -
      (NormedSpace.exp (-M) - (1 - M + (1 / 2 : ℂ) • (M * M)))) =
    (2⁻¹ : ℂ) • (NormedSpace.exp M - NormedSpace.exp (-M)) - M
  ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]; ring

private lemma matTanh_half_sub_half_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Asymptotics.IsBigO (𝓝 (0 : Matrix ι ι ℂ))
      (fun M : Matrix ι ι ℂ ↦ matTanh ((2⁻¹ : ℂ) • M) - (1 / 2 : ℂ) • M)
      (fun M ↦ ‖M‖ ^ 3) := by
  let A₀ : Matrix ι ι ℂ := (2 : ℂ) • 1
  have hA₀ : IsUnit A₀.det := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ two_ne_zero)
  have hcontE : Continuous (fun M : Matrix ι ι ℂ ↦ 1 + NormedSpace.exp (-M)) :=
    continuous_const.add (NormedSpace.exp_continuous.comp continuous_neg)
  have hE0 : (1 : Matrix ι ι ℂ) + NormedSpace.exp (-(0 : Matrix ι ι ℂ)) = A₀ := by
    simp [A₀, two_smul]
  have hcont_inv : ContinuousAt (Inv.inv : Matrix ι ι ℂ → Matrix ι ι ℂ)
      (1 + NormedSpace.exp (-(0 : Matrix ι ι ℂ))) := by
    rw [hE0]
    exact continuousAt_matrix_inv A₀
      (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hA₀.ne_zero)
  have hev : ∀ᶠ M : Matrix ι ι ℂ in 𝓝 0,
      IsUnit (1 + NormedSpace.exp (-M)).det ∧ ‖(1 + NormedSpace.exp (-M))⁻¹‖ ≤ ‖A₀⁻¹‖ + 1 :=
    ((hcontE.matrix_det.continuousAt.eventually_ne
      (by rw [hE0]; exact hA₀.ne_zero)).mono fun _ ↦ isUnit_iff_ne_zero.mpr).and
      (((ContinuousAt.comp (f := fun M : Matrix ι ι ℂ ↦ 1 + NormedSpace.exp (-M))
        hcont_inv hcontE.continuousAt).norm.eventually
        (gt_mem_nhds (by rw [hE0]; linarith :
          ‖(1 + NormedSpace.exp (-(0 : Matrix ι ι ℂ)))⁻¹‖ < ‖A₀⁻¹‖ + 1))).mono fun _ h ↦ h.le)
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp (matrix_exp_neg_sub_quad_isBigO (ι := ι))
  refine Asymptotics.isBigO_iff.mpr
    ⟨(max c 0 + 1 / 4 + (1 / 2) * max c 0) * (‖A₀⁻¹‖ + 1), ?_⟩
  filter_upwards [hev, hc, Metric.ball_mem_nhds (0 : Matrix ι ι ℂ) zero_lt_one] with M
    ⟨hu, hinv_le⟩ hR hball
  have hM1 : ‖M‖ ≤ 1 := (by simpa [Metric.mem_ball] using hball : ‖M‖ < 1).le
  let R₃ := NormedSpace.exp (-M) - (1 - M + (1 / 2 : ℂ) • (M * M))
  have hR_le : ‖R₃‖ ≤ max c 0 * ‖M‖ ^ 3 := by
    have := hR.trans (mul_le_mul_of_nonneg_right (le_max_left c 0) (norm_nonneg (‖M‖ ^ 3)))
    rwa [Real.norm_of_nonneg (pow_nonneg (norm_nonneg M) 3)] at this
  have halg : matTanh ((2⁻¹ : ℂ) • M) - (1 / 2 : ℂ) • M =
      (-R₃ - (1 / 4 : ℂ) • (M * (M * M)) - (1 / 2 : ℂ) • (M * R₃)) *
        (1 + NormedSpace.exp (-M))⁻¹ := by
    rw [matTanh_half_eq,
      show (1 / 2 : ℂ) • M = ((1 / 2 : ℂ) • (M * (1 + NormedSpace.exp (-M)))) *
        (1 + NormedSpace.exp (-M))⁻¹ by
        rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one],
      ← Matrix.sub_mul]
    congr 1
    rw [show NormedSpace.exp (-M) = 1 - M + (1 / 2 : ℂ) • (M * M) + R₃ by simp [R₃]]
    ext i j; simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, smul_add,
      smul_sub, smul_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul]; ring
  rw [halg, Real.norm_of_nonneg (pow_nonneg (norm_nonneg M) 3)]
  have hnum : ‖-R₃ - (1 / 4 : ℂ) • (M * (M * M)) - (1 / 2 : ℂ) • (M * R₃)‖ ≤
      (max c 0 + 1 / 4 + (1 / 2) * max c 0) * ‖M‖ ^ 3 := by
    have hcube : ‖M * (M * M)‖ ≤ ‖M‖ ^ 3 := by
      calc ‖M * (M * M)‖ ≤ ‖M‖ * ‖M * M‖ := norm_mul_le _ _
        _ ≤ ‖M‖ * (‖M‖ * ‖M‖) := by gcongr; exact norm_mul_le _ _
        _ = ‖M‖ ^ 3 := by ring
    have hMR : ‖M * R₃‖ ≤ max c 0 * ‖M‖ ^ 3 :=
      (norm_mul_le _ _).trans
        ((mul_le_mul hM1 hR_le (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    calc ‖-R₃ - (1 / 4 : ℂ) • (M * (M * M)) - (1 / 2 : ℂ) • (M * R₃)‖
        ≤ ‖-R₃ - (1 / 4 : ℂ) • (M * (M * M))‖ + ‖(1 / 2 : ℂ) • (M * R₃)‖ := norm_sub_le _ _
      _ ≤ ‖R₃‖ + ‖(1 / 4 : ℂ) • (M * (M * M))‖ + ‖(1 / 2 : ℂ) • (M * R₃)‖ := by
          gcongr; exact (norm_sub_le _ _).trans_eq (by rw [norm_neg])
      _ = ‖R₃‖ + (1 / 4 : ℝ) * ‖M * (M * M)‖ + (1 / 2 : ℝ) * ‖M * R₃‖ := by
          simp only [norm_smul]; norm_num
      _ ≤ max c 0 * ‖M‖ ^ 3 + (1 / 4 : ℝ) * ‖M‖ ^ 3 + (1 / 2 : ℝ) * (max c 0 * ‖M‖ ^ 3) := by
          gcongr
      _ = (max c 0 + 1 / 4 + (1 / 2) * max c 0) * ‖M‖ ^ 3 := by ring
  calc ‖(-R₃ - (1 / 4 : ℂ) • (M * (M * M)) - (1 / 2 : ℂ) • (M * R₃)) *
        (1 + NormedSpace.exp (-M))⁻¹‖
      ≤ ‖-R₃ - (1 / 4 : ℂ) • (M * (M * M)) - (1 / 2 : ℂ) • (M * R₃)‖ *
          ‖(1 + NormedSpace.exp (-M))⁻¹‖ := norm_mul_le _ _
    _ ≤ ((max c 0 + 1 / 4 + (1 / 2) * max c 0) * ‖M‖ ^ 3) * (‖A₀⁻¹‖ + 1) :=
        mul_le_mul hnum hinv_le (norm_nonneg _) (by positivity)
    _ = (max c 0 + 1 / 4 + (1 / 2) * max c 0) * (‖A₀⁻¹‖ + 1) * ‖M‖ ^ 3 := by ring

/-- Cubic remainder $\tanh(z H / 2) - \frac{z}{2} H = O(z^3)$ as $z \to 0$ in $\mathbb{C}$. -/
theorem matTanh_half_smul_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) :
    Asymptotics.IsBigO (𝓝 (0 : ℂ))
      (fun z : ℂ ↦ matTanh ((2⁻¹ : ℂ) • (z • H)) - (z / 2) • H)
      (fun z : ℂ ↦ z ^ 3) := by
  have h0 : Tendsto (fun z : ℂ ↦ z • H) (𝓝 0) (𝓝 0) :=
    (continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℂ H)
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp (matTanh_half_sub_half_isBigO.comp_tendsto h0)
  refine Asymptotics.isBigO_iff.mpr ⟨c * ‖H‖ ^ 3, hc.mono fun z hz ↦ ?_⟩
  dsimp only [Function.comp_apply] at hz
  rw [smul_smul (1 / 2 : ℂ) z H, show (1 / 2 : ℂ) * z = z / 2 by ring,
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3), norm_smul] at hz
  simpa [norm_pow, mul_pow, mul_assoc, mul_comm (‖z‖ ^ 3)] using hz

/-- Cubic remainder $\sqrt{2}\sinh(z H / 4) - \frac{\sqrt{2}}{4} z H = O(z^3)$ as $z \to 0$ in
$\mathbb{C}$. -/
theorem sqrt_two_matSinh_quarter_smul_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) :
    Asymptotics.IsBigO (𝓝 (0 : ℂ))
      (fun z : ℂ ↦ (Real.sqrt 2 : ℂ) • matSinh ((4⁻¹ : ℂ) • (z • H)) -
        ((Real.sqrt 2 : ℂ) / 4 * z) • H)
      (fun z : ℂ ↦ z ^ 3) := by
  have h0 : Tendsto (fun z : ℂ ↦ (4⁻¹ : ℂ) • (z • H)) (𝓝 0) (𝓝 0) :=
    ((continuous_id.smul continuous_const).const_smul (4⁻¹ : ℂ)).tendsto' 0 0 (by simp)
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp
    ((matSinh_sub_id_isBigO.comp_tendsto h0).const_smul_left (Real.sqrt 2 : ℂ))
  refine Asymptotics.isBigO_iff.mpr ⟨c * (‖(4⁻¹ : ℂ)‖ * ‖H‖) ^ 3, hc.mono fun z hz ↦ ?_⟩
  dsimp only [Pi.smul_apply, Function.comp_apply] at hz
  rw [smul_sub, smul_smul (Real.sqrt 2 : ℂ), smul_smul (_ * _),
    show (Real.sqrt 2 : ℂ) * 4⁻¹ * z = (Real.sqrt 2 : ℂ) / 4 * z by ring,
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3), norm_smul, norm_smul] at hz
  rw [norm_pow]
  calc ‖(Real.sqrt 2 : ℂ) • matSinh ((4⁻¹ : ℂ) • (z • H)) - ((Real.sqrt 2 : ℂ) / 4 * z) • H‖
      ≤ c * (‖(4⁻¹ : ℂ)‖ * (‖z‖ * ‖H‖)) ^ 3 := hz
    _ = c * (‖(4⁻¹ : ℂ)‖ * ‖H‖) ^ 3 * ‖z‖ ^ 3 := by ring

private lemma analyticAt_pfaffian :
    ∀ {m : ℕ} (M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ), AnalyticAt ℂ Matrix.pfaffian M
  | 0, M => by
    have h0 : (Matrix.pfaffian : Matrix (Fin (2 * 0)) (Fin (2 * 0)) ℂ → ℂ) = fun _ ↦ 1 :=
      funext Matrix.pfaffian_zero_dim
    exact h0.symm ▸ analyticAt_const
  | m + 1, M => by
    let entryL (j : Fin (2 * m + 1)) :
        Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℂ →L[ℂ] ℂ :=
      { toFun := fun A ↦ A 0 j.succ, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        cont := (continuous_apply j.succ).comp (continuous_apply 0) }
    let subL (j : Fin (2 * m + 1)) :
        Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℂ →L[ℂ]
          Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
      { toFun := fun A ↦ A.submatrix (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove)
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        cont := continuous_pi fun a ↦ continuous_pi fun b ↦
          (continuous_apply (Fin.succ (j.succAbove b))).comp
            (continuous_apply (Fin.succ (j.succAbove a))) }
    have hfn : (Matrix.pfaffian : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℂ → ℂ) =
        fun A ↦ ∑ j : Fin (2 * m + 1),
          ((-1 : ℂ) ^ (j : ℕ) * entryL j A) * Matrix.pfaffian (subL j A) :=
      funext fun A ↦ Matrix.pfaffian_succ m A
    rw [hfn]
    have hsum : ∀ s : Finset (Fin (2 * m + 1)),
        AnalyticAt ℂ (fun A ↦ ∑ j ∈ s,
          ((-1 : ℂ) ^ (j : ℕ) * entryL j A) * Matrix.pfaffian (subL j A)) M := fun s ↦ by
      induction s using Finset.induction with
      | empty => simpa using analyticAt_const
      | insert j s hjs ih =>
        simp_rw [Finset.sum_insert hjs]
        exact ((analyticAt_const.mul ((entryL j).analyticAt M)).mul
          ((analyticAt_pfaffian (subL j M)).comp ((subL j).analyticAt M))).add ih
    exact hsum Finset.univ

private lemma quad_poly_eq_zero_of_isBigO_cube {a₀ a₁ a₂ : ℂ}
    (h : Asymptotics.IsBigO (𝓝 (0 : ℂ)) (fun t : ℂ ↦ a₀ + a₁ * t + a₂ * t ^ 2)
      (fun t : ℂ ↦ t ^ 3)) : a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 := by
  obtain ⟨K, hK⟩ := Asymptotics.isBigO_iff.mp h
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hK
  have ha₀ : a₀ = 0 := by have h0 := hball (y := 0) (by simpa using hδ); simpa using h0
  subst ha₀
  let rseq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hseq : Tendsto rseq atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ha₁ : a₁ = 0 := by
    have hcont : Continuous (fun r : ℝ ↦ ‖a₁ + a₂ * (r : ℂ)‖) := by fun_prop
    have hlim : Tendsto (fun k : ℕ ↦ ‖a₁ + a₂ * (rseq k : ℂ)‖) atTop (𝓝 ‖a₁‖) :=
      (hcont.tendsto' 0 ‖a₁‖ (by simp)).comp hseq
    have hzero : Tendsto (fun k : ℕ ↦ ‖a₁ + a₂ * (rseq k : ℂ)‖) atTop (𝓝 0) := by
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa using (hseq.pow 2).const_mul K)
      filter_upwards [hseq.eventually (Metric.ball_mem_nhds 0 hδ)] with k hk
      have hr : 0 < rseq k := inv_pos.mpr (by positivity)
      have hb := hball (y := (rseq k : ℂ)) (by simpa [Metric.mem_ball, Complex.dist_eq,
        Complex.norm_real] using hk)
      rw [zero_add,
        show a₁ * (rseq k : ℂ) + a₂ * (rseq k : ℂ) ^ 2 =
          (rseq k : ℂ) * (a₁ + a₂ * (rseq k : ℂ)) by ring,
        norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le] at hb
      exact le_of_mul_le_mul_left (hb.trans_eq (by ring)) hr
    exact norm_eq_zero.mp (tendsto_nhds_unique hlim hzero)
  subst ha₁
  have ha₂ : a₂ = 0 := by
    have hzero : Tendsto (fun _ : ℕ ↦ ‖a₂‖) atTop (𝓝 0) := by
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa using hseq.const_mul K)
      filter_upwards [hseq.eventually (Metric.ball_mem_nhds 0 hδ)] with k hk
      have hr : 0 < rseq k := inv_pos.mpr (by positivity)
      have hb := hball (y := (rseq k : ℂ)) (by simpa [Metric.mem_ball, Complex.dist_eq,
        Complex.norm_real] using hk)
      rw [zero_add, zero_mul, zero_add, norm_mul, norm_pow, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr.le] at hb
      exact le_of_mul_le_mul_left
        (by linear_combination hb : rseq k ^ 2 * ‖a₂‖ ≤ rseq k ^ 2 * (K * rseq k))
        (pow_pos hr 2)
    exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hzero)
  exact ⟨rfl, rfl, ha₂⟩

/-- Single-step Han–Wan–Yao Pfaffian factor multiplying $Z_{k-1}$ in the exact recursion. -/
noncomputable def pfaffianStepFactor {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (G dh : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) : ℂ :=
  blockPfaffian G (matTanh ((2⁻¹ : ℂ) • dh)) *
    blockPfaffian ((Real.sqrt 2 : ℂ) • matSinh ((4⁻¹ : ℂ) • dh))
      ((Real.sqrt 2 : ℂ) • matSinh ((4⁻¹ : ℂ) • dh))

theorem pfaffianStepFactor_def {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (G dh : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    pfaffianStepFactor G dh =
      blockPfaffian G (matTanh ((2⁻¹ : ℂ) • dh)) *
        blockPfaffian ((Real.sqrt 2 : ℂ) • matSinh ((4⁻¹ : ℂ) • dh))
          ((Real.sqrt 2 : ℂ) • matSinh ((4⁻¹ : ℂ) • dh)) := by rfl

/-- Untransformed Euler–Itô increment `dZ` for the Pfaffian partition weight $Z$. -/
noncomputable def untransformedStepZ {Γ : Type*} [Fintype Γ]
    (G dh : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) (Z : ℂ) : ℂ :=
  ((1 / 4 : ℂ) * (G * dh).trace + (1 / 32 : ℂ) * (G * dh).trace ^ 2 -
    (1 / 16 : ℂ) * (G * dh * G * dh).trace + (1 / 16 : ℂ) * (dh * dh).trace) * Z

theorem untransformedStepZ_def {Γ : Type*} [Fintype Γ]
    (G dh : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) (Z : ℂ) :
    untransformedStepZ G dh Z =
      ((1 / 4 : ℂ) * (G * dh).trace + (1 / 32 : ℂ) * (G * dh).trace ^ 2 -
        (1 / 16 : ℂ) * (G * dh * G * dh).trace + (1 / 16 : ℂ) * (dh * dh).trace) * Z := by rfl

private lemma pfaffianStepFactor_sub_quad_isBigO_skew {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ} (hG : Gᵀ = -G)
    {dh : ℝ → Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ} (hdh_skew : ∀ τ, (dh τ)ᵀ = -dh τ)
    (hdhO : Asymptotics.IsBigO (𝓝 (0 : ℝ)) dh (fun τ : ℝ ↦ τ)) :
    Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun τ : ℝ ↦ pfaffianStepFactor G (dh τ) -
        (1 + (1 / 4 : ℂ) * (G * dh τ).trace + (1 / 32 : ℂ) * (G * dh τ).trace ^ 2 -
          (1 / 16 : ℂ) * (G * dh τ * G * dh τ).trace + (1 / 16 : ℂ) * (dh τ * dh τ).trace))
      (fun τ : ℝ ↦ τ ^ 3) := by
  let e := majoranaEquiv Γ
  let n := Fintype.card Γ
  let G' : Matrix (Fin (4 * n)) (Fin (4 * n)) ℂ := G.reindex e e
  have hG' : G'ᵀ = -G' := by ext a b; exact congr_fun (congr_fun hG (e.symm a)) (e.symm b)
  let reL : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ →L[ℝ]
      Matrix (Fin (4 * n)) (Fin (4 * n)) ℂ :=
    { toFun := fun M ↦ M.reindex e e, map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl
      cont := continuous_pi fun a ↦ continuous_pi fun b ↦
        (continuous_apply (e.symm b)).comp (continuous_apply (e.symm a)) }
  have hreL (M : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) : reL M = M.reindex e e := rfl
  let L₁ : Matrix (Fin (4 * n)) (Fin (4 * n)) ℂ →L[ℂ]
      Matrix (Fin (2 * (4 * n))) (Fin (2 * (4 * n))) ℂ :=
    { toFun := fun B ↦ blockPfMat 0 0 0 B
      map_add' := fun B₁ B₂ ↦ by
        ext i j; simp only [Matrix.add_apply, blockPfMat_apply_raw]
        rcases (blockReindex n).symm i with a | a <;>
          rcases (blockReindex n).symm j with b | b <;> simp
      map_smul' := fun c B ↦ by
        ext i j; simp only [Matrix.smul_apply, RingHom.id_apply, blockPfMat_apply_raw]
        rcases (blockReindex n).symm i with a | a <;>
          rcases (blockReindex n).symm j with b | b <;> simp
      cont := continuous_pi fun i ↦ continuous_pi fun j ↦ by
        simp only [blockPfMat_apply_raw]
        rcases (blockReindex n).symm i with a | a <;>
          rcases (blockReindex n).symm j with b | b <;>
          first | exact continuous_const | exact (continuous_apply b).comp (continuous_apply a) }
  let L₂ : Matrix (Fin (4 * n)) (Fin (4 * n)) ℂ →L[ℂ]
      Matrix (Fin (2 * (4 * n))) (Fin (2 * (4 * n))) ℂ :=
    { toFun := fun S ↦ blockPfMat S 0 0 S
      map_add' := fun S₁ S₂ ↦ by
        ext i j; simp only [Matrix.add_apply, blockPfMat_apply_raw]
        rcases (blockReindex n).symm i with a | a <;>
          rcases (blockReindex n).symm j with b | b <;> simp
      map_smul' := fun c S ↦ by
        ext i j; simp only [Matrix.smul_apply, RingHom.id_apply, blockPfMat_apply_raw]
        rcases (blockReindex n).symm i with a | a <;>
          rcases (blockReindex n).symm j with b | b <;> simp
      cont := continuous_pi fun i ↦ continuous_pi fun j ↦ by
        simp only [blockPfMat_apply_raw]
        rcases (blockReindex n).symm i with a | a <;>
          rcases (blockReindex n).symm j with b | b <;>
          first | exact continuous_const | exact (continuous_apply b).comp (continuous_apply a) }
  let M₁₀ := blockPfMat G' (-1) 1 0
  let M₂₀ := blockPfMat (0 : Matrix (Fin (4 * n)) (Fin (4 * n)) ℂ) (-1) 1 0
  have hL₁ (B : Matrix (Fin (4 * n)) (Fin (4 * n)) ℂ) : L₁ B = blockPfMat 0 0 0 B := rfl
  have hL₂ (S : Matrix (Fin (4 * n)) (Fin (4 * n)) ℂ) : L₂ S = blockPfMat S 0 0 S := rfl
  have hB1 (B : Matrix (Fin (4 * n)) (Fin (4 * n)) ℂ) : blockPfMat G' (-1) 1 B = M₁₀ + L₁ B := by
    ext i j; simp only [M₁₀, hL₁, Matrix.add_apply, blockPfMat_apply_raw]
    rcases (blockReindex n).symm i with a | a <;> rcases (blockReindex n).symm j with b | b <;> simp
  have hB2 (S : Matrix (Fin (4 * n)) (Fin (4 * n)) ℂ) : blockPfMat S (-1) 1 S = M₂₀ + L₂ S := by
    ext i j; simp only [M₂₀, hL₂, Matrix.add_apply, blockPfMat_apply_raw]
    rcases (blockReindex n).symm i with a | a <;> rcases (blockReindex n).symm j with b | b <;> simp
  let Φ : Matrix (Fin (4 * n)) (Fin (4 * n)) ℂ → ℂ := fun H ↦
    (blockPfMat G' (-1) 1 ((1 / 2 : ℂ) • H)).pfaffian *
      (blockPfMat (((Real.sqrt 2 : ℂ) / 4) • H) (-1) 1 (((Real.sqrt 2 : ℂ) / 4) • H)).pfaffian
  have hΦ_an : AnalyticAt ℂ Φ 0 := by
    have heq : Φ = fun H ↦ Matrix.pfaffian (M₁₀ + L₁ ((1 / 2 : ℂ) • H)) *
        Matrix.pfaffian (M₂₀ + L₂ (((Real.sqrt 2 : ℂ) / 4) • H)) :=
      funext fun H ↦ by rw [← hB1, ← hB2]
    rw [heq]
    exact ((analyticAt_pfaffian _).comp (analyticAt_const.add ((L₁.analyticAt _).comp
      ((ContinuousLinearMap.lsmul ℂ ℂ (1 / 2 : ℂ)).analyticAt 0)))).mul
      ((analyticAt_pfaffian _).comp (analyticAt_const.add ((L₂.analyticAt _).comp
        ((ContinuousLinearMap.lsmul ℂ ℂ ((Real.sqrt 2 : ℂ) / 4)).analyticAt 0))))
  obtain ⟨p, hp⟩ := hΦ_an
  have hp_skew : ∀ H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℂ, Hᵀ = -H →
      p.partialSum 3 H = 1 + (1 / 4 : ℂ) * (G' * H).trace +
        (1 / 32 : ℂ) * (G' * H).trace ^ 2 - (1 / 16 : ℂ) * (G' * H * G' * H).trace +
        (1 / 16 : ℂ) * (H * H).trace := by
    intro H hH
    have hps_ray (t : ℂ) : p.partialSum 3 (t • H) =
        p 0 (fun _ ↦ 0) + p 1 (fun _ ↦ H) * t + p 2 (fun _ ↦ H) * t ^ 2 := by
      simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
        ContinuousMultilinearMap.map_smul_univ, Fin.prod_const, pow_zero, pow_one, smul_eq_mul]
      rw [show (fun _ : Fin 0 ↦ H) = (fun _ : Fin 0 ↦ 0) from Subsingleton.elim _ _]; ring
    have hO1 : Asymptotics.IsBigO (𝓝 (0 : ℂ))
        (fun t : ℂ ↦ Φ (t • H) - p.partialSum 3 (t • H)) (fun t : ℂ ↦ t ^ 3) := by
      have h0 : Tendsto (fun t : ℂ ↦ t • H) (𝓝 0) (𝓝 0) :=
        (continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℂ H)
      obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp ((hp.isBigO_sub_partialSum_pow 3).comp_tendsto h0)
      refine Asymptotics.isBigO_iff.mpr ⟨c * ‖H‖ ^ 3, hc.mono fun t ht ↦ ?_⟩
      dsimp only [Function.comp_apply] at ht
      rw [zero_add, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3), norm_smul] at ht
      simpa [norm_pow, mul_pow, mul_assoc, mul_comm (‖t‖ ^ 3)] using ht
    obtain ⟨R, hR⟩ := pfaffian_product_expansion hG' hH
    have hO2 : Asymptotics.IsBigO (𝓝 (0 : ℂ))
        (fun t : ℂ ↦ Φ (t • H) - (1 + (t / 4) * (G' * H).trace +
          (t ^ 2 / 32) * (G' * H).trace ^ 2 - (t ^ 2 / 16) * (G' * H * G' * H).trace +
          (t ^ 2 / 16) * (H * H).trace)) (fun t : ℂ ↦ t ^ 3) := by
      rw [show (fun t : ℂ ↦ Φ (t • H) - (1 + (t / 4) * (G' * H).trace +
          (t ^ 2 / 32) * (G' * H).trace ^ 2 - (t ^ 2 / 16) * (G' * H * G' * H).trace +
          (t ^ 2 / 16) * (H * H).trace)) = fun t : ℂ ↦ t ^ 3 * R.eval t from funext fun t ↦ by
        have ht := hR t
        simp only [Φ, smul_smul, show (1 / 2 : ℂ) * t = t / 2 by ring] at ht ⊢
        linear_combination ht]
      simpa using (Asymptotics.isBigO_refl (fun t : ℂ ↦ t ^ 3) (𝓝 0)).mul
        (R.continuousAt.isBigO_one ℂ)
    have hdiff : Asymptotics.IsBigO (𝓝 (0 : ℂ))
        (fun t : ℂ ↦ (p 0 (fun _ ↦ 0) - 1) +
          (p 1 (fun _ ↦ H) - (1 / 4 : ℂ) * (G' * H).trace) * t +
          (p 2 (fun _ ↦ H) - ((1 / 32 : ℂ) * (G' * H).trace ^ 2 -
            (1 / 16 : ℂ) * (G' * H * G' * H).trace + (1 / 16 : ℂ) * (H * H).trace)) * t ^ 2)
        (fun t : ℂ ↦ t ^ 3) := by
      refine (hO2.sub hO1).congr' (Filter.Eventually.of_forall fun t ↦ ?_) Filter.EventuallyEq.rfl
      dsimp only; rw [hps_ray t]; ring
    obtain ⟨hc₀, hc₁, hc₂⟩ := quad_poly_eq_zero_of_isBigO_cube hdiff
    have h1 := hps_ray 1; rw [one_smul] at h1; linear_combination h1 + hc₀ + hc₁ + hc₂
  let dh' := fun τ : ℝ ↦ reL (dh τ)
  have hdh'_O : Asymptotics.IsBigO (𝓝 (0 : ℝ)) dh' (fun τ : ℝ ↦ τ) :=
    (reL.isBigO_comp dh (𝓝 0)).trans hdhO
  have hdh_0 : Tendsto dh (𝓝 (0 : ℝ)) (𝓝 0) :=
    tendsto_zero_of_isBigO_pow zero_lt_one (by simpa using hdhO)
  have hdh'_0 : Tendsto dh' (𝓝 (0 : ℝ)) (𝓝 0) :=
    (reL.continuous.tendsto' 0 0 (map_zero reL)).comp hdh_0
  have hΦ_rem : Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun τ : ℝ ↦ Φ (dh' τ) -
        (1 + (1 / 4 : ℂ) * (G * dh τ).trace + (1 / 32 : ℂ) * (G * dh τ).trace ^ 2 -
          (1 / 16 : ℂ) * (G * dh τ * G * dh τ).trace + (1 / 16 : ℂ) * (dh τ * dh τ).trace))
      (fun τ : ℝ ↦ τ ^ 3) := by
    have hps := ((hp.isBigO_sub_partialSum_pow 3).comp_tendsto hdh'_0).trans
      (isBigO_norm_pow_of_isBigO_id hdh'_O 3)
    refine hps.congr' (Filter.Eventually.of_forall fun τ ↦ ?_) Filter.EventuallyEq.rfl
    dsimp only [Function.comp_apply]
    have hsk : (dh' τ)ᵀ = -dh' τ := by
      ext a b; exact congr_fun (congr_fun (hdh_skew τ) (e.symm a)) (e.symm b)
    have hmul_re (X Y : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
        X.reindex e e * Y.reindex e e = (X * Y).reindex e e := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
    have htr_re (X : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
        (X.reindex e e).trace = X.trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp e.symm fun x ↦ X x x
    rw [zero_add, hp_skew (dh' τ) hsk]
    simp only [G', dh', hreL]
    rw [hmul_re, hmul_re, hmul_re, hmul_re, htr_re, htr_re, htr_re]
  have hlip_step : ∀ {M₀ : Matrix (Fin (2 * (4 * n))) (Fin (2 * (4 * n))) ℂ}
      (L : Matrix (Fin (4 * n)) (Fin (4 * n)) ℂ →L[ℂ]
        Matrix (Fin (2 * (4 * n))) (Fin (2 * (4 * n))) ℂ)
      {A B : ℝ → Matrix (Fin (4 * n)) (Fin (4 * n)) ℂ},
      Tendsto B (𝓝 0) (𝓝 0) →
      Asymptotics.IsBigO (𝓝 (0 : ℝ)) (fun τ ↦ A τ - B τ) (fun τ : ℝ ↦ τ ^ 3) →
      Asymptotics.IsBigO (𝓝 (0 : ℝ))
        (fun τ ↦ (M₀ + L (A τ)).pfaffian - (M₀ + L (B τ)).pfaffian) (fun τ : ℝ ↦ τ ^ 3) ∧
      Asymptotics.IsBigO (𝓝 (0 : ℝ)) (fun τ ↦ (M₀ + L (A τ)).pfaffian) (fun _ : ℝ ↦ (1 : ℝ)) ∧
      Asymptotics.IsBigO (𝓝 (0 : ℝ)) (fun τ ↦ (M₀ + L (B τ)).pfaffian) (fun _ : ℝ ↦ (1 : ℝ)) := by
    intro M₀ L A B hB0 hAB
    obtain ⟨K, u, hu, hlip⟩ :=
      ((analyticAt_pfaffian M₀).contDiffAt (n := 1)).exists_lipschitzOnWith
    have hA0 : Tendsto A (𝓝 0) (𝓝 0) := by
      simpa using (hB0.add (tendsto_zero_of_isBigO_pow (by decide) hAB)).congr fun τ ↦ by simp
    have htA : Tendsto (fun τ ↦ M₀ + L (A τ)) (𝓝 0) (𝓝 M₀) := by
      simpa using tendsto_const_nhds.add ((L.continuous.tendsto 0).comp hA0)
    have htB : Tendsto (fun τ ↦ M₀ + L (B τ)) (𝓝 0) (𝓝 M₀) := by
      simpa using tendsto_const_nhds.add ((L.continuous.tendsto 0).comp hB0)
    have hLAB : Asymptotics.IsBigO (𝓝 (0 : ℝ))
        (fun τ ↦ L (A τ - B τ)) (fun τ : ℝ ↦ τ ^ 3) :=
      ((L.restrictScalars ℝ).isBigO_comp (fun τ ↦ A τ - B τ) (𝓝 0)).trans hAB
    obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hLAB
    refine ⟨Asymptotics.isBigO_iff.mpr ⟨(K : ℝ) * max c 0, ?_⟩,
      ((analyticAt_pfaffian M₀).continuousAt.tendsto.comp htA).isBigO_one ℝ,
      ((analyticAt_pfaffian M₀).continuousAt.tendsto.comp htB).isBigO_one ℝ⟩
    filter_upwards [htA.eventually hu, htB.eventually hu, hc] with τ hmA hmB hτ
    rw [← dist_eq_norm]
    calc dist (M₀ + L (A τ)).pfaffian (M₀ + L (B τ)).pfaffian
        ≤ (K : ℝ) * dist (M₀ + L (A τ)) (M₀ + L (B τ)) := hlip.dist_le_mul _ hmA _ hmB
      _ = (K : ℝ) * ‖L (A τ - B τ)‖ := by rw [dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub]
      _ ≤ (K : ℝ) * (max c 0 * ‖τ ^ 3‖) := by
          gcongr; exact hτ.trans (mul_le_mul_of_nonneg_right (le_max_left c 0) (norm_nonneg _))
      _ = (K : ℝ) * max c 0 * ‖τ ^ 3‖ := by ring
  let T_nl := fun τ : ℝ ↦ reL (matTanh ((2⁻¹ : ℂ) • dh τ))
  let T_ln := fun τ : ℝ ↦ (1 / 2 : ℂ) • dh' τ
  let S_nl := fun τ : ℝ ↦ reL ((Real.sqrt 2 : ℂ) • matSinh ((4⁻¹ : ℂ) • dh τ))
  let S_ln := fun τ : ℝ ↦ ((Real.sqrt 2 : ℂ) / 4) • dh' τ
  have hT_diff : Asymptotics.IsBigO (𝓝 (0 : ℝ)) (fun τ ↦ T_nl τ - T_ln τ)
      (fun τ : ℝ ↦ τ ^ 3) := by
    have h1 := (matTanh_half_sub_half_isBigO.comp_tendsto hdh_0).trans
      (isBigO_norm_pow_of_isBigO_id hdhO 3)
    refine ((reL.isBigO_comp _ (𝓝 0)).trans h1).congr' (Filter.Eventually.of_forall fun τ ↦ ?_)
      Filter.EventuallyEq.rfl
    dsimp only [Function.comp_apply, T_nl, T_ln, dh']
    rw [hreL, hreL]; rfl
  have hS_diff : Asymptotics.IsBigO (𝓝 (0 : ℝ)) (fun τ ↦ S_nl τ - S_ln τ)
      (fun τ : ℝ ↦ τ ^ 3) := by
    have hq_O := hdhO.const_smul_left (4⁻¹ : ℂ)
    have h1 := ((matSinh_sub_id_isBigO.comp_tendsto
      (tendsto_zero_of_isBigO_pow zero_lt_one (by simpa using hq_O))).trans
      (isBigO_norm_pow_of_isBigO_id hq_O 3)).const_smul_left (Real.sqrt 2 : ℂ)
    refine ((reL.isBigO_comp _ (𝓝 0)).trans h1).congr' (Filter.Eventually.of_forall fun τ ↦ ?_)
      Filter.EventuallyEq.rfl
    dsimp only [Pi.smul_apply, Function.comp_apply, S_nl, S_ln, dh']
    change (Matrix.reindex e e)
        ((Real.sqrt 2 : ℂ) • (matSinh ((4⁻¹ : ℂ) • dh τ) - (4⁻¹ : ℂ) • dh τ)) =
      (Matrix.reindex e e) ((Real.sqrt 2 : ℂ) • matSinh ((4⁻¹ : ℂ) • dh τ)) -
        ((Real.sqrt 2 : ℂ) / 4) • (Matrix.reindex e e) (dh τ)
    ext a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      smul_eq_mul]
    ring
  obtain ⟨hP1_diff, hP1_bdd, _⟩ := hlip_step (M₀ := M₁₀) L₁
    (((continuous_const_smul (1 / 2 : ℂ)).tendsto' 0 0 (smul_zero _)).comp hdh'_0) hT_diff
  obtain ⟨hP2_diff, _, hP2_bdd⟩ := hlip_step (M₀ := M₂₀) L₂
    (((continuous_const_smul ((Real.sqrt 2 : ℂ) / 4)).tendsto' 0 0 (smul_zero _)).comp hdh'_0)
    hS_diff
  have hprod_diff : Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun τ ↦ pfaffianStepFactor G (dh τ) - Φ (dh' τ)) (fun τ : ℝ ↦ τ ^ 3) := by
    have hrew (τ : ℝ) : pfaffianStepFactor G (dh τ) - Φ (dh' τ) =
        (M₁₀ + L₁ (T_nl τ)).pfaffian *
          ((M₂₀ + L₂ (S_nl τ)).pfaffian - (M₂₀ + L₂ (S_ln τ)).pfaffian) +
        ((M₁₀ + L₁ (T_nl τ)).pfaffian - (M₁₀ + L₁ (T_ln τ)).pfaffian) *
          (M₂₀ + L₂ (S_ln τ)).pfaffian := by
      rw [pfaffianStepFactor_def, blockPfaffian_eq_blockPfMat_pfaffian,
        blockPfaffian_eq_blockPfMat_pfaffian, ← hB1, ← hB1, ← hB2, ← hB2]
      dsimp only [Φ, G', T_nl, T_ln, S_nl, S_ln, dh']
      simp only [hreL]
      ring
    simp_rw [hrew]
    exact ((hP1_bdd.mul hP2_diff).congr_right fun _ ↦ one_mul _).add
      ((hP1_diff.mul hP2_bdd).congr_right fun _ ↦ mul_one _)
  simpa only [sub_add_sub_cancel] using hprod_diff.add hΦ_rem

/-- One-step Han–Wan–Yao Pfaffian factor expansion: for skew-symmetric $G^T = -G$ and
$dh(\tau) = \mathrm{hubbardStepDh}(\tau^2)$, `pfaffianStepFactor G (dh τ)` expands to second order
up to $O(\tau^3)$ as $\tau \to 0$. -/
theorem theorem_5_3_d_pfaffianStep_isBigO {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ : ℝ)
    (st : HubbardStepNoise Γ)
    {G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ} (hG : Gᵀ = -G) :
    let dh := fun τ : ℝ ↦ hubbardStepDh ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (τ ^ 2) st.1 st.2.1 st.2.2
    Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun τ : ℝ ↦ pfaffianStepFactor G (dh τ) -
        (1 + (1 / 4 : ℂ) * (G * dh τ).trace + (1 / 32 : ℂ) * (G * dh τ).trace ^ 2 -
          (1 / 16 : ℂ) * (G * dh τ * G * dh τ).trace + (1 / 16 : ℂ) * (dh τ * dh τ).trace))
      (fun τ : ℝ ↦ τ ^ 3) :=
  pfaffianStepFactor_sub_quad_isBigO_skew hG
    (fun τ ↦ hubbardStepDh_transpose ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (τ ^ 2) st.1 st.2.1 st.2.2)
    (hubbardStepDh_isBigO_id ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ st)

/-- Untransformed SDE expansion for the Pfaffian partition weight $Z$: when
`fockPartition hs ≠ 0`, appending a step $dh(\tau^2)$ satisfies
$Z_k - Z_{k-1} - dZ = O(\tau^3)$ as $\tau \to 0$. -/
theorem theorem_5_3_d_fockPartition_isBigO {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    {hs : List (Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ)} (hskew : ∀ h' ∈ hs, h'ᵀ = -h')
    (hZ : fockPartition hs ≠ 0)
    (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ : ℝ)
    (st : HubbardStepNoise Γ) :
    let G := majoranaCorrMat hs
    let dh := fun τ : ℝ ↦ hubbardStepDh ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (τ ^ 2) st.1 st.2.1 st.2.2
    Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun τ : ℝ ↦ fockPartition (hs ++ [dh τ]) - fockPartition hs -
        untransformedStepZ G (dh τ) (fockPartition hs))
      (fun τ : ℝ ↦ τ ^ 3) := by
  intro G dh
  have hU : (1 + thermoEvolution hs).det ≠ 0 :=
    (fockPartition_ne_zero_iff_det_ne_zero hskew).mp hZ
  have hdh_0 : Tendsto (fun τ ↦ -dh τ) (𝓝 (0 : ℝ)) (𝓝 0) :=
    tendsto_zero_of_isBigO_pow zero_lt_one
      (by simpa using (hubbardStepDh_isBigO_id ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ st).neg_left)
  have hdet_0 : ((1 : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) + NormedSpace.exp 0).det ≠ 0 := by
    rw [NormedSpace.exp_zero, ← two_smul ℂ (1 : Matrix _ _ ℂ), Matrix.det_smul, Matrix.det_one,
      mul_one]; exact pow_ne_zero _ two_ne_zero
  have hev : ∀ᶠ τ : ℝ in 𝓝 0, (1 + NormedSpace.exp (-dh τ)).det ≠ 0 :=
    hdh_0.eventually (((continuous_const.add
      NormedSpace.exp_continuous).matrix_det).continuousAt.eventually_ne hdet_0)
  have hstep := (theorem_5_3_d_pfaffianStep_isBigO ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ st
    (majoranaCorrMat_transpose hskew hZ hU)).const_smul_left (fockPartition hs)
  refine hstep.congr' (hev.mono fun τ hτ ↦ ?_) Filter.EventuallyEq.rfl
  have hrec := theorem_5_2_one_step_recursion hskew ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (τ ^ 2)
    st.1 st.2.1 st.2.2 hU hτ
  dsimp only [G, dh] at hrec ⊢
  change fockPartition hs * (pfaffianStepFactor (majoranaCorrMat hs) _ - _) = _
  rw [hrec, pfaffianStepFactor_def, untransformedStepZ_def]
  ring

end Theorem53d

end Papers.arxiv_2511_13581
