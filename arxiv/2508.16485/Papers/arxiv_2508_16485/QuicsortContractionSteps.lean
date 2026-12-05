module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Scott, Dáire O'Kane, Andraž
   Jelinčič, James Foster, "Underdamped Langevin MCMC with third order convergence",
   arXiv:2508.16485 (v1), https://arxiv.org/abs/2508.16485. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16485.QuicsortScheme

/-!
# Coordinate Transforms and First/Second Split Contractions for QUICSORT

This module formalizes the contraction coordinate transformation (`coordW`, `coordZ`), the
symmetric-secant block contraction engine, and the first two contraction mappings
(`thm:contractive_mapping_1` and `thm:contractive_mapping_2`) of Appendix B in `arXiv:2508.16485v1`
under standing assumptions `(A.1)` and `(A.2)`, all under standard Lean axioms.

## Source correspondence

* `eq:coordinate_transformation_mapping_1`, `eq:coordinate_transformation_mapping_2`,
  `thm:contractive_mapping_1`, and `thm:contractive_mapping_2` (Appendix B) in `arXiv:2508.16485v1`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_16485

open MeasureTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Contraction Coordinate Transformation -/

section Coordinates

/-- First transformed difference coordinate `W = (w X + V) - (w Y + U)`. -/
def coordW {d : ℕ} (w : ℝ) (X V Y U : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (w • X + V) - (w • Y + U)

theorem coordW_def {d : ℕ} (w : ℝ) (X V Y U : EuclideanSpace ℝ (Fin d)) :
    coordW w X V Y U = (w • X + V) - (w • Y + U) := by
  rw [coordW]

/-- Second transformed difference coordinate `Z = (z X + V) - (z Y + U)`. -/
def coordZ {d : ℕ} (z : ℝ) (X V Y U : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (z • X + V) - (z • Y + U)

theorem coordZ_def {d : ℕ} (z : ℝ) (X V Y U : EuclideanSpace ℝ (Fin d)) :
    coordZ z X V Y U = (z • X + V) - (z • Y + U) := by
  rw [coordZ]

theorem coordW_eq {d : ℕ} (w : ℝ) (X V Y U : EuclideanSpace ℝ (Fin d)) :
    coordW w X V Y U = w • (X - Y) + (V - U) := by
  rw [coordW_def]; module

theorem coordZ_eq {d : ℕ} (z : ℝ) (X V Y U : EuclideanSpace ℝ (Fin d)) :
    coordZ z X V Y U = z • (X - Y) + (V - U) := by
  rw [coordZ_def]; module

theorem coordW_add {d : ℕ} (w : ℝ) (X₁ V₁ X₂ V₂ Y₁ U₁ Y₂ U₂ : EuclideanSpace ℝ (Fin d)) :
    coordW w (X₁ + X₂) (V₁ + V₂) (Y₁ + Y₂) (U₁ + U₂) =
      coordW w X₁ V₁ Y₁ U₁ + coordW w X₂ V₂ Y₂ U₂ := by
  simp only [coordW_def]; module

theorem coordZ_add {d : ℕ} (z : ℝ) (X₁ V₁ X₂ V₂ Y₁ U₁ Y₂ U₂ : EuclideanSpace ℝ (Fin d)) :
    coordZ z (X₁ + X₂) (V₁ + V₂) (Y₁ + Y₂) (U₁ + U₂) =
      coordZ z X₁ V₁ Y₁ U₁ + coordZ z X₂ V₂ Y₂ U₂ := by
  simp only [coordZ_def]; module

/-- Position difference recovery `X - Y = (z - w)⁻¹ • (Z - W)`. -/
theorem sub_X_eq_coord {d : ℕ} {w z : ℝ} (hzw : z - w ≠ 0)
    (X V Y U : EuclideanSpace ℝ (Fin d)) :
    X - Y = (z - w)⁻¹ • (coordZ z X V Y U - coordW w X V Y U) := by
  rw [coordW_eq, coordZ_eq,
    show (z • (X - Y) + (V - U)) - (w • (X - Y) + (V - U)) = (z - w) • (X - Y) by module,
    smul_smul, inv_mul_cancel₀ hzw, one_smul]

/-- Velocity difference recovery `V - U = (z - w)⁻¹ • (z • W - w • Z)`. -/
theorem sub_V_eq_coord {d : ℕ} {w z : ℝ} (hzw : z - w ≠ 0)
    (X V Y U : EuclideanSpace ℝ (Fin d)) :
    V - U = (z - w)⁻¹ • (z • coordW w X V Y U - w • coordZ z X V Y U) := by
  rw [coordW_eq, coordZ_eq,
    show z • (w • (X - Y) + (V - U)) - w • (z • (X - Y) + (V - U)) =
      (z - w) • (V - U) by module, smul_smul, inv_mul_cancel₀ hzw, one_smul]

theorem aestronglyMeasurable_coordW {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    (w : ℝ) {X V Y U : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : AEStronglyMeasurable X P) (hV : AEStronglyMeasurable V P)
    (hY : AEStronglyMeasurable Y P) (hU : AEStronglyMeasurable U P) :
    AEStronglyMeasurable (fun ω ↦ coordW w (X ω) (V ω) (Y ω) (U ω)) P := by
  simp_rw [coordW_def]
  exact ((hX.const_smul w).add hV).sub ((hY.const_smul w).add hU)

theorem aestronglyMeasurable_coordZ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    (z : ℝ) {X V Y U : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : AEStronglyMeasurable X P) (hV : AEStronglyMeasurable V P)
    (hY : AEStronglyMeasurable Y P) (hU : AEStronglyMeasurable U P) :
    AEStronglyMeasurable (fun ω ↦ coordZ z (X ω) (V ω) (Y ω) (U ω)) P := by
  simp_rw [coordZ_def]
  exact ((hX.const_smul z).add hV).sub ((hY.const_smul z).add hU)

theorem memLp_coordW {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    (w : ℝ) {X V Y U : Ω → EuclideanSpace ℝ (Fin d)}
    (hXY : MemLp (fun ω ↦ X ω - Y ω) 2 P) (hVU : MemLp (fun ω ↦ V ω - U ω) 2 P) :
    MemLp (fun ω ↦ coordW w (X ω) (V ω) (Y ω) (U ω)) 2 P := by
  simp_rw [coordW_eq]; exact (hXY.const_smul w).add hVU

theorem memLp_coordZ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    (z : ℝ) {X V Y U : Ω → EuclideanSpace ℝ (Fin d)}
    (hXY : MemLp (fun ω ↦ X ω - Y ω) 2 P) (hVU : MemLp (fun ω ↦ V ω - U ω) 2 P) :
    MemLp (fun ω ↦ coordZ z (X ω) (V ω) (Y ω) (U ω)) 2 P := by
  simp_rw [coordZ_eq]; exact (hXY.const_smul z).add hVU

end Coordinates

/-! ### `L₂` Pair-Norm Lifting Helper -/

section LiftL2

/-- Lift a pointwise `L₂²`-contraction bound on coordinate pairs `(A, B)` against `(C, D)` to
joint `MemLp 2` membership and an `L₂²` expectation inequality. -/
theorem lift_pair_lpNorm_sq {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] {A B C D : Ω → E} {κ : ℝ} (hκ : 0 ≤ κ)
    (hA_meas : AEStronglyMeasurable A P) (hB_meas : AEStronglyMeasurable B P)
    (hC_mem : MemLp C 2 P) (hD_mem : MemLp D 2 P)
    (hpt : ∀ ω, ‖A ω‖ ^ 2 + ‖B ω‖ ^ 2 ≤ κ * (‖C ω‖ ^ 2 + ‖D ω‖ ^ 2)) :
    MemLp A 2 P ∧ MemLp B 2 P ∧
      lpNorm A 2 P ^ 2 + lpNorm B 2 P ^ 2 ≤ κ * (lpNorm C 2 P ^ 2 + lpNorm D 2 P ^ 2) := by
  have hmem_sq : ∀ ω, (‖A ω‖ ^ 2 ≤ (Real.sqrt κ * (‖C ω‖ + ‖D ω‖)) ^ 2) ∧
      (‖B ω‖ ^ 2 ≤ (Real.sqrt κ * (‖C ω‖ + ‖D ω‖)) ^ 2) := by
    intro ω
    have hsq : ‖C ω‖ ^ 2 + ‖D ω‖ ^ 2 ≤ (‖C ω‖ + ‖D ω‖) ^ 2 := by
      nlinarith [norm_nonneg (C ω), norm_nonneg (D ω)]
    have hle : ‖A ω‖ ^ 2 + ‖B ω‖ ^ 2 ≤ (Real.sqrt κ * (‖C ω‖ + ‖D ω‖)) ^ 2 := by
      calc ‖A ω‖ ^ 2 + ‖B ω‖ ^ 2 ≤ κ * (‖C ω‖ ^ 2 + ‖D ω‖ ^ 2) := hpt ω
        _ ≤ κ * (‖C ω‖ + ‖D ω‖) ^ 2 := mul_le_mul_of_nonneg_left hsq hκ
        _ = (Real.sqrt κ * (‖C ω‖ + ‖D ω‖)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hκ]
    exact ⟨by nlinarith [sq_nonneg ‖B ω‖], by nlinarith [sq_nonneg ‖A ω‖]⟩
  have hnn : ∀ ω, 0 ≤ Real.sqrt κ * (‖C ω‖ + ‖D ω‖) := fun ω ↦
    mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hmemA : MemLp A 2 P := by
    refine ((hC_mem.norm.add hD_mem.norm).const_mul (Real.sqrt κ)).mono' hA_meas
      (.of_forall fun ω ↦ ?_)
    exact (sq_le_sq₀ (norm_nonneg _) (hnn ω)).mp (hmem_sq ω).1
  have hmemB : MemLp B 2 P := by
    refine ((hC_mem.norm.add hD_mem.norm).const_mul (Real.sqrt κ)).mono' hB_meas
      (.of_forall fun ω ↦ ?_)
    exact (sq_le_sq₀ (norm_nonneg _) (hnn ω)).mp (hmem_sq ω).2
  refine ⟨hmemA, hmemB, ?_⟩
  have hint_lhs : Integrable (fun ω ↦ ‖A ω‖ ^ 2 + ‖B ω‖ ^ 2) P :=
    (hmemA.integrable_norm_pow (by norm_num)).add (hmemB.integrable_norm_pow (by norm_num))
  have hint_rhs : Integrable (fun ω ↦ κ * (‖C ω‖ ^ 2 + ‖D ω‖ ^ 2)) P :=
    ((hC_mem.integrable_norm_pow (by norm_num)).add
      (hD_mem.integrable_norm_pow (by norm_num))).const_mul κ
  have hint := integral_mono hint_lhs hint_rhs hpt
  rw [integral_add (hmemA.integrable_norm_pow (by norm_num))
      (hmemB.integrable_norm_pow (by norm_num)), integral_const_mul,
    integral_add (hC_mem.integrable_norm_pow (by norm_num))
      (hD_mem.integrable_norm_pow (by norm_num)),
    ← lpNorm_two_sq_eq_integral hA_meas, ← lpNorm_two_sq_eq_integral hB_meas,
    ← lpNorm_two_sq_eq_integral hC_mem.aestronglyMeasurable,
    ← lpNorm_two_sq_eq_integral hD_mem.aestronglyMeasurable] at hint
  exact hint

end LiftL2

/-! ### Unified Symmetric-Secant Block Contraction Engine -/

section BlockEngine

private lemma abs_lin2_le {p q x y P Q X Y R : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hp : |p| ≤ P) (hq : |q| ≤ Q) (hx : |x| ≤ X) (hy : |y| ≤ Y)
    (hsum : P * X + Q * Y = R) : |p * x + q * y| ≤ R := by
  have t := abs_add_le (p * x) (q * y)
  rw [abs_mul, abs_mul] at t
  have h1 := mul_le_mul hp hx (abs_nonneg _) hP
  have h2 := mul_le_mul hq hy (abs_nonneg _) hQ
  linarith

private lemma abs_lin4_le {a b c d x y z w A B C D X Y Z W R : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) (hd : |d| ≤ D)
    (hx : |x| ≤ X) (hy : |y| ≤ Y) (hz : |z| ≤ Z) (hw : |w| ≤ W)
    (hsum : A * X + B * Y + C * Z + D * W = R) :
    |a * x + b * y + c * z + d * w| ≤ R := by
  have t1 := abs_add_le (a * x + b * y + c * z) (d * w)
  have t2 := abs_add_le (a * x + b * y) (c * z)
  have t3 := abs_add_le (a * x) (b * y)
  simp only [abs_mul] at t1 t2 t3
  have h1 := mul_le_mul ha hx (abs_nonneg _) hA
  have h2 := mul_le_mul hb hy (abs_nonneg _) hB
  have h3 := mul_le_mul hc hz (abs_nonneg _) hC
  have h4 := mul_le_mul hd hw (abs_nonneg _) hD
  linarith

private lemma two_mul_inner_le_sum_sq {E : Type*} [NormedAddCommGroup E]
    (x y : E) : 2 * ‖x‖ * ‖y‖ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

private lemma abs_inner_secant_le {d : ℕ} {M₁ : ℝ}
    (H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hhi : ∀ v, ‖H v‖ ≤ M₁ * ‖v‖) (v w : EuclideanSpace ℝ (Fin d)) :
    |⟪H v, w⟫| ≤ M₁ * ‖v‖ * ‖w‖ :=
  (abs_real_inner_le_norm (H v) w).trans (mul_le_mul_of_nonneg_right (hhi v) (norm_nonneg w))

private lemma abs_inner_secant_secant_le {d : ℕ} {M₁ : ℝ}
    (H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hhi : ∀ v, ‖H v‖ ≤ M₁ * ‖v‖) (v w : EuclideanSpace ℝ (Fin d)) :
    |⟪H v, H w⟫| ≤ M₁ ^ 2 * ‖v‖ * ‖w‖ := by
  refine (abs_real_inner_le_norm (H v) (H w)).trans ?_
  calc ‖H v‖ * ‖H w‖ ≤ (M₁ * ‖v‖) * (M₁ * ‖w‖) :=
        mul_le_mul (hhi v) (hhi w) (norm_nonneg _) (le_trans (norm_nonneg _) (hhi v))
    _ = M₁ ^ 2 * ‖v‖ * ‖w‖ := by ring

private lemma norm_secant_sq_le {d : ℕ} {M₁ : ℝ}
    (H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hhi : ∀ v, ‖H v‖ ≤ M₁ * ‖v‖) (v : EuclideanSpace ℝ (Fin d)) :
    ‖H v‖ ^ 2 ≤ M₁ ^ 2 * ‖v‖ ^ 2 := by
  simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hhi v) 2

private lemma inner_lin_op {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hsym : ∀ v u, ⟪H v, u⟫ = ⟪v, H u⟫) (α₀ α₁ β₀ β₁ : ℝ)
    (v u : EuclideanSpace ℝ (Fin d)) :
    ⟪α₀ • v + α₁ • H v, β₀ • u + β₁ • H u⟫ =
      (α₀ * β₀) * ⟪v, u⟫ + (α₀ * β₁ + α₁ * β₀) * ⟪H v, u⟫ +
        (α₁ * β₁) * ⟪H v, H u⟫ := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [← hsym v u]; ring

private lemma block_coord_expand {d : ℕ} {w z : ℝ} (hzw : z - w ≠ 0)
    (H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ : ℝ) (X V Y U ΔX ΔV : EuclideanSpace ℝ (Fin d))
    (hΔX : ΔX = a₀ • (X - Y) + a₁ • H (X - Y) + (c₀ • (V - U) + c₁ • H (V - U)))
    (hΔV : ΔV = b₀ • (X - Y) + b₁ • H (X - Y) + (d₀ • (V - U) + d₁ • H (V - U))) :
    let W := coordW w X V Y U
    let Z := coordZ z X V Y U
    (z - w) • (w • ΔX + ΔV) =
      ((-w * a₀ - b₀ + w * z * c₀ + z * d₀) • W + (-w * a₁ - b₁ + w * z * c₁ + z * d₁) • H W) +
      ((w * a₀ + b₀ - w ^ 2 * c₀ - w * d₀) • Z + (w * a₁ + b₁ - w ^ 2 * c₁ - w * d₁) • H Z) ∧
    (z - w) • (z • ΔX + ΔV) =
      ((-z * a₀ - b₀ + z ^ 2 * c₀ + z * d₀) • W + (-z * a₁ - b₁ + z ^ 2 * c₁ + z * d₁) • H W) +
      ((z * a₀ + b₀ - w * z * c₀ - w * d₀) • Z + (z * a₁ + b₁ - w * z * c₁ - w * d₁) • H Z) := by
  intro W Z
  have hX : X - Y = (z - w)⁻¹ • (Z - W) := sub_X_eq_coord hzw X V Y U
  have hV : V - U = (z - w)⁻¹ • (z • W - w • Z) := sub_V_eq_coord hzw X V Y U
  have hHX : H (X - Y) = (z - w)⁻¹ • (H Z - H W) := by rw [hX, map_smul, map_sub]
  have hHV : H (V - U) = (z - w)⁻¹ • (z • H W - w • H Z) := by
    rw [hV, map_smul, map_sub, map_smul, map_smul]
  have key : ∀ r : ℝ, (z - w) * (r * (z - w)⁻¹) = r := fun r ↦ by
    rw [mul_comm r, ← mul_assoc, mul_inv_cancel₀ hzw, one_mul]
  constructor
  · rw [hΔX, hΔV, hHX, hHV, hX, hV]
    simp only [smul_add, smul_sub, smul_smul, ← mul_assoc, key]; module
  · rw [hΔX, hΔV, hHX, hHV, hX, hV]
    simp only [smul_add, smul_sub, smul_smul, ← mul_assoc, key]; module

private def blockOpR0 (γ w Rc Rd : ℝ) : ℝ :=
  (γ - w) ^ 2 * Rc + (γ - w) * Rd

private def blockOpR1 (γ w Ra1 Rb1 Rc1 Rd1 : ℝ) : ℝ :=
  (γ - w) * Ra1 + Rb1 + (γ - w) ^ 2 * Rc1 + (γ - w) * Rd1

private def blockOpD0 (γ w lam Rc Rd : ℝ) : ℝ :=
  lam * (γ - w) ^ 2 + blockOpR0 γ w Rc Rd

private def blockOpD1 (γ u w Ra1 Rb1 Rc1 Rd1 : ℝ) : ℝ :=
  u / 2 + blockOpR1 γ w Ra1 Rb1 Rc1 Rd1

private def blockOpC0 (γ w lam Rc Rd : ℝ) : ℝ :=
  2 * blockOpD0 γ w lam Rc Rd ^ 2 + 2 * (γ - 2 * w) * blockOpR0 γ w Rc Rd

private def blockOpC1 (γ u w lam Rc Rd Ra1 Rb1 Rc1 Rd1 : ℝ) : ℝ :=
  4 * blockOpD0 γ w lam Rc Rd * blockOpD1 γ u w Ra1 Rb1 Rc1 Rd1 +
    2 * (γ - 2 * w) * blockOpR1 γ w Ra1 Rb1 Rc1 Rd1

private def blockOpC2 (γ u w Ra1 Rb1 Rc1 Rd1 : ℝ) : ℝ :=
  2 * blockOpD1 γ u w Ra1 Rb1 Rc1 Rd1 ^ 2

private def blockOpQuadK (γ u M₁ w lam Rc Rd Ra1 Rb1 Rc1 Rd1 : ℝ) : ℝ :=
  blockOpC0 γ w lam Rc Rd +
    blockOpC1 γ u w lam Rc Rd Ra1 Rb1 Rc1 Rd1 * M₁ +
    blockOpC2 γ u w Ra1 Rb1 Rc1 Rd1 * M₁ ^ 2

private lemma blockOpQuadK_nonneg {γ u M₁ w lam Rc Rd Ra1 Rb1 Rc1 Rd1 : ℝ}
    (hu : 0 ≤ u) (hM : 0 ≤ M₁) (hw0 : 0 ≤ w) (hw : w < γ / 2) (hlam : 0 ≤ lam)
    (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd) (hRa1 : 0 ≤ Ra1) (hRb1 : 0 ≤ Rb1)
    (hRc1 : 0 ≤ Rc1) (hRd1 : 0 ≤ Rd1) :
    0 ≤ blockOpQuadK γ u M₁ w lam Rc Rd Ra1 Rb1 Rc1 Rd1 := by
  dsimp only [blockOpQuadK, blockOpC0, blockOpC1, blockOpC2, blockOpD0, blockOpD1,
    blockOpR0, blockOpR1]
  have hδ : 0 < γ - 2 * w := by linarith
  have hz : 0 ≤ γ - w := by linarith
  positivity

private lemma blockOp_diag_pair {δ u h D0 D1 R0 R1 p₀ q₀ p₁ q₁ s₀ s₁ r₀ r₁ : ℝ}
    (hδ : 0 ≤ δ) (hD0 : 0 ≤ D0) (_hD1 : 0 ≤ D1) (hh : 0 ≤ h)
    (hp₀ : p₀ = δ + s₀ + r₀) (hp₁ : p₁ = s₁ * ((1 / 2 : ℝ) * u * h) + r₁)
    (hdp : |p₀ - δ| ≤ D0 * h) (hq₀ : |q₀| ≤ D0 * h)
    (hp1_bd : |p₁| ≤ D1 * h) (hq1_bd : |q₁| ≤ D1 * h)
    (hr₀ : |r₀| ≤ R0 * h ^ 2) (hr₁ : |r₁| ≤ R1 * h ^ 2) :
    (p₀ ^ 2 + q₀ ^ 2 ≤ δ ^ 2 + 2 * δ * s₀ + (2 * D0 ^ 2 + 2 * δ * R0) * h ^ 2) ∧
      (|2 * (p₀ * p₁ + q₀ * q₁) - s₁ * δ * u * h| ≤ (4 * D0 * D1 + 2 * δ * R1) * h ^ 2) ∧
      (p₁ ^ 2 + q₁ ^ 2 ≤ (2 * D1 ^ 2) * h ^ 2) := by
  have sq0 : ∀ x : ℝ, |x| ≤ D0 * h → x ^ 2 ≤ (D0 * h) ^ 2 := fun x hx ↦ by
    rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have sq1 : ∀ x : ℝ, |x| ≤ D1 * h → x ^ 2 ≤ (D1 * h) ^ 2 := fun x hx ↦ by
    rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have mul01 : ∀ x y : ℝ, |x| ≤ D0 * h → |y| ≤ D1 * h → |x| * |y| ≤ (D0 * h) * (D1 * h) :=
    fun x y hx hy ↦ mul_le_mul hx hy (abs_nonneg _) (mul_nonneg hD0 hh)
  refine ⟨?_, ?_, ?_⟩
  · have hid : p₀ ^ 2 + q₀ ^ 2 - (δ ^ 2 + 2 * δ * s₀) = (p₀ - δ) ^ 2 + 2 * δ * r₀ + q₀ ^ 2 := by
      rw [hp₀]; ring
    have h1 := sq0 _ hdp; have h2 := sq0 _ hq₀
    have h3 : 2 * δ * r₀ ≤ 2 * δ * (R0 * h ^ 2) :=
      mul_le_mul_of_nonneg_left ((le_abs_self r₀).trans hr₀) (by linarith)
    linarith [show (D0 * h) ^ 2 + 2 * δ * (R0 * h ^ 2) + (D0 * h) ^ 2 =
      (2 * D0 ^ 2 + 2 * δ * R0) * h ^ 2 by ring]
  · have hid : 2 * (p₀ * p₁ + q₀ * q₁) - s₁ * δ * u * h =
        2 * ((p₀ - δ) * p₁ + δ * r₁ + q₀ * q₁) := by rw [hp₁]; ring
    rw [hid, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have htri1 := abs_add_le ((p₀ - δ) * p₁ + δ * r₁) (q₀ * q₁)
    have htri2 := abs_add_le ((p₀ - δ) * p₁) (δ * r₁)
    simp only [abs_mul, abs_of_nonneg hδ] at htri1 htri2
    have h1 := mul01 _ _ hdp hp1_bd; have h3 := mul01 _ _ hq₀ hq1_bd
    have h2 : δ * |r₁| ≤ δ * (R1 * h ^ 2) := mul_le_mul_of_nonneg_left hr₁ hδ
    linarith [show 2 * ((D0 * h) * (D1 * h) + δ * (R1 * h ^ 2) + (D0 * h) * (D1 * h)) =
      (4 * D0 * D1 + 2 * δ * R1) * h ^ 2 by ring]
  · have h1 := sq1 _ hp1_bd; have h2 := sq1 _ hq1_bd
    linarith [show (D1 * h) ^ 2 + (D1 * h) ^ 2 = (2 * D1 ^ 2) * h ^ 2 by ring]

private lemma blockOp_scalar_bounds
    {γ u w lam Rc Rd Ra1 Rb1 Rc1 Rd1 h c₀ c₁ d₀ d₁ a₁ b₁ : ℝ}
    (hu : 0 ≤ u) (hw0 : 0 ≤ w) (hw : w < γ / 2) (hlam : 0 ≤ lam) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd) (hRa1 : 0 ≤ Ra1) (hRb1 : 0 ≤ Rb1)
    (hRc1 : 0 ≤ Rc1) (hRd1 : 0 ≤ Rd1)
    (hc₀ : |c₀ - lam * h| ≤ Rc * h ^ 2) (hd₀ : |d₀ - (1 - lam * γ * h)| ≤ Rd * h ^ 2)
    (ha₁ : |a₁| ≤ Ra1 * h ^ 2) (hb₁ : |b₁ + (1 / 2 : ℝ) * u * h| ≤ Rb1 * h ^ 2)
    (hc₁ : |c₁| ≤ Rc1 * h ^ 2) (hd₁ : |d₁| ≤ Rd1 * h ^ 2) :
    let z := γ - w
    let δ := z - w
    let pw₀ := -w * 1 - 0 + w * z * c₀ + z * d₀
    let pw₁ := -w * a₁ - b₁ + w * z * c₁ + z * d₁
    let pz₀ := w * 1 + 0 - w ^ 2 * c₀ - w * d₀
    let pz₁ := w * a₁ + b₁ - w ^ 2 * c₁ - w * d₁
    let qw₀ := -z * 1 - 0 + z ^ 2 * c₀ + z * d₀
    let qw₁ := -z * a₁ - b₁ + z ^ 2 * c₁ + z * d₁
    let qz₀ := z * 1 + 0 - w * z * c₀ - w * d₀
    let qz₁ := z * a₁ + b₁ - w * z * c₁ - w * d₁
    let C0 := blockOpC0 γ w lam Rc Rd
    let C1 := blockOpC1 γ u w lam Rc Rd Ra1 Rb1 Rc1 Rd1
    let C2 := blockOpC2 γ u w Ra1 Rb1 Rc1 Rd1
    (pw₀ ^ 2 + qw₀ ^ 2 ≤ δ ^ 2 - 2 * δ * lam * z ^ 2 * h + C0 * h ^ 2) ∧
      (pz₀ ^ 2 + qz₀ ^ 2 ≤ δ ^ 2 + 2 * δ * lam * w ^ 2 * h + C0 * h ^ 2) ∧
      (|2 * (pw₀ * pw₁ + qw₀ * qw₁) - δ * u * h| ≤ C1 * h ^ 2) ∧
      (|2 * (pz₀ * pz₁ + qz₀ * qz₁) + δ * u * h| ≤ C1 * h ^ 2) ∧
      (pw₁ ^ 2 + qw₁ ^ 2 ≤ C2 * h ^ 2) ∧
      (pz₁ ^ 2 + qz₁ ^ 2 ≤ C2 * h ^ 2) ∧
      (|pw₀ * pz₀ + qw₀ * qz₀| ≤ C0 * h ^ 2) ∧
      (|(pw₀ * pz₁ + pw₁ * pz₀) + (qw₀ * qz₁ + qw₁ * qz₀)| ≤ C1 * h ^ 2) ∧
      (|pw₁ * pz₁ + qw₁ * qz₁| ≤ C2 * h ^ 2) := by
  intro z δ pw₀ pw₁ pz₀ pz₁ qw₀ qw₁ qz₀ qz₁ C0 C1 C2
  have hδ : 0 < δ := by dsimp only [δ, z]; linarith
  have hwz : w ≤ z := by dsimp only [z]; linarith
  have hz0 : 0 ≤ z := le_trans hw0 hwz
  set R0 := blockOpR0 γ w Rc Rd
  set R1 := blockOpR1 γ w Ra1 Rb1 Rc1 Rd1
  set D0 := blockOpD0 γ w lam Rc Rd
  set D1 := blockOpD1 γ u w Ra1 Rb1 Rc1 Rd1
  have hR0_eq : R0 = z ^ 2 * Rc + z * Rd := rfl
  have hR1_eq : R1 = z * Ra1 + Rb1 + z ^ 2 * Rc1 + z * Rd1 := rfl
  have hR0_nn : 0 ≤ R0 := by dsimp only [R0, blockOpR0]; positivity
  have hR1_nn : 0 ≤ R1 := by dsimp only [R1, blockOpR1]; positivity
  have hD0_nn : 0 ≤ D0 := by dsimp only [D0, blockOpD0]; positivity
  have hD1_nn : 0 ≤ D1 := by dsimp only [D1, blockOpD1]; positivity
  have hh2_le_h : h ^ 2 ≤ h := by nlinarith
  have hwz_le : w * z ≤ z ^ 2 := by nlinarith
  have hw2_le : w ^ 2 ≤ z ^ 2 := by nlinarith
  have hδ_eq : δ = γ - 2 * w := by dsimp only [δ, z]; ring
  have hC0_rew : C0 = 2 * D0 ^ 2 + 2 * δ * R0 := by
    dsimp only [C0, blockOpC0, D0, R0]; rw [hδ_eq]
  have hC1_rew : C1 = 4 * D0 * D1 + 2 * δ * R1 := by
    dsimp only [C1, blockOpC1, D0, D1, R1]; rw [hδ_eq]
  have hC2_rew : C2 = 2 * D1 ^ 2 := rfl
  set dc := c₀ - lam * h
  set dd := d₀ - (1 - lam * γ * h)
  set db := b₁ + (1 / 2 : ℝ) * u * h
  set rpw₀ := w * z * dc + z * dd
  set rqw₀ := z ^ 2 * dc + z * dd
  set rpz₀ := (-w ^ 2) * dc + (-w) * dd
  set rqz₀ := (-(w * z)) * dc + (-w) * dd
  have hrpw₀ : |rpw₀| ≤ R0 * h ^ 2 := abs_lin2_le (sq_nonneg z) hz0
    (by rw [abs_of_nonneg (mul_nonneg hw0 hz0)]; exact hwz_le) (by rw [abs_of_nonneg hz0])
    hc₀ hd₀ (by rw [hR0_eq]; ring)
  have hrqw₀ : |rqw₀| ≤ R0 * h ^ 2 := abs_lin2_le (sq_nonneg z) hz0
    (by rw [abs_of_nonneg (sq_nonneg z)]) (by rw [abs_of_nonneg hz0])
    hc₀ hd₀ (by rw [hR0_eq]; ring)
  have hrpz₀ : |rpz₀| ≤ R0 * h ^ 2 := abs_lin2_le (sq_nonneg z) hz0
    (by rw [abs_neg, abs_of_nonneg (sq_nonneg w)]; exact hw2_le)
    (by rw [abs_neg, abs_of_nonneg hw0]; exact hwz) hc₀ hd₀ (by rw [hR0_eq]; ring)
  have hrqz₀ : |rqz₀| ≤ R0 * h ^ 2 := abs_lin2_le (sq_nonneg z) hz0
    (by rw [abs_neg, abs_of_nonneg (mul_nonneg hw0 hz0)]; exact hwz_le)
    (by rw [abs_neg, abs_of_nonneg hw0]; exact hwz) hc₀ hd₀ (by rw [hR0_eq]; ring)
  set rpw₁ := (-w) * a₁ + (-1) * db + (w * z) * c₁ + z * d₁
  set rqw₁ := (-z) * a₁ + (-1) * db + (z ^ 2) * c₁ + z * d₁
  set rpz₁ := w * a₁ + 1 * db + (-w ^ 2) * c₁ + (-w) * d₁
  set rqz₁ := z * a₁ + 1 * db + (-(w * z)) * c₁ + (-w) * d₁
  have hwz_abs : |w * z| ≤ z ^ 2 := by rw [abs_of_nonneg (mul_nonneg hw0 hz0)]; exact hwz_le
  have hnwz_abs : |-(w * z)| ≤ z ^ 2 := by rw [abs_neg]; exact hwz_abs
  have hnw2_abs : |-w ^ 2| ≤ z ^ 2 := by rw [abs_neg, abs_of_nonneg (sq_nonneg w)]; exact hw2_le
  have hnw_abs : |-w| ≤ z := by rw [abs_neg, abs_of_nonneg hw0]; exact hwz
  have hnz_abs : |-z| ≤ z := by rw [abs_neg, abs_of_nonneg hz0]
  have hw_abs : |w| ≤ z := by rw [abs_of_nonneg hw0]; exact hwz
  have hz_abs : |z| ≤ z := by rw [abs_of_nonneg hz0]
  have h1_abs : |(1 : ℝ)| ≤ 1 := by norm_num
  have hn1_abs : |(-1 : ℝ)| ≤ 1 := by norm_num
  have hrpw₁ : |rpw₁| ≤ R1 * h ^ 2 :=
    abs_lin4_le hz0 zero_le_one (sq_nonneg z) hz0 hnw_abs hn1_abs hwz_abs hz_abs
      ha₁ hb₁ hc₁ hd₁ (by rw [hR1_eq]; ring)
  have hrqw₁ : |rqw₁| ≤ R1 * h ^ 2 :=
    abs_lin4_le hz0 zero_le_one (sq_nonneg z) hz0 hnz_abs hn1_abs
      (by rw [abs_of_nonneg (sq_nonneg z)]) hz_abs ha₁ hb₁ hc₁ hd₁ (by rw [hR1_eq]; ring)
  have hrpz₁ : |rpz₁| ≤ R1 * h ^ 2 :=
    abs_lin4_le hz0 zero_le_one (sq_nonneg z) hz0 hw_abs h1_abs hnw2_abs hnw_abs
      ha₁ hb₁ hc₁ hd₁ (by rw [hR1_eq]; ring)
  have hrqz₁ : |rqz₁| ≤ R1 * h ^ 2 :=
    abs_lin4_le hz0 zero_le_one (sq_nonneg z) hz0 hz_abs h1_abs hnwz_abs hnw_abs
      ha₁ hb₁ hc₁ hd₁ (by rw [hR1_eq]; ring)
  have hpw₀_id : pw₀ = δ + (-(lam * z ^ 2 * h)) + rpw₀ := by
    simp only [pw₀, rpw₀, dc, dd, δ, z]; ring
  have hqw₀_id : qw₀ = -(lam * w * z * h) + rqw₀ := by simp only [qw₀, rqw₀, dc, dd, z]; ring
  have hpz₀_id : pz₀ = lam * w * z * h + rpz₀ := by simp only [pz₀, rpz₀, dc, dd, z]; ring
  have hqz₀_id : qz₀ = δ + lam * w ^ 2 * h + rqz₀ := by
    simp only [qz₀, rqz₀, dc, dd, δ, z]; ring
  have hpw₁_id : pw₁ = 1 * ((1 / 2 : ℝ) * u * h) + rpw₁ := by simp only [pw₁, rpw₁, db]; ring
  have hqw₁_id : qw₁ = 1 * ((1 / 2 : ℝ) * u * h) + rqw₁ := by simp only [qw₁, rqw₁, db]; ring
  have hpz₁_id : pz₁ = (-1) * ((1 / 2 : ℝ) * u * h) + rpz₁ := by simp only [pz₁, rpz₁, db]; ring
  have hqz₁_id : qz₁ = (-1) * ((1 / 2 : ℝ) * u * h) + rqz₁ := by simp only [qz₁, rqz₁, db]; ring
  have hD0_eq : D0 = lam * z ^ 2 + R0 := rfl
  have hD1_eq : D1 = u / 2 + R1 := rfl
  have bndD0 : ∀ t r : ℝ, |t| ≤ lam * z ^ 2 * h → |r| ≤ R0 * h ^ 2 → |t + r| ≤ D0 * h := by
    intro t r ht hr
    have hR : R0 * h ^ 2 ≤ R0 * h := mul_le_mul_of_nonneg_left hh2_le_h hR0_nn
    linarith [abs_add_le t r, show lam * z ^ 2 * h + R0 * h = D0 * h by rw [hD0_eq]; ring]
  have bndD1 : ∀ t r : ℝ, |t| ≤ (1 / 2 : ℝ) * u * h → |r| ≤ R1 * h ^ 2 → |t + r| ≤ D1 * h := by
    intro t r ht hr
    have hR : R1 * h ^ 2 ≤ R1 * h := mul_le_mul_of_nonneg_left hh2_le_h hR1_nn
    linarith [abs_add_le t r, show (1 / 2 : ℝ) * u * h + R1 * h = D1 * h by rw [hD1_eq]; ring]
  have hn_lwz : 0 ≤ lam * w * z * h :=
    mul_nonneg (mul_nonneg (mul_nonneg hlam hw0) hz0) hh0.le
  have hn_lz2 : 0 ≤ lam * z ^ 2 * h :=
    mul_nonneg (mul_nonneg hlam (sq_nonneg z)) hh0.le
  have hn_lw2 : 0 ≤ lam * w ^ 2 * h :=
    mul_nonneg (mul_nonneg hlam (sq_nonneg w)) hh0.le
  have hn_uh : 0 ≤ (1 / 2 : ℝ) * u * h :=
    mul_nonneg (mul_nonneg (by norm_num) hu) hh0.le
  have h_lwz : lam * w * z * h ≤ lam * z ^ 2 * h := by
    calc lam * w * z * h = (lam * h) * (w * z) := by ring
      _ ≤ (lam * h) * z ^ 2 := mul_le_mul_of_nonneg_left hwz_le (mul_nonneg hlam hh0.le)
      _ = lam * z ^ 2 * h := by ring
  have h_lw2 : lam * w ^ 2 * h ≤ lam * z ^ 2 * h := by
    calc lam * w ^ 2 * h = (lam * h) * w ^ 2 := by ring
      _ ≤ (lam * h) * z ^ 2 := mul_le_mul_of_nonneg_left hw2_le (mul_nonneg hlam hh0.le)
      _ = lam * z ^ 2 * h := by ring
  have h_dpw : |pw₀ - δ| ≤ D0 * h := by
    rw [show pw₀ - δ = -(lam * z ^ 2 * h) + rpw₀ by rw [hpw₀_id]; ring]
    exact bndD0 _ _ (by rw [abs_neg, abs_of_nonneg hn_lz2]) hrpw₀
  have h_qw : |qw₀| ≤ D0 * h := by
    rw [hqw₀_id]
    exact bndD0 _ _ (by rw [abs_neg, abs_of_nonneg hn_lwz]; exact h_lwz) hrqw₀
  have h_pz : |pz₀| ≤ D0 * h := by
    rw [hpz₀_id]
    exact bndD0 _ _ (by rw [abs_of_nonneg hn_lwz]; exact h_lwz) hrpz₀
  have h_dqz : |qz₀ - δ| ≤ D0 * h := by
    rw [show qz₀ - δ = lam * w ^ 2 * h + rqz₀ by rw [hqz₀_id]; ring]
    exact bndD0 _ _ (by rw [abs_of_nonneg hn_lw2]; exact h_lw2) hrqz₀
  have h_pw1 : |pw₁| ≤ D1 * h := by
    rw [show pw₁ = (1 / 2 : ℝ) * u * h + rpw₁ by rw [hpw₁_id]; ring]
    exact bndD1 _ _ (by rw [abs_of_nonneg hn_uh]) hrpw₁
  have h_qw1 : |qw₁| ≤ D1 * h := by
    rw [show qw₁ = (1 / 2 : ℝ) * u * h + rqw₁ by rw [hqw₁_id]; ring]
    exact bndD1 _ _ (by rw [abs_of_nonneg hn_uh]) hrqw₁
  have h_pz1 : |pz₁| ≤ D1 * h := by
    rw [show pz₁ = -((1 / 2 : ℝ) * u * h) + rpz₁ by rw [hpz₁_id]; ring]
    exact bndD1 _ _ (by rw [abs_neg, abs_of_nonneg hn_uh]) hrpz₁
  have h_qz1 : |qz₁| ≤ D1 * h := by
    rw [show qz₁ = -((1 / 2 : ℝ) * u * h) + rqz₁ by rw [hqz₁_id]; ring]
    exact bndD1 _ _ (by rw [abs_neg, abs_of_nonneg hn_uh]) hrqz₁
  obtain ⟨hw0_bd, hw1_bd, hw2_bd⟩ := blockOp_diag_pair hδ.le hD0_nn hD1_nn hh0.le
    hpw₀_id hpw₁_id h_dpw h_qw h_pw1 h_qw1 hrpw₀ hrpw₁
  obtain ⟨hz0_bd, hz1_bd, hz2_bd⟩ := blockOp_diag_pair hδ.le hD0_nn hD1_nn hh0.le
    hqz₀_id hqz₁_id h_dqz h_pz h_qz1 h_pz1 hrqz₀ hrqz₁
  have mul01 : ∀ x y : ℝ, |x| ≤ D0 * h → |y| ≤ D1 * h → |x| * |y| ≤ (D0 * h) * (D1 * h) :=
    fun x y hx hy ↦ mul_le_mul hx hy (abs_nonneg _) (mul_nonneg hD0_nn hh0.le)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h_rew : δ ^ 2 + 2 * δ * -(lam * z ^ 2 * h) + (2 * D0 ^ 2 + 2 * δ * R0) * h ^ 2 =
        δ ^ 2 - 2 * δ * lam * z ^ 2 * h + C0 * h ^ 2 := by
      rw [hC0_rew]; ring
    exact hw0_bd.trans_eq h_rew
  · have h_rew : δ ^ 2 + 2 * δ * (lam * w ^ 2 * h) + (2 * D0 ^ 2 + 2 * δ * R0) * h ^ 2 =
        δ ^ 2 + 2 * δ * lam * w ^ 2 * h + C0 * h ^ 2 := by
      rw [hC0_rew]; ring
    rw [add_comm (pz₀ ^ 2)]
    exact hz0_bd.trans_eq h_rew
  · simpa [← hC1_rew] using hw1_bd
  · have hid' : 2 * (pz₀ * pz₁ + qz₀ * qz₁) + δ * u * h =
        2 * (qz₀ * qz₁ + pz₀ * pz₁) - (-1) * δ * u * h := by ring
    rw [hid', hC1_rew]
    exact hz1_bd
  · simpa [← hC2_rew] using hw2_bd
  · simpa [← hC2_rew, add_comm] using hz2_bd
  · rw [show pw₀ * pz₀ + qw₀ * qz₀ =
        δ * (rpz₀ + rqw₀) + (pw₀ - δ) * pz₀ + qw₀ * (qz₀ - δ) by
      rw [hpz₀_id, hqw₀_id]; ring]
    have ht1 := abs_add_le (δ * (rpz₀ + rqw₀) + (pw₀ - δ) * pz₀) (qw₀ * (qz₀ - δ))
    have ht2 := abs_add_le (δ * (rpz₀ + rqw₀)) ((pw₀ - δ) * pz₀)
    simp only [abs_mul, abs_of_pos hδ] at ht1 ht2
    have h0 : δ * |rpz₀ + rqw₀| ≤ δ * (R0 * h ^ 2 + R0 * h ^ 2) :=
      mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hrpz₀ hrqw₀)) hδ.le
    have h1 := mul_le_mul h_dpw h_pz (abs_nonneg _) (mul_nonneg hD0_nn hh0.le)
    have h2 := mul_le_mul h_qw h_dqz (abs_nonneg _) (mul_nonneg hD0_nn hh0.le)
    linarith [show δ * (R0 * h ^ 2 + R0 * h ^ 2) + (D0 * h) * (D0 * h) + (D0 * h) * (D0 * h) =
      C0 * h ^ 2 by rw [hC0_rew]; ring]
  · rw [show (pw₀ * pz₁ + pw₁ * pz₀) + (qw₀ * qz₁ + qw₁ * qz₀) =
        δ * (rpz₁ + rqw₁) + (pw₀ - δ) * pz₁ + pw₁ * pz₀ + qw₀ * qz₁ + qw₁ * (qz₀ - δ) by
      rw [hpz₁_id, hqw₁_id]; ring]
    have ht1 := abs_add_le (δ * (rpz₁ + rqw₁) + (pw₀ - δ) * pz₁ + pw₁ * pz₀ + qw₀ * qz₁)
      (qw₁ * (qz₀ - δ))
    have ht2 := abs_add_le (δ * (rpz₁ + rqw₁) + (pw₀ - δ) * pz₁ + pw₁ * pz₀) (qw₀ * qz₁)
    have ht3 := abs_add_le (δ * (rpz₁ + rqw₁) + (pw₀ - δ) * pz₁) (pw₁ * pz₀)
    have ht4 := abs_add_le (δ * (rpz₁ + rqw₁)) ((pw₀ - δ) * pz₁)
    simp only [abs_mul, abs_of_pos hδ] at ht1 ht2 ht3 ht4
    have h0 : δ * |rpz₁ + rqw₁| ≤ δ * (R1 * h ^ 2 + R1 * h ^ 2) :=
      mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hrpz₁ hrqw₁)) hδ.le
    have h1 := mul01 _ _ h_dpw h_pz1
    have h2 : |pw₁| * |pz₀| ≤ (D0 * h) * (D1 * h) := by
      rw [mul_comm]; exact mul01 _ _ h_pz h_pw1
    have h3 := mul01 _ _ h_qw h_qz1
    have h4 : |qw₁| * |qz₀ - δ| ≤ (D0 * h) * (D1 * h) := by
      rw [mul_comm]; exact mul01 _ _ h_dqz h_qw1
    linarith [show δ * (R1 * h ^ 2 + R1 * h ^ 2) + (D0 * h) * (D1 * h) + (D0 * h) * (D1 * h) +
      (D0 * h) * (D1 * h) + (D0 * h) * (D1 * h) = C1 * h ^ 2 by rw [hC1_rew]; ring]
  · have htri := abs_add_le (pw₁ * pz₁) (qw₁ * qz₁)
    simp only [abs_mul] at htri
    have h1 := mul_le_mul h_pw1 h_pz1 (abs_nonneg _) (mul_nonneg hD1_nn hh0.le)
    have h2 := mul_le_mul h_qw1 h_qz1 (abs_nonneg _) (mul_nonneg hD1_nn hh0.le)
    linarith [show (D1 * h) * (D1 * h) + (D1 * h) * (D1 * h) = C2 * h ^ 2 by rw [hC2_rew]; ring]

private lemma blockOp_pointwise_contraction {d : ℕ} {γ u m M₁ w lam Rc Rd Ra1 Rb1 Rc1 Rd1 h : ℝ}
    (hu : 0 ≤ u) (hM : 0 ≤ M₁) (hw0 : 0 ≤ w) (hw : w < γ / 2)
    (hlam : 0 ≤ lam) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd) (hRa1 : 0 ≤ Ra1) (hRb1 : 0 ≤ Rb1)
    (hRc1 : 0 ≤ Rc1) (hRd1 : 0 ≤ Rd1)
    (H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hsym : ∀ v u', ⟪H v, u'⟫ = ⟪v, H u'⟫)
    (hlo : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪H v, v⟫) (hhi : ∀ v, ‖H v‖ ≤ M₁ * ‖v‖)
    {c₀ c₁ d₀ d₁ a₁ b₁ : ℝ}
    (hc₀ : |c₀ - lam * h| ≤ Rc * h ^ 2)
    (hd₀ : |d₀ - (1 - lam * γ * h)| ≤ Rd * h ^ 2)
    (ha₁ : |a₁| ≤ Ra1 * h ^ 2)
    (hb₁ : |b₁ + (1 / 2 : ℝ) * u * h| ≤ Rb1 * h ^ 2)
    (hc₁ : |c₁| ≤ Rc1 * h ^ 2) (hd₁ : |d₁| ≤ Rd1 * h ^ 2)
    (X V Y U ΔX ΔV : EuclideanSpace ℝ (Fin d))
    (hΔX : ΔX = (1 : ℝ) • (X - Y) + a₁ • H (X - Y) + (c₀ • (V - U) + c₁ • H (V - U)))
    (hΔV : ΔV = (0 : ℝ) • (X - Y) + b₁ • H (X - Y) + (d₀ • (V - U) + d₁ • H (V - U))) :
    let z := γ - w
    let δ := z - w
    let α₀ := ((2 * lam * z ^ 2 - u * M₁) ⊓ (u * m - 2 * lam * w ^ 2)) / δ
    let K := 2 * blockOpQuadK γ u M₁ w lam Rc Rd Ra1 Rb1 Rc1 Rd1 / δ ^ 2 + α₀ ^ 2 / 4 + 1
    ‖w • ΔX + ΔV‖ ^ 2 + ‖z • ΔX + ΔV‖ ^ 2 ≤
      (1 - (α₀ - K * h) * h) *
        (‖coordW w X V Y U‖ ^ 2 + ‖coordZ z X V Y U‖ ^ 2) := by
  intro z δ α₀ K
  have hδ : 0 < δ := by dsimp only [δ, z]; linarith
  have hwz : w ≤ z := by dsimp only [z]; linarith
  have hz0 : 0 ≤ z := le_trans hw0 hwz
  set W := coordW w X V Y U
  set Z := coordZ z X V Y U
  set C0 := blockOpC0 γ w lam Rc Rd
  set C1 := blockOpC1 γ u w lam Rc Rd Ra1 Rb1 Rc1 Rd1
  set C2 := blockOpC2 γ u w Ra1 Rb1 Rc1 Rd1
  have hδ' : 0 < γ - 2 * w := by linarith
  have hR0_nn : 0 ≤ blockOpR0 γ w Rc Rd := by dsimp only [blockOpR0]; positivity
  have hR1_nn : 0 ≤ blockOpR1 γ w Ra1 Rb1 Rc1 Rd1 := by dsimp only [blockOpR1]; positivity
  have hD0_nn : 0 ≤ blockOpD0 γ w lam Rc Rd := by dsimp only [blockOpD0]; positivity
  have hD1_nn : 0 ≤ blockOpD1 γ u w Ra1 Rb1 Rc1 Rd1 := by dsimp only [blockOpD1]; positivity
  have hC0_nn : 0 ≤ C0 := by dsimp only [C0, blockOpC0]; positivity
  have hC1_nn : 0 ≤ C1 := by dsimp only [C1, blockOpC1]; positivity
  have hC2_nn : 0 ≤ C2 := by dsimp only [C2, blockOpC2]; positivity
  set pw₀ := -w * 1 - 0 + w * z * c₀ + z * d₀
  set pw₁ := -w * a₁ - b₁ + w * z * c₁ + z * d₁
  set pz₀ := w * 1 + 0 - w ^ 2 * c₀ - w * d₀
  set pz₁ := w * a₁ + b₁ - w ^ 2 * c₁ - w * d₁
  set qw₀ := -z * 1 - 0 + z ^ 2 * c₀ + z * d₀
  set qw₁ := -z * a₁ - b₁ + z ^ 2 * c₁ + z * d₁
  set qz₀ := z * 1 + 0 - w * z * c₀ - w * d₀
  set qz₁ := z * a₁ + b₁ - w * z * c₁ - w * d₁
  obtain ⟨hW_eq, hZ_eq⟩ := block_coord_expand hδ.ne' H (1 : ℝ) a₁ (0 : ℝ) b₁ c₀ c₁ d₀ d₁
    X V Y U ΔX ΔV hΔX hΔV
  obtain ⟨he₀_bd, hf₀_bd, he₁_bd, hf₁_bd, he₂_bd, hf₂_bd, hg₀_bd, hg₁_bd, hg₂_bd⟩ :=
    blockOp_scalar_bounds hu hw0 hw hlam hh0 hh1 hRc hRd hRa1 hRb1 hRc1 hRd1
      hc₀ hd₀ ha₁ hb₁ hc₁ hd₁
  set e₀ := pw₀ ^ 2 + qw₀ ^ 2
  set e₁ := 2 * (pw₀ * pw₁ + qw₀ * qw₁)
  set e₂ := pw₁ ^ 2 + qw₁ ^ 2
  set f₀ := pz₀ ^ 2 + qz₀ ^ 2
  set f₁ := 2 * (pz₀ * pz₁ + qz₀ * qz₁)
  set f₂ := pz₁ ^ 2 + qz₁ ^ 2
  set g₀ := pw₀ * pz₀ + qw₀ * qz₀
  set g₁ := (pw₀ * pz₁ + pw₁ * pz₀) + (qw₀ * qz₁ + qw₁ * qz₀)
  set g₂ := pw₁ * pz₁ + qw₁ * qz₁
  set Q := blockOpQuadK γ u M₁ w lam Rc Rd Ra1 Rb1 Rc1 Rd1
  have hQ_eq : C0 + C1 * M₁ + C2 * M₁ ^ 2 = Q := rfl
  have hE : ‖pw₀ • W + pw₁ • H W‖ ^ 2 + ‖qw₀ • W + qw₁ • H W‖ ^ 2 ≤
      (δ ^ 2 + δ * (u * M₁ - 2 * lam * z ^ 2) * h + Q * h ^ 2) * ‖W‖ ^ 2 := by
    have hexp : ‖pw₀ • W + pw₁ • H W‖ ^ 2 + ‖qw₀ • W + qw₁ • H W‖ ^ 2 =
        e₀ * ‖W‖ ^ 2 + e₁ * ⟪H W, W⟫ + e₂ * ‖H W‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        inner_lin_op H hsym pw₀ pw₁ pw₀ pw₁ W W, inner_lin_op H hsym qw₀ qw₁ qw₀ qw₁ W W,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      simp only [e₀, e₁, e₂]; ring
    rw [hexp]
    have hHWW_abs : |⟪H W, W⟫| ≤ M₁ * ‖W‖ ^ 2 := by
      linarith [abs_inner_secant_le H hhi W W, show M₁ * ‖W‖ * ‖W‖ = M₁ * ‖W‖ ^ 2 by ring]
    have ht0 : e₀ * ‖W‖ ^ 2 ≤ (δ ^ 2 - 2 * δ * lam * z ^ 2 * h + C0 * h ^ 2) * ‖W‖ ^ 2 :=
      mul_le_mul_of_nonneg_right he₀_bd (sq_nonneg _)
    have ht1a : (δ * u * h) * ⟪H W, W⟫ ≤ (δ * u * M₁ * h) * ‖W‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hHWW_abs)
        (mul_nonneg (mul_nonneg hδ.le hu) hh0.le)
      linarith [show δ * u * h * (M₁ * ‖W‖ ^ 2) = δ * u * M₁ * h * ‖W‖ ^ 2 by ring]
    have ht1b : (e₁ - δ * u * h) * ⟪H W, W⟫ ≤ (C1 * M₁ * h ^ 2) * ‖W‖ ^ 2 := by
      calc (e₁ - δ * u * h) * ⟪H W, W⟫ ≤ |e₁ - δ * u * h| * |⟪H W, W⟫| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ (C1 * h ^ 2) * (M₁ * ‖W‖ ^ 2) :=
            mul_le_mul he₁_bd hHWW_abs (abs_nonneg _) (mul_nonneg hC1_nn (sq_nonneg h))
        _ = (C1 * M₁ * h ^ 2) * ‖W‖ ^ 2 := by ring
    have ht2 : e₂ * ‖H W‖ ^ 2 ≤ (C2 * M₁ ^ 2 * h ^ 2) * ‖W‖ ^ 2 := by
      calc e₂ * ‖H W‖ ^ 2 ≤ (C2 * h ^ 2) * (M₁ ^ 2 * ‖W‖ ^ 2) :=
            mul_le_mul he₂_bd (norm_secant_sq_le H hhi W) (sq_nonneg _)
              (mul_nonneg hC2_nn (sq_nonneg h))
        _ = (C2 * M₁ ^ 2 * h ^ 2) * ‖W‖ ^ 2 := by ring
    linarith [show (δ ^ 2 + δ * (u * M₁ - 2 * lam * z ^ 2) * h + Q * h ^ 2) * ‖W‖ ^ 2 =
      (δ ^ 2 - 2 * δ * lam * z ^ 2 * h + C0 * h ^ 2) * ‖W‖ ^ 2 +
        (δ * u * M₁ * h) * ‖W‖ ^ 2 + (C1 * M₁ * h ^ 2) * ‖W‖ ^ 2 +
        (C2 * M₁ ^ 2 * h ^ 2) * ‖W‖ ^ 2 by rw [← hQ_eq]; ring]
  have hF : ‖pz₀ • Z + pz₁ • H Z‖ ^ 2 + ‖qz₀ • Z + qz₁ • H Z‖ ^ 2 ≤
      (δ ^ 2 + δ * (2 * lam * w ^ 2 - u * m) * h + Q * h ^ 2) * ‖Z‖ ^ 2 := by
    have hexp : ‖pz₀ • Z + pz₁ • H Z‖ ^ 2 + ‖qz₀ • Z + qz₁ • H Z‖ ^ 2 =
        f₀ * ‖Z‖ ^ 2 + f₁ * ⟪H Z, Z⟫ + f₂ * ‖H Z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        inner_lin_op H hsym pz₀ pz₁ pz₀ pz₁ Z Z, inner_lin_op H hsym qz₀ qz₁ qz₀ qz₁ Z Z,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      simp only [f₀, f₁, f₂]; ring
    rw [hexp]
    have hHZZ_abs : |⟪H Z, Z⟫| ≤ M₁ * ‖Z‖ ^ 2 := by
      linarith [abs_inner_secant_le H hhi Z Z, show M₁ * ‖Z‖ * ‖Z‖ = M₁ * ‖Z‖ ^ 2 by ring]
    have ht0 : f₀ * ‖Z‖ ^ 2 ≤ (δ ^ 2 + 2 * δ * lam * w ^ 2 * h + C0 * h ^ 2) * ‖Z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hf₀_bd (sq_nonneg _)
    have ht1a : -(δ * u * h) * ⟪H Z, Z⟫ ≤ -(δ * u * m * h) * ‖Z‖ ^ 2 := by
      have := mul_le_mul_of_nonpos_left (hlo Z)
        (neg_nonpos.mpr (mul_nonneg (mul_nonneg hδ.le hu) hh0.le))
      linarith [show -(δ * u * h) * (m * ‖Z‖ ^ 2) = -(δ * u * m * h) * ‖Z‖ ^ 2 by ring]
    have ht1b : (f₁ + δ * u * h) * ⟪H Z, Z⟫ ≤ (C1 * M₁ * h ^ 2) * ‖Z‖ ^ 2 := by
      calc (f₁ + δ * u * h) * ⟪H Z, Z⟫ ≤ |f₁ + δ * u * h| * |⟪H Z, Z⟫| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ (C1 * h ^ 2) * (M₁ * ‖Z‖ ^ 2) :=
            mul_le_mul hf₁_bd hHZZ_abs (abs_nonneg _) (mul_nonneg hC1_nn (sq_nonneg h))
        _ = (C1 * M₁ * h ^ 2) * ‖Z‖ ^ 2 := by ring
    have ht2 : f₂ * ‖H Z‖ ^ 2 ≤ (C2 * M₁ ^ 2 * h ^ 2) * ‖Z‖ ^ 2 := by
      calc f₂ * ‖H Z‖ ^ 2 ≤ (C2 * h ^ 2) * (M₁ ^ 2 * ‖Z‖ ^ 2) :=
            mul_le_mul hf₂_bd (norm_secant_sq_le H hhi Z) (sq_nonneg _)
              (mul_nonneg hC2_nn (sq_nonneg h))
        _ = (C2 * M₁ ^ 2 * h ^ 2) * ‖Z‖ ^ 2 := by ring
    linarith [show (δ ^ 2 + δ * (2 * lam * w ^ 2 - u * m) * h + Q * h ^ 2) * ‖Z‖ ^ 2 =
      (δ ^ 2 + 2 * δ * lam * w ^ 2 * h + C0 * h ^ 2) * ‖Z‖ ^ 2 +
        (-(δ * u * m * h)) * ‖Z‖ ^ 2 + (C1 * M₁ * h ^ 2) * ‖Z‖ ^ 2 +
        (C2 * M₁ ^ 2 * h ^ 2) * ‖Z‖ ^ 2 by rw [← hQ_eq]; ring]
  have cross_bd : ∀ g C Mpow inn : ℝ, 0 ≤ C → 0 ≤ Mpow → |g| ≤ C * h ^ 2 →
      |inn| ≤ Mpow * ‖W‖ * ‖Z‖ → 2 * (g * inn) ≤ C * Mpow * h ^ 2 * (‖W‖ ^ 2 + ‖Z‖ ^ 2) := by
    intro g C Mpow inn hC hMp hg hi
    have h1 : g * inn ≤ (C * h ^ 2) * (Mpow * ‖W‖ * ‖Z‖) := by
      calc g * inn ≤ |g * inn| := le_abs_self _
        _ = |g| * |inn| := abs_mul g inn
        _ ≤ (C * h ^ 2) * (Mpow * ‖W‖ * ‖Z‖) :=
            mul_le_mul hg hi (abs_nonneg _) (mul_nonneg hC (sq_nonneg h))
    have h2 : 2 * ((C * h ^ 2) * (Mpow * ‖W‖ * ‖Z‖)) ≤
        C * Mpow * h ^ 2 * (‖W‖ ^ 2 + ‖Z‖ ^ 2) := by
      calc 2 * ((C * h ^ 2) * (Mpow * ‖W‖ * ‖Z‖))
          = (C * Mpow * h ^ 2) * (2 * ‖W‖ * ‖Z‖) := by ring
        _ ≤ (C * Mpow * h ^ 2) * (‖W‖ ^ 2 + ‖Z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (two_mul_inner_le_sum_sq W Z)
              (mul_nonneg (mul_nonneg hC hMp) (sq_nonneg h))
    linarith
  have hG : 2 * ⟪pw₀ • W + pw₁ • H W, pz₀ • Z + pz₁ • H Z⟫ +
      2 * ⟪qw₀ • W + qw₁ • H W, qz₀ • Z + qz₁ • H Z⟫ ≤
      Q * h ^ 2 * (‖W‖ ^ 2 + ‖Z‖ ^ 2) := by
    have hexp : 2 * ⟪pw₀ • W + pw₁ • H W, pz₀ • Z + pz₁ • H Z⟫ +
        2 * ⟪qw₀ • W + qw₁ • H W, qz₀ • Z + qz₁ • H Z⟫ =
        2 * (g₀ * ⟪W, Z⟫) + 2 * (g₁ * ⟪H W, Z⟫) + 2 * (g₂ * ⟪H W, H Z⟫) := by
      rw [inner_lin_op H hsym pw₀ pw₁ pz₀ pz₁ W Z, inner_lin_op H hsym qw₀ qw₁ qz₀ qz₁ W Z]
      simp only [g₀, g₁, g₂]; ring
    rw [hexp]
    have ht0 := cross_bd g₀ C0 1 ⟪W, Z⟫ hC0_nn zero_le_one hg₀_bd
      (by simpa [one_mul] using abs_real_inner_le_norm W Z)
    have ht1 := cross_bd g₁ C1 M₁ ⟪H W, Z⟫ hC1_nn hM hg₁_bd (abs_inner_secant_le H hhi W Z)
    have ht2 := cross_bd g₂ C2 (M₁ ^ 2) ⟪H W, H Z⟫ hC2_nn (sq_nonneg M₁) hg₂_bd
      (abs_inner_secant_secant_le H hhi W Z)
    linarith [show Q * h ^ 2 * (‖W‖ ^ 2 + ‖Z‖ ^ 2) =
      C0 * 1 * h ^ 2 * (‖W‖ ^ 2 + ‖Z‖ ^ 2) + C1 * M₁ * h ^ 2 * (‖W‖ ^ 2 + ‖Z‖ ^ 2) +
        C2 * M₁ ^ 2 * h ^ 2 * (‖W‖ ^ 2 + ‖Z‖ ^ 2) by rw [← hQ_eq]; ring]
  have hnorm_sq : δ ^ 2 * (‖w • ΔX + ΔV‖ ^ 2 + ‖z • ΔX + ΔV‖ ^ 2) =
      (‖pw₀ • W + pw₁ • H W‖ ^ 2 + ‖qw₀ • W + qw₁ • H W‖ ^ 2) +
        (‖pz₀ • Z + pz₁ • H Z‖ ^ 2 + ‖qz₀ • Z + qz₁ • H Z‖ ^ 2) +
        (2 * ⟪pw₀ • W + pw₁ • H W, pz₀ • Z + pz₁ • H Z⟫ +
          2 * ⟪qw₀ • W + qw₁ • H W, qz₀ • Z + qz₁ • H Z⟫) := by
    have h1 : ‖δ • (w • ΔX + ΔV)‖ ^ 2 = δ ^ 2 * ‖w • ΔX + ΔV‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hδ.le, mul_pow]
    have h2 : ‖δ • (z • ΔX + ΔV)‖ ^ 2 = δ ^ 2 * ‖z • ΔX + ΔV‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hδ.le, mul_pow]
    have ha := norm_add_sq_real (pw₀ • W + pw₁ • H W) (pz₀ • Z + pz₁ • H Z)
    have hb := norm_add_sq_real (qw₀ • W + qw₁ • H W) (qz₀ • Z + qz₁ • H Z)
    rw [mul_add, ← h1, ← h2, hW_eq, hZ_eq, ha, hb]; ring
  have hmin1 : u * M₁ - 2 * lam * z ^ 2 ≤ -(δ * α₀) := by
    have hle : α₀ * δ ≤ 2 * lam * z ^ 2 - u * M₁ := by
      rw [show α₀ * δ = ((2 * lam * z ^ 2 - u * M₁) ⊓ (u * m - 2 * lam * w ^ 2)) / δ * δ
        from rfl, div_mul_cancel₀ _ hδ.ne']
      exact min_le_left _ _
    linarith
  have hmin2 : 2 * lam * w ^ 2 - u * m ≤ -(δ * α₀) := by
    have hle : α₀ * δ ≤ u * m - 2 * lam * w ^ 2 := by
      rw [show α₀ * δ = ((2 * lam * z ^ 2 - u * M₁) ⊓ (u * m - 2 * lam * w ^ 2)) / δ * δ
        from rfl, div_mul_cancel₀ _ hδ.ne']
      exact min_le_right _ _
    linarith
  have hcomb : δ ^ 2 * (‖w • ΔX + ΔV‖ ^ 2 + ‖z • ΔX + ΔV‖ ^ 2) ≤
      (δ ^ 2 - δ ^ 2 * α₀ * h + 2 * Q * h ^ 2) * (‖W‖ ^ 2 + ‖Z‖ ^ 2) := by
    have h1 : (δ ^ 2 + δ * (u * M₁ - 2 * lam * z ^ 2) * h + Q * h ^ 2) * ‖W‖ ^ 2 ≤
        (δ ^ 2 - δ ^ 2 * α₀ * h + Q * h ^ 2) * ‖W‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hsub := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin1 hδ.le) hh0.le
      linarith
    have h2 : (δ ^ 2 + δ * (2 * lam * w ^ 2 - u * m) * h + Q * h ^ 2) * ‖Z‖ ^ 2 ≤
        (δ ^ 2 - δ ^ 2 * α₀ * h + Q * h ^ 2) * ‖Z‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hsub := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin2 hδ.le) hh0.le
      linarith
    linarith
  have hdiv := div_le_div_of_nonneg_right hcomb (sq_nonneg δ)
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hδ.ne'), mul_div_right_comm] at hdiv
  refine hdiv.trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  rw [show (δ ^ 2 - δ ^ 2 * α₀ * h + 2 * Q * h ^ 2) / δ ^ 2 =
    1 - α₀ * h + (2 * Q / δ ^ 2) * h ^ 2 by field_simp]
  have h0 : 0 ≤ (α₀ ^ 2 / 4 + 1) * h ^ 2 := mul_nonneg (by positivity) (sq_nonneg h)
  linarith [show 1 - (α₀ - K * h) * h =
    1 - α₀ * h + (2 * Q / δ ^ 2) * h ^ 2 + (α₀ ^ 2 / 4 + 1) * h ^ 2 by simp only [K]; ring]

private lemma abs_phiFn_one_sub_linear_le_of_le_one {γ h lam : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    |phiFn γ h 1 lam - lam * h| ≤ (1 / 2 : ℝ) * γ * h ^ 2 := by
  refine (abs_phiFn_one_sub_linear_le hγ hh hl0).trans ?_
  have hsq : lam ^ 2 ≤ 1 := by nlinarith
  have hnn : 0 ≤ (1 / 2 : ℝ) * γ * h ^ 2 := by positivity
  calc (1 / 2 : ℝ) * γ * lam ^ 2 * h ^ 2 = lam ^ 2 * ((1 / 2 : ℝ) * γ * h ^ 2) := by ring
    _ ≤ 1 * ((1 / 2 : ℝ) * γ * h ^ 2) := mul_le_mul_of_nonneg_right hsq hnn
    _ = (1 / 2 : ℝ) * γ * h ^ 2 := one_mul _

private lemma abs_phiFn_zero_sub_linear_le_of_le_one {γ h lam : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    |phiFn γ h 0 lam - (1 - lam * γ * h)| ≤ (1 / 2 : ℝ) * γ ^ 2 * h ^ 2 := by
  refine (abs_phiFn_zero_sub_linear_le hγ hh hl0).trans ?_
  have hsq : lam ^ 2 ≤ 1 := by nlinarith
  have hnn : 0 ≤ (1 / 2 : ℝ) * γ ^ 2 * h ^ 2 := by positivity
  calc (1 / 2 : ℝ) * (lam * γ * h) ^ 2 = lam ^ 2 * ((1 / 2 : ℝ) * γ ^ 2 * h ^ 2) := by ring
    _ ≤ 1 * ((1 / 2 : ℝ) * γ ^ 2 * h ^ 2) := mul_le_mul_of_nonneg_right hsq hnn
    _ = (1 / 2 : ℝ) * γ ^ 2 * h ^ 2 := one_mul _

private lemma one_sub_quad_rate_nonneg {α₀ Q' h : ℝ} (hQ' : 0 ≤ Q') :
    0 ≤ 1 - (α₀ - (Q' + α₀ ^ 2 / 4 + 1) * h) * h := by
  have hsq : 0 ≤ (1 - (α₀ / 2) * h) ^ 2 := sq_nonneg _
  have hquad : 0 ≤ (Q' + 1) * h ^ 2 := by positivity
  linarith [show 1 - (α₀ - (Q' + α₀ ^ 2 / 4 + 1) * h) * h =
    (1 - (α₀ / 2) * h) ^ 2 + (Q' + 1) * h ^ 2 by ring]

end BlockEngine

/-! ### First Contraction Mapping (`thm:contractive_mapping_1`) -/

section ContractiveMapping1

/-- Leading `O(1)` rate `(2 λ₊ z² - u M₁) ⊓ (u m - 2 λ₊ w²) / (z - w)` in
`thm:contractive_mapping_1`. -/
def quicsortMap1Rate0 (γ u m M₁ w : ℝ) : ℝ :=
  let z := γ - w
  ((2 * lambdaPlus * z ^ 2 - u * M₁) ⊓ (u * m - 2 * lambdaPlus * w ^ 2)) / (z - w)

theorem quicsortMap1Rate0_def (γ u m M₁ w : ℝ) :
    quicsortMap1Rate0 γ u m M₁ w =
      ((2 * lambdaPlus * (γ - w) ^ 2 - u * M₁) ⊓ (u * m - 2 * lambdaPlus * w ^ 2)) /
        (γ - 2 * w) := by
  rw [quicsortMap1Rate0]; ring_nf

/-- Explicit positive `O(h)` penalty constant `K₁ > 0` in `thm:contractive_mapping_1`. -/
def quicsortMap1K (γ u m M₁ w : ℝ) : ℝ :=
  let z := γ - w
  let δ := z - w
  let α₀ := quicsortMap1Rate0 γ u m M₁ w
  2 * blockOpQuadK γ u M₁ w lambdaPlus
    ((1 / 2 : ℝ) * γ) ((1 / 2 : ℝ) * γ ^ 2)
    ((1 / 3 : ℝ) * u) ((1 / 6 : ℝ) * γ * u) ((1 / 3 : ℝ) * u) ((1 / 2 : ℝ) * u) / δ ^ 2 +
    α₀ ^ 2 / 4 + 1

theorem quicsortMap1K_pos {γ u m M₁ w : ℝ} (hu : 0 ≤ u) (hM : 0 ≤ M₁) (hw0 : 0 ≤ w)
    (hw : w < γ / 2) : 0 < quicsortMap1K γ u m M₁ w := by
  have hγ : 0 < γ := by linarith
  rw [quicsortMap1K]
  have hQ : 0 ≤ blockOpQuadK γ u M₁ w lambdaPlus ((1 / 2 : ℝ) * γ) ((1 / 2 : ℝ) * γ ^ 2)
      ((1 / 3 : ℝ) * u) ((1 / 6 : ℝ) * γ * u) ((1 / 3 : ℝ) * u) ((1 / 2 : ℝ) * u) :=
    blockOpQuadK_nonneg hu hM hw0 hw lambdaPlus_pos.le
      (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity)
  positivity

/-- Step-size-dependent rate `α₁ = α₁⁰ - K₁ h` in `thm:contractive_mapping_1`. -/
def quicsortMap1Rate (γ u m M₁ w h : ℝ) : ℝ :=
  quicsortMap1Rate0 γ u m M₁ w - quicsortMap1K γ u m M₁ w * h

theorem quicsortMap1Rate_def (γ u m M₁ w h : ℝ) :
    quicsortMap1Rate γ u m M₁ w h =
      quicsortMap1Rate0 γ u m M₁ w - quicsortMap1K γ u m M₁ w * h := by
  rw [quicsortMap1Rate]

theorem one_sub_quicsortMap1Rate_mul_nonneg {γ u m M₁ w : ℝ}
    (hu : 0 ≤ u) (hM : 0 ≤ M₁) (hw0 : 0 ≤ w) (hw : w < γ / 2) (h : ℝ) :
    0 ≤ 1 - quicsortMap1Rate γ u m M₁ w h * h := by
  have hγ : 0 < γ := by linarith
  rw [quicsortMap1Rate_def, quicsortMap1K]
  have hQ : 0 ≤ blockOpQuadK γ u M₁ w lambdaPlus ((1 / 2 : ℝ) * γ) ((1 / 2 : ℝ) * γ ^ 2)
      ((1 / 3 : ℝ) * u) ((1 / 6 : ℝ) * γ * u) ((1 / 3 : ℝ) * u) ((1 / 2 : ℝ) * u) :=
    blockOpQuadK_nonneg hu hM hw0 hw lambdaPlus_pos.le
      (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity)
  exact one_sub_quad_rate_nonneg (by positivity)

/-- Pointwise contraction of the first mapping `(X_n, V_n) ↦ (X̃_n^{(2)}, Ṽ_n^{(2)})`
(`thm:contractive_mapping_1`). -/
theorem quicsortSplit1_coord_sq_le {d : ℕ} {m M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u w h : ℝ} (hu : 0 ≤ u) (hw0 : 0 ≤ w) (hw : w < γ / 2) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (X V Y U W H K : EuclideanSpace ℝ (Fin d)) :
    let mX := quicsortSplit1 f γ u h X V W H K
    let mY := quicsortSplit1 f γ u h Y U W H K
    ‖coordW w mX.1 mX.2 mY.1 mY.2‖ ^ 2 + ‖coordZ (γ - w) mX.1 mX.2 mY.1 mY.2‖ ^ 2 ≤
      (1 - quicsortMap1Rate γ u m M₁ w h * h) *
        (‖coordW w X V Y U‖ ^ 2 + ‖coordZ (γ - w) X V Y U‖ ^ 2) := by
  intro mX mY
  have hγ : 0 < γ := by linarith
  have hM : 0 ≤ M₁ := ha2.nonneg
  set X₁ := quicsortSplitX1 γ u h X V W H K
  set Y₁ := quicsortSplitX1 γ u h Y U W H K
  set H₁ := secantHessian m f Y₁ X₁
  have hX1 : X₁ - Y₁ = (X - Y) + phiFn γ h 1 lambdaMinus • (V - U) := by
    simp only [X₁, Y₁, quicsortSplitX1_def, quicsortSplitV1_def, quicsortC_def]; module
  have hgrad : gradient f X₁ - gradient f Y₁ =
      H₁ (X - Y) + phiFn γ h 1 lambdaMinus • H₁ (V - U) := by
    rw [← secantHessian_sub ha1 ha2 Y₁ X₁, hX1, map_add, map_smul]
  have hΔX : mX.1 - mY.1 =
      (1 : ℝ) • (X - Y) + (-(phiFn γ h 1 (1 / 3 : ℝ) * u * h)) • H₁ (X - Y) +
        (phiFn γ h 1 lambdaPlus • (V - U) +
          (-(phiFn γ h 1 (1 / 3 : ℝ) * phiFn γ h 1 lambdaMinus * u * h)) • H₁ (V - U)) := by
    have hsub : mX.1 - mY.1 = (X - Y) + phiFn γ h 1 lambdaPlus • (V - U) -
        (phiFn γ h 1 (1 / 3 : ℝ) * u * h) • (gradient f X₁ - gradient f Y₁) := by
      simp only [mX, mY, quicsortSplit1_fst, quicsortSplitX2_def, quicsortSplitV1_def,
        quicsortC_def, X₁, Y₁]; module
    rw [hsub, hgrad]; module
  have hΔV : mX.2 - mY.2 =
      (0 : ℝ) • (X - Y) + (-((1 / 2 : ℝ) * phiFn γ h 0 (1 / 3 : ℝ) * u * h)) • H₁ (X - Y) +
        (phiFn γ h 0 lambdaPlus • (V - U) +
          (-((1 / 2 : ℝ) * phiFn γ h 0 (1 / 3 : ℝ) * phiFn γ h 1 lambdaMinus * u * h)) •
            H₁ (V - U)) := by
    have hsub : mX.2 - mY.2 = phiFn γ h 0 lambdaPlus • (V - U) -
        ((1 / 2 : ℝ) * phiFn γ h 0 (1 / 3 : ℝ) * u * h) • (gradient f X₁ - gradient f Y₁) := by
      simp only [mX, mY, quicsortSplit1_snd, quicsortSplitV2_def, quicsortSplitV1_def,
        quicsortC_def, X₁, Y₁]; module
    rw [hsub, hgrad]; module
  have hc₀ :=
    abs_phiFn_one_sub_linear_le_of_le_one hγ hh0.le lambdaPlus_pos.le lambdaPlus_lt_one.le
  have hd₀ :=
    abs_phiFn_zero_sub_linear_le_of_le_one hγ hh0.le lambdaPlus_pos.le lambdaPlus_lt_one.le
  have ha₁ : |-(phiFn γ h 1 (1 / 3 : ℝ) * u * h)| ≤ (1 / 3 : ℝ) * u * h ^ 2 := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hh0.le]
    have h1 := abs_phiFn_one_le hγ hh0.le (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have : |phiFn γ h 1 (1 / 3 : ℝ)| * u * h ≤ (1 / 3 * h) * u * h := by gcongr
    linarith [show (1 / 3 : ℝ) * h * u * h = (1 / 3 : ℝ) * u * h ^ 2 by ring]
  have hb₁ : |-((1 / 2 : ℝ) * phiFn γ h 0 (1 / 3 : ℝ) * u * h) + (1 / 2 : ℝ) * u * h| ≤
      (1 / 6 : ℝ) * γ * u * h ^ 2 := by
    rw [show -((1 / 2 : ℝ) * phiFn γ h 0 (1 / 3 : ℝ) * u * h) + (1 / 2 : ℝ) * u * h =
      -((1 / 2 : ℝ) * u * h) * (phiFn γ h 0 (1 / 3 : ℝ) - 1) by ring,
      abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    have h1 := abs_phiFn_zero_sub_one_le hγ hh0.le (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have : (1 / 2 : ℝ) * u * h * |phiFn γ h 0 (1 / 3 : ℝ) - 1| ≤
        (1 / 2 : ℝ) * u * h * (1 / 3 * γ * h) := by gcongr
    linarith [show (1 / 2 : ℝ) * u * h * (1 / 3 * γ * h) = (1 / 6 : ℝ) * γ * u * h ^ 2 by ring]
  have hc₁ : |-(phiFn γ h 1 (1 / 3 : ℝ) * phiFn γ h 1 lambdaMinus * u * h)| ≤
      (1 / 3 : ℝ) * u * h ^ 2 := by
    rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hh0.le]
    have h3 := abs_phiFn_one_le hγ hh0.le (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hm := abs_phiFn_one_le hγ hh0.le lambdaMinus_pos.le
    have hm1 : |phiFn γ h 1 lambdaMinus| ≤ 1 := by nlinarith [lambdaMinus_lt_one]
    have : |phiFn γ h 1 (1 / 3 : ℝ)| * |phiFn γ h 1 lambdaMinus| * u * h ≤
        ((1 / 3 : ℝ) * h) * 1 * u * h := by gcongr
    linarith [show (1 / 3 : ℝ) * h * 1 * u * h = (1 / 3 : ℝ) * u * h ^ 2 by ring]
  have hd₁ : |-((1 / 2 : ℝ) * phiFn γ h 0 (1 / 3 : ℝ) * phiFn γ h 1 lambdaMinus * u * h)| ≤
      (1 / 2 : ℝ) * u * h ^ 2 := by
    rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg hu, abs_of_nonneg hh0.le]
    have h0 := abs_phiFn_zero_le hγ hh0.le (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hm := abs_phiFn_one_le hγ hh0.le lambdaMinus_pos.le
    have hm_h : |phiFn γ h 1 lambdaMinus| ≤ h := by nlinarith [lambdaMinus_lt_one]
    have : (1 / 2 : ℝ) * |phiFn γ h 0 (1 / 3 : ℝ)| * |phiFn γ h 1 lambdaMinus| * u * h ≤
        (1 / 2 : ℝ) * 1 * h * u * h := by gcongr
    linarith [show (1 / 2 : ℝ) * 1 * h * u * h = (1 / 2 : ℝ) * u * h ^ 2 by ring]
  have hcore := blockOp_pointwise_contraction hu hM hw0 hw lambdaPlus_pos.le hh0 hh1
    (by linarith) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    H₁ (secantHessian_isSymmetric m f Y₁ X₁)
    (mul_norm_sq_le_inner_secantHessian ha1 ha2 Y₁ X₁)
    (norm_secantHessian_apply_le ha1 ha2 Y₁ X₁)
    hc₀ hd₀ ha₁ hb₁ hc₁ hd₁ X V Y U (mX.1 - mY.1) (mX.2 - mY.2) hΔX hΔV
  rw [coordW_eq, coordZ_eq]
  simpa only [quicsortMap1Rate, quicsortMap1Rate0, quicsortMap1K] using hcore

/-- `L₂` contraction of the first mapping (`thm:contractive_mapping_1`). -/
theorem lpNorm_quicsortSplit1_coord_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {m M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha1 : HasPotentialA1 m f)
    (ha2 : HasPotentialA2 M₁ f) {γ u w h : ℝ} (hu : 0 ≤ u) (hw0 : 0 ≤ w) (hw : w < γ / 2)
    (hh0 : 0 < h) (hh1 : h ≤ 1) {X V Y U W H K : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : AEStronglyMeasurable X P) (hV : AEStronglyMeasurable V P)
    (hY : AEStronglyMeasurable Y P) (hU : AEStronglyMeasurable U P)
    (hW : AEStronglyMeasurable W P) (hH : AEStronglyMeasurable H P)
    (hK : AEStronglyMeasurable K P)
    (hW_mem : MemLp (fun ω ↦ coordW w (X ω) (V ω) (Y ω) (U ω)) 2 P)
    (hZ_mem : MemLp (fun ω ↦ coordZ (γ - w) (X ω) (V ω) (Y ω) (U ω)) 2 P) :
    let mX := fun ω ↦ quicsortSplit1 f γ u h (X ω) (V ω) (W ω) (H ω) (K ω)
    let mY := fun ω ↦ quicsortSplit1 f γ u h (Y ω) (U ω) (W ω) (H ω) (K ω)
    lpNorm (fun ω ↦ coordW w (mX ω).1 (mX ω).2 (mY ω).1 (mY ω).2) 2 P ^ 2 +
        lpNorm (fun ω ↦ coordZ (γ - w) (mX ω).1 (mX ω).2 (mY ω).1 (mY ω).2) 2 P ^ 2 ≤
      (1 - quicsortMap1Rate γ u m M₁ w h * h) *
        (lpNorm (fun ω ↦ coordW w (X ω) (V ω) (Y ω) (U ω)) 2 P ^ 2 +
          lpNorm (fun ω ↦ coordZ (γ - w) (X ω) (V ω) (Y ω) (U ω)) 2 P ^ 2) := by
  intro mX mY
  have hmX := aestronglyMeasurable_quicsortSplit1 ha2 γ u h hX hV hW hH hK
  have hmY := aestronglyMeasurable_quicsortSplit1 ha2 γ u h hY hU hW hH hK
  exact (lift_pair_lpNorm_sq (one_sub_quicsortMap1Rate_mul_nonneg hu ha2.nonneg hw0 hw h)
    (aestronglyMeasurable_coordW w hmX.fst hmX.snd hmY.fst hmY.snd)
    (aestronglyMeasurable_coordZ (γ - w) hmX.fst hmX.snd hmY.fst hmY.snd)
    hW_mem hZ_mem fun ω ↦
      quicsortSplit1_coord_sq_le ha1 ha2 hu hw0 hw hh0 hh1
        (X ω) (V ω) (Y ω) (U ω) (W ω) (H ω) (K ω)).2.2

end ContractiveMapping1

/-! ### Second Contraction Mapping (`thm:contractive_mapping_2`) -/

section ContractiveMapping2

/-- Leading `O(1)` rate `(2 λ₋ z² - u M₁) ⊓ (u m - 2 λ₋ w²) / (z - w)` in
`thm:contractive_mapping_2`. -/
def quicsortMap2Rate0 (γ u m M₁ w : ℝ) : ℝ :=
  let z := γ - w
  ((2 * lambdaMinus * z ^ 2 - u * M₁) ⊓ (u * m - 2 * lambdaMinus * w ^ 2)) / (z - w)

theorem quicsortMap2Rate0_def (γ u m M₁ w : ℝ) :
    quicsortMap2Rate0 γ u m M₁ w =
      ((2 * lambdaMinus * (γ - w) ^ 2 - u * M₁) ⊓ (u * m - 2 * lambdaMinus * w ^ 2)) /
        (γ - 2 * w) := by
  rw [quicsortMap2Rate0]; ring_nf

/-- Explicit positive `O(h)` penalty constant `K₂ > 0` in `thm:contractive_mapping_2`, ensuring
`1 - α₂ h ≥ 0` on all `(0, 1]`. -/
def quicsortMap2K (γ u m M₁ w : ℝ) : ℝ :=
  let z := γ - w
  let δ := z - w
  let α₀ := quicsortMap2Rate0 γ u m M₁ w
  2 * blockOpQuadK γ u M₁ w lambdaMinus ((1 / 2 : ℝ) * γ) ((1 / 2 : ℝ) * γ ^ 2)
    ((1 / 2 : ℝ) * u) ((1 / 2 : ℝ) * γ * u) 0 0 / δ ^ 2 + α₀ ^ 2 / 4 + 1

theorem quicsortMap2K_pos {γ u m M₁ w : ℝ} (hu : 0 ≤ u) (hM : 0 ≤ M₁) (hw0 : 0 ≤ w)
    (hw : w < γ / 2) : 0 < quicsortMap2K γ u m M₁ w := by
  have hγ : 0 < γ := by linarith
  rw [quicsortMap2K]
  have hQ : 0 ≤ blockOpQuadK γ u M₁ w lambdaMinus ((1 / 2 : ℝ) * γ) ((1 / 2 : ℝ) * γ ^ 2)
      ((1 / 2 : ℝ) * u) ((1 / 2 : ℝ) * γ * u) 0 0 :=
    blockOpQuadK_nonneg hu hM hw0 hw lambdaMinus_pos.le
      (by positivity) (by positivity) (by positivity) (by positivity) le_rfl le_rfl
  positivity

/-- Step-size-dependent rate `α₂ = α₂⁰ - K₂ h` in `thm:contractive_mapping_2`. -/
def quicsortMap2Rate (γ u m M₁ w h : ℝ) : ℝ :=
  quicsortMap2Rate0 γ u m M₁ w - quicsortMap2K γ u m M₁ w * h

theorem quicsortMap2Rate_def (γ u m M₁ w h : ℝ) :
    quicsortMap2Rate γ u m M₁ w h =
      quicsortMap2Rate0 γ u m M₁ w - quicsortMap2K γ u m M₁ w * h := by
  rw [quicsortMap2Rate]

theorem one_sub_quicsortMap2Rate_mul_nonneg {γ u m M₁ w : ℝ}
    (hu : 0 ≤ u) (hM : 0 ≤ M₁) (hw0 : 0 ≤ w) (hw : w < γ / 2) (h : ℝ) :
    0 ≤ 1 - quicsortMap2Rate γ u m M₁ w h * h := by
  have hγ : 0 < γ := by linarith
  rw [quicsortMap2Rate_def, quicsortMap2K]
  have hQ : 0 ≤ blockOpQuadK γ u M₁ w lambdaMinus ((1 / 2 : ℝ) * γ) ((1 / 2 : ℝ) * γ ^ 2)
      ((1 / 2 : ℝ) * u) ((1 / 2 : ℝ) * γ * u) 0 0 :=
    blockOpQuadK_nonneg hu hM hw0 hw lambdaMinus_pos.le
      (by positivity) (by positivity) (by positivity) (by positivity) le_rfl le_rfl
  exact one_sub_quad_rate_nonneg (by positivity)

/-- Pointwise contraction of the second mapping `(X₂, V₂) ↦ (X̃_{n+1}, Ṽ_{n+1})`
(`thm:contractive_mapping_2`). -/
theorem quicsortSplit2_coord_sq_le {d : ℕ} {m M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u w h : ℝ} (hu : 0 ≤ u) (hw0 : 0 ≤ w) (hw : w < γ / 2) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (X₂ V₂ Y₂ U₂ W H K : EuclideanSpace ℝ (Fin d)) :
    let mX := quicsortSplit2 f γ u h X₂ V₂ W H K
    let mY := quicsortSplit2 f γ u h Y₂ U₂ W H K
    ‖coordW w mX.1 mX.2 mY.1 mY.2‖ ^ 2 + ‖coordZ (γ - w) mX.1 mX.2 mY.1 mY.2‖ ^ 2 ≤
      (1 - quicsortMap2Rate γ u m M₁ w h * h) *
        (‖coordW w X₂ V₂ Y₂ U₂‖ ^ 2 + ‖coordZ (γ - w) X₂ V₂ Y₂ U₂‖ ^ 2) := by
  intro mX mY
  have hγ : 0 < γ := by linarith
  have hM : 0 ≤ M₁ := ha2.nonneg
  set H₂ := secantHessian m f Y₂ X₂
  have hgrad : gradient f X₂ - gradient f Y₂ = H₂ (X₂ - Y₂) :=
    (secantHessian_sub ha1 ha2 Y₂ X₂).symm
  have hΔX : mX.1 - mY.1 =
      (1 : ℝ) • (X₂ - Y₂) + (-((1 / 2 : ℝ) * phiFn γ h 1 lambdaMinus * u * h)) • H₂ (X₂ - Y₂) +
        (phiFn γ h 1 lambdaMinus • (V₂ - U₂) + (0 : ℝ) • H₂ (V₂ - U₂)) := by
    have hsub : mX.1 - mY.1 = (X₂ - Y₂) -
        ((1 / 2 : ℝ) * phiFn γ h 1 lambdaMinus * u * h) • (gradient f X₂ - gradient f Y₂) +
        phiFn γ h 1 lambdaMinus • (V₂ - U₂) := by
      simp only [mX, mY, quicsortSplit2_fst, quicsortSplit2X_def, quicsortC_def]; module
    rw [hsub, hgrad]; module
  have hΔV : mX.2 - mY.2 =
      (0 : ℝ) • (X₂ - Y₂) + (-((1 / 2 : ℝ) * phiFn γ h 0 lambdaMinus * u * h)) • H₂ (X₂ - Y₂) +
        (phiFn γ h 0 lambdaMinus • (V₂ - U₂) + (0 : ℝ) • H₂ (V₂ - U₂)) := by
    have hsub : mX.2 - mY.2 = phiFn γ h 0 lambdaMinus • (V₂ - U₂) -
        ((1 / 2 : ℝ) * phiFn γ h 0 lambdaMinus * u * h) • (gradient f X₂ - gradient f Y₂) := by
      simp only [mX, mY, quicsortSplit2_snd, quicsortSplit2V_def, quicsortC_def]; module
    rw [hsub, hgrad]; module
  have hc₀ :=
    abs_phiFn_one_sub_linear_le_of_le_one hγ hh0.le lambdaMinus_pos.le lambdaMinus_lt_one.le
  have hd₀ :=
    abs_phiFn_zero_sub_linear_le_of_le_one hγ hh0.le lambdaMinus_pos.le lambdaMinus_lt_one.le
  have ha₁ : |-((1 / 2 : ℝ) * phiFn γ h 1 lambdaMinus * u * h)| ≤ (1 / 2 : ℝ) * u * h ^ 2 := by
    rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg hu, abs_of_nonneg hh0.le]
    have hm := abs_phiFn_one_le hγ hh0.le lambdaMinus_pos.le
    have hm_h : |phiFn γ h 1 lambdaMinus| ≤ h := by nlinarith [lambdaMinus_lt_one]
    have : (1 / 2 : ℝ) * |phiFn γ h 1 lambdaMinus| * u * h ≤ (1 / 2 : ℝ) * h * u * h := by gcongr
    linarith [show (1 / 2 : ℝ) * h * u * h = (1 / 2 : ℝ) * u * h ^ 2 by ring]
  have hb₁ : |-((1 / 2 : ℝ) * phiFn γ h 0 lambdaMinus * u * h) + (1 / 2 : ℝ) * u * h| ≤
      (1 / 2 : ℝ) * γ * u * h ^ 2 := by
    rw [show -((1 / 2 : ℝ) * phiFn γ h 0 lambdaMinus * u * h) + (1 / 2 : ℝ) * u * h =
      -((1 / 2 : ℝ) * u * h) * (phiFn γ h 0 lambdaMinus - 1) by ring,
      abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    have hm := abs_phiFn_zero_sub_one_le hγ hh0.le lambdaMinus_pos.le
    have hm_le : |phiFn γ h 0 lambdaMinus - 1| ≤ γ * h := by
      nlinarith [lambdaMinus_lt_one, mul_nonneg hγ.le hh0.le]
    have : (1 / 2 : ℝ) * u * h * |phiFn γ h 0 lambdaMinus - 1| ≤
        (1 / 2 : ℝ) * u * h * (γ * h) := by gcongr
    linarith [show (1 / 2 : ℝ) * u * h * (γ * h) = (1 / 2 : ℝ) * γ * u * h ^ 2 by ring]
  have hc₁ : |(0 : ℝ)| ≤ 0 * h ^ 2 := by simp
  have hd₁ : |(0 : ℝ)| ≤ 0 * h ^ 2 := by simp
  have hcore := blockOp_pointwise_contraction hu hM hw0 hw lambdaMinus_pos.le hh0 hh1
    (by linarith) (by positivity) (by positivity) (by positivity) le_rfl le_rfl
    H₂ (secantHessian_isSymmetric m f Y₂ X₂)
    (mul_norm_sq_le_inner_secantHessian ha1 ha2 Y₂ X₂)
    (norm_secantHessian_apply_le ha1 ha2 Y₂ X₂)
    hc₀ hd₀ ha₁ hb₁ hc₁ hd₁ X₂ V₂ Y₂ U₂ (mX.1 - mY.1) (mX.2 - mY.2) hΔX hΔV
  rw [coordW_eq, coordZ_eq]
  simpa only [quicsortMap2Rate, quicsortMap2Rate0, quicsortMap2K] using hcore

/-- `L₂` contraction of the second mapping (`thm:contractive_mapping_2`). -/
theorem lpNorm_quicsortSplit2_coord_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {m M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha1 : HasPotentialA1 m f)
    (ha2 : HasPotentialA2 M₁ f) {γ u w h : ℝ} (hu : 0 ≤ u) (hw0 : 0 ≤ w) (hw : w < γ / 2)
    (hh0 : 0 < h) (hh1 : h ≤ 1) {X₂ V₂ Y₂ U₂ W H K : Ω → EuclideanSpace ℝ (Fin d)}
    (hX₂ : AEStronglyMeasurable X₂ P) (hV₂ : AEStronglyMeasurable V₂ P)
    (hY₂ : AEStronglyMeasurable Y₂ P) (hU₂ : AEStronglyMeasurable U₂ P)
    (hW : AEStronglyMeasurable W P) (hH : AEStronglyMeasurable H P)
    (hK : AEStronglyMeasurable K P)
    (hW_mem : MemLp (fun ω ↦ coordW w (X₂ ω) (V₂ ω) (Y₂ ω) (U₂ ω)) 2 P)
    (hZ_mem : MemLp (fun ω ↦ coordZ (γ - w) (X₂ ω) (V₂ ω) (Y₂ ω) (U₂ ω)) 2 P) :
    let mX := fun ω ↦ quicsortSplit2 f γ u h (X₂ ω) (V₂ ω) (W ω) (H ω) (K ω)
    let mY := fun ω ↦ quicsortSplit2 f γ u h (Y₂ ω) (U₂ ω) (W ω) (H ω) (K ω)
    lpNorm (fun ω ↦ coordW w (mX ω).1 (mX ω).2 (mY ω).1 (mY ω).2) 2 P ^ 2 +
        lpNorm (fun ω ↦ coordZ (γ - w) (mX ω).1 (mX ω).2 (mY ω).1 (mY ω).2) 2 P ^ 2 ≤
      (1 - quicsortMap2Rate γ u m M₁ w h * h) *
        (lpNorm (fun ω ↦ coordW w (X₂ ω) (V₂ ω) (Y₂ ω) (U₂ ω)) 2 P ^ 2 +
          lpNorm (fun ω ↦ coordZ (γ - w) (X₂ ω) (V₂ ω) (Y₂ ω) (U₂ ω)) 2 P ^ 2) := by
  intro mX mY
  have hmX := aestronglyMeasurable_quicsortSplit2 ha2 γ u h hX₂ hV₂ hW hH hK
  have hmY := aestronglyMeasurable_quicsortSplit2 ha2 γ u h hY₂ hU₂ hW hH hK
  exact (lift_pair_lpNorm_sq (one_sub_quicsortMap2Rate_mul_nonneg hu ha2.nonneg hw0 hw h)
    (aestronglyMeasurable_coordW w hmX.fst hmX.snd hmY.fst hmY.snd)
    (aestronglyMeasurable_coordZ (γ - w) hmX.fst hmX.snd hmY.fst hmY.snd)
    hW_mem hZ_mem fun ω ↦
      quicsortSplit2_coord_sq_le ha1 ha2 hu hw0 hw hh0 hh1
        (X₂ ω) (V₂ ω) (Y₂ ω) (U₂ ω) (W ω) (H ω) (K ω)).2.2

end ContractiveMapping2

end Papers.arxiv_2508_16485

end
