module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin Lin, "Dissipative Preparation of
   Many-Body Quantum States: Towards Practical Quantum Advantage", arXiv:2505.21308,
   https://arxiv.org/abs/2505.21308, DOI: https://doi.org/10.1063/5.0283315. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2505_21308.Defs
public import Papers.arxiv_2505_21308.Stinespring
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# GKSL CPTP Contractivity and Lindblad Simulation Error Bounds (`arXiv:2505.21308`, §2.2)

Using the first-order Stinespring dilation channel from `Stinespring.lean` and Lie–Trotter product
convergence, this module proves that every continuous-time GKSL semigroup `e^{t ℒ}` (`t ≥ 0`)
preserves positive semidefiniteness and density matrices and is trace-norm contractive, and
establishes the single-step and accumulated simulation error bounds of `arXiv:2505.21308`, §2.2
(Equations `(6)`–`(8)`, `main.tex:294–308`).

## Main results

- `posSemidef_lindbladFlow`, `isDensityMatrix_lindbladFlow`, `traceNorm_lindbladFlow_le`,
  `traceDistance_lindbladFlow_le`: unconditional CPTP preservation and trace-norm / trace-distance
  contractivity of `e^{t ℒ}` for all `t ≥ 0`.
- `traceNorm_lindbladFlow_sub_fixedPoint_antitone`: trace distance to any fixed point `σ` is
  monotonically nonincreasing along `e^{t ℒ}`.
- `exists_stinespringChannel_single_step_error`: global single-step bound
  `‖e^{ℒ Δt}(ρ) - Φ(ρ)‖₁ ≤ C (Δt)²` (`main.tex:294`).
- `stinespringChannel_iter_error`, `exists_stinespringChannel_iter_error`: accumulated error
  `‖e^{ℒ T}(ρ) - Φ^r(ρ)‖₁ ≤ C T Δt` for `T = r Δt` (`main.tex:298`).
- `highOrder_stinespring_iter_error`: high-order accumulated error `C_p T (Δt)^p` for any
  order-`p` Stinespring channel (`eqn:stinespring_highorder`, `main.tex:307`).
-/

public section

noncomputable section

open Complex Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2505_21308

/-! ### Lie–Trotter product convergence and CPTP contractivity of `e^{t ℒ}` -/

section CPTPAndContractivity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coherent unitary channel `ρ ↦ e^{-i G h} ρ e^{i G h}` as a continuous linear map. -/
private def unitaryStepCLM (G : Matrix ι ι ℂ) (h : ℝ) : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ :=
  let U : Matrix ι ι ℂ := NormedSpace.exp ((-Complex.I * (h : ℂ)) • G)
  (LinearMap.mk
    (AddHom.mk (fun ρ ↦ U * ρ * Uᴴ) fun ρ σ ↦ by simp [Matrix.mul_add, Matrix.add_mul])
    fun c ρ ↦ by simp).toContinuousLinearMap

private theorem unitaryStepCLM_mem_unitaryGroup {G : Matrix ι ι ℂ} (hG : G.IsHermitian) (h : ℝ) :
    NormedSpace.exp ((-Complex.I * (h : ℂ)) • G) ∈ Matrix.unitaryGroup ι ℂ := by
  apply exp_mem_unitaryGroup_of_conjTranspose_eq_neg
  rw [conjTranspose_smul, hG.eq, ← neg_smul]
  congr 1
  simp

private theorem posSemidef_unitaryStepCLM (G : Matrix ι ι ℂ) (h : ℝ) {ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) : (unitaryStepCLM G h ρ).PosSemidef :=
  hρ.mul_mul_conjTranspose_same _

private theorem traceNorm_unitaryStepCLM_le {G : Matrix ι ι ℂ} (hG : G.IsHermitian) (h : ℝ)
    (Δ : Matrix ι ι ℂ) : (unitaryStepCLM G h Δ).traceNorm ≤ Δ.traceNorm := by
  have hU := unitaryStepCLM_mem_unitaryGroup hG h
  have hUU : (NormedSpace.exp ((-Complex.I * (h : ℂ)) • G))ᴴ *
      NormedSpace.exp ((-Complex.I * (h : ℂ)) • G) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp hU
  exact (Matrix.traceNorm_isometry_conj hUU Δ).le

/-- Second-order Taylor bound for `unitaryStepCLM G h` on `[0, 1]`. -/
private theorem exists_unitaryStepCLM_taylor_bound {G : Matrix ι ι ℂ} (hG : G.IsHermitian) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 ≤ h → h ≤ 1 → ∀ ρ : Matrix ι ι ℂ,
      ‖unitaryStepCLM G h ρ - (ρ + (h : ℂ) • coherentLindbladian G ρ)‖ ≤ C * h ^ 2 * ‖ρ‖ := by
  let g0 : ℝ := ‖G‖
  let Rbound : ℝ := g0 ^ 2 * Real.exp g0
  let C : ℝ := 2 * Rbound + (g0 + Rbound) ^ 2
  refine ⟨C, by positivity, fun h hh0 hh1 ρ ↦ ?_⟩
  let X : Matrix ι ι ℂ := (-Complex.I * (h : ℂ)) • G
  have hXnorm : ‖X‖ = h * g0 := by
    rw [norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hh0]
  have hXle : h * g0 ≤ g0 := mul_le_of_le_one_left (norm_nonneg G) hh1
  let U := NormedSpace.exp X
  let R : Matrix ι ι ℂ := U - (1 + X)
  have hR : ‖R‖ ≤ Rbound * h ^ 2 := by
    have hrem := norm_exp_sub_sum_range_le X (k := 2) (by decide)
    have hsum2 : ∑ n ∈ Finset.range 2, (n.factorial : ℂ)⁻¹ • X ^ n = 1 + X := by
      simp [Finset.sum_range_succ]
    rw [hsum2] at hrem
    calc ‖R‖ ≤ ‖X‖ ^ 2 * Real.exp ‖X‖ := hrem
      _ ≤ (h * g0) ^ 2 * Real.exp g0 := by
          rw [hXnorm]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hXle) (sq_nonneg _)
      _ = Rbound * h ^ 2 := by simp [Rbound]; ring
  let B : Matrix ι ι ℂ := X + R
  have hU_eq : U = 1 + B := by simp only [B, R]; abel
  have hB_norm : ‖B‖ ≤ (g0 + Rbound) * h := by
    have hh2 : h ^ 2 ≤ h := by nlinarith
    have h1 : ‖B‖ ≤ ‖X‖ + ‖R‖ := norm_add_le X R
    have h2 : Rbound * h ^ 2 ≤ Rbound * h := mul_le_mul_of_nonneg_left hh2 (by positivity)
    rw [hXnorm] at h1
    linarith
  have hXh : Xᴴ = -X := by
    rw [conjTranspose_smul, hG.eq, ← neg_smul]
    congr 1; simp
  have hdiff : unitaryStepCLM G h ρ - (ρ + (h : ℂ) • coherentLindbladian G ρ) =
      R * ρ + ρ * Rᴴ + B * ρ * Bᴴ := by
    change U * ρ * Uᴴ - (ρ + (h : ℂ) • coherentLindbladian G ρ) = _
    rw [hU_eq, coherentLindbladian_apply, conjTranspose_add, conjTranspose_one]
    have hBh : Bᴴ = -X + Rᴴ := by rw [conjTranspose_add, hXh]
    have hU_exp : (1 + B) * ρ * (1 + Bᴴ) = ρ + B * ρ + ρ * Bᴴ + B * ρ * Bᴴ := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
      abel
    have hX_lin : X * ρ - ρ * X = (h : ℂ) • ((-Complex.I) • (G * ρ - ρ * G)) := by
      simp only [X, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, smul_smul]
      ring_nf
    rw [hU_exp, ← hX_lin, hBh]
    simp only [B, Matrix.add_mul, Matrix.mul_add, Matrix.mul_neg]
    abel
  rw [hdiff]
  have hn1 : ‖R * ρ‖ ≤ Rbound * h ^ 2 * ‖ρ‖ :=
    (norm_mul_le R ρ).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg ρ))
  have hn2 : ‖ρ * Rᴴ‖ ≤ Rbound * h ^ 2 * ‖ρ‖ := by
    calc ‖ρ * Rᴴ‖ ≤ ‖ρ‖ * ‖Rᴴ‖ := norm_mul_le _ _
      _ = ‖R‖ * ‖ρ‖ := by rw [Matrix.l2_opNorm_conjTranspose, mul_comm]
      _ ≤ Rbound * h ^ 2 * ‖ρ‖ := mul_le_mul_of_nonneg_right hR (norm_nonneg ρ)
  have hn3 : ‖B * ρ * Bᴴ‖ ≤ (g0 + Rbound) ^ 2 * h ^ 2 * ‖ρ‖ := by
    calc ‖B * ρ * Bᴴ‖ ≤ ‖B * ρ‖ * ‖Bᴴ‖ := norm_mul_le _ _
      _ ≤ (‖B‖ * ‖ρ‖) * ‖B‖ := by
          rw [Matrix.l2_opNorm_conjTranspose]
          exact mul_le_mul_of_nonneg_right (norm_mul_le B ρ) (norm_nonneg B)
      _ = ‖B‖ ^ 2 * ‖ρ‖ := by ring
      _ ≤ ((g0 + Rbound) * h) ^ 2 * ‖ρ‖ :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg B) hB_norm 2) (norm_nonneg ρ)
      _ = (g0 + Rbound) ^ 2 * h ^ 2 * ‖ρ‖ := by ring
  have htri1 := norm_add_le (R * ρ + ρ * Rᴴ) (B * ρ * Bᴴ)
  have htri2 := norm_add_le (R * ρ) (ρ * Rᴴ)
  calc ‖R * ρ + ρ * Rᴴ + B * ρ * Bᴴ‖
      ≤ Rbound * h ^ 2 * ‖ρ‖ + Rbound * h ^ 2 * ‖ρ‖ + (g0 + Rbound) ^ 2 * h ^ 2 * ‖ρ‖ := by
        linarith
    _ = C * h ^ 2 * ‖ρ‖ := by simp [C]; ring

/-- Composition of a list of single-jump Stinespring channels. -/
private def stinespringListCLM : List (Matrix ι ι ℂ) → ℝ → Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ
  | [], _ => ContinuousLinearMap.id ℂ (Matrix ι ι ℂ)
  | K :: Ks, h => (stinespringChannelCLM K h).comp (stinespringListCLM Ks h)

private theorem posSemidef_stinespringListCLM (Ks : List (Matrix ι ι ℂ)) (h : ℝ)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) : (stinespringListCLM Ks h ρ).PosSemidef := by
  induction Ks with
  | nil => simpa [stinespringListCLM] using hρ
  | cons K Ks ih =>
    rw [stinespringListCLM, ContinuousLinearMap.comp_apply, stinespringChannelCLM_apply,
      stinespringChannel_eq_general]
    exact posSemidef_generalStinespringChannel (stinespringUnitary K h) 0 ih

private theorem traceNorm_stinespringListCLM_le (Ks : List (Matrix ι ι ℂ)) (h : ℝ)
    (Δ : Matrix ι ι ℂ) : (stinespringListCLM Ks h Δ).traceNorm ≤ Δ.traceNorm := by
  induction Ks with
  | nil => simp [stinespringListCLM]
  | cons K Ks ih =>
    rw [stinespringListCLM, ContinuousLinearMap.comp_apply, stinespringChannelCLM_apply]
    exact (traceNorm_stinespringChannel_le K h _).trans ih

/-- Product rule for first-order operator approximations on `0 ≤ h ≤ 1`. -/
private theorem comp_taylor_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Φ₁ Φ₂ : ℝ → E →L[ℂ] E) (L₁ L₂ : E →L[ℂ] E) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (h1 : ∀ h : ℝ, 0 ≤ h → h ≤ 1 → ∀ x, ‖Φ₁ h x - (x + (h : ℂ) • L₁ x)‖ ≤ C₁ * h ^ 2 * ‖x‖)
    (h2 : ∀ h : ℝ, 0 ≤ h → h ≤ 1 → ∀ x, ‖Φ₂ h x - (x + (h : ℂ) • L₂ x)‖ ≤ C₂ * h ^ 2 * ‖x‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 ≤ h → h ≤ 1 → ∀ x,
      ‖(Φ₁ h).comp (Φ₂ h) x - (x + (h : ℂ) • (L₁ + L₂) x)‖ ≤ C * h ^ 2 * ‖x‖ := by
  let M₁ : ℝ := 1 + ‖L₁‖ + C₁
  let C : ℝ := M₁ * C₂ + ‖L₁‖ * ‖L₂‖ + C₁ * (1 + ‖L₂‖)
  refine ⟨C, by positivity, fun h hh0 hh1 x ↦ ?_⟩
  have hΦ₁_le : ∀ y : E, ‖Φ₁ h y‖ ≤ M₁ * ‖y‖ := by
    intro y
    have he := h1 h hh0 hh1 y
    have htri : ‖Φ₁ h y‖ ≤ ‖Φ₁ h y - (y + (h : ℂ) • L₁ y)‖ + ‖y + (h : ℂ) • L₁ y‖ := by
      simpa [sub_add_cancel] using norm_add_le (Φ₁ h y - (y + (h : ℂ) • L₁ y)) (y + (h : ℂ) • L₁ y)
    have hsm : ‖(h : ℂ) • L₁ y‖ ≤ ‖L₁‖ * ‖y‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hh0]
      calc h * ‖L₁ y‖ ≤ 1 * (‖L₁‖ * ‖y‖) :=
            mul_le_mul hh1 (L₁.le_opNorm y) (norm_nonneg _) zero_le_one
        _ = ‖L₁‖ * ‖y‖ := one_mul _
    have hlin : ‖y + (h : ℂ) • L₁ y‖ ≤ (1 + ‖L₁‖) * ‖y‖ := by
      have ha := norm_add_le y ((h : ℂ) • L₁ y)
      linarith
    have hh2 : C₁ * h ^ 2 * ‖y‖ ≤ C₁ * ‖y‖ := by
      have hsq : h ^ 2 ≤ 1 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hC₁) (norm_nonneg y)
      linarith
    change ‖Φ₁ h y‖ ≤ (1 + ‖L₁‖ + C₁) * ‖y‖
    linarith
  let y : E := x + (h : ℂ) • L₂ x
  have hy_norm : ‖y‖ ≤ (1 + ‖L₂‖) * ‖x‖ := by
    have hsm : ‖(h : ℂ) • L₂ x‖ ≤ ‖L₂‖ * ‖x‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hh0]
      calc h * ‖L₂ x‖ ≤ 1 * (‖L₂‖ * ‖x‖) :=
            mul_le_mul hh1 (L₂.le_opNorm x) (norm_nonneg _) zero_le_one
        _ = ‖L₂‖ * ‖x‖ := one_mul _
    have ha := norm_add_le x ((h : ℂ) • L₂ x)
    linarith
  have hsplit : (Φ₁ h).comp (Φ₂ h) x - (x + (h : ℂ) • (L₁ + L₂) x) =
      Φ₁ h (Φ₂ h x - y) + (Φ₁ h y - (y + (h : ℂ) • L₁ y)) +
        ((h : ℂ) ^ 2 • L₁ (L₂ x)) := by
    simp only [ContinuousLinearMap.comp_apply, map_sub, add_apply, y, map_add, map_smul, smul_add,
      smul_smul, sq]
    abel
  rw [hsplit]
  have hn1 : ‖Φ₁ h (Φ₂ h x - y)‖ ≤ M₁ * C₂ * h ^ 2 * ‖x‖ := by
    calc ‖Φ₁ h (Φ₂ h x - y)‖ ≤ M₁ * ‖Φ₂ h x - y‖ := hΦ₁_le _
      _ ≤ M₁ * (C₂ * h ^ 2 * ‖x‖) := mul_le_mul_of_nonneg_left (h2 h hh0 hh1 x) (by positivity)
      _ = M₁ * C₂ * h ^ 2 * ‖x‖ := by ring
  have hn2 : ‖Φ₁ h y - (y + (h : ℂ) • L₁ y)‖ ≤ C₁ * (1 + ‖L₂‖) * h ^ 2 * ‖x‖ := by
    calc ‖Φ₁ h y - (y + (h : ℂ) • L₁ y)‖
        ≤ C₁ * h ^ 2 * ‖y‖ := h1 h hh0 hh1 y
      _ ≤ C₁ * h ^ 2 * ((1 + ‖L₂‖) * ‖x‖) := mul_le_mul_of_nonneg_left hy_norm (by positivity)
      _ = C₁ * (1 + ‖L₂‖) * h ^ 2 * ‖x‖ := by ring
  have hn3 : ‖(h : ℂ) ^ 2 • L₁ (L₂ x)‖ ≤ ‖L₁‖ * ‖L₂‖ * h ^ 2 * ‖x‖ := by
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hh0]
    calc h ^ 2 * ‖L₁ (L₂ x)‖ ≤ h ^ 2 * (‖L₁‖ * ‖L₂ x‖) :=
          mul_le_mul_of_nonneg_left (L₁.le_opNorm _) (sq_nonneg h)
      _ ≤ h ^ 2 * (‖L₁‖ * (‖L₂‖ * ‖x‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (L₂.le_opNorm x) (norm_nonneg L₁)) (sq_nonneg h)
      _ = ‖L₁‖ * ‖L₂‖ * h ^ 2 * ‖x‖ := by ring
  have htri1 := norm_add_le (Φ₁ h (Φ₂ h x - y) + (Φ₁ h y - (y + (h : ℂ) • L₁ y)))
    ((h : ℂ) ^ 2 • L₁ (L₂ x))
  have htri2 := norm_add_le (Φ₁ h (Φ₂ h x - y)) (Φ₁ h y - (y + (h : ℂ) • L₁ y))
  calc ‖Φ₁ h (Φ₂ h x - y) + (Φ₁ h y - (y + (h : ℂ) • L₁ y)) + (h : ℂ) ^ 2 • L₁ (L₂ x)‖
      ≤ M₁ * C₂ * h ^ 2 * ‖x‖ + C₁ * (1 + ‖L₂‖) * h ^ 2 * ‖x‖ +
          ‖L₁‖ * ‖L₂‖ * h ^ 2 * ‖x‖ := by linarith
    _ = C * h ^ 2 * ‖x‖ := by simp [C]; ring

/-- Taylor bound for `stinespringListCLM Ks h` matching `∑_{K ∈ Ks} dissipator K`. -/
private theorem exists_stinespringListCLM_taylor_bound (Ks : List (Matrix ι ι ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 ≤ h → h ≤ 1 → ∀ ρ : Matrix ι ι ℂ,
      ‖stinespringListCLM Ks h ρ -
        (ρ + (h : ℂ) • (Ks.map fun K ↦ (dissipator K).toContinuousLinearMap).sum ρ)‖ ≤
          C * h ^ 2 * ‖ρ‖ := by
  induction Ks with
  | nil =>
    refine ⟨0, le_rfl, fun _ _ _ ρ ↦ ?_⟩
    simp [stinespringListCLM]
  | cons K Ks ih =>
    obtain ⟨C₁, hC₁, h1⟩ := exists_stinespringChannel_taylor_bound K
    obtain ⟨C₂, hC₂, h2⟩ := ih
    obtain ⟨C, hC, hcomp⟩ := comp_taylor_bound (stinespringChannelCLM K) (stinespringListCLM Ks)
      (dissipator K).toContinuousLinearMap
      (Ks.map fun J ↦ (dissipator J).toContinuousLinearMap).sum hC₁ hC₂
      (fun h hh0 hh1 x ↦ by
        simpa only [stinespringChannelCLM_apply, LinearMap.coe_toContinuousLinearMap'] using
          h1 h hh0 hh1 x) h2
    exact ⟨C, hC, fun h hh0 hh1 ρ ↦ by simpa [stinespringListCLM] using hcomp h hh0 hh1 ρ⟩

/-- Second-order Taylor bound for `lindbladFlow G s K h` on `[0, 1]`. -/
private theorem lindbladFlow_taylor_bound (G : Matrix ι ι ℂ) {α : Type*} (s : Finset α)
    (K : α → Matrix ι ι ℂ) {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (ρ : Matrix ι ι ℂ) :
    let L := (lindbladian G s K).toContinuousLinearMap
    ‖lindbladFlow G s K h ρ - (ρ + (h : ℂ) • lindbladian G s K ρ)‖ ≤
      (‖L‖ ^ 2 * Real.exp ‖L‖) * h ^ 2 * ‖ρ‖ := by
  intro L
  have hrem := norm_exp_sub_sum_range_le ((h : ℂ) • L) (k := 2) (by decide)
  have hsum2 : ∑ n ∈ Finset.range 2, (n.factorial : ℂ)⁻¹ • ((h : ℂ) • L) ^ n =
      1 + (h : ℂ) • L := by
    simp [Finset.sum_range_succ]
  rw [hsum2] at hrem
  have hnorm_hL : ‖(h : ℂ) • L‖ = h * ‖L‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hh0]
  have hle_L : h * ‖L‖ ≤ ‖L‖ := mul_le_of_le_one_left (norm_nonneg L) hh1
  have hop : ‖NormedSpace.exp ((h : ℂ) • L) - (1 + (h : ℂ) • L)‖ ≤
      (‖L‖ ^ 2 * Real.exp ‖L‖) * h ^ 2 := by
    calc ‖NormedSpace.exp ((h : ℂ) • L) - (1 + (h : ℂ) • L)‖
        ≤ ‖(h : ℂ) • L‖ ^ 2 * Real.exp ‖(h : ℂ) • L‖ := hrem
      _ ≤ (h * ‖L‖) ^ 2 * Real.exp ‖L‖ := by
          rw [hnorm_hL]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle_L) (sq_nonneg _)
      _ = (‖L‖ ^ 2 * Real.exp ‖L‖) * h ^ 2 := by ring
  have happ : lindbladFlow G s K h ρ - (ρ + (h : ℂ) • lindbladian G s K ρ) =
      (NormedSpace.exp ((h : ℂ) • L) - (1 + (h : ℂ) • L)) ρ := by
    rw [lindbladFlow_eq_exp]
    rfl
  rw [happ]
  exact ((NormedSpace.exp ((h : ℂ) • L) - (1 + (h : ℂ) • L)).le_opNorm ρ).trans
    (mul_le_mul_of_nonneg_right hop (norm_nonneg ρ))

/-- Telescoping bound between iterated continuous linear maps `E` and `S` where `S` is trace-norm
contractive. -/
private theorem traceNorm_iterate_sub_le (E S : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ)
    (hS : ∀ Δ : Matrix ι ι ℂ, (S Δ).traceNorm ≤ Δ.traceNorm)
    (N : ℕ) (ρ : Matrix ι ι ℂ) :
    (E^[N] ρ - S^[N] ρ).traceNorm ≤
      ∑ k ∈ Finset.range N, (E (E^[k] ρ) - S (E^[k] ρ)).traceNorm := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hsplit : E^[n + 1] ρ - S^[n + 1] ρ =
        S (E^[n] ρ - S^[n] ρ) + (E (E^[n] ρ) - S (E^[n] ρ)) := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_sub]
      abel
    rw [hsplit, Finset.sum_range_succ]
    have htri := Matrix.traceNorm_add_le
      (S (E^[n] ρ - S^[n] ρ)) (E (E^[n] ρ) - S (E^[n] ρ))
    have hcontr := hS (E^[n] ρ - S^[n] ρ)
    linarith

/-- General Lie–Trotter convergence from a trace-norm contractive second-order step `step h`. -/
private theorem trotter_tendsto_of_step_bound (G : Matrix ι ι ℂ) {α : Type*} (s : Finset α)
    (K : α → Matrix ι ι ℂ) (step : ℝ → Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ)
    (hcontr : ∀ h : ℝ, 0 ≤ h → ∀ X : Matrix ι ι ℂ, (step h X).traceNorm ≤ X.traceNorm)
    {C : ℝ} (hC : 0 ≤ C)
    (hdiff : ∀ h : ℝ, 0 ≤ h → h ≤ 1 → ∀ ρ : Matrix ι ι ℂ,
      ‖lindbladFlow G s K h ρ - step h ρ‖ ≤ C * h ^ 2 * ‖ρ‖)
    {t : ℝ} (ht : 0 ≤ t) (Δ : Matrix ι ι ℂ) :
    Filter.Tendsto (fun N : ℕ ↦ (⇑(step (t / (N + 1 : ℝ))))^[N + 1] Δ)
      Filter.atTop (nhds (lindbladFlow G s K t Δ)) := by
  let L : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ := (lindbladian G s K).toContinuousLinearMap
  let B : ℝ := 1 + (t * ‖L‖) * Real.exp (t * ‖L‖)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := (Fintype.card ι : ℝ) * C * t ^ 2 * B * ‖Δ‖
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max t (M / ε))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  have ht_le : t ≤ (N + 1 : ℝ) := by
    have h1 : t ≤ max t (M / ε) := le_max_left _ _
    have h2 : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith only [h1, h2, hN₀]
  let h : ℝ := t / (N + 1 : ℝ)
  have hh0 : 0 ≤ h := div_nonneg ht hN_pos.le
  have hh1 : h ≤ 1 := (div_le_one hN_pos).mpr ht_le
  have hEN : (⇑(lindbladFlow G s K h))^[N + 1] Δ = lindbladFlow G s K t Δ := by
    rw [lindbladFlow_iterate]
    congr 2
    simp only [h]
    push_cast
    exact mul_div_cancel₀ t hN_pos.ne'
  have htel := traceNorm_iterate_sub_le (lindbladFlow G s K h) (step h) (hcontr h hh0) (N + 1) Δ
  have hterm : ∀ k ∈ Finset.range (N + 1),
      (lindbladFlow G s K h ((⇑(lindbladFlow G s K h))^[k] Δ) -
        step h ((⇑(lindbladFlow G s K h))^[k] Δ)).traceNorm ≤
        (Fintype.card ι : ℝ) * C * h ^ 2 * B * ‖Δ‖ := by
    intro k hk
    have hk_lt : k < N + 1 := Finset.mem_range.mp hk
    have hkh_le : (k : ℝ) * h ≤ t := by
      have hk_le : (k : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast hk_lt.le
      calc (k : ℝ) * h ≤ (N + 1 : ℝ) * (t / (N + 1 : ℝ)) :=
            mul_le_mul_of_nonneg_right hk_le hh0
        _ = t := mul_div_cancel₀ t hN_pos.ne'
    have hEk_norm : ‖(⇑(lindbladFlow G s K h))^[k] Δ‖ ≤ B * ‖Δ‖ := by
      rw [lindbladFlow_iterate]
      have hflow : ‖lindbladFlow G s K ((k : ℝ) * h)‖ ≤ B := by
        rw [lindbladFlow_eq_exp]
        have hrem := norm_exp_sub_sum_range_le (((k : ℝ) * h : ℂ) • L) (k := 1) le_rfl
        simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
          one_smul] at hrem
        have hsm : ‖(((k : ℝ) * h : ℂ) • L)‖ = (k : ℝ) * h * ‖L‖ := by
          rw [norm_smul, ← Complex.ofReal_mul, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hh0)]
        rw [hsm] at hrem
        have h1 : ‖(1 : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ)‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x ↦ by simp)
        have htri := norm_add_le (NormedSpace.exp (((k : ℝ) * h : ℂ) • L) - 1) 1
        rw [sub_add_cancel] at htri
        have hmul_le : (k : ℝ) * h * ‖L‖ ≤ t * ‖L‖ :=
          mul_le_mul_of_nonneg_right hkh_le (norm_nonneg L)
        have hprod_le : ((k : ℝ) * h * ‖L‖) * Real.exp ((k : ℝ) * h * ‖L‖) ≤
            (t * ‖L‖) * Real.exp (t * ‖L‖) :=
          mul_le_mul hmul_le (Real.exp_le_exp.mpr hmul_le) (Real.exp_pos _).le
            (mul_nonneg ht (norm_nonneg L))
        have hB : ‖NormedSpace.exp (((k : ℝ) * h : ℂ) • L)‖ ≤
            1 + (t * ‖L‖) * Real.exp (t * ‖L‖) := by
          linarith only [htri, hrem, h1, hprod_le]
        simpa [L, B] using hB
      exact ((lindbladFlow G s K ((k : ℝ) * h)).le_opNorm Δ).trans
        (mul_le_mul_of_nonneg_right hflow (norm_nonneg Δ))
    calc (lindbladFlow G s K h ((⇑(lindbladFlow G s K h))^[k] Δ) -
            step h ((⇑(lindbladFlow G s K h))^[k] Δ)).traceNorm
        ≤ (Fintype.card ι : ℝ) *
            ‖lindbladFlow G s K h ((⇑(lindbladFlow G s K h))^[k] Δ) -
              step h ((⇑(lindbladFlow G s K h))^[k] Δ)‖ :=
          traceNorm_le_card_mul_l2OpNorm _
      _ ≤ (Fintype.card ι : ℝ) * (C * h ^ 2 * ‖(⇑(lindbladFlow G s K h))^[k] Δ‖) :=
          mul_le_mul_of_nonneg_left (hdiff h hh0 hh1 _) (Nat.cast_nonneg _)
      _ ≤ (Fintype.card ι : ℝ) * (C * h ^ 2 * (B * ‖Δ‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hEk_norm (mul_nonneg hC (sq_nonneg h)))
            (Nat.cast_nonneg _)
      _ = (Fintype.card ι : ℝ) * C * h ^ 2 * B * ‖Δ‖ := by ring
  have hsum_le : (∑ k ∈ Finset.range (N + 1),
      (lindbladFlow G s K h ((⇑(lindbladFlow G s K h))^[k] Δ) -
        step h ((⇑(lindbladFlow G s K h))^[k] Δ)).traceNorm) ≤ M / (N + 1 : ℝ) := by
    calc ∑ k ∈ Finset.range (N + 1),
            (lindbladFlow G s K h ((⇑(lindbladFlow G s K h))^[k] Δ) -
              step h ((⇑(lindbladFlow G s K h))^[k] Δ)).traceNorm
        ≤ ∑ _k ∈ Finset.range (N + 1),
            ((Fintype.card ι : ℝ) * C * h ^ 2 * B * ‖Δ‖) :=
          Finset.sum_le_sum hterm
      _ = (N + 1 : ℝ) * ((Fintype.card ι : ℝ) * C * (t / (N + 1 : ℝ)) ^ 2 * B * ‖Δ‖) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          rfl
      _ = M / (N + 1 : ℝ) := by
          simp only [M]
          field_simp [hN_pos.ne']
  have hdist : dist ((⇑(step h))^[N + 1] Δ) (lindbladFlow G s K t Δ) ≤ M / (N + 1 : ℝ) := by
    rw [dist_eq_norm, ← norm_neg, neg_sub]
    calc ‖lindbladFlow G s K t Δ - (⇑(step h))^[N + 1] Δ‖
        ≤ (lindbladFlow G s K t Δ - (⇑(step h))^[N + 1] Δ).traceNorm := l2OpNorm_le_traceNorm _
      _ = ((⇑(lindbladFlow G s K h))^[N + 1] Δ - (⇑(step h))^[N + 1] Δ).traceNorm := by rw [hEN]
      _ ≤ M / (N + 1 : ℝ) := htel.trans hsum_le
  have hlt : M / (N + 1 : ℝ) < ε := by
    have hM_lt : M / ε < (N + 1 : ℝ) := by
      have h1 : M / ε ≤ max t (M / ε) := le_max_right _ _
      have h2 : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith only [h1, h2, hN₀]
    rw [div_lt_iff₀ hN_pos]
    have hmul := (div_lt_iff₀ hε).mp hM_lt
    linarith only [hmul]
  exact hdist.trans_lt hlt

/-- Core Lie–Trotter approximation theorem: for any Hermitian `G`, jump family `(s, K)`, and
`t ≥ 0`, there is a sequence of iterated unitary/Stinespring channels `Φ_N` that preserve
`PosSemidef`, contract `traceNorm`, and converge pointwise to `lindbladFlow G s K t`. -/
private theorem exists_trotter_tendsto {G : Matrix ι ι ℂ} {α : Type*} (s : Finset α)
    (K : α → Matrix ι ι ℂ) (hG : G.IsHermitian) {t : ℝ} (ht : 0 ≤ t) :
    ∃ Φ : ℕ → Matrix ι ι ℂ → Matrix ι ι ℂ,
      (∀ N ρ, ρ.PosSemidef → (Φ N ρ).PosSemidef) ∧
      (∀ N Δ, (Φ N Δ).traceNorm ≤ Δ.traceNorm) ∧
      ∀ Δ, Filter.Tendsto (fun N ↦ Φ N Δ) Filter.atTop (nhds (lindbladFlow G s K t Δ)) := by
  let Ks : List (Matrix ι ι ℂ) := s.toList.map K
  let step : ℝ → Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ := fun h ↦
    (unitaryStepCLM G h).comp (stinespringListCLM Ks h)
  have hsum_list : (Ks.map fun J ↦ (dissipator J).toContinuousLinearMap).sum =
      (∑ j ∈ s, dissipator (K j)).toContinuousLinearMap := by
    ext ρ i j
    have hmap : Ks.map (fun J ↦ (dissipator J).toContinuousLinearMap) =
        s.toList.map (fun a ↦ (dissipator (K a)).toContinuousLinearMap) := by
      simp [Ks, List.map_map, Function.comp_def]
    rw [hmap]
    have hfold : ∀ (l : List α),
        (l.map fun a ↦ (dissipator (K a)).toContinuousLinearMap).sum ρ =
          (l.map fun a ↦ dissipator (K a) ρ).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a l ihl => simp [ihl]
    have hl : ((s.toList.map fun a ↦ (dissipator (K a)).toContinuousLinearMap).sum ρ) i j =
        ((s.toList.map fun a ↦ dissipator (K a) ρ).sum) i j := by
      rw [hfold]
    rw [hl]
    have hfin : (s.toList.map fun a ↦ dissipator (K a) ρ).sum =
        ∑ a ∈ s, dissipator (K a) ρ := by
      rw [← Finset.sum_map_toList]
    rw [hfin]
    simp
  have hL_eq : (coherentLindbladian G).toContinuousLinearMap +
      (Ks.map fun J ↦ (dissipator J).toContinuousLinearMap).sum =
      (lindbladian G s K).toContinuousLinearMap := by
    rw [hsum_list]
    ext ρ i j
    simp [lindbladian_apply]
  obtain ⟨C₁, hC₁, h1⟩ := exists_unitaryStepCLM_taylor_bound hG
  obtain ⟨C₂, hC₂, h2⟩ := exists_stinespringListCLM_taylor_bound Ks
  obtain ⟨C_S, hC_S, hstep_taylor⟩ := comp_taylor_bound (unitaryStepCLM G)
    (stinespringListCLM Ks) (coherentLindbladian G).toContinuousLinearMap
    (Ks.map fun J ↦ (dissipator J).toContinuousLinearMap).sum hC₁ hC₂ h1 h2
  let L : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ := (lindbladian G s K).toContinuousLinearMap
  let C_E : ℝ := ‖L‖ ^ 2 * Real.exp ‖L‖
  let C : ℝ := C_E + C_S
  have hC : 0 ≤ C := add_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hC_S
  have hdiff_step : ∀ h : ℝ, 0 ≤ h → h ≤ 1 → ∀ ρ : Matrix ι ι ℂ,
      ‖lindbladFlow G s K h ρ - step h ρ‖ ≤ C * h ^ 2 * ‖ρ‖ := by
    intro h hh0 hh1 ρ
    have hE_rem := lindbladFlow_taylor_bound G s K hh0 hh1 ρ
    have hS_rem : ‖step h ρ - (ρ + (h : ℂ) • lindbladian G s K ρ)‖ ≤ C_S * h ^ 2 * ‖ρ‖ := by
      simpa [step, hL_eq] using hstep_taylor h hh0 hh1 ρ
    have hsub : lindbladFlow G s K h ρ - step h ρ =
        (lindbladFlow G s K h ρ - (ρ + (h : ℂ) • lindbladian G s K ρ)) -
          (step h ρ - (ρ + (h : ℂ) • lindbladian G s K ρ)) := by abel
    rw [hsub]
    calc ‖(lindbladFlow G s K h ρ - (ρ + (h : ℂ) • lindbladian G s K ρ)) -
            (step h ρ - (ρ + (h : ℂ) • lindbladian G s K ρ))‖
        ≤ ‖lindbladFlow G s K h ρ - (ρ + (h : ℂ) • lindbladian G s K ρ)‖ +
            ‖step h ρ - (ρ + (h : ℂ) • lindbladian G s K ρ)‖ := norm_sub_le _ _
      _ ≤ C_E * h ^ 2 * ‖ρ‖ + C_S * h ^ 2 * ‖ρ‖ := add_le_add hE_rem hS_rem
      _ = C * h ^ 2 * ‖ρ‖ := by simp [C]; ring
  have hcontr : ∀ h : ℝ, 0 ≤ h → ∀ X : Matrix ι ι ℂ, (step h X).traceNorm ≤ X.traceNorm :=
    fun h _ X ↦ (traceNorm_unitaryStepCLM_le hG h _).trans (traceNorm_stinespringListCLM_le Ks h X)
  let Φ : ℕ → Matrix ι ι ℂ → Matrix ι ι ℂ := fun N ↦ (⇑(step (t / (N + 1 : ℝ))))^[N + 1]
  refine ⟨Φ, ?_, ?_, fun Δ ↦ trotter_tendsto_of_step_bound G s K step hcontr hC hdiff_step ht Δ⟩
  · intro N ρ hρ
    have hiter : ∀ k : ℕ, ((⇑(step (t / (N + 1 : ℝ))))^[k] ρ).PosSemidef := by
      intro k
      induction k with
      | zero => simpa using hρ
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact posSemidef_unitaryStepCLM G _ (posSemidef_stinespringListCLM Ks _ ih)
    exact hiter (N + 1)
  · intro N Δ
    have hiter : ∀ k : ℕ, ((⇑(step (t / (N + 1 : ℝ))))^[k] Δ).traceNorm ≤ Δ.traceNorm := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact (hcontr _ (by positivity) _).trans ih
    exact hiter (N + 1)

/-- **GKSL positivity preservation**: for Hermitian `G`, any jump family `(s, K)`, and `t ≥ 0`,
continuous-time Lindblad evolution `e^{t ℒ}` maps positive semidefinite matrices to positive
semidefinite matrices. -/
theorem posSemidef_lindbladFlow {G ρ : Matrix ι ι ℂ} {α : Type*} (s : Finset α)
    (K : α → Matrix ι ι ℂ) (hG : G.IsHermitian) {t : ℝ} (ht : 0 ≤ t) (hρ : ρ.PosSemidef) :
    (lindbladFlow G s K t ρ).PosSemidef := by
  obtain ⟨Φ, hpsd, _, htend⟩ := exists_trotter_tendsto s K hG ht
  have hL_herm : (lindbladFlow G s K t ρ).IsHermitian :=
    isHermitian_lindbladFlow s K hG hρ.isHermitian t
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hL_herm, fun x ↦ ?_⟩
  have hcont : Continuous (fun M : Matrix ι ι ℂ ↦ star x ⬝ᵥ M *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  have hlim : Filter.Tendsto (fun N ↦ star x ⬝ᵥ Φ N ρ *ᵥ x) Filter.atTop
      (nhds (star x ⬝ᵥ lindbladFlow G s K t ρ *ᵥ x)) :=
    (hcont.tendsto _).comp (htend ρ)
  have hre : Filter.Tendsto (fun N ↦ (star x ⬝ᵥ Φ N ρ *ᵥ x).re) Filter.atTop
      (nhds (star x ⬝ᵥ lindbladFlow G s K t ρ *ᵥ x).re) :=
    (Complex.continuous_re.tendsto _).comp hlim
  have him : Filter.Tendsto (fun N ↦ (star x ⬝ᵥ Φ N ρ *ᵥ x).im) Filter.atTop
      (nhds (star x ⬝ᵥ lindbladFlow G s K t ρ *ᵥ x).im) :=
    (Complex.continuous_im.tendsto _).comp hlim
  have hnn : ∀ N, 0 ≤ (star x ⬝ᵥ Φ N ρ *ᵥ x).re := fun N ↦
    (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hpsd N ρ hρ)).2 x)).1
  have him0 : ∀ N, (star x ⬝ᵥ Φ N ρ *ᵥ x).im = 0 := fun N ↦
    (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hpsd N ρ hρ)).2 x)).2.symm
  rw [Complex.nonneg_iff]
  refine ⟨ge_of_tendsto hre (Filter.Eventually.of_forall hnn), ?_⟩
  have him_eq : (star x ⬝ᵥ lindbladFlow G s K t ρ *ᵥ x).im = 0 :=
    tendsto_nhds_unique him (by simp [him0])
  exact him_eq.symm

/-- **GKSL density-matrix preservation**: for Hermitian `G` and `t ≥ 0`, `e^{t ℒ}` maps density
matrices to density matrices. -/
theorem isDensityMatrix_lindbladFlow {G ρ : Matrix ι ι ℂ} {α : Type*} (s : Finset α)
    (K : α → Matrix ι ι ℂ) (hG : G.IsHermitian) {t : ℝ} (ht : 0 ≤ t)
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Cslib.Quantum.IsDensityMatrix (lindbladFlow G s K t ρ) where
  posSemidef := posSemidef_lindbladFlow s K hG ht hρ.posSemidef
  trace_eq_one := by rw [trace_lindbladFlow, hρ.trace_eq_one]

/-- **GKSL trace-norm contractivity** (`main.tex:296`): for Hermitian `G`, any jump family
`(s, K)`, `t ≥ 0`, and any matrix `Δ`, `‖e^{t ℒ}(Δ)‖₁ ≤ ‖Δ‖₁`. -/
theorem traceNorm_lindbladFlow_le {G : Matrix ι ι ℂ} {α : Type*} (s : Finset α)
    (K : α → Matrix ι ι ℂ) (hG : G.IsHermitian) {t : ℝ} (ht : 0 ≤ t) (Δ : Matrix ι ι ℂ) :
    (lindbladFlow G s K t Δ).traceNorm ≤ Δ.traceNorm := by
  obtain ⟨Φ, _, htr, htend⟩ := exists_trotter_tendsto s K hG ht
  have hlim : Filter.Tendsto (fun N ↦ (Φ N Δ).traceNorm) Filter.atTop
      (nhds (lindbladFlow G s K t Δ).traceNorm) :=
    (continuous_traceNorm.tendsto _).comp (htend Δ)
  exact le_of_tendsto hlim (Filter.Eventually.of_forall fun N ↦ htr N Δ)

/-- **GKSL trace-distance contractivity**: for Hermitian `G` and `t ≥ 0`, `e^{t ℒ}` contracts
trace distance between any two matrices `ρ, σ`. -/
theorem traceDistance_lindbladFlow_le {G : Matrix ι ι ℂ} {α : Type*} (s : Finset α)
    (K : α → Matrix ι ι ℂ) (hG : G.IsHermitian) {t : ℝ} (ht : 0 ≤ t) (ρ σ : Matrix ι ι ℂ) :
    Cslib.Quantum.traceDistance (lindbladFlow G s K t ρ) (lindbladFlow G s K t σ) ≤
      Cslib.Quantum.traceDistance ρ σ := by
  unfold Cslib.Quantum.traceDistance
  rw [← map_sub]
  exact div_le_div_of_nonneg_right (traceNorm_lindbladFlow_le s K hG ht (ρ - σ)) (by norm_num)

/-- Monotonicity of distance to a fixed point `σ` along Lindblad evolution:
if `ℒ(σ) = 0` and `t₁ ≤ t₂`, then `‖e^{t₂ ℒ}(ρ) - σ‖₁ ≤ ‖e^{t₁ ℒ}(ρ) - σ‖₁`. -/
theorem traceNorm_lindbladFlow_sub_fixedPoint_antitone {G σ : Matrix ι ι ℂ} {α : Type*}
    (s : Finset α) (K : α → Matrix ι ι ℂ) (hG : G.IsHermitian)
    (hσ : lindbladian G s K σ = 0) {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) (ρ : Matrix ι ι ℂ) :
    (lindbladFlow G s K t₂ ρ - σ).traceNorm ≤ (lindbladFlow G s K t₁ ρ - σ).traceNorm := by
  have ht : 0 ≤ t₂ - t₁ := sub_nonneg.mpr hle
  have hσ_fix : lindbladFlow G s K (t₂ - t₁) σ = σ :=
    lindbladFlow_eq_self_of_lindbladian_eq_zero G s K hσ (t₂ - t₁)
  have hrew : lindbladFlow G s K t₂ ρ - σ =
      lindbladFlow G s K (t₂ - t₁) (lindbladFlow G s K t₁ ρ - σ) := by
    rw [map_sub, hσ_fix, ← lindbladFlow_add_apply, sub_add_cancel]
  rw [hrew]
  exact traceNorm_lindbladFlow_le s K hG ht _

end CPTPAndContractivity

/-! ### Single-step and accumulated simulation error bounds (§2.2, Eqs. `(6)`–`(8)`) -/

section SimulationErrors

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **First-order single-step simulation error** (`main.tex:294`): for any single jump operator
`K` (and `G = 0`), there exists a constant `C ≥ 0` depending only on `K` such that for every time
step `Δt ≥ 0` and every density matrix `ρ`,
`‖e^{ℒ Δt}(ρ) - Φ(ρ)‖₁ ≤ C (Δt)²`. -/
theorem exists_stinespringChannel_single_step_error (K : Matrix ι ι ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ dt : ℝ, 0 ≤ dt → ∀ ρ : Matrix ι ι ℂ,
      Cslib.Quantum.IsDensityMatrix ρ →
      (lindbladFlow 0 {()} (fun _ : Unit ↦ K) dt ρ - stinespringChannel K dt ρ).traceNorm ≤
        C * dt ^ 2 := by
  obtain ⟨C_S, hC_S, hS⟩ := exists_stinespringChannel_taylor_bound K
  let L : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ :=
    (lindbladian 0 {()} (fun _ : Unit ↦ K)).toContinuousLinearMap
  let C_E : ℝ := ‖L‖ ^ 2 * Real.exp ‖L‖
  let C : ℝ := max ((Fintype.card ι : ℝ) * (C_E + C_S)) 2
  refine ⟨C, by positivity, fun dt hdt ρ hρ ↦ ?_⟩
  by_cases hdt1 : dt ≤ 1
  · have hL_eq : lindbladian 0 {()} (fun _ : Unit ↦ K) ρ = dissipator K ρ := by
      simp [lindbladian_apply, coherentLindbladian_apply]
    have hE_rem : ‖lindbladFlow 0 {()} (fun _ : Unit ↦ K) dt ρ -
        (ρ + (dt : ℂ) • dissipator K ρ)‖ ≤ C_E * dt ^ 2 * ‖ρ‖ := by
      simpa [hL_eq, C_E, L] using lindbladFlow_taylor_bound 0 {()} (fun _ : Unit ↦ K) hdt hdt1 ρ
    have hS_rem := hS dt hdt hdt1 ρ
    have hρ_le : ‖ρ‖ ≤ 1 := l2OpNorm_le_one_of_isDensityMatrix hρ
    have hsub : lindbladFlow 0 {()} (fun _ : Unit ↦ K) dt ρ - stinespringChannel K dt ρ =
        (lindbladFlow 0 {()} (fun _ : Unit ↦ K) dt ρ - (ρ + (dt : ℂ) • dissipator K ρ)) -
          (stinespringChannel K dt ρ - (ρ + (dt : ℂ) • dissipator K ρ)) := by abel
    calc (lindbladFlow 0 {()} (fun _ : Unit ↦ K) dt ρ - stinespringChannel K dt ρ).traceNorm
        ≤ (Fintype.card ι : ℝ) *
            ‖lindbladFlow 0 {()} (fun _ : Unit ↦ K) dt ρ - stinespringChannel K dt ρ‖ :=
          traceNorm_le_card_mul_l2OpNorm _
      _ ≤ (Fintype.card ι : ℝ) * ((C_E + C_S) * dt ^ 2 * ‖ρ‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rw [hsub]
          have htri := norm_sub_le
            (lindbladFlow 0 {()} (fun _ : Unit ↦ K) dt ρ - (ρ + (dt : ℂ) • dissipator K ρ))
            (stinespringChannel K dt ρ - (ρ + (dt : ℂ) • dissipator K ρ))
          linarith
      _ ≤ (Fintype.card ι : ℝ) * ((C_E + C_S) * dt ^ 2 * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hρ_le (by positivity)) (Nat.cast_nonneg _)
      _ = ((Fintype.card ι : ℝ) * (C_E + C_S)) * dt ^ 2 := by ring
      _ ≤ C * dt ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg dt)
  · have hdt_gt : 1 < dt := lt_of_not_ge hdt1
    have hdt2 : 1 ≤ dt ^ 2 := by nlinarith
    have h1 := traceNorm_lindbladFlow_le (G := (0 : Matrix ι ι ℂ)) {()} (fun _ : Unit ↦ K)
      Matrix.isHermitian_zero hdt ρ
    have h2 := traceNorm_stinespringChannel_le K dt ρ
    have hρ1 : ρ.traceNorm = 1 := traceNorm_eq_one_of_isDensityMatrix hρ
    have htri : (lindbladFlow 0 {()} (fun _ : Unit ↦ K) dt ρ -
        stinespringChannel K dt ρ).traceNorm ≤
        (lindbladFlow 0 {()} (fun _ : Unit ↦ K) dt ρ).traceNorm +
          (stinespringChannel K dt ρ).traceNorm := by
      have h := Matrix.traceNorm_add_le
        (lindbladFlow 0 {()} (fun _ : Unit ↦ K) dt ρ) (-(stinespringChannel K dt ρ))
      simpa [sub_eq_add_neg, Matrix.traceNorm_neg] using h
    calc (lindbladFlow 0 {()} (fun _ : Unit ↦ K) dt ρ - stinespringChannel K dt ρ).traceNorm
        ≤ 2 := by linarith
      _ ≤ 2 * dt ^ 2 := by linarith
      _ ≤ C * dt ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg dt)

/-- **General accumulated simulation error for Stinespring channels** (`main.tex:298, 307`):
if a multi-ancilla Stinespring channel `Φ(ρ) = Tr_a[U_D (|a₀⟩⟨a₀| ⊗ ρ) U_D†]` achieves single-step
trace-norm error at most `ε` against `e^{ℒ Δt}` on all density matrices, then over `r` iterations
(`T = r Δt`), `‖e^{ℒ T}(ρ) - Φ^r(ρ)‖₁ ≤ r * ε`. -/
theorem generalStinespringChannel_iter_error {α β : Type*} [Fintype α] [DecidableEq α]
    {G : Matrix ι ι ℂ} (s : Finset β) (K : β → Matrix ι ι ℂ) (hG : G.IsHermitian)
    {U : Matrix (α × ι) (α × ι) ℂ} (hU : U ∈ Matrix.unitaryGroup (α × ι) ℂ) (a₀ : α)
    {dt ε : ℝ} (hdt : 0 ≤ dt)
    (hstep : ∀ ρ : Matrix ι ι ℂ, Cslib.Quantum.IsDensityMatrix ρ →
      (lindbladFlow G s K dt ρ - generalStinespringChannel U a₀ ρ).traceNorm ≤ ε)
    (r : ℕ) {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    (lindbladFlow G s K ((r : ℝ) * dt) ρ - (generalStinespringChannel U a₀)^[r] ρ).traceNorm ≤
      (r : ℝ) * ε := by
  induction r with
  | zero => simp
  | succ n ih =>
    have hiter_dm : Cslib.Quantum.IsDensityMatrix
        (lindbladFlow G s K ((n : ℝ) * dt) ρ) :=
      isDensityMatrix_lindbladFlow s K hG (mul_nonneg (Nat.cast_nonneg n) hdt) hρ
    have hrew : lindbladFlow G s K (((n + 1 : ℕ) : ℝ) * dt) ρ -
          (generalStinespringChannel U a₀)^[n + 1] ρ =
        (lindbladFlow G s K dt (lindbladFlow G s K ((n : ℝ) * dt) ρ) -
          generalStinespringChannel U a₀ (lindbladFlow G s K ((n : ℝ) * dt) ρ)) +
        generalStinespringChannel U a₀
          (lindbladFlow G s K ((n : ℝ) * dt) ρ -
            (generalStinespringChannel U a₀)^[n] ρ) := by
      rw [Function.iterate_succ_apply', generalStinespringChannel_sub,
        show (((n + 1 : ℕ) : ℝ) * dt) = dt + (n : ℝ) * dt by push_cast; ring,
        lindbladFlow_add_apply]
      abel
    rw [hrew]
    have htri := Matrix.traceNorm_add_le
      (lindbladFlow G s K dt (lindbladFlow G s K ((n : ℝ) * dt) ρ) -
        generalStinespringChannel U a₀ (lindbladFlow G s K ((n : ℝ) * dt) ρ))
      (generalStinespringChannel U a₀
        (lindbladFlow G s K ((n : ℝ) * dt) ρ -
          (generalStinespringChannel U a₀)^[n] ρ))
    have hcontr := traceNorm_generalStinespringChannel_le hU a₀
      (lindbladFlow G s K ((n : ℝ) * dt) ρ - (generalStinespringChannel U a₀)^[n] ρ)
    have h1 := hstep _ hiter_dm
    push_cast
    linarith

/-- **Accumulated first-order simulation error** (`main.tex:298`): over total evolution time
`T = r Δt`, `‖e^{ℒ T}(ρ) - Φ^r(ρ)‖₁ ≤ C r (Δt)² = C T Δt`. -/
theorem stinespringChannel_iter_error (K : Matrix ι ι ℂ) {C dt : ℝ} (hdt : 0 ≤ dt)
    (hstep : ∀ ρ : Matrix ι ι ℂ, Cslib.Quantum.IsDensityMatrix ρ →
      (lindbladFlow 0 {()} (fun _ : Unit ↦ K) dt ρ - stinespringChannel K dt ρ).traceNorm ≤
        C * dt ^ 2)
    (r : ℕ) {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    (lindbladFlow 0 {()} (fun _ : Unit ↦ K) ((r : ℝ) * dt) ρ -
      (stinespringChannel K dt)^[r] ρ).traceNorm ≤ C * ((r : ℝ) * dt) * dt := by
  have hfun : stinespringChannel K dt = generalStinespringChannel (stinespringUnitary K dt) 0 :=
    funext (stinespringChannel_eq_general K dt)
  rw [hfun]
  have h := generalStinespringChannel_iter_error (G := (0 : Matrix ι ι ℂ)) {()}
    (fun _ : Unit ↦ K) Matrix.isHermitian_zero (stinespringUnitary_mem_unitaryGroup K dt) 0 hdt
    (fun ρ hρ ↦ by simpa [hfun] using hstep ρ hρ) r hρ
  calc (lindbladFlow 0 {()} (fun _ : Unit ↦ K) ((r : ℝ) * dt) ρ -
          (generalStinespringChannel (stinespringUnitary K dt) 0)^[r] ρ).traceNorm
      ≤ (r : ℝ) * (C * dt ^ 2) := h
    _ = C * ((r : ℝ) * dt) * dt := by ring

/-- **Unconditional first-order Stinespring simulation theorem** (`main.tex:294–298`): there exists
`C ≥ 0` depending only on `K` such that for all `Δt ≥ 0`, `r : ℕ`, and density matrices `ρ`,
with `T = r Δt`, `‖e^{ℒ T}(ρ) - Φ^r(ρ)‖₁ ≤ C T Δt`. -/
theorem exists_stinespringChannel_iter_error (K : Matrix ι ι ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (dt : ℝ) (_hdt : 0 ≤ dt) (r : ℕ) (ρ : Matrix ι ι ℂ),
      Cslib.Quantum.IsDensityMatrix ρ →
      (lindbladFlow 0 {()} (fun _ : Unit ↦ K) ((r : ℝ) * dt) ρ -
        (stinespringChannel K dt)^[r] ρ).traceNorm ≤ C * ((r : ℝ) * dt) * dt := by
  obtain ⟨C, hC, hstep⟩ := exists_stinespringChannel_single_step_error K
  exact ⟨C, hC, fun dt hdt r ρ hρ ↦
    stinespringChannel_iter_error K hdt (hstep dt hdt) r hρ⟩

/-- **High-order Stinespring accumulated simulation error** (`eqn:stinespring_highorder`,
`main.tex:306–308`): for any order `p : ℕ` Stinespring channel with single-step error
`C_p (Δt)^{p+1}`, the accumulated error over `T = r Δt` is at most `C_p T (Δt)^p`. -/
theorem highOrder_stinespring_iter_error {α β : Type*} [Fintype α] [DecidableEq α]
    {G : Matrix ι ι ℂ} (s : Finset β) (K : β → Matrix ι ι ℂ) (hG : G.IsHermitian)
    {U : Matrix (α × ι) (α × ι) ℂ} (hU : U ∈ Matrix.unitaryGroup (α × ι) ℂ) (a₀ : α)
    (p : ℕ) {Cp dt : ℝ} (hdt : 0 ≤ dt)
    (hstep : ∀ ρ : Matrix ι ι ℂ, Cslib.Quantum.IsDensityMatrix ρ →
      (lindbladFlow G s K dt ρ - generalStinespringChannel U a₀ ρ).traceNorm ≤
        Cp * dt ^ (p + 1))
    (r : ℕ) {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    (lindbladFlow G s K ((r : ℝ) * dt) ρ - (generalStinespringChannel U a₀)^[r] ρ).traceNorm ≤
      Cp * ((r : ℝ) * dt) * dt ^ p := by
  have h := generalStinespringChannel_iter_error s K hG hU a₀ hdt hstep r hρ
  calc (lindbladFlow G s K ((r : ℝ) * dt) ρ -
          (generalStinespringChannel U a₀)^[r] ρ).traceNorm
      ≤ (r : ℝ) * (Cp * dt ^ (p + 1)) := h
    _ = Cp * ((r : ℝ) * dt) * dt ^ p := by rw [pow_succ]; ring

end SimulationErrors

end Papers.arxiv_2505_21308
