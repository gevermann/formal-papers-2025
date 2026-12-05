module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahsan Mehmood, Ioannis Krikidis, Ghassan M.
   Kraidy, "Asymmetric Modulation Design for Fluid-Antenna SWIPT Systems", arXiv:2509.07610
   (v1), https://arxiv.org/abs/2509.07610v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07610.MutualInfoBridge

import Papers.arxiv_2509_07610.SystemModel
import Mathlib.Analysis.Convex.Integral
import PaperLib.Analysis.Convex.IntervalJensen.Basic
import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp

/-!
# Bhattacharyya Upper Bound on Average DIMI & Proposition 1 Disproof

Formalizes the two-stage Jensen proof of Proposition 1 (`System_model.tex:92-101`,
`Appendix_A.tex:3-59`), moment-only integrability upgrades, and concrete disproofs of
Proposition 1's reversed lower-bound direction (see `README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2509_07610

open MeasureTheory Finset

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    rw [integral_add (hf j (Finset.mem_insert_self j s))
      (integrable_sum_finset μ s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### Log-Sum-Exp Convexity -/

/-- Convexity of $\eta \mapsto \log_2 \sum_{i=1}^M \exp(a_i + L(\eta)_i)$ on $\mathbb{C}$. -/
theorem convexOn_univ_logb_logSumExp_affine {M : ℕ} (hM : 0 < M) (a : Fin M → ℝ)
    (L : ℂ →ₗ[ℝ] (Fin M → ℝ)) :
    ConvexOn ℝ Set.univ
      (fun η : ℂ ↦ Real.logb 2 (∑ i : Fin M, Real.exp (a i + L η i))) := by
  have hs : (Finset.univ : Finset (Fin M)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM)
  have hbase := Finset.convexOn_univ_logSumExp hs
  have hlog2 : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_nonneg (by norm_num))
  refine ⟨convex_univ, fun η₁ _ η₂ _ t₁ t₂ ht₁ ht₂ ht12 ↦ ?_⟩
  have haff : (fun i : Fin M ↦ a i + L (t₁ • η₁ + t₂ • η₂) i) =
      t₁ • (fun i : Fin M ↦ a i + L η₁ i) + t₂ • (fun i : Fin M ↦ a i + L η₂ i) := by
    ext i; simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a i + (t₁ * L η₁ i + t₂ * L η₂ i)
        = (t₁ + t₂) * a i + (t₁ * L η₁ i + t₂ * L η₂ i) := by rw [ht12, one_mul]
      _ = t₁ * (a i + L η₁ i) + t₂ * (a i + L η₂ i) := by ring
  have hstep := hbase.2 (Set.mem_univ (fun i ↦ a i + L η₁ i))
    (Set.mem_univ (fun i ↦ a i + L η₂ i)) ht₁ ht₂ ht12
  rw [← haff] at hstep
  simp only [Real.logb, ← Finset.logSumExp_def, div_eq_inv_mul, smul_eq_mul]
  calc (Real.log 2)⁻¹ * Finset.univ.logSumExp (fun i ↦ a i + L (t₁ • η₁ + t₂ • η₂) i)
      ≤ (Real.log 2)⁻¹ * (t₁ * Finset.univ.logSumExp (fun i ↦ a i + L η₁ i) +
          t₂ * Finset.univ.logSumExp (fun i ↦ a i + L η₂ i)) :=
        mul_le_mul_of_nonneg_left hstep hlog2
    _ = t₁ * ((Real.log 2)⁻¹ * Finset.univ.logSumExp (fun i ↦ a i + L η₁ i)) +
          t₂ * ((Real.log 2)⁻¹ * Finset.univ.logSumExp (fun i ↦ a i + L η₂ i)) := by ring

/-- Convexity of $t \mapsto \log_2 \sum_{i=1}^M \exp(L(t)_i)$ on $\mathbb{R}$. -/
theorem convexOn_univ_logb_logSumExp_linear {M : ℕ} (hM : 0 < M)
    (L : ℝ →ₗ[ℝ] (Fin M → ℝ)) :
    ConvexOn ℝ Set.univ
      (fun t : ℝ ↦ Real.logb 2 (∑ i : Fin M, Real.exp (L t i))) := by
  have hs : (Finset.univ : Finset (Fin M)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM)
  have hbase := Finset.convexOn_univ_logSumExp hs
  have hlog2 : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_nonneg (by norm_num))
  refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
  have hlin : (fun i : Fin M ↦ L (a • t₁ + b • t₂) i) =
      a • (fun i : Fin M ↦ L t₁ i) + b • (fun i : Fin M ↦ L t₂ i) := by
    ext i; rw [L.map_add, L.map_smul, L.map_smul]
  have hstep := hbase.2 (Set.mem_univ (fun i ↦ L t₁ i)) (Set.mem_univ (fun i ↦ L t₂ i)) ha hb hab
  rw [← hlin] at hstep
  simp only [Real.logb, ← Finset.logSumExp_def, div_eq_inv_mul, smul_eq_mul]
  calc (Real.log 2)⁻¹ * Finset.univ.logSumExp (fun i ↦ L (a • t₁ + b • t₂) i)
      ≤ (Real.log 2)⁻¹ * (a * Finset.univ.logSumExp (fun i ↦ L t₁ i) +
          b * Finset.univ.logSumExp (fun i ↦ L t₂ i)) :=
        mul_le_mul_of_nonneg_left hstep hlog2
    _ = a * ((Real.log 2)⁻¹ * Finset.univ.logSumExp (fun i ↦ L t₁ i)) +
          b * ((Real.log 2)⁻¹ * Finset.univ.logSumExp (fun i ↦ L t₂ i)) := by ring

/-! ### Bhattacharyya / Cutoff-Rate Bounds & Two-Stage Jensen Proofs -/

/-- Instantaneous Bhattacharyya expression equals `closedFormRateBoundUnscaled` at `‖h‖ ^ 2`. -/
theorem bhattacharyyaInstantaneousUnscaled_eq_closedForm_at_sq {M : ℕ} (ρ N₀ : ℝ) (h : ℂ)
    (x : Fin M → ℂ) :
    bhattacharyyaInstantaneousUnscaled ρ N₀ h x =
      closedFormRateBoundUnscaled ρ N₀ (‖h‖ ^ 2) x := rfl

/-- Instantaneous Bhattacharyya expression (`2 * ρ * N₀` normalization) equals
`closedFormRateBound` at `‖h‖ ^ 2`. -/
theorem bhattacharyyaInstantaneous_eq_closedForm_at_sq {M : ℕ} (ρ N₀ : ℝ) (h : ℂ)
    (x : Fin M → ℂ) :
    bhattacharyyaInstantaneous ρ N₀ h x =
      closedFormRateBound ρ N₀ (‖h‖ ^ 2) x := rfl

/-- Unscaled closed-form rate bound vanishes on a degenerate constant constellation. -/
theorem closedFormRateBoundUnscaled_eq_zero_of_const {M : ℕ} (hM : 0 < M)
    (ρ N₀ avgChannelSq : ℝ) (x₀ : ℂ) :
    closedFormRateBoundUnscaled ρ N₀ avgChannelSq (fun _ : Fin M ↦ x₀) = 0 := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [closedFormRateBoundUnscaled_def]
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_div, neg_zero, Real.exp_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp; ring

/-- Closed-form rate bound (`Eq. (6)`) vanishes on a degenerate constant constellation. -/
theorem closedFormRateBound_eq_zero_of_const {M : ℕ} (hM : 0 < M)
    (ρ N₀ avgChannelSq : ℝ) (x₀ : ℂ) :
    closedFormRateBound ρ N₀ avgChannelSq (fun _ : Fin M ↦ x₀) = 0 := by
  rw [closedFormRateBound_def]
  exact closedFormRateBoundUnscaled_eq_zero_of_const hM ρ (ρ * N₀) avgChannelSq x₀

private lemma continuous_sum_exp_affine {M : ℕ} (a : Fin M → ℝ) (L : ℂ →ₗ[ℝ] (Fin M → ℝ)) :
    Continuous (fun η : ℂ ↦ ∑ i : Fin M, Real.exp (a i + L η i)) := by
  refine continuous_sum_finset Finset.univ _ fun i _ ↦
    Real.continuous_exp.comp (continuous_const.add ?_)
  have hlin : (fun η : ℂ ↦ L η i) =
      (ContinuousLinearMap.proj i).comp (L.toContinuousLinearMap) := rfl
  rw [hlin]; exact ContinuousLinearMap.continuous _

/-- **Stage 1 Jensen bound (`Appendix_A.tex:29-46`)**. -/
theorem dimiInstantaneousUnscaled_le_bhattacharyya {M : ℕ} (hM : 0 < M) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (N₀ : ℝ) (h : ℂ) (x : Fin M → ℂ) (μN : Measure ℂ) (hnoise : IsZeroMeanComplexNoise μN)
    (hint : ∀ k : Fin M, Integrable (fun η : ℂ ↦
      Real.logb 2 (∑ i : Fin M,
        Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * x k + η - (Real.sqrt ρ : ℂ) * h * x i‖ ^ 2 -
          ‖η‖ ^ 2) / (2 * N₀))))) μN) :
    dimiInstantaneousUnscaled ρ N₀ h x μN ≤ bhattacharyyaInstantaneousUnscaled ρ N₀ h x := by
  have : IsProbabilityMeasure μN := hnoise.isProb
  rw [dimiInstantaneousUnscaled_def, bhattacharyyaInstantaneousUnscaled_def]
  have hterm : ∀ k : Fin M,
      Real.logb 2 (∑ i : Fin M,
        Real.exp (-((ρ * ‖h‖ ^ 2 * ‖x k - x i‖ ^ 2) / (2 * N₀)))) ≤
      ∫ η : ℂ, Real.logb 2 (∑ i : Fin M,
        Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * x k + η - (Real.sqrt ρ : ℂ) * h * x i‖ ^ 2 -
          ‖η‖ ^ 2) / (2 * N₀)))) ∂μN := by
    intro k
    let a : Fin M → ℝ := fun i ↦ -((ρ * ‖h‖ ^ 2 * ‖x k - x i‖ ^ 2) / (2 * N₀))
    let L : ℂ →ₗ[ℝ] (Fin M → ℝ) :=
      { toFun := fun η i ↦ -(Real.sqrt ρ / N₀) * (η * star (h * (x k - x i))).re
        map_add' := fun η₁ η₂ ↦ by ext i; simp only [add_mul, Complex.add_re, Pi.add_apply]; ring
        map_smul' := fun c η ↦ by
          ext i
          simp only [Complex.real_smul, mul_assoc, Complex.re_ofReal_mul, RingHom.id_apply,
            Pi.smul_apply, smul_eq_mul]
          ring }
    let g : ℂ → ℝ := fun η ↦ Real.logb 2 (∑ i : Fin M, Real.exp (a i + L η i))
    have hgeq : g = fun η : ℂ ↦ Real.logb 2 (∑ i : Fin M,
        Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * x k + η - (Real.sqrt ρ : ℂ) * h * x i‖ ^ 2 -
          ‖η‖ ^ 2) / (2 * N₀)))) := by
      ext η
      refine congrArg (Real.logb 2) (Finset.sum_congr rfl fun i _ ↦ congrArg Real.exp ?_)
      rw [normSq_signal_add_noise_sub hρ h (x k) (x i) η]
      dsimp [a, L]; ring
    have hconv : ConvexOn ℝ Set.univ g := convexOn_univ_logb_logSumExp_affine hM a L
    have hcont : ContinuousOn g Set.univ :=
      (Continuous.logb (continuous_sum_exp_affine a L) fun _ ↦ ne_of_gt
        (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _)
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM)))).continuousOn
    have hjensen := hconv.map_integral_le hcont isClosed_univ
      (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hnoise.integrable_id (hgeq ▸ hint k)
    have hg0 : g (∫ η : ℂ, id η ∂μN) = Real.logb 2 (∑ i : Fin M, Real.exp (a i)) := by
      change g (∫ η : ℂ, η ∂μN) = _
      rw [hnoise.integral_eq_zero]; simp [g, L]
    rw [hg0, hgeq] at hjensen
    exact hjensen
  have hsum : (1 / (M : ℝ)) * ∑ k : Fin M,
        Real.logb 2 (∑ i : Fin M, Real.exp (-((ρ * ‖h‖ ^ 2 * ‖x k - x i‖ ^ 2) / (2 * N₀)))) ≤
      (1 / (M : ℝ)) * ∑ k : Fin M, ∫ η : ℂ, Real.logb 2 (∑ i : Fin M,
        Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * x k + η - (Real.sqrt ρ : ℂ) * h * x i‖ ^ 2 -
          ‖η‖ ^ 2) / (2 * N₀)))) ∂μN :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm k)
      (one_div_nonneg.mpr (Nat.cast_nonneg _))
  linarith

/-- **Stage 1 Jensen bound in Eq. `(3)` normalization** (`2 * ρ * N₀`). -/
theorem dimiInstantaneous_le_bhattacharyya {M : ℕ} (hM : 0 < M) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (N₀ : ℝ) (h : ℂ) (x : Fin M → ℂ) (μN : Measure ℂ) (hnoise : IsZeroMeanComplexNoise μN)
    (hint : ∀ k : Fin M, Integrable (fun η : ℂ ↦
      Real.logb 2 (∑ i : Fin M,
        Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * x k + η - (Real.sqrt ρ : ℂ) * h * x i‖ ^ 2 -
          ‖η‖ ^ 2) / (2 * ρ * N₀))))) μN) :
    dimiInstantaneous ρ N₀ h x μN ≤ bhattacharyyaInstantaneous ρ N₀ h x := by
  rw [dimiInstantaneous_eq_unscaled, bhattacharyyaInstantaneous_def]
  exact dimiInstantaneousUnscaled_le_bhattacharyya hM hρ (ρ * N₀) h x μN hnoise
    (fun k ↦ by simpa [mul_assoc] using hint k)

/-- **Stage 2 Jensen bound (`Appendix_A.tex:49-55`)**. -/
theorem bhattacharyyaUnscaled_avg_le_closedForm {M : ℕ} (hM : 0 < M) (ρ N₀ : ℝ)
    (x : Fin M → ℂ) (μH : Measure ℂ) [IsProbabilityMeasure μH]
    (hH_int : Integrable (fun h : ℂ ↦ ‖h‖ ^ 2) μH)
    (hint : ∀ k : Fin M, Integrable (fun h : ℂ ↦
      Real.logb 2 (∑ i : Fin M,
        Real.exp (-((ρ * ‖h‖ ^ 2 * ‖x k - x i‖ ^ 2) / (2 * N₀))))) μH) :
    (∫ h : ℂ, bhattacharyyaInstantaneousUnscaled ρ N₀ h x ∂μH) ≤
      closedFormRateBoundUnscaled ρ N₀ (∫ h : ℂ, ‖h‖ ^ 2 ∂μH) x := by
  have hint_sum : Integrable (fun h : ℂ ↦ (1 / (M : ℝ)) * ∑ k : Fin M,
      Real.logb 2 (∑ i : Fin M,
        Real.exp (-((ρ * ‖h‖ ^ 2 * ‖x k - x i‖ ^ 2) / (2 * N₀))))) μH :=
    (integrable_sum_finset μH Finset.univ _ fun k _ ↦ hint k).const_mul (1 / (M : ℝ))
  have hsub : (∫ h : ℂ, bhattacharyyaInstantaneousUnscaled ρ N₀ h x ∂μH) =
      Real.logb 2 (M : ℝ) - (1 / (M : ℝ)) * ∑ k : Fin M, ∫ h : ℂ,
        Real.logb 2 (∑ i : Fin M,
          Real.exp (-((ρ * ‖h‖ ^ 2 * ‖x k - x i‖ ^ 2) / (2 * N₀)))) ∂μH := by
    simp only [bhattacharyyaInstantaneousUnscaled_def]
    rw [integral_sub (integrable_const _) hint_sum, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_sum_finset μH Finset.univ _ fun k _ ↦ hint k]
  rw [hsub, closedFormRateBoundUnscaled_def]
  have hterm : ∀ k : Fin M,
      Real.logb 2 (∑ i : Fin M,
        Real.exp (-((ρ * (∫ h : ℂ, ‖h‖ ^ 2 ∂μH) * ‖x k - x i‖ ^ 2) / (2 * N₀)))) ≤
      ∫ h : ℂ, Real.logb 2 (∑ i : Fin M,
        Real.exp (-((ρ * ‖h‖ ^ 2 * ‖x k - x i‖ ^ 2) / (2 * N₀)))) ∂μH := by
    intro k
    let L : ℝ →ₗ[ℝ] (Fin M → ℝ) :=
      { toFun := fun t i ↦ -((ρ * t * ‖x k - x i‖ ^ 2) / (2 * N₀))
        map_add' := fun t₁ t₂ ↦ by ext i; simp only [Pi.add_apply]; ring
        map_smul' := fun c t ↦ by
          ext i; simp only [smul_eq_mul, RingHom.id_apply, Pi.smul_apply]; ring }
    exact PaperLib.ConvexOn.map_integral_le_real (convexOn_univ_logb_logSumExp_linear hM L)
      (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hH_int (hint k)
  have hsum : (1 / (M : ℝ)) * ∑ k : Fin M, Real.logb 2 (∑ i : Fin M,
        Real.exp (-((ρ * (∫ h : ℂ, ‖h‖ ^ 2 ∂μH) * ‖x k - x i‖ ^ 2) / (2 * N₀)))) ≤
      (1 / (M : ℝ)) * ∑ k : Fin M, ∫ h : ℂ, Real.logb 2 (∑ i : Fin M,
        Real.exp (-((ρ * ‖h‖ ^ 2 * ‖x k - x i‖ ^ 2) / (2 * N₀)))) ∂μH :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm k)
      (one_div_nonneg.mpr (Nat.cast_nonneg _))
  linarith

/-- **Stage 2 Jensen bound in Eq. `(3)` normalization** (`2 * ρ * N₀`). -/
theorem bhattacharyya_avg_le_closedForm {M : ℕ} (hM : 0 < M) (ρ N₀ : ℝ)
    (x : Fin M → ℂ) (μH : Measure ℂ) [IsProbabilityMeasure μH]
    (hH_int : Integrable (fun h : ℂ ↦ ‖h‖ ^ 2) μH)
    (hint : ∀ k : Fin M, Integrable (fun h : ℂ ↦
      Real.logb 2 (∑ i : Fin M,
        Real.exp (-((ρ * ‖h‖ ^ 2 * ‖x k - x i‖ ^ 2) / (2 * ρ * N₀))))) μH) :
    (∫ h : ℂ, bhattacharyyaInstantaneous ρ N₀ h x ∂μH) ≤
      closedFormRateBound ρ N₀ (∫ h : ℂ, ‖h‖ ^ 2 ∂μH) x := by
  rw [closedFormRateBound_def]
  exact bhattacharyyaUnscaled_avg_le_closedForm hM ρ (ρ * N₀) x μH hH_int
    (fun k ↦ by simpa [mul_assoc] using hint k)

/-- **Repaired Proposition 1 (`System_model.tex:92-101` & `Appendix_A.tex:3-59`)**. -/
theorem avgDimiUnscaled_le_closedFormRateBoundUnscaled {M : ℕ} (hM : 0 < M) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (N₀ : ℝ) (x : Fin M → ℂ) (μN μH : Measure ℂ) [IsProbabilityMeasure μH]
    (hnoise : IsZeroMeanComplexNoise μN)
    (hdimi_int : Integrable (fun h : ℂ ↦ dimiInstantaneousUnscaled ρ N₀ h x μN) μH)
    (hbhatt_int : Integrable (fun h : ℂ ↦ bhattacharyyaInstantaneousUnscaled ρ N₀ h x) μH)
    (hnoise_int : ∀ h : ℂ, ∀ k : Fin M, Integrable (fun η : ℂ ↦
      Real.logb 2 (∑ i : Fin M,
        Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * x k + η - (Real.sqrt ρ : ℂ) * h * x i‖ ^ 2 -
          ‖η‖ ^ 2) / (2 * N₀))))) μN)
    (hH_int : Integrable (fun h : ℂ ↦ ‖h‖ ^ 2) μH)
    (hlog_int : ∀ k : Fin M, Integrable (fun h : ℂ ↦
      Real.logb 2 (∑ i : Fin M,
        Real.exp (-((ρ * ‖h‖ ^ 2 * ‖x k - x i‖ ^ 2) / (2 * N₀))))) μH) :
    (∫ h : ℂ, dimiInstantaneousUnscaled ρ N₀ h x μN ∂μH) ≤
      closedFormRateBoundUnscaled ρ N₀ (∫ h : ℂ, ‖h‖ ^ 2 ∂μH) x :=
  le_trans
    (integral_mono hdimi_int hbhatt_int
      (fun h ↦ dimiInstantaneousUnscaled_le_bhattacharyya hM hρ N₀ h x μN hnoise (hnoise_int h)))
    (bhattacharyyaUnscaled_avg_le_closedForm hM ρ N₀ x μH hH_int hlog_int)

/-- **Repaired Proposition 1 in Eq. `(3)` normalization** (`2 * ρ * N₀`). -/
theorem avgDimi_le_closedFormRateBound {M : ℕ} (hM : 0 < M) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (N₀ : ℝ) (x : Fin M → ℂ) (μN μH : Measure ℂ) [IsProbabilityMeasure μH]
    (hnoise : IsZeroMeanComplexNoise μN)
    (hdimi_int : Integrable (fun h : ℂ ↦ dimiInstantaneous ρ N₀ h x μN) μH)
    (hbhatt_int : Integrable (fun h : ℂ ↦ bhattacharyyaInstantaneous ρ N₀ h x) μH)
    (hnoise_int : ∀ h : ℂ, ∀ k : Fin M, Integrable (fun η : ℂ ↦
      Real.logb 2 (∑ i : Fin M,
        Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * x k + η - (Real.sqrt ρ : ℂ) * h * x i‖ ^ 2 -
          ‖η‖ ^ 2) / (2 * ρ * N₀))))) μN)
    (hH_int : Integrable (fun h : ℂ ↦ ‖h‖ ^ 2) μH)
    (hlog_int : ∀ k : Fin M, Integrable (fun h : ℂ ↦
      Real.logb 2 (∑ i : Fin M,
        Real.exp (-((ρ * ‖h‖ ^ 2 * ‖x k - x i‖ ^ 2) / (2 * ρ * N₀))))) μH) :
    (∫ h : ℂ, dimiInstantaneous ρ N₀ h x μN ∂μH) ≤
      closedFormRateBound ρ N₀ (∫ h : ℂ, ‖h‖ ^ 2 ∂μH) x := by
  have hdimi_eq : (fun h : ℂ ↦ dimiInstantaneous ρ N₀ h x μN) =
      fun h : ℂ ↦ dimiInstantaneousUnscaled ρ (ρ * N₀) h x μN :=
    funext fun h ↦ dimiInstantaneous_eq_unscaled ρ N₀ h x μN
  have hbhatt_eq : (fun h : ℂ ↦ bhattacharyyaInstantaneous ρ N₀ h x) =
      fun h : ℂ ↦ bhattacharyyaInstantaneousUnscaled ρ (ρ * N₀) h x := rfl
  rw [hdimi_eq, closedFormRateBound_def]
  exact avgDimiUnscaled_le_closedFormRateBoundUnscaled hM hρ (ρ * N₀) x μN μH hnoise
    (hdimi_eq ▸ hdimi_int) (hbhatt_eq ▸ hbhatt_int)
    (fun h k ↦ by simpa [mul_assoc] using hnoise_int h k) hH_int
    (fun k ↦ by simpa [mul_assoc] using hlog_int k)

private lemma integrable_bhattacharyyaLogTerm {M : ℕ} (hM : 0 < M) {ρ N₀ : ℝ} (hρ : 0 ≤ ρ)
    (hN₀ : 0 < N₀) (x : Fin M → ℂ) (k : Fin M) (μH : Measure ℂ) [IsProbabilityMeasure μH] :
    Integrable (fun h : ℂ ↦ Real.logb 2 (∑ i : Fin M,
      Real.exp (-((ρ * ‖h‖ ^ 2 * ‖x k - x i‖ ^ 2) / (2 * N₀))))) μH := by
  refine (integrable_const (Real.logb 2 (M : ℝ))).mono' ?_ (Filter.Eventually.of_forall fun h ↦ ?_)
  · refine Continuous.aestronglyMeasurable (Continuous.logb
      (continuous_sum_finset Finset.univ _ fun i _ ↦ Real.continuous_exp.comp (by fun_prop))
      fun _ ↦ ne_of_gt (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _)
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM))))
  · have h1 : (1 : ℝ) ≤ ∑ i : Fin M, Real.exp (-((ρ * ‖h‖ ^ 2 * ‖x k - x i‖ ^ 2) / (2 * N₀))) := by
      have hk : (1 : ℝ) = Real.exp (-((ρ * ‖h‖ ^ 2 * ‖x k - x k‖ ^ 2) / (2 * N₀))) := by simp
      rw [hk]
      exact Finset.single_le_sum
        (f := fun i : Fin M ↦ Real.exp (-((ρ * ‖h‖ ^ 2 * ‖x k - x i‖ ^ 2) / (2 * N₀))))
        (fun _ _ ↦ Real.exp_nonneg _) (Finset.mem_univ k)
    have hM_le : ∑ i : Fin M, Real.exp (-((ρ * ‖h‖ ^ 2 * ‖x k - x i‖ ^ 2) / (2 * N₀))) ≤
        (M : ℝ) :=
      (Finset.sum_le_sum fun i _ ↦ Real.exp_le_one_iff.mpr (by
        have : 0 ≤ (ρ * ‖h‖ ^ 2 * ‖x k - x i‖ ^ 2) / (2 * N₀) := by positivity
        linarith)).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
    rw [Real.norm_of_nonneg (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) h1),
      Real.logb, Real.logb]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hM_le)
      (Real.log_pos (by norm_num)).le

private lemma integrable_bhattacharyyaInstantaneousUnscaled {M : ℕ} (hM : 0 < M) {ρ N₀ : ℝ}
    (hρ : 0 ≤ ρ) (hN₀ : 0 < N₀) (x : Fin M → ℂ) (μH : Measure ℂ) [IsProbabilityMeasure μH] :
    Integrable (fun h : ℂ ↦ bhattacharyyaInstantaneousUnscaled ρ N₀ h x) μH := by
  simp only [bhattacharyyaInstantaneousUnscaled_def]
  exact (integrable_const _).sub ((integrable_sum_finset μH Finset.univ _ fun k _ ↦
    integrable_bhattacharyyaLogTerm hM hρ hN₀ x k μH).const_mul _)

private lemma integrable_dimiInstantaneousUnscaled {M : ℕ} (hM : 0 < M) {ρ N₀ : ℝ}
    (hρ : 0 ≤ ρ) (hN₀ : 0 < N₀) (x : Fin M → ℂ) (μN μH : Measure ℂ) [IsProbabilityMeasure μH]
    (hnoise : IsZeroMeanComplexNoise μN) (hH_int : Integrable (fun h : ℂ ↦ ‖h‖ ^ 2) μH) :
    Integrable (fun h : ℂ ↦ dimiInstantaneousUnscaled ρ N₀ h x μN) μH := by
  have : IsProbabilityMeasure μN := hnoise.isProb
  have hnorm : Integrable (fun η : ℂ ↦ ‖η‖) μN := hnoise.integrable_id.norm
  simp only [dimiInstantaneousUnscaled_def]
  refine (integrable_const _).sub
    ((integrable_sum_finset μH Finset.univ _ fun k _ ↦ ?_).const_mul _)
  set D : ℝ := ∑ i : Fin M, ‖x k - x i‖
  set C : ℝ := (Real.sqrt ρ * D / (N₀ * Real.log 2)) * ∫ η : ℂ, ‖η‖ ∂μN
  have hC_nn : 0 ≤ C := mul_nonneg (by
    have : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity) (integral_nonneg fun _ ↦ norm_nonneg _)
  have hdom : Integrable (fun h : ℂ ↦ Real.logb 2 (M : ℝ) + C * (1 + ‖h‖ ^ 2)) μH :=
    (integrable_const _).add (((integrable_const 1).add hH_int).const_mul C)
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun h ↦ ?_)
  · let F : ℂ × ℂ → ℝ := fun p ↦ Real.logb 2 (∑ i : Fin M,
      Real.exp (-((‖(Real.sqrt ρ : ℂ) * p.1 * x k + p.2 - (Real.sqrt ρ : ℂ) * p.1 * x i‖ ^ 2 -
        ‖p.2‖ ^ 2) / (2 * N₀))))
    have hF_cont : Continuous F := Continuous.logb
      (continuous_sum_finset Finset.univ _ fun i _ ↦ Real.continuous_exp.comp (by fun_prop))
      fun _ ↦ ne_of_gt (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _)
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM)))
    exact (hF_cont.stronglyMeasurable.integral_prod_right' (ν := μN)).aestronglyMeasurable
  · have hnn : 0 ≤ ∫ η : ℂ, Real.logb 2 (∑ i : Fin M,
        Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * x k + η - (Real.sqrt ρ : ℂ) * h * x i‖ ^ 2 -
          ‖η‖ ^ 2) / (2 * N₀)))) ∂μN :=
      integral_nonneg fun η ↦ (dimiNoiseIntegrand_bounds hM hρ hN₀ h x k η).1
    rw [Real.norm_of_nonneg hnn]
    have hdom_η : Integrable (fun η : ℂ ↦ Real.logb 2 (M : ℝ) +
        (‖h‖ * Real.sqrt ρ * D / (N₀ * Real.log 2)) * ‖η‖) μN :=
      (integrable_const _).add (hnorm.const_mul _)
    have hint_le : ∫ η : ℂ, Real.logb 2 (∑ i : Fin M,
        Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * x k + η - (Real.sqrt ρ : ℂ) * h * x i‖ ^ 2 -
          ‖η‖ ^ 2) / (2 * N₀)))) ∂μN ≤
        Real.logb 2 (M : ℝ) + C * ‖h‖ := by
      calc ∫ η : ℂ, Real.logb 2 (∑ i : Fin M,
            Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * x k + η - (Real.sqrt ρ : ℂ) * h * x i‖ ^ 2 -
              ‖η‖ ^ 2) / (2 * N₀)))) ∂μN
          ≤ ∫ η : ℂ, (Real.logb 2 (M : ℝ) +
              (‖h‖ * Real.sqrt ρ * D / (N₀ * Real.log 2)) * ‖η‖) ∂μN :=
            integral_mono (integrable_dimiNoiseIntegrand hM hρ hN₀ h x k μN hnoise) hdom_η
              (fun η ↦ (dimiNoiseIntegrand_bounds hM hρ hN₀ h x k η).2)
        _ = Real.logb 2 (M : ℝ) + C * ‖h‖ := by
            rw [integral_add (integrable_const _) (hnorm.const_mul _),
              integral_const, probReal_univ, one_smul, integral_const_mul]
            dsimp only [C]; ring
    have hnorm_le : ‖h‖ ≤ 1 + ‖h‖ ^ 2 := by nlinarith [sq_nonneg (‖h‖ - 1)]
    linarith [mul_le_mul_of_nonneg_left hnorm_le hC_nn]

/-- **Zero-integrability-hypothesis Repaired Proposition 1**: assumes only `IsZeroMeanComplexNoise`
on `μN` and finite channel second moment `Integrable (fun h ↦ ‖h‖ ^ 2) μH`. -/
theorem avgDimiUnscaled_le_closedFormRateBoundUnscaled_of_secondMoment {M : ℕ} (hM : 0 < M)
    {ρ N₀ : ℝ} (hρ : 0 ≤ ρ) (hN₀ : 0 < N₀) (x : Fin M → ℂ) (μN μH : Measure ℂ)
    [IsProbabilityMeasure μH] (hnoise : IsZeroMeanComplexNoise μN)
    (hH_int : Integrable (fun h : ℂ ↦ ‖h‖ ^ 2) μH) :
    (∫ h : ℂ, dimiInstantaneousUnscaled ρ N₀ h x μN ∂μH) ≤
      closedFormRateBoundUnscaled ρ N₀ (∫ h : ℂ, ‖h‖ ^ 2 ∂μH) x :=
  avgDimiUnscaled_le_closedFormRateBoundUnscaled hM hρ N₀ x μN μH hnoise
    (integrable_dimiInstantaneousUnscaled hM hρ hN₀ x μN μH hnoise hH_int)
    (integrable_bhattacharyyaInstantaneousUnscaled hM hρ hN₀ x μH)
    (fun h k ↦ integrable_dimiNoiseIntegrand hM hρ hN₀ h x k μN hnoise)
    hH_int
    (fun k ↦ integrable_bhattacharyyaLogTerm hM hρ hN₀ x k μH)

/-- **Zero-integrability-hypothesis Repaired Proposition 1 in Eq. `(3)` normalization**. -/
theorem avgDimi_le_closedFormRateBound_of_secondMoment {M : ℕ} (hM : 0 < M)
    {ρ N₀ : ℝ} (hρ : 0 < ρ) (hN₀ : 0 < N₀) (x : Fin M → ℂ) (μN μH : Measure ℂ)
    [IsProbabilityMeasure μH] (hnoise : IsZeroMeanComplexNoise μN)
    (hH_int : Integrable (fun h : ℂ ↦ ‖h‖ ^ 2) μH) :
    (∫ h : ℂ, dimiInstantaneous ρ N₀ h x μN ∂μH) ≤
      closedFormRateBound ρ N₀ (∫ h : ℂ, ‖h‖ ^ 2 ∂μH) x := by
  have hdimi_eq : (fun h : ℂ ↦ dimiInstantaneous ρ N₀ h x μN) =
      fun h : ℂ ↦ dimiInstantaneousUnscaled ρ (ρ * N₀) h x μN :=
    funext fun h ↦ dimiInstantaneous_eq_unscaled ρ N₀ h x μN
  rw [hdimi_eq, closedFormRateBound_def]
  exact avgDimiUnscaled_le_closedFormRateBoundUnscaled_of_secondMoment hM hρ.le (mul_pos hρ hN₀)
    x μN μH hnoise hH_int

/-! ### Strict Jensen Counterexamples Disproving Proposition 1's Lower-Bound Claim -/

/-- Binary constellation $x = (0, 1) \in \mathbb{C}^2$ used as an explicit witness disproving
the reversed lower-bound direction in Proposition 1. -/
noncomputable def binaryCounterexampleConstellation : Fin 2 → ℂ :=
  fun i ↦ if i = 0 then 0 else 1

private lemma two_mul_logb_lt_logb_add_symm_of_ne_zero (c z : ℝ) (hz : z ≠ 0) :
    2 * Real.logb 2 (1 + Real.exp (-c)) <
      Real.logb 2 (1 + Real.exp (-c + z)) + Real.logb 2 (1 + Real.exp (-c - z)) := by
  have ha : 0 < 1 + Real.exp (-c + z) := by linarith [Real.exp_pos (-c + z)]
  have hb : 0 < 1 + Real.exp (-c - z) := by linarith [Real.exp_pos (-c - z)]
  have hc : 0 < 1 + Real.exp (-c) := by linarith [Real.exp_pos (-c)]
  have h2 : (2 : ℝ) * Real.logb 2 (1 + Real.exp (-c)) =
      Real.logb 2 ((1 + Real.exp (-c)) ^ 2) := by
    simpa using (Real.logb_pow (b := 2) (x := 1 + Real.exp (-c)) (k := 2)).symm
  rw [← Real.logb_mul (ne_of_gt ha) (ne_of_gt hb), h2]
  refine Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (pow_pos hc 2) ?_
  have hne : Real.exp (z / 2) ≠ Real.exp (-z / 2) := fun heq ↦ hz (by
    have := Real.exp_injective heq; linarith)
  have hquad : 0 < (Real.exp (z / 2) - Real.exp (-z / 2)) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hexp_sum : 2 < Real.exp z + Real.exp (-z) := by
    have e1 : Real.exp (z / 2) * Real.exp (z / 2) = Real.exp z := by rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-z / 2) * Real.exp (-z / 2) = Real.exp (-z) := by
      rw [← Real.exp_add]; ring_nf
    have e3 : Real.exp (z / 2) * Real.exp (-z / 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    nlinarith
  have hmul : (1 + Real.exp (-c + z)) * (1 + Real.exp (-c - z)) =
      1 + Real.exp (-c) * (Real.exp z + Real.exp (-z)) + Real.exp (-c) ^ 2 := by
    rw [Real.exp_add, sub_eq_add_neg, Real.exp_add]
    have ezz : Real.exp z * Real.exp (-z) = 1 := by rw [← Real.exp_add]; simp
    linear_combination Real.exp (-c) ^ 2 * ezz
  rw [hmul]; nlinarith [Real.exp_pos (-c)]

private lemma integrable_logb_one_add_exp_re_linear (c : ℝ) (w : ℂ) {v : ℝ} (_hv : 0 < v) :
    Integrable (fun η : ℂ ↦ Real.logb 2 (1 + Real.exp (c + (η * w).re)))
      (InformationTheory.complexGaussian1D 0 v) := by
  have hbound : ∀ η : ℂ, ‖Real.logb 2 (1 + Real.exp (c + (η * w).re))‖ ≤
      (|c| + ‖w‖ * ‖η‖ + Real.log 2) / Real.log 2 := by
    intro η
    have hpos : 1 ≤ 1 + Real.exp (c + (η * w).re) := by linarith [Real.exp_pos (c + (η * w).re)]
    rw [Real.norm_of_nonneg (Real.logb_nonneg (by norm_num) hpos), Real.logb]
    refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg (by norm_num))
    have hle : 1 + Real.exp (c + (η * w).re) ≤ 2 * Real.exp (|c| + ‖w‖ * ‖η‖) := by
      have hexp1 : (1 : ℝ) ≤ Real.exp (|c| + ‖w‖ * ‖η‖) :=
        Real.one_le_exp (add_nonneg (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      have hexp2 : Real.exp (c + (η * w).re) ≤ Real.exp (|c| + ‖w‖ * ‖η‖) := by
        apply Real.exp_le_exp.mpr
        calc c + (η * w).re
            ≤ |c| + |(η * w).re| := add_le_add (le_abs_self _) (le_abs_self _)
          _ ≤ |c| + ‖η * w‖ := by gcongr; exact Complex.abs_re_le_norm _
          _ = |c| + ‖w‖ * ‖η‖ := by rw [norm_mul, mul_comm]
      linarith
    calc Real.log (1 + Real.exp (c + (η * w).re))
        ≤ Real.log (2 * Real.exp (|c| + ‖w‖ * ‖η‖)) := Real.log_le_log (by linarith) hle
      _ = |c| + ‖w‖ * ‖η‖ + Real.log 2 := by
          rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]; ring
  have hint_dom : Integrable (fun η : ℂ ↦ (|c| + ‖w‖ * ‖η‖ + Real.log 2) / Real.log 2)
      (InformationTheory.complexGaussian1D 0 v) :=
    (((integrable_const |c|).add
      ((isZeroMeanComplexNoise_complexGaussian1D v).integrable_id.norm.const_mul ‖w‖)).add
      (integrable_const _)).div_const _
  refine hint_dom.mono' ?_ (Filter.Eventually.of_forall hbound)
  have hcont : Continuous (fun η : ℂ ↦ (1 : ℝ) + Real.exp (c + (η * w).re)) :=
    continuous_const.add (Real.continuous_exp.comp
      (continuous_const.add (Complex.continuous_re.comp (continuous_id.mul continuous_const))))
  exact (Continuous.logb hcont fun η ↦ by
    linarith [Real.exp_pos (c + (η * w).re)]).aestronglyMeasurable

private lemma two_mul_logb_lt_integral_complexGaussian1D (c : ℝ) {w : ℂ} (hw : w ≠ 0)
    {v : ℝ} (hv : 0 < v) :
    2 * Real.logb 2 (1 + Real.exp (-c)) <
      ∫ η : ℂ, (Real.logb 2 (1 + Real.exp (-c + (η * w).re)) +
        Real.logb 2 (1 + Real.exp (-c - (η * w).re)))
        ∂(InformationTheory.complexGaussian1D 0 v) := by
  have hplus := integrable_logb_one_add_exp_re_linear (-c) w hv
  have hminus : Integrable (fun η : ℂ ↦ Real.logb 2 (1 + Real.exp (-c - (η * w).re)))
      (InformationTheory.complexGaussian1D 0 v) := by
    simpa [sub_eq_add_neg, neg_mul] using integrable_logb_one_add_exp_re_linear (-c) (-w) hv
  have hnonneg : ∀ η : ℂ, 0 ≤ Real.logb 2 (1 + Real.exp (-c + (η * w).re)) +
      Real.logb 2 (1 + Real.exp (-c - (η * w).re)) - 2 * Real.logb 2 (1 + Real.exp (-c)) :=
    fun η ↦ by
      by_cases hz : (η * w).re = 0
      · simp [hz]; linarith
      · exact sub_nonneg.mpr (two_mul_logb_lt_logb_add_symm_of_ne_zero c _ hz).le
  have hint_diff : Integrable (fun η : ℂ ↦ Real.logb 2 (1 + Real.exp (-c + (η * w).re)) +
      Real.logb 2 (1 + Real.exp (-c - (η * w).re)) - 2 * Real.logb 2 (1 + Real.exp (-c)))
      (InformationTheory.complexGaussian1D 0 v) :=
    (hplus.add hminus).sub (integrable_const _)
  have hint_pos : 0 < ∫ η : ℂ, (Real.logb 2 (1 + Real.exp (-c + (η * w).re)) +
      Real.logb 2 (1 + Real.exp (-c - (η * w).re)) - 2 * Real.logb 2 (1 + Real.exp (-c)))
      ∂(InformationTheory.complexGaussian1D 0 v) := by
    by_contra hle
    push Not at hle
    have heq0 := le_antisymm hle (integral_nonneg hnonneg)
    have hae := (integral_eq_zero_iff_of_nonneg hnonneg hint_diff).mp heq0
    have hae_re : ∀ᵐ η : ℂ ∂(InformationTheory.complexGaussian1D 0 v), (η * w).re = 0 := by
      refine hae.mono fun η hη ↦ ?_
      dsimp only [Pi.zero_apply] at hη
      by_contra hne
      linarith [two_mul_logb_lt_logb_add_symm_of_ne_zero c _ hne]
    have hrot : (InformationTheory.complexGaussian1D 0 v).map (Complex.I * ·) =
        InformationTheory.complexGaussian1D 0 v := by
      simpa using InformationTheory.map_const_mul_complexGaussian1D Complex.I 0 hv.le
    have hae_im : ∀ᵐ η : ℂ ∂(InformationTheory.complexGaussian1D 0 v), (η * w).im = 0 := by
      have hae_map : ∀ᵐ η : ℂ ∂((InformationTheory.complexGaussian1D 0 v).map (Complex.I * ·)),
          (η * w).re = 0 := by rwa [hrot]
      have hae_pull :=
        ae_of_ae_map (by fun_prop : AEMeasurable (fun η : ℂ ↦ Complex.I * η) _) hae_map
      refine hae_pull.mono fun η hη ↦ ?_
      have hmul_im : (Complex.I * η * w).re = -(η * w).im := by
        simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_sub,
          Complex.mul_im]
        ring
      rw [hmul_im, neg_eq_zero] at hη
      exact hη
    have hae_zero : ∀ᵐ η : ℂ ∂(InformationTheory.complexGaussian1D 0 v), η = 0 := by
      refine (hae_re.and hae_im).mono fun η ⟨hre, him⟩ ↦ ?_
      exact (mul_eq_zero.mp (Complex.ext hre him)).resolve_right hw
    have hvar0 : (∫ η : ℂ, ‖η‖ ^ 2 ∂(InformationTheory.complexGaussian1D 0 v)) = 0 :=
      integral_eq_zero_of_ae (hae_zero.mono fun η hη ↦ by simp [hη])
    have hvar := InformationTheory.integral_norm_sq_complexGaussian1D hv.le
    linarith
  have hsub := integral_sub (hplus.add hminus)
    (integrable_const (2 * Real.logb 2 (1 + Real.exp (-c))))
  rw [integral_const, probReal_univ, one_smul] at hsub
  dsimp only [Pi.add_apply] at hsub
  linarith

private lemma binary_dimiUnscaled_eq_and_bound_eq {ρ N₀ : ℝ} (hρ : 0 ≤ ρ) (hN₀ : 0 < N₀)
    (h : ℂ) (x : Fin 2 → ℂ) (μN : Measure ℂ) (hnoise : IsZeroMeanComplexNoise μN) :
    dimiInstantaneousUnscaled ρ N₀ h x μN = 1 - (1 / 2 : ℝ) * ∫ η : ℂ,
      (Real.logb 2 (1 + Real.exp (-((ρ * ‖h‖ ^ 2 * ‖x 0 - x 1‖ ^ 2) / (2 * N₀)) +
          (Real.sqrt ρ / N₀) * (η * star (h * (x 1 - x 0))).re)) +
        Real.logb 2 (1 + Real.exp (-((ρ * ‖h‖ ^ 2 * ‖x 0 - x 1‖ ^ 2) / (2 * N₀)) -
          (Real.sqrt ρ / N₀) * (η * star (h * (x 1 - x 0))).re))) ∂μN ∧
      bhattacharyyaInstantaneousUnscaled ρ N₀ h x =
        1 - Real.logb 2 (1 + Real.exp (-((ρ * ‖h‖ ^ 2 * ‖x 0 - x 1‖ ^ 2) / (2 * N₀)))) := by
  have : IsProbabilityMeasure μN := hnoise.isProb
  have hlog2 : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by norm_num [Real.logb_self_eq_one]
  refine ⟨?_, ?_⟩
  · rw [dimiInstantaneousUnscaled_def, hlog2, Fin.sum_univ_two]
    have hf0 : (fun η : ℂ ↦ Real.logb 2 (∑ i : Fin 2,
          Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * x 0 + η - (Real.sqrt ρ : ℂ) * h * x i‖ ^ 2 -
            ‖η‖ ^ 2) / (2 * N₀))))) =
        fun η : ℂ ↦ Real.logb 2 (1 + Real.exp (-((ρ * ‖h‖ ^ 2 * ‖x 0 - x 1‖ ^ 2) / (2 * N₀)) +
          (Real.sqrt ρ / N₀) * (η * star (h * (x 1 - x 0))).re)) := by
      ext η; rw [Fin.sum_univ_two]; refine congrArg (Real.logb 2) ?_
      have h00 : Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * x 0 + η - (Real.sqrt ρ : ℂ) * h * x 0‖ ^ 2 -
          ‖η‖ ^ 2) / (2 * N₀))) = 1 := by simp
      rw [h00]; congr 2
      rw [normSq_signal_add_noise_sub hρ h (x 0) (x 1) η]
      have hstar : (η * star (h * (x 0 - x 1))).re = -(η * star (h * (x 1 - x 0))).re := by
        rw [← neg_sub (x 1) (x 0), mul_neg, star_neg, mul_neg, Complex.neg_re]
      rw [hstar]; ring
    have hf1 : (fun η : ℂ ↦ Real.logb 2 (∑ i : Fin 2,
          Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * x 1 + η - (Real.sqrt ρ : ℂ) * h * x i‖ ^ 2 -
            ‖η‖ ^ 2) / (2 * N₀))))) =
        fun η : ℂ ↦ Real.logb 2 (1 + Real.exp (-((ρ * ‖h‖ ^ 2 * ‖x 0 - x 1‖ ^ 2) / (2 * N₀)) -
          (Real.sqrt ρ / N₀) * (η * star (h * (x 1 - x 0))).re)) := by
      ext η; rw [Fin.sum_univ_two]; refine congrArg (Real.logb 2) ?_
      have h11 : Real.exp (-((‖(Real.sqrt ρ : ℂ) * h * x 1 + η - (Real.sqrt ρ : ℂ) * h * x 1‖ ^ 2 -
          ‖η‖ ^ 2) / (2 * N₀))) = 1 := by simp
      rw [h11, add_comm]; congr 2
      rw [normSq_signal_add_noise_sub hρ h (x 1) (x 0) η, norm_sub_rev]; ring
    have hint0 : Integrable (fun η : ℂ ↦ Real.logb 2 (1 + Real.exp
        (-((ρ * ‖h‖ ^ 2 * ‖x 0 - x 1‖ ^ 2) / (2 * N₀)) +
          (Real.sqrt ρ / N₀) * (η * star (h * (x 1 - x 0))).re))) μN :=
      hf0 ▸ integrable_dimiNoiseIntegrand (by norm_num) hρ hN₀ h x 0 μN hnoise
    have hint1 : Integrable (fun η : ℂ ↦ Real.logb 2 (1 + Real.exp
        (-((ρ * ‖h‖ ^ 2 * ‖x 0 - x 1‖ ^ 2) / (2 * N₀)) -
          (Real.sqrt ρ / N₀) * (η * star (h * (x 1 - x 0))).re))) μN :=
      hf1 ▸ integrable_dimiNoiseIntegrand (by norm_num) hρ hN₀ h x 1 μN hnoise
    rw [hf0, hf1, ← integral_add hint0 hint1]
    norm_num
  · rw [bhattacharyyaInstantaneousUnscaled_def, hlog2, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_div, neg_zero, Real.exp_zero, norm_sub_rev (x 1) (x 0)]
    rw [add_comm (Real.exp _)]; ring

private lemma counterexample_prop1_unscaled_at_var {v : ℝ} (hv : 0 < v) :
    dimiInstantaneousUnscaled 1 1 1 binaryCounterexampleConstellation
        (InformationTheory.complexGaussian1D 0 v) <
      closedFormRateBoundUnscaled 1 1 1 binaryCounterexampleConstellation := by
  obtain ⟨h1, h2⟩ := binary_dimiUnscaled_eq_and_bound_eq (ρ := 1) (N₀ := 1) zero_le_one zero_lt_one
    1 binaryCounterexampleConstellation (InformationTheory.complexGaussian1D 0 v)
    (isZeroMeanComplexNoise_complexGaussian1D v)
  have h2' : closedFormRateBoundUnscaled 1 1 1 binaryCounterexampleConstellation =
      1 - Real.logb 2 (1 + Real.exp (-((1 * ‖(1 : ℂ)‖ ^ 2 *
        ‖binaryCounterexampleConstellation 0 - binaryCounterexampleConstellation 1‖ ^ 2) /
        (2 * 1)))) := by
    simpa [bhattacharyyaInstantaneousUnscaled_eq_closedForm_at_sq, norm_one, one_pow] using h2
  rw [h1, h2']
  simp only [norm_one, one_pow, mul_one, Real.sqrt_one, div_one, one_mul,
    binaryCounterexampleConstellation, Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte,
    sub_zero, zero_sub, norm_neg, star_one]
  have hlt := two_mul_logb_lt_integral_complexGaussian1D (1 / 2 : ℝ) (w := 1) one_ne_zero hv
  simp only [mul_one] at hlt
  norm_num at hlt ⊢
  linarith

/-- **Counterexample to Proposition 1's lower-bound inequality (`README.md`,
`## Formalization Notes`)**. -/
theorem counterexample_prop1_lower_bound :
    dimiInstantaneousUnscaled 1 1 1 binaryCounterexampleConstellation
        (InformationTheory.complexGaussian1D 0 1) <
      closedFormRateBoundUnscaled 1 1 1 binaryCounterexampleConstellation :=
  counterexample_prop1_unscaled_at_var zero_lt_one

/-- **Counterexample to Proposition 1's lower-bound inequality in Eq. `(3)` normalization**. -/
theorem counterexample_prop1_lower_bound_eq3 :
    dimiInstantaneous 1 1 1 binaryCounterexampleConstellation
        (InformationTheory.complexGaussian1D 0 2) <
      closedFormRateBound 1 1 1 binaryCounterexampleConstellation := by
  rw [dimiInstantaneous_eq_unscaled, closedFormRateBound_def, one_mul]
  exact counterexample_prop1_unscaled_at_var (by norm_num : (0 : ℝ) < 2)

private lemma binary_polar_feasible_witness :
    IsFeasibleP1 2 15 (Real.pi / 4) (fun _ : Fin 2 ↦ 1)
      (fun i : Fin 2 ↦ if i.val = 0 then -(Real.pi / 4) else Real.pi / 4) := by
  have hnorm : ∀ k : Fin 2, ‖polarConstellation (fun _ : Fin 2 ↦ 1)
      (fun i : Fin 2 ↦ if i.val = 0 then -(Real.pi / 4) else Real.pi / 4) k‖ = 1 := by
    intro k
    rw [polarConstellation_apply, polarPoint_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_one, one_mul, Complex.norm_exp_ofReal_mul_I]
  have hpow : constellationAvgPower (polarConstellation (fun _ : Fin 2 ↦ 1)
      (fun i : Fin 2 ↦ if i.val = 0 then -(Real.pi / 4) else Real.pi / 4)) = 1 := by
    rw [constellationAvgPower_def, Fin.sum_univ_two, hnorm 0, hnorm 1]; norm_num
  refine
    { amp_nonneg := fun _ ↦ zero_le_one
      delta_nonneg := by positivity
      delta_le_half_pi := by linarith [Real.pi_pos]
      phase_bounds := fun k ↦ by fin_cases k <;> simp <;> linarith [Real.pi_pos]
      phase_attains_max := ⟨1, by simp⟩
      phase_attains_min := ⟨0, by simp⟩
      unit_avg_power := hpow
      papr_le := ?_ }
  rw [constellationPAPR_def, dite_eq_right (by norm_num : (2 : ℕ) ≠ 0), hpow, div_one]
  refine (Finset.sup'_le _ _ fun k _ ↦ ?_).trans (by norm_num : (1 : ℝ) ≤ 15)
  rw [hnorm k, one_pow]

/-- **Full averaged disproof of Proposition 1 (`System_model.tex:92-101`, `README.md`
`## Formalization Notes`)**. -/
theorem proposition1_lower_bound_disproof :
    let M := 2
    let paprMax : ℝ := 15
    let δ : ℝ := Real.pi / 4
    let r : Fin 2 → ℝ := fun _ ↦ 1
    let θ : Fin 2 → ℝ := fun i ↦ if i.val = 0 then -(Real.pi / 4) else Real.pi / 4
    let ρ : ℝ := 1 / 2
    let N₀ : ℝ := 1
    let μH : Measure ℂ := InformationTheory.complexGaussian1D 0 1
    let μN : Measure ℂ := InformationTheory.complexGaussian1D 0 (2 * ρ * N₀)
    IsFeasibleP1 M paprMax δ r θ ∧
      (∫ h : ℂ, dimiInstantaneous ρ N₀ h (polarConstellation r θ) μN ∂μH) <
        closedFormRateBound ρ N₀ (∫ h : ℂ, ‖h‖ ^ 2 ∂μH) (polarConstellation r θ) := by
  dsimp only
  let r : Fin 2 → ℝ := fun _ ↦ 1
  let θ : Fin 2 → ℝ := fun i ↦ if i.val = 0 then -(Real.pi / 4) else Real.pi / 4
  let x : Fin 2 → ℂ := polarConstellation r θ
  let ρ : ℝ := 1 / 2
  let N₀ : ℝ := 1
  let μH : Measure ℂ := InformationTheory.complexGaussian1D 0 1
  let μN : Measure ℂ := InformationTheory.complexGaussian1D 0 (2 * ρ * N₀)
  refine ⟨binary_polar_feasible_witness, ?_⟩
  have hρ_pos : 0 < ρ := by norm_num
  have hN₀_pos : 0 < N₀ := zero_lt_one
  have hv_pos : 0 < 2 * ρ * N₀ := by positivity
  have hH_int : Integrable (fun h : ℂ ↦ ‖h‖ ^ 2) μH :=
    InformationTheory.integrable_norm_sq_complexGaussian1D 0 1
  have hnoise : IsZeroMeanComplexNoise μN := isZeroMeanComplexNoise_complexGaussian1D (2 * ρ * N₀)
  have hdimi_int : Integrable (fun h : ℂ ↦ dimiInstantaneous ρ N₀ h x μN) μH := by
    have heq : (fun h : ℂ ↦ dimiInstantaneous ρ N₀ h x μN) =
        fun h : ℂ ↦ dimiInstantaneousUnscaled ρ (ρ * N₀) h x μN :=
      funext fun h ↦ dimiInstantaneous_eq_unscaled ρ N₀ h x μN
    rw [heq]
    exact integrable_dimiInstantaneousUnscaled (by norm_num) hρ_pos.le (mul_pos hρ_pos hN₀_pos)
      x μN μH hnoise hH_int
  have hbhatt_int : Integrable (fun h : ℂ ↦ bhattacharyyaInstantaneous ρ N₀ h x) μH :=
    integrable_bhattacharyyaInstantaneousUnscaled (by norm_num) hρ_pos.le
      (mul_pos hρ_pos hN₀_pos) x μH
  have hstage2 : (∫ h : ℂ, bhattacharyyaInstantaneous ρ N₀ h x ∂μH) ≤
      closedFormRateBound ρ N₀ (∫ h : ℂ, ‖h‖ ^ 2 ∂μH) x :=
    bhattacharyya_avg_le_closedForm (by norm_num) ρ N₀ x μH hH_int
      (fun k ↦ by
        simpa [mul_assoc] using integrable_bhattacharyyaLogTerm (by norm_num) hρ_pos.le
          (mul_pos hρ_pos hN₀_pos) x k μH)
  have hx_ne : x 1 - x 0 ≠ 0 := by
    intro h0
    have him := congrArg Complex.im (sub_eq_zero.mp h0)
    simp only [x, r, θ, polarConstellation_apply, polarPoint_def, Fin.val_one, one_ne_zero,
      ↓reduceIte, Fin.val_zero, Complex.ofReal_one, one_mul,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg] at him
    have hsin : 0 < Real.sin (Real.pi / 4) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    linarith
  have hpt_le : ∀ h : ℂ, dimiInstantaneous ρ N₀ h x μN ≤ bhattacharyyaInstantaneous ρ N₀ h x :=
    fun h ↦ dimiInstantaneous_le_bhattacharyya (by norm_num) hρ_pos.le N₀ h x μN hnoise
      (fun k ↦ by
        simpa [mul_assoc] using integrable_dimiNoiseIntegrand (by norm_num) hρ_pos.le
          (mul_pos hρ_pos hN₀_pos) h x k μN hnoise)
  have hpt_lt : ∀ h : ℂ, h ≠ 0 →
      dimiInstantaneous ρ N₀ h x μN < bhattacharyyaInstantaneous ρ N₀ h x := by
    intro h hh
    rw [dimiInstantaneous_eq_unscaled, bhattacharyyaInstantaneous_def]
    obtain ⟨h1, h2⟩ := binary_dimiUnscaled_eq_and_bound_eq hρ_pos.le (mul_pos hρ_pos hN₀_pos)
      h x μN hnoise
    rw [h1, h2]
    let w : ℂ := ((Real.sqrt ρ / (ρ * N₀) : ℝ) : ℂ) * star (h * (x 1 - x 0))
    have hw : w ≠ 0 := mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (div_pos (Real.sqrt_pos.mpr hρ_pos) (mul_pos hρ_pos hN₀_pos)).ne')
      (star_ne_zero.mpr (mul_ne_zero hh hx_ne))
    have hre_eq : ∀ η : ℂ,
        (Real.sqrt ρ / (ρ * N₀)) * (η * star (h * (x 1 - x 0))).re = (η * w).re := by
      intro η
      have hmul : η * w = ((Real.sqrt ρ / (ρ * N₀) : ℝ) : ℂ) * (η * star (h * (x 1 - x 0))) := by
        dsimp only [w]; ring
      rw [hmul, Complex.re_ofReal_mul]
    have hint_eq : (∫ η : ℂ,
        (Real.logb 2 (1 + Real.exp (-((ρ * ‖h‖ ^ 2 * ‖x 0 - x 1‖ ^ 2) / (2 * (ρ * N₀))) +
            (Real.sqrt ρ / (ρ * N₀)) * (η * star (h * (x 1 - x 0))).re)) +
          Real.logb 2 (1 + Real.exp (-((ρ * ‖h‖ ^ 2 * ‖x 0 - x 1‖ ^ 2) / (2 * (ρ * N₀))) -
            (Real.sqrt ρ / (ρ * N₀)) * (η * star (h * (x 1 - x 0))).re))) ∂μN) =
        ∫ η : ℂ,
          (Real.logb 2 (1 + Real.exp (-((ρ * ‖h‖ ^ 2 * ‖x 0 - x 1‖ ^ 2) / (2 * (ρ * N₀))) +
              (η * w).re)) +
            Real.logb 2 (1 + Real.exp (-((ρ * ‖h‖ ^ 2 * ‖x 0 - x 1‖ ^ 2) / (2 * (ρ * N₀))) -
              (η * w).re))) ∂μN :=
      integral_congr_ae (Filter.Eventually.of_forall fun η ↦ by dsimp only; rw [hre_eq η])
    rw [hint_eq]
    have hlt := two_mul_logb_lt_integral_complexGaussian1D
      ((ρ * ‖h‖ ^ 2 * ‖x 0 - x 1‖ ^ 2) / (2 * (ρ * N₀))) hw hv_pos
    change 2 * Real.logb 2 (1 + Real.exp (-((ρ * ‖h‖ ^ 2 * ‖x 0 - x 1‖ ^ 2) / (2 * (ρ * N₀))))) <
        ∫ η : ℂ, (Real.logb 2 (1 + Real.exp (-((ρ * ‖h‖ ^ 2 * ‖x 0 - x 1‖ ^ 2) /
          (2 * (ρ * N₀))) + (η * w).re)) + Real.logb 2 (1 + Real.exp (-((ρ * ‖h‖ ^ 2 *
          ‖x 0 - x 1‖ ^ 2) / (2 * (ρ * N₀))) - (η * w).re))) ∂μN at hlt
    linarith
  have hstage1_lt : (∫ h : ℂ, dimiInstantaneous ρ N₀ h x μN ∂μH) <
      ∫ h : ℂ, bhattacharyyaInstantaneous ρ N₀ h x ∂μH := by
    by_contra hge
    push Not at hge
    have heq : (∫ h : ℂ, (bhattacharyyaInstantaneous ρ N₀ h x -
        dimiInstantaneous ρ N₀ h x μN) ∂μH) = 0 := by
      rw [integral_sub hbhatt_int hdimi_int]
      linarith [integral_mono hdimi_int hbhatt_int hpt_le]
    have hae := (integral_eq_zero_iff_of_nonneg (fun h ↦ sub_nonneg.mpr (hpt_le h))
      (hbhatt_int.sub hdimi_int)).mp heq
    have hae_zero : ∀ᵐ h : ℂ ∂μH, h = 0 := by
      refine hae.mono fun h hh ↦ ?_
      dsimp only [Pi.zero_apply] at hh
      by_contra hne
      linarith [hpt_lt h hne]
    have hvar0 : (∫ h : ℂ, ‖h‖ ^ 2 ∂μH) = 0 :=
      integral_eq_zero_of_ae (hae_zero.mono fun h hh ↦ by simp [hh])
    have hvar1 := InformationTheory.integral_norm_sq_complexGaussian1D (v := 1) zero_le_one
    linarith
  exact lt_of_lt_of_le hstage1_lt hstage2

/-- Unconditional non-vacuity witness inhabiting all standing hypotheses of Proposition 1. -/
theorem proposition1_standing_hypotheses_nonvacuous :
    ∃ (M : ℕ) (paprMax δ : ℝ) (r θ : Fin M → ℝ) (ρ N₀ : ℝ) (μH μN : Measure ℂ),
      2 ≤ M ∧ 1 ≤ paprMax ∧ 0 ≤ δ ∧ δ ≤ Real.pi / 2 ∧
      0 < ρ ∧ ρ < 1 ∧ 0 < N₀ ∧
      IsFeasibleP1 M paprMax δ r θ ∧
      IsZeroMeanComplexNoise μN ∧
      IsProbabilityMeasure μH ∧
      Integrable (fun h : ℂ ↦ ‖h‖ ^ 2) μH :=
  ⟨2, 15, Real.pi / 4, fun _ ↦ 1,
    fun i ↦ if i.val = 0 then -(Real.pi / 4) else Real.pi / 4,
    1 / 2, 1,
    InformationTheory.complexGaussian1D 0 1,
    InformationTheory.complexGaussian1D 0 (2 * (1 / 2) * 1),
    le_rfl, by norm_num, by positivity, by linarith [Real.pi_pos],
    by norm_num, by norm_num, zero_lt_one,
    binary_polar_feasible_witness,
    isZeroMeanComplexNoise_complexGaussian1D _,
    InformationTheory.isProbabilityMeasure_complexGaussian1D 0 1,
    InformationTheory.integrable_norm_sq_complexGaussian1D 0 1⟩

private lemma dimiInstantaneousUnscaled_strict_lt_closedForm_of_pos_secondMoment
    {ρ N₀ v : ℝ} (hρ : 0 < ρ) (hN₀ : 0 < N₀) (hv : 0 < v)
    (μH : Measure ℂ) [IsProbabilityMeasure μH]
    (hH_int : Integrable (fun h : ℂ ↦ ‖h‖ ^ 2) μH)
    (hH_pos : 0 < ∫ h : ℂ, ‖h‖ ^ 2 ∂μH) :
    let r : Fin 2 → ℝ := fun _ ↦ 1
    let θ : Fin 2 → ℝ := fun i ↦ if i.val = 0 then -(Real.pi / 4) else Real.pi / 4
    (∫ h : ℂ, dimiInstantaneousUnscaled ρ N₀ h (polarConstellation r θ)
        (InformationTheory.complexGaussian1D 0 v) ∂μH) <
      closedFormRateBoundUnscaled ρ N₀ (∫ h : ℂ, ‖h‖ ^ 2 ∂μH) (polarConstellation r θ) := by
  dsimp only
  let r : Fin 2 → ℝ := fun _ ↦ 1
  let θ : Fin 2 → ℝ := fun i ↦ if i.val = 0 then -(Real.pi / 4) else Real.pi / 4
  let x : Fin 2 → ℂ := polarConstellation r θ
  let μN : Measure ℂ := InformationTheory.complexGaussian1D 0 v
  have hnoise : IsZeroMeanComplexNoise μN := isZeroMeanComplexNoise_complexGaussian1D v
  have hdimi_int : Integrable (fun h : ℂ ↦ dimiInstantaneousUnscaled ρ N₀ h x μN) μH :=
    integrable_dimiInstantaneousUnscaled (by norm_num) hρ.le hN₀ x μN μH hnoise hH_int
  have hbhatt_int : Integrable (fun h : ℂ ↦ bhattacharyyaInstantaneousUnscaled ρ N₀ h x) μH :=
    integrable_bhattacharyyaInstantaneousUnscaled (by norm_num) hρ.le hN₀ x μH
  have hstage2 : (∫ h : ℂ, bhattacharyyaInstantaneousUnscaled ρ N₀ h x ∂μH) ≤
      closedFormRateBoundUnscaled ρ N₀ (∫ h : ℂ, ‖h‖ ^ 2 ∂μH) x :=
    bhattacharyyaUnscaled_avg_le_closedForm (by norm_num) ρ N₀ x μH hH_int
      (fun k ↦ integrable_bhattacharyyaLogTerm (by norm_num) hρ.le hN₀ x k μH)
  have hx_ne : x 1 - x 0 ≠ 0 := by
    intro h0
    have him := congrArg Complex.im (sub_eq_zero.mp h0)
    simp only [x, r, θ, polarConstellation_apply, polarPoint_def, Fin.val_one, one_ne_zero,
      ↓reduceIte, Fin.val_zero, Complex.ofReal_one, one_mul,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg] at him
    have hsin : 0 < Real.sin (Real.pi / 4) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    linarith
  have hpt_le : ∀ h : ℂ,
      dimiInstantaneousUnscaled ρ N₀ h x μN ≤ bhattacharyyaInstantaneousUnscaled ρ N₀ h x :=
    fun h ↦ dimiInstantaneousUnscaled_le_bhattacharyya (by norm_num) hρ.le N₀ h x μN hnoise
      (fun k ↦ integrable_dimiNoiseIntegrand (by norm_num) hρ.le hN₀ h x k μN hnoise)
  have hpt_lt : ∀ h : ℂ, h ≠ 0 →
      dimiInstantaneousUnscaled ρ N₀ h x μN < bhattacharyyaInstantaneousUnscaled ρ N₀ h x := by
    intro h hh
    obtain ⟨h1, h2⟩ := binary_dimiUnscaled_eq_and_bound_eq hρ.le hN₀ h x μN hnoise
    rw [h1, h2]
    let w : ℂ := ((Real.sqrt ρ / N₀ : ℝ) : ℂ) * star (h * (x 1 - x 0))
    have hw : w ≠ 0 := mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (div_pos (Real.sqrt_pos.mpr hρ) hN₀).ne')
      (star_ne_zero.mpr (mul_ne_zero hh hx_ne))
    have hre_eq : ∀ η : ℂ,
        (Real.sqrt ρ / N₀) * (η * star (h * (x 1 - x 0))).re = (η * w).re := by
      intro η
      have hmul : η * w = ((Real.sqrt ρ / N₀ : ℝ) : ℂ) * (η * star (h * (x 1 - x 0))) := by
        dsimp only [w]; ring
      rw [hmul, Complex.re_ofReal_mul]
    have hint_eq : (∫ η : ℂ,
        (Real.logb 2 (1 + Real.exp (-((ρ * ‖h‖ ^ 2 * ‖x 0 - x 1‖ ^ 2) / (2 * N₀)) +
            (Real.sqrt ρ / N₀) * (η * star (h * (x 1 - x 0))).re)) +
          Real.logb 2 (1 + Real.exp (-((ρ * ‖h‖ ^ 2 * ‖x 0 - x 1‖ ^ 2) / (2 * N₀)) -
            (Real.sqrt ρ / N₀) * (η * star (h * (x 1 - x 0))).re))) ∂μN) =
        ∫ η : ℂ,
          (Real.logb 2 (1 + Real.exp (-((ρ * ‖h‖ ^ 2 * ‖x 0 - x 1‖ ^ 2) / (2 * N₀)) +
              (η * w).re)) +
            Real.logb 2 (1 + Real.exp (-((ρ * ‖h‖ ^ 2 * ‖x 0 - x 1‖ ^ 2) / (2 * N₀)) -
              (η * w).re))) ∂μN :=
      integral_congr_ae (Filter.Eventually.of_forall fun η ↦ by dsimp only; rw [hre_eq η])
    rw [hint_eq]
    have hlt := two_mul_logb_lt_integral_complexGaussian1D
      ((ρ * ‖h‖ ^ 2 * ‖x 0 - x 1‖ ^ 2) / (2 * N₀)) hw hv
    change 2 * Real.logb 2 (1 + Real.exp (-((ρ * ‖h‖ ^ 2 * ‖x 0 - x 1‖ ^ 2) / (2 * N₀)))) <
        ∫ η : ℂ, (Real.logb 2 (1 + Real.exp (-((ρ * ‖h‖ ^ 2 * ‖x 0 - x 1‖ ^ 2) /
          (2 * N₀)) + (η * w).re)) + Real.logb 2 (1 + Real.exp (-((ρ * ‖h‖ ^ 2 *
          ‖x 0 - x 1‖ ^ 2) / (2 * N₀)) - (η * w).re))) ∂μN at hlt
    linarith
  have hstage1_lt : (∫ h : ℂ, dimiInstantaneousUnscaled ρ N₀ h x μN ∂μH) <
      ∫ h : ℂ, bhattacharyyaInstantaneousUnscaled ρ N₀ h x ∂μH := by
    by_contra hge
    push Not at hge
    have heq : (∫ h : ℂ, (bhattacharyyaInstantaneousUnscaled ρ N₀ h x -
        dimiInstantaneousUnscaled ρ N₀ h x μN) ∂μH) = 0 := by
      rw [integral_sub hbhatt_int hdimi_int]
      linarith [integral_mono hdimi_int hbhatt_int hpt_le]
    have hae := (integral_eq_zero_iff_of_nonneg (fun h ↦ sub_nonneg.mpr (hpt_le h))
      (hbhatt_int.sub hdimi_int)).mp heq
    have hae_zero : ∀ᵐ h : ℂ ∂μH, h = 0 := by
      refine hae.mono fun h hh ↦ ?_
      dsimp only [Pi.zero_apply] at hh
      by_contra hne
      linarith [hpt_lt h hne]
    have hvar0 : (∫ h : ℂ, ‖h‖ ^ 2 ∂μH) = 0 :=
      integral_eq_zero_of_ae (hae_zero.mono fun h hh ↦ by simp [hh])
    linarith
  exact lt_of_lt_of_le hstage1_lt hstage2

private lemma dimiInstantaneous_strict_lt_closedForm_of_pos_secondMoment
    {ρ N₀ : ℝ} (hρ : 0 < ρ) (hN₀ : 0 < N₀)
    (μH : Measure ℂ) [IsProbabilityMeasure μH]
    (hH_int : Integrable (fun h : ℂ ↦ ‖h‖ ^ 2) μH)
    (hH_pos : 0 < ∫ h : ℂ, ‖h‖ ^ 2 ∂μH) :
    let r : Fin 2 → ℝ := fun _ ↦ 1
    let θ : Fin 2 → ℝ := fun i ↦ if i.val = 0 then -(Real.pi / 4) else Real.pi / 4
    (∫ h : ℂ, dimiInstantaneous ρ N₀ h (polarConstellation r θ)
        (InformationTheory.complexGaussian1D 0 (2 * ρ * N₀)) ∂μH) <
      closedFormRateBound ρ N₀ (∫ h : ℂ, ‖h‖ ^ 2 ∂μH) (polarConstellation r θ) := by
  dsimp only
  let r : Fin 2 → ℝ := fun _ ↦ 1
  let θ : Fin 2 → ℝ := fun i ↦ if i.val = 0 then -(Real.pi / 4) else Real.pi / 4
  have heq : (fun h : ℂ ↦ dimiInstantaneous ρ N₀ h (polarConstellation r θ)
        (InformationTheory.complexGaussian1D 0 (2 * ρ * N₀))) =
      fun h : ℂ ↦ dimiInstantaneousUnscaled ρ (ρ * N₀) h (polarConstellation r θ)
        (InformationTheory.complexGaussian1D 0 (2 * ρ * N₀)) :=
    funext fun h ↦ dimiInstantaneous_eq_unscaled ρ N₀ h _ _
  rw [heq, closedFormRateBound_def]
  exact dimiInstantaneousUnscaled_strict_lt_closedForm_of_pos_secondMoment
    hρ (mul_pos hρ hN₀) (by positivity) μH hH_int hH_pos

/-- **Full averaged disproof of Proposition 1 in the unscaled normalization** (`2 N₀`,
`Appendix_A.tex` / `System_model.tex:97`). -/
theorem proposition1_lower_bound_disproof_unscaled :
    let M := 2; let paprMax : ℝ := 15; let δ : ℝ := Real.pi / 4
    let r : Fin 2 → ℝ := fun _ ↦ 1
    let θ : Fin 2 → ℝ := fun i ↦ if i.val = 0 then -(Real.pi / 4) else Real.pi / 4
    let ρ : ℝ := 1 / 2; let N₀ : ℝ := 1
    let μH : Measure ℂ := InformationTheory.complexGaussian1D 0 1
    let μN : Measure ℂ := InformationTheory.complexGaussian1D 0 (2 * N₀)
    IsFeasibleP1 M paprMax δ r θ ∧
      (∫ h : ℂ, dimiInstantaneousUnscaled ρ N₀ h (polarConstellation r θ) μN ∂μH) <
        closedFormRateBoundUnscaled ρ N₀ (∫ h : ℂ, ‖h‖ ^ 2 ∂μH) (polarConstellation r θ) := by
  dsimp only
  refine ⟨binary_polar_feasible_witness, ?_⟩
  have hvar : ∫ h : ℂ, ‖h‖ ^ 2 ∂(InformationTheory.complexGaussian1D 0 1) = 1 :=
    InformationTheory.integral_norm_sq_complexGaussian1D (v := 1) zero_le_one
  exact dimiInstantaneousUnscaled_strict_lt_closedForm_of_pos_secondMoment
    (ρ := 1 / 2) (N₀ := 1) (v := 2 * 1) (by norm_num) zero_lt_one (by norm_num)
    (InformationTheory.complexGaussian1D 0 1)
    (InformationTheory.integrable_norm_sq_complexGaussian1D 0 1)
    (by linarith)

/-- **Full averaged disproof of Proposition 1 under the fixed-port fluid-antenna channel measure**
`(faChannelMeasure N W).map (fun h ↦ h f)` for all `N ≥ 1`, `W : ℝ`, and `f : Fin N`. -/
theorem proposition1_lower_bound_disproof_fixedPort_faChannel
    (N : ℕ) (W : ℝ) (f : Fin N) :
    let M := 2; let paprMax : ℝ := 15; let δ : ℝ := Real.pi / 4
    let r : Fin 2 → ℝ := fun _ ↦ 1
    let θ : Fin 2 → ℝ := fun i ↦ if i.val = 0 then -(Real.pi / 4) else Real.pi / 4
    let ρ : ℝ := 1 / 2; let N₀ : ℝ := 1
    let μH : Measure ℂ := (faChannelMeasure N W).map (fun h ↦ h f)
    let μN : Measure ℂ := InformationTheory.complexGaussian1D 0 (2 * ρ * N₀)
    IsFeasibleP1 M paprMax δ r θ ∧
      (∫ h : ℂ, dimiInstantaneous ρ N₀ h (polarConstellation r θ) μN ∂μH) <
        closedFormRateBound ρ N₀ (∫ h : ℂ, ‖h‖ ^ 2 ∂μH) (polarConstellation r θ) := by
  dsimp only
  rw [map_eval_faChannelMeasure N W f]
  exact proposition1_lower_bound_disproof

/-- **Full averaged disproof of Proposition 1 under the best-port fluid-antenna channel measure**
`(faChannelMeasure N W).map bestPortChannel` for all `N ≥ 1` and `W : ℝ`. -/
theorem proposition1_lower_bound_disproof_bestPort_faChannel
    (N : ℕ) [NeZero N] (W : ℝ) :
    let M := 2; let paprMax : ℝ := 15; let δ : ℝ := Real.pi / 4
    let r : Fin 2 → ℝ := fun _ ↦ 1
    let θ : Fin 2 → ℝ := fun i ↦ if i.val = 0 then -(Real.pi / 4) else Real.pi / 4
    let ρ : ℝ := 1 / 2; let N₀ : ℝ := 1
    let μH : Measure ℂ := (faChannelMeasure N W).map bestPortChannel
    let μN : Measure ℂ := InformationTheory.complexGaussian1D 0 (2 * ρ * N₀)
    IsFeasibleP1 M paprMax δ r θ ∧
      (∫ h : ℂ, dimiInstantaneous ρ N₀ h (polarConstellation r θ) μN ∂μH) <
        closedFormRateBound ρ N₀ (∫ h : ℂ, ‖h‖ ^ 2 ∂μH) (polarConstellation r θ) := by
  dsimp only
  refine ⟨binary_polar_feasible_witness, ?_⟩
  have hprob_fa : IsProbabilityMeasure (faChannelMeasure N W) := by
    rw [faChannelMeasure_def]
    infer_instance
  have hmeas : AEMeasurable (bestPortChannel (N := N)) (faChannelMeasure N W) :=
    (measurable_bestPortChannel N).aemeasurable
  have : IsProbabilityMeasure ((faChannelMeasure N W).map bestPortChannel) :=
    (Measure.isProbabilityMeasure_map_iff hmeas).mpr hprob_fa
  have hH_int : Integrable (fun h : ℂ ↦ ‖h‖ ^ 2)
      ((faChannelMeasure N W).map bestPortChannel) :=
    (integrable_map_measure (by fun_prop : Continuous fun z : ℂ ↦ ‖z‖ ^ 2).aestronglyMeasurable
      hmeas).mpr (integrable_norm_pow_bestPortChannel_faChannelMeasure N W 2)
  have hH_pos : 0 < ∫ h : ℂ, ‖h‖ ^ 2 ∂((faChannelMeasure N W).map bestPortChannel) := by
    have heq : (∫ h : ℂ, ‖h‖ ^ 2 ∂((faChannelMeasure N W).map bestPortChannel)) =
        ∫ h : Fin N → ℂ, ‖bestPortChannel h‖ ^ 2 ∂(faChannelMeasure N W) :=
      integral_map hmeas (by fun_prop)
    have h1 : (1 : ℝ) ≤ ∫ h : Fin N → ℂ, ‖bestPortChannel h‖ ^ 2 ∂(faChannelMeasure N W) := by
      calc (1 : ℝ) = ∫ h : Fin N → ℂ, ‖h 0‖ ^ 2 ∂(faChannelMeasure N W) :=
            (integral_norm_sq_eval_faChannelMeasure N W 0).symm
        _ ≤ ∫ h : Fin N → ℂ, ‖bestPortChannel h‖ ^ 2 ∂(faChannelMeasure N W) :=
            integral_fixedPort_sq_le_bestPort_faChannel W 0
    linarith
  exact dimiInstantaneous_strict_lt_closedForm_of_pos_secondMoment
    (ρ := 1 / 2) (N₀ := 1) (by norm_num) zero_lt_one
    ((faChannelMeasure N W).map bestPortChannel) hH_int hH_pos

end Papers.arxiv_2509_07610
