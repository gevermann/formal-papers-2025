module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayesha Javed, Koondanibha Mitra, Iuliu
   Sorin Pop, "Robust, fast, and adaptive splitting schemes for nonlinear doubly-degenerate
   diffusion equations", arXiv:2508.07420 (v1), https://arxiv.org/abs/2508.07420v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07420.Defs
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

/-!
# Adaptive Estimation of Linearization Error (`arXiv:2508.07420`, §4)

This module formalizes Section 4 of Javed, Mitra, and Pop (`arXiv:2508.07420v1`) under standard
Lean axioms: the nonlinear residual operator on $\mathcal{V} = L^2(\Omega) \times H^1_0(\Omega)$,
the coercive bilinear form $\mathcal{B}_n^i$ and iteration norms $\|\cdot\|_{\pm 1, i}$,
Lax–Milgram well-posedness and equivalence of Problem 3 with Problem 2 (Lemma 4.2), equivalence
between linearization error and dual residual norm (Lemma 4.3), computable two-sided a posteriori
bounds for an M-scheme step (Theorem 4.4), and the $M$-Adaptive algorithm (Algorithm 1).

## Main declarations

* `Papers.arxiv_2508_07420.residualFunctional`, `residualFunctional_eq_zero_iff`: Definition 4.1.
* `Papers.arxiv_2508_07420.iterBilinearForm`, `isCoercive_iterBilinearForm`, `iterNorm`,
  `iterDualNorm`, `abs_iterBilinearForm_le_iterNorm`: $\mathcal{B}_n^i$ and $\|\cdot\|_{\pm 1, i}$.
* `Papers.arxiv_2508_07420.IsAltLinearizedSolution`, `existsUnique_altLinearizedSolution`,
  `isAltLinearizedSolution_iff_isLinearizedWeakSolution`: Problem 3 and Lemma 4.2.
* `Papers.arxiv_2508_07420.linErr`, `linErr_equiv_iterDualNorm_residual`,
  `tendsto_residualFunctional_iff_tendsto_linErr`: Lemma 4.3.
* `Papers.arxiv_2508_07420.linEtaPlus`, `linEtaMinus`, `linEstimator`,
  `a_posteriori_linErr_bounds`: Theorem 4.4.
* `Papers.arxiv_2508_07420.mAdaptiveExponents`, `selectAdaptiveM`, `MAdaptiveIterate`,
  `mAdaptiveStep`, `mAdaptive_next_linErr_le_of_break`: Algorithm 1.

## Source correspondence

* `main.tex:1374-1548` in `arXiv:2508.07420v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_07420

open Bornology Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ENNReal NNReal RealInnerProductSpace

section WeightHelpers

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {c M c_b M_b c_B M_B : ℝ} {L L_b L_B : EuclideanSpace ℝ (Fin d) → ℝ}

private lemma vS_zero' : vS (0 : VSpace Ω) = 0 := rfl
private lemma vW_zero' : vW (0 : VSpace Ω) = 0 := rfl
private lemma vS_neg' (v : VSpace Ω) : vS (-v) = -vS v := rfl
private lemma vW_neg' (v : VSpace Ω) : vW (-v) = -vW v := rfl
private lemma vS_sub' (u v : VSpace Ω) : vS (u - v) = vS u - vS v := rfl
private lemma vW_sub' (u v : VSpace Ω) : vW (u - v) = vW u - vW v := rfl

private lemma mulWeightL2_zero_of_pos (hL : IsPosBoundedWeight Ω c M L) :
    mulWeightL2 (Ω := Ω) L 0 = 0 := by simpa using mulWeightL2_sub hL 0 0

private lemma mulWeightL2_add (hL : IsPosBoundedWeight Ω c M L) (s₁ s₂ : L2Space Ω) :
    mulWeightL2 L (s₁ + s₂) = mulWeightL2 L s₁ + mulWeightL2 L s₂ := by
  rw [← sub_neg_eq_add, mulWeightL2_sub hL, ← zero_sub, mulWeightL2_sub hL,
    mulWeightL2_zero_of_pos hL]; abel

private lemma mulWeightL2_smul (hL : IsPosBoundedWeight Ω c M L) (a : ℝ) (s : L2Space Ω) :
    mulWeightL2 L (a • s) = a • mulWeightL2 L s := by
  ext1; filter_upwards [coeFn_mulWeightL2 hL (a • s), Lp.coeFn_smul a s,
    coeFn_mulWeightL2 hL s, Lp.coeFn_smul a (mulWeightL2 L s)] with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h4, Pi.smul_apply, h3, smul_eq_mul, smul_eq_mul]; ring

private lemma mulWeightL2_eq_zero_iff (hL : IsPosBoundedWeight Ω c M L) (s : L2Space Ω) :
    mulWeightL2 L s = 0 ↔ s = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hs ↦ hs ▸ mulWeightL2_zero_of_pos hL⟩
  ext1; filter_upwards [coeFn_mulWeightL2 hL s, hL.ae_mem_Icc,
    Lp.coeFn_zero ℝ 2 (DomainMeasure Ω)] with x hx hmem hz
  have hval : (mulWeightL2 L s : _ → ℝ) x = 0 := by rw [h0, hz, Pi.zero_apply]
  rw [hx] at hval; rw [hz, Pi.zero_apply]
  exact (mul_eq_zero.mp hval).resolve_left (hL.c_pos.trans_le hmem.1).ne'

private noncomputable def mulWeightL2CLM (L : EuclideanSpace ℝ (Fin d) → ℝ) :
    L2Space Ω →L[ℝ] L2Space Ω := by
  classical
  exact if h : ∃ c M : ℝ, IsPosBoundedWeight Ω c M L then
    LinearMap.mkContinuous
      { toFun := mulWeightL2 L, map_add' := mulWeightL2_add h.choose_spec.choose_spec,
        map_smul' := mulWeightL2_smul h.choose_spec.choose_spec }
      h.choose_spec.choose (norm_mulWeightL2_le h.choose_spec.choose_spec)
  else 0

private lemma mulWeightL2CLM_apply (hL : IsPosBoundedWeight Ω c M L) (s : L2Space Ω) :
    mulWeightL2CLM L s = mulWeightL2 L s := by
  unfold mulWeightL2CLM
  rw [dite_eq_left_of_eq_true (eq_true (⟨c, M, hL⟩ : ∃ c' M', IsPosBoundedWeight Ω c' M' L))]; rfl

private lemma inner_mulWeightL2_symm (hL : IsPosBoundedWeight Ω c M L) (s₁ s₂ : L2Space Ω) :
    ⟪mulWeightL2 L s₁, s₂⟫_ℝ = ⟪mulWeightL2 L s₂, s₁⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_mulWeightL2 hL s₁, coeFn_mulWeightL2 hL s₂] with x h1 h2
  simp only [RCLike.inner_apply, conj_trivial, h1, h2]; ring

private lemma inner_mulWeightL2_comp_eq_integral (hLb : IsPosBoundedWeight Ω c_b M_b L_b)
    (hLB : IsPosBoundedWeight Ω c_B M_B L_B) (s : L2Space Ω) :
    ⟪mulWeightL2 L_b (mulWeightL2 L_B s), s⟫_ℝ =
      ∫ x, L_b x * L_B x * (s x) ^ 2 ∂DomainMeasure Ω := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_mulWeightL2 hLb (mulWeightL2 L_B s), coeFn_mulWeightL2 hLB s] with x h1 h2
  simp only [RCLike.inner_apply, conj_trivial, h1, h2]; ring

private lemma integral_sq_eq_norm_sq (s : L2Space Ω) :
    ∫ x, (s x) ^ 2 ∂DomainMeasure Ω = ‖s‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [sq])

private lemma integral_mul_weights_sq_bounds (hLb : IsPosBoundedWeight Ω c_b M_b L_b)
    (hLB : IsPosBoundedWeight Ω c_B M_B L_B) (s : L2Space Ω) :
    c_b * c_B * ‖s‖ ^ 2 ≤ ∫ x, L_b x * L_B x * (s x) ^ 2 ∂DomainMeasure Ω ∧
      ∫ x, L_b x * L_B x * (s x) ^ 2 ∂DomainMeasure Ω ≤ M_b * M_B * ‖s‖ ^ 2 := by
  have hs2 : Integrable (fun x ↦ (s x) ^ 2) (DomainMeasure Ω) := by
    simpa [sq] using L2.integrable_inner (𝕜 := ℝ) s s
  have hw : Integrable (fun x ↦ L_b x * L_B x * (s x) ^ 2) (DomainMeasure Ω) := by
    refine (L2.integrable_inner (𝕜 := ℝ) (mulWeightL2 L_b (mulWeightL2 L_B s)) s).congr ?_
    filter_upwards [coeFn_mulWeightL2 hLb (mulWeightL2 L_B s), coeFn_mulWeightL2 hLB s] with x h1 h2
    simp only [RCLike.inner_apply, conj_trivial, h1, h2]; ring
  rw [← integral_sq_eq_norm_sq s, ← integral_const_mul, ← integral_const_mul]
  refine ⟨integral_mono_ae (hs2.const_mul _) hw ?_, integral_mono_ae hw (hs2.const_mul _) ?_⟩
  · filter_upwards [hLb.ae_mem_Icc, hLB.ae_mem_Icc] with x hb hB
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hb.1 hB.1 hLB.c_pos.le (hLb.c_pos.le.trans hb.1)) (sq_nonneg _)
  · filter_upwards [hLb.ae_mem_Icc, hLB.ae_mem_Icc] with x hb hB
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hb.2 hB.2 (hLB.c_pos.le.trans hB.1) (hLb.c_pos.le.trans hLb.c_le_M)) (sq_nonneg _)

private lemma isPosBoundedWeight_sqrt_div (h₁ : IsPosBoundedWeight Ω c_b M_b L_b)
    (h₂ : IsPosBoundedWeight Ω c_B M_B L_B) :
    IsPosBoundedWeight Ω (Real.sqrt (c_b / M_B)) (Real.sqrt (M_b / c_B))
      (fun x ↦ Real.sqrt (L_b x / L_B x)) :=
  ⟨Real.sqrt_pos.mpr (div_pos h₁.c_pos (h₂.c_pos.trans_le h₂.c_le_M)),
    Real.sqrt_le_sqrt (div_le_div₀ (h₁.c_pos.le.trans h₁.c_le_M) h₁.c_le_M h₂.c_pos h₂.c_le_M),
    Real.continuous_sqrt.comp_aestronglyMeasurable
      (h₁.aestronglyMeasurable.div₀ h₂.aestronglyMeasurable), by
    filter_upwards [h₁.ae_mem_Icc, h₂.ae_mem_Icc] with x hx₁ hx₂
    exact ⟨Real.sqrt_le_sqrt (div_le_div₀ (h₁.c_pos.le.trans hx₁.1) hx₁.1
      (h₂.c_pos.trans_le hx₂.1) hx₂.2),
      Real.sqrt_le_sqrt (div_le_div₀ (h₁.c_pos.le.trans h₁.c_le_M) hx₁.2 h₂.c_pos hx₂.1)⟩⟩

private lemma isPosBoundedWeight_sqrt_mul (h₁ : IsPosBoundedWeight Ω c_b M_b L_b)
    (h₂ : IsPosBoundedWeight Ω c_B M_B L_B) :
    IsPosBoundedWeight Ω (Real.sqrt (c_b * c_B)) (Real.sqrt (M_b * M_B))
      (fun x ↦ Real.sqrt (L_b x * L_B x)) :=
  ⟨Real.sqrt_pos.mpr (mul_pos h₁.c_pos h₂.c_pos),
    Real.sqrt_le_sqrt (mul_le_mul h₁.c_le_M h₂.c_le_M h₂.c_pos.le (h₁.c_pos.le.trans h₁.c_le_M)),
    Real.continuous_sqrt.comp_aestronglyMeasurable
      (h₁.aestronglyMeasurable.mul h₂.aestronglyMeasurable), by
    filter_upwards [h₁.ae_mem_Icc, h₂.ae_mem_Icc] with x hx₁ hx₂
    exact ⟨Real.sqrt_le_sqrt (mul_le_mul hx₁.1 hx₂.1 h₂.c_pos.le (h₁.c_pos.le.trans hx₁.1)),
      Real.sqrt_le_sqrt (mul_le_mul hx₁.2 hx₂.2 (h₂.c_pos.le.trans hx₂.1)
        (h₁.c_pos.le.trans h₁.c_le_M))⟩⟩

end WeightHelpers

/-! ### Section 4.1: Residual Operator and Zero-Residual Characterization -/

section Residual

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {c_b M_b : ℝ}
  {L_b : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Nonlinear residual functional $\mathcal{R}_n^i(s, w) \in \mathcal{V}^*$ (`def:residual`). -/
noncomputable def residualFunctional (b B : ℝ → ℝ) (F : ℝ → EuclideanSpace ℝ (Fin d))
    (f : HMinusOneSpace Ω) (uPrev : L2Space Ω) (L_b : EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : ℝ) (sw : VSpace Ω) : StrongDual ℝ (VSpace Ω) :=
  (innerSL ℝ (liftL2Scalar b (vS sw) - uPrev)).comp (h10ValueL.comp vWL) +
    τ • (innerSL ℝ (h10Grad (vW sw))).comp (h10GradL.comp vWL) -
    τ • (innerSL ℝ (liftL2Vec (fun r ↦ F (b r)) (vS sw))).comp (h10GradL.comp vWL) -
    τ • f.comp vWL +
    (innerSL ℝ (mulWeightL2 L_b (liftL2Scalar B (vS sw) - h10Value (vW sw)))).comp vSL

@[simp]
theorem residualFunctional_apply (b B : ℝ → ℝ) (F : ℝ → EuclideanSpace ℝ (Fin d))
    (f : HMinusOneSpace Ω) (uPrev : L2Space Ω) (L_b : EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : ℝ) (sw ψφ : VSpace Ω) :
    residualFunctional b B F f uPrev L_b τ sw ψφ =
      ⟪liftL2Scalar b (vS sw) - uPrev, h10Value (vW ψφ)⟫_ℝ +
        τ * ⟪h10Grad (vW sw), h10Grad (vW ψφ)⟫_ℝ -
        τ * ⟪liftL2Vec (fun r ↦ F (b r)) (vS sw), h10Grad (vW ψφ)⟫_ℝ - τ * f (vW ψφ) +
        ⟪mulWeightL2 L_b (liftL2Scalar B (vS sw) - h10Value (vW sw)), vS ψφ⟫_ℝ := by
  unfold residualFunctional
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, h10ValueL_apply, h10GradL_apply, vSL_apply, vWL_apply, smul_eq_mul]

/-- Zero-residual characterization (`main.tex:1392`): for $\tau > 0$, $\mathcal{R}_n^i(s, w) = 0$
in $\mathcal{V}^*$ iff $(s, b(s), w)$ solves the time-discrete implicit Euler step. -/
theorem residualFunctional_eq_zero_iff (hLb : IsPosBoundedWeight Ω c_b M_b L_b) (b B : ℝ → ℝ)
    (F : ℝ → EuclideanSpace ℝ (Fin d)) (f : HMinusOneSpace Ω) (uPrev : L2Space Ω)
    {τ : ℝ} (hτ : 0 < τ) (sw : VSpace Ω) :
    residualFunctional b B F f uPrev L_b τ sw = 0 ↔
      IsTimeDiscreteWeakSolution b B F f uPrev τ
        (mkZ (vS sw) (liftL2Scalar b (vS sw)) (vW sw)) := by
  rw [isTimeDiscreteWeakSolution_iff (Ω := Ω)]; have hτ' : τ ≠ 0 := hτ.ne'
  refine ⟨fun hR ↦ ?_, fun ⟨h1, _, h3⟩ ↦ ?_⟩
  · have hm0 : mulWeightL2 L_b (liftL2Scalar B (vS sw) - h10Value (vW sw)) = 0 :=
      ext_inner_right ℝ fun ψ ↦ by
        rw [inner_zero_left]; simpa using ContinuousLinearMap.ext_iff.mp hR (mkV ψ 0)
    have hw_eq : h10Value (vW sw) = liftL2Scalar B (vS sw) :=
      (sub_eq_zero.mp ((mulWeightL2_eq_zero_iff hLb _).mp hm0)).symm
    refine ⟨fun φ ↦ ?_, fun _ ↦ rfl, fun ψ ↦ by simp [hw_eq]⟩
    have hφ := ContinuousLinearMap.ext_iff.mp hR (mkV 0 φ)
    simp only [residualFunctional_apply, vS_mkV, vW_mkV, zero_apply, inner_zero_right,
      add_zero] at hφ
    simp only [zS_mkZ, zU_mkZ, zW_mkZ, real_inner_smul_left]; field_simp at hφ ⊢; linarith
  · ext ψφ
    have hw_eq : liftL2Scalar B (vS sw) - h10Value (vW sw) = 0 :=
      sub_eq_zero.mpr (ext_inner_right ℝ fun ψ ↦ by simpa using h3 ψ).symm
    have hφ := h1 (vW ψφ); simp only [zS_mkZ, zU_mkZ, zW_mkZ, real_inner_smul_left] at hφ
    simp only [residualFunctional_apply, zero_apply, hw_eq, mulWeightL2_zero_of_pos hLb,
      inner_zero_left, add_zero]; field_simp at hφ; linarith

/-- Any weak solution $z_n$ of Problem 1 has vanishing residual at $(s_n, w_n)$. -/
theorem residualFunctional_eq_zero_of_isTimeDiscreteWeakSolution
    (hLb : IsPosBoundedWeight Ω c_b M_b L_b) {b B : ℝ → ℝ} {F : ℝ → EuclideanSpace ℝ (Fin d)}
    {f : HMinusOneSpace Ω} {uPrev : L2Space Ω} {τ : ℝ} (hτ : 0 < τ) {z : ZSpace Ω}
    (hz : IsTimeDiscreteWeakSolution b B F f uPrev τ z) :
    residualFunctional b B F f uPrev L_b τ (mkV (zS z) (zW z)) = 0 := by
  rw [residualFunctional_eq_zero_iff hLb b B F f uPrev hτ]; simpa [← hz.zU_eq] using hz

end Residual

/-! ### Section 4.2: Bilinear Form $\mathcal{B}_n^i$, Iteration Norms, and Equivalence -/

section RealLipHelper

/-- Explicit positive continuity constant $L_{\mathcal{B}, n}^i > 0$ for $\mathcal{B}_n^i$. -/
noncomputable def iterBilinearLipConst (c_b M_b c_B M_B τ h_Ω : ℝ) : ℝ :=
  1 + M_b * M_B / (c_b * c_B) + 2 * M_b * h_Ω / (Real.sqrt (c_b * c_B) * Real.sqrt τ)

theorem iterBilinearLipConst_pos {c_b M_b c_B M_B τ h_Ω : ℝ} (hcb : 0 < c_b) (hMb : c_b ≤ M_b)
    (hcB : 0 < c_B) (hMB : c_B ≤ M_B) (hτ : 0 < τ) (hh : 0 ≤ h_Ω) :
    0 < iterBilinearLipConst c_b M_b c_B M_B τ h_Ω := by
  unfold iterBilinearLipConst
  have : 0 ≤ M_b := hcb.le.trans hMb; have : 0 ≤ M_B := hcB.le.trans hMB; positivity

private lemma bilinear_quad_bound {t₁ t₂ t₃ t₄ M_b M_B c_b c_B τ h_Ω N₁ N₂ s₁ g₁ w₁ s₂ g₂ w₂ : ℝ}
    (hcb : 0 < c_b) (hMb : c_b ≤ M_b) (hcB : 0 < c_B) (hMB : c_B ≤ M_B) (hτ : 0 < τ)
    (hh : 0 ≤ h_Ω) (hN₁ : 0 ≤ N₁) (hs₂0 : 0 ≤ s₂) (hg₂0 : 0 ≤ g₂) (hw₂0 : 0 ≤ w₂)
    (hs₁ : Real.sqrt (c_b * c_B) * s₁ ≤ N₁) (hg₁ : Real.sqrt τ * g₁ ≤ N₁)
    (hw₁ : Real.sqrt τ * w₁ ≤ h_Ω * N₁) (hs₂ : Real.sqrt (c_b * c_B) * s₂ ≤ N₂)
    (hg₂ : Real.sqrt τ * g₂ ≤ N₂) (hw₂ : Real.sqrt τ * w₂ ≤ h_Ω * N₂)
    (ht₁ : |t₁| ≤ M_b * s₁ * w₂) (ht₂ : |t₂| ≤ τ * (g₁ * g₂))
    (ht₃ : |t₃| ≤ M_b * M_B * s₁ * s₂) (ht₄ : |t₄| ≤ M_b * w₁ * s₂) :
    |(t₁ + t₂) + (t₃ - t₄)| ≤ iterBilinearLipConst c_b M_b c_B M_B τ h_Ω * N₁ * N₂ := by
  have hc : 0 < c_b * c_B := mul_pos hcb hcB
  have hsc : 0 < Real.sqrt (c_b * c_B) := Real.sqrt_pos.mpr hc
  have hsτ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hMb0 : 0 ≤ M_b := hcb.le.trans hMb; have hMB0 : 0 ≤ M_B := hcB.le.trans hMB
  have hb₁ : |t₁| ≤ M_b * h_Ω / (Real.sqrt (c_b * c_B) * Real.sqrt τ) * N₁ * N₂ := by
    refine ht₁.trans ?_; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hsc hsτ)]
    have hm := mul_le_mul hs₁ hw₂ (mul_nonneg hsτ.le hw₂0) hN₁; nlinarith
  have hb₂ : |t₂| ≤ N₁ * N₂ := by
    have hsq : τ * (g₁ * g₂) = (Real.sqrt τ * g₁) * (Real.sqrt τ * g₂) := by
      calc τ * (g₁ * g₂)
          = (Real.sqrt τ * Real.sqrt τ) * (g₁ * g₂) := by rw [Real.mul_self_sqrt hτ.le]
        _ = (Real.sqrt τ * g₁) * (Real.sqrt τ * g₂) := by ring
    exact ht₂.trans (hsq ▸ mul_le_mul hg₁ hg₂ (mul_nonneg hsτ.le hg₂0) hN₁)
  have hb₃ : |t₃| ≤ M_b * M_B / (c_b * c_B) * N₁ * N₂ := by
    refine ht₃.trans ?_; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc]
    have hm := mul_le_mul hs₁ hs₂ (mul_nonneg hsc.le hs₂0) hN₁
    have hsq : M_b * M_B * s₁ * s₂ * (c_b * c_B) =
        M_b * M_B * ((Real.sqrt (c_b * c_B) * s₁) * (Real.sqrt (c_b * c_B) * s₂)) := by
      calc M_b * M_B * s₁ * s₂ * (c_b * c_B) = M_b * M_B * s₁ * s₂ *
            (Real.sqrt (c_b * c_B) * Real.sqrt (c_b * c_B)) := by rw [Real.mul_self_sqrt hc.le]
        _ = M_b * M_B * ((Real.sqrt (c_b * c_B) * s₁) * (Real.sqrt (c_b * c_B) * s₂)) := by ring
    exact hsq ▸ (mul_le_mul_of_nonneg_left hm (mul_nonneg hMb0 hMB0)).trans_eq (by ring)
  have hb₄ : |t₄| ≤ M_b * h_Ω / (Real.sqrt (c_b * c_B) * Real.sqrt τ) * N₁ * N₂ := by
    refine ht₄.trans ?_; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hsc hsτ)]
    have hm := mul_le_mul hw₁ hs₂ (mul_nonneg hsc.le hs₂0) (mul_nonneg hh hN₁); nlinarith
  have hsum : (M_b * h_Ω / (Real.sqrt (c_b * c_B) * Real.sqrt τ) * N₁ * N₂ + N₁ * N₂) +
      (M_b * M_B / (c_b * c_B) * N₁ * N₂ +
        M_b * h_Ω / (Real.sqrt (c_b * c_B) * Real.sqrt τ) * N₁ * N₂) =
      iterBilinearLipConst c_b M_b c_B M_B τ h_Ω * N₁ * N₂ := by
    unfold iterBilinearLipConst; ring
  linarith [abs_add_le (t₁ + t₂) (t₃ - t₄), abs_add_le t₁ t₂, abs_sub t₃ t₄, hb₁, hb₂, hb₃, hb₄,
    hsum]

end RealLipHelper

section BilinearFormBase

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {c_b M_b c_B M_B : ℝ}
  {L_b L_B : EuclideanSpace ℝ (Fin d) → ℝ}

private noncomputable def innerBilin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A C : VSpace Ω →L[ℝ] E) : VSpace Ω →L[ℝ] VSpace Ω →L[ℝ] ℝ :=
  (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).bilinearComp A C

private lemma innerBilin_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A C : VSpace Ω →L[ℝ] E) (sw ψφ : VSpace Ω) : innerBilin A C sw ψφ = ⟪A sw, C ψφ⟫_ℝ := by
  unfold innerBilin; rw [ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]

/-- Continuous iteration-dependent bilinear form $\mathcal{B}_n^i : \mathcal{V} \times \mathcal{V}
\to \mathbb{R}$ (`eq:ip`). -/
noncomputable def iterBilinearForm (L_b L_B : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ) :
    VSpace Ω →L[ℝ] VSpace Ω →L[ℝ] ℝ :=
  innerBilin ((mulWeightL2CLM (Ω := Ω) L_b).comp vSL) (h10ValueL.comp vWL) +
    τ • innerBilin ((h10GradL (Ω := Ω)).comp vWL) (h10GradL.comp vWL) +
    innerBilin ((mulWeightL2CLM (Ω := Ω) L_b).comp
      ((mulWeightL2CLM (Ω := Ω) L_B).comp vSL - h10ValueL.comp vWL)) vSL

theorem iterBilinearForm_apply (hLb : IsPosBoundedWeight Ω c_b M_b L_b)
    (hLB : IsPosBoundedWeight Ω c_B M_B L_B) (τ : ℝ) (sw ψφ : VSpace Ω) :
    iterBilinearForm L_b L_B τ sw ψφ =
      ⟪mulWeightL2 L_b (vS sw), h10Value (vW ψφ)⟫_ℝ + τ * ⟪h10Grad (vW sw), h10Grad (vW ψφ)⟫_ℝ +
        ⟪mulWeightL2 L_b (mulWeightL2 L_B (vS sw) - h10Value (vW sw)), vS ψφ⟫_ℝ := by
  unfold iterBilinearForm
  simp only [add_apply, smul_apply, sub_apply, innerBilin_apply, ContinuousLinearMap.comp_apply,
    h10ValueL_apply, h10GradL_apply, vSL_apply, vWL_apply, smul_eq_mul,
    mulWeightL2CLM_apply hLb, mulWeightL2CLM_apply hLB]

/-- Diagonal coercivity identity (`eq:B-coerce`): $\mathcal{B}_n^i((s, w), (s, w)) =
\int_\Omega L_b L_B s^2 + \tau \|\nabla w\|_{L^2}^2$. -/
theorem iterBilinearForm_self_eq (hLb : IsPosBoundedWeight Ω c_b M_b L_b)
    (hLB : IsPosBoundedWeight Ω c_B M_B L_B) (τ : ℝ) (sw : VSpace Ω) :
    iterBilinearForm L_b L_B τ sw sw =
      (∫ x, L_b x * L_B x * (vS sw x) ^ 2 ∂DomainMeasure Ω) + τ * ‖h10Grad (vW sw)‖ ^ 2 := by
  rw [iterBilinearForm_apply hLb hLB, mulWeightL2_sub hLb, inner_sub_left,
    real_inner_self_eq_norm_sq, inner_mulWeightL2_comp_eq_integral hLb hLB,
    inner_mulWeightL2_symm hLb (h10Value (vW sw)) (vS sw)]; ring

theorem iterBilinearForm_self_nonneg (hLb : IsPosBoundedWeight Ω c_b M_b L_b)
    (hLB : IsPosBoundedWeight Ω c_B M_B L_B) {τ : ℝ} (hτ : 0 ≤ τ) (sw : VSpace Ω) :
    0 ≤ iterBilinearForm L_b L_B τ sw sw := by
  rw [iterBilinearForm_self_eq hLb hLB]
  exact add_nonneg ((mul_nonneg (mul_nonneg hLb.c_pos.le hLB.c_pos.le) (sq_nonneg _)).trans
    (integral_mul_weights_sq_bounds hLb hLB (vS sw)).1) (mul_nonneg hτ (sq_nonneg _))

/-- Iteration-dependent energy norm $\|(s, w)\|_{1, i}$ on $\mathcal{V}$ (`eq:norm1`). -/
noncomputable def iterNorm (L_b L_B : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ) (sw : VSpace Ω) : ℝ :=
  Real.sqrt ((∫ x, L_b x * L_B x * (vS sw x) ^ 2 ∂DomainMeasure Ω) + τ * ‖h10Grad (vW sw)‖ ^ 2)

theorem iterNorm_def (L_b L_B : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ) (sw : VSpace Ω) :
    iterNorm L_b L_B τ sw = Real.sqrt ((∫ x, L_b x * L_B x * (vS sw x) ^ 2 ∂DomainMeasure Ω) +
      τ * ‖h10Grad (vW sw)‖ ^ 2) := by unfold iterNorm; rfl

theorem iterNorm_nonneg (L_b L_B : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ) (sw : VSpace Ω) :
    0 ≤ iterNorm L_b L_B τ sw := Real.sqrt_nonneg _

theorem iterNorm_sq_eq (hLb : IsPosBoundedWeight Ω c_b M_b L_b)
    (hLB : IsPosBoundedWeight Ω c_B M_B L_B) {τ : ℝ} (hτ : 0 ≤ τ) (sw : VSpace Ω) :
    iterNorm L_b L_B τ sw ^ 2 = iterBilinearForm L_b L_B τ sw sw := by
  rw [iterNorm_def, iterBilinearForm_self_eq hLb hLB τ sw]
  exact Real.sq_sqrt (iterBilinearForm_self_eq hLb hLB τ sw ▸
    iterBilinearForm_self_nonneg hLb hLB hτ sw)

private lemma iterNorm_zero' (L_b L_B : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ) :
    iterNorm (Ω := Ω) L_b L_B τ 0 = 0 := by
  rw [iterNorm_def, vS_zero', vW_zero', h10Grad_zero, norm_zero, sq, mul_zero, mul_zero, add_zero]
  have hint : ∫ x, L_b x * L_B x * ((0 : L2Space Ω) x) ^ 2 ∂DomainMeasure Ω = 0 := by
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [Lp.coeFn_zero ℝ 2 (DomainMeasure Ω)] with x hx
    rw [hx, Pi.zero_apply, sq, mul_zero, mul_zero]
  rw [hint, Real.sqrt_zero]

private lemma iterNorm_neg' (L_b L_B : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ) (sw : VSpace Ω) :
    iterNorm L_b L_B τ (-sw) = iterNorm L_b L_B τ sw := by
  rw [iterNorm_def, iterNorm_def, vS_neg', vW_neg', h10Grad_neg, norm_neg]; congr 2
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_neg (vS sw)] with x hx; rw [hx, Pi.neg_apply, neg_sq]

private lemma iterNorm_le_norm_vSpace' (hLb : IsPosBoundedWeight Ω c_b M_b L_b)
    (hLB : IsPosBoundedWeight Ω c_B M_B L_B) {τ : ℝ} (hτ : 0 < τ) (sw : VSpace Ω) :
    iterNorm L_b L_B τ sw ≤ Real.sqrt (max (M_b * M_B) τ) * ‖sw‖ := by
  have hM : 0 ≤ max (M_b * M_B) τ := hτ.le.trans (le_max_right _ _)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hM, iterNorm_sq_eq hLb hLB hτ.le, iterBilinearForm_self_eq hLb hLB,
    WithLp.prod_norm_sq_eq_of_L2 sw, mul_add]
  exact add_le_add ((integral_mul_weights_sq_bounds hLb hLB (vS sw)).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_h10Grad_le (vW sw)) 2)
      hτ.le).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))

/-- Dual iteration norm $\|\ell\|_{-1, i}$ on $\mathcal{V}^*$ (`eq:norm-1`). -/
noncomputable def iterDualNorm (L_b L_B : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ)
    (ℓ : StrongDual ℝ (VSpace Ω)) : ℝ :=
  sSup { r : ℝ | ∃ ψφ : VSpace Ω, ψφ ≠ 0 ∧ r = ℓ ψφ / iterNorm L_b L_B τ ψφ }

theorem iterDualNorm_def (L_b L_B : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ)
    (ℓ : StrongDual ℝ (VSpace Ω)) : iterDualNorm L_b L_B τ ℓ =
      sSup { r : ℝ | ∃ ψφ : VSpace Ω, ψφ ≠ 0 ∧ r = ℓ ψφ / iterNorm L_b L_B τ ψφ } := by
  unfold iterDualNorm; rfl

/-- Problem 3 (`prob:alter`): residual-based formulation of the double-splitting step. -/
def IsAltLinearizedSolution (b B : ℝ → ℝ) (F : ℝ → EuclideanSpace ℝ (Fin d))
    (f : HMinusOneSpace Ω) (uPrev : L2Space Ω) (swPrev : VSpace Ω)
    (L_b L_B : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ) (sw : VSpace Ω) (u : L2Space Ω) : Prop :=
  (∀ ψφ : VSpace Ω, iterBilinearForm L_b L_B τ (sw - swPrev) ψφ =
    -residualFunctional b B F f uPrev L_b τ swPrev ψφ) ∧
  u = liftL2Scalar b (vS swPrev) + mulWeightL2 L_b (vS sw - vS swPrev)

theorem isAltLinearizedSolution_iff (b B : ℝ → ℝ) (F : ℝ → EuclideanSpace ℝ (Fin d))
    (f : HMinusOneSpace Ω) (uPrev : L2Space Ω) (swPrev : VSpace Ω)
    (L_b L_B : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ) (sw : VSpace Ω) (u : L2Space Ω) :
    IsAltLinearizedSolution b B F f uPrev swPrev L_b L_B τ sw u ↔
      (∀ ψφ : VSpace Ω, iterBilinearForm L_b L_B τ (sw - swPrev) ψφ =
        -residualFunctional b B F f uPrev L_b τ swPrev ψφ) ∧
      u = liftL2Scalar b (vS swPrev) + mulWeightL2 L_b (vS sw - vS swPrev) := by
  unfold IsAltLinearizedSolution; rfl

private lemma alt_imp_linearized (hLb : IsPosBoundedWeight Ω c_b M_b L_b)
    (hLB : IsPosBoundedWeight Ω c_B M_B L_B) {τ : ℝ} (hτ : 0 < τ) (b B : ℝ → ℝ)
    (F : ℝ → EuclideanSpace ℝ (Fin d)) (f : HMinusOneSpace Ω) (uPrev : L2Space Ω)
    (swPrev sw : VSpace Ω) (u : L2Space Ω)
    (h : IsAltLinearizedSolution b B F f uPrev swPrev L_b L_B τ sw u) :
    IsLinearizedWeakSolution b B F f uPrev (vS swPrev) L_b L_B τ (mkZ (vS sw) u (vW sw)) := by
  obtain ⟨hvar, hu⟩ := (isAltLinearizedSolution_iff _ _ _ _ _ _ _ _ _ _ _).mp h
  rw [isLinearizedWeakSolution_iff]; simp only [zS_mkZ, zU_mkZ, zW_mkZ]
  have hτ' : τ ≠ 0 := hτ.ne'
  have hu_sub : u - liftL2Scalar b (vS swPrev) = mulWeightL2 L_b (vS sw - vS swPrev) := by
    rw [hu, add_sub_cancel_left]
  have hm0 : mulWeightL2 L_b (mulWeightL2 L_B (vS sw - vS swPrev) -
      (h10Value (vW sw) - liftL2Scalar B (vS swPrev))) = 0 :=
    ext_inner_right ℝ fun ψ ↦ by
      rw [inner_zero_left]; have h0 := hvar (mkV ψ 0)
      rw [iterBilinearForm_apply hLb hLB τ (sw - swPrev) (mkV ψ 0), residualFunctional_apply] at h0
      simp only [vS_sub', vW_sub', vS_mkV, vW_mkV, h10Value_zero, h10Grad_zero, f.map_zero,
        inner_zero_right, mul_zero, add_zero, sub_zero, h10Value_sub] at h0
      rw [mulWeightL2_sub hLb, mulWeightL2_sub hLb, inner_sub_left, inner_sub_left] at h0 ⊢
      rw [mulWeightL2_sub hLb, inner_sub_left] at h0; linarith only [h0]
  have hw_sub : h10Value (vW sw) - liftL2Scalar B (vS swPrev) =
      mulWeightL2 L_B (vS sw - vS swPrev) :=
    (sub_eq_zero.mp ((mulWeightL2_eq_zero_iff hLb _).mp hm0)).symm
  refine ⟨fun φ ↦ ?_, fun ϕ ↦ by rw [hu_sub], fun ψ ↦ by rw [hw_sub]⟩
  have h0 := hvar (mkV 0 φ)
  rw [iterBilinearForm_apply hLb hLB τ (sw - swPrev) (mkV 0 φ), residualFunctional_apply] at h0
  simp only [vS_sub', vW_sub', vS_mkV, vW_mkV, inner_zero_right, add_zero, h10Grad_sub,
    inner_sub_left] at h0
  have hu_uPrev : u - uPrev =
      mulWeightL2 L_b (vS sw - vS swPrev) + (liftL2Scalar b (vS swPrev) - uPrev) := by
    rw [hu]; abel
  have h_in : ⟪(1 / τ : ℝ) • (u - uPrev), h10Value φ⟫_ℝ =
      (1 / τ) * (⟪mulWeightL2 L_b (vS sw - vS swPrev), h10Value φ⟫_ℝ +
        (⟪liftL2Scalar b (vS swPrev), h10Value φ⟫_ℝ - ⟪uPrev, h10Value φ⟫_ℝ)) := by
    rw [real_inner_smul_left, hu_uPrev, inner_add_left]; congr 2; exact inner_sub_left _ _ _
  rw [h_in]; field_simp at h0 ⊢; linarith only [h0]

private lemma linearized_imp_alt (hLb : IsPosBoundedWeight Ω c_b M_b L_b)
    (hLB : IsPosBoundedWeight Ω c_B M_B L_B) {τ : ℝ} (hτ : 0 < τ) (b B : ℝ → ℝ)
    (F : ℝ → EuclideanSpace ℝ (Fin d)) (f : HMinusOneSpace Ω) (uPrev : L2Space Ω)
    (swPrev sw : VSpace Ω) (u : L2Space Ω)
    (h : IsLinearizedWeakSolution b B F f uPrev (vS swPrev) L_b L_B τ (mkZ (vS sw) u (vW sw))) :
    IsAltLinearizedSolution b B F f uPrev swPrev L_b L_B τ sw u := by
  have h' := (isLinearizedWeakSolution_iff _ _ _ _ _ _ _ _ _ _).mp h
  simp only [zS_mkZ, zU_mkZ, zW_mkZ] at h'; obtain ⟨h1, h2, h3⟩ := h'
  have hτ' : τ ≠ 0 := hτ.ne'
  have hu : u = liftL2Scalar b (vS swPrev) + mulWeightL2 L_b (vS sw - vS swPrev) := by
    rw [← ext_inner_right ℝ h2, add_sub_cancel]
  have hw_sub : h10Value (vW sw) - liftL2Scalar B (vS swPrev) =
      mulWeightL2 L_B (vS sw - vS swPrev) := ext_inner_right ℝ h3
  refine (isAltLinearizedSolution_iff _ _ _ _ _ _ _ _ _ _ _).mpr ⟨fun ψφ ↦ ?_, hu⟩
  refine (iterBilinearForm_apply hLb hLB τ (sw - swPrev) ψφ).trans ?_
  rw [residualFunctional_apply]
  have hg_eq : ⟪h10Grad (vW (sw - swPrev)), h10Grad (vW ψφ)⟫_ℝ =
      ⟪h10Grad (vW sw), h10Grad (vW ψφ)⟫_ℝ - ⟪h10Grad (vW swPrev), h10Grad (vW ψφ)⟫_ℝ := by
    rw [vW_sub', h10Grad_sub]; exact inner_sub_left _ _ _
  have hw_eq : ⟪mulWeightL2 L_b (mulWeightL2 L_B (vS (sw - swPrev)) -
      h10Value (vW (sw - swPrev))), vS ψφ⟫_ℝ =
      -⟪mulWeightL2 L_b (liftL2Scalar B (vS swPrev) - h10Value (vW swPrev)), vS ψφ⟫_ℝ := by
    have harg : mulWeightL2 L_B (vS (sw - swPrev)) - h10Value (vW (sw - swPrev)) =
        0 - (liftL2Scalar B (vS swPrev) - h10Value (vW swPrev)) := by
      rw [vS_sub', vW_sub', h10Value_sub, ← hw_sub]; abel
    rw [harg, mulWeightL2_sub hLb, mulWeightL2_zero_of_pos hLb, inner_sub_left, inner_zero_left,
      zero_sub]
  have hφ := h1 (vW ψφ)
  have hu_uPrev : u - uPrev =
      mulWeightL2 L_b (vS (sw - swPrev)) + (liftL2Scalar b (vS swPrev) - uPrev) := by
    rw [vS_sub', hu]; abel
  have h_in : ⟪(1 / τ : ℝ) • (u - uPrev), h10Value (vW ψφ)⟫_ℝ =
      (1 / τ) * (⟪mulWeightL2 L_b (vS (sw - swPrev)), h10Value (vW ψφ)⟫_ℝ +
        ⟪liftL2Scalar b (vS swPrev) - uPrev, h10Value (vW ψφ)⟫_ℝ) := by
    rw [real_inner_smul_left, hu_uPrev, inner_add_left]
  rw [h_in] at hφ; field_simp at hφ
  linarith only [congrArg (τ * ·) hg_eq, hw_eq, hφ]

/-- Equivalence between Problem 3 and Problem 2 (`lemma:equivalence`). -/
theorem isAltLinearizedSolution_iff_isLinearizedWeakSolution
    (hLb : IsPosBoundedWeight Ω c_b M_b L_b) (hLB : IsPosBoundedWeight Ω c_B M_B L_B)
    {τ : ℝ} (hτ : 0 < τ) (b B : ℝ → ℝ) (F : ℝ → EuclideanSpace ℝ (Fin d))
    (f : HMinusOneSpace Ω) (uPrev : L2Space Ω) (swPrev sw : VSpace Ω) (u : L2Space Ω) :
    IsAltLinearizedSolution b B F f uPrev swPrev L_b L_B τ sw u ↔
      IsLinearizedWeakSolution b B F f uPrev (vS swPrev) L_b L_B τ (mkZ (vS sw) u (vW sw)) :=
  ⟨alt_imp_linearized hLb hLB hτ b B F f uPrev swPrev sw u,
    linearized_imp_alt hLb hLB hτ b B F f uPrev swPrev sw u⟩

/-- Linearization error $E_{\mathrm{lin}, n}^i = \|(s_n^i - s_n^{i-1}, w_n^i - w_n^{i-1})\|_{1, i}$
(`eq:lin-err`). -/
noncomputable def linErr (L_b L_B : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ)
    (sw swPrev : VSpace Ω) : ℝ := iterNorm L_b L_B τ (sw - swPrev)

theorem linErr_def (L_b L_B : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ) (sw swPrev : VSpace Ω) :
    linErr L_b L_B τ sw swPrev = iterNorm L_b L_B τ (sw - swPrev) := by unfold linErr; rfl

theorem linErr_nonneg (L_b L_B : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ) (sw swPrev : VSpace Ω) :
    0 ≤ linErr L_b L_B τ sw swPrev := iterNorm_nonneg L_b L_B τ (sw - swPrev)

end BilinearFormBase

section CoerciveAndErrorEquivalence

variable {d : ℕ} [NeZero d] {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {c_b M_b c_B M_B : ℝ} {L_b L_B : EuclideanSpace ℝ (Fin d) → ℝ}

private lemma component_bounds_of_iterNorm
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hLb : IsPosBoundedWeight Ω c_b M_b L_b) (hLB : IsPosBoundedWeight Ω c_B M_B L_B)
    {τ : ℝ} (hτ : 0 < τ) (sw : VSpace Ω) :
    Real.sqrt (c_b * c_B) * ‖vS sw‖ ≤ iterNorm L_b L_B τ sw ∧
      Real.sqrt τ * ‖h10Grad (vW sw)‖ ≤ iterNorm L_b L_B τ sw ∧
      Real.sqrt τ * ‖h10Value (vW sw)‖ ≤ domainDiam Ω * iterNorm L_b L_B τ sw ∧
      min (c_b * c_B) (τ / (domainDiam Ω ^ 2 + 1)) * ‖sw‖ ^ 2 ≤
        iterBilinearForm L_b L_B τ sw sw := by
  have hs_low := (integral_mul_weights_sq_bounds hLb hLB (vS sw)).1
  have hB_eq := iterBilinearForm_self_eq hLb hLB τ sw
  have hN_sq := iterNorm_sq_eq hLb hLB hτ.le sw
  have hc_pos : 0 < c_b * c_B := mul_pos hLb.c_pos hLB.c_pos
  have hs : Real.sqrt (c_b * c_B) * ‖vS sw‖ ≤ iterNorm L_b L_B τ sw := by
    refine le_of_sq_le_sq ?_ (iterNorm_nonneg _ _ _ _)
    rw [mul_pow, Real.sq_sqrt hc_pos.le, hN_sq, hB_eq]
    exact le_add_of_le_of_nonneg hs_low (mul_nonneg hτ.le (sq_nonneg _))
  have hg : Real.sqrt τ * ‖h10Grad (vW sw)‖ ≤ iterNorm L_b L_B τ sw := by
    refine le_of_sq_le_sq ?_ (iterNorm_nonneg _ _ _ _)
    rw [mul_pow, Real.sq_sqrt hτ.le, hN_sq, hB_eq]
    exact le_add_of_nonneg_of_le ((mul_nonneg hc_pos.le (sq_nonneg _)).trans hs_low) le_rfl
  have hpoin := norm_h10Value_le_domainDiam_mul_norm_h10Grad hΩ_bdd (vW sw)
  have hw : Real.sqrt τ * ‖h10Value (vW sw)‖ ≤ domainDiam Ω * iterNorm L_b L_B τ sw :=
    (mul_le_mul_of_nonneg_left hpoin (Real.sqrt_nonneg _)).trans
      ((mul_left_comm (Real.sqrt τ) (domainDiam Ω) _).le.trans
        (mul_le_mul_of_nonneg_left hg domainDiam_nonneg))
  refine ⟨hs, hg, hw, ?_⟩
  have hp2 : ‖h10Value (vW sw)‖ ^ 2 ≤ domainDiam Ω ^ 2 * ‖h10Grad (vW sw)‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hpoin 2
  have hw_sq : ‖vW sw‖ ^ 2 ≤ (domainDiam Ω ^ 2 + 1) * ‖h10Grad (vW sw)‖ ^ 2 := by
    rw [norm_h10_sq_eq, add_mul, one_mul]; exact add_le_add hp2 le_rfl
  have hd_pos : 0 < domainDiam Ω ^ 2 + 1 := add_pos_of_nonneg_of_pos (sq_nonneg _) one_pos
  have hw_low : τ / (domainDiam Ω ^ 2 + 1) * ‖vW sw‖ ^ 2 ≤ τ * ‖h10Grad (vW sw)‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hd_pos, mul_assoc, mul_comm (‖h10Grad (vW sw)‖ ^ 2)]
    exact mul_le_mul_of_nonneg_left hw_sq hτ.le
  have h1 := mul_le_mul_of_nonneg_right
    (min_le_left (c_b * c_B) (τ / (domainDiam Ω ^ 2 + 1))) (sq_nonneg ‖vS sw‖)
  have h2 := mul_le_mul_of_nonneg_right
    (min_le_right (c_b * c_B) (τ / (domainDiam Ω ^ 2 + 1))) (sq_nonneg ‖vW sw‖)
  refine (?_ : _ ≤ _ + _).trans_eq hB_eq.symm
  rw [WithLp.prod_norm_sq_eq_of_L2 sw, mul_add]
  exact add_le_add (h1.trans hs_low) (h2.trans hw_low)

/-- Coercivity of $\mathcal{B}_n^i$ on $\mathcal{V}$ on any bounded open domain ($\tau > 0$). -/
theorem isCoercive_iterBilinearForm (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hLb : IsPosBoundedWeight Ω c_b M_b L_b) (hLB : IsPosBoundedWeight Ω c_B M_B L_B)
    {τ : ℝ} (hτ : 0 < τ) : IsCoercive (iterBilinearForm (Ω := Ω) L_b L_B τ) :=
  ⟨min (c_b * c_B) (τ / (domainDiam Ω ^ 2 + 1)),
    lt_min (mul_pos hLb.c_pos hLB.c_pos) (div_pos hτ (by positivity)),
    fun sw ↦ by simpa [sq, mul_assoc] using
      (component_bounds_of_iterNorm hΩ_bdd hLb hLB hτ sw).2.2.2⟩

private lemma norm_vSpace_le_iterNorm' (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hLb : IsPosBoundedWeight Ω c_b M_b L_b) (hLB : IsPosBoundedWeight Ω c_B M_B L_B)
    {τ : ℝ} (hτ : 0 < τ) (sw : VSpace Ω) :
    Real.sqrt (min (c_b * c_B) (τ / (domainDiam Ω ^ 2 + 1))) * ‖sw‖ ≤ iterNorm L_b L_B τ sw := by
  have hc : 0 < min (c_b * c_B) (τ / (domainDiam Ω ^ 2 + 1)) :=
    lt_min (mul_pos hLb.c_pos hLB.c_pos) (div_pos hτ (by positivity))
  refine le_of_sq_le_sq ?_ (iterNorm_nonneg L_b L_B τ sw)
  rw [mul_pow, Real.sq_sqrt hc.le, iterNorm_sq_eq hLb hLB hτ.le]
  exact (component_bounds_of_iterNorm hΩ_bdd hLb hLB hτ sw).2.2.2

private lemma iterNorm_pos_of_ne_zero (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hLb : IsPosBoundedWeight Ω c_b M_b L_b) (hLB : IsPosBoundedWeight Ω c_B M_B L_B)
    {τ : ℝ} (hτ : 0 < τ) {sw : VSpace Ω} (hne : sw ≠ 0) : 0 < iterNorm L_b L_B τ sw :=
  (mul_pos (Real.sqrt_pos.mpr (lt_min (mul_pos hLb.c_pos hLB.c_pos) (div_pos hτ (by positivity))))
    (norm_pos_iff.mpr hne)).trans_le (norm_vSpace_le_iterNorm' hΩ_bdd hLb hLB hτ sw)

private lemma div_iterNorm_le_opNorm_div (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hLb : IsPosBoundedWeight Ω c_b M_b L_b) (hLB : IsPosBoundedWeight Ω c_B M_B L_B)
    {τ : ℝ} (hτ : 0 < τ) (ℓ : StrongDual ℝ (VSpace Ω)) {ψφ : VSpace Ω} (hne : ψφ ≠ 0) :
    ℓ ψφ / iterNorm L_b L_B τ ψφ ≤
      ‖ℓ‖ / Real.sqrt (min (c_b * c_B) (τ / (domainDiam Ω ^ 2 + 1))) := by
  let c_V := Real.sqrt (min (c_b * c_B) (τ / (domainDiam Ω ^ 2 + 1)))
  have hc_pos : 0 < c_V :=
    Real.sqrt_pos.mpr (lt_min (mul_pos hLb.c_pos hLB.c_pos) (div_pos hτ (by positivity)))
  rw [div_le_div_iff₀ (iterNorm_pos_of_ne_zero hΩ_bdd hLb hLB hτ hne) hc_pos]
  linarith only [mul_le_mul_of_nonneg_right ((le_abs_self (ℓ ψφ)).trans (ℓ.le_opNorm ψφ)) hc_pos.le,
    mul_le_mul_of_nonneg_left (norm_vSpace_le_iterNorm' hΩ_bdd hLb hLB hτ ψφ) (norm_nonneg ℓ)]

private lemma iterDualNorm_le_of_forall (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hLb : IsPosBoundedWeight Ω c_b M_b L_b) (hLB : IsPosBoundedWeight Ω c_B M_B L_B)
    {τ : ℝ} (hτ : 0 < τ) (ℓ : StrongDual ℝ (VSpace Ω)) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ ψφ : VSpace Ω, ψφ ≠ 0 → ℓ ψφ ≤ K * iterNorm L_b L_B τ ψφ) :
    iterDualNorm L_b L_B τ ℓ ≤ K := by
  rw [iterDualNorm_def]; refine Real.sSup_le ?_ hK; rintro _ ⟨ψφ, hne, rfl⟩
  exact (div_le_iff₀ (iterNorm_pos_of_ne_zero hΩ_bdd hLb hLB hτ hne)).mpr (hbound ψφ hne)

private lemma le_iterDualNorm_mul (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hLb : IsPosBoundedWeight Ω c_b M_b L_b) (hLB : IsPosBoundedWeight Ω c_B M_B L_B)
    {τ : ℝ} (hτ : 0 < τ) (ℓ : StrongDual ℝ (VSpace Ω)) (v : VSpace Ω) :
    ℓ v ≤ iterDualNorm L_b L_B τ ℓ * iterNorm L_b L_B τ v := by
  by_cases hv : v = 0
  · subst hv; rw [ℓ.map_zero, iterNorm_zero', mul_zero]
  · rw [← div_le_iff₀ (iterNorm_pos_of_ne_zero hΩ_bdd hLb hLB hτ hv), iterDualNorm_def]
    exact le_csSup ⟨_, by rintro _ ⟨ψφ, hne, rfl⟩; exact
      div_iterNorm_le_opNorm_div hΩ_bdd hLb hLB hτ ℓ hne⟩ ⟨v, hv, rfl⟩

private lemma abs_le_iterDualNorm_mul (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hLb : IsPosBoundedWeight Ω c_b M_b L_b) (hLB : IsPosBoundedWeight Ω c_B M_B L_B)
    {τ : ℝ} (hτ : 0 < τ) (ℓ : StrongDual ℝ (VSpace Ω)) (v : VSpace Ω) :
    |ℓ v| ≤ iterDualNorm L_b L_B τ ℓ * iterNorm L_b L_B τ v := by
  have h := le_iterDualNorm_mul hΩ_bdd hLb hLB hτ ℓ (-v)
  rw [ContinuousLinearMap.map_neg, iterNorm_neg'] at h
  exact abs_le.mpr ⟨by linarith only [h], le_iterDualNorm_mul hΩ_bdd hLb hLB hτ ℓ v⟩

private lemma iterDualNorm_nonneg' (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hLb : IsPosBoundedWeight Ω c_b M_b L_b) (hLB : IsPosBoundedWeight Ω c_B M_B L_B)
    {τ : ℝ} (hτ : 0 < τ) (ℓ : StrongDual ℝ (VSpace Ω)) : 0 ≤ iterDualNorm L_b L_B τ ℓ := by
  by_cases hV : ∃ v : VSpace Ω, v ≠ 0
  · obtain ⟨v, hv⟩ := hV
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans
      (abs_le_iterDualNorm_mul hΩ_bdd hLb hLB hτ ℓ v))
      (iterNorm_pos_of_ne_zero hΩ_bdd hLb hLB hτ hv)
  · push Not at hV; rw [iterDualNorm_def]
    have hemp : { r : ℝ | ∃ ψφ : VSpace Ω, ψφ ≠ 0 ∧ r = ℓ ψφ / iterNorm L_b L_B τ ψφ } = ∅ :=
      eq_empty_of_forall_notMem fun _ ⟨ψφ, hne, _⟩ ↦ hne (hV ψφ)
    rw [hemp, Real.sSup_empty]

private lemma iterDualNorm_opNorm_bounds (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hLb : IsPosBoundedWeight Ω c_b M_b L_b) (hLB : IsPosBoundedWeight Ω c_B M_B L_B)
    {τ : ℝ} (hτ : 0 < τ) (ℓ : StrongDual ℝ (VSpace Ω)) :
    iterDualNorm L_b L_B τ ℓ ≤
        ‖ℓ‖ / Real.sqrt (min (c_b * c_B) (τ / (domainDiam Ω ^ 2 + 1))) ∧
      ‖ℓ‖ ≤ Real.sqrt (max (M_b * M_B) τ) * iterDualNorm L_b L_B τ ℓ := by
  refine ⟨by
    rw [iterDualNorm_def]
    exact Real.sSup_le (by rintro _ ⟨ψφ, hne, rfl⟩; exact
      div_iterNorm_le_opNorm_div hΩ_bdd hLb hLB hτ ℓ hne)
      (div_nonneg (norm_nonneg ℓ) (Real.sqrt_nonneg _)),
    ContinuousLinearMap.opNorm_le_bound ℓ
      (mul_nonneg (Real.sqrt_nonneg _) (iterDualNorm_nonneg' hΩ_bdd hLb hLB hτ ℓ)) fun v ↦ ?_⟩
  rw [Real.norm_eq_abs, mul_assoc, mul_left_comm]
  exact (abs_le_iterDualNorm_mul hΩ_bdd hLb hLB hτ ℓ v).trans (mul_le_mul_of_nonneg_left
    (iterNorm_le_norm_vSpace' hLb hLB hτ v) (iterDualNorm_nonneg' hΩ_bdd hLb hLB hτ ℓ))

/-- Boundedness of $\mathcal{B}_n^i$ in $\|\cdot\|_{1, i}$ (`eq:B-Lip`). -/
theorem abs_iterBilinearForm_le_iterNorm (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hLb : IsPosBoundedWeight Ω c_b M_b L_b) (hLB : IsPosBoundedWeight Ω c_B M_B L_B)
    {τ : ℝ} (hτ : 0 < τ) (sw ψφ : VSpace Ω) :
    |iterBilinearForm L_b L_B τ sw ψφ| ≤
      iterBilinearLipConst c_b M_b c_B M_B τ (domainDiam Ω) *
        iterNorm L_b L_B τ sw * iterNorm L_b L_B τ ψφ := by
  have h₁ := component_bounds_of_iterNorm hΩ_bdd hLb hLB hτ sw
  have h₂ := component_bounds_of_iterNorm hΩ_bdd hLb hLB hτ ψφ
  have hMb : 0 ≤ M_b := hLb.c_pos.le.trans hLb.c_le_M
  have ht1 := (abs_real_inner_le_norm (mulWeightL2 L_b (vS sw)) (h10Value (vW ψφ))).trans
    (mul_le_mul_of_nonneg_right (norm_mulWeightL2_le hLb (vS sw)) (norm_nonneg (h10Value (vW ψφ))))
  have ht2 : |τ * ⟪h10Grad (vW sw), h10Grad (vW ψφ)⟫_ℝ| ≤
      τ * (‖h10Grad (vW sw)‖ * ‖h10Grad (vW ψφ)‖) := by
    rw [abs_mul, abs_of_pos hτ]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (h10Grad (vW sw)) (h10Grad (vW ψφ)))
      hτ.le
  have hnorm3 : ‖mulWeightL2 L_b (mulWeightL2 L_B (vS sw))‖ ≤ M_b * M_B * ‖vS sw‖ :=
    (norm_mulWeightL2_le hLb (mulWeightL2 L_B (vS sw))).trans
      ((mul_le_mul_of_nonneg_left (norm_mulWeightL2_le hLB (vS sw)) hMb).trans_eq
        (mul_assoc M_b M_B ‖vS sw‖).symm)
  have ht3 := (abs_real_inner_le_norm (mulWeightL2 L_b (mulWeightL2 L_B (vS sw))) (vS ψφ)).trans
    (mul_le_mul_of_nonneg_right hnorm3 (norm_nonneg (vS ψφ)))
  have ht4 := (abs_real_inner_le_norm (mulWeightL2 L_b (h10Value (vW sw))) (vS ψφ)).trans
    (mul_le_mul_of_nonneg_right (norm_mulWeightL2_le hLb (h10Value (vW sw))) (norm_nonneg (vS ψφ)))
  have hquad := bilinear_quad_bound hLb.c_pos hLb.c_le_M hLB.c_pos hLB.c_le_M hτ
    (domainDiam_nonneg (Ω := Ω)) (iterNorm_nonneg L_b L_B τ sw) (norm_nonneg (vS ψφ))
    (norm_nonneg (h10Grad (vW ψφ))) (norm_nonneg (h10Value (vW ψφ)))
    h₁.1 h₁.2.1 h₁.2.2.1 h₂.1 h₂.2.1 h₂.2.2.1 ht1 ht2 ht3 ht4
  have hsub : ⟪mulWeightL2 L_b (mulWeightL2 L_B (vS sw) - h10Value (vW sw)), vS ψφ⟫_ℝ =
      ⟪mulWeightL2 L_b (mulWeightL2 L_B (vS sw)), vS ψφ⟫_ℝ -
        ⟪mulWeightL2 L_b (h10Value (vW sw)), vS ψφ⟫_ℝ :=
    (congrArg (fun z ↦ ⟪z, vS ψφ⟫_ℝ) (mulWeightL2_sub hLb _ _)).trans
      (inner_sub_left (𝕜 := ℝ) _ _ _)
  have hexp : iterBilinearForm L_b L_B τ sw ψφ =
      (⟪mulWeightL2 L_b (vS sw), h10Value (vW ψφ)⟫_ℝ + τ * ⟪h10Grad (vW sw), h10Grad (vW ψφ)⟫_ℝ) +
        (⟪mulWeightL2 L_b (mulWeightL2 L_B (vS sw)), vS ψφ⟫_ℝ -
          ⟪mulWeightL2 L_b (h10Value (vW sw)), vS ψφ⟫_ℝ) :=
    (iterBilinearForm_apply hLb hLB τ sw ψφ).trans (congrArg
      (fun t ↦ (⟪mulWeightL2 L_b (vS sw), h10Value (vW ψφ)⟫_ℝ +
        τ * ⟪h10Grad (vW sw), h10Grad (vW ψφ)⟫_ℝ) + t) hsub)
  exact (congrArg abs hexp).le.trans hquad

/-- Existential Lipschitz-continuity statement for $\mathcal{B}_n^i$ (`eq:B-Lip`). -/
theorem exists_iterBilinearForm_lip (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hLb : IsPosBoundedWeight Ω c_b M_b L_b) (hLB : IsPosBoundedWeight Ω c_B M_B L_B)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ L_B_lip > 0, ∀ sw ψφ : VSpace Ω,
      |iterBilinearForm L_b L_B τ sw ψφ| ≤
        L_B_lip * iterNorm L_b L_B τ sw * iterNorm L_b L_B τ ψφ :=
  ⟨iterBilinearLipConst c_b M_b c_B M_B τ (domainDiam Ω),
    iterBilinearLipConst_pos hLb.c_pos hLb.c_le_M hLB.c_pos hLB.c_le_M hτ
      (domainDiam_nonneg (Ω := Ω)), abs_iterBilinearForm_le_iterNorm hΩ_bdd hLb hLB hτ⟩

/-- Unique solvability of Problem 3 on $\mathcal{V} \times L^2(\Omega)$ via Lax–Milgram. -/
theorem existsUnique_altLinearizedSolution
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hLb : IsPosBoundedWeight Ω c_b M_b L_b) (hLB : IsPosBoundedWeight Ω c_B M_B L_B)
    {τ : ℝ} (hτ : 0 < τ) (b B : ℝ → ℝ) (F : ℝ → EuclideanSpace ℝ (Fin d))
    (f : HMinusOneSpace Ω) (uPrev : L2Space Ω) (swPrev : VSpace Ω) :
    ∃! p : VSpace Ω × L2Space Ω,
      IsAltLinearizedSolution b B F f uPrev swPrev L_b L_B τ p.1 p.2 := by
  obtain ⟨δsw, hδ, huniq⟩ := (isCoercive_iterBilinearForm hΩ_bdd hLb hLB hτ).existsUnique_forall_eq
    (-residualFunctional b B F f uPrev L_b τ swPrev)
  refine ⟨(δsw + swPrev,
      liftL2Scalar b (vS swPrev) + mulWeightL2 L_b (vS (δsw + swPrev) - vS swPrev)),
    (isAltLinearizedSolution_iff _ _ _ _ _ _ _ _ _ _ _).mpr
      ⟨fun ψφ ↦ (congrArg (fun v ↦ iterBilinearForm L_b L_B τ v ψφ)
        (add_sub_cancel_right δsw swPrev)).trans ((hδ ψφ).trans (neg_apply _ ψφ)), rfl⟩, ?_⟩
  rintro ⟨sw', u'⟩ hp
  obtain ⟨h1, h2⟩ := (isAltLinearizedSolution_iff _ _ _ _ _ _ _ _ _ _ _).mp hp
  have hsw_eq : sw' = δsw + swPrev := by
    have hsw' : sw' - swPrev = δsw := huniq (sw' - swPrev) fun v ↦
      (h1 v).trans (neg_apply _ v).symm
    rw [← hsw', sub_add_cancel sw' swPrev]
  exact Prod.ext hsw_eq (by rw [h2, hsw_eq])

/-- Unique solvability of Problem 2 in $\mathcal{Z}$ via Problem 3 and Lemma 4.2. -/
theorem existsUnique_linearizedWeakSolution_of_alt
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hLb : IsPosBoundedWeight Ω c_b M_b L_b) (hLB : IsPosBoundedWeight Ω c_B M_B L_B)
    {τ : ℝ} (hτ : 0 < τ) (b B : ℝ → ℝ) (F : ℝ → EuclideanSpace ℝ (Fin d))
    (f : HMinusOneSpace Ω) (uPrev sPrev : L2Space Ω) :
    ∃! z : ZSpace Ω, IsLinearizedWeakSolution b B F f uPrev sPrev L_b L_B τ z := by
  obtain ⟨⟨sw, u⟩, hp, huniq⟩ := existsUnique_altLinearizedSolution hΩ_bdd hLb hLB hτ b B F f
    uPrev (mkV sPrev 0)
  refine ⟨mkZ (vS sw) u (vW sw), (isAltLinearizedSolution_iff_isLinearizedWeakSolution hLb hLB hτ
    b B F f uPrev (mkV sPrev 0) sw u).mp hp, fun z hz ↦ ?_⟩
  have heq := huniq (mkV (zS z) (zW z), zU z) ((isAltLinearizedSolution_iff_isLinearizedWeakSolution
    hLb hLB hτ b B F f uPrev (mkV sPrev 0) (mkV (zS z) (zW z)) (zU z)).mpr (by simpa using hz))
  exact ext_zSpace (by simpa using congrArg (vS ∘ Prod.fst) heq) (congrArg Prod.snd heq)
    (by simpa using congrArg (vW ∘ Prod.fst) heq)

/-- Two-sided equivalence between $E_{\mathrm{lin}, n}^i$ and $\|\mathcal{R}_n^i\|_{-1, i}$
(Lemma 4.3). -/
theorem linErr_equiv_iterDualNorm_residual
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hLb : IsPosBoundedWeight Ω c_b M_b L_b) (hLB : IsPosBoundedWeight Ω c_B M_B L_B)
    {τ : ℝ} (hτ : 0 < τ) {b B : ℝ → ℝ} {F : ℝ → EuclideanSpace ℝ (Fin d)}
    {f : HMinusOneSpace Ω} {uPrev : L2Space Ω} {swPrev sw : VSpace Ω} {u : L2Space Ω}
    (hsol : IsAltLinearizedSolution b B F f uPrev swPrev L_b L_B τ sw u) :
    linErr L_b L_B τ sw swPrev ≤
        iterDualNorm L_b L_B τ (residualFunctional b B F f uPrev L_b τ swPrev) ∧
      iterDualNorm L_b L_B τ (residualFunctional b B F f uPrev L_b τ swPrev) ≤
        iterBilinearLipConst c_b M_b c_B M_B τ (domainDiam Ω) * linErr L_b L_B τ sw swPrev := by
  let δsw := sw - swPrev; let ℓ := residualFunctional b B F f uPrev L_b τ swPrev
  obtain ⟨hvar, -⟩ := (isAltLinearizedSolution_iff _ _ _ _ _ _ _ _ _ _ _).mp hsol
  rw [linErr_def]; constructor
  · by_cases hδ : δsw = 0
    · rw [show sw - swPrev = 0 from hδ, iterNorm_zero']
      exact iterDualNorm_nonneg' hΩ_bdd hLb hLB hτ ℓ
    · have hpos := iterNorm_pos_of_ne_zero hΩ_bdd hLb hLB hτ hδ
      have hle := le_iterDualNorm_mul hΩ_bdd hLb hLB hτ ℓ (-δsw)
      have h1 := hvar (-δsw); rw [ContinuousLinearMap.map_neg] at h1
      rw [neg_inj.mp h1.symm, ← iterNorm_sq_eq hLb hLB hτ.le δsw, iterNorm_neg', sq] at hle
      exact le_of_mul_le_mul_right hle hpos
  · have hK := iterBilinearLipConst_pos hLb.c_pos hLb.c_le_M hLB.c_pos hLB.c_le_M hτ
      (domainDiam_nonneg (Ω := Ω))
    refine iterDualNorm_le_of_forall hΩ_bdd hLb hLB hτ ℓ
      (mul_nonneg hK.le (iterNorm_nonneg _ _ _ _)) fun ψφ _ ↦ ?_
    rw [show ℓ ψφ = -iterBilinearForm L_b L_B τ δsw ψφ from neg_eq_iff_eq_neg.mp (hvar ψφ).symm]
    exact (neg_le_abs _).trans (abs_iterBilinearForm_le_iterNorm hΩ_bdd hLb hLB hτ _ _)

/-- Asymptotic equivalence under uniform weight bounds: $\mathcal{R}_n^i(s_n^{i-1}, w_n^{i-1}) \to
0$ in $\mathcal{V}^*$ iff $E_{\mathrm{lin}, n}^i \to 0$ (Lemma 4.3). -/
theorem tendsto_residualFunctional_iff_tendsto_linErr
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {L_b L_B : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hLb : ∀ i, IsPosBoundedWeight Ω c_b M_b (L_b i))
    (hLB : ∀ i, IsPosBoundedWeight Ω c_B M_B (L_B i))
    {τ : ℝ} (hτ : 0 < τ) {b B : ℝ → ℝ} {F : ℝ → EuclideanSpace ℝ (Fin d)}
    {f : HMinusOneSpace Ω} {uPrev : L2Space Ω} {swPrev sw : ℕ → VSpace Ω} {u : ℕ → L2Space Ω}
    (hsol : ∀ i, IsAltLinearizedSolution b B F f uPrev (swPrev i) (L_b i) (L_B i) τ (sw i) (u i)) :
    Tendsto (fun i ↦ residualFunctional b B F f uPrev (L_b i) τ (swPrev i)) atTop (nhds 0) ↔
      Tendsto (fun i ↦ linErr (L_b i) (L_B i) τ (sw i) (swPrev i)) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let c_V := Real.sqrt (min (c_b * c_B) (τ / (domainDiam Ω ^ 2 + 1)))
  let C_V := Real.sqrt (max (M_b * M_B) τ)
  let K := iterBilinearLipConst c_b M_b c_B M_B τ (domainDiam Ω)
  exact ⟨fun hR ↦ squeeze_zero (fun _ ↦ linErr_nonneg _ _ _ _ _) (fun i ↦
      (linErr_equiv_iterDualNorm_residual hΩ_bdd (hLb i) (hLB i) hτ (hsol i)).1.trans
        (iterDualNorm_opNorm_bounds hΩ_bdd (hLb i) (hLB i) hτ _).1)
      (by simpa [zero_div] using hR.div_const c_V),
    fun hE ↦ squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦
      (iterDualNorm_opNorm_bounds hΩ_bdd (hLb i) (hLB i) hτ _).2.trans (mul_le_mul_of_nonneg_left
        (linErr_equiv_iterDualNorm_residual hΩ_bdd (hLb i) (hLB i) hτ (hsol i)).2
        (Real.sqrt_nonneg _))) (by simpa using (hE.const_mul K).const_mul C_V)⟩

end CoerciveAndErrorEquivalence

/-! ### Section 4.3: Computable A Posteriori Bounds for the M-Scheme -/

section APosteriori

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Positive-sign a posteriori component $\eta_{\mathrm{lin}, n, +}^{i, M}$ (`eq:def_eta1`). -/
noncomputable def linEtaPlus (b B : ℝ → ℝ) (F : ℝ → EuclideanSpace ℝ (Fin d))
    (M τ ε : ℝ) (sPrev2 : L2Space Ω) (zPrev1 : ZSpace Ω) : ℝ :=
  let L_b := mSchemeWeight b M τ ε (zS zPrev1); let L_B := mSchemeWeight B M τ ε (zS zPrev1)
  Real.sqrt (‖mulWeightL2 (fun x ↦ Real.sqrt (L_b x / L_B x))
        (h10Value (zW zPrev1) - liftL2Scalar B (zS zPrev1)) +
      mulWeightL2 (fun x ↦ Real.sqrt (L_B x / L_b x))
        (zU zPrev1 - liftL2Scalar b (zS zPrev1))‖ ^ 2 +
    τ * ‖liftL2Vec (fun r ↦ F (b r)) (zS zPrev1) - liftL2Vec (fun r ↦ F (b r)) sPrev2‖ ^ 2)

/-- Negative-sign a posteriori component $\eta_{\mathrm{lin}, n, -}^{i, M}$ (`eq:def_eta1`). -/
noncomputable def linEtaMinus (b B : ℝ → ℝ) (F : ℝ → EuclideanSpace ℝ (Fin d))
    (M τ ε : ℝ) (sPrev2 : L2Space Ω) (zPrev1 : ZSpace Ω) : ℝ :=
  let L_b := mSchemeWeight b M τ ε (zS zPrev1); let L_B := mSchemeWeight B M τ ε (zS zPrev1)
  Real.sqrt (‖mulWeightL2 (fun x ↦ Real.sqrt (L_b x / L_B x))
        (h10Value (zW zPrev1) - liftL2Scalar B (zS zPrev1)) -
      mulWeightL2 (fun x ↦ Real.sqrt (L_B x / L_b x))
        (zU zPrev1 - liftL2Scalar b (zS zPrev1))‖ ^ 2 +
    τ * ‖liftL2Vec (fun r ↦ F (b r)) (zS zPrev1) - liftL2Vec (fun r ↦ F (b r)) sPrev2‖ ^ 2)

/-- Computable upper a posteriori estimator $\eta_{\mathrm{lin}, n}^{i, M}$ (`eq:a-posteriori`). -/
noncomputable def linEstimator (b B : ℝ → ℝ) (F : ℝ → EuclideanSpace ℝ (Fin d))
    (M τ ε : ℝ) (sPrev2 : L2Space Ω) (zPrev1 : ZSpace Ω) : ℝ :=
  (1 / 2 : ℝ) * (linEtaPlus b B F M τ ε sPrev2 zPrev1 + linEtaMinus b B F M τ ε sPrev2 zPrev1)

theorem linEstimator_def (b B : ℝ → ℝ) (F : ℝ → EuclideanSpace ℝ (Fin d))
    (M τ ε : ℝ) (sPrev2 : L2Space Ω) (zPrev1 : ZSpace Ω) :
    linEstimator b B F M τ ε sPrev2 zPrev1 = (1 / 2 : ℝ) *
      (linEtaPlus b B F M τ ε sPrev2 zPrev1 + linEtaMinus b B F M τ ε sPrev2 zPrev1) := by
  unfold linEstimator; rfl

private lemma linErr_bounds_of_posBoundedWeight {c_b M_b c_B M_B : ℝ}
    {L_b L_B L_bPrev L_BPrev : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLb : IsPosBoundedWeight Ω c_b M_b L_b) (hLB : IsPosBoundedWeight Ω c_B M_B L_B)
    {b B : ℝ → ℝ} {F : ℝ → EuclideanSpace ℝ (Fin d)} {f : HMinusOneSpace Ω}
    {uPrev sPrev2 : L2Space Ω} {zPrev1 zCurr : ZSpace Ω} {τ : ℝ} (hτ : 0 < τ)
    (hzPrev1 : IsLinearizedWeakSolution b B F f uPrev sPrev2 L_bPrev L_BPrev τ zPrev1)
    (hzCurr : IsAltLinearizedSolution b B F f uPrev (mkV (zS zPrev1) (zW zPrev1)) L_b L_B τ
      (mkV (zS zCurr) (zW zCurr)) (zU zCurr)) :
    let r_bB := fun x ↦ Real.sqrt (L_b x / L_B x); let r_Bb := fun x ↦ Real.sqrt (L_B x / L_b x)
    let g_w := h10Value (zW zPrev1) - liftL2Scalar B (zS zPrev1)
    let g_u := zU zPrev1 - liftL2Scalar b (zS zPrev1)
    let ΔF := liftL2Vec (fun r ↦ F (b r)) (zS zPrev1) - liftL2Vec (fun r ↦ F (b r)) sPrev2
    let η_p := Real.sqrt (‖mulWeightL2 r_bB g_w + mulWeightL2 r_Bb g_u‖ ^ 2 + τ * ‖ΔF‖ ^ 2)
    let η_m := Real.sqrt (‖mulWeightL2 r_bB g_w - mulWeightL2 r_Bb g_u‖ ^ 2 + τ * ‖ΔF‖ ^ 2)
    let E := linErr L_b L_B τ (mkV (zS zCurr) (zW zCurr)) (mkV (zS zPrev1) (zW zPrev1))
    max 0 ((1 / 2 : ℝ) * (η_p - η_m)) ≤ E ∧ E ≤ (1 / 2 : ℝ) * (η_p + η_m) := by
  intro r_bB r_Bb g_w g_u ΔF η_p η_m E
  have hzCurr2 : IsLinearizedWeakSolution b B F f uPrev (zS zPrev1) L_b L_B τ zCurr := by
    simpa using (isAltLinearizedSolution_iff_isLinearizedWeakSolution hLb hLB hτ b B F f uPrev
      (mkV (zS zPrev1) (zW zPrev1)) (mkV (zS zCurr) (zW zCurr)) (zU zCurr)).mp hzCurr
  let δs := zS zCurr - zS zPrev1; let δu := zU zCurr - zU zPrev1; let δw := zW zCurr - zW zPrev1
  have hr_bB := isPosBoundedWeight_sqrt_div hLb hLB
  have hr_Bb := isPosBoundedWeight_sqrt_div hLB hLb
  let p_bB := fun x ↦ Real.sqrt (L_b x * L_B x)
  have hp_bB := isPosBoundedWeight_sqrt_mul hLb hLB; let Y := mulWeightL2 p_bB δs
  have hdiff_a : ⟪δu, h10Value δw⟫_ℝ + τ * ‖h10Grad δw‖ ^ 2 = τ * ⟪ΔF, h10Grad δw⟫_ℝ := by
    have ha_curr := ((isLinearizedWeakSolution_iff _ _ _ _ _ _ _ _ _ _).mp hzCurr2).1 δw
    have ha_prev := ((isLinearizedWeakSolution_iff _ _ _ _ _ _ _ _ _ _).mp hzPrev1).1 δw
    rw [real_inner_smul_left] at ha_curr ha_prev
    have hinner_u : ⟪zU zCurr - uPrev, h10Value δw⟫_ℝ - ⟪zU zPrev1 - uPrev, h10Value δw⟫_ℝ =
        ⟪δu, h10Value δw⟫_ℝ := by
      rw [← inner_sub_left, show (zU zCurr - uPrev) - (zU zPrev1 - uPrev) = δu by dsimp [δu]; abel]
    have hinner_g : ⟪h10Grad (zW zCurr), h10Grad δw⟫_ℝ - ⟪h10Grad (zW zPrev1), h10Grad δw⟫_ℝ =
        ‖h10Grad δw‖ ^ 2 := by rw [← inner_sub_left, ← h10Grad_sub, real_inner_self_eq_norm_sq]
    have hinner_F : ⟪liftL2Vec (fun r ↦ F (b r)) (zS zPrev1), h10Grad δw⟫_ℝ -
        ⟪liftL2Vec (fun r ↦ F (b r)) sPrev2, h10Grad δw⟫_ℝ = ⟪ΔF, h10Grad δw⟫_ℝ := by
      rw [← inner_sub_left]
    have hτ' : τ ≠ 0 := hτ.ne'; field_simp at ha_curr ha_prev; nlinarith
  have hY_sq : ‖Y‖ ^ 2 = ∫ x, L_b x * L_B x * (δs x) ^ 2 ∂DomainMeasure Ω := by
    rw [← integral_sq_eq_norm_sq Y]; refine integral_congr_ae ?_
    filter_upwards [coeFn_mulWeightL2 hp_bB δs, hLb.ae_mem_Icc, hLB.ae_mem_Icc] with x hx hb hB
    rw [hx, mul_pow, Real.sq_sqrt (mul_nonneg (hLb.c_pos.le.trans hb.1) (hLB.c_pos.le.trans hB.1))]
  have hE_sq : E ^ 2 = ‖Y‖ ^ 2 + τ * ‖h10Grad δw‖ ^ 2 := by
    have h1 : E = iterNorm L_b L_B τ (mkV δs δw) := by dsimp only [E, δs, δw]; rw [linErr_def]; rfl
    rw [h1, iterNorm_sq_eq hLb hLB hτ.le, iterBilinearForm_self_eq hLb hLB, vS_mkV, vW_mkV, hY_sq]
  have hL_prod : ⟪mulWeightL2 L_B δs, mulWeightL2 L_b δs⟫_ℝ = ‖Y‖ ^ 2 := by
    rw [hY_sq, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [coeFn_mulWeightL2 hLB δs, coeFn_mulWeightL2 hLb δs] with x h1 h2
    simp only [RCLike.inner_apply, conj_trivial, h1, h2]; ring
  have hδu_eq : δu = mulWeightL2 L_b δs - g_u := by
    have hu := hzCurr2.zU_sub_eq; dsimp only [δu, δs, g_u] at hu ⊢; rw [← hu]; abel
  have hδw_eq : h10Value δw = mulWeightL2 L_B δs - g_w := by
    have hw := hzCurr2.zW_sub_eq; dsimp only [δw, δs, g_w] at hw ⊢; rw [h10Value_sub, ← hw]; abel
  have hsqrt (a c : ℝ) (ha : 0 < a) (hc : 0 < c) : Real.sqrt (a / c) * Real.sqrt (a * c) = a := by
    rw [← Real.sqrt_mul (div_nonneg ha.le hc.le), show a / c * (a * c) = a ^ 2 by field_simp,
      Real.sqrt_sq ha.le]
  have hcross_id : ⟪mulWeightL2 L_b δs, g_w⟫_ℝ + ⟪g_u, mulWeightL2 L_B δs⟫_ℝ =
      ⟪mulWeightL2 r_bB g_w + mulWeightL2 r_Bb g_u, Y⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def, L2.inner_def, ← integral_add
      (L2.integrable_inner (𝕜 := ℝ) (mulWeightL2 L_b δs) g_w)
      (L2.integrable_inner (𝕜 := ℝ) g_u (mulWeightL2 L_B δs))]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulWeightL2 hLb δs, coeFn_mulWeightL2 hLB δs,
      coeFn_mulWeightL2 hr_bB g_w, coeFn_mulWeightL2 hr_Bb g_u,
      Lp.coeFn_add (mulWeightL2 r_bB g_w) (mulWeightL2 r_Bb g_u),
      coeFn_mulWeightL2 hp_bB δs, hLb.ae_mem_Icc, hLB.ae_mem_Icc]
      with x hb_s hB_s hrbB hrBb hadd hp hb hB
    simp only [RCLike.inner_apply, conj_trivial, hb_s, hB_s, hadd, Pi.add_apply]
    change g_w x * (L_b x * δs x) + L_B x * δs x * g_u x =
      Y x * ((mulWeightL2 r_bB g_w : _ → ℝ) x + (mulWeightL2 r_Bb g_u : _ → ℝ) x)
    rw [hp, hrbB, hrBb]
    have h1 := hsqrt (L_b x) (L_B x) (hLb.c_pos.trans_le hb.1) (hLB.c_pos.trans_le hB.1)
    have h2 : r_Bb x * p_bB x = L_B x := by
      dsimp only [r_Bb, p_bB]; rw [mul_comm (L_b x) (L_B x)]
      exact hsqrt (L_B x) (L_b x) (hLB.c_pos.trans_le hB.1) (hLb.c_pos.trans_le hb.1)
    calc g_w x * (L_b x * δs x) + L_B x * δs x * g_u x
        = ((r_bB x * p_bB x) * g_w x + (r_Bb x * p_bB x) * g_u x) * δs x := by rw [h1, h2]; ring
      _ = p_bB x * δs x * (r_bB x * g_w x + r_Bb x * g_u x) := by ring
  have hE_expand : E ^ 2 = ⟪mulWeightL2 r_bB g_w + mulWeightL2 r_Bb g_u, Y⟫_ℝ +
      τ * ⟪ΔF, h10Grad δw⟫_ℝ - ⟪g_u, g_w⟫_ℝ := by
    have hbilin : ⟪mulWeightL2 L_B δs, mulWeightL2 L_b δs⟫_ℝ -
        ⟪mulWeightL2 L_b δs - g_u, mulWeightL2 L_B δs - g_w⟫_ℝ =
        ⟪mulWeightL2 L_b δs, g_w⟫_ℝ + ⟪g_u, mulWeightL2 L_B δs⟫_ℝ - ⟪g_u, g_w⟫_ℝ := by
      simp only [inner_sub_left, inner_sub_right]
      linarith [real_inner_comm (mulWeightL2 L_B δs) (mulWeightL2 L_b δs)]
    rw [hE_sq, ← hL_prod, show τ * ‖h10Grad δw‖ ^ 2 = -⟪δu, h10Value δw⟫_ℝ + τ * ⟪ΔF, h10Grad δw⟫_ℝ
      by linarith, hδu_eq, hδw_eq, ← hcross_id]; linarith
  have hcs_sum : ⟪mulWeightL2 r_bB g_w + mulWeightL2 r_Bb g_u, Y⟫_ℝ + τ * ⟪ΔF, h10Grad δw⟫_ℝ ≤
      η_p * E := by
    let X_p := mulWeightL2 r_bB g_w + mulWeightL2 r_Bb g_u
    have hc1 : ⟪X_p, Y⟫_ℝ ≤ ‖X_p‖ * ‖Y‖ := real_inner_le_norm X_p Y
    have hc2 : τ * ⟪ΔF, h10Grad δw⟫_ℝ ≤ (Real.sqrt τ * ‖ΔF‖) * (Real.sqrt τ * ‖h10Grad δw‖) := by
      calc τ * ⟪ΔF, h10Grad δw⟫_ℝ ≤ τ * (‖ΔF‖ * ‖h10Grad δw‖) :=
            mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hτ.le
        _ = (Real.sqrt τ * Real.sqrt τ) * (‖ΔF‖ * ‖h10Grad δw‖) := by rw [Real.mul_self_sqrt hτ.le]
        _ = (Real.sqrt τ * ‖ΔF‖) * (Real.sqrt τ * ‖h10Grad δw‖) := by ring
    have h2d : ‖X_p‖ * ‖Y‖ + (Real.sqrt τ * ‖ΔF‖) * (Real.sqrt τ * ‖h10Grad δw‖) ≤ η_p * E := by
      refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (linErr_nonneg _ _ _ _ _))
      rw [mul_pow, show η_p ^ 2 = ‖X_p‖ ^ 2 + τ * ‖ΔF‖ ^ 2 from Real.sq_sqrt (by positivity), hE_sq]
      have hsq1 : (Real.sqrt τ * ‖ΔF‖) ^ 2 = τ * ‖ΔF‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hτ.le]
      have hsq2 : (Real.sqrt τ * ‖h10Grad δw‖) ^ 2 = τ * ‖h10Grad δw‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hτ.le]
      nlinarith [sq_nonneg (‖X_p‖ * (Real.sqrt τ * ‖h10Grad δw‖) - (Real.sqrt τ * ‖ΔF‖) * ‖Y‖)]
    linarith
  have hinner_cancel : ⟪mulWeightL2 r_bB g_w, mulWeightL2 r_Bb g_u⟫_ℝ = ⟪g_u, g_w⟫_ℝ := by
    rw [real_inner_comm g_w g_u, L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [coeFn_mulWeightL2 hr_bB g_w, coeFn_mulWeightL2 hr_Bb g_u,
      hLb.ae_mem_Icc, hLB.ae_mem_Icc] with x h1 h2 hb hB
    simp only [RCLike.inner_apply, conj_trivial]; rw [h1, h2]
    have hLb_pos : 0 < L_b x := hLb.c_pos.trans_le hb.1
    have hLB_pos : 0 < L_B x := hLB.c_pos.trans_le hB.1
    have h1_prod : r_bB x * r_Bb x = 1 := by
      dsimp only [r_bB, r_Bb]; rw [← Real.sqrt_mul (div_nonneg hLb_pos.le hLB_pos.le),
        div_mul_div_cancel₀ hLB_pos.ne', div_self hLb_pos.ne', Real.sqrt_one]
    calc r_Bb x * g_u x * (r_bB x * g_w x) = (r_bB x * r_Bb x) * (g_u x * g_w x) := by ring
      _ = g_u x * g_w x := by rw [h1_prod, one_mul]
  have hpolar : η_p ^ 2 - 4 * ⟪g_u, g_w⟫_ℝ = η_m ^ 2 := by
    rw [show η_p ^ 2 = ‖mulWeightL2 r_bB g_w + mulWeightL2 r_Bb g_u‖ ^ 2 + τ * ‖ΔF‖ ^ 2 from
        Real.sq_sqrt (by positivity),
      show η_m ^ 2 = ‖mulWeightL2 r_bB g_w - mulWeightL2 r_Bb g_u‖ ^ 2 + τ * ‖ΔF‖ ^ 2 from
        Real.sq_sqrt (by positivity),
      norm_add_sq_real (mulWeightL2 r_bB g_w), norm_sub_sq_real (mulWeightL2 r_bB g_w),
      hinner_cancel]; ring
  have habs : |2 * E - η_p| ≤ η_m := by
    have hle := sq_le_sq.mp (by nlinarith : (2 * E - η_p) ^ 2 ≤ η_m ^ 2)
    rwa [abs_of_nonneg (Real.sqrt_nonneg _ : 0 ≤ η_m)] at hle
  rw [abs_le] at habs; exact ⟨max_le (linErr_nonneg _ _ _ _ _) (by linarith), by linarith⟩

/-- Computable two-sided a posteriori bounds on the M-scheme linearization error (Theorem 4.4). -/
theorem a_posteriori_linErr_bounds {ω : EReal} {Φ b B : ℝ → ℝ} (hsplit : IsSplittingPair ω Φ b B)
    {F : ℝ → EuclideanSpace ℝ (Fin d)} {f : HMinusOneSpace Ω} {uPrev sPrev2 : L2Space Ω}
    {L_bPrev L_BPrev : EuclideanSpace ℝ (Fin d) → ℝ} {zPrev1 zCurr : ZSpace Ω} {M τ ε : ℝ}
    (hM : 0 < M) (hτ : 0 < τ) (hε : 0 < ε)
    (hzPrev1 : IsLinearizedWeakSolution b B F f uPrev sPrev2 L_bPrev L_BPrev τ zPrev1)
    (hzCurr : IsAltLinearizedSolution b B F f uPrev (mkV (zS zPrev1) (zW zPrev1))
      (mSchemeWeight b M τ ε (zS zPrev1)) (mSchemeWeight B M τ ε (zS zPrev1)) τ
      (mkV (zS zCurr) (zW zCurr)) (zU zCurr)) :
    max 0 ((1 / 2 : ℝ) * (linEtaPlus b B F M τ ε sPrev2 zPrev1 -
        linEtaMinus b B F M τ ε sPrev2 zPrev1)) ≤
      linErr (mSchemeWeight b M τ ε (zS zPrev1)) (mSchemeWeight B M τ ε (zS zPrev1)) τ
        (mkV (zS zCurr) (zW zCurr)) (mkV (zS zPrev1) (zW zPrev1)) ∧
    linErr (mSchemeWeight b M τ ε (zS zPrev1)) (mSchemeWeight B M τ ε (zS zPrev1)) τ
        (mkV (zS zCurr) (zW zCurr)) (mkV (zS zPrev1) (zW zPrev1)) ≤
      linEstimator b B F M τ ε sPrev2 zPrev1 := by
  unfold linEstimator linEtaPlus linEtaMinus
  exact linErr_bounds_of_posBoundedWeight
    (isPosBoundedWeight_mSchemeWeight hsplit.contDiff_b hM hτ hε (zS zPrev1))
    (isPosBoundedWeight_mSchemeWeight hsplit.contDiff_B hM hτ hε (zS zPrev1)) hτ hzPrev1 hzCurr

end APosteriori

/-! ### Section 4.4: $M$-Adaptive Algorithm -/

section AdaptiveAlgorithm

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Ordered trial exponents `[-10, -9, -8, -7, -6, -5, -4, -3, -2]` searched in Algorithm 1. -/
def mAdaptiveExponents : List ℤ := [-10, -9, -8, -7, -6, -5, -4, -3, -2]

/-- First trial exponent $j \in \{-10, \dots, -2\}$ meeting the estimator bound, else $-2$. -/
noncomputable def selectAdaptiveExponent (b B : ℝ → ℝ) (F : ℝ → EuclideanSpace ℝ (Fin d))
    (τ ε : ℝ) (sPrev : L2Space Ω) (zCurr : ZSpace Ω) (prevLinErr : ℝ) : ℤ := by
  classical
  exact (mAdaptiveExponents.find? fun j ↦
    decide (linEstimator b B F ((10 : ℝ) ^ j) τ ε sPrev zCurr ≤ prevLinErr)).getD (-2)

/-- Adaptive M-scheme parameter $M = 10^j$ selected from the trial exponent search. -/
noncomputable def selectAdaptiveM (b B : ℝ → ℝ) (F : ℝ → EuclideanSpace ℝ (Fin d))
    (τ ε : ℝ) (sPrev : L2Space Ω) (zCurr : ZSpace Ω) (prevLinErr : ℝ) : ℝ :=
  (10 : ℝ) ^ selectAdaptiveExponent b B F τ ε sPrev zCurr prevLinErr

/-- Every parameter $M$ selected by the adaptive search is strictly positive ($M > 0$). -/
theorem selectAdaptiveM_pos (b B : ℝ → ℝ) (F : ℝ → EuclideanSpace ℝ (Fin d))
    (τ ε : ℝ) (sPrev : L2Space Ω) (zCurr : ZSpace Ω) (prevLinErr : ℝ) :
    0 < selectAdaptiveM b B F τ ε sPrev zCurr prevLinErr := by
  unfold selectAdaptiveM; exact zpow_pos (by norm_num) _

/-- Whenever some $j \in \{-10, \dots, -2\}$ meets $\eta_{\mathrm{lin}, n}^{i+1, 10^j} \le
\mathrm{prevLinErr}$, `selectAdaptiveM` also meets the bound. -/
theorem linEstimator_selectAdaptiveM_le_of_exists (b B : ℝ → ℝ)
    (F : ℝ → EuclideanSpace ℝ (Fin d)) (τ ε : ℝ) (sPrev : L2Space Ω) (zCurr : ZSpace Ω)
    {prevLinErr : ℝ} {j : ℤ} (hj_low : -10 ≤ j) (hj_up : j ≤ -2)
    (hj_est : linEstimator b B F ((10 : ℝ) ^ j) τ ε sPrev zCurr ≤ prevLinErr) :
    linEstimator b B F (selectAdaptiveM b B F τ ε sPrev zCurr prevLinErr) τ ε sPrev zCurr ≤
      prevLinErr := by
  classical
  have hj_mem : j ∈ mAdaptiveExponents := by
    unfold mAdaptiveExponents; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  let p : ℤ → Bool := fun k ↦
    decide (linEstimator b B F ((10 : ℝ) ^ k) τ ε sPrev zCurr ≤ prevLinErr)
  cases hfind : mAdaptiveExponents.find? p with
  | none => exact absurd (decide_eq_true hj_est) ((List.find?_eq_none.mp hfind) j hj_mem)
  | some k =>
    have hsel : selectAdaptiveExponent b B F τ ε sPrev zCurr prevLinErr = k := by
      unfold selectAdaptiveExponent; change (mAdaptiveExponents.find? p).getD (-2) = k
      rw [hfind]; rfl
    have hk : p k = true := List.find?_some hfind
    unfold selectAdaptiveM; rw [hsel]; exact of_decide_eq_true hk

/-- Unique solvability in $\mathcal{Z}$ of an M-scheme linearized step for $M, \tau, \epsilon > 0$.
-/
theorem existsUnique_mScheme_linearizedSolution [NeZero d]
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ω : EReal} {Φ b B : ℝ → ℝ} (hsplit : IsSplittingPair ω Φ b B)
    (F : ℝ → EuclideanSpace ℝ (Fin d)) (f : HMinusOneSpace Ω) (uPrev sPrev : L2Space Ω)
    {M τ ε : ℝ} (hM : 0 < M) (hτ : 0 < τ) (hε : 0 < ε) :
    ∃! z : ZSpace Ω, IsLinearizedWeakSolution b B F f uPrev sPrev
      (mSchemeWeight b M τ ε sPrev) (mSchemeWeight B M τ ε sPrev) τ z :=
  existsUnique_linearizedWeakSolution_of_alt hΩ_bdd
    (isPosBoundedWeight_mSchemeWeight hsplit.contDiff_b hM hτ hε sPrev)
    (isPosBoundedWeight_mSchemeWeight hsplit.contDiff_B hM hτ hε sPrev) hτ b B F f uPrev sPrev

/-- Solution operator returning the unique iterate $z_n^i \in \mathcal{Z}$ of one M-scheme step. -/
noncomputable def mSchemeStep [NeZero d] (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ω : EReal} {Φ b B : ℝ → ℝ} (hsplit : IsSplittingPair ω Φ b B)
    (F : ℝ → EuclideanSpace ℝ (Fin d)) (f : HMinusOneSpace Ω) (uPrev sPrev : L2Space Ω)
    {M τ ε : ℝ} (hM : 0 < M) (hτ : 0 < τ) (hε : 0 < ε) : ZSpace Ω :=
  (existsUnique_mScheme_linearizedSolution hΩ_bdd hsplit F f uPrev sPrev hM hτ hε).exists.choose

theorem mSchemeStep_spec [NeZero d] (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ω : EReal} {Φ b B : ℝ → ℝ} (hsplit : IsSplittingPair ω Φ b B)
    (F : ℝ → EuclideanSpace ℝ (Fin d)) (f : HMinusOneSpace Ω) (uPrev sPrev : L2Space Ω)
    {M τ ε : ℝ} (hM : 0 < M) (hτ : 0 < τ) (hε : 0 < ε) :
    IsLinearizedWeakSolution b B F f uPrev sPrev
      (mSchemeWeight b M τ ε sPrev) (mSchemeWeight B M τ ε sPrev) τ
      (mSchemeStep hΩ_bdd hsplit F f uPrev sPrev hM hτ hε) :=
  (existsUnique_mScheme_linearizedSolution hΩ_bdd hsplit F f uPrev sPrev
    hM hτ hε).exists.choose_spec

/-- Outer-loop iterate of the adaptive M-scheme algorithm (Algorithm 1). -/
structure MAdaptiveIterate (Ω : Opens (EuclideanSpace ℝ (Fin d))) where
  /-- Completed iteration index $i \in \mathbb{N}$. -/
  iter : ℕ
  /-- Previous scalar iterate $s_n^{i-1} \in L^2(\Omega)$. -/
  sPrev : L2Space Ω
  /-- Current triple $z_n^i = (s_n^i, u_n^i, w_n^i) \in \mathcal{Z}$. -/
  zCurr : ZSpace Ω
  /-- Active stabilization parameter $M$. -/
  M : ℝ
  /-- Strict positivity $0 < M$. -/
  M_pos : 0 < M
  /-- Linearization error $E_{\mathrm{lin}, n}^i$ at iteration $i$. -/
  lastErr : ℝ
  /-- Stopping flag indicating $E_{\mathrm{lin}, n}^i < \epsilon_{\mathrm{stop}}$. -/
  stopped : Bool

/-- Initial adaptive iterate starting from $s_n^0 = s_{n-1} \in L^2(\Omega)$ and $M = 1$. -/
noncomputable def mAdaptiveInit (sPrevTime : L2Space Ω) : MAdaptiveIterate Ω :=
  ⟨0, sPrevTime, mkZ sPrevTime 0 0, 1, one_pos, 0, false⟩

/-- One outer-loop transition of the adaptive M-scheme (Algorithm 1). -/
noncomputable def mAdaptiveStep [NeZero d]
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ω : EReal} {Φ b B : ℝ → ℝ} (hsplit : IsSplittingPair ω Φ b B)
    (F : ℝ → EuclideanSpace ℝ (Fin d)) (f : HMinusOneSpace Ω) (uPrev : L2Space Ω)
    {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε) (εStop : ℝ) (st : MAdaptiveIterate Ω) :
    MAdaptiveIterate Ω := by
  classical
  exact if st.stopped then st else
    let iNext := st.iter + 1; let sBase := zS st.zCurr
    let zNext := mSchemeStep hΩ_bdd hsplit F f uPrev sBase st.M_pos hτ hε
    let errNext := linErr (mSchemeWeight b st.M τ ε sBase) (mSchemeWeight B st.M τ ε sBase) τ
      (mkV (zS zNext) (zW zNext)) (mkV sBase (zW st.zCurr))
    if εStop < errNext ∧ 1 < iNext then
      ⟨iNext, sBase, zNext, selectAdaptiveM b B F τ ε sBase zNext errNext,
        selectAdaptiveM_pos b B F τ ε sBase zNext errNext, errNext, false⟩
    else ⟨iNext, sBase, zNext, st.M, st.M_pos, errNext, decide (errNext < εStop)⟩

/-- Every transition of `mAdaptiveStep` preserves $M > 0$ and unique solvability in $\mathcal{Z}$.
-/
theorem mAdaptiveStep_wellPosed [NeZero d]
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ω : EReal} {Φ b B : ℝ → ℝ} (hsplit : IsSplittingPair ω Φ b B)
    (F : ℝ → EuclideanSpace ℝ (Fin d)) (f : HMinusOneSpace Ω) (uPrev : L2Space Ω)
    {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε) (εStop : ℝ) (st : MAdaptiveIterate Ω) :
    let st' := mAdaptiveStep hΩ_bdd hsplit F f uPrev hτ hε εStop st
    0 < st'.M ∧ ∃! z : ZSpace Ω, IsLinearizedWeakSolution b B F f uPrev (zS st'.zCurr)
      (mSchemeWeight b st'.M τ ε (zS st'.zCurr))
      (mSchemeWeight B st'.M τ ε (zS st'.zCurr)) τ z :=
  let st' := mAdaptiveStep hΩ_bdd hsplit F f uPrev hτ hε εStop st
  ⟨st'.M_pos, existsUnique_mScheme_linearizedSolution hΩ_bdd hsplit F f uPrev (zS st'.zCurr)
    st'.M_pos hτ hε⟩

/-- Certified error non-increase of Algorithm 1: whenever the inner search breaks at $j \in
\{-10, \dots, -2\}$ with $\eta_{\mathrm{lin}, n}^{i+1, 10^j} \le E_{\mathrm{lin}, n}^i$, the next
M-scheme step satisfies $E_{\mathrm{lin}, n}^{i+1, M} \le E_{\mathrm{lin}, n}^i$. -/
theorem mAdaptive_next_linErr_le_of_break {ω : EReal} {Φ b B : ℝ → ℝ}
    (hsplit : IsSplittingPair ω Φ b B) {F : ℝ → EuclideanSpace ℝ (Fin d)}
    {f : HMinusOneSpace Ω} {uPrev sPrev : L2Space Ω}
    {L_bCurr L_BCurr : EuclideanSpace ℝ (Fin d) → ℝ}
    {zCurr zNext : ZSpace Ω} {τ ε prevLinErr : ℝ} (hτ : 0 < τ) (hε : 0 < ε)
    (hzCurr : IsLinearizedWeakSolution b B F f uPrev sPrev L_bCurr L_BCurr τ zCurr)
    {j : ℤ} (hj_low : -10 ≤ j) (hj_up : j ≤ -2)
    (hj_est : linEstimator b B F ((10 : ℝ) ^ j) τ ε sPrev zCurr ≤ prevLinErr)
    (hzNext : IsLinearizedWeakSolution b B F f uPrev (zS zCurr)
      (mSchemeWeight b (selectAdaptiveM b B F τ ε sPrev zCurr prevLinErr) τ ε (zS zCurr))
      (mSchemeWeight B (selectAdaptiveM b B F τ ε sPrev zCurr prevLinErr) τ ε (zS zCurr))
      τ zNext) :
    linErr (mSchemeWeight b (selectAdaptiveM b B F τ ε sPrev zCurr prevLinErr) τ ε (zS zCurr))
      (mSchemeWeight B (selectAdaptiveM b B F τ ε sPrev zCurr prevLinErr) τ ε (zS zCurr))
      τ (mkV (zS zNext) (zW zNext)) (mkV (zS zCurr) (zW zCurr)) ≤ prevLinErr := by
  let M_sel := selectAdaptiveM b B F τ ε sPrev zCurr prevLinErr
  have hM_pos : 0 < M_sel := selectAdaptiveM_pos b B F τ ε sPrev zCurr prevLinErr
  have hLb := isPosBoundedWeight_mSchemeWeight hsplit.contDiff_b hM_pos hτ hε (zS zCurr)
  have hLB := isPosBoundedWeight_mSchemeWeight hsplit.contDiff_B hM_pos hτ hε (zS zCurr)
  have hzNext_alt := (isAltLinearizedSolution_iff_isLinearizedWeakSolution hLb hLB hτ b B F f uPrev
    (mkV (zS zCurr) (zW zCurr)) (mkV (zS zNext) (zW zNext)) (zU zNext)).mpr (by simpa using hzNext)
  exact (a_posteriori_linErr_bounds hsplit hM_pos hτ hε hzCurr hzNext_alt).2.trans
    (linEstimator_selectAdaptiveM_le_of_exists b B F τ ε sPrev zCurr hj_low hj_up hj_est)

end AdaptiveAlgorithm

end Papers.arxiv_2508_07420
