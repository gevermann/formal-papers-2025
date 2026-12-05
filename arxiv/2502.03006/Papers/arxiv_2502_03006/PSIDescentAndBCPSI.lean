module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Kusch, Steffen Schotthöfer, Alexandra
   Walter, "An Augmented Backward-Corrected Projector Splitting Integrator for Dynamical
   Low-Rank Training", arXiv:2502.03006, https://arxiv.org/abs/2502.03006, DOI:
   https://doi.org/10.1137/25m1730673. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03006.ABCPSIRobustnessAndDescent
public import PaperLib.NumericalAnalysis.TimeIntegration.ProjectorSplitting
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Loss Descent of PSI and Robustness / Loss Evaluation of bc-PSI (`arXiv:2502.03006`)

This module formalizes Sections 5.2, 5.3, and 5.4 of Jonas Kusch, Steffen Schotthöfer, and
Alexandra Walter, *"An Augmented Backward-Corrected Projector Splitting Integrator for Dynamical
Low-Rank Training"* (`arXiv:2502.03006`,
`Augmented_backward_corr_PSI.tex`):

* **Section 5.2 — Lemma 5.1 (`\label{remark:decent_PSI}`)**: Substep Fundamental Theorem of
  Calculus loss identities (`psiStep_kStep_loss_sub_eq`, `psiStep_sStep_loss_sub_eq`,
  `psiStep_lStep_loss_sub_eq`, `psiStep_loss_sub_eq_integrals`) and minimum/maximum gradient-norm
  loss bound (`psiStep_loss_le`) for the original continuous PSI (`IsPSIStep`).
* **Section 5.2 — Remark 1 (`\label{remark:counter_example_PSIorig}`)**: Conditional loss
  increase inequalities (`psiStep_loss_le_of_integrals_le`, `psiStep_loss_lt_of_integrals_lt`)
  together with an explicit `2 × 2` rank-`1` `IsPSIStep` witness with nonnegative smooth loss
  (`exists_psiStep_loss_increase_witness`) strictly increasing the loss over one step.
* **Section 5.3 — Theorem 5.2 (`\label{theorem:Robust_B_PSI}`)**: Bridge between `IsPSIStep` and
  `NumericalAnalysis.IsProjectorSplittingStep` (`isPSIStep_iff_isProjectorSplittingStep_neg`),
  existence of continuous bc-PSI steps (`exists_bcPSIStep`) and paired PSI steps
  (`exists_psiStep_of_bcPSIStep`), substep deviation estimates
  (`norm_psiStep_S_sub_bcPSI_le_sharp`, `norm_psiStep_S_sub_bcPSI_le`,
  `norm_psiStep_L_sub_bcPSI_le_sharp`, `norm_psiStep_L_sub_bcPSI_le`), singular-value-independent
  one-step and horizon-uniform global error bounds (`norm_bcPSIStep_sub_gradFlow_le`,
  `norm_bcPSIStep_sub_gradFlow_le_horizon`, `norm_bcPSIStep_traj_sub_gradFlow_le_horizon`), and a
  concrete `2 × 2` rank-`1` non-vacuity witness (`exists_intended_domain_bcPSIStep_witness`).
* **Section 5.4 — Lemma 5.3 (`\label{remark:decent_PSI_B}`)**: Backward-corrected PSI `L`-step
  descent (`bcPSIStep_lStep_loss_le`) and full one-step loss bound (`bcPSIStep_loss_le`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2502_03006

open Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### 0. Private Helpers: Matrix Calculus, Continuity, Huber Loss, and Witness Utilities -/

private theorem hasDerivAt_matrix_of_frobenius {m n : ℕ}
    {f : ℝ → Matrix (Fin m) (Fin n) ℝ} {f' : Matrix (Fin m) (Fin n) ℝ} {t : ℝ}
    (hf : @HasDerivAt ℝ _ (Matrix (Fin m) (Fin n) ℝ)
      Matrix.frobeniusNormedAddCommGroup.toAddCommGroup
      Matrix.frobeniusNormedSpace.toModule
      Matrix.frobeniusNormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _
      f f' t) : HasDerivAt f f' t := by
  have htend : Tendsto (slope f t) (𝓝[≠] t) (𝓝 f') :=
    (@hasDerivAt_iff_tendsto_slope ℝ _ (Matrix (Fin m) (Fin n) ℝ)
      Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace f f' t).mp hf
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦
    hasDerivAt_iff_tendsto_slope.mpr ?_
  have hcont : Continuous (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M i j) :=
    (continuous_apply j).comp (continuous_apply i)
  convert hcont.continuousAt.tendsto.comp htend using 1
  ext y
  change slope (fun s ↦ f s i j) t y = (slope f t y) i j
  simp [slope_def_module, smul_eq_mul]

private theorem hasDerivAt_flow_shift {m n : ℕ}
    {v : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ} {Λ : NNReal}
    (hv : LipschitzWith Λ v) (x₀ : Matrix (Fin m) (Fin n) ℝ) (t₀ t : ℝ) :
    HasDerivAt (fun s ↦ TauCeti.flowOfLipschitz v hv (s - t₀) x₀)
      (v (TauCeti.flowOfLipschitz v hv (t - t₀) x₀)) t :=
  hasDerivAt_matrix_of_frobenius (by
    have ht : HasDerivAt (fun s : ℝ ↦ s - t₀) 1 t := by
      simpa using (hasDerivAt_id t).sub_const t₀
    simpa only [Function.comp_def, one_smul] using
      (TauCeti.hasDerivAt_flowOfLipschitz hv x₀ (t - t₀)).scomp t ht)

private theorem contOn_of_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {a b : ℝ} (hd : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t) :
    ContinuousOn f (Set.Icc a b) :=
  fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt

private theorem contOn_mul {a b c : ℕ} {A : ℝ → Matrix (Fin a) (Fin b) ℝ}
    {B : ℝ → Matrix (Fin b) (Fin c) ℝ} {s : Set ℝ}
    (hA : ContinuousOn A s) (hB : ContinuousOn B s) : ContinuousOn (fun t ↦ A t * B t) s :=
  (continuous_fst.matrix_mul continuous_snd).comp_continuousOn (hA.prodMk hB)

private theorem contOn_tr {a b : ℕ} {A : ℝ → Matrix (Fin a) (Fin b) ℝ} {s : Set ℝ}
    (hA : ContinuousOn A s) : ContinuousOn (fun t ↦ (A t)ᵀ) s :=
  continuous_id.matrix_transpose.comp_continuousOn hA

private theorem norm_sub_le_mul_of_hasDerivAt_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f f' : ℝ → E} {a b C : ℝ}
    (hd : ∀ s ∈ Set.Icc a b, HasDerivAt f (f' s) s)
    (hf' : ContinuousOn f' (Set.Icc a b)) (hC : ∀ s ∈ Set.Icc a b, ‖f' s‖ ≤ C)
    {c d : ℝ} (hc : c ∈ Set.Icc a b) (hd' : d ∈ Set.Icc a b) (hcd : c ≤ d) :
    ‖f d - f c‖ ≤ C * (d - c) := by
  have hsub : Set.uIcc c d ⊆ Set.Icc a b :=
    (Set.uIcc_of_le hcd).symm ▸ Set.Icc_subset_Icc hc.1 hd'.2
  have hftc : f d - f c = ∫ s in c..d, f' s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hd s (hsub hs))
      ((hf'.mono hsub).intervalIntegrable)).symm
  rw [hftc]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := d) (C := C)
    fun s hs ↦ hC s (hsub ⟨hs.1.le, hs.2⟩)
  rwa [abs_of_nonneg (sub_nonneg.mpr hcd)] at hbound

private theorem hasDerivAt_const_matrix {m n : ℕ} (t : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    HasDerivAt (fun _ : ℝ ↦ A) 0 t :=
  hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ hasDerivAt_const t (A i j)

private theorem isOrthonormalCols_fin2_e0 :
    (!![(1 : ℝ); (0 : ℝ)] : Matrix (Fin 2) (Fin 1) ℝ).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]

private theorem isOrthonormalCols_fin2_e1 :
    (!![(0 : ℝ); (1 : ℝ)] : Matrix (Fin 2) (Fin 1) ℝ).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]

private theorem rank_mul_finOne_eq_one {m n : ℕ} [NeZero m] [NeZero n]
    (u : Matrix (Fin m) (Fin 1) ℝ) (v : Matrix (Fin n) (Fin 1) ℝ)
    (hu : u 0 0 ≠ 0) (hv : v 0 0 ≠ 0) : (u * vᵀ).rank = 1 := by
  refine le_antisymm ((Matrix.rank_mul_le_left u vᵀ).trans (Matrix.rank_le_width u)) ?_
  by_contra hlt
  have h0 : (u * vᵀ).rank = 0 := by omega
  rw [Matrix.rank, Submodule.finrank_eq_zero] at h0
  have hmem : (u * vᵀ) *ᵥ Pi.single 0 (1 : ℝ) ∈ LinearMap.range (u * vᵀ).mulVecLin :=
    ⟨Pi.single 0 1, rfl⟩
  rw [h0, Submodule.mem_bot] at hmem
  exact mul_ne_zero hu hv
    (by simpa [Matrix.mulVec_single, Matrix.mul_apply] using congr_fun hmem 0)

private theorem compact_image_min_max_attained {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hf_nn : ∀ t ∈ Set.Icc a b, 0 ≤ f t) :
    0 ≤ sInf (f '' Set.Icc a b) ∧ 0 ≤ sSup (f '' Set.Icc a b) ∧
      (∃ s ∈ Set.Icc a b, f s = sInf (f '' Set.Icc a b)) ∧
      (∃ s ∈ Set.Icc a b, f s = sSup (f '' Set.Icc a b)) ∧
      (∀ t ∈ Set.Icc a b, sInf (f '' Set.Icc a b) ≤ f t) ∧
      (∀ t ∈ Set.Icc a b, f t ≤ sSup (f '' Set.Icc a b)) := by
  have hne : (f '' Set.Icc a b).Nonempty := ⟨f a, a, ⟨le_rfl, hab⟩, rfl⟩
  have hcomp : IsCompact (f '' Set.Icc a b) := isCompact_Icc.image_of_continuousOn hf
  obtain ⟨y_min, hy_min⟩ := hcomp.exists_isLeast hne
  obtain ⟨y_max, hy_max⟩ := hcomp.exists_isGreatest hne
  have hsInf_eq : sInf (f '' Set.Icc a b) = y_min := hy_min.csInf_eq
  have hsSup_eq : sSup (f '' Set.Icc a b) = y_max := hy_max.csSup_eq
  rcases hy_min.1 with ⟨s_min, hs_min, rfl⟩
  rcases hy_max.1 with ⟨s_max, hs_max, rfl⟩
  refine ⟨hsInf_eq ▸ hf_nn s_min hs_min, hsSup_eq ▸ hf_nn s_max hs_max,
    ⟨s_min, hs_min, hsInf_eq.symm⟩, ⟨s_max, hs_max, hsSup_eq.symm⟩, ?_, ?_⟩
  · intro t ht; rw [hsInf_eq]; exact hy_min.2 ⟨t, ht, rfl⟩
  · intro t ht; rw [hsSup_eq]; exact hy_max.2 ⟨t, ht, rfl⟩

private theorem sq_mul_le_integral_sq {f : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hm : 0 ≤ m) (hlb : ∀ t ∈ Set.Icc a b, m ≤ f t) :
    m ^ 2 * (b - a) ≤ ∫ t in a..b, (f t) ^ 2 := by
  have hconst : m ^ 2 * (b - a) = ∫ _t in a..b, m ^ 2 := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [hconst]
  exact intervalIntegral.integral_mono_on hab intervalIntegrable_const
    ((hf.pow 2).mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable fun t ht ↦
    pow_le_pow_left₀ hm (hlb t ht) 2

private theorem integral_sq_le_sq_mul {f : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hf_nn : ∀ t ∈ Set.Icc a b, 0 ≤ f t)
    (hub : ∀ t ∈ Set.Icc a b, f t ≤ M) :
    ∫ t in a..b, (f t) ^ 2 ≤ M ^ 2 * (b - a) := by
  have hconst : M ^ 2 * (b - a) = ∫ _t in a..b, M ^ 2 := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [hconst]
  exact intervalIntegral.integral_mono_on hab
    ((hf.pow 2).mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable intervalIntegrable_const
    fun t ht ↦ pow_le_pow_left₀ (hf_nn t ht) (hub t ht) 2

private noncomputable def huberDeriv (R t : ℝ) : ℝ := max (-R) (min R t)
private noncomputable def huberLoss (R u : ℝ) : ℝ := ∫ t in (0 : ℝ)..u, huberDeriv R t

private theorem continuous_huberDeriv (R : ℝ) : Continuous (huberDeriv R) := by
  unfold huberDeriv; fun_prop

private theorem huberLoss_nonneg {R u : ℝ} (hR : 0 ≤ R) : 0 ≤ huberLoss R u := by
  unfold huberLoss
  rcases le_total 0 u with hu | hu
  · exact intervalIntegral.integral_nonneg hu fun t ht ↦ le_max_of_le_right (le_min hR ht.1)
  · rw [intervalIntegral.integral_symm u 0, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg hu fun t ht ↦
      neg_nonneg.mpr (max_le (neg_nonpos.mpr hR) (min_le_of_right_le ht.2))

private theorem abs_huberDeriv_le {R t : ℝ} (hR : 0 ≤ R) : |huberDeriv R t| ≤ R :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem abs_huberDeriv_sub_le (R x y : ℝ) :
    |huberDeriv R x - huberDeriv R y| ≤ |x - y| := by
  unfold huberDeriv
  rw [abs_le]
  constructor <;> cases max_cases (-R) (min R x) <;> cases max_cases (-R) (min R y) <;>
    cases min_cases R x <;> cases min_cases R y <;> cases abs_cases (x - y) <;> linarith

private theorem hasDerivAt_huberLoss (R u : ℝ) : HasDerivAt (huberLoss R) (huberDeriv R u) u :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_huberDeriv R).intervalIntegrable 0 u)
    ((continuous_huberDeriv R).stronglyMeasurableAtFilter _ _)
    (continuous_huberDeriv R).continuousAt

private theorem huberDeriv_eq_of_abs_le {R u : ℝ} (hu : |u| ≤ R) : huberDeriv R u = u := by
  rw [abs_le] at hu; unfold huberDeriv; rw [min_eq_right hu.2, max_eq_right hu.1]

private theorem huberLoss_eq_sq_div_two_of_abs_le {R u : ℝ} (hu : |u| ≤ R) :
    huberLoss R u = u ^ 2 / 2 := by
  have heq : Set.EqOn (huberDeriv R) id (Set.uIcc 0 u) := fun t ht ↦ by
    apply huberDeriv_eq_of_abs_le
    rw [abs_le] at hu ⊢
    rcases le_total 0 u with hu0 | hu0
    · rw [Set.uIcc_of_le hu0] at ht; exact ⟨by linarith [ht.1], ht.2.trans hu.2⟩
    · rw [Set.uIcc_of_ge hu0] at ht; exact ⟨hu.1.trans ht.1, by linarith [ht.2]⟩
  rw [huberLoss, intervalIntegral.integral_congr heq]
  simp

private theorem hasLipschitzGrad_inner_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (G : E) :
    TauCeti.HasLipschitzGrad 1 (fun W ↦ ⟪G, W⟫) (fun _ ↦ G) :=
  ⟨zero_le_one, fun _ ↦ (innerSL ℝ G).hasFDerivAt, fun _ _ ↦ by simp⟩

private theorem hasLipschitzGrad_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c₁ c₂ : ℝ} {f₁ f₂ : E → ℝ} {g₁ g₂ : E → E}
    (h₁ : TauCeti.HasLipschitzGrad c₁ f₁ g₁) (h₂ : TauCeti.HasLipschitzGrad c₂ f₂ g₂) :
    TauCeti.HasLipschitzGrad (c₁ + c₂) (fun x ↦ f₁ x + f₂ x) (fun x ↦ g₁ x + g₂ x) := by
  refine ⟨add_nonneg h₁.nonneg h₂.nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
  · simpa only [map_add] using (h₁.hasFDerivAt x).fun_add (h₂.hasFDerivAt x)
  · calc ‖g₁ x + g₂ x - (g₁ y + g₂ y)‖
        = ‖(g₁ x - g₁ y) + (g₂ x - g₂ y)‖ := by abel_nf
      _ ≤ ‖g₁ x - g₁ y‖ + ‖g₂ x - g₂ y‖ := norm_add_le _ _
      _ ≤ c₁ * ‖x - y‖ + c₂ * ‖x - y‖ := add_le_add (h₁.lipschitz x y) (h₂.lipschitz x y)
      _ = (c₁ + c₂) * ‖x - y‖ := by ring

private theorem hasLipschitzGrad_huberTerm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (R c d : ℝ) (hc : 0 ≤ c) (v : E) :
    TauCeti.HasLipschitzGrad (c * ‖v‖ ^ 2)
      (fun x ↦ c * huberLoss R (⟪v, x⟫ + d))
      (fun x ↦ (c * huberDeriv R (⟪v, x⟫ + d)) • v) := by
  refine ⟨mul_nonneg hc (sq_nonneg _), fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hlin : HasFDerivAt (fun x' : E ↦ ⟪v, x'⟫ + d) (innerSL ℝ v) x :=
      (innerSL ℝ v).hasFDerivAt.add_const d
    have hhub : HasDerivAt (fun u : ℝ ↦ c * huberLoss R u)
        (c * huberDeriv R (⟪v, x⟫ + d)) (⟪v, x⟫ + d) :=
      (hasDerivAt_huberLoss R (⟪v, x⟫ + d)).const_mul c
    refine (hhub.comp_hasFDerivAt x hlin).congr_fderiv ?_
    ext w
    simp [smul_eq_mul]
  · rw [← sub_smul, ← mul_sub, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc]
    have hdiff : |(⟪v, x⟫ + d) - (⟪v, y⟫ + d)| ≤ ‖v‖ * ‖x - y‖ := by
      rw [add_sub_add_right_eq_sub, ← inner_sub_right]
      exact abs_real_inner_le_norm v (x - y)
    calc c * |huberDeriv R (⟪v, x⟫ + d) - huberDeriv R (⟪v, y⟫ + d)| * ‖v‖
        ≤ c * |(⟪v, x⟫ + d) - (⟪v, y⟫ + d)| * ‖v‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (abs_huberDeriv_sub_le R _ _) hc) (norm_nonneg _)
      _ ≤ c * (‖v‖ * ‖x - y‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff hc) (norm_nonneg _)
      _ = (c * ‖v‖ ^ 2) * ‖x - y‖ := by ring

private theorem frobenius_inner_smul_left_matrix {m n : ℕ} (c : ℝ)
    (A B : Matrix (Fin m) (Fin n) ℝ) : ⟪c • A, B⟫ = c * ⟪A, B⟫ := by
  rw [frobenius_inner_eq_trace, frobenius_inner_eq_trace, Matrix.transpose_smul,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

private theorem frobenius_inner_add_left_matrix {m n : ℕ}
    (A B C : Matrix (Fin m) (Fin n) ℝ) : ⟪A + B, C⟫ = ⟪A, C⟫ + ⟪B, C⟫ := by
  rw [frobenius_inner_eq_trace, frobenius_inner_eq_trace, frobenius_inner_eq_trace,
    Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]

private theorem hasLipschitzGrad_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c₁ c₂ : ℝ} {f : E → ℝ} {g₁ g₂ : E → E} (h : TauCeti.HasLipschitzGrad c₁ f g₁)
    (hc : c₁ = c₂) (hg : g₁ = g₂) : TauCeti.HasLipschitzGrad c₂ f g₂ :=
  hc ▸ hg ▸ h

private theorem norm_smul_matrix {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖c • A‖ = |c| * ‖A‖ := by
  rw [← Matrix.matrixFrobNorm_eq_frobenius_norm, ← Matrix.matrixFrobNorm_eq_frobenius_norm,
    Matrix.matrixFrobNorm_smul, Real.norm_eq_abs]

/-! ### 1. Section 5.2: Lemma 5.1 — Substep Loss Identities and PSI Loss Evaluation -/

section Lemma51

private theorem lStep_loss_sub_eq {m n r : ℕ} {c_l : ℝ}
    {ℓ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g) {t₀ h : ℝ} (hh : 0 ≤ h)
    {U₁ : Matrix (Fin m) (Fin r) ℝ} (hU₁ : U₁.IsOrthonormalCols)
    {L : ℝ → Matrix (Fin n) (Fin r) ℝ}
    (hdL : ∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt L (-(g (U₁ * (L t)ᵀ))ᵀ * U₁) t) :
    ℓ (U₁ * (L (t₀ + h))ᵀ) - ℓ (U₁ * (L t₀)ᵀ) =
      -∫ t in t₀..(t₀ + h), ‖(g (U₁ * (L t)ᵀ))ᵀ * U₁‖ ^ 2 := by
  let YL : ℝ → Matrix (Fin m) (Fin n) ℝ := fun t ↦ U₁ * (L t)ᵀ
  have hdYL : ∀ t ∈ Set.Icc t₀ (t₀ + h),
      HasDerivAt YL (-(basisProj U₁ * g (YL t))) t := fun t ht ↦ by
    convert hasDerivAt_const_mul_transpose U₁ (hdL t ht) using 1
    simp only [YL, basisProj_def, Matrix.transpose_mul, Matrix.transpose_neg,
      Matrix.transpose_transpose, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have hd_loss : ∀ t ∈ Set.Icc t₀ (t₀ + h),
      HasDerivAt (fun s ↦ ℓ (YL s)) (-‖(g (YL t))ᵀ * U₁‖ ^ 2) t := fun t ht ↦ by
    have hcomp := hasDerivAt_comp_hasFDerivAt (hsmooth.hasFDerivAt (YL t)) (hdYL t ht)
    have hval : ⟪g (YL t), -(basisProj U₁ * g (YL t))⟫ = -‖(g (YL t))ᵀ * U₁‖ ^ 2 := by
      rw [inner_neg_right, frobenius_inner_basisProj_eq_norm_sq hU₁,
        ← Matrix.frobenius_norm_transpose ((g (YL t))ᵀ * U₁), Matrix.transpose_mul,
        Matrix.transpose_transpose, basisProj_def, Matrix.mul_assoc,
        norm_left_mul_of_orthonormal hU₁]
    rwa [hval] at hcomp
  have hYL_cont : ContinuousOn YL (Set.Icc t₀ (t₀ + h)) :=
    contOn_mul continuousOn_const (contOn_tr (contOn_of_deriv hdL))
  have hnorm_cont : ContinuousOn (fun t ↦ -‖(g (YL t))ᵀ * U₁‖ ^ 2) (Set.Icc t₀ (t₀ + h)) :=
    (((contOn_mul (contOn_tr (hsmooth.continuous_grad.comp_continuousOn hYL_cont))
      continuousOn_const).norm).pow 2).neg
  have hIcc : Set.uIcc t₀ (t₀ + h) = Set.Icc t₀ (t₀ + h) := Set.uIcc_of_le (by linarith)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hd_loss t (hIcc ▸ ht)) (hnorm_cont.mono (by rw [hIcc])).intervalIntegrable
  rw [intervalIntegral.integral_neg] at hftc
  exact hftc.symm

/-- Exact $K$-substep loss identity for the original continuous PSI (`IsPSIStep`). -/
theorem psiStep_kStep_loss_sub_eq {m n r : ℕ} {c_l : ℝ}
    {ℓ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g) {t₀ h : ℝ}
    {U₀ : Matrix (Fin m) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ : Matrix (Fin n) (Fin r) ℝ} {K : ℝ → Matrix (Fin m) (Fin r) ℝ}
    {U₁ : Matrix (Fin m) (Fin r) ℝ} {S : ℝ → Matrix (Fin r) (Fin r) ℝ}
    {L : ℝ → Matrix (Fin n) (Fin r) ℝ} {Y₁ : Matrix (Fin m) (Fin n) ℝ}
    (hstep : IsPSIStep g t₀ h U₀ S₀ V₀ K U₁ S L Y₁) :
    ℓ (K (t₀ + h) * V₀ᵀ) - ℓ (U₀ * S₀ * V₀ᵀ) =
      -∫ t in t₀..(t₀ + h), ‖g (K t * V₀ᵀ) * V₀‖ ^ 2 := by
  rcases isPSIStep_iff.mp hstep with ⟨hh, _, _, _, hK₀, hdK, _, _, _, _, _⟩
  let YK : ℝ → Matrix (Fin m) (Fin n) ℝ := fun t ↦ K t * V₀ᵀ
  have hdYK : ∀ t ∈ Set.Icc t₀ (t₀ + h),
      HasDerivAt YK (-g (YK t) * basisProj V₀) t := fun t ht ↦ by
    simpa only [YK, basisProj_def, Matrix.mul_assoc] using hasDerivAt_mul_const (hdK t ht) V₀ᵀ
  have hd_loss : ∀ t ∈ Set.Icc t₀ (t₀ + h),
      HasDerivAt (fun s ↦ ℓ (YK s)) (-‖g (YK t) * V₀‖ ^ 2) t := fun t ht ↦ by
    have hcomp := hasDerivAt_comp_hasFDerivAt (hsmooth.hasFDerivAt (YK t)) (hdYK t ht)
    have hval : ⟪g (YK t), -g (YK t) * basisProj V₀⟫ = -‖g (YK t) * V₀‖ ^ 2 := by
      rw [Matrix.neg_mul, inner_neg_right, basisProj_def, ← Matrix.mul_assoc,
        frobenius_inner_mul_right, real_inner_self_eq_norm_sq]
    rwa [hval] at hcomp
  have hYK_cont : ContinuousOn YK (Set.Icc t₀ (t₀ + h)) :=
    contOn_mul (contOn_of_deriv hdK) continuousOn_const
  have hnorm_cont : ContinuousOn (fun t ↦ -‖g (YK t) * V₀‖ ^ 2) (Set.Icc t₀ (t₀ + h)) :=
    (((contOn_mul (hsmooth.continuous_grad.comp_continuousOn hYK_cont)
      continuousOn_const).norm).pow 2).neg
  have hIcc : Set.uIcc t₀ (t₀ + h) = Set.Icc t₀ (t₀ + h) := Set.uIcc_of_le (by linarith)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hd_loss t (hIcc ▸ ht)) (hnorm_cont.mono (by rw [hIcc])).intervalIntegrable
  rw [intervalIntegral.integral_neg] at hftc
  simpa [YK, hK₀] using hftc.symm

/-- Exact $S$-substep loss identity for the original continuous PSI (`IsPSIStep`). -/
theorem psiStep_sStep_loss_sub_eq {m n r : ℕ} {c_l : ℝ}
    {ℓ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g) {t₀ h : ℝ}
    {U₀ : Matrix (Fin m) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ : Matrix (Fin n) (Fin r) ℝ} {K : ℝ → Matrix (Fin m) (Fin r) ℝ}
    {U₁ : Matrix (Fin m) (Fin r) ℝ} {S : ℝ → Matrix (Fin r) (Fin r) ℝ}
    {L : ℝ → Matrix (Fin n) (Fin r) ℝ} {Y₁ : Matrix (Fin m) (Fin n) ℝ}
    (hstep : IsPSIStep g t₀ h U₀ S₀ V₀ K U₁ S L Y₁) :
    ℓ (U₁ * S (t₀ + h) * V₀ᵀ) - ℓ (K (t₀ + h) * V₀ᵀ) =
      ∫ t in t₀..(t₀ + h), ‖U₁ᵀ * g (U₁ * S t * V₀ᵀ) * V₀‖ ^ 2 := by
  rcases isPSIStep_iff.mp hstep with ⟨hh, _, _, _, _, _, hS₀, hdS, _, _, _⟩
  let YS : ℝ → Matrix (Fin m) (Fin n) ℝ := fun t ↦ U₁ * S t * V₀ᵀ
  have hdYS : ∀ t ∈ Set.Icc t₀ (t₀ + h),
      HasDerivAt YS (U₁ * (U₁ᵀ * g (YS t) * V₀) * V₀ᵀ) t := fun t ht ↦
    hasDerivAt_mul_const (hasDerivAt_const_mul U₁ (hdS t ht)) V₀ᵀ
  have hd_loss : ∀ t ∈ Set.Icc t₀ (t₀ + h),
      HasDerivAt (fun s ↦ ℓ (YS s)) (‖U₁ᵀ * g (YS t) * V₀‖ ^ 2) t := fun t ht ↦ by
    have hcomp := hasDerivAt_comp_hasFDerivAt (hsmooth.hasFDerivAt (YS t)) (hdYS t ht)
    have hval : ⟪g (YS t), U₁ * (U₁ᵀ * g (YS t) * V₀) * V₀ᵀ⟫ =
        ‖U₁ᵀ * g (YS t) * V₀‖ ^ 2 := by
      rw [frobenius_inner_mul_right, frobenius_inner_mul_left, ← Matrix.mul_assoc,
        real_inner_self_eq_norm_sq]
    rwa [hval] at hcomp
  have hYS_cont : ContinuousOn YS (Set.Icc t₀ (t₀ + h)) :=
    contOn_mul (contOn_mul continuousOn_const (contOn_of_deriv hdS)) continuousOn_const
  have hnorm_cont :
      ContinuousOn (fun t ↦ ‖U₁ᵀ * g (YS t) * V₀‖ ^ 2) (Set.Icc t₀ (t₀ + h)) :=
    ((contOn_mul (contOn_mul continuousOn_const
      (hsmooth.continuous_grad.comp_continuousOn hYS_cont)) continuousOn_const).norm).pow 2
  have hIcc : Set.uIcc t₀ (t₀ + h) = Set.Icc t₀ (t₀ + h) := Set.uIcc_of_le (by linarith)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hd_loss t (hIcc ▸ ht)) (hnorm_cont.mono (by rw [hIcc])).intervalIntegrable
  simpa [YS, hS₀] using hftc.symm

/-- Exact $L$-substep loss identity for the original continuous PSI (`IsPSIStep`). -/
theorem psiStep_lStep_loss_sub_eq {m n r : ℕ} {c_l : ℝ}
    {ℓ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g) {t₀ h : ℝ}
    {U₀ : Matrix (Fin m) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ : Matrix (Fin n) (Fin r) ℝ} {K : ℝ → Matrix (Fin m) (Fin r) ℝ}
    {U₁ : Matrix (Fin m) (Fin r) ℝ} {S : ℝ → Matrix (Fin r) (Fin r) ℝ}
    {L : ℝ → Matrix (Fin n) (Fin r) ℝ} {Y₁ : Matrix (Fin m) (Fin n) ℝ}
    (hstep : IsPSIStep g t₀ h U₀ S₀ V₀ K U₁ S L Y₁) :
    ℓ Y₁ - ℓ (U₁ * S (t₀ + h) * V₀ᵀ) =
      -∫ t in t₀..(t₀ + h), ‖(g (U₁ * (L t)ᵀ))ᵀ * U₁‖ ^ 2 := by
  rcases isPSIStep_iff.mp hstep with ⟨hh, _, _, hU₁, _, _, _, _, hL₀, hdL, hY₁⟩
  have hsub := lStep_loss_sub_eq hsmooth hh hU₁ hdL
  have hL0_eq : U₁ * (L t₀)ᵀ = U₁ * S (t₀ + h) * V₀ᵀ := by
    rw [hL₀, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rwa [← hY₁, hL0_eq] at hsub

/-- Exact three-substep telescoping loss identity for the original continuous PSI. -/
theorem psiStep_loss_sub_eq_integrals {m n r : ℕ} {c_l : ℝ}
    {ℓ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g) {t₀ h : ℝ}
    {U₀ : Matrix (Fin m) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ : Matrix (Fin n) (Fin r) ℝ} {K : ℝ → Matrix (Fin m) (Fin r) ℝ}
    {U₁ : Matrix (Fin m) (Fin r) ℝ} {S : ℝ → Matrix (Fin r) (Fin r) ℝ}
    {L : ℝ → Matrix (Fin n) (Fin r) ℝ} {Y₁ : Matrix (Fin m) (Fin n) ℝ}
    (hstep : IsPSIStep g t₀ h U₀ S₀ V₀ K U₁ S L Y₁) :
    ℓ Y₁ - ℓ (U₀ * S₀ * V₀ᵀ) =
      -(∫ t in t₀..(t₀ + h), ‖g (K t * V₀ᵀ) * V₀‖ ^ 2) +
        (∫ t in t₀..(t₀ + h), ‖U₁ᵀ * g (U₁ * S t * V₀ᵀ) * V₀‖ ^ 2) -
        (∫ t in t₀..(t₀ + h), ‖(g (U₁ * (L t)ᵀ))ᵀ * U₁‖ ^ 2) := by
  have hK := psiStep_kStep_loss_sub_eq hsmooth hstep
  have hS := psiStep_sStep_loss_sub_eq hsmooth hstep
  have hL := psiStep_lStep_loss_sub_eq hsmooth hstep
  linarith

/-- **Lemma 5.1 (`\label{remark:decent_PSI}`): Loss evaluation of the original PSI**:
`ℓ Y₁ ≤ ℓ (U₀ * S₀ * V₀ᵀ) - α_K ^ 2 * h + α_S ^ 2 * h - α_L ^ 2 * h`. -/
theorem psiStep_loss_le {m n r : ℕ} {c_l : ℝ}
    {ℓ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g) {t₀ h : ℝ}
    {U₀ : Matrix (Fin m) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ : Matrix (Fin n) (Fin r) ℝ} {K : ℝ → Matrix (Fin m) (Fin r) ℝ}
    {U₁ : Matrix (Fin m) (Fin r) ℝ} {S : ℝ → Matrix (Fin r) (Fin r) ℝ}
    {L : ℝ → Matrix (Fin n) (Fin r) ℝ} {Y₁ : Matrix (Fin m) (Fin n) ℝ}
    (hstep : IsPSIStep g t₀ h U₀ S₀ V₀ K U₁ S L Y₁) :
    let α_K := sInf ((fun s ↦ ‖g (K s * V₀ᵀ) * V₀‖) '' Set.Icc t₀ (t₀ + h))
    let α_S := sSup ((fun s ↦ ‖U₁ᵀ * g (U₁ * S s * V₀ᵀ) * V₀‖) '' Set.Icc t₀ (t₀ + h))
    let α_L := sInf ((fun s ↦ ‖(g (U₁ * (L s)ᵀ))ᵀ * U₁‖) '' Set.Icc t₀ (t₀ + h))
    0 ≤ α_K ∧ 0 ≤ α_S ∧ 0 ≤ α_L ∧
      (∃ s ∈ Set.Icc t₀ (t₀ + h), ‖g (K s * V₀ᵀ) * V₀‖ = α_K) ∧
      (∃ s ∈ Set.Icc t₀ (t₀ + h), ‖U₁ᵀ * g (U₁ * S s * V₀ᵀ) * V₀‖ = α_S) ∧
      (∃ s ∈ Set.Icc t₀ (t₀ + h), ‖(g (U₁ * (L s)ᵀ))ᵀ * U₁‖ = α_L) ∧
      ℓ Y₁ ≤ ℓ (U₀ * S₀ * V₀ᵀ) - α_K ^ 2 * h + α_S ^ 2 * h - α_L ^ 2 * h := by
  rcases isPSIStep_iff.mp hstep with ⟨hh, _, _, _, _, hdK, _, hdS, _, hdL, _⟩
  have hle : t₀ ≤ t₀ + h := le_add_of_nonneg_right hh
  let fK : ℝ → ℝ := fun s ↦ ‖g (K s * V₀ᵀ) * V₀‖
  let fS : ℝ → ℝ := fun s ↦ ‖U₁ᵀ * g (U₁ * S s * V₀ᵀ) * V₀‖
  let fL : ℝ → ℝ := fun s ↦ ‖(g (U₁ * (L s)ᵀ))ᵀ * U₁‖
  have hfK_cont : ContinuousOn fK (Set.Icc t₀ (t₀ + h)) :=
    (contOn_mul (hsmooth.continuous_grad.comp_continuousOn
      (contOn_mul (contOn_of_deriv hdK) continuousOn_const)) continuousOn_const).norm
  have hfS_cont : ContinuousOn fS (Set.Icc t₀ (t₀ + h)) :=
    (contOn_mul (contOn_mul continuousOn_const (hsmooth.continuous_grad.comp_continuousOn
      (contOn_mul (contOn_mul continuousOn_const (contOn_of_deriv hdS))
        continuousOn_const))) continuousOn_const).norm
  have hfL_cont : ContinuousOn fL (Set.Icc t₀ (t₀ + h)) :=
    (contOn_mul (contOn_tr (hsmooth.continuous_grad.comp_continuousOn
      (contOn_mul continuousOn_const (contOn_tr (contOn_of_deriv hdL)))))
      continuousOn_const).norm
  obtain ⟨hK_nn, _, hK_att, _, hK_lb, _⟩ :=
    compact_image_min_max_attained hle hfK_cont fun s _ ↦ norm_nonneg _
  obtain ⟨_, hS_nn, _, hS_att, _, hS_ub⟩ :=
    compact_image_min_max_attained hle hfS_cont fun s _ ↦ norm_nonneg _
  obtain ⟨hL_nn, _, hL_att, _, hL_lb, _⟩ :=
    compact_image_min_max_attained hle hfL_cont fun s _ ↦ norm_nonneg _
  dsimp only
  refine ⟨hK_nn, hS_nn, hL_nn, hK_att, hS_att, hL_att, ?_⟩
  have hK_int := sq_mul_le_integral_sq hle hfK_cont hK_nn hK_lb
  have hS_int := integral_sq_le_sq_mul hle hfS_cont (fun s _ ↦ norm_nonneg _) hS_ub
  have hL_int := sq_mul_le_integral_sq hle hfL_cont hL_nn hL_lb
  rw [add_sub_cancel_left] at hK_int hS_int hL_int
  have hsub := psiStep_loss_sub_eq_integrals hsmooth hstep
  linarith

end Lemma51

/-! ### 2. Section 5.2: Remark 1 — PSI Loss-Increase Criterion and Counterexample Witness -/

section Remark52

/-- **Remark 1 (`\label{remark:counter_example_PSIorig}`)**: if the integrated $K$- and $L$-step
dissipations do not exceed the integrated $S$-step ascent, then `ℓ (U₀ * S₀ * V₀ᵀ) ≤ ℓ Y₁`. -/
theorem psiStep_loss_le_of_integrals_le {m n r : ℕ} {c_l : ℝ}
    {ℓ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g) {t₀ h : ℝ}
    {U₀ : Matrix (Fin m) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ : Matrix (Fin n) (Fin r) ℝ} {K : ℝ → Matrix (Fin m) (Fin r) ℝ}
    {U₁ : Matrix (Fin m) (Fin r) ℝ} {S : ℝ → Matrix (Fin r) (Fin r) ℝ}
    {L : ℝ → Matrix (Fin n) (Fin r) ℝ} {Y₁ : Matrix (Fin m) (Fin n) ℝ}
    (hstep : IsPSIStep g t₀ h U₀ S₀ V₀ K U₁ S L Y₁)
    (hle : (∫ t in t₀..(t₀ + h), ‖g (K t * V₀ᵀ) * V₀‖ ^ 2) +
        (∫ t in t₀..(t₀ + h), ‖(g (U₁ * (L t)ᵀ))ᵀ * U₁‖ ^ 2) ≤
      ∫ t in t₀..(t₀ + h), ‖U₁ᵀ * g (U₁ * S t * V₀ᵀ) * V₀‖ ^ 2) :
    ℓ (U₀ * S₀ * V₀ᵀ) ≤ ℓ Y₁ := by
  have hsub := psiStep_loss_sub_eq_integrals hsmooth hstep
  linarith

/-- Strict loss-increase criterion for Remark 1: strict substep integral inequality yields
`ℓ (U₀ * S₀ * V₀ᵀ) < ℓ Y₁`. -/
theorem psiStep_loss_lt_of_integrals_lt {m n r : ℕ} {c_l : ℝ}
    {ℓ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g) {t₀ h : ℝ}
    {U₀ : Matrix (Fin m) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ : Matrix (Fin n) (Fin r) ℝ} {K : ℝ → Matrix (Fin m) (Fin r) ℝ}
    {U₁ : Matrix (Fin m) (Fin r) ℝ} {S : ℝ → Matrix (Fin r) (Fin r) ℝ}
    {L : ℝ → Matrix (Fin n) (Fin r) ℝ} {Y₁ : Matrix (Fin m) (Fin n) ℝ}
    (hstep : IsPSIStep g t₀ h U₀ S₀ V₀ K U₁ S L Y₁)
    (hlt : (∫ t in t₀..(t₀ + h), ‖g (K t * V₀ᵀ) * V₀‖ ^ 2) +
        (∫ t in t₀..(t₀ + h), ‖(g (U₁ * (L t)ᵀ))ᵀ * U₁‖ ^ 2) <
      ∫ t in t₀..(t₀ + h), ‖U₁ᵀ * g (U₁ * S t * V₀ᵀ) * V₀‖ ^ 2) :
    ℓ (U₀ * S₀ * V₀ᵀ) < ℓ Y₁ := by
  have hsub := psiStep_loss_sub_eq_integrals hsmooth hstep
  linarith

private noncomputable def psiIncE1 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -1, 0]
private noncomputable def psiIncE2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 1]
private noncomputable def psiIncE3 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]

private noncomputable def psiIncLoss (W : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  4 * huberLoss 40 (⟪psiIncE1, W⟫ + (-1 / 3)) +
    6 * huberLoss 40 (⟪psiIncE2, W⟫ + 2 / 3) +
    4 * huberLoss 40 (⟪psiIncE3, W⟫ + 0)

private noncomputable def psiIncGrad (W : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (4 * huberDeriv 40 (⟪psiIncE1, W⟫ + (-1 / 3))) • psiIncE1 +
    (6 * huberDeriv 40 (⟪psiIncE2, W⟫ + 2 / 3)) • psiIncE2 +
    (4 * huberDeriv 40 (⟪psiIncE3, W⟫ + 0)) • psiIncE3

private theorem psiInc_inners (W : Matrix (Fin 2) (Fin 2) ℝ) :
    ⟪psiIncE1, W⟫ = W 0 0 - W 1 0 ∧
      ⟪psiIncE2, W⟫ = W 1 0 + W 1 1 ∧ ⟪psiIncE3, W⟫ = W 1 1 := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_two,
    psiIncE1, psiIncE2, psiIncE3, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one]
  refine ⟨by ring, by ring, by ring⟩

private theorem psiIncLoss_hasLipschitzGrad :
    TauCeti.HasLipschitzGrad 24 psiIncLoss psiIncGrad := by
  have h1 := hasLipschitzGrad_huberTerm (40 : ℝ) 4 (-1 / 3) (by norm_num) psiIncE1
  have h2 := hasLipschitzGrad_huberTerm (40 : ℝ) 6 (2 / 3) (by norm_num) psiIncE2
  have h3 := hasLipschitzGrad_huberTerm (40 : ℝ) 4 0 (by norm_num) psiIncE3
  have hsum := hasLipschitzGrad_add (hasLipschitzGrad_add h1 h2) h3
  have hE1 : ‖psiIncE1‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, (psiInc_inners psiIncE1).1]; norm_num [psiIncE1]
  have hE2 : ‖psiIncE2‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, (psiInc_inners psiIncE2).2.1]; norm_num [psiIncE2]
  have hE3 : ‖psiIncE3‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, (psiInc_inners psiIncE3).2.2]; norm_num [psiIncE3]
  have hc : 4 * ‖psiIncE1‖ ^ 2 + 6 * ‖psiIncE2‖ ^ 2 + 4 * ‖psiIncE3‖ ^ 2 = 24 := by
    rw [hE1, hE2, hE3]; norm_num
  refine hasLipschitzGrad_congr hsum hc ?_
  funext W
  refine ext_inner_right ℝ fun Y ↦ ?_
  dsimp only [psiIncGrad]
  rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, frobenius_inner_add_left_matrix, frobenius_inner_add_left_matrix,
    frobenius_inner_smul_left_matrix, frobenius_inner_smul_left_matrix,
    frobenius_inner_smul_left_matrix]

private theorem psiIncGrad_eval_box (W : Matrix (Fin 2) (Fin 2) ℝ)
    (h1 : |W 0 0 - W 1 0 - 1 / 3| ≤ 40) (h2 : |W 1 0 + W 1 1 + 2 / 3| ≤ 40)
    (h3 : |W 1 1| ≤ 40) :
    psiIncGrad W = !![4 * (W 0 0 - W 1 0 - 1 / 3), 0;
      -4 * (W 0 0 - W 1 0 - 1 / 3) + 6 * (W 1 0 + W 1 1 + 2 / 3),
      6 * (W 1 0 + W 1 1 + 2 / 3) + 4 * W 1 1] := by
  obtain ⟨hi1, hi2, hi3⟩ := psiInc_inners W
  unfold psiIncGrad
  rw [hi1, hi2, hi3, add_zero, show W 0 0 - W 1 0 + (-1 / 3) = W 0 0 - W 1 0 - 1 / 3 by ring,
    huberDeriv_eq_of_abs_le h1, huberDeriv_eq_of_abs_le h2, huberDeriv_eq_of_abs_le h3]
  ext i j; fin_cases i <;> fin_cases j <;> simp [psiIncE1, psiIncE2, psiIncE3]

private theorem psiIncLoss_eval_box (W : Matrix (Fin 2) (Fin 2) ℝ)
    (h1 : |W 0 0 - W 1 0 - 1 / 3| ≤ 40) (h2 : |W 1 0 + W 1 1 + 2 / 3| ≤ 40)
    (h3 : |W 1 1| ≤ 40) :
    psiIncLoss W = 2 * (W 0 0 - W 1 0 - 1 / 3) ^ 2 +
      3 * (W 1 0 + W 1 1 + 2 / 3) ^ 2 + 2 * (W 1 1) ^ 2 := by
  obtain ⟨hi1, hi2, hi3⟩ := psiInc_inners W
  unfold psiIncLoss
  rw [hi1, hi2, hi3, add_zero, show W 0 0 - W 1 0 + (-1 / 3) = W 0 0 - W 1 0 - 1 / 3 by ring,
    huberLoss_eq_sq_div_two_of_abs_le h1, huberLoss_eq_sq_div_two_of_abs_le h2,
    huberLoss_eq_sq_div_two_of_abs_le h3]
  ring

private theorem hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t :=
  (((hasDerivAt_id t).const_mul c).exp).congr_deriv (by simp [mul_comm])

/-- **Remark 1 explicit `2 × 2` rank-`1` loss-increase witness**: constructs a nonnegative
`C^{1,1}` loss `ℓ` with `TauCeti.HasLipschitzGrad c_l ℓ g`, `‖g W‖ ≤ B`, rank-`1` initial iterate
`U₀ * S₀ * V₀ᵀ`, and `IsPSIStep` over `[0, log 2]` satisfying `∫_K + ∫_L < ∫_S` and
`ℓ (U₀ * S₀ * V₀ᵀ) < ℓ Y₁`. -/
theorem exists_psiStep_loss_increase_witness :
    ∃ (c_l B t₀ h : ℝ) (ℓ : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
      (g : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (U₀ : Matrix (Fin 2) (Fin 1) ℝ) (S₀ : Matrix (Fin 1) (Fin 1) ℝ)
      (V₀ : Matrix (Fin 2) (Fin 1) ℝ) (K : ℝ → Matrix (Fin 2) (Fin 1) ℝ)
      (U₁ : Matrix (Fin 2) (Fin 1) ℝ) (S : ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (L : ℝ → Matrix (Fin 2) (Fin 1) ℝ) (Y₁ : Matrix (Fin 2) (Fin 2) ℝ),
      0 < c_l ∧ 0 < B ∧ 0 < h ∧ (∀ W, 0 ≤ ℓ W) ∧
        TauCeti.HasLipschitzGrad c_l ℓ g ∧ (∀ W, ‖g W‖ ≤ B) ∧
        (U₀ * S₀ * V₀ᵀ).rank = 1 ∧ IsPSIStep g t₀ h U₀ S₀ V₀ K U₁ S L Y₁ ∧
        (∫ t in t₀..(t₀ + h), ‖g (K t * V₀ᵀ) * V₀‖ ^ 2) +
          (∫ t in t₀..(t₀ + h), ‖(g (U₁ * (L t)ᵀ))ᵀ * U₁‖ ^ 2) <
          (∫ t in t₀..(t₀ + h), ‖U₁ᵀ * g (U₁ * S t * V₀ᵀ) * V₀‖ ^ 2) ∧
        ℓ (U₀ * S₀ * V₀ᵀ) < ℓ Y₁ := by
  let h : ℝ := Real.log 2
  have hh_pos : 0 < h := Real.log_pos (by norm_num)
  let U₀ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
  let S₀ : Matrix (Fin 1) (Fin 1) ℝ := !![1]
  let V₀ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
  let U₁ : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
  let K : ℝ → Matrix (Fin 2) (Fin 1) ℝ :=
    fun t ↦ !![(4 / 3) * Real.exp (-2 * t) - 1 / 3; (2 / 3) * Real.exp (-2 * t) - 2 / 3]
  let S : ℝ → Matrix (Fin 1) (Fin 1) ℝ :=
    fun t ↦ !![(1 / 30) * Real.exp (10 * t) - 8 / 15]
  let qp : ℝ → ℝ := fun t ↦ (168 / 5 + 7 / 12) * Real.exp (-16 * t) - 7 / 12
  let qm : ℝ → ℝ := fun t ↦ (168 / 5 + 1 / 3) * Real.exp (-4 * t) - 1 / 3
  let L : ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun t ↦ !![(qp t + qm t) / 2; (qp t - qm t) / 2]
  let Y₁ : Matrix (Fin 2) (Fin 2) ℝ := U₁ * (L h)ᵀ
  have hnn : ∀ W, 0 ≤ psiIncLoss W := fun W ↦ by
    unfold psiIncLoss
    linarith [huberLoss_nonneg (R := (40 : ℝ)) (u := ⟪psiIncE1, W⟫ + (-1 / 3)) (by norm_num),
      huberLoss_nonneg (R := (40 : ℝ)) (u := ⟪psiIncE2, W⟫ + 2 / 3) (by norm_num),
      huberLoss_nonneg (R := (40 : ℝ)) (u := ⟪psiIncE3, W⟫ + 0) (by norm_num)]
  have hB : ∀ W, ‖psiIncGrad W‖ ≤ 1000 := fun W ↦ by
    have hE1n : ‖psiIncE1‖ ≤ 2 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by
      rw [← real_inner_self_eq_norm_sq, (psiInc_inners psiIncE1).1]; norm_num [psiIncE1])
    have hE2n : ‖psiIncE2‖ ≤ 2 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by
      rw [← real_inner_self_eq_norm_sq, (psiInc_inners psiIncE2).2.1]; norm_num [psiIncE2])
    have hE3n : ‖psiIncE3‖ ≤ 1 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by
      rw [← real_inner_self_eq_norm_sq, (psiInc_inners psiIncE3).2.2]; norm_num [psiIncE3])
    have h1 := abs_huberDeriv_le (R := (40 : ℝ)) (t := ⟪psiIncE1, W⟫ + (-1 / 3)) (by norm_num)
    have h2 := abs_huberDeriv_le (R := (40 : ℝ)) (t := ⟪psiIncE2, W⟫ + 2 / 3) (by norm_num)
    have h3 := abs_huberDeriv_le (R := (40 : ℝ)) (t := ⟪psiIncE3, W⟫ + 0) (by norm_num)
    have hsc : ∀ (a u : ℝ) (E : Matrix (Fin 2) (Fin 2) ℝ) (B_E : ℝ),
        0 ≤ a → |huberDeriv 40 u| ≤ 40 → ‖E‖ ≤ B_E →
        ‖(a * huberDeriv 40 u) • E‖ ≤ a * 40 * B_E := fun a u E B_E ha hu hE ↦ by
      rw [norm_smul_matrix, abs_mul, abs_of_nonneg ha]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hu ha) hE (norm_nonneg _) (by linarith)
    have hn1 : ‖(4 * huberDeriv 40 (⟪psiIncE1, W⟫ + (-1 / 3))) • psiIncE1‖ ≤ 320 :=
      (hsc 4 _ psiIncE1 2 (by norm_num) h1 hE1n).trans (by norm_num)
    have hn2 : ‖(6 * huberDeriv 40 (⟪psiIncE2, W⟫ + 2 / 3)) • psiIncE2‖ ≤ 480 :=
      (hsc 6 _ psiIncE2 2 (by norm_num) h2 hE2n).trans (by norm_num)
    have hn3 : ‖(4 * huberDeriv 40 (⟪psiIncE3, W⟫ + 0)) • psiIncE3‖ ≤ 160 :=
      (hsc 4 _ psiIncE3 1 (by norm_num) h3 hE3n).trans (by norm_num)
    have htri : ‖psiIncGrad W‖ ≤ 320 + 480 + 160 := by
      unfold psiIncGrad
      exact (norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add hn1 hn2)) hn3)
    linarith
  have hrk : (U₀ * S₀ * V₀ᵀ).rank = 1 := by
    have hU0S0 : U₀ * S₀ = !![(1 : ℝ); (0 : ℝ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [U₀, S₀, Matrix.mul_apply]
    rw [hU0S0]
    exact rank_mul_finOne_eq_one _ V₀ (by simp) (by simp [V₀])
  have hexp_mul_log2 : ∀ c : ℝ, Real.exp (c * h) = (2 : ℝ) ^ c := fun c ↦ by
    dsimp only [h]; rw [mul_comm, Real.exp_mul, Real.exp_log zero_lt_two]
  have hexp_m2h : Real.exp (-2 * h) = 1 / 4 := by
    rw [hexp_mul_log2 (-2), show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg zero_le_two,
      Real.rpow_natCast]; norm_num
  have hexp_10h : Real.exp (10 * h) = 1024 := by
    rw [hexp_mul_log2 10, show (10 : ℝ) = (10 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  have hexp_m16h : Real.exp (-16 * h) = 1 / 65536 := by
    rw [hexp_mul_log2 (-16), show (-16 : ℝ) = -(16 : ℕ) by norm_num, Real.rpow_neg zero_le_two,
      Real.rpow_natCast]; norm_num
  have hexp_m4h : Real.exp (-4 * h) = 1 / 16 := by
    rw [hexp_mul_log2 (-4), show (-4 : ℝ) = -(4 : ℕ) by norm_num, Real.rpow_neg zero_le_two,
      Real.rpow_natCast]; norm_num
  have hdK : ∀ t ∈ Set.Icc (0 : ℝ) (0 + h), HasDerivAt K (-psiIncGrad (K t * V₀ᵀ) * V₀) t := by
    intro t ht; rw [zero_add] at ht
    have he1 : Real.exp (-(2 * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    have he0 : 0 ≤ Real.exp (-(2 * t)) := (Real.exp_pos _).le
    have hKV : K t * V₀ᵀ =
        !![(4 / 3) * Real.exp (-2 * t) - 1 / 3, 0; (2 / 3) * Real.exp (-2 * t) - 2 / 3, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [K, V₀, Matrix.mul_apply]
    have hg : psiIncGrad (K t * V₀ᵀ) = !![4 * ((2 / 3) * Real.exp (-2 * t)), 0;
        2 * ((2 / 3) * Real.exp (-2 * t)), 6 * ((2 / 3) * Real.exp (-2 * t))] := by
      rw [hKV, psiIncGrad_eval_box]
      · ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
      · rw [abs_le]; simp; constructor <;> linarith
      · rw [abs_le]; simp; constructor <;> linarith
      · simp
    have hrhs : -psiIncGrad (K t * V₀ᵀ) * V₀ =
        !![(-8 / 3) * Real.exp (-2 * t); (-4 / 3) * Real.exp (-2 * t)] := by
      rw [hg]; ext i j; fin_cases i <;> fin_cases j <;> simp [V₀, Matrix.mul_apply] <;> ring
    rw [hrhs]; refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j
    · exact (((hasDerivAt_exp_mul (-2) t).const_mul (4 / 3)).sub_const (1 / 3)).congr_deriv
        (by simp; ring)
    · exact (((hasDerivAt_exp_mul (-2) t).const_mul (2 / 3)).sub_const (2 / 3)).congr_deriv
        (by simp; ring)
  have hdS : ∀ t ∈ Set.Icc (0 : ℝ) (0 + h),
      HasDerivAt S (U₁ᵀ * psiIncGrad (U₁ * S t * V₀ᵀ) * V₀) t := by
    intro t ht; rw [zero_add] at ht
    have he_lo : 1 ≤ Real.exp (10 * t) := Real.one_le_exp (by linarith [ht.1])
    have he_hi : Real.exp (10 * t) ≤ 1024 :=
      hexp_10h ▸ Real.exp_le_exp.mpr (by linarith [ht.2])
    have hUSV : U₁ * S t * V₀ᵀ = !![0, 0; (1 / 30) * Real.exp (10 * t) - 8 / 15, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [U₁, S, V₀, Matrix.mul_apply]
    have hg : psiIncGrad (U₁ * S t * V₀ᵀ) =
        !![4 * (-(1 / 30 * Real.exp (10 * t)) + 1 / 5), 0;
          (1 / 3) * Real.exp (10 * t), 6 * ((1 / 30) * Real.exp (10 * t) + 2 / 15)] := by
      rw [hUSV, psiIncGrad_eval_box]
      · ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
      · rw [abs_le]; simp; constructor <;> linarith
      · rw [abs_le]; simp; constructor <;> linarith
      · simp
    have hrhs : U₁ᵀ * psiIncGrad (U₁ * S t * V₀ᵀ) * V₀ = !![(1 / 3) * Real.exp (10 * t)] := by
      rw [hg]; ext i j; fin_cases i; fin_cases j;
        simp [U₁, V₀, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hrhs]; refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
    fin_cases i; fin_cases j
    exact (((hasDerivAt_exp_mul 10 t).const_mul (1 / 30)).sub_const (8 / 15)).congr_deriv
      (by simp; ring)
  have hdL : ∀ t ∈ Set.Icc (0 : ℝ) (0 + h),
      HasDerivAt L (-(psiIncGrad (U₁ * (L t)ᵀ))ᵀ * U₁) t := by
    intro t ht; rw [zero_add] at ht
    have h16_lo : 1 / 65536 ≤ Real.exp (-16 * t) :=
      hexp_m16h ▸ Real.exp_le_exp.mpr (by linarith [ht.2])
    have h16_hi : Real.exp (-16 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    have h4_lo : 1 / 16 ≤ Real.exp (-4 * t) :=
      hexp_m4h ▸ Real.exp_le_exp.mpr (by linarith [ht.2])
    have h4_hi : Real.exp (-4 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    have hqp_lo : -7 / 12 ≤ qp t := by dsimp only [qp]; linarith
    have hqp_hi : qp t ≤ 168 / 5 := by dsimp only [qp]; linarith
    have hqm_lo : -1 / 3 ≤ qm t := by dsimp only [qm]; linarith
    have hqm_hi : qm t ≤ 168 / 5 := by dsimp only [qm]; linarith
    have hUL : U₁ * (L t)ᵀ = !![0, 0; (qp t + qm t) / 2, (qp t - qm t) / 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [U₁, L, Matrix.mul_apply]
    have hg : psiIncGrad (U₁ * (L t)ᵀ) =
        !![4 * (-(qp t + qm t) / 2 - 1 / 3), 0;
          8 * qp t + 2 * qm t + 16 / 3, 8 * qp t - 2 * qm t + 4] := by
      rw [hUL, psiIncGrad_eval_box]
      · ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
      · rw [abs_le]; simp; constructor <;> linarith
      · rw [abs_le]; simp; constructor <;> linarith
      · rw [abs_le]; simp; constructor <;> linarith
    have hrhs : -(psiIncGrad (U₁ * (L t)ᵀ))ᵀ * U₁ =
        !![-8 * qp t - 2 * qm t - 16 / 3; -8 * qp t + 2 * qm t - 4] := by
      rw [hg]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [U₁, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [hrhs]
    have hqp_d : HasDerivAt qp (-16 * (168 / 5 + 7 / 12) * Real.exp (-16 * t)) t :=
      (((hasDerivAt_exp_mul (-16) t).const_mul (168 / 5 + 7 / 12)).sub_const
        (7 / 12)).congr_deriv (by ring)
    have hqm_d : HasDerivAt qm (-4 * (168 / 5 + 1 / 3) * Real.exp (-4 * t)) t :=
      (((hasDerivAt_exp_mul (-4) t).const_mul (168 / 5 + 1 / 3)).sub_const
        (1 / 3)).congr_deriv (by ring)
    refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j
    · exact ((hqp_d.add hqm_d).div_const 2).congr_deriv (by simp [qp, qm]; ring)
    · exact ((hqp_d.sub hqm_d).div_const 2).congr_deriv (by simp [qp, qm]; ring)
  have hstep : IsPSIStep psiIncGrad 0 h U₀ S₀ V₀ K U₁ S L Y₁ := by
    rw [isPSIStep_iff]
    refine ⟨hh_pos.le, isOrthonormalCols_fin2_e0, isOrthonormalCols_fin2_e0,
      isOrthonormalCols_fin2_e1, ?_, hdK, ?_, hdS, ?_, hdL, by simp [Y₁]⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [K, U₀, S₀, Matrix.mul_apply]; norm_num
    · dsimp only [K, U₁, S]; rw [zero_add, hexp_m2h]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> norm_num
    · dsimp only [L, V₀, S, qp, qm]; rw [zero_add, hexp_10h]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]; norm_num
  have hlt_loss : psiIncLoss (U₀ * S₀ * V₀ᵀ) < psiIncLoss Y₁ := by
    have hY0 : U₀ * S₀ * V₀ᵀ = !![1, 0; 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [U₀, S₀, V₀, Matrix.mul_apply]
    have hY1_eq : Y₁ = !![0, 0; (qp h + qm h) / 2, (qp h - qm h) / 2] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        (dsimp only [Y₁]; rw [Matrix.mul_apply]; simp [U₁, L])
    have hqp_h : qp h = (168 / 5 + 7 / 12) * (1 / 65536) - 7 / 12 := by
      dsimp only [qp]; rw [hexp_m16h]
    have hqm_h : qm h = (168 / 5 + 1 / 3) * (1 / 16) - 1 / 3 := by
      dsimp only [qm]; rw [hexp_m4h]
    have hloss0 : psiIncLoss (U₀ * S₀ * V₀ᵀ) = 20 / 9 := by
      rw [hY0, psiIncLoss_eval_box] <;> norm_num
    have hloss1 : psiIncLoss Y₁ = 2 * (-(qp h + qm h) / 2 - 1 / 3) ^ 2 +
        3 * (qp h + 2 / 3) ^ 2 + 2 * ((qp h - qm h) / 2) ^ 2 := by
      rw [hY1_eq, psiIncLoss_eval_box]
      · simp; ring
      · simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_fin_one, Matrix.cons_val_one, zero_sub, one_div]
        rw [hqp_h, hqm_h, abs_le]; norm_num
      · simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_fin_one, Matrix.cons_val_one]
        rw [hqp_h, hqm_h, abs_le]; norm_num
      · simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        rw [hqp_h, hqm_h, abs_le]; norm_num
    rw [hloss0, hloss1, hqp_h, hqm_h]; norm_num
  have hlt_int :
      (∫ t in (0 : ℝ)..(0 + h), ‖psiIncGrad (K t * V₀ᵀ) * V₀‖ ^ 2) +
        (∫ t in (0 : ℝ)..(0 + h), ‖(psiIncGrad (U₁ * (L t)ᵀ))ᵀ * U₁‖ ^ 2) <
      ∫ t in (0 : ℝ)..(0 + h), ‖U₁ᵀ * psiIncGrad (U₁ * S t * V₀ᵀ) * V₀‖ ^ 2 := by
    have hsub := psiStep_loss_sub_eq_integrals psiIncLoss_hasLipschitzGrad hstep
    linarith
  exact ⟨24, 1000, 0, h, psiIncLoss, psiIncGrad, U₀, S₀, V₀, K, U₁, S, L, Y₁,
    by norm_num, by norm_num, hh_pos, hnn, psiIncLoss_hasLipschitzGrad, hB, hrk, hstep,
    hlt_int, hlt_loss⟩

end Remark52

/-! ### 3. Section 5.3: Theorem 5.2 — Robust Error Bound of the Backward-Corrected PSI -/

section Theorem53

/-- Equivalence between `IsPSIStep g` and `NumericalAnalysis.IsProjectorSplittingStep (-g)` for
the negated gradient flow ODE $\dot W = -g(W)$. -/
theorem isPSIStep_iff_isProjectorSplittingStep_neg {m n r : ℕ}
    (g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (t₀ h : ℝ)
    (U₀ : Matrix (Fin m) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ)
    (V₀ : Matrix (Fin n) (Fin r) ℝ) (K : ℝ → Matrix (Fin m) (Fin r) ℝ)
    (U₁ : Matrix (Fin m) (Fin r) ℝ) (S : ℝ → Matrix (Fin r) (Fin r) ℝ)
    (L : ℝ → Matrix (Fin n) (Fin r) ℝ) (Y₁ : Matrix (Fin m) (Fin n) ℝ) :
    IsPSIStep g t₀ h U₀ S₀ V₀ K U₁ S L Y₁ ↔
      NumericalAnalysis.IsProjectorSplittingStep (-g) t₀ h U₀ S₀ V₀ K U₁ S L Y₁ := by
  rw [isPSIStep_iff, NumericalAnalysis.isProjectorSplittingStep_iff]
  simp only [Pi.neg_apply, Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg, neg_neg]

private theorem lipschitzWith_vK {m n r : ℕ} {c_l : ℝ}
    {ℓ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g)
    {V₀ : Matrix (Fin n) (Fin r) ℝ} (hV₀ : V₀.IsOrthonormalCols) :
    LipschitzWith c_l.toNNReal (fun K' : Matrix (Fin m) (Fin r) ℝ ↦ -g (K' * V₀ᵀ) * V₀) := by
  refine LipschitzWith.of_dist_le_mul fun K₁ K₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal c_l hsmooth.nonneg]
  have hdiff : -g (K₁ * V₀ᵀ) * V₀ - (-g (K₂ * V₀ᵀ) * V₀) =
      (g (K₂ * V₀ᵀ) - g (K₁ * V₀ᵀ)) * V₀ := by
    rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.sub_mul]; abel
  calc ‖-g (K₁ * V₀ᵀ) * V₀ - (-g (K₂ * V₀ᵀ) * V₀)‖
      ≤ ‖g (K₂ * V₀ᵀ) - g (K₁ * V₀ᵀ)‖ := hdiff ▸ norm_mul_of_orthonormal hV₀ _
    _ ≤ c_l * ‖K₂ * V₀ᵀ - K₁ * V₀ᵀ‖ := hsmooth.lipschitz _ _
    _ = c_l * ‖K₁ - K₂‖ := by
        rw [← Matrix.sub_mul, norm_right_mul_transpose_of_orthonormal hV₀, norm_sub_rev]

private theorem lipschitzWith_vS {m n r : ℕ} {c_l : ℝ}
    {ℓ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g)
    {U₁ : Matrix (Fin m) (Fin r) ℝ} (hU₁ : U₁.IsOrthonormalCols)
    {V₀ : Matrix (Fin n) (Fin r) ℝ} (hV₀ : V₀.IsOrthonormalCols) :
    LipschitzWith c_l.toNNReal
      (fun S' : Matrix (Fin r) (Fin r) ℝ ↦ U₁ᵀ * g (U₁ * S' * V₀ᵀ) * V₀) := by
  refine LipschitzWith.of_dist_le_mul fun S₁ S₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal c_l hsmooth.nonneg]
  have hdiff : U₁ᵀ * g (U₁ * S₁ * V₀ᵀ) * V₀ - U₁ᵀ * g (U₁ * S₂ * V₀ᵀ) * V₀ =
      U₁ᵀ * ((g (U₁ * S₁ * V₀ᵀ) - g (U₁ * S₂ * V₀ᵀ)) * V₀) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [hdiff, ← norm_left_mul_of_orthonormal hU₁, ← Matrix.mul_assoc, ← basisProj_def]
  calc ‖basisProj U₁ * ((g (U₁ * S₁ * V₀ᵀ) - g (U₁ * S₂ * V₀ᵀ)) * V₀)‖
      ≤ ‖(g (U₁ * S₁ * V₀ᵀ) - g (U₁ * S₂ * V₀ᵀ)) * V₀‖ := norm_basisProj_mul_le hU₁ _
    _ ≤ ‖g (U₁ * S₁ * V₀ᵀ) - g (U₁ * S₂ * V₀ᵀ)‖ := norm_mul_of_orthonormal hV₀ _
    _ ≤ c_l * ‖U₁ * S₁ * V₀ᵀ - U₁ * S₂ * V₀ᵀ‖ := hsmooth.lipschitz _ _
    _ = c_l * ‖S₁ - S₂‖ := by
        rw [show U₁ * S₁ * V₀ᵀ - U₁ * S₂ * V₀ᵀ = U₁ * ((S₁ - S₂) * V₀ᵀ) by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc],
          norm_left_mul_of_orthonormal hU₁, norm_right_mul_transpose_of_orthonormal hV₀]

private theorem lipschitzWith_vL {m n r : ℕ} {c_l : ℝ}
    {ℓ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g)
    {U₁ : Matrix (Fin m) (Fin r) ℝ} (hU₁ : U₁.IsOrthonormalCols) :
    LipschitzWith c_l.toNNReal
      (fun L' : Matrix (Fin n) (Fin r) ℝ ↦ -(g (U₁ * L'ᵀ))ᵀ * U₁) := by
  refine LipschitzWith.of_dist_le_mul fun L₁ L₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal c_l hsmooth.nonneg]
  have hdiff : -(g (U₁ * L₁ᵀ))ᵀ * U₁ - (-(g (U₁ * L₂ᵀ))ᵀ * U₁) =
      (g (U₁ * L₂ᵀ) - g (U₁ * L₁ᵀ))ᵀ * U₁ := by
    rw [Matrix.neg_mul, Matrix.neg_mul, sub_neg_eq_add, neg_add_eq_sub, ← Matrix.sub_mul,
      ← Matrix.transpose_sub]
  calc ‖-(g (U₁ * L₁ᵀ))ᵀ * U₁ - (-(g (U₁ * L₂ᵀ))ᵀ * U₁)‖
      ≤ ‖(g (U₁ * L₂ᵀ) - g (U₁ * L₁ᵀ))ᵀ‖ := hdiff ▸ norm_mul_of_orthonormal hU₁ _
    _ = ‖g (U₁ * L₂ᵀ) - g (U₁ * L₁ᵀ)‖ := Matrix.frobenius_norm_transpose _
    _ ≤ c_l * ‖U₁ * L₂ᵀ - U₁ * L₁ᵀ‖ := hsmooth.lipschitz _ _
    _ = c_l * ‖L₁ - L₂‖ := by
        rw [← Matrix.mul_sub, ← Matrix.transpose_sub, norm_left_mul_of_orthonormal hU₁,
          Matrix.frobenius_norm_transpose, norm_sub_rev]

/-- Existence of a continuous bc-PSI step (`IsBCPSIStep`) from any orthonormal factor tuple
`(U₀, S₀, V₀)` under `TauCeti.HasLipschitzGrad`. -/
theorem exists_bcPSIStep {m n r : ℕ} {c_l : ℝ} {ℓ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g) (t₀ : ℝ) {h : ℝ} (hh : 0 ≤ h)
    {U₀ : Matrix (Fin m) (Fin r) ℝ} (hU₀ : U₀.IsOrthonormalCols)
    (S₀ : Matrix (Fin r) (Fin r) ℝ)
    {V₀ : Matrix (Fin n) (Fin r) ℝ} (hV₀ : V₀.IsOrthonormalCols) :
    ∃ (K : ℝ → Matrix (Fin m) (Fin r) ℝ) (U₁ : Matrix (Fin m) (Fin r) ℝ)
      (L : ℝ → Matrix (Fin n) (Fin r) ℝ) (Y₁ : Matrix (Fin m) (Fin n) ℝ),
      IsBCPSIStep g t₀ h U₀ S₀ V₀ K U₁ L Y₁ := by
  let vK := fun K' : Matrix (Fin m) (Fin r) ℝ ↦ -g (K' * V₀ᵀ) * V₀
  have hvK := lipschitzWith_vK hsmooth hV₀
  let K : ℝ → Matrix (Fin m) (Fin r) ℝ :=
    fun t ↦ TauCeti.flowOfLipschitz vK hvK (t - t₀) (U₀ * S₀)
  let D := Matrix.canonicalThinSVD (K (t₀ + h))
  have hD := Matrix.isOrderedThinSVD_canonicalThinSVD (K (t₀ + h))
  let hmin : min m r = r := min_eq_right hU₀.le_of_fin
  let D' := D.castRank hmin
  have hD' : D'.IsCompactSVD (K (t₀ + h)) := hD.1.castRank hmin
  let U₁ : Matrix (Fin m) (Fin r) ℝ := D'.U
  have hU₁ : U₁.IsOrthonormalCols := hD'.1
  have hK_ann : (1 - basisProj U₁) * K (t₀ + h) = 0 := by
    rw [hD'.2.2.2, Matrix.CompactSVD.eval_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      one_sub_basisProj_mul_self_of_orthonormal hU₁, Matrix.zero_mul, Matrix.zero_mul]
  let vL := fun L' : Matrix (Fin n) (Fin r) ℝ ↦ -(g (U₁ * L'ᵀ))ᵀ * U₁
  have hvL := lipschitzWith_vL hsmooth hU₁
  let L : ℝ → Matrix (Fin n) (Fin r) ℝ :=
    fun t ↦ TauCeti.flowOfLipschitz vL hvL (t - t₀) (V₀ * (U₁ᵀ * U₀ * S₀)ᵀ)
  refine ⟨K, U₁, L, U₁ * (L (t₀ + h))ᵀ, isBCPSIStep_iff.mpr
    ⟨hh, hU₀, hV₀, hU₁, by simp [K], fun t _ ↦ hasDerivAt_flow_shift hvK (U₀ * S₀) t₀ t,
      hK_ann, by simp [L], fun t _ ↦ hasDerivAt_flow_shift hvL _ t₀ t, rfl⟩⟩

/-- Given any continuous bc-PSI step `(K, U₁, L_bar, Y_bar₁)`, there exists a paired original PSI
step `(S_tilde, L_tilde, Y_tilde₁)` sharing the exact same `K` and `U₁`. -/
theorem exists_psiStep_of_bcPSIStep {m n r : ℕ} {c_l : ℝ}
    {ℓ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g) {t₀ h : ℝ}
    {U₀ : Matrix (Fin m) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ : Matrix (Fin n) (Fin r) ℝ} {K : ℝ → Matrix (Fin m) (Fin r) ℝ}
    {U₁ : Matrix (Fin m) (Fin r) ℝ} {L_bar : ℝ → Matrix (Fin n) (Fin r) ℝ}
    {Y_bar₁ : Matrix (Fin m) (Fin n) ℝ}
    (hbc : IsBCPSIStep g t₀ h U₀ S₀ V₀ K U₁ L_bar Y_bar₁) :
    ∃ (S_tilde : ℝ → Matrix (Fin r) (Fin r) ℝ) (L_tilde : ℝ → Matrix (Fin n) (Fin r) ℝ)
      (Y_tilde₁ : Matrix (Fin m) (Fin n) ℝ),
      IsPSIStep g t₀ h U₀ S₀ V₀ K U₁ S_tilde L_tilde Y_tilde₁ := by
  rcases isBCPSIStep_iff.mp hbc with ⟨hh, hU₀, hV₀, hU₁, hK₀, hdK, hK_ann, _, _, _⟩
  let S_init : Matrix (Fin r) (Fin r) ℝ := U₁ᵀ * K (t₀ + h)
  have hUS_init : U₁ * S_init = K (t₀ + h) := by
    have hsub := hK_ann
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, basisProj_def, Matrix.mul_assoc] at hsub
    exact hsub.symm
  let vS := fun S' : Matrix (Fin r) (Fin r) ℝ ↦ U₁ᵀ * g (U₁ * S' * V₀ᵀ) * V₀
  have hvS := lipschitzWith_vS hsmooth hU₁ hV₀
  let S_tilde : ℝ → Matrix (Fin r) (Fin r) ℝ :=
    fun t ↦ TauCeti.flowOfLipschitz vS hvS (t - t₀) S_init
  let vL := fun L' : Matrix (Fin n) (Fin r) ℝ ↦ -(g (U₁ * L'ᵀ))ᵀ * U₁
  have hvL := lipschitzWith_vL hsmooth hU₁
  let L_tilde : ℝ → Matrix (Fin n) (Fin r) ℝ :=
    fun t ↦ TauCeti.flowOfLipschitz vL hvL (t - t₀) (V₀ * (S_tilde (t₀ + h))ᵀ)
  refine ⟨S_tilde, L_tilde, U₁ * (L_tilde (t₀ + h))ᵀ, isPSIStep_iff.mpr
    ⟨hh, hU₀, hV₀, hU₁, hK₀, hdK, by simpa [S_tilde] using hUS_init,
      fun t _ ↦ hasDerivAt_flow_shift hvS S_init t₀ t,
      by simp [L_tilde], fun t _ ↦ hasDerivAt_flow_shift hvL _ t₀ t, rfl⟩⟩

/-- Sharp $S$-step deviation bound between paired PSI and bc-PSI steps:
`‖S_tilde (t₀ + h) - U₁ᵀ * U₀ * S₀‖ ≤ c_l * B * h ^ 2`. -/
theorem norm_psiStep_S_sub_bcPSI_le_sharp {m n r : ℕ} {c_l B : ℝ}
    {ℓ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g) (hB : ∀ W, ‖g W‖ ≤ B)
    {t₀ h : ℝ} {U₀ : Matrix (Fin m) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ : Matrix (Fin n) (Fin r) ℝ} {K : ℝ → Matrix (Fin m) (Fin r) ℝ}
    {U₁ : Matrix (Fin m) (Fin r) ℝ} {S_tilde : ℝ → Matrix (Fin r) (Fin r) ℝ}
    {L_tilde : ℝ → Matrix (Fin n) (Fin r) ℝ} {Y_tilde₁ : Matrix (Fin m) (Fin n) ℝ}
    (hpsi : IsPSIStep g t₀ h U₀ S₀ V₀ K U₁ S_tilde L_tilde Y_tilde₁) :
    ‖S_tilde (t₀ + h) - U₁ᵀ * U₀ * S₀‖ ≤ c_l * B * h ^ 2 := by
  rcases isPSIStep_iff.mp hpsi with ⟨hh, _, hV₀, hU₁, hK₀, hdK, hS₀, hdS, _, _, _⟩
  have hle : t₀ ≤ t₀ + h := le_add_of_nonneg_right hh
  have hIcc : Set.uIcc t₀ (t₀ + h) = Set.Icc t₀ (t₀ + h) := Set.uIcc_of_le hle
  have hK_cont := contOn_of_deriv hdK
  have hS_cont := contOn_of_deriv hdS
  let fK : ℝ → Matrix (Fin r) (Fin r) ℝ := fun t ↦ U₁ᵀ * g (K t * V₀ᵀ) * V₀
  let fS : ℝ → Matrix (Fin r) (Fin r) ℝ := fun t ↦ U₁ᵀ * g (U₁ * S_tilde t * V₀ᵀ) * V₀
  have hfK_cont : ContinuousOn fK (Set.Icc t₀ (t₀ + h)) :=
    contOn_mul (contOn_mul continuousOn_const (hsmooth.continuous_grad.comp_continuousOn
      (contOn_mul hK_cont continuousOn_const))) continuousOn_const
  have hfS_cont : ContinuousOn fS (Set.Icc t₀ (t₀ + h)) :=
    contOn_mul (contOn_mul continuousOn_const (hsmooth.continuous_grad.comp_continuousOn
      (contOn_mul (contOn_mul continuousOn_const hS_cont) continuousOn_const))) continuousOn_const
  have hUK_deriv : ∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt (fun s ↦ U₁ᵀ * K s) (-fK t) t :=
    fun t ht ↦ by
      convert hasDerivAt_const_mul U₁ᵀ (hdK t ht) using 1
      simp only [fK, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have hftcK : S_tilde t₀ - U₁ᵀ * U₀ * S₀ = -∫ t in t₀..(t₀ + h), fK t := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hUK_deriv t (hIcc ▸ ht)) (hfK_cont.neg.mono (by rw [hIcc])).intervalIntegrable
    rw [intervalIntegral.integral_neg, hK₀, ← hS₀, ← Matrix.mul_assoc U₁ᵀ U₁ (S_tilde t₀),
      Matrix.isOrthonormalCols_iff.mp hU₁, Matrix.one_mul, ← Matrix.mul_assoc] at hftc
    exact hftc.symm
  have hftcS : S_tilde (t₀ + h) - S_tilde t₀ = ∫ t in t₀..(t₀ + h), fS t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hdS t (hIcc ▸ ht)) (hfS_cont.mono (by rw [hIcc])).intervalIntegrable).symm
  have hdiff_eq : S_tilde (t₀ + h) - U₁ᵀ * U₀ * S₀ = ∫ t in t₀..(t₀ + h), (fS t - fK t) := by
    have hiS := (hfS_cont.mono (by rw [hIcc])).intervalIntegrable (μ := volume)
    have hiK := (hfK_cont.mono (by rw [hIcc])).intervalIntegrable (μ := volume)
    rw [show S_tilde (t₀ + h) - U₁ᵀ * U₀ * S₀ =
        (S_tilde (t₀ + h) - S_tilde t₀) + (S_tilde t₀ - U₁ᵀ * U₀ * S₀) by abel,
      hftcS, hftcK, ← sub_eq_add_neg, ← intervalIntegral.integral_sub hiS hiK]
  let YK : ℝ → Matrix (Fin m) (Fin n) ℝ := fun t ↦ K t * V₀ᵀ
  let YS : ℝ → Matrix (Fin m) (Fin n) ℝ := fun t ↦ U₁ * S_tilde t * V₀ᵀ
  have hdYK : ∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt YK (-g (YK t) * basisProj V₀) t :=
    fun t ht ↦ by
      simpa only [YK, basisProj_def, Matrix.mul_assoc] using hasDerivAt_mul_const (hdK t ht) V₀ᵀ
  have hdYS : ∀ t ∈ Set.Icc t₀ (t₀ + h),
      HasDerivAt YS (basisProj U₁ * g (YS t) * basisProj V₀) t := fun t ht ↦ by
    simpa only [YS, basisProj_def, Matrix.mul_assoc] using
      hasDerivAt_mul_const (hasDerivAt_const_mul U₁ (hdS t ht)) V₀ᵀ
  have hYK_dc : ContinuousOn (fun t ↦ -g (YK t) * basisProj V₀) (Set.Icc t₀ (t₀ + h)) :=
    contOn_mul (hsmooth.continuous_grad.comp_continuousOn
      (contOn_mul hK_cont continuousOn_const)).neg continuousOn_const
  have hYS_dc : ContinuousOn (fun t ↦ basisProj U₁ * g (YS t) * basisProj V₀)
      (Set.Icc t₀ (t₀ + h)) :=
    contOn_mul (contOn_mul continuousOn_const (hsmooth.continuous_grad.comp_continuousOn
      (contOn_mul (contOn_mul continuousOn_const hS_cont) continuousOn_const))) continuousOn_const
  have hpt : ∀ t ∈ Set.Icc t₀ (t₀ + h), ‖fS t - fK t‖ ≤ c_l * B * h := fun t ht ↦ by
    have hYKS_dist : ‖YS t - YK t‖ ≤ B * h := by
      have h1 := norm_sub_le_mul_of_hasDerivAt_Icc hdYS hYS_dc
        (fun s _ ↦ (norm_mul_basisProj_le hV₀ _).trans
          ((norm_basisProj_mul_le hU₁ _).trans (hB _)))
        (Set.left_mem_Icc.mpr hle) ht ht.1
      have h2 := norm_sub_le_mul_of_hasDerivAt_Icc hdYK hYK_dc
        (fun s _ ↦ by
          rw [Matrix.neg_mul, norm_neg]
          exact (norm_mul_basisProj_le hV₀ _).trans (hB _))
        ht (Set.right_mem_Icc.mpr hle) ht.2
      have hYeq : YS t₀ = YK (t₀ + h) := by simp [YS, YK, hS₀]
      calc ‖YS t - YK t‖
          = ‖(YS t - YS t₀) + (YK (t₀ + h) - YK t)‖ := by rw [hYeq]; abel_nf
        _ ≤ ‖YS t - YS t₀‖ + ‖YK (t₀ + h) - YK t‖ := norm_add_le _ _
        _ ≤ B * (t - t₀) + B * (t₀ + h - t) := add_le_add h1 h2
        _ = B * h := by ring
    have hfdiff : fS t - fK t = U₁ᵀ * ((g (YS t) - g (YK t)) * V₀) := by
      simp only [fS, fK, YS, YK, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [hfdiff, ← norm_left_mul_of_orthonormal hU₁, ← Matrix.mul_assoc, ← basisProj_def]
    calc ‖basisProj U₁ * ((g (YS t) - g (YK t)) * V₀)‖
        ≤ ‖(g (YS t) - g (YK t)) * V₀‖ := norm_basisProj_mul_le hU₁ _
      _ ≤ ‖g (YS t) - g (YK t)‖ := norm_mul_of_orthonormal hV₀ _
      _ ≤ c_l * ‖YS t - YK t‖ := hsmooth.lipschitz _ _
      _ ≤ c_l * (B * h) := mul_le_mul_of_nonneg_left hYKS_dist hsmooth.nonneg
      _ = c_l * B * h := by ring
  rw [hdiff_eq]
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀) (b := t₀ + h)
    fun t ht ↦ hpt t (Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le hle] at ht))
  rw [add_sub_cancel_left, abs_of_nonneg hh] at hnorm_le
  linarith

/-- Paper-stated $S$-step deviation bound:
`‖S_tilde (t₀ + h) - U₁ᵀ * U₀ * S₀‖ ≤ 2 * c_l * B * h ^ 2`. -/
theorem norm_psiStep_S_sub_bcPSI_le {m n r : ℕ} {c_l B : ℝ}
    {ℓ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g) (hB : ∀ W, ‖g W‖ ≤ B)
    {t₀ h : ℝ} {U₀ : Matrix (Fin m) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ : Matrix (Fin n) (Fin r) ℝ} {K : ℝ → Matrix (Fin m) (Fin r) ℝ}
    {U₁ : Matrix (Fin m) (Fin r) ℝ} {S_tilde : ℝ → Matrix (Fin r) (Fin r) ℝ}
    {L_tilde : ℝ → Matrix (Fin n) (Fin r) ℝ} {Y_tilde₁ : Matrix (Fin m) (Fin n) ℝ}
    (hpsi : IsPSIStep g t₀ h U₀ S₀ V₀ K U₁ S_tilde L_tilde Y_tilde₁) :
    ‖S_tilde (t₀ + h) - U₁ᵀ * U₀ * S₀‖ ≤ 2 * c_l * B * h ^ 2 := by
  have hB0 : 0 ≤ B := (norm_nonneg (g 0)).trans (hB 0)
  have hnn : 0 ≤ c_l * B * h ^ 2 := mul_nonneg (mul_nonneg hsmooth.nonneg hB0) (sq_nonneg h)
  linarith [norm_psiStep_S_sub_bcPSI_le_sharp hsmooth hB hpsi]

/-- Sharp $L$-step deviation bound between paired PSI and bc-PSI steps:
`‖L_tilde (t₀ + h) - L_bar (t₀ + h)‖ ≤ 2 * c_l * B * h ^ 2 + c_l ^ 2 * B * h ^ 3`. -/
theorem norm_psiStep_L_sub_bcPSI_le_sharp {m n r : ℕ} {c_l B : ℝ}
    {ℓ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g) (hB : ∀ W, ‖g W‖ ≤ B)
    {t₀ h : ℝ} {U₀ : Matrix (Fin m) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ : Matrix (Fin n) (Fin r) ℝ} {K : ℝ → Matrix (Fin m) (Fin r) ℝ}
    {U₁ : Matrix (Fin m) (Fin r) ℝ}
    {S_tilde : ℝ → Matrix (Fin r) (Fin r) ℝ} {L_tilde : ℝ → Matrix (Fin n) (Fin r) ℝ}
    {Y_tilde₁ : Matrix (Fin m) (Fin n) ℝ}
    {L_bar : ℝ → Matrix (Fin n) (Fin r) ℝ} {Y_bar₁ : Matrix (Fin m) (Fin n) ℝ}
    (hbc : IsBCPSIStep g t₀ h U₀ S₀ V₀ K U₁ L_bar Y_bar₁)
    (hpsi : IsPSIStep g t₀ h U₀ S₀ V₀ K U₁ S_tilde L_tilde Y_tilde₁) :
    ‖L_tilde (t₀ + h) - L_bar (t₀ + h)‖ ≤ 2 * c_l * B * h ^ 2 + c_l ^ 2 * B * h ^ 3 := by
  have hS_bound := norm_psiStep_S_sub_bcPSI_le_sharp hsmooth hB hpsi
  rcases isBCPSIStep_iff.mp hbc with ⟨hh, _, hV₀, hU₁, _, _, _, hLb₀, hdLb, _⟩
  rcases isPSIStep_iff.mp hpsi with ⟨_, _, _, _, _, _, _, _, hLt₀, hdLt, _⟩
  have hle : t₀ ≤ t₀ + h := le_add_of_nonneg_right hh
  have hIcc : Set.uIcc t₀ (t₀ + h) = Set.Icc t₀ (t₀ + h) := Set.uIcc_of_le hle
  have hB0 : 0 ≤ B := (norm_nonneg (g 0)).trans (hB 0)
  have hL0_bound : ‖L_tilde t₀ - L_bar t₀‖ ≤ c_l * B * h ^ 2 := by
    rw [hLt₀, hLb₀, ← Matrix.mul_sub, ← Matrix.transpose_sub,
      norm_left_mul_of_orthonormal hV₀, Matrix.frobenius_norm_transpose]
    exact hS_bound
  let fLt : ℝ → Matrix (Fin n) (Fin r) ℝ := fun t ↦ -(g (U₁ * (L_tilde t)ᵀ))ᵀ * U₁
  let fLb : ℝ → Matrix (Fin n) (Fin r) ℝ := fun t ↦ -(g (U₁ * (L_bar t)ᵀ))ᵀ * U₁
  have hfLt_c : ContinuousOn fLt (Set.Icc t₀ (t₀ + h)) :=
    contOn_mul (contOn_tr (hsmooth.continuous_grad.comp_continuousOn
      (contOn_mul continuousOn_const (contOn_tr (contOn_of_deriv hdLt))))).neg continuousOn_const
  have hfLb_c : ContinuousOn fLb (Set.Icc t₀ (t₀ + h)) :=
    contOn_mul (contOn_tr (hsmooth.continuous_grad.comp_continuousOn
      (contOn_mul continuousOn_const (contOn_tr (contOn_of_deriv hdLb))))).neg continuousOn_const
  have hd_diff : ∀ t ∈ Set.Icc t₀ (t₀ + h),
      HasDerivAt (fun s ↦ L_tilde s - L_bar s) (fLt t - fLb t) t :=
    fun t ht ↦ (hdLt t ht).sub (hdLb t ht)
  have hftc : L_tilde (t₀ + h) - L_bar (t₀ + h) =
      (L_tilde t₀ - L_bar t₀) + ∫ t in t₀..(t₀ + h), (fLt t - fLb t) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hd_diff t (hIcc ▸ ht))
      ((hfLt_c.sub hfLb_c).mono (by rw [hIcc])).intervalIntegrable
    rw [h]; abel
  have hL_pt : ∀ t ∈ Set.Icc t₀ (t₀ + h),
      ‖L_tilde t - L_bar t‖ ≤ ‖L_tilde t₀ - L_bar t₀‖ + 2 * B * (t - t₀) := fun t ht ↦ by
    have hf_le : ∀ (L' : ℝ → Matrix (Fin n) (Fin r) ℝ) (s : ℝ),
        ‖-(g (U₁ * (L' s)ᵀ))ᵀ * U₁‖ ≤ B := fun L' s ↦ by
      rw [Matrix.neg_mul, norm_neg]
      exact (norm_mul_of_orthonormal hU₁ _).trans
        ((Matrix.frobenius_norm_transpose _).le.trans (hB _))
    have hsub := norm_sub_le_mul_of_hasDerivAt_Icc hd_diff (hfLt_c.sub hfLb_c) (C := 2 * B)
      (fun s _ ↦ (norm_sub_le _ _).trans (by linarith [hf_le L_tilde s, hf_le L_bar s]))
      (Set.left_mem_Icc.mpr hle) ht ht.1
    calc ‖L_tilde t - L_bar t‖
        = ‖(L_tilde t₀ - L_bar t₀) + ((L_tilde t - L_bar t) - (L_tilde t₀ - L_bar t₀))‖ := by
          abel_nf
      _ ≤ ‖L_tilde t₀ - L_bar t₀‖ + ‖(L_tilde t - L_bar t) - (L_tilde t₀ - L_bar t₀)‖ :=
          norm_add_le _ _
      _ ≤ ‖L_tilde t₀ - L_bar t₀‖ + 2 * B * (t - t₀) := add_le_add le_rfl hsub
  have hf_pt : ∀ t ∈ Set.Icc t₀ (t₀ + h),
      ‖fLt t - fLb t‖ ≤ c_l * (‖L_tilde t₀ - L_bar t₀‖ + 2 * B * (t - t₀)) := fun t ht ↦ by
    have hfdiff : fLt t - fLb t = (g (U₁ * (L_bar t)ᵀ) - g (U₁ * (L_tilde t)ᵀ))ᵀ * U₁ := by
      dsimp only [fLt, fLb]
      rw [Matrix.neg_mul, Matrix.neg_mul, sub_neg_eq_add, neg_add_eq_sub, ← Matrix.sub_mul,
        ← Matrix.transpose_sub]
    calc ‖fLt t - fLb t‖
        ≤ ‖(g (U₁ * (L_bar t)ᵀ) - g (U₁ * (L_tilde t)ᵀ))ᵀ‖ :=
          hfdiff ▸ norm_mul_of_orthonormal hU₁ _
      _ = ‖g (U₁ * (L_bar t)ᵀ) - g (U₁ * (L_tilde t)ᵀ)‖ := Matrix.frobenius_norm_transpose _
      _ ≤ c_l * ‖U₁ * (L_bar t)ᵀ - U₁ * (L_tilde t)ᵀ‖ := hsmooth.lipschitz _ _
      _ = c_l * ‖L_tilde t - L_bar t‖ := by
          rw [← Matrix.mul_sub, ← Matrix.transpose_sub, norm_left_mul_of_orthonormal hU₁,
            Matrix.frobenius_norm_transpose, norm_sub_rev]
      _ ≤ c_l * (‖L_tilde t₀ - L_bar t₀‖ + 2 * B * (t - t₀)) :=
          mul_le_mul_of_nonneg_left (hL_pt t ht) hsmooth.nonneg
  have hint_bound : ‖∫ t in t₀..(t₀ + h), (fLt t - fLb t)‖ ≤
      c_l * ‖L_tilde t₀ - L_bar t₀‖ * h + c_l * B * h ^ 2 := by
    let g_maj : ℝ → ℝ := fun t ↦ c_l * (‖L_tilde t₀ - L_bar t₀‖ + 2 * B * (t - t₀))
    have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le hle
      (Eventually.of_forall fun t ht ↦ hf_pt t ⟨ht.1.le, ht.2⟩)
      ((by fun_prop : Continuous g_maj).intervalIntegrable (μ := volume) t₀ (t₀ + h))
    have heval : ∫ t in t₀..(t₀ + h), g_maj t =
        c_l * ‖L_tilde t₀ - L_bar t₀‖ * h + c_l * B * h ^ 2 := by
      have hi1 : IntervalIntegrable
          (fun _ : ℝ ↦ c_l * ‖L_tilde t₀ - L_bar t₀‖) volume t₀ (t₀ + h) :=
        intervalIntegrable_const
      have hi2 : IntervalIntegrable (fun t : ℝ ↦ 2 * c_l * B * (t - t₀)) volume t₀ (t₀ + h) :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      have hfn : g_maj = fun t ↦ c_l * ‖L_tilde t₀ - L_bar t₀‖ + 2 * c_l * B * (t - t₀) :=
        funext fun t ↦ by dsimp only [g_maj]; ring
      rw [hfn, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const,
        add_sub_cancel_left, smul_eq_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun s : ℝ ↦ s) t₀, integral_id]
      simp only [sub_self, add_sub_cancel_left]; ring
    exact hnorm_int.trans_eq heval
  have hmul_L0 : c_l * ‖L_tilde t₀ - L_bar t₀‖ * h ≤ c_l * (c_l * B * h ^ 2) * h :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL0_bound hsmooth.nonneg) hh
  calc ‖L_tilde (t₀ + h) - L_bar (t₀ + h)‖
      ≤ ‖L_tilde t₀ - L_bar t₀‖ + ‖∫ t in t₀..(t₀ + h), (fLt t - fLb t)‖ :=
        hftc ▸ norm_add_le _ _
    _ ≤ ‖L_tilde t₀ - L_bar t₀‖ + (c_l * ‖L_tilde t₀ - L_bar t₀‖ * h + c_l * B * h ^ 2) :=
        add_le_add le_rfl hint_bound
    _ ≤ (c_l * B * h ^ 2) + (c_l * (c_l * B * h ^ 2) * h + c_l * B * h ^ 2) := by linarith
    _ = 2 * c_l * B * h ^ 2 + c_l ^ 2 * B * h ^ 3 := by ring

/-- Paper-stated $L$-step deviation bound:
`‖L_tilde (t₀ + h) - L_bar (t₀ + h)‖ ≤ 3 * c_l * B * h ^ 2 + 2 * c_l ^ 2 * B * h ^ 3`. -/
theorem norm_psiStep_L_sub_bcPSI_le {m n r : ℕ} {c_l B : ℝ}
    {ℓ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g) (hB : ∀ W, ‖g W‖ ≤ B)
    {t₀ h : ℝ} {U₀ : Matrix (Fin m) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ : Matrix (Fin n) (Fin r) ℝ} {K : ℝ → Matrix (Fin m) (Fin r) ℝ}
    {U₁ : Matrix (Fin m) (Fin r) ℝ}
    {S_tilde : ℝ → Matrix (Fin r) (Fin r) ℝ} {L_tilde : ℝ → Matrix (Fin n) (Fin r) ℝ}
    {Y_tilde₁ : Matrix (Fin m) (Fin n) ℝ}
    {L_bar : ℝ → Matrix (Fin n) (Fin r) ℝ} {Y_bar₁ : Matrix (Fin m) (Fin n) ℝ}
    (hbc : IsBCPSIStep g t₀ h U₀ S₀ V₀ K U₁ L_bar Y_bar₁)
    (hpsi : IsPSIStep g t₀ h U₀ S₀ V₀ K U₁ S_tilde L_tilde Y_tilde₁) :
    ‖L_tilde (t₀ + h) - L_bar (t₀ + h)‖ ≤ 3 * c_l * B * h ^ 2 + 2 * c_l ^ 2 * B * h ^ 3 := by
  have hh := (isBCPSIStep_iff.mp hbc).1
  have hB0 : 0 ≤ B := (norm_nonneg (g 0)).trans (hB 0)
  have h1 : 0 ≤ c_l * B * h ^ 2 := mul_nonneg (mul_nonneg hsmooth.nonneg hB0) (sq_nonneg h)
  have h2 : 0 ≤ c_l ^ 2 * B * h ^ 3 :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hB0) (pow_nonneg hh 3)
  linarith [norm_psiStep_L_sub_bcPSI_le_sharp hsmooth hB hbc hpsi]

/-- **Theorem 5.2 (`\label{theorem:Robust_B_PSI}`) one-step local error bound**: under Lipschitz
gradient, bounded gradient, and rank-`r` normal residual `≤ ε`, every continuous bc-PSI step
satisfies `‖Y_bar₁ - gradFlow hsmooth h (U₀ * S₀ * V₀ᵀ)‖ ≤ h * ε + 8 * c_l * B * h ^ 2 +
c_l ^ 2 * B * h ^ 3` unconditionally (independent of singular values of `S₀`). -/
theorem norm_bcPSIStep_sub_gradFlow_le {m n r : ℕ} {c_l B ε t₀ h : ℝ}
    {ℓ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g)
    (hB : ∀ W, ‖g W‖ ≤ B)
    (hres : ∀ Y : Matrix (Fin m) (Fin n) ℝ, Y.rank = r →
      ‖g Y - Y.lowRankTangentProj (g Y)‖ ≤ ε)
    {U₀ : Matrix (Fin m) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ : Matrix (Fin n) (Fin r) ℝ} {K : ℝ → Matrix (Fin m) (Fin r) ℝ}
    {U₁ : Matrix (Fin m) (Fin r) ℝ} {L_bar : ℝ → Matrix (Fin n) (Fin r) ℝ}
    {Y_bar₁ : Matrix (Fin m) (Fin n) ℝ}
    (hbc : IsBCPSIStep g t₀ h U₀ S₀ V₀ K U₁ L_bar Y_bar₁) :
    ‖Y_bar₁ - gradFlow hsmooth h (U₀ * S₀ * V₀ᵀ)‖ ≤
      h * ε + 8 * c_l * B * h ^ 2 + c_l ^ 2 * B * h ^ 3 := by
  obtain ⟨S_tilde, L_tilde, Y_tilde₁, hpsi⟩ := exists_psiStep_of_bcPSIStep hsmooth hbc
  have hL_diff := norm_psiStep_L_sub_bcPSI_le_sharp hsmooth hB hbc hpsi
  have hU₁ : U₁.IsOrthonormalCols := (isBCPSIStep_iff.mp hbc).2.2.2.1
  have hYb : Y_bar₁ = U₁ * (L_bar (t₀ + h))ᵀ := (isBCPSIStep_iff.mp hbc).2.2.2.2.2.2.2.2.2
  have hYt : Y_tilde₁ = U₁ * (L_tilde (t₀ + h))ᵀ := (isPSIStep_iff.mp hpsi).2.2.2.2.2.2.2.2.2.2
  have hY_diff : ‖Y_bar₁ - Y_tilde₁‖ ≤ 2 * c_l * B * h ^ 2 + c_l ^ 2 * B * h ^ 3 := by
    rw [hYb, hYt, ← Matrix.mul_sub, ← Matrix.transpose_sub,
      norm_left_mul_of_orthonormal hU₁, Matrix.frobenius_norm_transpose, norm_sub_rev]
    exact hL_diff
  have hpsi_neg := (isPSIStep_iff_isProjectorSplittingStep_neg g t₀ h U₀ S₀ V₀ K U₁
    S_tilde L_tilde Y_tilde₁).mp hpsi
  have hB_neg : ∀ W, ‖(-g) W‖ ≤ B := fun W ↦ by simpa [norm_neg] using hB W
  have hres_neg : ∀ Y : Matrix (Fin m) (Fin n) ℝ, Y.rank = r →
      ‖(-g) Y - Y.lowRankTangentProj ((-g) Y)‖ ≤ ε := fun Y hr ↦ by
    rw [Pi.neg_apply, Matrix.lowRankTangentProj_neg, neg_sub_neg, norm_sub_rev]
    exact hres Y hr
  have hklw := NumericalAnalysis.norm_sub_flowOfLipschitz_isProjectorSplittingStep_le
    (lipschitzWith_neg_grad hsmooth) hB_neg hres_neg hpsi_neg
  change ‖Y_tilde₁ - TauCeti.flowOfLipschitz (-g) (lipschitzWith_neg_grad hsmooth) h
      (U₀ * S₀ * V₀ᵀ)‖ ≤ h * ε + 6 * ↑c_l.toNNReal * B * h ^ 2 at hklw
  rw [← gradFlow_def hsmooth, Real.coe_toNNReal c_l hsmooth.nonneg] at hklw
  have hsplit : Y_bar₁ - gradFlow hsmooth h (U₀ * S₀ * V₀ᵀ) =
      (Y_bar₁ - Y_tilde₁) + (Y_tilde₁ - gradFlow hsmooth h (U₀ * S₀ * V₀ᵀ)) := by abel
  calc ‖Y_bar₁ - gradFlow hsmooth h (U₀ * S₀ * V₀ᵀ)‖
      ≤ ‖Y_bar₁ - Y_tilde₁‖ + ‖Y_tilde₁ - gradFlow hsmooth h (U₀ * S₀ * V₀ᵀ)‖ :=
        hsplit ▸ norm_add_le _ _
    _ ≤ (2 * c_l * B * h ^ 2 + c_l ^ 2 * B * h ^ 3) + (h * ε + 6 * c_l * B * h ^ 2) :=
        add_le_add hY_diff hklw
    _ = h * ε + 8 * c_l * B * h ^ 2 + c_l ^ 2 * B * h ^ 3 := by ring

/-- Horizon-truncated one-step local error bound for continuous bc-PSI when `h ≤ T`:
`‖Y_bar₁ - gradFlow hsmooth h (U₀ * S₀ * V₀ᵀ)‖ ≤
  h * ε + (8 * c_l * B + c_l ^ 2 * B * T) * h ^ 2`. -/
theorem norm_bcPSIStep_sub_gradFlow_le_horizon {m n r : ℕ} {c_l B ε t₀ h T : ℝ}
    {ℓ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g)
    (hB : ∀ W, ‖g W‖ ≤ B)
    (hres : ∀ Y : Matrix (Fin m) (Fin n) ℝ, Y.rank = r →
      ‖g Y - Y.lowRankTangentProj (g Y)‖ ≤ ε)
    (hhT : h ≤ T)
    {U₀ : Matrix (Fin m) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ : Matrix (Fin n) (Fin r) ℝ} {K : ℝ → Matrix (Fin m) (Fin r) ℝ}
    {U₁ : Matrix (Fin m) (Fin r) ℝ} {L_bar : ℝ → Matrix (Fin n) (Fin r) ℝ}
    {Y_bar₁ : Matrix (Fin m) (Fin n) ℝ}
    (hbc : IsBCPSIStep g t₀ h U₀ S₀ V₀ K U₁ L_bar Y_bar₁) :
    ‖Y_bar₁ - gradFlow hsmooth h (U₀ * S₀ * V₀ᵀ)‖ ≤
      h * ε + (8 * c_l * B + c_l ^ 2 * B * T) * h ^ 2 := by
  have hloc := norm_bcPSIStep_sub_gradFlow_le hsmooth hB hres hbc
  have hB0 : 0 ≤ B := (norm_nonneg (g 0)).trans (hB 0)
  have hcub : c_l ^ 2 * B * h ^ 3 ≤ c_l ^ 2 * B * T * h ^ 2 := by
    have hcoeff : 0 ≤ c_l ^ 2 * B * h ^ 2 :=
      mul_nonneg (mul_nonneg (sq_nonneg _) hB0) (sq_nonneg h)
    calc c_l ^ 2 * B * h ^ 3 = (c_l ^ 2 * B * h ^ 2) * h := by ring
      _ ≤ (c_l ^ 2 * B * h ^ 2) * T := mul_le_mul_of_nonneg_left hhT hcoeff
      _ = c_l ^ 2 * B * T * h ^ 2 := by ring
  linarith

/-- **Theorem 5.2 (`\label{theorem:Robust_B_PSI}`) horizon-uniform global error bound** over
`[0, T]` via `NumericalAnalysis.norm_sub_flowOfLipschitz_le_horizon`. -/
theorem norm_bcPSIStep_traj_sub_gradFlow_le_horizon {m n r : ℕ}
    {c_l B ε δ h T : ℝ} {ℓ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g)
    (hB : ∀ W, ‖g W‖ ≤ B)
    (hres : ∀ Y : Matrix (Fin m) (Fin n) ℝ, Y.rank = r →
      ‖g Y - Y.lowRankTangentProj (g Y)‖ ≤ ε)
    {Y : ℕ → Matrix (Fin m) (Fin n) ℝ} {W₀ : Matrix (Fin m) (Fin n) ℝ} {n_steps : ℕ}
    (hh : 0 < h) (hnT : (n_steps : ℝ) * h ≤ T) (hε : 0 ≤ ε)
    (hinit : ‖Y 0 - W₀‖ ≤ δ)
    (hsteps : ∀ k < n_steps, ∃ (t₀ : ℝ)
      (U₀ : Matrix (Fin m) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ)
      (V₀ : Matrix (Fin n) (Fin r) ℝ) (K : ℝ → Matrix (Fin m) (Fin r) ℝ)
      (U₁ : Matrix (Fin m) (Fin r) ℝ) (L_bar : ℝ → Matrix (Fin n) (Fin r) ℝ),
      Y k = U₀ * S₀ * V₀ᵀ ∧ IsBCPSIStep g t₀ h U₀ S₀ V₀ K U₁ L_bar (Y (k + 1))) :
    ‖Y n_steps - gradFlow hsmooth ((n_steps : ℝ) * h) W₀‖ ≤
      ((8 * c_l * B + c_l ^ 2 * B * T) * gronwallEnvelope c_l T) * h +
        gronwallEnvelope c_l T * ε + Real.exp (c_l * T) * δ := by
  have hc_nn : 0 ≤ c_l := hsmooth.nonneg
  have hB0 : 0 ≤ B := (norm_nonneg (g 0)).trans (hB 0)
  have hT0 : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg n_steps) hh.le).trans hnT
  have hc₁ : 0 ≤ 8 * c_l * B + c_l ^ 2 * B * T := by positivity
  have hloc : ∀ k < n_steps,
      ‖Y (k + 1) - TauCeti.flowOfLipschitz (-g) (lipschitzWith_neg_grad hsmooth) h (Y k)‖ ≤
        (8 * c_l * B + c_l ^ 2 * B * T) * h ^ 2 + 1 * h * ε + 0 := by
    intro k hk
    rcases hsteps k hk with ⟨t₀, U₀, S₀, V₀, K, U₁, L_bar, hYk, hbc⟩
    have hn1 : (1 : ℝ) ≤ (n_steps : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by omega))
    have hhT : h ≤ T :=
      ((one_mul h).symm.trans_le (mul_le_mul_of_nonneg_right hn1 hh.le)).trans hnT
    rw [← gradFlow_def hsmooth, hYk]
    exact (norm_bcPSIStep_sub_gradFlow_le_horizon hsmooth hB hres hhT hbc).trans_eq (by ring)
  have hglob := NumericalAnalysis.norm_sub_flowOfLipschitz_le_horizon
    (lipschitzWith_neg_grad hsmooth) hh hnT hc₁ zero_le_one hε le_rfl hinit hloc
  change ‖Y n_steps - TauCeti.flowOfLipschitz (-g) (lipschitzWith_neg_grad hsmooth)
      ((n_steps : ℝ) * h) W₀‖ ≤ _ at hglob
  rw [← gradFlow_def hsmooth, Real.coe_toNNReal c_l hsmooth.nonneg, one_mul, zero_div, mul_zero,
    add_zero] at hglob
  exact hglob.trans_eq (by ring)

/-- Concise non-vacuity witness showing that `IsBCPSIStep`, the one-step local error bound, and
the horizon-uniform global error bound apply nontrivially to a `2 × 2` rank-`1` system. -/
theorem exists_intended_domain_bcPSIStep_witness :
    ∃ (c_l B ε δ h T : ℝ) (ℓ : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
      (g : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g)
      (U₀ : Matrix (Fin 2) (Fin 1) ℝ) (S₀ : Matrix (Fin 1) (Fin 1) ℝ)
      (V₀ : Matrix (Fin 2) (Fin 1) ℝ) (K : ℝ → Matrix (Fin 2) (Fin 1) ℝ)
      (U₁ : Matrix (Fin 2) (Fin 1) ℝ) (L : ℝ → Matrix (Fin 2) (Fin 1) ℝ)
      (Y₁ : Matrix (Fin 2) (Fin 2) ℝ),
      0 < c_l ∧ 0 < B ∧ 0 < ε ∧ 0 < δ ∧ 0 < h ∧ 0 < T ∧
        (∀ W, ‖g W‖ ≤ B) ∧
        (∀ Y : Matrix (Fin 2) (Fin 2) ℝ, Y.rank = 1 →
          ‖g Y - Y.lowRankTangentProj (g Y)‖ ≤ ε) ∧
        (U₀ * S₀ * V₀ᵀ).rank = 1 ∧
        IsBCPSIStep g 0 h U₀ S₀ V₀ K U₁ L Y₁ ∧
        Y₁ ≠ U₀ * S₀ * V₀ᵀ ∧ Y₁ ≠ gradFlow hsmooth h (U₀ * S₀ * V₀ᵀ) ∧
        ‖Y₁ - gradFlow hsmooth h (U₀ * S₀ * V₀ᵀ)‖ ≤
          h * ε + 8 * c_l * B * h ^ 2 + c_l ^ 2 * B * h ^ 3 ∧
        ‖Y₁ - gradFlow hsmooth ((1 : ℕ) * h) (U₀ * S₀ * V₀ᵀ)‖ ≤
          ((8 * c_l * B + c_l ^ 2 * B * T) * gronwallEnvelope c_l T) * h +
            gronwallEnvelope c_l T * ε + Real.exp (c_l * T) * δ := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 1]
  let ℓ : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun W ↦ ⟪G, W⟫
  let g : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ G
  have hsmooth : TauCeti.HasLipschitzGrad 1 ℓ g := hasLipschitzGrad_inner_one G
  have hGnorm : ‖G‖ ≤ 2 := (sq_le_sq₀ (norm_nonneg _) zero_le_two).mp (by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    norm_num [G, Fin.sum_univ_two])
  have hres : ∀ Y : Matrix (Fin 2) (Fin 2) ℝ, Y.rank = 1 →
      ‖g Y - Y.lowRankTangentProj (g Y)‖ ≤ 2 := fun Y _ ↦ by
    rw [← Matrix.matrixFrobNorm_eq_frobenius_norm]
    refine (Matrix.matrixFrobNorm_sub_lowRankTangentProj_le Y (g Y)).trans ?_
    rwa [Matrix.matrixFrobNorm_eq_frobenius_norm]
  let e₀ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
  let S₀ : Matrix (Fin 1) (Fin 1) ℝ := !![1]
  let K : ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ e₀
  let L : ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun t ↦ !![1; -t]
  let Y₁ : Matrix (Fin 2) (Fin 2) ℝ := e₀ * (L 1)ᵀ
  have hrk : (e₀ * S₀ * e₀ᵀ).rank = 1 := by
    have heq : e₀ * S₀ = e₀ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [e₀, S₀, Matrix.mul_apply]
    rw [heq]; exact rank_mul_finOne_eq_one e₀ e₀ (by simp [e₀]) (by simp [e₀])
  have hbc : IsBCPSIStep g 0 1 e₀ S₀ e₀ K e₀ L Y₁ := by
    rw [isBCPSIStep_iff]
    refine ⟨zero_le_one, isOrthonormalCols_fin2_e0, isOrthonormalCols_fin2_e0,
      isOrthonormalCols_fin2_e0, ?_, ?_, ?_, ?_, ?_, by simp [Y₁]⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [K, e₀, S₀, Matrix.mul_apply]
    · intro t _
      have h0 : -g (K t * e₀ᵀ) * e₀ = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [g, G, e₀, Matrix.mul_apply, Fin.sum_univ_two]
      rw [h0]; exact hasDerivAt_const_matrix t e₀
    · rw [one_sub_basisProj_mul_self_of_orthonormal isOrthonormalCols_fin2_e0]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [L, e₀, S₀, Matrix.mul_apply]
    · intro t _
      have hvec : -(g (e₀ * (L t)ᵀ))ᵀ * e₀ = !![0; -1] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [g, G, e₀, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hvec]; refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
      fin_cases i <;> fin_cases j
      · simpa [L] using hasDerivAt_const t (1 : ℝ)
      · simpa [L] using (hasDerivAt_id t).fun_neg
  have hY₀_eq : e₀ * S₀ * e₀ᵀ = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e₀, S₀, Matrix.mul_apply]
  have hY₁_eq : Y₁ = !![1, -1; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (dsimp only [Y₁]; rw [Matrix.mul_apply]; simp [e₀, L])
  have hY₁_ne_Y₀ : Y₁ ≠ e₀ * S₀ * e₀ᵀ := by
    intro heq
    rw [hY₁_eq, hY₀_eq] at heq
    have h01 := congr_fun (congr_fun heq 0) 1
    simp at h01
  have hflow_eq : gradFlow hsmooth 1 (e₀ * S₀ * e₀ᵀ) = e₀ * S₀ * e₀ᵀ - (1 : ℝ) • G := by
    rw [gradFlow_eq_sub_integral hsmooth 1 (e₀ * S₀ * e₀ᵀ), intervalIntegral.integral_const,
      sub_zero]
  have hY₁_ne_flow : Y₁ ≠ gradFlow hsmooth 1 (e₀ * S₀ * e₀ᵀ) := by
    intro heq
    rw [hflow_eq, hY₁_eq, hY₀_eq] at heq
    have h11 := congr_fun (congr_fun heq 1) 1
    simp [G] at h11
  let Y_seq : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ if k = 0 then e₀ * S₀ * e₀ᵀ else Y₁
  have hloc := norm_bcPSIStep_sub_gradFlow_le hsmooth (fun _ ↦ hGnorm) hres hbc
  have hglob := norm_bcPSIStep_traj_sub_gradFlow_le_horizon (Y := Y_seq) (W₀ := e₀ * S₀ * e₀ᵀ)
    (n_steps := 1) (T := 1) (δ := 1) hsmooth (fun _ ↦ hGnorm) hres zero_lt_one (by norm_num)
    (by norm_num) (by simp [Y_seq]) (fun k hk ↦ by
      have hk0 : k = 0 := by omega
      subst hk0; exact ⟨0, e₀, S₀, e₀, K, e₀, L, rfl, hbc⟩)
  exact ⟨1, 2, 2, 1, 1, 1, ℓ, g, hsmooth, e₀, S₀, e₀, K, e₀, L, Y₁,
    zero_lt_one, zero_lt_two, zero_lt_two, zero_lt_one, zero_lt_one, zero_lt_one,
    fun _ ↦ hGnorm, hres, hrk, hbc, hY₁_ne_Y₀, hY₁_ne_flow, hloc, by simpa [Y_seq] using hglob⟩

end Theorem53

/-! ### 4. Section 5.4: Lemma 5.3 — Loss Evaluation of the Backward-Corrected PSI -/

section Lemma54

/-- **Lemma 5.3 (`\label{remark:decent_PSI_B}`) $L$-step descent**: for any continuous bc-PSI
step, `ℓ Y₁ ≤ ℓ (basisProj U₁ * (U₀ * S₀ * V₀ᵀ)) - h * α_L ^ 2`. -/
theorem bcPSIStep_lStep_loss_le {m n r : ℕ} {c_l : ℝ}
    {ℓ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g) {t₀ h : ℝ}
    {U₀ : Matrix (Fin m) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ : Matrix (Fin n) (Fin r) ℝ} {K : ℝ → Matrix (Fin m) (Fin r) ℝ}
    {U₁ : Matrix (Fin m) (Fin r) ℝ} {L : ℝ → Matrix (Fin n) (Fin r) ℝ}
    {Y₁ : Matrix (Fin m) (Fin n) ℝ}
    (hbc : IsBCPSIStep g t₀ h U₀ S₀ V₀ K U₁ L Y₁) :
    let α_L := sInf ((fun s ↦ ‖(g (U₁ * (L s)ᵀ))ᵀ * U₁‖) '' Set.Icc t₀ (t₀ + h))
    0 ≤ α_L ∧ (∃ s ∈ Set.Icc t₀ (t₀ + h), ‖(g (U₁ * (L s)ᵀ))ᵀ * U₁‖ = α_L) ∧
      ℓ Y₁ ≤ ℓ (basisProj U₁ * (U₀ * S₀ * V₀ᵀ)) - h * α_L ^ 2 := by
  rcases isBCPSIStep_iff.mp hbc with ⟨hh, _, _, hU₁, _, _, _, hL₀, hdL, hY₁⟩
  have hle : t₀ ≤ t₀ + h := le_add_of_nonneg_right hh
  let fL : ℝ → ℝ := fun s ↦ ‖(g (U₁ * (L s)ᵀ))ᵀ * U₁‖
  have hfL_cont : ContinuousOn fL (Set.Icc t₀ (t₀ + h)) :=
    (contOn_mul (contOn_tr (hsmooth.continuous_grad.comp_continuousOn
      (contOn_mul continuousOn_const (contOn_tr (contOn_of_deriv hdL)))))
      continuousOn_const).norm
  obtain ⟨hL_nn, _, hL_att, _, hL_lb, _⟩ :=
    compact_image_min_max_attained hle hfL_cont fun s _ ↦ norm_nonneg _
  dsimp only
  refine ⟨hL_nn, hL_att, ?_⟩
  have hsub := lStep_loss_sub_eq hsmooth hh hU₁ hdL
  have hL0_eq : U₁ * (L t₀)ᵀ = basisProj U₁ * (U₀ * S₀ * V₀ᵀ) := by
    rw [hL₀]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, basisProj_def]
  have hL_int := sq_mul_le_integral_sq hle hfL_cont hL_nn hL_lb
  rw [add_sub_cancel_left] at hL_int
  rw [← hY₁, hL0_eq] at hsub
  linarith

/-- **Lemma 5.3 (`\label{remark:decent_PSI_B}`): Full one-step loss bound of the bc-PSI**:
combining `bcPSIStep_lStep_loss_le` with `loss_le_add_inner_add_half_mul_norm_sq` and
Cauchy–Schwarz gives `ℓ Y₁ ≤ ℓ (U₀ * S₀ * V₀ᵀ) + B * ‖(1 - basisProj U₁) * (U₀ * S₀ * V₀ᵀ)‖ +
(c_l / 2) * ‖(1 - basisProj U₁) * (U₀ * S₀ * V₀ᵀ)‖ ^ 2 - h * α_L ^ 2`. -/
theorem bcPSIStep_loss_le {m n r : ℕ} {c_l B : ℝ}
    {ℓ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g) (hB : ∀ W, ‖g W‖ ≤ B) {t₀ h : ℝ}
    {U₀ : Matrix (Fin m) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ : Matrix (Fin n) (Fin r) ℝ} {K : ℝ → Matrix (Fin m) (Fin r) ℝ}
    {U₁ : Matrix (Fin m) (Fin r) ℝ} {L : ℝ → Matrix (Fin n) (Fin r) ℝ}
    {Y₁ : Matrix (Fin m) (Fin n) ℝ}
    (hbc : IsBCPSIStep g t₀ h U₀ S₀ V₀ K U₁ L Y₁) :
    let α_L := sInf ((fun s ↦ ‖(g (U₁ * (L s)ᵀ))ᵀ * U₁‖) '' Set.Icc t₀ (t₀ + h))
    ℓ Y₁ ≤ ℓ (U₀ * S₀ * V₀ᵀ) + B * ‖(1 - basisProj U₁) * (U₀ * S₀ * V₀ᵀ)‖ +
      (c_l / 2) * ‖(1 - basisProj U₁) * (U₀ * S₀ * V₀ᵀ)‖ ^ 2 - h * α_L ^ 2 := by
  let Y₀ : Matrix (Fin m) (Fin n) ℝ := U₀ * S₀ * V₀ᵀ
  obtain ⟨_, _, hL_le⟩ := bcPSIStep_lStep_loss_le hsmooth hbc
  have hquad := loss_le_add_inner_add_half_mul_norm_sq hsmooth (basisProj U₁ * Y₀) Y₀
  have hnorm_eq : ‖basisProj U₁ * Y₀ - Y₀‖ = ‖(1 - basisProj U₁) * Y₀‖ := by
    rw [show basisProj U₁ * Y₀ - Y₀ = -((1 - basisProj U₁) * Y₀) by
      rw [Matrix.sub_mul, Matrix.one_mul]; abel, norm_neg]
  have hcs : ⟪g Y₀, basisProj U₁ * Y₀ - Y₀⟫ ≤ B * ‖(1 - basisProj U₁) * Y₀‖ := by
    calc ⟪g Y₀, basisProj U₁ * Y₀ - Y₀⟫
        ≤ ‖g Y₀‖ * ‖basisProj U₁ * Y₀ - Y₀‖ := real_inner_le_norm _ _
      _ ≤ B * ‖basisProj U₁ * Y₀ - Y₀‖ := mul_le_mul_of_nonneg_right (hB Y₀) (norm_nonneg _)
      _ = B * ‖(1 - basisProj U₁) * Y₀‖ := by rw [hnorm_eq]
  rw [hnorm_eq] at hquad
  linarith

end Lemma54

end Papers.arxiv_2502_03006
