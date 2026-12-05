module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konrad Kolesko, Matthias Meiners, Ivana
   Tomic, "Convergence of complex martingales in supercritical multi-type general branching
   processes in $L^q$ for $1 < q \leq 2$", arXiv:2507.21887, https://arxiv.org/abs/2507.21887.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2507_21887.Example32Model
public import Papers.arxiv_2507_21887.ExamplesMatrix
public import Papers.arxiv_2507_21887.TreeRealization

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Covariance
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Moments.Variance

/-!
# Example 3.2: Nondegeneracy Under $\mathbf{P}^1$

This module formalizes the nondegeneracy claim of Example 3.2 of Kolesko, Meiners, and Tomic
(`arXiv:2507.21887v1`, Section 3, lines 937–943) on canonical `Mathlib` / `TauCeti` /
`PaperLib` carriers:

- Under $\mathbf{P}^1$ (`ex32Measure ⟨α, hα.le⟩ (Measure.dirac 0)`), the two distinct normalized
  scalar martingales $M_1(t) = W_t(\alpha)_{0, 0} / \alpha$ and
  $M_2(t) = W_t(\alpha)_{0, 1} / \alpha$ converge in $L^2(\mathbf{P}^1)$ and
  $\mathbf{P}^1$-a.s. to limits $M_{1, \infty}, M_{2, \infty}$ with
  $\mathbf{E}^1[M_{1, \infty}] = 1$, $\mathbf{E}^1[M_{2, \infty}] = 2$, strictly positive
  real-part variances ($\ge 1/2 > 0$), and $\mathbf{P}^1(M_{1, \infty} = 0) < 1$,
  $\mathbf{P}^1(M_{2, \infty} = 0) < 1$.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21887

open Complex Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology

private def signedEval (f : ℝ → ℝ) (N : Measure ℝ) : ℝ :=
  (∫⁻ s, ENNReal.ofReal (max (f s) 0) ∂N).toReal -
    (∫⁻ s, ENNReal.ofReal (max (-f s) 0) ∂N).toReal

@[fun_prop]
private lemma measurable_signedEval {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (signedEval f) := by
  unfold signedEval
  have hm1 : Measurable fun N : Measure ℝ ↦ ∫⁻ s, ENNReal.ofReal (max (f s) 0) ∂N :=
    Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp (hf.max measurable_const))
  have hm2 : Measurable fun N : Measure ℝ ↦ ∫⁻ s, ENNReal.ofReal (max (-f s) 0) ∂N :=
    Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp (hf.neg.max measurable_const))
  exact (ENNReal.measurable_toReal.comp hm1).sub (ENNReal.measurable_toReal.comp hm2)

private lemma integral_eq_signedEval {f : ℝ → ℝ} {N : Measure ℝ}
    (hf : Measurable f) (hint : Integrable f N) :
    ∫ s, f s ∂N = signedEval f N := by
  have hp : ∫ s, max (f s) 0 ∂N = (∫⁻ s, ENNReal.ofReal (max (f s) 0) ∂N).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ le_max_right _ _)
      (hf.max measurable_const).aestronglyMeasurable
  have hn : ∫ s, max (-f s) 0 ∂N = (∫⁻ s, ENNReal.ofReal (max (-f s) 0) ∂N).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ le_max_right _ _)
      (hf.neg.max measurable_const).aestronglyMeasurable
  calc ∫ s, f s ∂N
      = ∫ s, (max (f s) 0 - max (-f s) 0) ∂N :=
        integral_congr_ae (ae_of_all _ fun s ↦ (max_zero_sub_max_neg_zero_eq_self (f s)).symm)
    _ = (∫ s, max (f s) 0 ∂N) - ∫ s, max (-f s) 0 ∂N :=
        integral_sub hint.pos_part hint.neg_part
    _ = signedEval f N := by rw [hp, hn, signedEval]

/-- **Example 3.2 nondegeneracy (`arXiv:2507.21887v1`, lines 937–942)**:
For any $\alpha > 0$, under $\mathbf{P}^1$ (`ex32Measure ⟨α, hα.le⟩ (Measure.dirac 0)`), the two
distinct normalized scalar martingales
$M_1(t) = W_t(\alpha)_{0, 0} / \alpha$ and $M_2(t) = W_t(\alpha)_{0, 1} / \alpha$ converge in
$L^2(\mathbf{P}^1)$ and $\mathbf{P}^1$-a.s. to limits $M_{1, \infty}, M_{2, \infty}$ with
$\mathbf{E}^1[M_{1, \infty}] = 1$, $\mathbf{E}^1[M_{2, \infty}] = 2$, strictly positive real-part
variances ($\ge 1/2 > 0$), and $\mathbf{P}^1(M_{1, \infty} = 0) < 1$,
$\mathbf{P}^1(M_{2, \infty} = 0) < 1$. -/
theorem example_3_2_nondegeneracy {α : ℝ} (hα : 0 < α) :
    let r : ℝ≥0 := ⟨α, hα.le⟩
    let B := ex32Process
    let P₁ := ex32Measure r (Measure.dirac (0 : Fin 2))
    let k := resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ)
    let A := resolventPoleMatrices (B.laplaceMatrix P₁) (α : ℂ)
    ∀ hk0 : 0 < k,
      let M₁ : ℝ≥0 → TreeOmega 2 Ex32Node → ℂ :=
        fun t ω ↦ B.nermanMartingale (α : ℂ) A (t : ℝ) ω ⟨0, hk0⟩ 0 / (α : ℂ)
      let M₂ : ℝ≥0 → TreeOmega 2 Ex32Node → ℂ :=
        fun t ω ↦ B.nermanMartingale (α : ℂ) A (t : ℝ) ω ⟨0, hk0⟩ 1 / (α : ℂ)
      ∃ M₁_inf M₂_inf : TreeOmega 2 Ex32Node → ℂ,
        MemLp M₁_inf 2 P₁ ∧
        MemLp M₂_inf 2 P₁ ∧
        (∀ t : ℝ≥0, M₁ t =ᵐ[P₁] P₁[M₁_inf | B.cmjFiltration t]) ∧
        (∀ t : ℝ≥0, M₂ t =ᵐ[P₁] P₁[M₂_inf | B.cmjFiltration t]) ∧
        (∀ᵐ ω ∂P₁, Tendsto (fun n : ℕ ↦ M₁ n ω) atTop (𝓝 (M₁_inf ω))) ∧
        (∀ᵐ ω ∂P₁, Tendsto (fun n : ℕ ↦ M₂ n ω) atTop (𝓝 (M₂_inf ω))) ∧
        Tendsto (fun t : ℝ≥0 ↦ ∫ ω, ‖M₁ t ω - M₁_inf ω‖ ^ (2 : ℝ) ∂P₁) atTop (𝓝 0) ∧
        Tendsto (fun t : ℝ≥0 ↦ ∫ ω, ‖M₂ t ω - M₂_inf ω‖ ^ (2 : ℝ) ∂P₁) atTop (𝓝 0) ∧
        ∫ ω, M₁_inf ω ∂P₁ = 1 ∧
        ∫ ω, M₂_inf ω ∂P₁ = 2 ∧
        0 < Var[fun ω ↦ (M₁_inf ω).re; P₁] ∧
        0 < Var[fun ω ↦ (M₂_inf ω).re; P₁] ∧
        P₁ {ω | M₁_inf ω = 0} < 1 ∧
        P₁ {ω | M₂_inf ω = 0} < 1 := by
  intro r B P₁ k A hk0 M₁ M₂
  obtain ⟨hLaw, _, hA2, hdomα, hdet0, hk2, hA1_eq, hA2_eq, hA3, _, _, _, _⟩ :=
    example_3_2_analysis hα (Measure.dirac (0 : Fin 2))
  have hk2' : k = 2 := hk2
  have hk1 : 1 < k := by omega
  obtain ⟨W_inf, hW_mem, ⟨_, _, hW_bdd⟩, hW_cl, hW_as, _, hW_L2⟩ :=
    B.thm_martingale_convergence_Lq hLaw hA2 hdomα hdet0 (hA3 2 (by norm_num) le_rfl)
      (by simpa using div_lt_self hα one_lt_two)
  have hα_c : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hW_mem2 : MemLp W_inf 2 P₁ := by simpa using hW_mem
  have hW_int : Integrable W_inf P₁ :=
    memLp_one_iff_integrable.mp (hW_mem2.mono_exponent (by norm_num))
  let coordMap (j : Fin 2) : Matrix (Fin k) (Fin 2) ℂ →L[ℝ] ℂ :=
    { toLinearMap :=
        { toFun := fun M ↦ M ⟨0, hk0⟩ j / (α : ℂ)
          map_add' := fun M N ↦ by simp [add_div]
          map_smul' := fun c M ↦ by simp [Complex.real_smul, mul_div_assoc] }
      cont :=
        (Continuous.matrix_elem
          (continuous_id : Continuous (fun M : Matrix (Fin k) (Fin 2) ℂ ↦ M))
          (⟨0, hk0⟩ : Fin k) j).div_const _ }
  let M₁_inf : TreeOmega 2 Ex32Node → ℂ := coordMap 0 ∘ W_inf
  let M₂_inf : TreeOmega 2 Ex32Node → ℂ := coordMap 1 ∘ W_inf
  have hM_mem (j : Fin 2) : MemLp (coordMap j ∘ W_inf) 2 P₁ :=
    (coordMap j).comp_memLp' hW_mem2
  have hM_int (j : Fin 2) : Integrable (coordMap j ∘ W_inf) P₁ :=
    memLp_one_iff_integrable.mp ((hM_mem j).mono_exponent (by norm_num))
  have hM_cl (j : Fin 2) (t : ℝ≥0) :
      (fun ω ↦ B.nermanMartingale (α : ℂ) A (t : ℝ) ω ⟨0, hk0⟩ j / (α : ℂ)) =ᵐ[P₁]
        P₁[coordMap j ∘ W_inf | B.cmjFiltration t] := by
    have hcomp := (coordMap j).comp_condExp_comm hW_int (m := B.cmjFiltration t)
    filter_upwards [hW_cl t, hcomp] with ω h1 h2
    change coordMap j (B.nermanMartingale (α : ℂ) A (t : ℝ) ω) = _
    rw [h1]
    exact h2
  have hM_as (j : Fin 2) :
      ∀ᵐ ω ∂P₁,
        Tendsto (fun n : ℕ ↦ B.nermanMartingale (α : ℂ) A (n : ℝ) ω ⟨0, hk0⟩ j / (α : ℂ))
          atTop (𝓝 ((coordMap j ∘ W_inf) ω)) := by
    filter_upwards [hW_as] with ω hω
    exact ((coordMap j).continuous.tendsto (W_inf ω)).comp hω
  have hM_L2 (j : Fin 2) :
      Tendsto (fun t : ℝ≥0 ↦ ∫ ω,
        ‖B.nermanMartingale (α : ℂ) A (t : ℝ) ω ⟨0, hk0⟩ j / (α : ℂ) -
          (coordMap j ∘ W_inf) ω‖ ^ (2 : ℝ) ∂P₁) atTop (𝓝 0) := by
    have hle : ∀ t : ℝ≥0,
        ∫ ω, ‖coordMap j (B.nermanMartingale (α : ℂ) A (t : ℝ) ω - W_inf ω)‖ ^ (2 : ℝ) ∂P₁ ≤
          ‖coordMap j‖ ^ (2 : ℝ) *
            ∫ ω, ‖B.nermanMartingale (α : ℂ) A (t : ℝ) ω - W_inf ω‖ ^ (2 : ℝ) ∂P₁ := fun t ↦ by
      rw [← integral_const_mul]
      have hrhs_mem : MemLp (fun ω ↦ B.nermanMartingale (α : ℂ) A (t : ℝ) ω - W_inf ω)
          (ENNReal.ofReal 2) P₁ := (hW_bdd t).1.sub hW_mem
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
        ((memLp_ofReal_integrable_norm_rpow (by norm_num) hrhs_mem).const_mul _)
        (ae_of_all _ fun ω ↦ ?_)
      have h1 : ‖coordMap j (B.nermanMartingale (α : ℂ) A (t : ℝ) ω - W_inf ω)‖ ≤
          ‖coordMap j‖ * ‖B.nermanMartingale (α : ℂ) A (t : ℝ) ω - W_inf ω‖ :=
        (coordMap j).le_opNorm _
      calc ‖coordMap j (B.nermanMartingale (α : ℂ) A (t : ℝ) ω - W_inf ω)‖ ^ (2 : ℝ)
          ≤ (‖coordMap j‖ * ‖B.nermanMartingale (α : ℂ) A (t : ℝ) ω - W_inf ω‖) ^ (2 : ℝ) :=
            Real.rpow_le_rpow (norm_nonneg _) h1 (by norm_num)
        _ = ‖coordMap j‖ ^ (2 : ℝ) *
              ‖B.nermanMartingale (α : ℂ) A (t : ℝ) ω - W_inf ω‖ ^ (2 : ℝ) :=
            Real.mul_rpow (norm_nonneg (coordMap j)) (norm_nonneg _)
    have hfn_eq : (fun t : ℝ≥0 ↦ ∫ ω,
        ‖B.nermanMartingale (α : ℂ) A (t : ℝ) ω ⟨0, hk0⟩ j / (α : ℂ) -
          (coordMap j ∘ W_inf) ω‖ ^ (2 : ℝ) ∂P₁) =
        fun t : ℝ≥0 ↦
          ∫ ω, ‖coordMap j (B.nermanMartingale (α : ℂ) A (t : ℝ) ω - W_inf ω)‖ ^ (2 : ℝ) ∂P₁ :=
      funext fun t ↦ integral_congr_ae (ae_of_all _ fun ω ↦
        congrArg (fun x : ℂ ↦ ‖x‖ ^ (2 : ℝ)) ((coordMap j).map_sub _ _).symm)
    rw [hfn_eq]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hW_L2.const_mul (‖coordMap j‖ ^ (2 : ℝ)))
      (fun t ↦ integral_nonneg fun _ ↦ by positivity) hle
  have hanc0 : ∀ᵐ ω ∂P₁, ω.1 = 0 := by
    have hP0 : P₁ {ω : TreeOmega 2 Ex32Node | ω.1 ≠ 0} = 0 := by
      have hset : {ω : TreeOmega 2 Ex32Node | ω.1 ≠ 0} = ({0}ᶜ : Set (Fin 2)) ×ˢ Set.univ := by
        ext ⟨a, b⟩; simp
      dsimp [P₁]
      rw [hset, ex32Measure_eq, treeMeasure_def, Measure.prod_prod]
      simp
    rw [ae_iff]
    simpa using hP0
  have hint_M (j : Fin 2) :
      ∫ ω, (coordMap j ∘ W_inf) ω ∂P₁ = (if j = 0 then (1 : ℂ) else 2) := by
    have h0_eq : ∫ ω, (coordMap j ∘ W_inf) ω ∂P₁ =
        ∫ ω, (coordMap j) (B.nermanMartingale (α : ℂ) A 0 ω) ∂P₁ := by
      rw [← integral_condExp (B.cmjFiltration.le 0)]
      exact integral_congr_ae (hM_cl j 0).symm
    have hW0_int := B.integrable_nermanMartingale hLaw hA2 hdomα A 0
    have hcomm : ∫ ω, (coordMap j) (B.nermanMartingale (α : ℂ) A 0 ω) ∂P₁ =
        (coordMap j) (∫ ω, B.nermanMartingale (α : ℂ) A 0 ω ∂P₁) :=
      (coordMap j).integral_comp_comm hW0_int
    have hE := B.integral_nermanMartingale_eq hLaw hA2 hdomα hdet0 0
    dsimp only [NNReal.coe_zero] at hE
    have hae_anc : (fun ω ↦ kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω) *
        stackPoleMatrices A) =ᵐ[P₁]
        fun _ ↦ kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (0 : Fin 2) * stackPoleMatrices A := by
      filter_upwards [hanc0] with ω hω
      rw [ex32Process_ancestorType, hω]
    have hk0' : 0 < resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ) := hk0
    have hA1 : A ⟨0, hk0'⟩ = !![(α : ℂ), 2 * (α : ℂ); 0, (α : ℂ)] := hA1_eq hk0'
    rw [h0_eq, hcomm, hE, integral_congr_ae hae_anc, integral_const,
      Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
    change (kroneckerRow (1 : Matrix (Fin (resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ)))
        (Fin (resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ))) ℂ) (0 : Fin 2) *
      stackPoleMatrices A) ⟨0, hk0'⟩ j / (α : ℂ) = _
    rw [kroneckerRow_one_mul_apply, stackPoleMatrices_apply, hA1]
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
    · simp [div_self hα_c]
    · simp only [one_ne_zero, ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [mul_div_cancel_right₀ _ hα_c]
  have hvar_ge (j : Fin 2) :
      Var[fun ω ↦ (B.nermanMartingale (α : ℂ) A 0 ω ⟨0, hk0⟩ j / (α : ℂ)).re; P₁] ≤
        Var[fun ω ↦ ((coordMap j ∘ W_inf) ω).re; P₁] := by
    let T_ℝ : Matrix (Fin k) (Fin 2) ℂ →L[ℝ] ℝ := Complex.reCLM.comp (coordMap j)
    let Z : TreeOmega 2 Ex32Node → ℝ := fun ω ↦ ((coordMap j ∘ W_inf) ω).re
    let Z₀ : TreeOmega 2 Ex32Node → ℝ :=
      fun ω ↦ (B.nermanMartingale (α : ℂ) A 0 ω ⟨0, hk0⟩ j / (α : ℂ)).re
    have hZ_mem : MemLp Z 2 P₁ := T_ℝ.comp_memLp' hW_mem2
    have hZ_int : Integrable Z P₁ :=
      memLp_one_iff_integrable.mp (hZ_mem.mono_exponent (by norm_num))
    have hZ0_mem : MemLp Z₀ 2 P₁ := T_ℝ.comp_memLp' (by simpa using (hW_bdd 0).1)
    have hcl_re : Z₀ =ᵐ[P₁] P₁[Z | B.cmjFiltration 0] := by
      have h1 := Complex.reCLM.comp_condExp_comm (hM_int j) (m := B.cmjFiltration 0)
      have hM0 : (fun ω ↦ B.nermanMartingale (α : ℂ) A 0 ω ⟨0, hk0⟩ j / (α : ℂ)) =ᵐ[P₁]
          P₁[coordMap j ∘ W_inf | B.cmjFiltration 0] := by
        simpa using hM_cl j 0
      filter_upwards [hM0, h1] with ω ha hb
      change (B.nermanMartingale (α : ℂ) A 0 ω ⟨0, hk0⟩ j / (α : ℂ)).re = _
      rw [ha]
      exact hb
    have hE_eq : P₁[Z₀] = P₁[Z] := by
      rw [integral_congr_ae hcl_re, integral_condExp (B.cmjFiltration.le 0)]
    let c : ℝ := P₁[Z]
    have hcl_sub : (fun ω ↦ Z₀ ω - c) =ᵐ[P₁] P₁[fun ω ↦ Z ω - c | B.cmjFiltration 0] := by
      have hsub := condExp_sub hZ_int (integrable_const c) (B.cmjFiltration 0)
      have hcon : P₁[fun _ : TreeOmega 2 Ex32Node ↦ c | B.cmjFiltration 0] = fun _ ↦ c :=
        condExp_const (B.cmjFiltration.le 0) c
      filter_upwards [hcl_re, hsub] with ω h1 h2
      have h2' := h2
      rw [hcon] at h2'
      change Z₀ ω - c = P₁[fun ω' ↦ Z ω' - c | B.cmjFiltration 0] ω
      rw [h1]
      exact h2'.symm
    have hZsub : MemLp (fun ω ↦ Z ω - c) (ENNReal.ofReal 2) P₁ := by
      rw [ENNReal.ofReal_ofNat]
      exact (hZ_mem.sub (memLp_const c) : MemLp (fun ω ↦ Z ω - c) 2 P₁)
    have hZc_int : Integrable (fun ω ↦ ‖Z ω - c‖ ^ (2 : ℝ)) P₁ :=
      memLp_ofReal_integrable_norm_rpow (by norm_num) hZsub
    calc Var[Z₀; P₁]
        = ∫ ω, (Z₀ ω - c) ^ 2 ∂P₁ := by
          rw [variance_eq_integral hZ0_mem.aemeasurable, hE_eq]
      _ = ∫ ω, ‖Z₀ ω - c‖ ^ (2 : ℝ) ∂P₁ := by
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          dsimp only
          rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
      _ = ∫ ω, ‖P₁[fun ω' ↦ Z ω' - c | B.cmjFiltration 0] ω‖ ^ (2 : ℝ) ∂P₁ :=
          integral_congr_ae (hcl_sub.mono fun ω h ↦ by simp [h])
      _ ≤ ∫ ω, ‖Z ω - c‖ ^ (2 : ℝ) ∂P₁ :=
          MeasureTheory.integral_norm_condExp_rpow_le (by norm_num) hZc_int
      _ = ∫ ω, (Z ω - c) ^ 2 ∂P₁ := by
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          dsimp only
          rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
      _ = Var[Z; P₁] := (variance_eq_integral hZ_mem.aemeasurable).symm
  let N₁ : TreeOmega 2 Ex32Node → Measure ℝ := fun ω ↦ pppCountMeasure (ω.2 []).1
  let N₂ : TreeOmega 2 Ex32Node → Measure ℝ := fun ω ↦ pppCountMeasure (ω.2 [0]).2
  let Λ : Measure ℝ := (r : ℝ≥0∞) • volume.restrict (Set.Ici (0 : ℝ))
  have _ : SigmaFinite Λ :=
    inferInstanceAs (SigmaFinite (r • volume.restrict (Set.Ici (0 : ℝ))))
  have hPRM₁ : TauCeti.Probability.IsPoissonRandomMeasure P₁ N₁ Λ :=
    isPoissonRandomMeasure_fst_ex32 r (Measure.dirac 0) []
  have hPRM₂ : TauCeti.Probability.IsPoissonRandomMeasure P₁ N₂ Λ :=
    isPoissonRandomMeasure_snd_ex32 r (Measure.dirac 0) [0]
  have hN₁_zero : ∀ᵐ ω ∂P₁, N₁ ω {(0 : ℝ)} = 0 := by
    have hvoid := hPRM₁.voidProb_eq (measurableSet_singleton (0 : ℝ))
    rw [Measure.voidProb_def] at hvoid
    have hΛ0 : Λ {(0 : ℝ)} = 0 := by simp [Λ]
    rw [hΛ0, ENNReal.expNeg_zero, ENNReal.coe_one] at hvoid
    rw [ae_iff]
    have hm : MeasurableSet {ω : TreeOmega 2 Ex32Node | N₁ ω {(0 : ℝ)} = 0} :=
      measurableSet_eq_fun ((Measure.measurable_coe (measurableSet_singleton 0)).comp
        hPRM₁.measurable) measurable_const
    rw [show {ω : TreeOmega 2 Ex32Node | ¬ N₁ ω {(0 : ℝ)} = 0} =
        ({ω : TreeOmega 2 Ex32Node | N₁ ω {(0 : ℝ)} = 0})ᶜ from rfl,
      measure_compl hm (measure_ne_top P₁ _), hvoid, measure_univ, tsub_self]
  have hN₂_zero : ∀ᵐ ω ∂P₁, N₂ ω {(0 : ℝ)} = 0 := by
    have hvoid := hPRM₂.voidProb_eq (measurableSet_singleton (0 : ℝ))
    rw [Measure.voidProb_def] at hvoid
    have hΛ0 : Λ {(0 : ℝ)} = 0 := by simp [Λ]
    rw [hΛ0, ENNReal.expNeg_zero, ENNReal.coe_one] at hvoid
    rw [ae_iff]
    have hm : MeasurableSet {ω : TreeOmega 2 Ex32Node | N₂ ω {(0 : ℝ)} = 0} :=
      measurableSet_eq_fun ((Measure.measurable_coe (measurableSet_singleton 0)).comp
        hPRM₂.measurable) measurable_const
    rw [show {ω : TreeOmega 2 Ex32Node | ¬ N₂ ω {(0 : ℝ)} = 0} =
        ({ω : TreeOmega 2 Ex32Node | N₂ ω {(0 : ℝ)} = 0})ᶜ from rfl,
      measure_compl hm (measure_ne_top P₁ _), hvoid, measure_univ, tsub_self]
  let f₀ : ℝ → ℝ := fun s ↦ if 0 ≤ s then Real.exp (-α * s) else 0
  let f₁ : ℝ → ℝ := fun s ↦ if 0 ≤ s then (2 - α * s) * Real.exp (-α * s) else 0
  have hf₀_meas : Measurable f₀ :=
    Measurable.ite (measurableSet_le measurable_const measurable_id)
      (Real.measurable_exp.comp (measurable_const.mul measurable_id)) measurable_const
  have hf₁_meas : Measurable f₁ :=
    Measurable.ite (measurableSet_le measurable_const measurable_id)
      ((measurable_const.sub (measurable_const.mul measurable_id)).mul
        (Real.measurable_exp.comp (measurable_const.mul measurable_id)))
      measurable_const
  have hfi₀ : Integrable f₀ Λ := by
    have hvol : Integrable f₀ (volume.restrict (Set.Ici (0 : ℝ))) := by
      refine (integrable_pow_mul_exp_Ici 0 hα).congr (ae_restrict_of_forall_mem measurableSet_Ici
        fun s hs ↦ ?_)
      simp [f₀, Set.mem_Ici.mp hs]
    exact hvol.smul_measure ENNReal.coe_ne_top
  have hfi₀_sq : Integrable (fun s ↦ f₀ s ^ 2) Λ := by
    have hvol : Integrable (fun s ↦ f₀ s ^ 2) (volume.restrict (Set.Ici (0 : ℝ))) := by
      refine (integrable_pow_mul_exp_Ici 0 (by positivity : 0 < 2 * α)).congr
        (ae_restrict_of_forall_mem measurableSet_Ici fun s hs ↦ ?_)
      simp only [f₀, Set.mem_Ici.mp hs, ↓reduceIte, pow_zero, one_mul]
      rw [sq, ← Real.exp_add]
      congr 1; ring
    exact hvol.smul_measure ENNReal.coe_ne_top
  have hfi₁ : Integrable f₁ Λ := by
    have hvol : Integrable f₁ (volume.restrict (Set.Ici (0 : ℝ))) := by
      have hlin := ((integrable_pow_mul_exp_Ici 0 hα).const_mul (2 : ℝ)).sub
        ((integrable_pow_mul_exp_Ici 1 hα).const_mul α)
      refine hlin.congr (ae_restrict_of_forall_mem measurableSet_Ici fun s hs ↦ ?_)
      simp only [Pi.sub_apply, f₁, Set.mem_Ici.mp hs, ↓reduceIte, pow_zero, one_mul, pow_one]
      ring
    exact hvol.smul_measure ENNReal.coe_ne_top
  have hfi₁_sq : Integrable (fun s ↦ f₁ s ^ 2) Λ := by
    have hvol : Integrable (fun s ↦ f₁ s ^ 2) (volume.restrict (Set.Ici (0 : ℝ))) := by
      have hlin := (((integrable_pow_mul_exp_Ici 0 (by positivity : 0 < 2 * α)).const_mul
          (4 : ℝ)).sub
        ((integrable_pow_mul_exp_Ici 1 (by positivity : 0 < 2 * α)).const_mul (4 * α))).add
        ((integrable_pow_mul_exp_Ici 2 (by positivity : 0 < 2 * α)).const_mul (α ^ 2))
      refine hlin.congr (ae_restrict_of_forall_mem measurableSet_Ici fun s hs ↦ ?_)
      simp only [Pi.add_apply, Pi.sub_apply, f₁, Set.mem_Ici.mp hs, ↓reduceIte, pow_zero,
        one_mul, pow_one]
      have hexp : Real.exp (-α * s) ^ 2 = Real.exp (-(2 * α) * s) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [mul_pow, hexp]
      ring
    exact hvol.smul_measure ENNReal.coe_ne_top
  have hM₀_ae :
      (fun ω ↦ (B.nermanMartingale (α : ℂ) A 0 ω ⟨0, hk0⟩ 0 / (α : ℂ)).re) =ᵐ[P₁]
        (fun ω ↦ ∫ s, f₀ s ∂(N₁ ω)) ∧
      (fun ω ↦ (B.nermanMartingale (α : ℂ) A 0 ω ⟨0, hk0⟩ 1 / (α : ℂ)).re) =ᵐ[P₁]
        (fun ω ↦ (∫ s, f₁ s ∂(N₁ ω)) + ∫ s, f₀ s ∂(N₂ ω)) := by
    have hW0 := B.nermanMartingale_ae_eq_nermanInnovationSum hLaw hA2 hdomα A 0
    have hae_fin : ∀ᵐ ω ∂P₁,
        (ω.1 = 0 ∧ N₁ ω {(0 : ℝ)} = 0 ∧ N₂ ω {(0 : ℝ)} = 0 ∧
          Integrable f₀ (N₁ ω) ∧ Integrable f₁ (N₁ ω) ∧ Integrable f₀ (N₂ ω) ∧
          B.nermanMartingale (α : ℂ) A 0 ω = B.nermanInnovationSum (α : ℂ) A 0 ω) := by
      filter_upwards [hanc0, hN₁_zero, hN₂_zero,
        hPRM₁.ae_integrable hf₀_meas hfi₀,
        hPRM₁.ae_integrable hf₁_meas hfi₁,
        hPRM₂.ae_integrable hf₀_meas hfi₀, hW0] with ω h1 h2 h3 h4 h5 h6 h7
      exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have hae0 : ∀ ω : TreeOmega 2 Ex32Node,
        ω.1 = 0 → N₁ ω {(0 : ℝ)} = 0 → N₂ ω {(0 : ℝ)} = 0 →
        Integrable f₀ (N₁ ω) → Integrable f₁ (N₁ ω) → Integrable f₀ (N₂ ω) →
        B.nermanMartingale (α : ℂ) A 0 ω = B.nermanInnovationSum (α : ℂ) A 0 ω →
        (B.nermanMartingale (α : ℂ) A 0 ω ⟨0, hk0⟩ 0 / (α : ℂ)).re =
          ∫ s, f₀ s ∂(N₁ ω) ∧
        (B.nermanMartingale (α : ℂ) A 0 ω ⟨0, hk0⟩ 1 / (α : ℂ)).re =
          (∫ s, f₁ s ∂(N₁ ω)) + ∫ s, f₀ s ∂(N₂ ω) := by
      intro ω hω1 hN1_0 hN2_0 hint_f0_1 hint_f1_1 hint_f0_2 hW_eq
      have hpos_nil : ∀ k' : ℕ, 0 < B.birthDelay [] 0 (k' + 1) ω := fun k' ↦ by
        by_contra hle0
        have h0 : B.birthDelay [] 0 (k' + 1) ω = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle0)
        have hge : (1 : ℝ≥0∞) ≤ B.offspringPointProcess [] 0 0 ω {(0 : ℝ)} := by
          rw [B.offspringPointProcess_def, Measure.sum_apply _ (measurableSet_singleton (0 : ℝ))]
          have hmem : k' + 1 ∈
              {m : ℕ | B.birthDelay [] 0 m ω < ⊤ ∧ B.childType [] 0 m ω = (0 : Fin 2)} :=
            ⟨h0 ▸ ENNReal.zero_lt_top, ex32Process_childType_zero_succ [] k' ω⟩
          calc (1 : ℝ≥0∞)
              = ({m : ℕ | B.birthDelay [] 0 m ω < ⊤ ∧
                  B.childType [] 0 m ω = (0 : Fin 2)}.indicator
                  (fun m ↦ Measure.dirac (B.birthDelay [] 0 m ω).toReal) (k' + 1)) {(0 : ℝ)} := by
                rw [Set.indicator_of_mem hmem, h0, ENNReal.toReal_zero,
                  Measure.dirac_apply_of_mem (Set.mem_singleton _)]
            _ ≤ _ := le_tsum (fun m ↦
                ({m' : ℕ | B.birthDelay [] 0 m' ω < ⊤ ∧
                  B.childType [] 0 m' ω = (0 : Fin 2)}.indicator
                  (fun m' ↦ Measure.dirac (B.birthDelay [] 0 m' ω).toReal) m) {(0 : ℝ)}) (k' + 1)
        rw [ex32_offspringPointProcess_zero_zero] at hge
        change (1 : ℝ≥0∞) ≤ N₁ ω {(0 : ℝ)} at hge
        rw [hN1_0] at hge
        exact not_le_of_gt zero_lt_one hge
      have hpos_0 : ∀ c : ℕ, 0 < B.birthDelay [0] 1 c ω := fun c ↦ by
        by_contra hle0
        have h0 : B.birthDelay [0] 1 c ω = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle0)
        have hge : (1 : ℝ≥0∞) ≤ B.offspringPointProcess [0] 1 1 ω {(0 : ℝ)} := by
          rw [B.offspringPointProcess_def, Measure.sum_apply _ (measurableSet_singleton (0 : ℝ))]
          have hmem : c ∈
              {m : ℕ | B.birthDelay [0] 1 m ω < ⊤ ∧ B.childType [0] 1 m ω = (1 : Fin 2)} :=
            ⟨h0 ▸ ENNReal.zero_lt_top, ex32Process_childType_one [0] c ω⟩
          calc (1 : ℝ≥0∞)
              = ({m : ℕ | B.birthDelay [0] 1 m ω < ⊤ ∧
                  B.childType [0] 1 m ω = (1 : Fin 2)}.indicator
                  (fun m ↦ Measure.dirac (B.birthDelay [0] 1 m ω).toReal) c) {(0 : ℝ)} := by
                rw [Set.indicator_of_mem hmem, h0, ENNReal.toReal_zero,
                  Measure.dirac_apply_of_mem (Set.mem_singleton _)]
            _ ≤ _ := le_tsum (fun m ↦
                ({m' : ℕ | B.birthDelay [0] 1 m' ω < ⊤ ∧
                  B.childType [0] 1 m' ω = (1 : Fin 2)}.indicator
                  (fun m' ↦ Measure.dirac (B.birthDelay [0] 1 m' ω).toReal) m) {(0 : ℝ)}) c
        rw [ex32_offspringPointProcess_one_one] at hge
        change (1 : ℝ≥0∞) ≤ N₂ ω {(0 : ℝ)} at hge
        rw [hN2_0] at hge
        exact not_le_of_gt zero_lt_one hge
      have htau_nil : B.nodeType [] ω = 0 := by
        rw [B.nodeType_nil, ex32Process_ancestorType]; exact hω1
      have htau_0 : B.nodeType [0] ω = 1 := by
        rw [show ([0] : List ℕ) = [] ++ [0] from rfl, B.nodeType_snoc, htau_nil]
        exact ex32Process_childType_zero_zero [] ω
      have hS_0 : B.birthTime [0] ω = 0 := by
        rw [show ([0] : List ℕ) = [] ++ [0] from rfl, B.birthTime_snoc, B.birthTime_nil,
          zero_add, B.actualDelay_def, htau_nil]
        exact ex32Process_birthDelay_zero_zero [] ω
      have hmem_only : ∀ u : List ℕ,
          (u ∈ B.familyTree ω ∧ B.birthTime u ω ≤ ENNReal.ofReal 0) ↔ u = [] ∨ u = [0] := by
        intro u
        rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero, B.mem_familyTree_iff]
        constructor
        · rintro ⟨_, hSu⟩
          cases u with
          | nil => exact Or.inl rfl
          | cons d u' =>
            rcases eq_or_ne d 0 with rfl | hd
            · cases u' with
              | nil => exact Or.inr rfl
              | cons c u'' =>
                exfalso
                have hpref : [0, c] <+: 0 :: c :: u'' := ⟨u'', rfl⟩
                have hle : B.birthTime [0, c] ω ≤ B.birthTime (0 :: c :: u'') ω :=
                  B.birthTime_mono_of_prefix hpref ω
                have hgt : 0 < B.birthTime [0, c] ω := by
                  rw [show ([0, c] : List ℕ) = [0] ++ [c] from rfl, B.birthTime_snoc, hS_0,
                    zero_add, B.actualDelay_def, htau_0]
                  exact hpos_0 c
                rw [hSu] at hle
                exact not_le_of_gt hgt hle
            · exfalso
              have hpref : [d] <+: d :: u' := ⟨u', rfl⟩
              have hle : B.birthTime [d] ω ≤ B.birthTime (d :: u') ω :=
                B.birthTime_mono_of_prefix hpref ω
              rcases Nat.exists_eq_succ_of_ne_zero hd with ⟨k', rfl⟩
              have hgt : 0 < B.birthTime [k' + 1] ω := by
                rw [show ([k' + 1] : List ℕ) = [] ++ [k' + 1] from rfl, B.birthTime_snoc,
                  B.birthTime_nil, zero_add, B.actualDelay_def, htau_nil]
                exact hpos_nil k'
              rw [hSu] at hle
              exact not_le_of_gt hgt hle
        · rintro (rfl | rfl)
          · simp [B.birthTime_nil]
          · simp [hS_0]
      have hk0' : 0 < resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ) := hk0
      have hk1' : 1 < resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ) := hk1
      have hA1 : A ⟨0, hk0'⟩ = !![(α : ℂ), 2 * (α : ℂ); 0, (α : ℂ)] := hA1_eq hk0'
      have hA2 : A ⟨1, hk1'⟩ = !![0, (α : ℂ) ^ 2; 0, 0] := hA2_eq hk1'
      have hinnov_eq : B.nermanMartingale (α : ℂ) A 0 ω =
          kroneckerRow
              (1 : Matrix (Fin (resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ)))
                (Fin (resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ))) ℂ)
              (0 : Fin 2) * B.reprodZ (α : ℂ) A [] ω +
          kroneckerRow
              (1 : Matrix (Fin (resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ)))
                (Fin (resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ))) ℂ)
              (1 : Fin 2) * B.reprodZ (α : ℂ) A [0] ω -
          kroneckerRow
              (1 : Matrix (Fin (resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ)))
                (Fin (resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ))) ℂ)
              (1 : Fin 2) * stackPoleMatrices A := by
        rw [hW_eq, B.nermanInnovationSum_def]
        simp only [le_refl, ↓reduceIte]
        let g : List ℕ → Matrix (Fin (resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ)))
            (Fin 2) ℂ := fun u ↦
          {ω' | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal 0}.indicator
            (fun ω' ↦ kroneckerRow
              (expMatrix _ (α : ℂ) (-(B.birthTime u ω').toReal))
              (B.nodeType u ω') * B.reprodY (α : ℂ) A u ω') ω
        have hsupp : ∀ u : List ℕ, u ∉ ({[], [0]} : Finset (List ℕ)) → g u = 0 := fun u hu ↦ by
          have hnot : ω ∉ {ω' | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal 0} := by
            intro hmem
            rcases (hmem_only u).mp hmem with rfl | rfl
            · exact hu (by simp)
            · exact hu (by simp)
          dsimp [g]
          exact Set.indicator_of_notMem hnot _
        have hsum_pair : (∑' u : List ℕ, g u) = g [] + g [0] := by
          rw [tsum_eq_sum (s := ({[], [0]} : Finset (List ℕ))) hsupp,
            Finset.sum_pair (by simp)]
        have hg_nil : g [] =
            kroneckerRow
                (1 : Matrix (Fin (resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ)))
                  (Fin (resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ))) ℂ)
                (0 : Fin 2) * B.reprodY (α : ℂ) A [] ω := by
          have hmem : ω ∈ {ω' | ([] : List ℕ) ∈ B.familyTree ω' ∧
              B.birthTime [] ω' ≤ ENNReal.ofReal 0} := (hmem_only []).mpr (Or.inl rfl)
          dsimp [g]
          rw [Set.indicator_of_mem hmem, B.birthTime_nil, ENNReal.toReal_zero, neg_zero,
            expMatrix_zero, htau_nil]
        have hg_0 : g [0] =
            kroneckerRow
                (1 : Matrix (Fin (resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ)))
                  (Fin (resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ))) ℂ)
                (1 : Fin 2) * B.reprodY (α : ℂ) A [0] ω := by
          have hmem : ω ∈ {ω' | ([0] : List ℕ) ∈ B.familyTree ω' ∧
              B.birthTime [0] ω' ≤ ENNReal.ofReal 0} := (hmem_only [0]).mpr (Or.inr rfl)
          dsimp [g]
          rw [Set.indicator_of_mem hmem, hS_0, ENNReal.toReal_zero, neg_zero, expMatrix_zero,
            htau_0]
        change kroneckerRow 1 (B.ancestorType ω) * stackPoleMatrices A + ∑' u, g u = _
        rw [hsum_pair, hg_nil, hg_0, ex32Process_ancestorType, hω1,
          B.reprodY_def, B.reprodY_def, Matrix.mul_sub, Matrix.mul_sub]
        abel
      have huniv :
          (Finset.univ : Finset (Fin (resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ)))) =
            {⟨0, hk0'⟩, ⟨1, hk1'⟩} := by
        ext m
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have hm2 : (m : ℕ) < 2 := lt_of_lt_of_eq m.2 hk2
        rcases (show (m : ℕ) = 0 ∨ (m : ℕ) = 1 by omega) with hm | hm
        · exact Or.inl (Fin.ext hm)
        · exact Or.inr (Fin.ext hm)
      have h01_ne : (⟨0, hk0'⟩ : Fin (resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ))) ≠
          ⟨1, hk1'⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this
      have hZ_nil_0 : (B.reprodZ (α : ℂ) A [] ω) (⟨0, hk0'⟩, (0 : Fin 2)) 0 =
          (α : ℂ) * ((∫ s, f₀ s ∂(N₁ ω) : ℝ) : ℂ) := by
        rw [B.reprodZ_def, Matrix.mul_apply, Fintype.sum_prod_type, huniv,
          Finset.sum_pair h01_ne, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [B.nodeExpIntegral_apply, stackPoleMatrices_apply, zero_sub]
        rw [hA1, hA2]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, mul_zero, add_zero]
        have hrestr : (ex32Process.offspringPointProcess [] 0 0 ω).restrict (Set.Ici (0 : ℝ)) =
            N₁ ω := by
          rw [ex32_offspringPointProcess_zero_zero]
          refine Measure.restrict_eq_self_of_ae_mem ?_
          simp only [ae_iff, Set.mem_Ici, not_le]
          rw [← ex32_offspringPointProcess_zero_zero]
          exact B.offspringPointProcess_Iio_zero [] 0 0 ω
        have hfn : (fun s : ℝ ↦
            expMatrix (resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ)) (α : ℂ) (-s)
              ⟨0, hk0'⟩ ⟨0, hk0'⟩) =ᵐ[N₁ ω] fun s : ℝ ↦ (f₀ s : ℂ) := by
          filter_upwards [show ∀ᵐ s ∂(N₁ ω), 0 ≤ s by
            simp only [ae_iff, not_le]
            dsimp [N₁]
            rw [← ex32_offspringPointProcess_zero_zero]
            exact B.offspringPointProcess_Iio_zero [] 0 0 ω] with s hs
          rw [expMatrix_apply_of_le _ _ le_rfl]
          simp [f₀, hs, Complex.ofReal_exp]
        have hcoe : ∫ a, (f₀ a : ℂ) ∂(N₁ ω) = ((∫ s, f₀ s ∂(N₁ ω) : ℝ) : ℂ) :=
          Complex.ofRealCLM.integral_comp_comm hint_f0_1
        have h_eq : ∫ s in Set.Ici (0 : ℝ),
            expMatrix (resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ)) (α : ℂ) (-s)
              ⟨0, hk0'⟩ ⟨0, hk0'⟩ ∂B.offspringPointProcess [] 0 0 ω =
            ((∫ s, f₀ s ∂(N₁ ω) : ℝ) : ℂ) := by
          change ∫ s,
              expMatrix (resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ)) (α : ℂ) (-s)
                ⟨0, hk0'⟩ ⟨0, hk0'⟩
              ∂((ex32Process.offspringPointProcess [] 0 0 ω).restrict (Set.Ici 0)) = _
          rw [hrestr, integral_congr_ae hfn, hcoe]
        rw [h_eq, mul_comm]
      have hZ_nil_1 : (B.reprodZ (α : ℂ) A [] ω) (⟨0, hk0'⟩, (0 : Fin 2)) 1 =
          (α : ℂ) * ((∫ s, f₁ s ∂(N₁ ω) : ℝ) : ℂ) + (α : ℂ) := by
        rw [B.reprodZ_def, Matrix.mul_apply, Fintype.sum_prod_type, huniv,
          Finset.sum_pair h01_ne, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [B.nodeExpIntegral_apply, stackPoleMatrices_apply, zero_sub]
        rw [hA1, hA2]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, mul_zero, add_zero]
        have hrestr00 : (ex32Process.offspringPointProcess [] 0 0 ω).restrict (Set.Ici (0 : ℝ)) =
            N₁ ω := by
          rw [ex32_offspringPointProcess_zero_zero]
          refine Measure.restrict_eq_self_of_ae_mem ?_
          simp only [ae_iff, Set.mem_Ici, not_le]
          rw [← ex32_offspringPointProcess_zero_zero]
          exact B.offspringPointProcess_Iio_zero [] 0 0 ω
        have h01_int : (∫ s in Set.Ici (0 : ℝ),
            expMatrix (resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ)) (α : ℂ) (-s)
              ⟨0, hk0'⟩ ⟨0, hk0'⟩ ∂B.offspringPointProcess [] 0 1 ω) = 1 := by
          change ∫ s in Set.Ici (0 : ℝ), _ ∂ex32Process.offspringPointProcess [] 0 1 ω = 1
          rw [ex32_offspringPointProcess_zero_one, setIntegral_dirac _ 0 (Set.Ici 0)]
          simp
        have hf0_coe : Integrable (fun s : ℝ ↦ (f₀ s : ℂ)) (N₁ ω) :=
          Complex.ofRealCLM.integrable_comp hint_f0_1
        have hterm0 : (∫ s in Set.Ici (0 : ℝ),
              expMatrix (resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ)) (α : ℂ) (-s)
                ⟨0, hk0'⟩ ⟨0, hk0'⟩ ∂B.offspringPointProcess [] 0 0 ω) * (2 * (α : ℂ)) +
            (∫ s in Set.Ici (0 : ℝ),
              expMatrix (resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ)) (α : ℂ) (-s)
                ⟨0, hk0'⟩ ⟨1, hk1'⟩ ∂B.offspringPointProcess [] 0 0 ω) * ((α : ℂ) ^ 2) =
            (α : ℂ) * ((∫ s, f₁ s ∂(N₁ ω) : ℝ) : ℂ) := by
          have hfn0 : (fun s : ℝ ↦
              expMatrix (resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ)) (α : ℂ) (-s)
                ⟨0, hk0'⟩ ⟨0, hk0'⟩) =ᵐ[N₁ ω] fun s : ℝ ↦ (f₀ s : ℂ) := by
            filter_upwards [show ∀ᵐ s ∂(N₁ ω), 0 ≤ s by
              simp only [ae_iff, not_le]
              dsimp [N₁]
              rw [← ex32_offspringPointProcess_zero_zero]
              exact B.offspringPointProcess_Iio_zero [] 0 0 ω] with s hs
            rw [expMatrix_apply_of_le _ _ le_rfl]
            simp [f₀, hs, Complex.ofReal_exp]
          have hfn1 : (fun s : ℝ ↦
              expMatrix (resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ)) (α : ℂ) (-s)
                ⟨0, hk0'⟩ ⟨1, hk1'⟩) =ᵐ[N₁ ω] fun s : ℝ ↦ (-s : ℂ) * (f₀ s : ℂ) := by
            filter_upwards [show ∀ᵐ s ∂(N₁ ω), 0 ≤ s by
              simp only [ae_iff, not_le]
              dsimp [N₁]
              rw [← ex32_offspringPointProcess_zero_zero]
              exact B.offspringPointProcess_Iio_zero [] 0 0 ω] with s hs
            rw [expMatrix_apply_of_le _ _ (by simp)]
            simp [f₀, hs, Complex.ofReal_exp]
            ring
          have hlin_int : Integrable (fun s : ℝ ↦ (-s : ℂ) * (f₀ s : ℂ)) (N₁ ω) := by
            have hreal_int : Integrable (fun s : ℝ ↦ -s * f₀ s) (N₁ ω) := by
              have hle : (fun s : ℝ ↦ |(-s * f₀ s)|) = fun s ↦ |(2 * f₀ s - f₁ s) / α| :=
                funext fun s ↦ by
                  by_cases hs : 0 ≤ s
                  · simp only [f₀, f₁, hs, ↓reduceIte]
                    have hsub_eq : 2 * Real.exp (-α * s) - (2 - α * s) * Real.exp (-α * s) =
                        α * (s * Real.exp (-α * s)) := by ring
                    rw [hsub_eq, mul_div_cancel_left₀ _ hα.ne', neg_mul, abs_neg]
                  · simp [f₀, f₁, hs]
              have hint_sub : Integrable (fun s : ℝ ↦ (2 * f₀ s - f₁ s) / α) (N₁ ω) :=
                ((hint_f0_1.const_mul 2).sub hint_f1_1).div_const α
              refine hint_sub.mono ?_ (ae_of_all _ fun s ↦ by
                have h := congrFun hle s
                simp only [Real.norm_eq_abs] at h ⊢
                rw [h])
              exact (measurable_id.neg.mul hf₀_meas).aestronglyMeasurable
            exact (Complex.ofRealCLM.integrable_comp hreal_int).congr
              (ae_of_all _ fun s ↦ by simp)
          have h1' : (∫ s in Set.Ici (0 : ℝ),
              expMatrix (resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ)) (α : ℂ) (-s)
                ⟨0, hk0'⟩ ⟨0, hk0'⟩ ∂B.offspringPointProcess [] 0 0 ω) =
              ∫ s, (f₀ s : ℂ) ∂(N₁ ω) := by
            change ∫ s, _ ∂((ex32Process.offspringPointProcess [] 0 0 ω).restrict (Set.Ici 0)) = _
            rw [hrestr00]
            exact integral_congr_ae hfn0
          have h2' : (∫ s in Set.Ici (0 : ℝ),
              expMatrix (resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ)) (α : ℂ) (-s)
                ⟨0, hk0'⟩ ⟨1, hk1'⟩ ∂B.offspringPointProcess [] 0 0 ω) =
              ∫ s, (-s : ℂ) * (f₀ s : ℂ) ∂(N₁ ω) := by
            change ∫ s, _ ∂((ex32Process.offspringPointProcess [] 0 0 ω).restrict (Set.Ici 0)) = _
            rw [hrestr00]
            exact integral_congr_ae hfn1
          rw [h1', h2', ← integral_mul_const (2 * (α : ℂ)) _,
            ← integral_mul_const ((α : ℂ) ^ 2) _,
            ← integral_add (hf0_coe.mul_const _) (hlin_int.mul_const _)]
          have hcomb : (fun s : ℝ ↦ (f₀ s : ℂ) * (2 * (α : ℂ)) +
              (-s : ℂ) * (f₀ s : ℂ) * (α : ℂ) ^ 2) =
              fun s : ℝ ↦ (α : ℂ) * (f₁ s : ℂ) := funext fun s ↦ by
            by_cases hs : 0 ≤ s
            · simp only [f₀, f₁, hs, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_sub,
                Complex.ofReal_ofNat]
              ring
            · simp [f₀, f₁, hs]
          have hcoe1 : ∫ a, (f₁ a : ℂ) ∂(N₁ ω) = ((∫ s, f₁ s ∂(N₁ ω) : ℝ) : ℂ) :=
            Complex.ofRealCLM.integral_comp_comm hint_f1_1
          rw [hcomb, integral_const_mul, hcoe1]
        have h_reassoc :
            (∫ s in Set.Ici (0 : ℝ),
                expMatrix (resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ)) (α : ℂ) (-s)
                  ⟨0, hk0'⟩ ⟨0, hk0'⟩ ∂B.offspringPointProcess [] 0 0 ω) * (2 * (α : ℂ)) +
              (∫ s in Set.Ici (0 : ℝ),
                expMatrix (resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ)) (α : ℂ) (-s)
                  ⟨0, hk0'⟩ ⟨0, hk0'⟩ ∂B.offspringPointProcess [] 0 1 ω) * (α : ℂ) +
              (∫ s in Set.Ici (0 : ℝ),
                expMatrix (resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ)) (α : ℂ) (-s)
                  ⟨0, hk0'⟩ ⟨1, hk1'⟩ ∂B.offspringPointProcess [] 0 0 ω) * (α : ℂ) ^ 2 =
            ((∫ s in Set.Ici (0 : ℝ),
                expMatrix (resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ)) (α : ℂ) (-s)
                  ⟨0, hk0'⟩ ⟨0, hk0'⟩ ∂B.offspringPointProcess [] 0 0 ω) * (2 * (α : ℂ)) +
              (∫ s in Set.Ici (0 : ℝ),
                expMatrix (resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ)) (α : ℂ) (-s)
                  ⟨0, hk0'⟩ ⟨1, hk1'⟩ ∂B.offspringPointProcess [] 0 0 ω) * (α : ℂ) ^ 2) +
              (∫ s in Set.Ici (0 : ℝ),
                expMatrix (resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ)) (α : ℂ) (-s)
                  ⟨0, hk0'⟩ ⟨0, hk0'⟩ ∂B.offspringPointProcess [] 0 1 ω) * (α : ℂ) := by ring
        rw [h_reassoc, hterm0, h01_int, one_mul]
      have hZ_0_0 : (B.reprodZ (α : ℂ) A [0] ω) (⟨0, hk0'⟩, (1 : Fin 2)) 0 = 0 := by
        rw [B.reprodZ_def, Matrix.mul_apply, Fintype.sum_prod_type, huniv,
          Finset.sum_pair h01_ne, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [B.nodeExpIntegral_apply, stackPoleMatrices_apply, zero_sub]
        rw [hA1, hA2]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, mul_zero, add_zero]
        change (∫ s in Set.Ici (0 : ℝ), _ ∂ex32Process.offspringPointProcess [0] 1 0 ω) *
          (α : ℂ) = 0
        simp [ex32_offspringPointProcess_one_zero]
      have hZ_0_1 : (B.reprodZ (α : ℂ) A [0] ω) (⟨0, hk0'⟩, (1 : Fin 2)) 1 =
          (α : ℂ) * ((∫ s, f₀ s ∂(N₂ ω) : ℝ) : ℂ) := by
        rw [B.reprodZ_def, Matrix.mul_apply, Fintype.sum_prod_type, huniv,
          Finset.sum_pair h01_ne, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [B.nodeExpIntegral_apply, stackPoleMatrices_apply, zero_sub]
        rw [hA1, hA2]
        have h0_meas : (∫ s in Set.Ici (0 : ℝ),
            expMatrix (resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ)) (α : ℂ) (-s)
              ⟨0, hk0'⟩ ⟨0, hk0'⟩ ∂B.offspringPointProcess [0] 1 0 ω) = 0 := by
          change ∫ s in Set.Ici (0 : ℝ), _ ∂ex32Process.offspringPointProcess [0] 1 0 ω = 0
          rw [ex32_offspringPointProcess_one_zero, Measure.restrict_zero, integral_zero_measure]
        have h1_meas : (∫ s in Set.Ici (0 : ℝ),
            expMatrix (resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ)) (α : ℂ) (-s)
              ⟨0, hk0'⟩ ⟨1, hk1'⟩ ∂B.offspringPointProcess [0] 1 0 ω) = 0 := by
          change ∫ s in Set.Ici (0 : ℝ), _ ∂ex32Process.offspringPointProcess [0] 1 0 ω = 0
          rw [ex32_offspringPointProcess_one_zero, Measure.restrict_zero, integral_zero_measure]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, h0_meas, h1_meas, zero_mul, mul_zero, zero_add, add_zero]
        have hrestr11 : (ex32Process.offspringPointProcess [0] 1 1 ω).restrict (Set.Ici (0 : ℝ)) =
            N₂ ω := by
          rw [ex32_offspringPointProcess_one_one]
          refine Measure.restrict_eq_self_of_ae_mem ?_
          simp only [ae_iff, Set.mem_Ici, not_le]
          rw [← ex32_offspringPointProcess_one_one]
          exact B.offspringPointProcess_Iio_zero [0] 1 1 ω
        have hfn : (fun s : ℝ ↦
            expMatrix (resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ)) (α : ℂ) (-s)
              ⟨0, hk0'⟩ ⟨0, hk0'⟩) =ᵐ[N₂ ω] fun s : ℝ ↦ (f₀ s : ℂ) := by
          filter_upwards [show ∀ᵐ s ∂(N₂ ω), 0 ≤ s by
            simp only [ae_iff, not_le]
            dsimp [N₂]
            rw [← ex32_offspringPointProcess_one_one]
            exact B.offspringPointProcess_Iio_zero [0] 1 1 ω] with s hs
          rw [expMatrix_apply_of_le _ _ le_rfl]
          simp [f₀, hs, Complex.ofReal_exp]
        have hcoe2 : ∫ a, (f₀ a : ℂ) ∂(N₂ ω) = ((∫ s, f₀ s ∂(N₂ ω) : ℝ) : ℂ) :=
          Complex.ofRealCLM.integral_comp_comm hint_f0_2
        change (∫ s,
            expMatrix (resolventPoleOrder (B.laplaceMatrix P₁) (α : ℂ)) (α : ℂ) (-s)
              ⟨0, hk0'⟩ ⟨0, hk0'⟩
            ∂((ex32Process.offspringPointProcess [0] 1 1 ω).restrict (Set.Ici 0))) * (α : ℂ) = _
        rw [hrestr11, integral_congr_ae hfn, hcoe2, mul_comm]
      refine ⟨?_, ?_⟩
      · have hent : B.nermanMartingale (α : ℂ) A 0 ω ⟨0, hk0'⟩ 0 =
            (B.reprodZ (α : ℂ) A [] ω) (⟨0, hk0'⟩, (0 : Fin 2)) 0 +
            (B.reprodZ (α : ℂ) A [0] ω) (⟨0, hk0'⟩, (1 : Fin 2)) 0 -
            A ⟨0, hk0'⟩ 1 0 := by
          rw [hinnov_eq]
          simp only [Matrix.sub_apply, Matrix.add_apply, kroneckerRow_one_mul_apply,
            stackPoleMatrices_apply]
        change (B.nermanMartingale (α : ℂ) A 0 ω ⟨0, hk0'⟩ 0 / (α : ℂ)).re = _
        rw [hent, hA1, hZ_nil_0, hZ_0_0]
        simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Matrix.cons_val_zero, add_zero, sub_zero]
        rw [mul_div_cancel_left₀ _ hα_c]
        simp
      · have hent : B.nermanMartingale (α : ℂ) A 0 ω ⟨0, hk0'⟩ 1 =
            (B.reprodZ (α : ℂ) A [] ω) (⟨0, hk0'⟩, (0 : Fin 2)) 1 +
            (B.reprodZ (α : ℂ) A [0] ω) (⟨0, hk0'⟩, (1 : Fin 2)) 1 -
            A ⟨0, hk0'⟩ 1 1 := by
          rw [hinnov_eq]
          simp only [Matrix.sub_apply, Matrix.add_apply, kroneckerRow_one_mul_apply,
            stackPoleMatrices_apply]
        change (B.nermanMartingale (α : ℂ) A 0 ω ⟨0, hk0'⟩ 1 / (α : ℂ)).re = _
        rw [hent, hA1, hZ_nil_1, hZ_0_1]
        simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hrhs : (α : ℂ) * ((∫ s, f₁ s ∂(N₁ ω) : ℝ) : ℂ) + (α : ℂ) +
            (α : ℂ) * ((∫ s, f₀ s ∂(N₂ ω) : ℝ) : ℂ) - (α : ℂ) =
            (α : ℂ) * (((∫ s, f₁ s ∂(N₁ ω)) + ∫ s, f₀ s ∂(N₂ ω) : ℝ) : ℂ) := by
          push_cast; ring
        rw [hrhs, mul_div_cancel_left₀ _ hα_c]
        simp
    refine ⟨?_, ?_⟩
    · filter_upwards [hae_fin] with ω hω
      exact (hae0 ω hω.1 hω.2.1 hω.2.2.1 hω.2.2.2.1 hω.2.2.2.2.1 hω.2.2.2.2.2.1
        hω.2.2.2.2.2.2).1
    · filter_upwards [hae_fin] with ω hω
      exact (hae0 ω hω.1 hω.2.1 hω.2.2.1 hω.2.2.2.1 hω.2.2.2.2.1 hω.2.2.2.2.2.1
        hω.2.2.2.2.2.2).2
  have hvar_N1_f0 : Var[fun ω ↦ ∫ s, f₀ s ∂(N₁ ω); P₁] = 1 / 2 := by
    rw [hPRM₁.variance_integral hf₀_meas hfi₀ hfi₀_sq]
    dsimp [Λ]
    rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
    have hfun : (fun s : ℝ ↦ f₀ s ^ 2) =ᵐ[volume.restrict (Set.Ici (0 : ℝ))]
        fun s : ℝ ↦ Real.exp (-(2 * α) * s) :=
      ae_restrict_of_forall_mem measurableSet_Ici fun s hs ↦ by
        simp only [f₀, Set.mem_Ici.mp hs, ↓reduceIte]
        rw [sq, ← Real.exp_add]
        congr 1; ring
    rw [integral_congr_ae hfun]
    change α * ∫ s in Set.Ici (0 : ℝ), Real.exp (-(2 * α) * s) ∂volume = 1 / 2
    rw [integral_exp_neg_mul_Ici_real (by positivity : 0 < 2 * α)]
    field_simp [hα.ne']
  have hvar_N2_f0 : Var[fun ω ↦ ∫ s, f₀ s ∂(N₂ ω); P₁] = 1 / 2 := by
    rw [hPRM₂.variance_integral hf₀_meas hfi₀ hfi₀_sq]
    dsimp [Λ]
    rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
    have hfun : (fun s : ℝ ↦ f₀ s ^ 2) =ᵐ[volume.restrict (Set.Ici (0 : ℝ))]
        fun s : ℝ ↦ Real.exp (-(2 * α) * s) :=
      ae_restrict_of_forall_mem measurableSet_Ici fun s hs ↦ by
        simp only [f₀, Set.mem_Ici.mp hs, ↓reduceIte]
        rw [sq, ← Real.exp_add]
        congr 1; ring
    rw [integral_congr_ae hfun]
    change α * ∫ s in Set.Ici (0 : ℝ), Real.exp (-(2 * α) * s) ∂volume = 1 / 2
    rw [integral_exp_neg_mul_Ici_real (by positivity : 0 < 2 * α)]
    field_simp [hα.ne']
  have hind_nodes : (fun ω ↦ ∫ s, f₁ s ∂(N₁ ω)) ⟂ᵢ[P₁] (fun ω ↦ ∫ s, f₀ s ∂(N₂ ω)) := by
    have hi_pi : iIndepFun (fun (u : List ℕ) (ξ : List ℕ → Ex32Node) ↦ ξ u)
        (Measure.infinitePi fun _ : List ℕ ↦ ex32NodeLaw r) :=
      ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id
    have hind_pi : (fun ξ : List ℕ → Ex32Node ↦ ξ []) ⟂ᵢ[Measure.infinitePi fun _ : List ℕ ↦
        ex32NodeLaw r] (fun ξ : List ℕ → Ex32Node ↦ ξ [0]) :=
      hi_pi.indepFun (by simp : ([] : List ℕ) ≠ [0])
    have hind_tree : (fun ω : TreeOmega 2 Ex32Node ↦ ω.2 []) ⟂ᵢ[P₁]
        (fun ω : TreeOmega 2 Ex32Node ↦ ω.2 [0]) := by
      have hmp : MeasurePreserving (Prod.snd : TreeOmega 2 Ex32Node → (List ℕ → Ex32Node)) P₁
          (Measure.infinitePi fun _ : List ℕ ↦ ex32NodeLaw r) := by
        dsimp [P₁]
        rw [ex32Measure_eq, treeMeasure_def]
        exact MeasureTheory.measurePreserving_snd
      have h := hind_pi.comp measurable_id measurable_id
      rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
      intro s t hs ht
      change P₁ (Prod.snd ⁻¹' (((fun ξ ↦ ξ []) ⁻¹' s) ∩ ((fun ξ ↦ ξ [0]) ⁻¹' t))) =
          P₁ (Prod.snd ⁻¹' ((fun ξ ↦ ξ []) ⁻¹' s)) *
            P₁ (Prod.snd ⁻¹' ((fun ξ ↦ ξ [0]) ⁻¹' t))
      rw [hmp.measure_preimage (((measurable_pi_apply [] hs).inter
          (measurable_pi_apply [0] ht))).nullMeasurableSet,
        hmp.measure_preimage (measurable_pi_apply [] hs).nullMeasurableSet,
        hmp.measure_preimage (measurable_pi_apply [0] ht).nullMeasurableSet]
      exact h s t hs ht
    let g₁ : Ex32Node → ℝ := fun x ↦ signedEval f₁ (pppCountMeasure x.1)
    let g₂ : Ex32Node → ℝ := fun x ↦ signedEval f₀ (pppCountMeasure x.2)
    have hg₁ : Measurable g₁ :=
      (measurable_signedEval hf₁_meas).comp (measurable_pppCountMeasure.comp measurable_fst)
    have hg₂ : Measurable g₂ :=
      (measurable_signedEval hf₀_meas).comp (measurable_pppCountMeasure.comp measurable_snd)
    have hind_eval := hind_tree.comp hg₁ hg₂
    have hae1 : (fun ω ↦ g₁ (ω.2 [])) =ᵐ[P₁] fun ω ↦ ∫ s, f₁ s ∂(N₁ ω) := by
      filter_upwards [hPRM₁.ae_integrable hf₁_meas hfi₁] with ω hω
      exact (integral_eq_signedEval hf₁_meas hω).symm
    have hae2 : (fun ω ↦ g₂ (ω.2 [0])) =ᵐ[P₁] fun ω ↦ ∫ s, f₀ s ∂(N₂ ω) := by
      filter_upwards [hPRM₂.ae_integrable hf₀_meas hfi₀] with ω hω
      exact (integral_eq_signedEval hf₀_meas hω).symm
    exact hind_eval.congr hae1 hae2
  have hvar1_pos : 0 < Var[fun ω ↦ (M₁_inf ω).re; P₁] := by
    have h12 : (1 / 2 : ℝ) ≤ Var[fun ω ↦ (M₁_inf ω).re; P₁] := by
      calc (1 / 2 : ℝ)
          = Var[fun ω ↦ ∫ s, f₀ s ∂(N₁ ω); P₁] := hvar_N1_f0.symm
        _ = Var[fun ω ↦ (B.nermanMartingale (α : ℂ) A 0 ω ⟨0, hk0⟩ 0 / (α : ℂ)).re; P₁] :=
            variance_congr hM₀_ae.1.symm
        _ ≤ Var[fun ω ↦ (M₁_inf ω).re; P₁] := hvar_ge 0
    linarith
  have hvar2_pos : 0 < Var[fun ω ↦ (M₂_inf ω).re; P₁] := by
    have hadd := hind_nodes.variance_fun_add
      (hPRM₁.memLp_two_integral hf₁_meas hfi₁ hfi₁_sq)
      (hPRM₂.memLp_two_integral hf₀_meas hfi₀ hfi₀_sq)
    have h12 : (1 / 2 : ℝ) ≤ Var[fun ω ↦ (M₂_inf ω).re; P₁] := by
      calc (1 / 2 : ℝ)
          ≤ Var[fun ω ↦ ∫ s, f₁ s ∂(N₁ ω); P₁] + Var[fun ω ↦ ∫ s, f₀ s ∂(N₂ ω); P₁] := by
            rw [hvar_N2_f0]
            linarith [variance_nonneg (fun ω ↦ ∫ s, f₁ s ∂(N₁ ω)) P₁]
        _ = Var[fun ω ↦ (∫ s, f₁ s ∂(N₁ ω)) + ∫ s, f₀ s ∂(N₂ ω); P₁] := hadd.symm
        _ = Var[fun ω ↦ (B.nermanMartingale (α : ℂ) A 0 ω ⟨0, hk0⟩ 1 / (α : ℂ)).re; P₁] :=
            variance_congr hM₀_ae.2.symm
        _ ≤ Var[fun ω ↦ (M₂_inf ω).re; P₁] := hvar_ge 1
    linarith
  have hP1_lt : P₁ {ω | M₁_inf ω = 0} < 1 :=
    (measure_mono (show {ω | M₁_inf ω = 0} ⊆ {ω | (M₁_inf ω).re = 0} from fun ω h ↦ by
      simp only [Set.mem_ofPred_eq] at h ⊢; rw [h, Complex.zero_re])).trans_lt
      (TauCeti.measure_setOf_eq_zero_lt_one_of_variance_ne_zero hvar1_pos.ne')
  have hP2_lt : P₁ {ω | M₂_inf ω = 0} < 1 :=
    (measure_mono (show {ω | M₂_inf ω = 0} ⊆ {ω | (M₂_inf ω).re = 0} from fun ω h ↦ by
      simp only [Set.mem_ofPred_eq] at h ⊢; rw [h, Complex.zero_re])).trans_lt
      (TauCeti.measure_setOf_eq_zero_lt_one_of_variance_ne_zero hvar2_pos.ne')
  refine ⟨M₁_inf, M₂_inf, hM_mem 0, hM_mem 1, hM_cl 0, hM_cl 1, hM_as 0, hM_as 1,
    hM_L2 0, hM_L2 1, ?_, ?_, hvar1_pos, hvar2_pos, hP1_lt, hP2_lt⟩
  · exact hint_M 0
  · exact hint_M 1

end Papers.arxiv_2507_21887
