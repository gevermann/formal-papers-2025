module

/-
Source paper attribution (adapted work):
  Title: Neural Operators for Adaptive Control of Traffic Flow Models
  Authors: Kaijing Lyu, Junmin Wang, Yihuai Zhang, Huan Yu
  Copyright (c) 2025 Kaijing Lyu, Junmin Wang, Yihuai Zhang, Huan Yu
  Source: https://arxiv.org/abs/2505.07353 (arXiv:2505.07353v1; DOI: 10.1016/j.ifacol.2025.08.059)
  License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
    https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties.
  Changes: Formalized in Lean 4 as an AI-authored adapted work; no author endorsement implied.
-/

public import Papers.arxiv_2505_07353.KernelPDE

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Time Derivatives of Backstepping Kernels and Lemma 1

Establishes time differentiability `(K^u_t, K^v_t)` of the adaptive backstepping kernels,
the Schur `L¹ → L²` operator-norm bounds, and Lemma 1 of `arXiv:2505.07353v1`
(`IFAC_TrafficFlow.tex`, Section 3).
-/

namespace Papers.arxiv_2505_07353

public section

noncomputable section

open Set MeasureTheory Filter Topology intervalIntegral

/-! ### 4. Time Derivative `(K^u_t, K^v_t)` and Lemma 1 -/

section TimeDerivativeAndLemma1

/-- Forcing term of the 1D Volterra equation for `g_t(x, t) = K^u_t(x, 0, t)`. -/
def kernelVolterraFt (lam mu r : ℝ) (cHat cHat_t : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  -(cHat_t (lam * x / (lam + mu)) t) / (lam + mu) +
    (lam * r / (mu * (lam + mu))) * ∫ sigma in (0 : ℝ)..x,
      cHat_t (lam * (x - sigma) / (lam + mu)) t * kernelTrace lam mu r (fun s ↦ cHat s t) sigma

theorem kernelVolterraFt_def (lam mu r : ℝ) (cHat cHat_t : ℝ → ℝ → ℝ) :
    kernelVolterraFt lam mu r cHat cHat_t = fun t x ↦
      -(cHat_t (lam * x / (lam + mu)) t) / (lam + mu) + (lam * r / (mu * (lam + mu))) *
        ∫ sigma in (0 : ℝ)..x, cHat_t (lam * (x - sigma) / (lam + mu)) t *
          kernelTrace lam mu r (fun s ↦ cHat s t) sigma := by rfl

@[simp]
theorem kernelVolterraFt_apply (lam mu r : ℝ) (cHat cHat_t : ℝ → ℝ → ℝ) (t x : ℝ) :
    kernelVolterraFt lam mu r cHat cHat_t t x =
      -(cHat_t (lam * x / (lam + mu)) t) / (lam + mu) + (lam * r / (mu * (lam + mu))) *
        ∫ sigma in (0 : ℝ)..x, cHat_t (lam * (x - sigma) / (lam + mu)) t *
          kernelTrace lam mu r (fun s ↦ cHat s t) sigma := by rfl

/-- Time derivative of the boundary trace `g_t(x, t) = K^u_t(x, 0, t)`. -/
def kernelTrace_t (lam mu r : ℝ) (cHat cHat_t : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  MeasureTheory.volterraNeumannSolution (kernelVolterraK lam mu r (fun s ↦ cHat s t)) 0
    (kernelVolterraFt lam mu r cHat cHat_t t) x

theorem kernelTrace_t_def (lam mu r : ℝ) (cHat cHat_t : ℝ → ℝ → ℝ) :
    kernelTrace_t lam mu r cHat cHat_t = fun x t ↦
      MeasureTheory.volterraNeumannSolution (kernelVolterraK lam mu r (fun s ↦ cHat s t)) 0
        (kernelVolterraFt lam mu r cHat cHat_t t) x := by rfl

/-- Time derivative `K^v_t(x, ξ, t)` of the backstepping kernel `K^v`. -/
def kernelKv_t (lam mu r : ℝ) (cHat cHat_t : ℝ → ℝ → ℝ) (p : ℝ × ℝ) (t : ℝ) : ℝ :=
  (lam * r / mu) * kernelTrace_t lam mu r cHat cHat_t (p.1 - p.2) t

theorem kernelKv_t_def (lam mu r : ℝ) (cHat cHat_t : ℝ → ℝ → ℝ) : kernelKv_t lam mu r cHat cHat_t =
    fun p t ↦ (lam * r / mu) * kernelTrace_t lam mu r cHat cHat_t (p.1 - p.2) t := by rfl

@[simp]
theorem kernelKv_t_apply (lam mu r : ℝ) (cHat cHat_t : ℝ → ℝ → ℝ) (p : ℝ × ℝ) (t : ℝ) :
    kernelKv_t lam mu r cHat cHat_t p t =
      (lam * r / mu) * kernelTrace_t lam mu r cHat cHat_t (p.1 - p.2) t := by rfl

/-- Time derivative `K^u_t(x, ξ, t)` of the backstepping kernel `K^u`. -/
def kernelKu_t (lam mu r : ℝ) (cHat cHat_t : ℝ → ℝ → ℝ) (p : ℝ × ℝ) (t : ℝ) : ℝ :=
  -(cHat_t ((lam * p.1 + mu * p.2) / (lam + mu)) t) / (lam + mu) +
    (lam * r / (mu * (lam + mu))) * ∫ sigma in (0 : ℝ)..(p.1 - p.2),
      (cHat_t ((lam * p.1 + mu * p.2 - lam * sigma) / (lam + mu)) t *
          kernelTrace lam mu r (fun s ↦ cHat s t) sigma +
        cHat ((lam * p.1 + mu * p.2 - lam * sigma) / (lam + mu)) t *
          kernelTrace_t lam mu r cHat cHat_t sigma t)

theorem kernelKu_t_def (lam mu r : ℝ) (cHat cHat_t : ℝ → ℝ → ℝ) :
    kernelKu_t lam mu r cHat cHat_t = fun p t ↦
      -(cHat_t ((lam * p.1 + mu * p.2) / (lam + mu)) t) / (lam + mu) +
        (lam * r / (mu * (lam + mu))) * ∫ sigma in (0 : ℝ)..(p.1 - p.2),
          (cHat_t ((lam * p.1 + mu * p.2 - lam * sigma) / (lam + mu)) t *
              kernelTrace lam mu r (fun s ↦ cHat s t) sigma +
            cHat ((lam * p.1 + mu * p.2 - lam * sigma) / (lam + mu)) t *
              kernelTrace_t lam mu r cHat cHat_t sigma t) := by rfl

@[simp]
theorem kernelKu_t_apply (lam mu r : ℝ) (cHat cHat_t : ℝ → ℝ → ℝ) (p : ℝ × ℝ) (t : ℝ) :
    kernelKu_t lam mu r cHat cHat_t p t =
      -(cHat_t ((lam * p.1 + mu * p.2) / (lam + mu)) t) / (lam + mu) +
        (lam * r / (mu * (lam + mu))) * ∫ sigma in (0 : ℝ)..(p.1 - p.2),
          (cHat_t ((lam * p.1 + mu * p.2 - lam * sigma) / (lam + mu)) t *
              kernelTrace lam mu r (fun s ↦ cHat s t) sigma +
            cHat ((lam * p.1 + mu * p.2 - lam * sigma) / (lam + mu)) t *
              kernelTrace_t lam mu r cHat cHat_t sigma t) := by rfl

private lemma uniform_sup_tendsto_of_continuousOn_strip {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) spaceTimeStrip) {t₀ : ℝ} (ht₀ : t₀ ∈ Ici (0 : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Ici (0 : ℝ), |t - t₀| < δ → ∀ s ∈ Icc (0 : ℝ) 1, |f s t - f s t₀| ≤ ε := by
  have hsub : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (t₀ + 1) ⊆ spaceTimeStrip :=
    Set.prod_mono Subset.rfl Icc_subset_Ici_self
  obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous (hf.mono hsub)) ε hε
  refine ⟨min δ₁ 1, lt_min hδ₁ one_pos, fun t ht hdt s hs ↦ ?_⟩
  have ht_le : t ≤ t₀ + 1 := by linarith [abs_lt.mp (hdt.trans_le (min_le_right _ _))]
  have hdist : dist (s, t) (s, t₀) < δ₁ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact (Real.dist_eq t t₀ ▸ hdt).trans_le (min_le_left _ _)
  exact (Real.dist_eq (f s t) (f s t₀) ▸ huc (s, t) ⟨hs, ht, ht_le⟩ (s, t₀)
    ⟨hs, ht₀, by linarith⟩ hdist).le

private lemma continuousOn_strip_of_Icc {α : Type*} [TopologicalSpace α] {S : Set α}
    {f : α × ℝ → ℝ} (hf : ∀ T ≥ 0, ContinuousOn f (S ×ˢ Icc 0 T)) :
    ContinuousOn f (S ×ˢ Ici 0) := fun p hp ↦
  have hp0 : (0 : ℝ) ≤ p.2 := hp.2
  (hf (p.2 + 1) (by linarith) p ⟨hp.1, hp0, by linarith⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨univ ×ˢ Iio (p.2 + 1), isOpen_univ.prod isOpen_Iio,
      ⟨trivial, lt_add_one p.2⟩, fun _ hq ↦ ⟨hq.2.1, hq.2.2, hq.1.2.le⟩⟩)

private lemma strip_clamp_cont {T : ℝ} (hT : 0 ≤ T) {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F spaceTimeStrip) :
    Continuous fun q : ℝ × ℝ ↦ F (clampUnit q.1, clampIcc 0 T q.2) :=
  (hF.mono (Set.prod_mono Subset.rfl Icc_subset_Ici_self)).comp_continuous
    ((continuous_clampUnit.comp continuous_fst).prodMk ((continuous_clampIcc 0 T).comp
      continuous_snd)) fun q ↦ ⟨clampUnit_mem q.1, clampIcc_mem hT q.2⟩

private lemma volterra_congr_unit {lam mu r : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {c₁ c₂ f₁ f₂ : ℝ → ℝ} (hc : EqOn c₁ c₂ (Icc 0 1)) (hf : EqOn f₁ f₂ (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    volterraNeumannSolution (kernelVolterraK lam mu r c₁) 0 f₁ x =
    volterraNeumannSolution (kernelVolterraK lam mu r c₂) 0 f₂ x := by
  have hit : ∀ n y, y ∈ Icc (0 : ℝ) 1 →
      iteratedVolterraOp (kernelVolterraK lam mu r c₁) 0 n f₁ y =
      iteratedVolterraOp (kernelVolterraK lam mu r c₂) 0 n f₂ y := by
    intro n; induction n with
    | zero => intro y hy; simp only [iteratedVolterraOp_zero]; exact hf hy
    | succ n ih =>
      intro y hy; simp only [iteratedVolterraOp_succ, volterraOp_apply]
      refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
      rw [uIcc_of_le hy.1] at hσ; simp only [kernelVolterraK_apply]
      rw [hc (volterra_arg_mem_unit hlam hmu hy hσ), ih σ ⟨hσ.1, hσ.2.trans hy.2⟩]
  simp only [volterraNeumannSolution_apply]; exact tsum_congr fun n ↦ hit n x hx

private lemma isVolterraSecondKindSolutionOn_strip {lam mu r : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {c f : ℝ → ℝ → ℝ} (hc : ContinuousOn (Function.uncurry c) spaceTimeStrip)
    (hf : ContinuousOn (Function.uncurry f) spaceTimeStrip) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    IsVolterraSecondKindSolutionOn (kernelVolterraK lam mu r ((fun s ↦ c s t) ∘ clampUnit)) 0 1
      ((fun s ↦ f s t) ∘ clampUnit)
      (fun x ↦ volterraNeumannSolution (kernelVolterraK lam mu r (fun s ↦ c s t)) 0
        (fun s ↦ f s t) x) := by
  have hc_t : ContinuousOn (fun s ↦ c s t) (Icc 0 1) :=
    hc.comp (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, ht⟩
  have hf_t : ContinuousOn (fun s ↦ f s t) (Icc 0 1) :=
    hf.comp (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, ht⟩
  have hs := isVolterraSecondKindSolutionOn_volterraNeumannSolution (a := 0) (b := 1) zero_le_one
    (continuous_kernelVolterraK_clamp lam mu r hc_t).continuousOn
    (hf_t.comp_continuous continuous_clampUnit clampUnit_mem).continuousOn
  have heq : EqOn (volterraNeumannSolution (kernelVolterraK lam mu r ((fun s ↦ c s t) ∘
      clampUnit)) 0 ((fun s ↦ f s t) ∘ clampUnit))
      (volterraNeumannSolution (kernelVolterraK lam mu r (fun s ↦ c s t)) 0 (fun s ↦ f s t))
      (Icc 0 1) := fun x hx ↦
    volterra_congr_unit (c₁ := (fun s ↦ c s t) ∘ clampUnit) (c₂ := fun s ↦ c s t)
      (f₁ := (fun s ↦ f s t) ∘ clampUnit) (f₂ := fun s ↦ f s t) hlam hmu
      (fun y hy ↦ by simp [clampUnit_of_mem hy]) (fun y hy ↦ by simp [clampUnit_of_mem hy]) hx
  refine ⟨hs.1.congr fun x hx ↦ (heq hx).symm, fun x hx ↦ ?_⟩
  dsimp only; rw [← heq hx, volterraOp_congr_Icc zero_le_one heq.symm hx]; exact hs.2 x hx

private lemma volterra_strip_continuousOn {lam mu r : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {c f : ℝ → ℝ → ℝ} (hc : ContinuousOn (Function.uncurry c) spaceTimeStrip)
    (hf : ContinuousOn (Function.uncurry f) spaceTimeStrip) :
    ContinuousOn (fun q : ℝ × ℝ ↦ MeasureTheory.volterraNeumannSolution
      (kernelVolterraK lam mu r (fun s ↦ c s q.2)) 0 (fun s ↦ f s q.2) q.1) spaceTimeStrip := by
  refine continuousOn_strip_of_Icc fun T hT ↦ ?_
  rw [Metric.continuousOn_iff]; intro ⟨x₀, t₀⟩ hx₀ ε hε
  have hsub : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T ⊆ spaceTimeStrip :=
    Set.prod_mono Subset.rfl Icc_subset_Ici_self
  obtain ⟨Bc₀, hBc₀⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hc.mono hsub)
  obtain ⟨Bf₀, hBf₀⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hf.mono hsub)
  set Bc := max Bc₀ 0; set Bf := max Bf₀ 0; have hlm := add_pos hlam hmu
  set K₀ := lam * |r| / (mu * (lam + mu)); set M := K₀ * max Bc 1; set U₂ := Bf * Real.exp M
  have hKM : ∀ t ∈ Icc (0 : ℝ) T, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      ‖kernelVolterraK lam mu r ((fun s ↦ c s t) ∘ clampUnit) a b‖ ≤ M := fun t ht _ _ _ _ ↦ by
    rw [kernelVolterraK_def]
    simp only [norm_smul, ContinuousLinearMap.norm_id, mul_one,
      Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hlam, abs_of_pos hmu, abs_of_pos hlm,
      Function.comp_apply]
    exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _ ▸ hBc₀ (_, t) ⟨clampUnit_mem _,
      ht⟩).trans ((le_max_left Bc₀ 0).trans (le_max_left Bc 1))) (by positivity)
  have hsol0 := isVolterraSecondKindSolutionOn_strip (r := r) hlam hmu hc hf
    (Icc_subset_Ici_self hx₀.2)
  have hU₂_bd : ∀ s ∈ Icc (0 : ℝ) 1,
      |volterraNeumannSolution (kernelVolterraK lam mu r (fun s ↦ c s t₀)) 0 (fun s ↦ f s t₀) s| ≤
      U₂ := fun s hs ↦ by
    have hbd := hsol0.norm_le_exp
      (continuous_kernelVolterraK_clamp lam mu r (hc.comp
        (continuousOn_id.prodMk continuousOn_const)
        fun _ h ↦ ⟨h, Icc_subset_Ici_self hx₀.2⟩)).continuousOn (hKM t₀ hx₀.2)
      ((hf.comp (continuousOn_id.prodMk continuousOn_const) fun _ h ↦
        ⟨h, Icc_subset_Ici_self hx₀.2⟩).comp_continuous continuous_clampUnit
        clampUnit_mem).continuousOn hs fun y _ ↦ by
          simpa [Function.comp_apply, Real.norm_eq_abs] using
            (Real.norm_eq_abs _ ▸ hBf₀ (clampUnit y, t₀) ⟨clampUnit_mem _, hx₀.2⟩).trans
              (le_max_left Bf₀ 0)
    rw [Real.norm_eq_abs, sub_zero] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_of_le_one_right (by positivity) hs.2)) (by positivity))
  have hCexp : 0 < Real.exp M := Real.exp_pos M
  obtain ⟨δ₁, hδ₁, hx_cont⟩ := Metric.continuousOn_iff.mp hsol0.1 x₀ hx₀.1 (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hc_unif⟩ := uniform_sup_tendsto_of_continuousOn_strip hc
    (Icc_subset_Ici_self hx₀.2) (ε := (ε / 4) / ((K₀ * U₂ + 1) * Real.exp M)) (by positivity)
  obtain ⟨δ₃, hδ₃, hf_unif⟩ := uniform_sup_tendsto_of_continuousOn_strip hf
    (Icc_subset_Ici_self hx₀.2) (ε := (ε / 4) / Real.exp M) (div_pos (by linarith) hCexp)
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun ⟨x, t⟩ ⟨hx1, htT⟩ hdist ↦ ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hdist
  have hdx : |x - x₀| < δ₁ := (lt_of_le_of_lt (le_max_left _ _) hdist).trans_le (min_le_left _ _)
  have hdt2 : |t - t₀| < δ₂ := (lt_of_le_of_lt (le_max_right _ _) hdist).trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hdt3 : |t - t₀| < δ₃ := (lt_of_le_of_lt (le_max_right _ _) hdist).trans_le
    ((min_le_right _ _).trans (min_le_right _ _))
  have hc_t : ContinuousOn (fun s ↦ c s t) (Icc 0 1) :=
    hc.comp (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, Icc_subset_Ici_self htT⟩
  have hc_0 : ContinuousOn (fun s ↦ c s t₀) (Icc 0 1) :=
    hc.comp (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, Icc_subset_Ici_self hx₀.2⟩
  have hf_t : ContinuousOn (fun s ↦ f s t) (Icc 0 1) :=
    hf.comp (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, Icc_subset_Ici_self htT⟩
  have hf_0 : ContinuousOn (fun s ↦ f s t₀) (Icc 0 1) :=
    hf.comp (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, Icc_subset_Ici_self hx₀.2⟩
  have hdiff := volterra_param_diff_bound (M := M)
    (δK := K₀ * ((ε / 4) / ((K₀ * U₂ + 1) * Real.exp M))) (δf := (ε / 4) / Real.exp M)
    (U₂ := U₂) (by positivity) (by positivity) (by positivity)
    (continuous_kernelVolterraK_clamp lam mu r hc_t).continuousOn
    (continuous_kernelVolterraK_clamp lam mu r hc_0).continuousOn (hKM t htT)
    (fun _ _ _ _ ↦ by
      rw [kernelVolterraK_def, kernelVolterraK_def]
      simp only [← sub_smul, norm_smul, ContinuousLinearMap.norm_id, mul_one,
        Real.norm_eq_abs, ← mul_sub, abs_mul, abs_div, abs_of_pos hlam,
        abs_of_pos (mul_pos hmu hlm), Function.comp_apply]
      exact mul_le_mul_of_nonneg_left (hc_unif t (Icc_subset_Ici_self htT) hdt2 _
        (clampUnit_mem _)) (by positivity))
    (hf_t.comp_continuous continuous_clampUnit clampUnit_mem).continuousOn
    (hf_0.comp_continuous continuous_clampUnit clampUnit_mem).continuousOn
    (fun s _ ↦ hf_unif t (Icc_subset_Ici_self htT) hdt3 _ (clampUnit_mem s))
    (isVolterraSecondKindSolutionOn_strip hlam hmu hc hf (Icc_subset_Ici_self htT))
    hsol0 hU₂_bd hx1
  have h1 : |_ - _| ≤ ε / 2 := hdiff.trans (by
    rw [add_mul, div_mul_cancel₀ _ hCexp.ne']
    have hp : 0 < K₀ * U₂ + 1 := by positivity
    have hle : K₀ * ((ε / 4) / ((K₀ * U₂ + 1) * Real.exp M)) * U₂ * Real.exp M ≤ ε / 4 := by
      calc _ = (K₀ * U₂ / (K₀ * U₂ + 1)) * (ε / 4) := by field_simp [hp.ne', hCexp.ne']
        _ ≤ 1 * (ε / 4) := by gcongr; exact (div_le_one hp).mpr (by linarith)
        _ = ε / 4 := one_mul _
    linarith)
  have h2 := hx_cont x hx1 (by simpa [Real.dist_eq] using hdx)
  rw [Real.dist_eq] at h2 ⊢; exact (abs_sub_le _ _ _).trans_lt (by linarith)

private lemma continuousOn_kernelTrace_strip {lam mu r : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {cHat : ℝ → ℝ → ℝ} (hc : ContinuousOn (Function.uncurry cHat) spaceTimeStrip) :
    ContinuousOn (fun q : ℝ × ℝ ↦ kernelTrace lam mu r (fun s ↦ cHat s q.2) q.1)
      spaceTimeStrip := by
  have hf : ContinuousOn (Function.uncurry fun x t ↦
      kernelVolterraF lam mu (fun s ↦ cHat s t) x) spaceTimeStrip := by
    have heq : (Function.uncurry fun x t ↦ kernelVolterraF lam mu (fun s ↦ cHat s t) x) =
        fun q : ℝ × ℝ ↦ -(cHat (lam * q.1 / (lam + mu)) q.2) / (lam + mu) := by
      ext ⟨x, t⟩; simp [kernelVolterraF_apply]
    rw [heq]
    refine ((hc.comp (((continuous_const.mul continuous_fst).div_const (lam + mu)).prodMk
      continuous_snd).continuousOn fun q (hq : q ∈ spaceTimeStrip) ↦ by
        dsimp only [Pi.mul_apply, Pi.div_apply, Function.comp_apply]
        exact ⟨⟨div_nonneg (mul_nonneg hlam.le hq.1.1) (add_pos hlam hmu).le,
          (div_le_one (add_pos hlam hmu)).mpr (by nlinarith [hq.1.2])⟩, hq.2⟩).neg).div_const _
  simpa only [kernelTrace_def] using
    volterra_strip_continuousOn (r := r)
      (f := fun x t ↦ kernelVolterraF lam mu (fun s ↦ cHat s t) x) hlam hmu hc hf

private lemma continuousOn_kernelVolterraFt_strip {lam mu r : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {cHat cHat_t : ℝ → ℝ → ℝ} (hc : ContinuousOn (Function.uncurry cHat) spaceTimeStrip)
    (hct : ContinuousOn (Function.uncurry cHat_t) spaceTimeStrip) :
    ContinuousOn (fun q : ℝ × ℝ ↦ kernelVolterraFt lam mu r cHat cHat_t q.2 q.1)
      spaceTimeStrip := by
  refine continuousOn_strip_of_Icc fun T hT ↦ ?_
  have hct_c := strip_clamp_cont hT hct
  have hg_c := strip_clamp_cont hT (continuousOn_kernelTrace_strip (r := r) hlam hmu hc)
  let Φ : (ℝ × ℝ) → ℝ → ℝ := fun q σ ↦
    cHat_t (clampUnit (lam * (q.1 - σ) / (lam + mu))) (clampIcc 0 T q.2) *
      kernelTrace lam mu r (fun s ↦ cHat s (clampIcc 0 T q.2)) (clampUnit σ)
  have hΦ : Continuous Φ.uncurry :=
    (hct_c.comp ((by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ ↦
      lam * (p.1.1 - p.2) / (lam + mu)).prodMk (continuous_snd.comp continuous_fst))).mul
      (hg_c.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
  refine (((hct_c.comp ((by fun_prop : Continuous fun q : ℝ × ℝ ↦
    lam * q.1 / (lam + mu)).prodMk continuous_snd)).neg.div_const (lam + mu)).add
    ((continuous_const : Continuous fun _ : ℝ × ℝ ↦ lam * r / (mu * (lam + mu))).mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (a₀ := (0 : ℝ)) (μ := volume) hΦ continuous_fst))).continuousOn.congr
      fun ⟨x, t⟩ ⟨hx, ht⟩ ↦ ?_
  have harg : lam * x / (lam + mu) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (mul_nonneg hlam.le hx.1) (add_pos hlam hmu).le,
      (div_le_one (add_pos hlam hmu)).mpr (by nlinarith [hx.2])⟩
  dsimp only [Function.uncurry, Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.neg_apply,
    Pi.div_apply]
  rw [kernelVolterraFt_apply, clampUnit_of_mem harg, clampIcc_of_mem ht]
  congr 1; congr 1; refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
  rw [uIcc_of_le hx.1] at hσ; dsimp only [Φ]
  rw [clampUnit_of_mem (volterra_arg_mem_unit hlam hmu hx hσ), clampIcc_of_mem ht,
    clampUnit_of_mem ⟨hσ.1, hσ.2.trans hx.2⟩]

theorem continuousOn_kernelTrace_t {lam mu r : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {cHat cHat_t : ℝ → ℝ → ℝ} (hc : ContinuousOn (Function.uncurry cHat) spaceTimeStrip)
    (hct : ContinuousOn (Function.uncurry cHat_t) spaceTimeStrip) :
    ContinuousOn (fun q : ℝ × ℝ ↦ kernelTrace_t lam mu r cHat cHat_t q.1 q.2) spaceTimeStrip :=
  volterra_strip_continuousOn (f := fun x t ↦ kernelVolterraFt lam mu r cHat cHat_t t x)
    hlam hmu hc (continuousOn_kernelVolterraFt_strip hlam hmu hc hct)

theorem continuousOn_kernelKv_t {lam mu r : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {cHat cHat_t : ℝ → ℝ → ℝ} (hc : ContinuousOn (Function.uncurry cHat) spaceTimeStrip)
    (hct : ContinuousOn (Function.uncurry cHat_t) spaceTimeStrip) :
    ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ kernelKv_t lam mu r cHat cHat_t q.1 q.2)
      (kernelTriangle ×ˢ Ici (0 : ℝ)) :=
  continuousOn_const.mul ((continuousOn_kernelTrace_t hlam hmu hc hct).comp
    ((continuous_fst.comp continuous_fst).sub (continuous_snd.comp continuous_fst) |>.prodMk
      continuous_snd).continuousOn fun q hq ↦ by
        have hp := hq.1; simp only [BacksteppingKernel.mem_backsteppingTriangle] at hp
        dsimp; exact ⟨⟨sub_nonneg.mpr hp.2.1, by linarith [hp.1, hp.2.2]⟩, hq.2⟩)

theorem continuousOn_kernelKu_t {lam mu r : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {cHat cHat_t : ℝ → ℝ → ℝ} (hc : ContinuousOn (Function.uncurry cHat) spaceTimeStrip)
    (hct : ContinuousOn (Function.uncurry cHat_t) spaceTimeStrip) :
    ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ kernelKu_t lam mu r cHat cHat_t q.1 q.2)
      (kernelTriangle ×ˢ Ici (0 : ℝ)) := by
  refine continuousOn_strip_of_Icc fun T hT ↦ ?_
  have hc_c := strip_clamp_cont hT hc; have hct_c := strip_clamp_cont hT hct
  have hg_c := strip_clamp_cont hT (continuousOn_kernelTrace_strip (r := r) hlam hmu hc)
  have hgt_c := strip_clamp_cont hT (continuousOn_kernelTrace_t (r := r) hlam hmu hc hct)
  let Φ : ((ℝ × ℝ) × ℝ) → ℝ → ℝ := fun q σ ↦
    cHat_t (clampUnit ((lam * q.1.1 + mu * q.1.2 - lam * σ) / (lam + mu))) (clampIcc 0 T q.2) *
        kernelTrace lam mu r (fun s ↦ cHat s (clampIcc 0 T q.2)) (clampUnit σ) +
      cHat (clampUnit ((lam * q.1.1 + mu * q.1.2 - lam * σ) / (lam + mu))) (clampIcc 0 T q.2) *
        kernelTrace_t lam mu r cHat cHat_t (clampUnit σ) (clampIcc 0 T q.2)
  have hΦ : Continuous Φ.uncurry :=
    ((hct_c.comp ((by fun_prop : Continuous fun p : ((ℝ × ℝ) × ℝ) × ℝ ↦
      (lam * p.1.1.1 + mu * p.1.1.2 - lam * p.2) / (lam + mu)).prodMk
      (continuous_snd.comp continuous_fst))).mul
      (hg_c.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))).add
    ((hc_c.comp ((by fun_prop : Continuous fun p : ((ℝ × ℝ) × ℝ) × ℝ ↦
      (lam * p.1.1.1 + mu * p.1.1.2 - lam * p.2) / (lam + mu)).prodMk
      (continuous_snd.comp continuous_fst))).mul
      (hgt_c.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
  refine (((hct_c.comp ((by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ ↦
    (lam * q.1.1 + mu * q.1.2) / (lam + mu)).prodMk continuous_snd)).neg.div_const (lam + mu)).add
    ((continuous_const : Continuous fun _ : (ℝ × ℝ) × ℝ ↦ lam * r / (mu * (lam + mu))).mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (a₀ := (0 : ℝ)) (μ := volume) hΦ ((continuous_fst.comp continuous_fst).sub
        (continuous_snd.comp continuous_fst))))).continuousOn.congr fun ⟨p, t⟩ ⟨hp, ht⟩ ↦ ?_
  have hy := char_arg_mem_unit hlam hmu hp; have hp_m := hp
  simp only [BacksteppingKernel.mem_backsteppingTriangle] at hp
  dsimp only [Function.uncurry, Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply,
    Pi.neg_apply, Pi.div_apply]
  rw [kernelKu_t_apply, clampUnit_of_mem hy, clampIcc_of_mem ht]
  congr 1; congr 1; refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
  rw [uIcc_of_le (sub_nonneg.mpr hp.2.1)] at hσ; dsimp only [Φ]
  rw [clampUnit_of_mem (char_slice_mem_unit hlam hmu hp_m hσ), clampIcc_of_mem ht,
    clampUnit_of_mem ⟨hσ.1, hσ.2.trans (by linarith [hp.1, hp.2.2])⟩]

private lemma strip_time_mvt_unif {cHat cHat_x cHat_t : ℝ → ℝ → ℝ}
    (hc1 : IsC1OnStrip cHat cHat_x cHat_t) {t : ℝ} (ht : t ∈ Ici (0 : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ τ ∈ Ici (0 : ℝ), |τ - t| < δ → ∀ s ∈ Icc (0 : ℝ) 1,
      |cHat s τ - cHat s t - (τ - t) * cHat_t s t| ≤ ε * |τ - t| := by
  rw [isC1OnStrip_iff] at hc1
  rcases hc1 with ⟨_, _, hct, hfd⟩
  obtain ⟨δ, hδ, hct_unif⟩ := uniform_sup_tendsto_of_continuousOn_strip hct ht hε
  refine ⟨δ, hδ, fun τ hτ hdt s hs ↦ ?_⟩
  let φ : ℝ → ℝ := fun ξ ↦ cHat s ξ - ξ * cHat_t s t
  have hder : ∀ ξ ∈ uIcc t τ, HasDerivWithinAt φ (cHat_t s ξ - cHat_t s t) (uIcc t τ) ξ :=
    fun ξ hξ ↦ by
      have hξ0 : ξ ∈ Ici (0 : ℝ) := ordConnected_Ici.uIcc_subset ht hτ hξ
      let γ : ℝ → ℝ × ℝ := fun η ↦ (s, η)
      have hm : MapsTo γ (Ici 0) spaceTimeStrip := fun _ hη ↦ ⟨hs, hη⟩
      have hγ : HasDerivWithinAt γ (0, 1) (Ici 0) ξ :=
        HasDerivWithinAt.prodMk (hasDerivWithinAt_const ξ (Ici 0) s) (hasDerivWithinAt_id ξ (Ici 0))
      have hp : HasDerivWithinAt (fun η ↦ cHat s η) (cHat_t s ξ) (Ici 0) ξ := by
        simpa [γ, Function.comp_def, Function.uncurry] using
          (hfd s hs ξ hξ0).comp_hasDerivWithinAt ξ hγ hm
      exact ((hp.mono (ordConnected_Ici.uIcc_subset ht hτ)).sub
        ((hasDerivAt_id ξ).mul_const (cHat_t s t)).hasDerivWithinAt).congr_deriv (by ring)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder
    (fun ξ hξ ↦ by
      rw [Real.norm_eq_abs]
      exact hct_unif ξ (ordConnected_Ici.uIcc_subset ht hτ hξ)
        (lt_of_le_of_lt (abs_sub_left_of_mem_uIcc hξ) hdt) s hs)
    (convex_uIcc t τ) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  simpa [φ, show (cHat s τ - τ * cHat_t s t) - (cHat s t - t * cHat_t s t) =
    cHat s τ - cHat s t - (τ - t) * cHat_t s t by ring] using hmvt

private lemma hasDerivWithinAt_kernelTrace_t_unif {lam mu r : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {cHat cHat_x cHat_t : ℝ → ℝ → ℝ} (hc1 : IsC1OnStrip cHat cHat_x cHat_t)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ τ ∈ Ici (0 : ℝ), |τ - t| < δ → ∀ x ∈ Icc (0 : ℝ) 1,
      |kernelTrace lam mu r (fun s ↦ cHat s τ) x -
       kernelTrace lam mu r (fun s ↦ cHat s t) x -
       (τ - t) * kernelTrace_t lam mu r cHat cHat_t x t| ≤ ε * |τ - t| := by
  have hsub : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (t + 1) ⊆ spaceTimeStrip :=
    Set.prod_mono Subset.rfl Icc_subset_Ici_self
  have hcc : ContinuousOn (Function.uncurry cHat) spaceTimeStrip :=
    (isC1OnStrip_iff _ _ _ |>.mp hc1).1
  have hct : ContinuousOn (Function.uncurry cHat_t) spaceTimeStrip :=
    (isC1OnStrip_iff _ _ _ |>.mp hc1).2.2.1
  obtain ⟨Bc₀, hBc₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hcc.mono hsub)
  obtain ⟨Bct₀, hBct₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hct.mono hsub)
  set Bc := max Bc₀ 0; set Bct := max Bct₀ 0; have hlm := add_pos hlam hmu
  set K₀ := lam * |r| / (mu * (lam + mu)); set M := K₀ * max Bc 1
  set Bg := (max Bc 1 / (lam + mu)) * Real.exp M; set Cexp := Real.exp M
  have hCexp : 0 < Cexp := Real.exp_pos M
  have hBg0 : 0 ≤ Bg := by positivity
  set ε₁ := (ε / 2) / ((1 / (lam + mu) + K₀ * Bg + 1) * Cexp)
  set ε₂ := (ε / 2) / ((K₀ * Bct + 1) * Cexp)
  obtain ⟨δ₁, hδ₁, hmvt⟩ := strip_time_mvt_unif hc1 ht (ε := ε₁) (by positivity)
  obtain ⟨δ₂, hδ₂, hg_unif⟩ := uniform_sup_tendsto_of_continuousOn_strip
    (f := fun s τ ↦ kernelTrace lam mu r (fun y ↦ cHat y τ) s)
    (continuousOn_kernelTrace_strip hlam hmu hcc) ht (ε := ε₂) (by positivity)
  refine ⟨min (min δ₁ δ₂) 1, lt_min (lt_min hδ₁ hδ₂) one_pos, fun τ hτ hdt x hx ↦ ?_⟩
  have hdt1 : |τ - t| < δ₁ := hdt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hdt2 : |τ - t| < δ₂ := hdt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hτ_le : τ ≤ t + 1 := by linarith [abs_lt.mp (hdt.trans_le (min_le_right _ _))]
  have hcτ : ContinuousOn (fun s ↦ cHat s τ) (Icc 0 1) :=
    hcc.comp (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, hτ⟩
  have hct0 : ContinuousOn (fun s ↦ cHat s t) (Icc 0 1) :=
    hcc.comp (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, ht⟩
  have hct_0 : ContinuousOn (fun s ↦ cHat_t s t) (Icc 0 1) :=
    hct.comp (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, ht⟩
  have hgτ_c := continuousOn_kernelTrace hlam hmu r hcτ
  have hgt0_c := continuousOn_kernelTrace hlam hmu r hct0
  have hgt_c : ContinuousOn (fun s ↦ kernelTrace_t lam mu r cHat cHat_t s t) (Icc 0 1) :=
    (continuousOn_kernelTrace_t hlam hmu hcc hct).comp
      (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, ht⟩
  have hgτ_bd : ∀ σ ∈ Icc (0 : ℝ) 1, |kernelTrace lam mu r (fun s ↦ cHat s τ) σ| ≤ Bg :=
    fun σ hσ ↦ abs_kernelTrace_le_raw hlam hmu hcτ (fun s hs ↦
      (Real.norm_eq_abs _ ▸ hBc₀ (s, τ) ⟨hs, hτ, hτ_le⟩).trans (le_max_left Bc₀ 0)) hσ
  let gτ := kernelTrace lam mu r (fun s ↦ cHat s τ)
  let gt := kernelTrace lam mu r (fun s ↦ cHat s t)
  let gt' := fun s ↦ kernelTrace_t lam mu r cHat cHat_t s t
  let q : ℝ → ℝ := fun s ↦ gτ s - gt s - (τ - t) * gt' s
  let rhs : ℝ → ℝ := fun s ↦
    -(cHat (lam * s / (lam + mu)) τ - cHat (lam * s / (lam + mu)) t -
        (τ - t) * cHat_t (lam * s / (lam + mu)) t) / (lam + mu) +
      (lam * r / (mu * (lam + mu))) * ∫ σ in (0 : ℝ)..s,
        ((cHat (lam * (s - σ) / (lam + mu)) τ - cHat (lam * (s - σ) / (lam + mu)) t -
            (τ - t) * cHat_t (lam * (s - σ) / (lam + mu)) t) * gτ σ +
          (τ - t) * cHat_t (lam * (s - σ) / (lam + mu)) t * (gτ σ - gt σ))
  have hrhs_c : ContinuousOn rhs (Icc 0 1) := by
    let Φ : ℝ → ℝ → ℝ := fun s σ ↦
      (((cHat (clampUnit (lam * (s - σ) / (lam + mu))) τ -
          cHat (clampUnit (lam * (s - σ) / (lam + mu))) t -
          (τ - t) * cHat_t (clampUnit (lam * (s - σ) / (lam + mu))) t) * (gτ ∘ clampUnit) σ) +
        (τ - t) * cHat_t (clampUnit (lam * (s - σ) / (lam + mu))) t *
          ((gτ ∘ clampUnit) σ - (gt ∘ clampUnit) σ))
    have hΦ : Continuous Φ.uncurry := by
      have hcτc := hcτ.comp_continuous continuous_clampUnit clampUnit_mem
      have hct0c := hct0.comp_continuous continuous_clampUnit clampUnit_mem
      have hct_0c := hct_0.comp_continuous continuous_clampUnit clampUnit_mem
      have hgτc := hgτ_c.comp_continuous continuous_clampUnit clampUnit_mem
      have hgtc := hgt0_c.comp_continuous continuous_clampUnit clampUnit_mem
      have harg_c : Continuous fun p : ℝ × ℝ ↦ lam * (p.1 - p.2) / (lam + mu) := by fun_prop
      exact (((((hcτc.comp harg_c).sub (hct0c.comp harg_c)).sub
        (continuous_const.mul (hct_0c.comp harg_c))).mul (hgτc.comp continuous_snd)).add
        ((continuous_const.mul (hct_0c.comp harg_c)).mul
          ((hgτc.comp continuous_snd).sub (hgtc.comp continuous_snd))))
    have h1c : ContinuousOn (fun s ↦ -(cHat (lam * s / (lam + mu)) τ -
        cHat (lam * s / (lam + mu)) t - (τ - t) * cHat_t (lam * s / (lam + mu)) t) / (lam + mu))
        (Icc 0 1) := by
      have ha : ContinuousOn (fun s ↦ lam * s / (lam + mu)) (Icc 0 1) := by fun_prop
      have hm : MapsTo (fun s ↦ lam * s / (lam + mu)) (Icc 0 1) (Icc 0 1) := fun s hs ↦
        ⟨div_nonneg (mul_nonneg hlam.le hs.1) hlm.le, (div_le_one hlm).mpr (by nlinarith [hs.2])⟩
      exact (((((hcτ.comp ha hm).sub (hct0.comp ha hm)).sub
        (continuousOn_const.mul (hct_0.comp ha hm))).neg).div_const _)
    refine h1c.add (continuousOn_const.mul
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (a₀ := (0 : ℝ)) (μ := volume) hΦ continuous_id).continuousOn.congr fun s hs ↦
        intervalIntegral.integral_congr fun σ hσ ↦ ?_))
    rw [uIcc_of_le hs.1] at hσ; dsimp only [Φ, Function.comp_apply]
    rw [clampUnit_of_mem (volterra_arg_mem_unit hlam hmu hs hσ),
      clampUnit_of_mem ⟨hσ.1, hσ.2.trans hs.2⟩]
  have hsol_q : IsVolterraSecondKindSolutionOn
      (kernelVolterraK lam mu r ((fun s ↦ cHat s t) ∘ clampUnit)) 0 1 rhs q := by
    refine ⟨(hgτ_c.sub hgt0_c).sub (continuousOn_const.mul hgt_c), fun s hs ↦ ?_⟩
    have h1 := (isVolterraSecondKindSolutionOn_kernelTrace (r := r) hlam hmu hcτ).2 s hs
    have h2 := (isVolterraSecondKindSolutionOn_kernelTrace (r := r) hlam hmu hct0).2 s hs
    have h3 : gt' s - volterraOp (kernelVolterraK lam mu r ((fun s ↦ cHat s t) ∘ clampUnit)) 0
        gt' s = ((fun s ↦ kernelVolterraFt lam mu r cHat cHat_t t s) ∘ clampUnit) s :=
      (isVolterraSecondKindSolutionOn_strip (r := r)
        (f := fun x t ↦ kernelVolterraFt lam mu r cHat cHat_t t x) hlam hmu hcc
        (continuousOn_kernelVolterraFt_strip hlam hmu hcc hct) ht).2 s hs
    have harg : lam * s / (lam + mu) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (mul_nonneg hlam.le hs.1) hlm.le, (div_le_one hlm).mpr (by nlinarith [hs.2])⟩
    have hv_op : ∀ (c' u' : ℝ → ℝ), ContinuousOn c' (Icc 0 1) → ContinuousOn u' (Icc 0 1) →
        volterraOp (kernelVolterraK lam mu r (c' ∘ clampUnit)) 0 u' s =
        (lam * r / (mu * (lam + mu))) * ∫ σ in (0 : ℝ)..s,
          c' (lam * (s - σ) / (lam + mu)) * u' σ := fun c' u' _ _ ↦ by
      rw [volterraOp_apply, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
      rw [uIcc_of_le hs.1] at hσ
      simp only [kernelVolterraK_apply, Function.comp_apply,
        clampUnit_of_mem (volterra_arg_mem_unit hlam hmu hs hσ)]; ring
    have hi_fn : ∀ (c' u' : ℝ → ℝ), ContinuousOn c' (Icc 0 1) → ContinuousOn u' (Icc 0 1) →
        IntervalIntegrable (fun σ ↦ c' (lam * (s - σ) / (lam + mu)) * u' σ) volume 0 s :=
      fun c' u' hc' hu' ↦ by
        have hlin : ContinuousOn (fun σ ↦ lam * (s - σ) / (lam + mu)) (Icc 0 s) := by fun_prop
        exact (((hc'.comp hlin fun _ hσ ↦ volterra_arg_mem_unit hlam hmu hs hσ).fun_mul
          (hu'.mono (Icc_subset_Icc_right hs.2))).mono
          (uIcc_of_le hs.1).subset).intervalIntegrable
    rw [hv_op _ _ hcτ hgτ_c] at h1; rw [hv_op _ _ hct0 hgt0_c] at h2
    rw [hv_op _ _ hct0 hgt_c] at h3
    rw [kernelVolterraF_apply, Function.comp_apply, clampUnit_of_mem harg] at h1 h2
    rw [Function.comp_apply, clampUnit_of_mem hs, kernelVolterraFt_apply] at h3
    have hq_op : volterraOp (kernelVolterraK lam mu r ((fun s ↦ cHat s t) ∘ clampUnit)) 0 q s =
        (lam * r / (mu * (lam + mu))) * ∫ σ in (0 : ℝ)..s,
          cHat (lam * (s - σ) / (lam + mu)) t * q σ :=
      hv_op _ _ hct0 ((hgτ_c.sub hgt0_c).sub (continuousOn_const.mul hgt_c))
    have hcomb_int :
        (∫ σ in (0 : ℝ)..s, cHat (lam * (s - σ) / (lam + mu)) τ * gτ σ) -
          (∫ σ in (0 : ℝ)..s, cHat (lam * (s - σ) / (lam + mu)) t * gt σ) -
          (τ - t) * ((∫ σ in (0 : ℝ)..s, cHat_t (lam * (s - σ) / (lam + mu)) t * gt σ) +
            ∫ σ in (0 : ℝ)..s, cHat (lam * (s - σ) / (lam + mu)) t * gt' σ) -
          (∫ σ in (0 : ℝ)..s, cHat (lam * (s - σ) / (lam + mu)) t * q σ) =
        ∫ σ in (0 : ℝ)..s,
          ((cHat (lam * (s - σ) / (lam + mu)) τ - cHat (lam * (s - σ) / (lam + mu)) t -
              (τ - t) * cHat_t (lam * (s - σ) / (lam + mu)) t) * gτ σ +
            (τ - t) * cHat_t (lam * (s - σ) / (lam + mu)) t * (gτ σ - gt σ)) := by
      have hi1 := hi_fn (fun y ↦ cHat y τ) gτ hcτ hgτ_c
      have hi2 := hi_fn (fun y ↦ cHat y t) gt hct0 hgt0_c
      have hi3 := hi_fn (fun y ↦ cHat_t y t) gt hct_0 hgt0_c
      have hi4 := hi_fn (fun y ↦ cHat y t) gt' hct0 hgt_c
      have hi5 := hi_fn (fun y ↦ cHat y t) q hct0 ((hgτ_c.sub hgt0_c).sub
        (continuousOn_const.mul hgt_c))
      rw [← intervalIntegral.integral_add hi3 hi4, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub hi1 hi2,
        ← intervalIntegral.integral_sub (hi1.sub hi2) ((hi3.add hi4).const_mul _),
        ← intervalIntegral.integral_sub ((hi1.sub hi2).sub ((hi3.add hi4).const_mul _)) hi5]
      refine intervalIntegral.integral_congr fun σ _ ↦ ?_; dsimp only [q]; ring
    dsimp only [q] at hq_op ⊢
    rw [hq_op]
    dsimp only [rhs, gτ, gt, gt'] at hcomb_int ⊢
    dsimp only [gt'] at h3
    set K := lam * r / (mu * (lam + mu))
    set I1 := ∫ σ in (0 : ℝ)..s, cHat (lam * (s - σ) / (lam + mu)) τ *
      kernelTrace lam mu r (fun s ↦ cHat s τ) σ
    set I2 := ∫ σ in (0 : ℝ)..s, cHat (lam * (s - σ) / (lam + mu)) t *
      kernelTrace lam mu r (fun s ↦ cHat s t) σ
    set I3 := ∫ σ in (0 : ℝ)..s, cHat_t (lam * (s - σ) / (lam + mu)) t *
      kernelTrace lam mu r (fun s ↦ cHat s t) σ
    set I4 := ∫ σ in (0 : ℝ)..s, cHat (lam * (s - σ) / (lam + mu)) t *
      kernelTrace_t lam mu r cHat cHat_t σ t
    set I5 := ∫ σ in (0 : ℝ)..s, cHat (lam * (s - σ) / (lam + mu)) t *
      (kernelTrace lam mu r (fun s ↦ cHat s τ) σ - kernelTrace lam mu r (fun s ↦ cHat s t) σ -
        (τ - t) * kernelTrace_t lam mu r cHat cHat_t σ t)
    set Ir := ∫ σ in (0 : ℝ)..s,
      ((cHat (lam * (s - σ) / (lam + mu)) τ - cHat (lam * (s - σ) / (lam + mu)) t -
          (τ - t) * cHat_t (lam * (s - σ) / (lam + mu)) t) *
          kernelTrace lam mu r (fun s ↦ cHat s τ) σ +
        (τ - t) * cHat_t (lam * (s - σ) / (lam + mu)) t *
          (kernelTrace lam mu r (fun s ↦ cHat s τ) σ - kernelTrace lam mu r (fun s ↦ cHat s t) σ))
    have hcomb' : I1 - I2 - (τ - t) * (I3 + I4) - I5 = Ir := hcomb_int
    have hlin : (kernelTrace lam mu r (fun s ↦ cHat s τ) s -
        kernelTrace lam mu r (fun s ↦ cHat s t) s -
        (τ - t) * kernelTrace_t lam mu r cHat cHat_t s t) - K * I5 =
      (kernelTrace lam mu r (fun s ↦ cHat s τ) s - K * I1) -
      (kernelTrace lam mu r (fun s ↦ cHat s t) s - K * I2) -
      (τ - t) * (kernelTrace_t lam mu r cHat cHat_t s t - K * I4) +
      (τ - t) * (K * I3) +
      K * (I1 - I2 - (τ - t) * (I3 + I4) - I5) := by ring
    rw [hlin, h1, h2, h3, hcomb']
    ring
  have hrhs_bd : ∀ s ∈ Icc (0 : ℝ) x,
      ‖rhs s‖ ≤ ((1 / (lam + mu) + K₀ * Bg) * ε₁ + K₀ * Bct * ε₂) * |τ - t| := fun s hs ↦ by
    have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hx.2⟩
    have harg : lam * s / (lam + mu) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (mul_nonneg hlam.le hs1.1) hlm.le, (div_le_one hlm).mpr (by nlinarith [hs1.2])⟩
    have ht1 : |-(cHat (lam * s / (lam + mu)) τ - cHat (lam * s / (lam + mu)) t -
        (τ - t) * cHat_t (lam * s / (lam + mu)) t) / (lam + mu)| ≤
        (1 / (lam + mu)) * ε₁ * |τ - t| := by
      rw [abs_div, abs_neg, abs_of_pos hlm]
      calc _ ≤ (ε₁ * |τ - t|) / (lam + mu) :=
            div_le_div_of_nonneg_right (hmvt τ hτ hdt1 _ harg) hlm.le
        _ = (1 / (lam + mu)) * ε₁ * |τ - t| := by ring
    have hint_bd : |∫ σ in (0 : ℝ)..s,
        ((cHat (lam * (s - σ) / (lam + mu)) τ - cHat (lam * (s - σ) / (lam + mu)) t -
            (τ - t) * cHat_t (lam * (s - σ) / (lam + mu)) t) * gτ σ +
          (τ - t) * cHat_t (lam * (s - σ) / (lam + mu)) t * (gτ σ - gt σ))| ≤
        (Bg * ε₁ + Bct * ε₂) * |τ - t| := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le hs1.1 (ae_of_all _ fun σ hσ ↦ by
        have hσ1 : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1.le, hσ.2.trans hs1.2⟩
        have ha := volterra_arg_mem_unit hlam hmu hs1 ⟨hσ.1.le, hσ.2⟩
        rw [Real.norm_eq_abs]
        have hterm1 : |(cHat (lam * (s - σ) / (lam + mu)) τ - cHat (lam * (s - σ) / (lam + mu)) t -
            (τ - t) * cHat_t (lam * (s - σ) / (lam + mu)) t) * gτ σ| ≤ (ε₁ * |τ - t|) * Bg := by
          rw [abs_mul]
          exact mul_le_mul (hmvt τ hτ hdt1 _ ha) (hgτ_bd σ hσ1) (abs_nonneg _) (by positivity)
        have hterm2 : |(τ - t) * cHat_t (lam * (s - σ) / (lam + mu)) t * (gτ σ - gt σ)| ≤
            (|τ - t| * Bct) * ε₂ := by
          rw [abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul_of_nonneg_left
            ((Real.norm_eq_abs _ ▸ hBct₀ (lam * (s - σ) / (lam + mu), t)
              ⟨ha, ht, by linarith⟩).trans (le_max_left Bct₀ 0)) (abs_nonneg _))
            (hg_unif τ hτ hdt2 σ hσ1) (abs_nonneg _) (by positivity)
        calc _ ≤ _ := abs_add_le _ _
          _ ≤ (ε₁ * |τ - t|) * Bg + (|τ - t| * Bct) * ε₂ := add_le_add hterm1 hterm2
          _ = (Bg * ε₁ + Bct * ε₂) * |τ - t| := by ring)
        (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ (Bg * ε₁ + Bct * ε₂) * |τ - t|)
          volume 0 s)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, Real.norm_eq_abs] at hnorm
      have hpos : 0 ≤ (Bg * ε₁ + Bct * ε₂) * |τ - t| := by positivity
      exact hnorm.trans (mul_le_of_le_one_left hpos hs1.2)
    rw [Real.norm_eq_abs]; dsimp only [rhs]
    calc |_ + _| ≤ _ + _ := abs_add_le _ _
      _ ≤ (1 / (lam + mu)) * ε₁ * |τ - t| + K₀ * ((Bg * ε₁ + Bct * ε₂) * |τ - t|) := by
          refine add_le_add ht1 ?_
          rw [abs_mul, abs_div, abs_mul, abs_of_pos hlam, abs_of_pos (mul_pos hmu hlm)]
          exact mul_le_mul_of_nonneg_left hint_bd (by positivity)
      _ = ((1 / (lam + mu) + K₀ * Bg) * ε₁ + K₀ * Bct * ε₂) * |τ - t| := by ring
  have hbd := hsol_q.norm_le_exp (continuous_kernelVolterraK_clamp lam mu r hct0).continuousOn
    (fun _ _ _ _ ↦ by
      simp only [kernelVolterraK_def, norm_smul, ContinuousLinearMap.norm_id, mul_one,
        Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hlam, abs_of_pos hmu, abs_of_pos hlm,
        Function.comp_apply]
      exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _ ▸ hBc₀ (clampUnit _, t)
        ⟨clampUnit_mem _, ht, by linarith⟩).trans ((le_max_left Bc₀ 0).trans (le_max_left Bc 1)))
        (by positivity))
    hrhs_c hx hrhs_bd
  rw [Real.norm_eq_abs, sub_zero] at hbd
  dsimp only [q] at hbd
  have hbd2 := hbd.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) hx.2)) (by positivity))
  have hbd2' : |kernelTrace lam mu r (fun s ↦ cHat s τ) x -
      kernelTrace lam mu r (fun s ↦ cHat s t) x -
      (τ - t) * kernelTrace_t lam mu r cHat cHat_t x t| ≤
      (((1 / (lam + mu) + K₀ * Bg) * ε₁ + K₀ * Bct * ε₂) * Cexp) * |τ - t| := by
    calc _ ≤ ((1 / (lam + mu) + K₀ * Bg) * ε₁ + K₀ * Bct * ε₂) * |τ - t| * Cexp := hbd2
      _ = (((1 / (lam + mu) + K₀ * Bg) * ε₁ + K₀ * Bct * ε₂) * Cexp) * |τ - t| := by ring
  refine hbd2'.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  rw [add_mul]
  have hp1 : 0 < 1 / (lam + mu) + K₀ * Bg + 1 := by positivity
  have hp2 : 0 < K₀ * Bct + 1 := by positivity
  have ha1 : (1 / (lam + mu) + K₀ * Bg) * ε₁ * Cexp ≤ ε / 2 := by
    calc _ = ((1 / (lam + mu) + K₀ * Bg) / (1 / (lam + mu) + K₀ * Bg + 1)) * (ε / 2) := by
          dsimp only [ε₁]; field_simp [hp1.ne', hCexp.ne']
      _ ≤ 1 * (ε / 2) := by gcongr; exact (div_le_one hp1).mpr (by linarith)
      _ = ε / 2 := one_mul _
  have ha2 : K₀ * Bct * ε₂ * Cexp ≤ ε / 2 := by
    calc _ = (K₀ * Bct / (K₀ * Bct + 1)) * (ε / 2) := by
          dsimp only [ε₂]; field_simp [hp2.ne', hCexp.ne']
      _ ≤ 1 * (ε / 2) := by gcongr; exact (div_le_one hp2).mpr (by linarith)
      _ = ε / 2 := one_mul _
  linarith

theorem hasDerivWithinAt_kernelKv_t {lam mu r : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {cHat cHat_x cHat_t : ℝ → ℝ → ℝ} (hc1 : IsC1OnStrip cHat cHat_x cHat_t)
    {p : ℝ × ℝ} (hp : p ∈ kernelTriangle) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun τ ↦ kernelKv lam mu r (fun s ↦ cHat s τ) p)
      (kernelKv_t lam mu r cHat cHat_t p t) (Ici 0) t := by
  simp only [BacksteppingKernel.mem_backsteppingTriangle] at hp
  have hd : HasDerivWithinAt (fun τ ↦ kernelTrace lam mu r (fun s ↦ cHat s τ) (p.1 - p.2))
      (kernelTrace_t lam mu r cHat cHat_t (p.1 - p.2) t) (Ici 0) t := by
    rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
    obtain ⟨δ, hδ, hunif⟩ := hasDerivWithinAt_kernelTrace_t_unif hlam hmu hc1 ht hε
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Metric.ball t δ, Metric.ball_mem_nhds t hδ,
      fun τ ⟨hball, hτ⟩ ↦ by
        simpa [Real.norm_eq_abs, smul_eq_mul] using
          hunif τ hτ (by simpa [Metric.mem_ball, Real.dist_eq] using hball) (p.1 - p.2)
            ⟨sub_nonneg.mpr hp.2.1, by linarith [hp.1, hp.2.2]⟩⟩
  simpa [kernelKv_apply, kernelKv_t_apply] using hd.const_mul (lam * r / mu)

theorem hasDerivWithinAt_kernelKu_t {lam mu r : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {cHat cHat_x cHat_t : ℝ → ℝ → ℝ} (hc1 : IsC1OnStrip cHat cHat_x cHat_t)
    {p : ℝ × ℝ} (hp : p ∈ kernelTriangle) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun τ ↦ kernelKu lam mu r (fun s ↦ cHat s τ) p)
      (kernelKu_t lam mu r cHat cHat_t p t) (Ici 0) t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  have hp_m := hp; simp only [BacksteppingKernel.mem_backsteppingTriangle] at hp
  have hlm := add_pos hlam hmu
  have hcc := (isC1OnStrip_iff _ _ _ |>.mp hc1).1
  have hct := (isC1OnStrip_iff _ _ _ |>.mp hc1).2.2.1
  have hsub : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (t + 1) ⊆ spaceTimeStrip :=
    Set.prod_mono Subset.rfl Icc_subset_Ici_self
  obtain ⟨Bc₀, hBc₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hcc.mono hsub)
  obtain ⟨Bct₀, hBct₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hct.mono hsub)
  set Bc := max Bc₀ 0; set Bct := max Bct₀ 0
  set K₀ := lam * |r| / (mu * (lam + mu)); set M := K₀ * max Bc 1
  set Bg := (max Bc 1 / (lam + mu)) * Real.exp M
  set η₁ := (ε / 3) / (1 / (lam + mu) + K₀ * Bg + 1)
  set η₂ := (ε / 3) / (K₀ * max Bc 1 + 1)
  set η₃ := (ε / 3) / (K₀ * (Bct + 1) + 1)
  obtain ⟨δ₁, hδ₁, hmvt⟩ := strip_time_mvt_unif hc1 ht (ε := η₁) (by positivity)
  obtain ⟨δ₂, hδ₂, hg_der⟩ := hasDerivWithinAt_kernelTrace_t_unif (r := r) hlam hmu hc1 ht
    (ε := η₂) (by positivity)
  obtain ⟨δ₃, hδ₃, hg_unif⟩ := uniform_sup_tendsto_of_continuousOn_strip
    (f := fun s τ ↦ kernelTrace lam mu r (fun y ↦ cHat y τ) s)
    (continuousOn_kernelTrace_strip hlam hmu hcc) ht (ε := η₃) (by positivity)
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Metric.ball t (min (min δ₁ δ₂) (min δ₃ 1)),
      Metric.ball_mem_nhds t (lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ one_pos)),
      fun τ ⟨hball, hτ⟩ ↦ ?_⟩
  have hdt : |τ - t| < min (min δ₁ δ₂) (min δ₃ 1) := by
    simpa [Metric.mem_ball, Real.dist_eq] using hball
  have hdt1 : |τ - t| < δ₁ := hdt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hdt2 : |τ - t| < δ₂ := hdt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hdt3 : |τ - t| < δ₃ := hdt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hτ_le : τ ≤ t + 1 := by
    linarith [abs_lt.mp (hdt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))]
  have hcτ : ContinuousOn (fun s ↦ cHat s τ) (Icc 0 1) :=
    hcc.comp (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, hτ⟩
  have hct0 : ContinuousOn (fun s ↦ cHat s t) (Icc 0 1) :=
    hcc.comp (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, ht⟩
  have hct_0 : ContinuousOn (fun s ↦ cHat_t s t) (Icc 0 1) :=
    hct.comp (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, ht⟩
  have hgτ_c := continuousOn_kernelTrace hlam hmu r hcτ
  have hgt0_c := continuousOn_kernelTrace hlam hmu r hct0
  have hgt_c : ContinuousOn (fun s ↦ kernelTrace_t lam mu r cHat cHat_t s t) (Icc 0 1) :=
    (continuousOn_kernelTrace_t hlam hmu hcc hct).comp
      (continuousOn_id.prodMk continuousOn_const) fun _ h ↦ ⟨h, ht⟩
  have hi_fn : ∀ (c' u' : ℝ → ℝ), ContinuousOn c' (Icc 0 1) → ContinuousOn u' (Icc 0 1) →
      IntervalIntegrable (fun σ ↦ c' ((lam * p.1 + mu * p.2 - lam * σ) / (lam + mu)) * u' σ)
        volume 0 (p.1 - p.2) := fun c' u' hc' hu' ↦ by
    have hlin : ContinuousOn (fun σ ↦ (lam * p.1 + mu * p.2 - lam * σ) / (lam + mu))
        (Icc 0 (p.1 - p.2)) := by fun_prop
    exact (((hc'.comp hlin fun _ hσ ↦ char_slice_mem_unit hlam hmu hp_m hσ).fun_mul
      (hu'.mono (Icc_subset_Icc_right (by linarith [hp.1, hp.2.2])))).mono
      (uIcc_of_le (sub_nonneg.mpr hp.2.1)).subset).intervalIntegrable
  let gτ := kernelTrace lam mu r (fun s ↦ cHat s τ)
  let gt := kernelTrace lam mu r (fun s ↦ cHat s t)
  let gt' := fun s ↦ kernelTrace_t lam mu r cHat cHat_t s t
  have hi_lhs :
      (∫ σ in (0 : ℝ)..(p.1 - p.2), cHat ((lam * p.1 + mu * p.2 - lam * σ) / (lam + mu)) τ * gτ σ) -
        (∫ σ in (0 : ℝ)..(p.1 - p.2), cHat ((lam * p.1 + mu * p.2 - lam * σ) / (lam +
          mu)) t * gt σ) -
        (τ - t) * ∫ σ in (0 : ℝ)..(p.1 - p.2),
          (cHat_t ((lam * p.1 + mu * p.2 - lam * σ) / (lam + mu)) t * gt σ +
            cHat ((lam * p.1 + mu * p.2 - lam * σ) / (lam + mu)) t * gt' σ) =
      ∫ σ in (0 : ℝ)..(p.1 - p.2),
        ((cHat ((lam * p.1 + mu * p.2 - lam * σ) / (lam + mu)) τ -
            cHat ((lam * p.1 + mu * p.2 - lam * σ) / (lam + mu)) t -
            (τ - t) * cHat_t ((lam * p.1 + mu * p.2 - lam * σ) / (lam + mu)) t) * gτ σ +
          cHat ((lam * p.1 + mu * p.2 - lam * σ) / (lam + mu)) t *
            (gτ σ - gt σ - (τ - t) * gt' σ) +
          (τ - t) * cHat_t ((lam * p.1 + mu * p.2 - lam * σ) / (lam + mu)) t * (gτ σ - gt σ)) := by
    have h1 := hi_fn (fun s ↦ cHat s τ) gτ hcτ hgτ_c
    have h2 := hi_fn (fun s ↦ cHat s t) gt hct0 hgt0_c
    have h3 := hi_fn (fun s ↦ cHat_t s t) gt hct_0 hgt0_c
    have h4 := hi_fn (fun s ↦ cHat s t) gt' hct0 hgt_c
    rw [← intervalIntegral.integral_sub h1 h2, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (h1.sub h2) ((h3.add h4).const_mul _)]
    exact intervalIntegral.integral_congr fun σ _ ↦ by ring
  have hint_bd : |∫ σ in (0 : ℝ)..(p.1 - p.2),
      ((cHat ((lam * p.1 + mu * p.2 - lam * σ) / (lam + mu)) τ -
          cHat ((lam * p.1 + mu * p.2 - lam * σ) / (lam + mu)) t -
          (τ - t) * cHat_t ((lam * p.1 + mu * p.2 - lam * σ) / (lam + mu)) t) * gτ σ +
        cHat ((lam * p.1 + mu * p.2 - lam * σ) / (lam + mu)) t *
          (gτ σ - gt σ - (τ - t) * gt' σ) +
        (τ - t) * cHat_t ((lam * p.1 + mu * p.2 - lam * σ) / (lam + mu)) t * (gτ σ - gt σ))| ≤
      (Bg * η₁ + max Bc 1 * η₂ + Bct * η₃) * |τ - t| := by
    have hgτ_bd : ∀ σ ∈ Icc (0 : ℝ) 1, |gτ σ| ≤ Bg := fun σ hσ ↦
      abs_kernelTrace_le_raw hlam hmu hcτ (fun s hs ↦
        (Real.norm_eq_abs _ ▸ hBc₀ (s, τ) ⟨hs, hτ, hτ_le⟩).trans (le_max_left Bc₀ 0)) hσ
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le (sub_nonneg.mpr hp.2.1)
      (ae_of_all _ fun σ hσ ↦ by
        have ha := char_slice_mem_unit hlam hmu hp_m ⟨hσ.1.le, hσ.2⟩
        have hσ1 : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1.le, hσ.2.trans (by linarith [hp.1, hp.2.2])⟩
        rw [Real.norm_eq_abs]
        have htri : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c ↦
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        have hterm1 : |(cHat ((lam * p.1 + mu * p.2 - lam * σ) / (lam + mu)) τ -
            cHat ((lam * p.1 + mu * p.2 - lam * σ) / (lam + mu)) t -
            (τ - t) * cHat_t ((lam * p.1 + mu * p.2 - lam * σ) / (lam + mu)) t) * gτ σ| ≤
            (η₁ * |τ - t|) * Bg := by
          rw [abs_mul]
          exact mul_le_mul (hmvt τ hτ hdt1 _ ha) (hgτ_bd σ hσ1) (abs_nonneg _) (by positivity)
        have hterm2 : |cHat ((lam * p.1 + mu * p.2 - lam * σ) / (lam + mu)) t *
            (gτ σ - gt σ - (τ - t) * gt' σ)| ≤ max Bc 1 * (η₂ * |τ - t|) := by
          rw [abs_mul]
          exact mul_le_mul ((Real.norm_eq_abs _ ▸
            hBc₀ ((lam * p.1 + mu * p.2 - lam * σ) / (lam + mu), t)
              ⟨ha, ht, by linarith⟩).trans ((le_max_left Bc₀ 0).trans (le_max_left Bc 1)))
            (hg_der τ hτ hdt2 σ hσ1) (abs_nonneg _) (by positivity)
        have hterm3 : |(τ - t) * cHat_t ((lam * p.1 + mu * p.2 - lam * σ) / (lam + mu)) t *
            (gτ σ - gt σ)| ≤ (|τ - t| * Bct) * η₃ := by
          rw [abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _ ▸
            hBct₀ ((lam * p.1 + mu * p.2 - lam * σ) / (lam + mu), t)
              ⟨ha, ht, by linarith⟩).trans (le_max_left Bct₀ 0)) (abs_nonneg _))
            (hg_unif τ hτ hdt3 σ hσ1) (abs_nonneg _) (by positivity)
        calc _ ≤ _ := htri _ _ _
          _ ≤ (η₁ * |τ - t|) * Bg + max Bc 1 * (η₂ * |τ - t|) + (|τ - t| * Bct) * η₃ :=
              add_le_add (add_le_add hterm1 hterm2) hterm3
          _ = (Bg * η₁ + max Bc 1 * η₂ + Bct * η₃) * |τ - t| := by ring)
      (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ (Bg * η₁ + max Bc 1 * η₂ + Bct * η₃) *
        |τ - t|) volume 0 (p.1 - p.2))
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, Real.norm_eq_abs] at hnorm
    have hlen : p.1 - p.2 ≤ 1 := by linarith [hp.1, hp.2.2]
    have hpos : 0 ≤ (Bg * η₁ + max Bc 1 * η₂ + Bct * η₃) * |τ - t| := by positivity
    exact hnorm.trans (mul_le_of_le_one_left hpos hlen)
  change ‖kernelKu lam mu r (fun s ↦ cHat s τ) p - kernelKu lam mu r (fun s ↦ cHat s t) p -
      (τ - t) • kernelKu_t lam mu r cHat cHat_t p t‖ ≤ ε * ‖τ - t‖
  simp only [Real.norm_eq_abs, smul_eq_mul, kernelKu_apply, kernelKu_t_apply]
  rw [show ∀ a₁ a₀ at' k b₁ b₀ bt' : ℝ,
      (a₁ + k * b₁) - (a₀ + k * b₀) - (τ - t) * (at' + k * bt') =
      (a₁ - a₀ - (τ - t) * at') + k * (b₁ - b₀ - (τ - t) * bt') from fun _ _ _ _ _ _ _ ↦ by ring,
    hi_lhs]
  have hy := char_arg_mem_unit hlam hmu hp_m
  have hbd1 : |-(cHat ((lam * p.1 + mu * p.2) / (lam + mu)) τ) / (lam + mu) -
      -(cHat ((lam * p.1 + mu * p.2) / (lam + mu)) t) / (lam + mu) -
      (τ - t) * (-(cHat_t ((lam * p.1 + mu * p.2) / (lam + mu)) t) / (lam + mu))| ≤
      (1 / (lam + mu)) * η₁ * |τ - t| := by
    rw [show -cHat _ τ / (lam + mu) - -cHat _ t / (lam + mu) -
        (τ - t) * (-cHat_t _ t / (lam + mu)) =
      -(cHat _ τ - cHat _ t - (τ - t) * cHat_t _ t) / (lam + mu) by ring,
      abs_div, abs_neg, abs_of_pos hlm]
    calc _ ≤ (η₁ * |τ - t|) / (lam + mu) := div_le_div_of_nonneg_right (hmvt τ hτ hdt1 _ hy) hlm.le
      _ = (1 / (lam + mu)) * η₁ * |τ - t| := by ring
  calc |_ + _| ≤ _ + _ := abs_add_le _ _
    _ ≤ (1 / (lam + mu)) * η₁ * |τ - t| + K₀ * (Bg * η₁ + max Bc 1 * η₂ + Bct * η₃) * |τ - t| := by
        refine add_le_add hbd1 ?_
        rw [abs_mul, abs_div, abs_mul, abs_of_pos hlam, abs_of_pos (mul_pos hmu hlm)]
        exact (mul_le_mul_of_nonneg_left hint_bd (by positivity)).trans_eq (by ring)
    _ = ((1 / (lam + mu) + K₀ * Bg) * η₁ + (K₀ * max Bc 1) * η₂ + (K₀ * Bct) * η₃) * |τ - t| := by
        ring
    _ ≤ (ε / 3 + ε / 3 + ε / 3) * |τ - t| := by
        refine mul_le_mul_of_nonneg_right (add_le_add (add_le_add ?_ ?_) ?_) (abs_nonneg _)
        · have hp1 : 0 < 1 / (lam + mu) + K₀ * Bg + 1 := by positivity
          calc _ = ((1 / (lam + mu) + K₀ * Bg) / (1 / (lam + mu) + K₀ * Bg + 1)) * (ε / 3) := by
                dsimp only [η₁]; field_simp [hp1.ne']
            _ ≤ 1 * (ε / 3) := by gcongr; exact (div_le_one hp1).mpr (by linarith)
            _ = ε / 3 := one_mul _
        · have hp2 : 0 < K₀ * max Bc 1 + 1 := by positivity
          calc _ = ((K₀ * max Bc 1) / (K₀ * max Bc 1 + 1)) * (ε / 3) := by
                dsimp only [η₂]; field_simp [hp2.ne']
            _ ≤ 1 * (ε / 3) := by gcongr; exact (div_le_one hp2).mpr (by linarith)
            _ = ε / 3 := one_mul _
        · have hp3 : 0 < K₀ * (Bct + 1) + 1 := by positivity
          calc _ ≤ (K₀ * Bct / (K₀ * (Bct + 1) + 1)) * (ε / 3) := by
                dsimp only [η₃]; rw [mul_div_assoc']; exact le_of_eq (by ring)
            _ ≤ 1 * (ε / 3) := by
              gcongr; exact (div_le_one hp3).mpr (by nlinarith [show 0 ≤ K₀ by positivity])
            _ = ε / 3 := one_mul _
    _ = ε * |τ - t| := by ring

end TimeDerivativeAndLemma1

end

end

end Papers.arxiv_2505_07353
