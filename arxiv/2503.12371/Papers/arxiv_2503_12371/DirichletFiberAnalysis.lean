module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Stan, "Localization of critical
   points in annular conical sets via the method of Nehari manifold", arXiv:2503.12371,
   https://arxiv.org/abs/2503.12371. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12371.DirichletNehariConditions

import Mathlib.Analysis.Convex.Deriv

/-!
# Radial Fiber Sign Change `(h1)` under Hypotheses `(H1)` and `(H2) ∨ (H3) ∨ (H4)`

This module proves that the Dirichlet energy functional
$$E(u) = \frac{1}{2}|u|_{H_0^1}^2 - \int_0^1 F(u(t)) g(t)\,dt$$
satisfies the radial fiber sign-change condition `(h1)`
(`HasAnnularFiberSignChange (dirichletEnergy f g) dirichletCone r R`, `main.tex`, lines 550–657)
of Andrei Stan, *"Localization of critical points in annular conical sets via the method of Nehari
manifold"* (`arXiv:2503.12371v1`), under `(H1)` and any of the three alternative growth/convexity
hypotheses `(H2)`, `(H3)`, or `(H4)`:
- `strictAntiOn_h_of_H2`: strict anti-monotonicity of
  $\sigma \mapsto 1 - \int_0^1 \frac{f(\sigma v(t))}{\sigma} g(t) v(t)\,dt$ on $[r, R]$
  under `(H2)`;
- `strictAntiOn_h_of_H3`: strict anti-monotonicity of the same scaled quotient on $[r, R]$ under
  `(H3)`;
- `strictConcaveOn_hTilde_of_H4`: strict concavity of
  $\tilde{h}(\sigma) = \sigma - \int_0^1 f(\sigma v(t)) g(t) v(t)\,dt$ on $[r, R]$ under `(H4)`.

## Main declarations

- `Papers.«arxiv-2503.12371».hasAnnularFiberSignChange_dirichletEnergy`.

## Source correspondence

Read against `main.tex` (`arXiv:2503.12371v1`, Section 3):
- Lines 604–609 (Case `(H2)`): `strictAntiOn_h_of_H2`.
- Lines 611–640 (Case `(H3)`): `strictAntiOn_h_of_H3`.
- Lines 643–652 (Case `(H4)`): `strictConcaveOn_hTilde_of_H4`.
- Lines 550–657 (Condition `(h1)`): `hasAnnularFiberSignChange_dirichletEnergy`.

-/

public section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2503_12371

section FiberSignChange

noncomputable section

private lemma val_nonneg_of_proj {v : DirH01} (hvK : v ∈ dirichletCone) (t : ℝ) :
    0 ≤ v.val (projIcc 0 1 zero_le_one t) :=
  val_nonneg_of_mem_dirichletCone hvK _

private lemma val_le_one_of_unit_norm {v : DirH01} (hv1 : ‖v‖ = 1) (t : ℝ) :
    v.val (projIcc 0 1 zero_le_one t) ≤ 1 := by
  have hb := DirH01.abs_val_le v (projIcc 0 1 zero_le_one t)
  rw [hv1] at hb
  exact (le_abs_self _).trans hb

private lemma mem_Icc_unit_of_mem_Ioo_mid {β t : ℝ} (hβ : β ∈ Ioo (0 : ℝ) (1 / 4))
    (ht : t ∈ Ioo β (1 / 2)) : t ∈ Icc (0 : ℝ) 1 :=
  ⟨hβ.1.le.trans ht.1.le, ht.2.le.trans (by norm_num)⟩

private lemma val_ge_harnackWeight_of_mem_Ioo_mid {β t : ℝ} (hβ : β ∈ Ioo (0 : ℝ) (1 / 4))
    (ht : t ∈ Ioo β (1 / 2)) {v : DirH01} (hvK : v ∈ dirichletCone) (hv1 : ‖v‖ = 1) :
    harnackWeight β ≤ v.val (projIcc 0 1 zero_le_one t) :=
  val_ge_harnackWeight_of_unit_cone hvK hv1 hβ (Ioo_subset_Icc_self ht)

private lemma scaled_val_mem_Icc_of_mem_Ioo_mid {r R β σ t : ℝ} (hr : 0 < r)
    (hβ : β ∈ Ioo (0 : ℝ) (1 / 4)) (hσ : σ ∈ Icc r R) (ht : t ∈ Ioo β (1 / 2))
    {v : DirH01} (hvK : v ∈ dirichletCone) (hv1 : ‖v‖ = 1) :
    σ * v.val (projIcc 0 1 zero_le_one t) ∈ Icc (r * harnackWeight β) R := by
  have hφ_pos : 0 < harnackWeight β := harnackWeight_pos_of_mem_Ioo hβ
  have hσ_pos : 0 < σ := hr.trans_le hσ.1
  have hv_ge := val_ge_harnackWeight_of_mem_Ioo_mid hβ ht hvK hv1
  exact ⟨mul_le_mul hσ.1 hv_ge hφ_pos.le hσ_pos.le,
    (mul_le_of_le_one_right hσ_pos.le (val_le_one_of_unit_norm hv1 t)).trans hσ.2⟩

/-- Strict monotonicity of $\sigma \mapsto 1 - \int_0^1 \frac{f(\sigma v(t))}{\sigma} g(t) v(t)\,dt$
on $[r, R]$ under `(H1)` and `(H2)` (`main.tex`, lines 604–609). -/
private lemma strictAntiOn_h_of_H2 {f g : ℝ → ℝ} (h : IsDirichletProblemData f g)
    {r R β : ℝ} (hr : 0 < r) (hβ : β ∈ Ioo (0 : ℝ) (1 / 4))
    (hC_pos : 0 < dirichletWeightIntMid g β) (hH2 : SatisfiesDirichletH2 f R)
    {v : DirH01} (hvK : v ∈ dirichletCone) (hv1 : ‖v‖ = 1) :
    StrictAntiOn (fun σ : ℝ ↦
      1 - ∫ t in Ioo (0 : ℝ) 1,
        (f (σ * v.val (projIcc 0 1 zero_le_one t)) / σ) *
          g t * v.val (projIcc 0 1 zero_le_one t)) (Icc r R) := by
  obtain ⟨θ, hθ_cont, hθ_pos, hθ_le⟩ := hH2
  have hv_nonneg := val_nonneg_of_proj hvK
  have hv_le_one := val_le_one_of_unit_norm hv1
  have hφ_pos : 0 < harnackWeight β := harnackWeight_pos_of_mem_Ioo hβ
  have hφ_lt_one : harnackWeight β < 1 := harnackWeight_lt_one_of_mem_Ioo hβ
  refine strictAntiOn_of_deriv_neg (convex_Icc r R) ?_ fun σ hσ ↦ ?_
  · intro σ hσ
    exact (hasDerivAt_h_scaled h v (hr.trans_le hσ.1).ne').continuousAt.continuousWithinAt
  · rw [interior_Icc] at hσ
    have hσ_pos : 0 < σ := hr.trans hσ.1
    rw [(hasDerivAt_h_scaled h v hσ_pos.ne').deriv]
    refine mul_neg_of_pos_of_neg (one_div_pos.mpr (sq_pos_of_pos hσ_pos)) ?_
    let ψ : ℝ → ℝ := fun t ↦
      (f (σ * v.val (projIcc 0 1 zero_le_one t)) -
        deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) *
          (σ * v.val (projIcc 0 1 zero_le_one t))) *
        g t * v.val (projIcc 0 1 zero_le_one t)
    have hψ_int : IntegrableOn ψ (Ioo (0 : ℝ) 1) := by
      have hint1 := integrableOn_rhs_unit_mul_val h v σ
      have hint2 := (integrableOn_deriv_rhs_unit_mul_val_sq h v σ).const_mul σ
      exact (hint1.sub hint2).congr (Filter.Eventually.of_forall fun t ↦ by
        simp only [Pi.sub_apply]; dsimp only [ψ]; ring)
    have hψ_sym : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ψ t = ψ (1 - t) := by
      intro t ht; dsimp only [ψ]; rw [h.symm_g ht, (hvK.2 t ht).1]
    have hhalf_eq := integral_Ioo_zero_one_eq_two_mul_half hψ_int hψ_sym
    have hsplit := integral_Ioo_zero_half_eq_add
      (hψ_int.mono_set (Ioo_subset_Ioo le_rfl (by norm_num))) hβ.1 (by linarith [hβ.2])
    have hleft_np : ∫ t in Ioo (0 : ℝ) β, ψ t ≤ 0 := by
      refine setIntegral_nonpos measurableSet_Ioo fun t ht ↦ ?_
      have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans (by linarith [hβ.2])⟩
      have harg_mem : σ * v.val (projIcc 0 1 zero_le_one t) ∈ Icc 0 R :=
        ⟨mul_nonneg hσ_pos.le (hv_nonneg t),
          (mul_le_of_le_one_right hσ_pos.le (hv_le_one t)).trans hσ.2.le⟩
      have hθ_nn : 0 ≤ θ (σ * v.val (projIcc 0 1 zero_le_one t)) := by
        rcases eq_or_lt_of_le harg_mem.1 with h0 | hpos
        · have hR_pos : 0 < R := hr.trans (hσ.1.trans hσ.2)
          have hlim : ContinuousWithinAt θ (Ioi 0) 0 :=
            ((hθ_cont 0 ⟨le_rfl, hR_pos.le⟩).mono Ioc_subset_Icc_self).mono_left
              (nhdsWithin_le_of_mem (Ioc_mem_nhdsGT hR_pos))
          have hge := ge_of_tendsto hlim
            (Filter.eventually_of_mem (Ioc_mem_nhdsGT hR_pos) fun x hx ↦ (hθ_pos x hx).le)
          rw [← h0]; exact hge
        · exact (hθ_pos _ ⟨hpos, harg_mem.2⟩).le
      have hdiff_np : f (σ * v.val (projIcc 0 1 zero_le_one t)) -
          deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) *
            (σ * v.val (projIcc 0 1 zero_le_one t)) ≤ 0 := by
        linarith [hθ_le _ harg_mem]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hdiff_np (h.nonneg_g ht01)) (hv_nonneg t)
    have hrφ_le_R : r * harnackWeight β ≤ R :=
      (mul_le_of_le_one_right hr.le hφ_lt_one.le).trans (hσ.1.trans hσ.2).le
    obtain ⟨ξ₀, hξ₀_mem, hξ₀_min⟩ :=
      (isCompact_Icc (a := r * harnackWeight β) (b := R)).exists_isMinOn
        ⟨r * harnackWeight β, le_rfl, hrφ_le_R⟩
        (hθ_cont.mono (Icc_subset_Icc_left (mul_nonneg hr.le hφ_pos.le)))
    have hm_pos : 0 < θ ξ₀ := hθ_pos ξ₀ ⟨mul_pos hr hφ_pos |>.trans_le hξ₀_mem.1, hξ₀_mem.2⟩
    have hmid_lt : ∫ t in Ioo β (1 / 2), ψ t < 0 := by
      have hub : ∫ t in Ioo β (1 / 2), ψ t ≤
          (-θ ξ₀ * harnackWeight β) * dirichletWeightIntMid g β := by
        rw [dirichletWeightIntMid_def, ← MeasureTheory.integral_const_mul]
        refine setIntegral_mono_on (hψ_int.mono_set (Ioo_subset_Ioo hβ.1.le (by norm_num)))
          ((h.integrableOn_g.mono_set (Ioo_subset_Ioo hβ.1.le (by norm_num))).const_mul _)
          measurableSet_Ioo fun t ht ↦ ?_
        have ht01 := mem_Icc_unit_of_mem_Ioo_mid hβ ht
        have hv_ge := val_ge_harnackWeight_of_mem_Ioo_mid hβ ht hvK hv1
        have harg_mem := scaled_val_mem_Icc_of_mem_Ioo_mid hr hβ
          ⟨hσ.1.le, hσ.2.le⟩ ht hvK hv1
        have harg_0R : σ * v.val (projIcc 0 1 zero_le_one t) ∈ Icc 0 R :=
          ⟨(mul_nonneg hr.le hφ_pos.le).trans harg_mem.1, harg_mem.2⟩
        have hθ_ge : θ ξ₀ ≤ θ (σ * v.val (projIcc 0 1 zero_le_one t)) := hξ₀_min harg_mem
        have hdiff_le : f (σ * v.val (projIcc 0 1 zero_le_one t)) -
            deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) *
              (σ * v.val (projIcc 0 1 zero_le_one t)) ≤ -θ ξ₀ := by
          linarith [hθ_le _ harg_0R]
        have h1 : (f (σ * v.val (projIcc 0 1 zero_le_one t)) -
            deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) *
              (σ * v.val (projIcc 0 1 zero_le_one t))) *
            v.val (projIcc 0 1 zero_le_one t) ≤ (-θ ξ₀) * harnackWeight β := by
          nlinarith [hv_ge, hφ_pos, hm_pos]
        have hg_mul := mul_le_mul_of_nonneg_right h1 (h.nonneg_g ht01)
        dsimp only [ψ]
        linarith [show (-θ ξ₀ * harnackWeight β) * g t = (-θ ξ₀) * harnackWeight β * g t by ring,
          show (f (σ * v.val (projIcc 0 1 zero_le_one t)) -
            deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) *
              (σ * v.val (projIcc 0 1 zero_le_one t))) * g t *
            v.val (projIcc 0 1 zero_le_one t) =
            (f (σ * v.val (projIcc 0 1 zero_le_one t)) -
              deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) *
                (σ * v.val (projIcc 0 1 zero_le_one t))) *
              v.val (projIcc 0 1 zero_le_one t) * g t by ring]
      have hneg : (-θ ξ₀ * harnackWeight β) * dirichletWeightIntMid g β < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hm_pos) hφ_pos) hC_pos
      linarith
    change ∫ t in Ioo (0 : ℝ) 1, ψ t < 0
    rw [hhalf_eq, hsplit]
    linarith

/-- Strict monotonicity of $\sigma \mapsto 1 - \int_0^1 \frac{f(\sigma v(t))}{\sigma} g(t) v(t)\,dt$
on $[r, R]$ under `(H1)` and `(H3)` (`main.tex`, lines 611–640). -/
private lemma strictAntiOn_h_of_H3 {f g : ℝ → ℝ} (h : IsDirichletProblemData f g)
    {r R β : ℝ} (hr : 0 < r) (hβ : β ∈ Ioo (0 : ℝ) (1 / 4))
    (hH3 : SatisfiesDirichletH3 f g r R β)
    {v : DirH01} (hvK : v ∈ dirichletCone) (hv1 : ‖v‖ = 1) :
    StrictAntiOn (fun σ : ℝ ↦
      1 - ∫ t in Ioo (0 : ℝ) 1,
        (f (σ * v.val (projIcc 0 1 zero_le_one t)) / σ) *
          g t * v.val (projIcc 0 1 zero_le_one t)) (Icc r R) := by
  obtain ⟨μ, hμ, lam, hlam, hAR, hB_lt⟩ := hH3
  have hv_nonneg := val_nonneg_of_proj hvK
  have hv_le_one := val_le_one_of_unit_norm hv1
  have hφ_pos : 0 < harnackWeight β := harnackWeight_pos_of_mem_Ioo hβ
  refine strictAntiOn_of_deriv_neg (convex_Icc r R) ?_ fun σ hσ ↦ ?_
  · intro σ hσ
    exact (hasDerivAt_h_scaled h v (hr.trans_le hσ.1).ne').continuousAt.continuousWithinAt
  · rw [interior_Icc] at hσ
    have hσ_pos : 0 < σ := hr.trans hσ.1
    rw [(hasDerivAt_h_scaled h v hσ_pos.ne').deriv]
    refine mul_neg_of_pos_of_neg (one_div_pos.mpr (sq_pos_of_pos hσ_pos)) ?_
    let ψ : ℝ → ℝ := fun t ↦
      (f (σ * v.val (projIcc 0 1 zero_le_one t)) -
        deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) *
          (σ * v.val (projIcc 0 1 zero_le_one t))) *
        g t * v.val (projIcc 0 1 zero_le_one t)
    have hψ_int : IntegrableOn ψ (Ioo (0 : ℝ) 1) := by
      have hint1 := integrableOn_rhs_unit_mul_val h v σ
      have hint2 := (integrableOn_deriv_rhs_unit_mul_val_sq h v σ).const_mul σ
      exact (hint1.sub hint2).congr (Filter.Eventually.of_forall fun t ↦ by
        simp only [Pi.sub_apply]; dsimp only [ψ]; ring)
    have hψ_sym : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ψ t = ψ (1 - t) := by
      intro t ht; dsimp only [ψ]; rw [h.symm_g ht, (hvK.2 t ht).1]
    have hhalf_eq := integral_Ioo_zero_one_eq_two_mul_half hψ_int hψ_sym
    let Bset : Set ℝ := {t : ℝ | σ * v.val (projIcc 0 1 zero_le_one t) ≤ r * harnackWeight β}
    have hB_meas : MeasurableSet Bset :=
      measurableSet_le (measurable_const.mul (v.val.continuous.comp continuous_projIcc).measurable)
        measurable_const
    have hsplit_B := integral_add_compl hB_meas
      (hψ_int.mono_set (Ioo_subset_Ioo le_rfl (by norm_num : (1 : ℝ) / 2 ≤ 1)))
    have hB_sub : Ioo (0 : ℝ) (1 / 2) ∩ Bset ⊆ Ioo (0 : ℝ) β := by
      intro t ⟨ht, htB⟩
      refine ⟨ht.1, ?_⟩
      by_contra! hge
      have hv_ge := val_ge_harnackWeight_of_unit_cone hvK hv1 hβ ⟨hge, ht.2.le⟩
      have hgt : r * harnackWeight β < σ * v.val (projIcc 0 1 zero_le_one t) :=
        mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hσ.1 hv_ge hr.le (hφ_pos.trans_le hv_ge)
      linarith [show σ * v.val (projIcc 0 1 zero_le_one t) ≤ r * harnackWeight β from htB]
    have hmid_sub : Ioo β (1 / 2) ⊆ Ioo (0 : ℝ) (1 / 2) ∩ Bsetᶜ := by
      intro t ht
      refine ⟨⟨hβ.1.trans ht.1, ht.2⟩, ?_⟩
      intro htB
      have hv_ge := val_ge_harnackWeight_of_unit_cone hvK hv1 hβ (Ioo_subset_Icc_self ht)
      have hgt : r * harnackWeight β < σ * v.val (projIcc 0 1 zero_le_one t) :=
        mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hσ.1 hv_ge hr.le (hφ_pos.trans_le hv_ge)
      linarith [show σ * v.val (projIcc 0 1 zero_le_one t) ≤ r * harnackWeight β from htB]
    have hderiv_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ deriv f x := by
      intro x hx
      have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t) - f x)) (𝓝[>] 0) (𝓝 (deriv f x)) :=
        (h.differentiable_f x).hasDerivAt.tendsto_slope_zero.mono_left
          (nhdsWithin_mono 0 fun _ (ht : 0 < _) ↦ ne_of_gt ht)
      refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
      rw [smul_eq_mul, inv_mul_eq_div]
      have hxt : x + t ∈ Ici (0 : ℝ) := by change (0 : ℝ) ≤ x + t; linarith
      exact div_nonneg (sub_nonneg.mpr (h.monotoneOn_f hx hxt (by linarith))) ht.le
    have hB_ub : ∫ t in Ioo (0 : ℝ) (1 / 2) ∩ Bset, ψ t ≤
        (1 / σ) * dirichletWeightIntLeft g β * f (r * harnackWeight β) * (r * harnackWeight β) := by
      have hstep1 : ∫ t in Ioo (0 : ℝ) (1 / 2) ∩ Bset, ψ t ≤
          ∫ t in Ioo (0 : ℝ) (1 / 2) ∩ Bset,
            ((1 / σ) * f (r * harnackWeight β) * (r * harnackWeight β)) * g t := by
        refine setIntegral_mono_on
          ((hψ_int.mono_set (Ioo_subset_Ioo le_rfl (by norm_num))).mono_set inter_subset_left)
          ((h.integrableOn_g.mono_set (Ioo_subset_Ioo le_rfl (by norm_num))).mono_set
            inter_subset_left |>.const_mul _)
          ((measurableSet_Ioo).inter hB_meas) fun t ⟨ht, htB⟩ ↦ ?_
        have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans (by norm_num)⟩
        have hg_nn := h.nonneg_g ht01
        have hv_nn := hv_nonneg t
        have hσv_nn : 0 ≤ σ * v.val (projIcc 0 1 zero_le_one t) := mul_nonneg hσ_pos.le hv_nn
        have hd_nn := hderiv_nn _ hσv_nn
        have hf_le : f (σ * v.val (projIcc 0 1 zero_le_one t)) ≤ f (r * harnackWeight β) :=
          h.monotoneOn_f hσv_nn (mul_nonneg hr.le hφ_pos.le) htB
        have h1 : f (σ * v.val (projIcc 0 1 zero_le_one t)) -
            deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) *
              (σ * v.val (projIcc 0 1 zero_le_one t)) ≤ f (r * harnackWeight β) := by
          nlinarith
        have h2 : (f (σ * v.val (projIcc 0 1 zero_le_one t)) -
            deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) *
              (σ * v.val (projIcc 0 1 zero_le_one t))) *
            v.val (projIcc 0 1 zero_le_one t) ≤
            (1 / σ) * f (r * harnackWeight β) * (r * harnackWeight β) := by
          have hσv_le : σ * v.val (projIcc 0 1 zero_le_one t) ≤ r * harnackWeight β := htB
          have hf_nn : 0 ≤ f (r * harnackWeight β) := h.nonneg_f (mul_nonneg hr.le hφ_pos.le)
          have hmul1 : (f (σ * v.val (projIcc 0 1 zero_le_one t)) -
              deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) *
                (σ * v.val (projIcc 0 1 zero_le_one t))) *
              v.val (projIcc 0 1 zero_le_one t) ≤
              f (r * harnackWeight β) * v.val (projIcc 0 1 zero_le_one t) :=
            mul_le_mul_of_nonneg_right h1 hv_nn
          have hmul2 : f (r * harnackWeight β) * v.val (projIcc 0 1 zero_le_one t) ≤
              (1 / σ) * f (r * harnackWeight β) * (r * harnackWeight β) := by
            have hvt_bound : v.val (projIcc 0 1 zero_le_one t) ≤
                (1 / σ) * (r * harnackWeight β) := by
              rw [one_div, inv_mul_eq_div, le_div_iff₀' hσ_pos]
              exact hσv_le
            calc
              f (r * harnackWeight β) * v.val (projIcc 0 1 zero_le_one t) ≤
                  f (r * harnackWeight β) * ((1 / σ) * (r * harnackWeight β)) :=
                mul_le_mul_of_nonneg_left hvt_bound hf_nn
              _ = (1 / σ) * f (r * harnackWeight β) * (r * harnackWeight β) := by ring
          exact hmul1.trans hmul2
        have hg_mul := mul_le_mul_of_nonneg_right h2 hg_nn
        dsimp only [ψ]
        linarith [show (1 / σ) * f (r * harnackWeight β) * (r * harnackWeight β) * g t =
            ((1 / σ) * f (r * harnackWeight β) * (r * harnackWeight β)) * g t by ring,
          show (f (σ * v.val (projIcc 0 1 zero_le_one t)) -
            deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) *
              (σ * v.val (projIcc 0 1 zero_le_one t))) * g t *
            v.val (projIcc 0 1 zero_le_one t) =
            (f (σ * v.val (projIcc 0 1 zero_le_one t)) -
              deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) *
                (σ * v.val (projIcc 0 1 zero_le_one t))) *
              v.val (projIcc 0 1 zero_le_one t) * g t by ring]
      have hstep2 : ∫ t in Ioo (0 : ℝ) (1 / 2) ∩ Bset, g t ≤ dirichletWeightIntLeft g β := by
        rw [dirichletWeightIntLeft_def]
        exact setIntegral_mono_set
          (h.integrableOn_g.mono_set (Ioo_subset_Ioo le_rfl (by linarith [hβ.2])))
          (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
            h.nonneg_g ⟨ht.1.le, ht.2.le.trans (by linarith [hβ.2])⟩)
          (Eventually.of_forall hB_sub)
      have hc_nn : 0 ≤ (1 / σ) * f (r * harnackWeight β) * (r * harnackWeight β) :=
        mul_nonneg (mul_nonneg (one_div_nonneg.mpr hσ_pos.le)
          (h.nonneg_f (mul_nonneg hr.le hφ_pos.le))) (mul_nonneg hr.le hφ_pos.le)
      calc
        ∫ t in Ioo (0 : ℝ) (1 / 2) ∩ Bset, ψ t ≤
            ∫ t in Ioo (0 : ℝ) (1 / 2) ∩ Bset,
              ((1 / σ) * f (r * harnackWeight β) * (r * harnackWeight β)) * g t := hstep1
        _ = ((1 / σ) * f (r * harnackWeight β) * (r * harnackWeight β)) *
            ∫ t in Ioo (0 : ℝ) (1 / 2) ∩ Bset, g t := by
          rw [MeasureTheory.integral_const_mul]
        _ ≤ ((1 / σ) * f (r * harnackWeight β) * (r * harnackWeight β)) *
            dirichletWeightIntLeft g β :=
          mul_le_mul_of_nonneg_left hstep2 hc_nn
        _ = (1 / σ) * dirichletWeightIntLeft g β * f (r * harnackWeight β) *
            (r * harnackWeight β) := by ring
    have h1_sub_inv_pos : 0 < 1 - 1 / μ := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hμ)).mpr hμ)
    have hBc_ub : ∫ t in Ioo (0 : ℝ) (1 / 2) ∩ Bsetᶜ, ψ t ≤
        -((1 / σ) * lam * dirichletWeightIntMid g β * (1 - 1 / μ) *
          (r * harnackWeight β) ^ 2) := by
      have hnonpos_Bc : ∀ t ∈ Ioo (0 : ℝ) (1 / 2) ∩ Bsetᶜ, ψ t ≤ 0 := by
        intro t ⟨ht, htBc⟩
        have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans (by norm_num)⟩
        have hgt : r * harnackWeight β < σ * v.val (projIcc 0 1 zero_le_one t) := not_le.mp htBc
        have harg_mem : σ * v.val (projIcc 0 1 zero_le_one t) ∈ Icc (r * harnackWeight β) R :=
          ⟨hgt.le, (mul_le_of_le_one_right hσ_pos.le (hv_le_one t)).trans hσ.2.le⟩
        obtain ⟨hAR1, hAR2⟩ := hAR _ harg_mem
        have hf_nn : 0 ≤ f (σ * v.val (projIcc 0 1 zero_le_one t)) :=
          h.nonneg_f ((mul_nonneg hr.le hφ_pos.le).trans harg_mem.1)
        have hdiff_np : f (σ * v.val (projIcc 0 1 zero_le_one t)) -
            deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) *
              (σ * v.val (projIcc 0 1 zero_le_one t)) ≤ 0 := by
          nlinarith
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hdiff_np (h.nonneg_g ht01)) (hv_nonneg t)
      have hset_mono : ∫ t in Ioo (0 : ℝ) (1 / 2) ∩ Bsetᶜ, ψ t ≤
          ∫ t in Ioo β (1 / 2), ψ t := by
        have hneg_mono := setIntegral_mono_set
          (((hψ_int.mono_set (Ioo_subset_Ioo le_rfl (by norm_num : (1 : ℝ) / 2 ≤ 1))).mono_set
            inter_subset_left).neg)
          (ae_restrict_of_forall_mem ((measurableSet_Ioo).inter hB_meas.compl) fun t hm ↦
            neg_nonneg.mpr (hnonpos_Bc t hm))
          (Eventually.of_forall hmid_sub)
        simp only [Pi.neg_apply, MeasureTheory.integral_neg] at hneg_mono
        linarith
      have hmid_ub : ∫ t in Ioo β (1 / 2), ψ t ≤
          ∫ t in Ioo β (1 / 2),
            (-((1 / σ) * lam * (1 - 1 / μ) * (r * harnackWeight β) ^ 2)) * g t := by
        refine setIntegral_mono_on
          (hψ_int.mono_set (Ioo_subset_Ioo hβ.1.le (by norm_num)))
          ((h.integrableOn_g.mono_set (Ioo_subset_Ioo hβ.1.le (by norm_num))).const_mul _)
          measurableSet_Ioo fun t ht ↦ ?_
        have ht01 := mem_Icc_unit_of_mem_Ioo_mid hβ ht
        have hv_ge := val_ge_harnackWeight_of_mem_Ioo_mid hβ ht hvK hv1
        have harg_mem := scaled_val_mem_Icc_of_mem_Ioo_mid hr hβ
          ⟨hσ.1.le, hσ.2.le⟩ ht hvK hv1
        obtain ⟨hAR1, hAR2⟩ := hAR _ harg_mem
        have h1 : f (σ * v.val (projIcc 0 1 zero_le_one t)) -
            deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) *
              (σ * v.val (projIcc 0 1 zero_le_one t)) ≤
            -(1 - 1 / μ) * (deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) *
              (σ * v.val (projIcc 0 1 zero_le_one t))) := by
          have hdiv : f (σ * v.val (projIcc 0 1 zero_le_one t)) ≤
              (1 / μ) * (deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) *
                (σ * v.val (projIcc 0 1 zero_le_one t))) := by
            rw [one_div, inv_mul_eq_div, le_div_iff₀' (zero_lt_one.trans hμ)]
            linarith
          linarith
        have h2 : (f (σ * v.val (projIcc 0 1 zero_le_one t)) -
            deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) *
              (σ * v.val (projIcc 0 1 zero_le_one t))) *
            v.val (projIcc 0 1 zero_le_one t) ≤
            -((1 / σ) * lam * (1 - 1 / μ) * (r * harnackWeight β) ^ 2) := by
          have hv_nn := hv_nonneg t
          have hmul1 : (f (σ * v.val (projIcc 0 1 zero_le_one t)) -
              deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) *
                (σ * v.val (projIcc 0 1 zero_le_one t))) *
              v.val (projIcc 0 1 zero_le_one t) ≤
              (-(1 - 1 / μ) * (deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) *
                (σ * v.val (projIcc 0 1 zero_le_one t)))) *
                v.val (projIcc 0 1 zero_le_one t) :=
            mul_le_mul_of_nonneg_right h1 hv_nn
          have hσv_ge : r * harnackWeight β ≤ σ * v.val (projIcc 0 1 zero_le_one t) :=
            harg_mem.1
          have hsq_ge : (r * harnackWeight β) ^ 2 ≤
              (σ * v.val (projIcc 0 1 zero_le_one t)) ^ 2 := by
            nlinarith [mul_nonneg hr.le hφ_pos.le]
          have hprod_ge : lam * (r * harnackWeight β) ^ 2 ≤
              deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) *
                (σ * v.val (projIcc 0 1 zero_le_one t)) ^ 2 := by
            nlinarith [sq_nonneg (r * harnackWeight β), hAR2, hlam]
          have hdiv_σ : (1 / σ) * (lam * (r * harnackWeight β) ^ 2) ≤
              (1 / σ) * (deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) *
                (σ * v.val (projIcc 0 1 zero_le_one t)) ^ 2) :=
            mul_le_mul_of_nonneg_left hprod_ge (one_div_nonneg.mpr hσ_pos.le)
          have hident : (1 / σ) * (deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) *
              (σ * v.val (projIcc 0 1 zero_le_one t)) ^ 2) =
              deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) *
                (σ * v.val (projIcc 0 1 zero_le_one t)) *
                v.val (projIcc 0 1 zero_le_one t) := by
            field_simp [hσ_pos.ne']
          rw [hident] at hdiv_σ
          nlinarith [h1_sub_inv_pos]
        have hg_mul := mul_le_mul_of_nonneg_right h2 (h.nonneg_g ht01)
        dsimp only [ψ]
        linarith [show -((1 / σ) * lam * (1 - 1 / μ) * (r * harnackWeight β) ^ 2) * g t =
            (-((1 / σ) * lam * (1 - 1 / μ) * (r * harnackWeight β) ^ 2)) * g t by ring,
          show (f (σ * v.val (projIcc 0 1 zero_le_one t)) -
            deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) *
              (σ * v.val (projIcc 0 1 zero_le_one t))) * g t *
            v.val (projIcc 0 1 zero_le_one t) =
            (f (σ * v.val (projIcc 0 1 zero_le_one t)) -
              deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) *
                (σ * v.val (projIcc 0 1 zero_le_one t))) *
              v.val (projIcc 0 1 zero_le_one t) * g t by ring]
      calc
        ∫ t in Ioo (0 : ℝ) (1 / 2) ∩ Bsetᶜ, ψ t ≤ ∫ t in Ioo β (1 / 2), ψ t := hset_mono
        _ ≤ ∫ t in Ioo β (1 / 2),
            (-((1 / σ) * lam * (1 - 1 / μ) * (r * harnackWeight β) ^ 2)) * g t := hmid_ub
        _ = (-((1 / σ) * lam * (1 - 1 / μ) * (r * harnackWeight β) ^ 2)) *
            dirichletWeightIntMid g β := by
          rw [MeasureTheory.integral_const_mul, dirichletWeightIntMid_def]
        _ = -((1 / σ) * lam * dirichletWeightIntMid g β * (1 - 1 / μ) *
            (r * harnackWeight β) ^ 2) := by ring
    have hcomb_neg : (1 / σ) * dirichletWeightIntLeft g β * f (r * harnackWeight β) *
        (r * harnackWeight β) -
        (1 / σ) * lam * dirichletWeightIntMid g β * (1 - 1 / μ) *
          (r * harnackWeight β) ^ 2 < 0 := by
      have hfactor : (1 / σ) * (r * harnackWeight β) *
          (dirichletWeightIntLeft g β * f (r * harnackWeight β) -
            lam * dirichletWeightIntMid g β * (1 - 1 / μ) * (r * harnackWeight β)) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos (one_div_pos.mpr hσ_pos) (mul_pos hr hφ_pos))
          (sub_neg.mpr hB_lt)
      linarith [show (1 / σ) * (r * harnackWeight β) *
          (dirichletWeightIntLeft g β * f (r * harnackWeight β) -
            lam * dirichletWeightIntMid g β * (1 - 1 / μ) * (r * harnackWeight β)) =
          (1 / σ) * dirichletWeightIntLeft g β * f (r * harnackWeight β) *
            (r * harnackWeight β) -
          (1 / σ) * lam * dirichletWeightIntMid g β * (1 - 1 / μ) *
            (r * harnackWeight β) ^ 2 by ring]
    change ∫ t in Ioo (0 : ℝ) 1, ψ t < 0
    rw [hhalf_eq, ← hsplit_B, Measure.restrict_restrict hB_meas,
      Measure.restrict_restrict hB_meas.compl, inter_comm Bset, inter_comm Bsetᶜ]
    linarith

/-- Strict concavity of $\tilde{h}(\sigma) = \sigma - \int_0^1 f(\sigma v(t)) g(t) v(t)\,dt$ on
$[r, R]$ under `(H1)` and `(H4)` (`main.tex`, lines 643–652). -/
private lemma strictConcaveOn_hTilde_of_H4 {f g : ℝ → ℝ} (h : IsDirichletProblemData f g)
    {r R β : ℝ} (hr : 0 < r) (hrR : r < R) (hβ : β ∈ Ioo (0 : ℝ) (1 / 4))
    (hC_pos : 0 < dirichletWeightIntMid g β) (hH4 : SatisfiesDirichletH4 f g r R β)
    {v : DirH01} (hvK : v ∈ dirichletCone) (hv1 : ‖v‖ = 1) :
    StrictConcaveOn ℝ (Icc r R) (fun σ : ℝ ↦
      σ - ∫ t in Ioo (0 : ℝ) 1,
        f (σ * v.val (projIcc 0 1 zero_le_one t)) * g t * v.val (projIcc 0 1 zero_le_one t)) := by
  obtain ⟨hg_zero, hf_C2, ⟨M, hM_pos, hM_le⟩, _⟩ := hH4
  have hv_nonneg := val_nonneg_of_proj hvK
  have hv_le_one := val_le_one_of_unit_norm hv1
  have hφ_pos : 0 < harnackWeight β := harnackWeight_pos_of_mem_Ioo hβ
  have hφ_lt_one : harnackWeight β < 1 := harnackWeight_lt_one_of_mem_Ioo hβ
  have hβ_half : β < 1 / 2 := by linarith [hβ.2]
  have h_eq_mid : ∀ σ : ℝ,
      σ - ∫ t in Ioo (0 : ℝ) 1,
        f (σ * v.val (projIcc 0 1 zero_le_one t)) * g t * v.val (projIcc 0 1 zero_le_one t) =
      σ - 2 * ∫ t in Ioo β (1 / 2),
        f (σ * v.val (projIcc 0 1 zero_le_one t)) * g t * v.val (projIcc 0 1 zero_le_one t) := by
    intro σ
    let ψ : ℝ → ℝ := fun t ↦
      f (σ * v.val (projIcc 0 1 zero_le_one t)) * g t * v.val (projIcc 0 1 zero_le_one t)
    have hψ_int : IntegrableOn ψ (Ioo (0 : ℝ) 1) := integrableOn_rhs_unit_mul_val h v σ
    have hψ_sym : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ψ t = ψ (1 - t) := by
      intro t ht; dsimp only [ψ]; rw [h.symm_g ht, (hvK.2 t ht).1]
    have hhalf := integral_Ioo_zero_one_eq_two_mul_half hψ_int hψ_sym
    have hsplit := integral_Ioo_zero_half_eq_add
      (hψ_int.mono_set (Ioo_subset_Ioo le_rfl (by norm_num))) hβ.1 hβ_half
    have hleft_zero : ∫ t in Ioo (0 : ℝ) β, ψ t = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      dsimp only [ψ]; rw [hg_zero t (Ioo_subset_Icc_self ht)]; ring
    change σ - ∫ t in Ioo (0 : ℝ) 1, ψ t = σ - 2 * ∫ t in Ioo β (1 / 2), ψ t
    rw [hhalf, hsplit, hleft_zero, zero_add]
  have h_deriv1 : ∀ σ ∈ Ioo r R,
      HasDerivAt (fun s : ℝ ↦
        s - 2 * ∫ t in Ioo β (1 / 2),
          f (s * v.val (projIcc 0 1 zero_le_one t)) * g t * v.val (projIcc 0 1 zero_le_one t))
        (1 - 2 * ∫ t in Ioo β (1 / 2),
          deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) * g t *
            (v.val (projIcc 0 1 zero_le_one t)) ^ 2) σ := by
    intro σ hσ
    have h1 : HasDerivAt (fun s : ℝ ↦
        s - ∫ t in Ioo (0 : ℝ) 1,
          f (s * v.val (projIcc 0 1 zero_le_one t)) * g t * v.val (projIcc 0 1 zero_le_one t))
        (1 - ∫ t in Ioo (0 : ℝ) 1,
          deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) * g t *
            (v.val (projIcc 0 1 zero_le_one t)) ^ 2) σ :=
      (hasDerivAt_id' σ).sub (hasDerivAt_scaled_rhs_integral h v σ)
    have hfun : (fun s : ℝ ↦ s - ∫ t in Ioo (0 : ℝ) 1,
        f (s * v.val (projIcc 0 1 zero_le_one t)) * g t * v.val (projIcc 0 1 zero_le_one t)) =
        fun s : ℝ ↦ s - 2 * ∫ t in Ioo β (1 / 2),
          f (s * v.val (projIcc 0 1 zero_le_one t)) * g t * v.val (projIcc 0 1 zero_le_one t) :=
      funext h_eq_mid
    rw [hfun] at h1
    refine h1.congr_deriv ?_
    let φ₁ : ℝ → ℝ := fun t ↦
      deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) * g t *
        (v.val (projIcc 0 1 zero_le_one t)) ^ 2
    have hφ₁_int := integrableOn_deriv_rhs_unit_mul_val_sq h v σ
    have hφ₁_sym : ∀ t ∈ Icc (0 : ℝ) (1 / 2), φ₁ t = φ₁ (1 - t) := by
      intro t ht; dsimp only [φ₁]; rw [h.symm_g ht, (hvK.2 t ht).1]
    have hhalf := integral_Ioo_zero_one_eq_two_mul_half hφ₁_int hφ₁_sym
    have hsplit := integral_Ioo_zero_half_eq_add
      (hφ₁_int.mono_set (Ioo_subset_Ioo le_rfl (by norm_num))) hβ.1 hβ_half
    have hleft_zero : ∫ t in Ioo (0 : ℝ) β, φ₁ t = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      dsimp only [φ₁]; rw [hg_zero t (Ioo_subset_Icc_self ht)]; ring
    change 1 - ∫ t in Ioo (0 : ℝ) 1, φ₁ t = 1 - 2 * ∫ t in Ioo β (1 / 2), φ₁ t
    rw [hhalf, hsplit, hleft_zero, zero_add]
  have hf'_cd : ∀ x ∈ Ioo (r * harnackWeight β) R, ContDiffAt ℝ 1 (deriv f) x := by
    intro x hx
    have hcx : ContDiffAt ℝ 2 f x := hf_C2.contDiffAt (Icc_mem_nhds hx.1 hx.2)
    exact show ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ f y 1) x from
      (hcx.fderiv_right_succ).clm_apply contDiffAt_const
  have hf''_cont : ContinuousOn (deriv (deriv f)) (Ioo (r * harnackWeight β) R) := by
    intro x hx
    have hcd2 : ContDiffAt ℝ 0 (deriv (deriv f)) x :=
      show ContDiffAt ℝ 0 (fun y ↦ fderiv ℝ (deriv f) y 1) x from
        ((hf'_cd x hx).fderiv_right_succ).clm_apply contDiffAt_const
    exact hcd2.continuousAt.continuousWithinAt
  have hf''_hasDeriv : ∀ x ∈ Ioo (r * harnackWeight β) R,
      HasDerivAt (deriv f) (deriv (deriv f) x) x := fun x hx ↦
    ((hf'_cd x hx).differentiableAt one_ne_zero).hasDerivAt
  have h_deriv2 : ∀ σ ∈ Ioo r R,
      HasDerivAt (fun s : ℝ ↦ 1 - 2 * ∫ t in Ioo β (1 / 2),
        deriv f (s * v.val (projIcc 0 1 zero_le_one t)) * g t *
          (v.val (projIcc 0 1 zero_le_one t)) ^ 2)
        (-2 * ∫ t in Ioo β (1 / 2),
          deriv (deriv f) (σ * v.val (projIcc 0 1 zero_le_one t)) * g t *
            (v.val (projIcc 0 1 zero_le_one t)) ^ 3) σ := by
    intro σ hσ
    have hσ_pos : 0 < σ := hr.trans hσ.1
    suffices hJ : HasDerivAt
        (fun s : ℝ ↦ ∫ t in Ioo β (1 / 2),
          deriv f (s * v.val (projIcc 0 1 zero_le_one t)) * g t *
            (v.val (projIcc 0 1 zero_le_one t)) ^ 2)
        (∫ t in Ioo β (1 / 2),
          deriv (deriv f) (σ * v.val (projIcc 0 1 zero_le_one t)) * g t *
            (v.val (projIcc 0 1 zero_le_one t)) ^ 3) σ by
      have hsub := (hasDerivAt_const σ (1 : ℝ)).sub (hJ.const_mul 2)
      refine hsub.congr_deriv ?_
      ring
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    set IgMid : ℝ := dirichletWeightIntMid g β
    have hIgMid_nn : 0 ≤ IgMid := setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      h.nonneg_g ⟨hβ.1.le.trans ht.1.le, ht.2.le.trans (by norm_num)⟩
    set Cg : ℝ := IgMid + 1
    have hCg : 0 < Cg := by positivity
    set a₀ : ℝ := (r + σ) / 2 * harnackWeight β
    set b₀ : ℝ := (σ + R) / 2
    have ha₀_gt : r * harnackWeight β < a₀ := by
      dsimp only [a₀]; nlinarith [hσ.1, hφ_pos]
    have hb₀_lt : b₀ < R := by dsimp only [b₀]; linarith [hσ.2]
    have ha₀_le_b₀ : a₀ ≤ b₀ := by
      dsimp only [a₀, b₀]
      have h1 : (r + σ) / 2 ≤ (σ + R) / 2 := by linarith [hσ.1, hσ.2]
      nlinarith [hφ_pos, hφ_lt_one]
    have huc : UniformContinuousOn (deriv (deriv f)) (Icc a₀ b₀) :=
      isCompact_Icc.uniformContinuousOn_of_continuous
        (hf''_cont.mono (Icc_subset_Ioo ha₀_gt hb₀_lt))
    obtain ⟨δ₀, hδ₀, hmod⟩ := Metric.uniformContinuousOn_iff.mp huc (c / Cg) (div_pos hc hCg)
    set δ₁ : ℝ := min ((σ - r) / 2) ((R - σ) / 2)
    have hδ₁_pos : 0 < δ₁ := lt_min (by linarith [hσ.1]) (by linarith [hσ.2])
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hδ₁_pos hδ₀)] with k hk
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hk
    have hk1 : |k| < δ₁ := lt_of_lt_of_le hk (min_le_left _ _)
    have hkδ : |k| < δ₀ := lt_of_lt_of_le hk (min_le_right _ _)
    have hσk_mem : σ + k ∈ Icc ((r + σ) / 2) ((σ + R) / 2) := by
      have h1 : -δ₁ < k ∧ k < δ₁ := abs_lt.mp hk1
      have h2 : δ₁ ≤ (σ - r) / 2 := min_le_left _ _
      have h3 : δ₁ ≤ (R - σ) / 2 := min_le_right _ _
      exact ⟨by linarith, by linarith⟩
    have hint_mid_int : ∀ s : ℝ, IntegrableOn (fun t : ℝ ↦
        deriv f (s * v.val (projIcc 0 1 zero_le_one t)) * g t *
          (v.val (projIcc 0 1 zero_le_one t)) ^ 2) (Ioo β (1 / 2)) := fun s ↦
      (integrableOn_deriv_rhs_unit_mul_val_sq h v s).mono_set
        (Ioo_subset_Ioo hβ.1.le (by norm_num))
    have hint2_int : IntegrableOn (fun t : ℝ ↦
        deriv (deriv f) (σ * v.val (projIcc 0 1 zero_le_one t)) * g t *
          (v.val (projIcc 0 1 zero_le_one t)) ^ 3) (Ioo β (1 / 2)) := by
      have hcont_f2 : ContinuousOn (fun t : ℝ ↦
          deriv (deriv f) (σ * v.val (projIcc 0 1 zero_le_one t)) *
            (v.val (projIcc 0 1 zero_le_one t)) ^ 3) (Icc β (1 / 2)) := by
        refine ContinuousOn.mul ?_
          ((v.val.continuous.comp continuous_projIcc).pow 3).continuousOn
        refine hf''_cont.comp
          (continuous_const.mul (v.val.continuous.comp continuous_projIcc)).continuousOn
          fun t ht ↦ ?_
        have hv_ge := val_ge_harnackWeight_of_unit_cone hvK hv1 hβ ht
        exact ⟨mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hσ.1 hv_ge hr.le (hφ_pos.trans_le hv_ge),
          (mul_le_of_le_one_right hσ_pos.le (hv_le_one t)).trans_lt hσ.2⟩
      obtain ⟨C₂, hC₂⟩ :=
        (isCompact_Icc (a := β) (b := 1 / 2)).exists_bound_of_continuousOn hcont_f2
      have hrew : (fun t : ℝ ↦
          deriv (deriv f) (σ * v.val (projIcc 0 1 zero_le_one t)) * g t *
            (v.val (projIcc 0 1 zero_le_one t)) ^ 3) =
          fun t : ℝ ↦
            (deriv (deriv f) (σ * v.val (projIcc 0 1 zero_le_one t)) *
              (v.val (projIcc 0 1 zero_le_one t)) ^ 3) * g t := by ext t; ring
      rw [hrew]
      refine (h.integrableOn_g.mono_set (Ioo_subset_Ioo hβ.1.le (by norm_num))).bdd_mul
        (c := max |C₂| 0) ((hcont_f2.aestronglyMeasurable measurableSet_Icc).mono_set
          Ioo_subset_Icc_self) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs]
      exact ((hC₂ t (Ioo_subset_Icc_self ht)).trans (le_abs_self C₂)).trans (le_max_left _ _)
    have hint_sub1 := MeasureTheory.integral_sub (hint_mid_int (σ + k)) (hint_mid_int σ)
    have hint_sub2 := MeasureTheory.integral_sub
      ((hint_mid_int (σ + k)).sub (hint_mid_int σ)) (hint2_int.const_mul k)
    simp only [Pi.sub_apply] at hint_sub2
    have hdiff_eq :
        (∫ t in Ioo β (1 / 2),
          deriv f ((σ + k) * v.val (projIcc 0 1 zero_le_one t)) * g t *
            (v.val (projIcc 0 1 zero_le_one t)) ^ 2) -
        (∫ t in Ioo β (1 / 2),
          deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) * g t *
            (v.val (projIcc 0 1 zero_le_one t)) ^ 2) -
        k • (∫ t in Ioo β (1 / 2),
          deriv (deriv f) (σ * v.val (projIcc 0 1 zero_le_one t)) * g t *
            (v.val (projIcc 0 1 zero_le_one t)) ^ 3) =
        ∫ t in Ioo β (1 / 2),
          ((deriv f ((σ + k) * v.val (projIcc 0 1 zero_le_one t)) * g t *
              (v.val (projIcc 0 1 zero_le_one t)) ^ 2 -
            deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) * g t *
              (v.val (projIcc 0 1 zero_le_one t)) ^ 2) -
            k * (deriv (deriv f) (σ * v.val (projIcc 0 1 zero_le_one t)) * g t *
              (v.val (projIcc 0 1 zero_le_one t)) ^ 3)) := by
      rw [smul_eq_mul, ← hint_sub1, ← MeasureTheory.integral_const_mul, ← hint_sub2]
    rw [hdiff_eq, Real.norm_eq_abs, Real.norm_eq_abs]
    have hpt : ∀ t ∈ Ioo β (1 / 2),
        |(deriv f ((σ + k) * v.val (projIcc 0 1 zero_le_one t)) * g t *
            (v.val (projIcc 0 1 zero_le_one t)) ^ 2 -
          deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) * g t *
            (v.val (projIcc 0 1 zero_le_one t)) ^ 2) -
          k * (deriv (deriv f) (σ * v.val (projIcc 0 1 zero_le_one t)) * g t *
            (v.val (projIcc 0 1 zero_le_one t)) ^ 3)| ≤
          ((c / Cg) * |k|) * g t := by
      intro t ht
      have ht01 := mem_Icc_unit_of_mem_Ioo_mid hβ ht
      set vt : ℝ := v.val (projIcc 0 1 zero_le_one t)
      have hvt_ge := val_ge_harnackWeight_of_mem_Ioo_mid hβ ht hvK hv1
      have hvt_le1 : vt ≤ 1 := hv_le_one t
      have hvt_nn : 0 ≤ vt := hv_nonneg t
      set x₀ : ℝ := σ * vt
      set δx : ℝ := k * vt
      have hx₀_ab : x₀ ∈ Icc a₀ b₀ := by
        have h1 : a₀ ≤ x₀ := mul_le_mul (by linarith [hσ.1]) hvt_ge hφ_pos.le (by linarith [hr])
        have h2 : x₀ ≤ b₀ :=
          (mul_le_of_le_one_right hσ_pos.le hvt_le1).trans (by dsimp only [b₀]; linarith [hσ.2])
        exact ⟨h1, h2⟩
      have hx₁_ab : x₀ + δx ∈ Icc a₀ b₀ := by
        have harg : x₀ + δx = (σ + k) * vt := by dsimp only [x₀, δx]; ring
        rw [harg]
        have hσk_pos : 0 < σ + k := by linarith [hr, hσk_mem.1]
        have h1 : a₀ ≤ (σ + k) * vt :=
          mul_le_mul hσk_mem.1 hvt_ge hφ_pos.le (by linarith [hr])
        have h2 : (σ + k) * vt ≤ b₀ :=
          (mul_le_of_le_one_right hσk_pos.le hvt_le1).trans hσk_mem.2
        exact ⟨h1, h2⟩
      have hseg_sub : segment ℝ x₀ (x₀ + δx) ⊆ Ioo (r * harnackWeight β) R :=
        ((convex_Icc a₀ b₀).segment_subset hx₀_ab hx₁_ab).trans (Icc_subset_Ioo ha₀_gt hb₀_lt)
      have hmvt : |deriv f (x₀ + δx) - deriv f x₀ - deriv (deriv f) x₀ * δx| ≤
          (c / Cg) * |δx| := by
        have hbnd : ∀ s ∈ segment ℝ x₀ (x₀ + δx),
            ‖deriv (deriv f) s - deriv (deriv f) x₀‖ ≤ c / Cg := by
          intro s hs
          rw [segment_eq_uIcc] at hs
          have hs_dist : dist s x₀ ≤ |δx| := by
            rw [Real.dist_eq]
            rcases le_total x₀ (x₀ + δx) with hle' | hge'
            · rw [uIcc_of_le hle'] at hs
              rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
              linarith [hs.2, le_abs_self δx]
            · rw [uIcc_of_ge hge'] at hs
              rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]
              have := neg_le_abs δx
              linarith [hs.1]
          have hs_ab : s ∈ Icc a₀ b₀ :=
            (convex_Icc a₀ b₀).segment_subset hx₀_ab hx₁_ab
              (segment_eq_uIcc (x := x₀) (y := x₀ + δx) ▸ hs)
          have hδx_lt : |δx| < δ₀ := by
            dsimp only [δx]; rw [abs_mul, abs_of_nonneg hvt_nn]
            exact (mul_le_of_le_one_right (abs_nonneg k) hvt_le1).trans_lt hkδ
          have hdist_lt : dist s x₀ < δ₀ := hs_dist.trans_lt hδx_lt
          simpa only [Real.norm_eq_abs, Real.dist_eq] using (hmod s hs_ab x₀ hx₀_ab hdist_lt).le
        have hseg := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun s hs ↦ ((hf''_hasDeriv s (hseg_sub hs)).sub
            (((hasDerivAt_id' s).const_mul (deriv (deriv f) x₀)).congr_deriv
              (mul_one _))).hasDerivWithinAt)
          hbnd (convex_segment x₀ (x₀ + δx))
          (left_mem_segment ℝ x₀ (x₀ + δx)) (right_mem_segment ℝ x₀ (x₀ + δx))
        simp only [Pi.sub_apply, Real.norm_eq_abs, add_sub_cancel_left] at hseg
        have heq : (deriv f (x₀ + δx) - deriv (deriv f) x₀ * (x₀ + δx)) -
            (deriv f x₀ - deriv (deriv f) x₀ * x₀) =
            deriv f (x₀ + δx) - deriv f x₀ - deriv (deriv f) x₀ * δx := by ring
        rwa [heq] at hseg
      have hfac : (deriv f ((σ + k) * vt) * g t * vt ^ 2 -
          deriv f x₀ * g t * vt ^ 2) - k * (deriv (deriv f) x₀ * g t * vt ^ 3) =
          g t * vt ^ 2 * (deriv f (x₀ + δx) - deriv f x₀ - deriv (deriv f) x₀ * δx) := by
        have harg : (σ + k) * vt = x₀ + δx := by dsimp only [x₀, δx]; ring
        rw [harg]; dsimp only [δx]; ring
      have hg_nn := h.nonneg_g ht01
      have hvt_sq_le1 : vt ^ 2 ≤ 1 := by nlinarith
      have hδx_le : |δx| ≤ |k| := by
        dsimp only [δx]; rw [abs_mul, abs_of_nonneg hvt_nn]
        exact mul_le_of_le_one_right (abs_nonneg k) hvt_le1
      change |(deriv f ((σ + k) * vt) * g t * vt ^ 2 - deriv f x₀ * g t * vt ^ 2) -
          k * (deriv (deriv f) x₀ * g t * vt ^ 3)| ≤ ((c / Cg) * |k|) * g t
      rw [hfac, abs_mul, abs_mul, abs_of_nonneg hg_nn, abs_of_nonneg (sq_nonneg vt)]
      have h1 : g t * vt ^ 2 ≤ g t * 1 := mul_le_mul_of_nonneg_left hvt_sq_le1 hg_nn
      have h2 : g t * vt ^ 2 * |deriv f (x₀ + δx) - deriv f x₀ - deriv (deriv f) x₀ * δx| ≤
          g t * 1 * ((c / Cg) * |δx|) :=
        mul_le_mul h1 hmvt (abs_nonneg _) (mul_nonneg hg_nn zero_le_one)
      have h3 : g t * 1 * ((c / Cg) * |δx|) ≤ g t * 1 * ((c / Cg) * |k|) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hδx_le (div_nonneg hc.le hCg.le))
          (mul_nonneg hg_nn zero_le_one)
      linarith [show g t * 1 * ((c / Cg) * |k|) = ((c / Cg) * |k|) * g t by ring]
    have hint_abs : IntegrableOn
        (fun t : ℝ ↦
          |(deriv f ((σ + k) * v.val (projIcc 0 1 zero_le_one t)) * g t *
              (v.val (projIcc 0 1 zero_le_one t)) ^ 2 -
            deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) * g t *
              (v.val (projIcc 0 1 zero_le_one t)) ^ 2) -
            k * (deriv (deriv f) (σ * v.val (projIcc 0 1 zero_le_one t)) * g t *
              (v.val (projIcc 0 1 zero_le_one t)) ^ 3)|) (Ioo β (1 / 2)) :=
      (((hint_mid_int (σ + k)).sub (hint_mid_int σ)).sub (hint2_int.const_mul k)).norm.congr
        (Filter.Eventually.of_forall fun _ ↦ Real.norm_eq_abs _)
    calc
      |∫ t in Ioo β (1 / 2),
          ((deriv f ((σ + k) * v.val (projIcc 0 1 zero_le_one t)) * g t *
              (v.val (projIcc 0 1 zero_le_one t)) ^ 2 -
            deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) * g t *
              (v.val (projIcc 0 1 zero_le_one t)) ^ 2) -
            k * (deriv (deriv f) (σ * v.val (projIcc 0 1 zero_le_one t)) * g t *
              (v.val (projIcc 0 1 zero_le_one t)) ^ 3))| ≤
        ∫ t in Ioo β (1 / 2),
          |(deriv f ((σ + k) * v.val (projIcc 0 1 zero_le_one t)) * g t *
              (v.val (projIcc 0 1 zero_le_one t)) ^ 2 -
            deriv f (σ * v.val (projIcc 0 1 zero_le_one t)) * g t *
              (v.val (projIcc 0 1 zero_le_one t)) ^ 2) -
            k * (deriv (deriv f) (σ * v.val (projIcc 0 1 zero_le_one t)) * g t *
              (v.val (projIcc 0 1 zero_le_one t)) ^ 3)| :=
        abs_integral_le_integral_abs
      _ ≤ ∫ t in Ioo β (1 / 2), (((c / Cg) * |k|) * g t) :=
        setIntegral_mono_on hint_abs
          ((h.integrableOn_g.mono_set (Ioo_subset_Ioo hβ.1.le (by norm_num))).const_mul _)
          measurableSet_Ioo hpt
      _ = ((c / Cg) * |k|) * IgMid := by
        rw [MeasureTheory.integral_const_mul]; rfl
      _ ≤ ((c / Cg) * |k|) * Cg :=
        mul_le_mul_of_nonneg_left (by dsimp only [Cg]; linarith) (by positivity)
      _ = c * |k| := by field_simp [hCg.ne']
  have h_cont : ContinuousOn (fun σ : ℝ ↦
      σ - ∫ t in Ioo (0 : ℝ) 1,
        f (σ * v.val (projIcc 0 1 zero_le_one t)) * g t * v.val (projIcc 0 1 zero_le_one t))
      (Icc r R) := fun σ _ ↦
    (continuous_id.continuousAt.sub
      (hasDerivAt_scaled_rhs_integral h v σ).continuousAt).continuousWithinAt
  refine strictConcaveOn_of_deriv2_neg (convex_Icc r R) h_cont fun σ hσ ↦ ?_
  rw [interior_Icc] at hσ
  have hσ_pos : 0 < σ := hr.trans hσ.1
  have hd1_eq : ∀ᶠ s in 𝓝 σ,
      deriv (fun τ : ℝ ↦ τ - ∫ t in Ioo (0 : ℝ) 1,
        f (τ * v.val (projIcc 0 1 zero_le_one t)) * g t * v.val (projIcc 0 1 zero_le_one t)) s =
      1 - 2 * ∫ t in Ioo β (1 / 2),
        deriv f (s * v.val (projIcc 0 1 zero_le_one t)) * g t *
          (v.val (projIcc 0 1 zero_le_one t)) ^ 2 := by
    filter_upwards [Ioo_mem_nhds hσ.1 hσ.2] with s hs
    have hfun : (fun τ : ℝ ↦ τ - ∫ t in Ioo (0 : ℝ) 1,
        f (τ * v.val (projIcc 0 1 zero_le_one t)) * g t * v.val (projIcc 0 1 zero_le_one t)) =
        fun τ : ℝ ↦ τ - 2 * ∫ t in Ioo β (1 / 2),
          f (τ * v.val (projIcc 0 1 zero_le_one t)) * g t * v.val (projIcc 0 1 zero_le_one t) :=
      funext h_eq_mid
    rw [hfun, (h_deriv1 s hs).deriv]
  have hd2 : HasDerivAt (deriv (fun τ : ℝ ↦ τ - ∫ t in Ioo (0 : ℝ) 1,
      f (τ * v.val (projIcc 0 1 zero_le_one t)) * g t * v.val (projIcc 0 1 zero_le_one t)))
      (-2 * ∫ t in Ioo β (1 / 2),
        deriv (deriv f) (σ * v.val (projIcc 0 1 zero_le_one t)) * g t *
          (v.val (projIcc 0 1 zero_le_one t)) ^ 3) σ :=
    (h_deriv2 σ hσ).congr_of_eventuallyEq hd1_eq
  change deriv (deriv _) σ < 0
  rw [hd2.deriv]
  refine mul_neg_of_neg_of_pos (by norm_num) ?_
  have hlow : (M * harnackWeight β ^ 3) * dirichletWeightIntMid g β ≤
      ∫ t in Ioo β (1 / 2),
        deriv (deriv f) (σ * v.val (projIcc 0 1 zero_le_one t)) * g t *
          (v.val (projIcc 0 1 zero_le_one t)) ^ 3 := by
    rw [dirichletWeightIntMid_def, ← MeasureTheory.integral_const_mul]
    refine setIntegral_mono_on
      ((h.integrableOn_g.mono_set (Ioo_subset_Ioo hβ.1.le (by norm_num))).const_mul _)
      ?_ measurableSet_Ioo fun t ht ↦ ?_
    · have hcont_f2 : ContinuousOn (fun t : ℝ ↦
          deriv (deriv f) (σ * v.val (projIcc 0 1 zero_le_one t)) *
            (v.val (projIcc 0 1 zero_le_one t)) ^ 3) (Icc β (1 / 2)) := by
        refine ContinuousOn.mul ?_
          ((v.val.continuous.comp continuous_projIcc).pow 3).continuousOn
        refine hf''_cont.comp
          (continuous_const.mul (v.val.continuous.comp continuous_projIcc)).continuousOn
          fun s hs ↦ ?_
        have hv_ge := val_ge_harnackWeight_of_unit_cone hvK hv1 hβ hs
        exact ⟨mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hσ.1 hv_ge hr.le (hφ_pos.trans_le hv_ge),
          (mul_le_of_le_one_right hσ_pos.le (hv_le_one s)).trans_lt hσ.2⟩
      obtain ⟨C₂, hC₂⟩ :=
        (isCompact_Icc (a := β) (b := 1 / 2)).exists_bound_of_continuousOn hcont_f2
      have hrew : (fun t : ℝ ↦
          deriv (deriv f) (σ * v.val (projIcc 0 1 zero_le_one t)) * g t *
            (v.val (projIcc 0 1 zero_le_one t)) ^ 3) =
          fun t : ℝ ↦
            (deriv (deriv f) (σ * v.val (projIcc 0 1 zero_le_one t)) *
              (v.val (projIcc 0 1 zero_le_one t)) ^ 3) * g t := by ext t; ring
      rw [hrew]
      refine (h.integrableOn_g.mono_set (Ioo_subset_Ioo hβ.1.le (by norm_num))).bdd_mul
        (c := max |C₂| 0) ((hcont_f2.aestronglyMeasurable measurableSet_Icc).mono_set
          Ioo_subset_Icc_self) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs]
      exact ((hC₂ s (Ioo_subset_Icc_self hs)).trans (le_abs_self C₂)).trans (le_max_left _ _)
    · have ht_half : t ∈ Icc β (1 / 2) := Ioo_subset_Icc_self ht
      have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨hβ.1.le.trans ht.1.le, ht.2.le.trans (by norm_num)⟩
      have hv_ge := val_ge_harnackWeight_of_unit_cone hvK hv1 hβ ht_half
      have harg_mem : σ * v.val (projIcc 0 1 zero_le_one t) ∈ Icc (r * harnackWeight β) R :=
        ⟨mul_le_mul hσ.1.le hv_ge hφ_pos.le hσ_pos.le,
          (mul_le_of_le_one_right hσ_pos.le (hv_le_one t)).trans hσ.2.le⟩
      have hf2_ge : M ≤ deriv (deriv f) (σ * v.val (projIcc 0 1 zero_le_one t)) :=
        hM_le _ harg_mem
      have hpow_ge : harnackWeight β ^ 3 ≤ (v.val (projIcc 0 1 zero_le_one t)) ^ 3 :=
        pow_le_pow_left₀ hφ_pos.le hv_ge 3
      have hprod_ge : M * harnackWeight β ^ 3 ≤
          deriv (deriv f) (σ * v.val (projIcc 0 1 zero_le_one t)) *
            (v.val (projIcc 0 1 zero_le_one t)) ^ 3 :=
        mul_le_mul hf2_ge hpow_ge (pow_nonneg hφ_pos.le 3) (hM_pos.le.trans hf2_ge)
      have hg_mul := mul_le_mul_of_nonneg_right hprod_ge (h.nonneg_g ht01)
      linarith [show M * harnackWeight β ^ 3 * g t = (M * harnackWeight β ^ 3) * g t by ring,
        show deriv (deriv f) (σ * v.val (projIcc 0 1 zero_le_one t)) * g t *
          (v.val (projIcc 0 1 zero_le_one t)) ^ 3 =
          deriv (deriv f) (σ * v.val (projIcc 0 1 zero_le_one t)) *
            (v.val (projIcc 0 1 zero_le_one t)) ^ 3 * g t by ring]
  exact lt_of_lt_of_le (mul_pos (mul_pos hM_pos (pow_pos hφ_pos 3)) hC_pos) hlow

/-- Condition `(h1)` (`HasAnnularFiberSignChange (dirichletEnergy f g) dirichletCone r R`) under
`(H1)` and `(H2) ∨ (H3) ∨ (H4)` (`main.tex`, lines 550–657). -/
theorem hasAnnularFiberSignChange_dirichletEnergy {f g : ℝ → ℝ}
    (h : IsDirichletProblemData f g) {r R β : ℝ} (hr : 0 < r) (hrR : r < R)
    (hβ : β ∈ Ioo (0 : ℝ) (1 / 4)) (hH1 : SatisfiesDirichletH1 f g r R β)
    (hH234 : SatisfiesDirichletH2 f R ∨ SatisfiesDirichletH3 f g r R β ∨
      SatisfiesDirichletH4 f g r R β) :
    HasAnnularFiberSignChange (dirichletEnergy f g) dirichletCone r R := by
  intro u hu
  have hu0 : u ≠ 0 := hu.2
  have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hR_pos : 0 < R := hr.trans hrR
  let v : DirH01 := ‖u‖⁻¹ • u
  have hvK : v ∈ dirichletCone :=
    (isNondegenerateCone_dirichletCone.isAlgebraicCone).smul_mem (inv_nonneg.mpr hunorm.le) hu.1
  have hv1 : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hunorm.le), inv_mul_cancel₀ hunorm.ne']
  let α : ℝ → ℝ := fun τ ↦ dirichletEnergy f g (τ • u)
  let α' : ℝ → ℝ := fun τ ↦ τ * ‖u‖ ^ 2 -
    ∫ t in Ioo (0 : ℝ) 1,
      f (τ * u.val (projIcc 0 1 zero_le_one t)) * g t * u.val (projIcc 0 1 zero_le_one t)
  have hα_deriv : ∀ τ : ℝ, HasDerivAt α (α' τ) τ := hasDerivAt_radial_dirichletEnergy h u
  have hα'_cont : Continuous α' :=
    (continuous_id.mul continuous_const).sub
      (continuous_iff_continuousAt.mpr fun τ ↦
        (hasDerivAt_scaled_rhs_integral h u τ).continuousAt)
  obtain ⟨hleft_pos, hright_neg⟩ :=
    radial_deriv_endpoint_signs_dirichletEnergy h hr hrR hβ hH1 hu
  rw [(hα_deriv (r / ‖u‖)).deriv] at hleft_pos
  rw [(hα_deriv (R / ‖u‖)).deriv] at hright_neg
  have h_end_lt : r / ‖u‖ < R / ‖u‖ := div_lt_div_of_pos_right hrR hunorm
  have h_end_le : r / ‖u‖ ≤ R / ‖u‖ := h_end_lt.le
  have hα'_scaled_h : ∀ τ : ℝ, 0 < τ →
      α' τ = (τ * ‖u‖) * ‖u‖ * (1 - ∫ t in Ioo (0 : ℝ) 1,
        (f ((τ * ‖u‖) * v.val (projIcc 0 1 zero_le_one t)) / (τ * ‖u‖)) *
          g t * v.val (projIcc 0 1 zero_le_one t)) := by
    intro τ hτ
    have hσ0 : τ * ‖u‖ ≠ 0 := (mul_pos hτ hunorm).ne'
    have hval_scale : ∀ t : ℝ,
        τ * u.val (projIcc 0 1 zero_le_one t) =
          (τ * ‖u‖) * v.val (projIcc 0 1 zero_le_one t) := fun t ↦ by
      simp only [v, DirH01.val_smul, ContinuousMap.smul_apply, smul_eq_mul]
      field_simp [hunorm.ne']
    dsimp only [α']
    have hint_eq : ∫ t in Ioo (0 : ℝ) 1,
        f (τ * u.val (projIcc 0 1 zero_le_one t)) * g t * u.val (projIcc 0 1 zero_le_one t) =
        ((τ * ‖u‖) * ‖u‖) * ∫ t in Ioo (0 : ℝ) 1,
          (f ((τ * ‖u‖) * v.val (projIcc 0 1 zero_le_one t)) / (τ * ‖u‖)) *
            g t * v.val (projIcc 0 1 zero_le_one t) := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards with t _
      rw [hval_scale t]
      simp only [v, DirH01.val_smul, ContinuousMap.smul_apply, smul_eq_mul]
      field_simp [hσ0, hunorm.ne']
    rw [hint_eq]
    ring
  have hα'_scaled_hTilde : ∀ τ : ℝ,
      α' τ = ‖u‖ * ((τ * ‖u‖) - ∫ t in Ioo (0 : ℝ) 1,
        f ((τ * ‖u‖) * v.val (projIcc 0 1 zero_le_one t)) *
          g t * v.val (projIcc 0 1 zero_le_one t)) := by
    intro τ
    have hval_scale : ∀ t : ℝ,
        τ * u.val (projIcc 0 1 zero_le_one t) =
          (τ * ‖u‖) * v.val (projIcc 0 1 zero_le_one t) := fun t ↦ by
      simp only [v, DirH01.val_smul, ContinuousMap.smul_apply, smul_eq_mul]
      field_simp [hunorm.ne']
    dsimp only [α']
    have hint_eq : ∫ t in Ioo (0 : ℝ) 1,
        f (τ * u.val (projIcc 0 1 zero_le_one t)) * g t * u.val (projIcc 0 1 zero_le_one t) =
        ‖u‖ * ∫ t in Ioo (0 : ℝ) 1,
          f ((τ * ‖u‖) * v.val (projIcc 0 1 zero_le_one t)) *
            g t * v.val (projIcc 0 1 zero_le_one t) := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards with t _
      rw [hval_scale t]
      simp only [v, DirH01.val_smul, ContinuousMap.smul_apply, smul_eq_mul]
      field_simp [hunorm.ne']
    rw [hint_eq]
    ring
  obtain ⟨s₀, hs₀_mem, hs₀_zero⟩ := intermediate_value_Ioo' h_end_le hα'_cont.continuousOn
    ⟨hright_neg, hleft_pos⟩
  have hs₀_pos : 0 < s₀ := (div_pos hr hunorm).trans hs₀_mem.1
  have hsign : (∀ τ ∈ Icc (r / ‖u‖) (R / ‖u‖), τ < s₀ → 0 < α' τ) ∧
      (∀ τ ∈ Icc (r / ‖u‖) (R / ‖u‖), s₀ < τ → α' τ < 0) := by
    rcases hH234 with hH2 | hH3 | hH4
    · have hanti := strictAntiOn_h_of_H2 h hr hβ hH1.2.1 hH2 hvK hv1
      have hs₀_h0 : (1 - ∫ t in Ioo (0 : ℝ) 1,
          (f ((s₀ * ‖u‖) * v.val (projIcc 0 1 zero_le_one t)) / (s₀ * ‖u‖)) *
            g t * v.val (projIcc 0 1 zero_le_one t)) = 0 := by
        have hsc := hα'_scaled_h s₀ hs₀_pos
        rw [hs₀_zero] at hsc
        exact (mul_eq_zero.mp hsc.symm).resolve_left (mul_pos (mul_pos hs₀_pos hunorm) hunorm).ne'
      have hs₀_σ : s₀ * ‖u‖ ∈ Icc r R :=
        ⟨(div_lt_iff₀ hunorm).mp hs₀_mem.1 |>.le, (lt_div_iff₀ hunorm).mp hs₀_mem.2 |>.le⟩
      refine ⟨fun τ hτ hlt ↦ ?_, fun τ hτ hgt ↦ ?_⟩
      · have hτ_pos : 0 < τ := (div_pos hr hunorm).trans_le hτ.1
        have hτ_σ : τ * ‖u‖ ∈ Icc r R :=
          ⟨(div_le_iff₀ hunorm).mp hτ.1, (le_div_iff₀ hunorm).mp hτ.2⟩
        have hh_pos : 0 < 1 - ∫ t in Ioo (0 : ℝ) 1,
            (f ((τ * ‖u‖) * v.val (projIcc 0 1 zero_le_one t)) / (τ * ‖u‖)) *
              g t * v.val (projIcc 0 1 zero_le_one t) :=
          hs₀_h0.symm.trans_lt (hanti hτ_σ hs₀_σ (mul_lt_mul_of_pos_right hlt hunorm))
        rw [hα'_scaled_h τ hτ_pos]
        exact mul_pos (mul_pos (mul_pos hτ_pos hunorm) hunorm) hh_pos
      · have hτ_pos : 0 < τ := hs₀_pos.trans hgt
        have hτ_σ : τ * ‖u‖ ∈ Icc r R :=
          ⟨(div_le_iff₀ hunorm).mp hτ.1, (le_div_iff₀ hunorm).mp hτ.2⟩
        have hh_neg : 1 - ∫ t in Ioo (0 : ℝ) 1,
            (f ((τ * ‖u‖) * v.val (projIcc 0 1 zero_le_one t)) / (τ * ‖u‖)) *
              g t * v.val (projIcc 0 1 zero_le_one t) < 0 :=
          (hanti hs₀_σ hτ_σ (mul_lt_mul_of_pos_right hgt hunorm)).trans_eq hs₀_h0
        rw [hα'_scaled_h τ hτ_pos]
        exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hτ_pos hunorm) hunorm) hh_neg
    · have hanti := strictAntiOn_h_of_H3 h hr hβ hH3 hvK hv1
      have hs₀_h0 : (1 - ∫ t in Ioo (0 : ℝ) 1,
          (f ((s₀ * ‖u‖) * v.val (projIcc 0 1 zero_le_one t)) / (s₀ * ‖u‖)) *
            g t * v.val (projIcc 0 1 zero_le_one t)) = 0 := by
        have hsc := hα'_scaled_h s₀ hs₀_pos
        rw [hs₀_zero] at hsc
        exact (mul_eq_zero.mp hsc.symm).resolve_left (mul_pos (mul_pos hs₀_pos hunorm) hunorm).ne'
      have hs₀_σ : s₀ * ‖u‖ ∈ Icc r R :=
        ⟨(div_lt_iff₀ hunorm).mp hs₀_mem.1 |>.le, (lt_div_iff₀ hunorm).mp hs₀_mem.2 |>.le⟩
      refine ⟨fun τ hτ hlt ↦ ?_, fun τ hτ hgt ↦ ?_⟩
      · have hτ_pos : 0 < τ := (div_pos hr hunorm).trans_le hτ.1
        have hτ_σ : τ * ‖u‖ ∈ Icc r R :=
          ⟨(div_le_iff₀ hunorm).mp hτ.1, (le_div_iff₀ hunorm).mp hτ.2⟩
        have hh_pos : 0 < 1 - ∫ t in Ioo (0 : ℝ) 1,
            (f ((τ * ‖u‖) * v.val (projIcc 0 1 zero_le_one t)) / (τ * ‖u‖)) *
              g t * v.val (projIcc 0 1 zero_le_one t) :=
          hs₀_h0.symm.trans_lt (hanti hτ_σ hs₀_σ (mul_lt_mul_of_pos_right hlt hunorm))
        rw [hα'_scaled_h τ hτ_pos]
        exact mul_pos (mul_pos (mul_pos hτ_pos hunorm) hunorm) hh_pos
      · have hτ_pos : 0 < τ := hs₀_pos.trans hgt
        have hτ_σ : τ * ‖u‖ ∈ Icc r R :=
          ⟨(div_le_iff₀ hunorm).mp hτ.1, (le_div_iff₀ hunorm).mp hτ.2⟩
        have hh_neg : 1 - ∫ t in Ioo (0 : ℝ) 1,
            (f ((τ * ‖u‖) * v.val (projIcc 0 1 zero_le_one t)) / (τ * ‖u‖)) *
              g t * v.val (projIcc 0 1 zero_le_one t) < 0 :=
          (hanti hs₀_σ hτ_σ (mul_lt_mul_of_pos_right hgt hunorm)).trans_eq hs₀_h0
        rw [hα'_scaled_h τ hτ_pos]
        exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hτ_pos hunorm) hunorm) hh_neg
    · have hconc := strictConcaveOn_hTilde_of_H4 h hr hrR hβ hH1.2.1 hH4 hvK hv1
      let hTilde : ℝ → ℝ := fun σ ↦ σ - ∫ t in Ioo (0 : ℝ) 1,
        f (σ * v.val (projIcc 0 1 zero_le_one t)) * g t * v.val (projIcc 0 1 zero_le_one t)
      have hs₀_0 : hTilde (s₀ * ‖u‖) = 0 := by
        have hsc := hα'_scaled_hTilde s₀
        rw [hs₀_zero] at hsc
        exact (mul_eq_zero.mp hsc.symm).resolve_left hunorm.ne'
      have hs₀_σ : s₀ * ‖u‖ ∈ Icc r R :=
        ⟨(div_lt_iff₀ hunorm).mp hs₀_mem.1 |>.le, (lt_div_iff₀ hunorm).mp hs₀_mem.2 |>.le⟩
      have hr_σ : r ∈ Icc r R := ⟨le_rfl, hrR.le⟩
      have hR_σ : R ∈ Icc r R := ⟨hrR.le, le_rfl⟩
      have hr_pos_h : 0 < hTilde r := by
        have hsc := hα'_scaled_hTilde (r / ‖u‖)
        have hdiv : (r / ‖u‖) * ‖u‖ = r := div_mul_cancel₀ _ hunorm.ne'
        rw [hdiv] at hsc
        nlinarith [hleft_pos, hunorm]
      have hR_neg_h : hTilde R < 0 := by
        have hsc := hα'_scaled_hTilde (R / ‖u‖)
        have hdiv : (R / ‖u‖) * ‖u‖ = R := div_mul_cancel₀ _ hunorm.ne'
        rw [hdiv] at hsc
        nlinarith [hright_neg, hunorm]
      refine ⟨fun τ hτ hlt ↦ ?_, fun τ hτ hgt ↦ ?_⟩
      · rcases eq_or_lt_of_le hτ.1 with rfl | hτ_gt
        · exact hleft_pos
        · have hτ_σ_gt : r < τ * ‖u‖ := (div_lt_iff₀ hunorm).mp hτ_gt
          have hs₀_σ_gt : τ * ‖u‖ < s₀ * ‖u‖ := mul_lt_mul_of_pos_right hlt hunorm
          set denom : ℝ := s₀ * ‖u‖ - r
          have hdenom : 0 < denom := by linarith
          set b : ℝ := (τ * ‖u‖ - r) / denom
          set a : ℝ := (s₀ * ‖u‖ - τ * ‖u‖) / denom
          have ha : 0 < a := div_pos (by linarith) hdenom
          have hb : 0 < b := div_pos (by linarith) hdenom
          have hab : a + b = 1 := by
            dsimp only [a, b]; rw [← add_div]; field_simp [hdenom.ne']; ring
          have hcomb : a • r + b • (s₀ * ‖u‖) = τ * ‖u‖ := by
            simp only [smul_eq_mul]; dsimp only [a, b]; field_simp [hdenom.ne']; ring
          have hgt_h : 0 < hTilde (τ * ‖u‖) := by
            have hc : a • hTilde r + b • hTilde (s₀ * ‖u‖) <
                hTilde (a • r + b • (s₀ * ‖u‖)) :=
              hconc.2 hr_σ hs₀_σ (by linarith) ha hb hab
            rw [hcomb, hs₀_0, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hc
            exact lt_of_le_of_lt (mul_nonneg ha.le hr_pos_h.le) hc
          rw [hα'_scaled_hTilde τ]
          exact mul_pos hunorm hgt_h
      · rcases eq_or_lt_of_le hτ.2 with rfl | hτ_lt
        · exact hright_neg
        · have hτ_σ_lt : τ * ‖u‖ < R := (lt_div_iff₀ hunorm).mp hτ_lt
          have hs₀_σ_lt : s₀ * ‖u‖ < τ * ‖u‖ := mul_lt_mul_of_pos_right hgt hunorm
          have hr_σ_lt : r < s₀ * ‖u‖ := (div_lt_iff₀ hunorm).mp hs₀_mem.1
          have hτ_mem : τ * ‖u‖ ∈ Icc r R :=
            ⟨(div_le_iff₀ hunorm).mp hτ.1, (le_div_iff₀ hunorm).mp hτ.2⟩
          set denom : ℝ := τ * ‖u‖ - r
          have hdenom : 0 < denom := by linarith
          set b : ℝ := (s₀ * ‖u‖ - r) / denom
          set a : ℝ := (τ * ‖u‖ - s₀ * ‖u‖) / denom
          have ha : 0 < a := div_pos (by linarith) hdenom
          have hb : 0 < b := div_pos (by linarith) hdenom
          have hab : a + b = 1 := by
            dsimp only [a, b]; rw [← add_div]; field_simp [hdenom.ne']; ring
          have hcomb : a • r + b • (τ * ‖u‖) = s₀ * ‖u‖ := by
            simp only [smul_eq_mul]; dsimp only [a, b]; field_simp [hdenom.ne']; ring
          have hlt_h : hTilde (τ * ‖u‖) < 0 := by
            have hc : a • hTilde r + b • hTilde (τ * ‖u‖) <
                hTilde (a • r + b • (τ * ‖u‖)) :=
              hconc.2 hr_σ hτ_mem (by linarith) ha hb hab
            rw [hcomb, hs₀_0, smul_eq_mul, smul_eq_mul] at hc
            have ha_pos_term : 0 < a * hTilde r := mul_pos ha hr_pos_h
            have hb_neg : b * hTilde (τ * ‖u‖) < 0 := by linarith
            exact ((mul_neg_iff.mp hb_neg).resolve_right (fun h_neg ↦ by linarith)).2
          rw [hα'_scaled_hTilde τ]
          exact mul_neg_of_pos_of_neg hunorm hlt_h
  have hinner_grad_eq : ∀ τ : ℝ, ⟪gradient (dirichletEnergy f g) (τ • u), u⟫_ℝ = α' τ := by
    intro τ
    rw [gradient_dirichletEnergy h (τ • u), inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, inner_dirichletOp_eq_integral h (τ • u) u]
    dsimp only [α']
    congr 1
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards with t _
    simp only [DirH01.val_smul, ContinuousMap.smul_apply, smul_eq_mul]
    ring
  refine ⟨s₀, ⟨hs₀_mem, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩, fun s₁ hs₁ ↦ ?_⟩
  · rw [hinner_grad_eq]
    exact hsign.1 τ ⟨hτ.1, hτ.2.le.trans hs₀_mem.2.le⟩ hτ.2
  · rw [hinner_grad_eq]
    exact hsign.2 τ ⟨hs₀_mem.1.le.trans hτ.1.le, hτ.2⟩ hτ.1
  · rcases lt_trichotomy s₁ s₀ with hlt | rfl | hgt
    · have hpos := hs₁.2.2 s₀ ⟨hlt, hs₀_mem.2.le⟩
      rw [hinner_grad_eq, hs₀_zero] at hpos
      exact absurd hpos (lt_irrefl 0)
    · rfl
    · have hneg := hs₁.2.1 s₀ ⟨hs₀_mem.1.le, hgt⟩
      rw [hinner_grad_eq, hs₀_zero] at hneg
      exact absurd hneg (lt_irrefl 0)

end

end FiberSignChange

end Papers.arxiv_2503_12371
