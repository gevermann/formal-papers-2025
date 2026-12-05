module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Yuehaw Khoo, Lexing Ying, "On a
   spherically lifted spin model at finite temperature", arXiv:2506.02220v1,
   https://arxiv.org/abs/2506.02220v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02220.ShellLimits

import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Product-Measure Radial and Quadratic Shell Limits

This module lifts the one-dimensional radial and quadratic-perturbation shell limits from
`Papers.«arxiv-2506.02220».ShellLimits` to `k`-fold product measures by induction on `k` via
Fubini's theorem and uniform continuity on compact supports.

## Main declarations

- `tendsto_one_div_pow_integral_pi_shell`: general `k`-fold product-measure shell limit by
  induction on `k`.
- `tendsto_one_div_pow_integral_cols_shell`: `k`-fold radial shell limit on
  `Fin k → EuclideanSpace ℝ (Fin n)`.
- `tendsto_one_div_pow_integral_quad_shell`: `k`-fold quadratic-perturbation shell limit on
  `Fin k → ℝ`.

## Source correspondence

- `main.tex` (`\label{prop: sphere dirac delta}`,
  `\label{theorem: main for S}`): `tendsto_one_div_pow_integral_pi_shell`,
  `tendsto_one_div_pow_integral_cols_shell`, `tendsto_one_div_pow_integral_quad_shell`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2506_02220

/-- Helper: indicator of `s` for `1` multiplied by `q` equals `s.indicator q`. -/
private theorem indicator_one_mul_eq_indicator {α : Type*} (s : Set α) (q : α → ℝ) (x : α) :
    s.indicator (fun _ ↦ (1 : ℝ)) x * q x = s.indicator q x := by
  by_cases hx : x ∈ s <;> simp [hx]

/-- Helper: product of `Set.indicator` of `1` is at most `1`. -/
private theorem prod_setIndicator_one_le_one {ι α : Type*} (s : Finset ι) (A : Set α)
    (x : ι → α) :
    (∏ i ∈ s, A.indicator (fun _ ↦ (1 : ℝ)) (x i)) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    by_cases hxa : x a ∈ A
    · rw [indicator_of_mem hxa, one_mul]
      exact ih
    · rw [indicator_of_notMem hxa, zero_mul]
      exact zero_le_one

/-- General `k`-fold product-measure shell limit by induction on `k` via Fubini: if the scaled
single-factor shell integral `t⁻¹ * ∫ x, (shell t).indicator (fun _ ↦ 1) x * q x ∂μ` converges
to `c₀ * ∫ θ : S, q θ ∂ν` for every continuous `q`, then the `k`-fold product shell integral
`(t⁻¹) ^ k * ∫ v, (∏ i, (shell t).indicator (fun _ ↦ 1) (v i)) * Φ v ∂(Measure.pi fun _ ↦ μ)`
converges to `c₀ ^ k * ∫ x : Fin k → S, Φ (fun i ↦ (x i : E)) ∂(Measure.pi fun _ ↦ ν)`. -/
theorem tendsto_one_div_pow_integral_pi_shell
    {E : Type*} [MetricSpace E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [SigmaFinite μ] [IsLocallyFiniteMeasure μ]
    (S : Set E) (ν : Measure S) [IsProbabilityMeasure ν]
    (shell : ℝ → Set E) (K : Set E) (c₀ : ℝ)
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    (hshell_meas : ∀ {t : ℝ}, 0 < t → t ≤ 1 → MeasurableSet (shell t))
    (hshell_sub : ∀ {t : ℝ}, 0 < t → t ≤ 1 → shell t ⊆ K)
    (hS_sub : S ⊆ K) (hc₀ : 0 < c₀)
    (h1d : ∀ {q : E → ℝ}, Continuous q →
      Tendsto
        (fun t : ℝ ↦
          t⁻¹ * ∫ x : E, (shell t).indicator (fun _ ↦ (1 : ℝ)) x * q x ∂μ)
        (nhdsWithin 0 (Ioi 0))
        (nhds (c₀ * ∫ θ : S, q θ ∂ν))) :
    ∀ (k : ℕ) {Φ : (Fin k → E) → ℝ}, Continuous Φ →
      Tendsto
        (fun t : ℝ ↦
          (t⁻¹) ^ k * ∫ v : Fin k → E,
            (∏ i : Fin k, (shell t).indicator (fun _ ↦ (1 : ℝ)) (v i)) * Φ v
            ∂Measure.pi fun _ ↦ μ)
        (nhdsWithin 0 (Ioi 0))
        (nhds (c₀ ^ k * ∫ x : Fin k → S, Φ (fun i ↦ (x i : E)) ∂Measure.pi fun _ ↦ ν))
  | 0, Φ, _ => by
    simp only [pow_zero, one_mul, Finset.univ_eq_empty, Finset.prod_empty]
    rw [Measure.pi_of_empty, Measure.pi_of_empty, integral_dirac, integral_dirac]
    convert tendsto_const_nhds (x := Φ fun a : Fin 0 ↦ isEmptyElim a)
  | k + 1, Φ, hΦ => by
    let eE := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ E) 0
    let eS := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ S) 0
    let F : ℝ → E → ℝ := fun t v₀ ↦
      (t⁻¹) ^ k * ∫ v' : Fin k → E,
        (∏ i : Fin k, (shell t).indicator (fun _ ↦ (1 : ℝ)) (v' i)) * Φ (Fin.cons v₀ v')
        ∂Measure.pi fun _ ↦ μ
    let F₀ : E → ℝ := fun v₀ ↦
      c₀ ^ k * ∫ x' : Fin k → S, Φ (Fin.cons v₀ (fun i ↦ (x' i : E))) ∂Measure.pi fun _ ↦ ν
    let box : Set (Fin k → E) := univ.pi fun _ : Fin k ↦ K
    have hbox_comp : IsCompact box := isCompact_univ_pi fun _ ↦ hK_comp
    have hcont_cons : Continuous (fun p : E × (Fin k → E) ↦ Φ (Fin.cons p.1 p.2)) := by
      refine hΦ.comp (continuous_pi fun j ↦ ?_)
      exact Fin.cases continuous_fst (fun i ↦ (continuous_apply i).comp continuous_snd) j
    have hcomp_cont : Continuous (fun p : E × (Fin k → S) ↦
        Φ (Fin.cons p.1 (fun i ↦ (p.2 i : E)))) :=
      hcont_cons.comp (continuous_fst.prodMk
        (continuous_pi fun i ↦ continuous_subtype_val.comp
          ((continuous_apply i).comp continuous_snd)))
    have hF₀_cont : Continuous F₀ := by
      refine continuous_const.mul ?_
      rw [continuous_iff_continuousAt]
      intro v₀
      obtain ⟨M, hM⟩ := ((isCompact_closedBall v₀ 1).prod hbox_comp).exists_bound_of_continuousOn
        hcont_cons.continuousOn
      have hcontOn : ContinuousOn (fun w : E ↦
          ∫ x' : Fin k → S, Φ (Fin.cons w (fun i ↦ (x' i : E))) ∂Measure.pi fun _ ↦ ν)
          (closedBall v₀ 1) := by
        refine continuousOn_of_dominated (bound := fun _ ↦ M)
          (fun w _ ↦
            (hcomp_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
          (fun w hw ↦ Filter.Eventually.of_forall fun x' ↦
            hM (w, fun i ↦ (x' i : E)) ⟨hw, fun i _ ↦ hS_sub (x' i).2⟩)
          (integrable_const M) ?_
        filter_upwards with x'
        exact (hcomp_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
      exact hcontOn.continuousAt (closedBall_mem_nhds v₀ zero_lt_one)
    have hlim₀ := h1d hF₀_cont
    have hF₀_int :
        c₀ * ∫ θ : S, F₀ θ ∂ν =
        c₀ ^ (k + 1) *
          ∫ x : Fin (k + 1) → S, Φ (fun i ↦ (x i : E)) ∂Measure.pi fun _ ↦ ν := by
      have hmpS := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ν) 0
      dsimp [F₀]
      rw [integral_const_mul, ← mul_assoc, ← pow_succ',
        ← hmpS.symm.integral_comp' (fun x : Fin (k + 1) → S ↦ Φ (fun i ↦ (x i : E)))]
      have hprodS :
          ∫ p : S × (Fin k → S), Φ (fun i ↦ (eS.symm p i : E))
            ∂ν.prod (Measure.pi fun _ ↦ ν) =
          ∫ θ : S, ∫ x' : Fin k → S,
            Φ (Fin.cons (θ : E) (fun i ↦ (x' i : E))) ∂Measure.pi fun _ ↦ ν ∂ν := by
        rw [integral_prod]
        · refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
          refine integral_congr_ae (Filter.Eventually.of_forall fun x' ↦ ?_)
          dsimp only
          congr 1
          funext j
          rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
          exact Fin.cases rfl (fun _ ↦ rfl) j
        · have hcontS :
              Continuous fun p : S × (Fin k → S) ↦ Φ (fun i ↦ (eS.symm p i : E)) := by
            have hcons : ∀ p : S × (Fin k → S), eS.symm p = Fin.cons p.1 p.2 := fun p ↦
              MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons p.1 p.2
            have heqS : (fun p : S × (Fin k → S) ↦ Φ (fun i ↦ (eS.symm p i : E))) =
                fun p : S × (Fin k → S) ↦ Φ (Fin.cons (p.1 : E) (fun i ↦ (p.2 i : E))) := by
              funext p
              rw [hcons]
              congr 1
              funext j
              exact Fin.cases rfl (fun _ ↦ rfl) j
            rw [heqS]
            exact hcomp_cont.comp
              ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
          obtain ⟨M, hM⟩ :=
            (isCompact_univ_pi fun _ : Fin (k + 1) ↦ hK_comp).exists_bound_of_continuousOn
              hΦ.continuousOn
          exact Integrable.of_bound hcontS.aestronglyMeasurable M
            (Filter.Eventually.of_forall fun p ↦
              hM (fun i ↦ (eS.symm p i : E)) fun i _ ↦ hS_sub (eS.symm p i).2)
      rw [hprodS]
    rw [← hF₀_int]
    have hshell_one_lim :
        Tendsto
          (fun t : ℝ ↦
            (t⁻¹) ^ k * ∫ v' : Fin k → E,
              ∏ i : Fin k, (shell t).indicator (fun _ ↦ (1 : ℝ)) (v' i)
              ∂Measure.pi fun _ ↦ μ)
          (nhdsWithin 0 (Ioi 0)) (nhds (c₀ ^ k)) := by
      have h1 := tendsto_one_div_pow_integral_pi_shell μ S ν shell K c₀
        hK_comp hK_ne hshell_meas hshell_sub hS_sub hc₀ h1d k
        (Φ := fun _ ↦ (1 : ℝ)) continuous_const
      simpa using h1
    have hunif : UniformContinuousOn (fun p : E × (Fin k → E) ↦ Φ (Fin.cons p.1 p.2))
        (K ×ˢ box) :=
      (hK_comp.prod hbox_comp).uniformContinuousOn_of_continuous hcont_cons.continuousOn
    have h_ind_nn : ∀ (t : ℝ) (v' : Fin k → E),
        0 ≤ ∏ i : Fin k, (shell t).indicator (fun _ ↦ (1 : ℝ)) (v' i) :=
      fun t v' ↦ Finset.prod_nonneg fun i _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have h_supp : ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ v' : Fin k → E,
        (∏ i : Fin k, (shell t).indicator (fun _ ↦ (1 : ℝ)) (v' i)) ≠ 0 → v' ∈ box := by
      intro t ht_pos ht_le v' hv' i _
      by_contra hni
      apply hv'
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      exact indicator_of_notMem (fun hmem ↦ hni (hshell_sub ht_pos ht_le hmem)) _
    have hint_box : ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ {Ψ : (Fin k → E) → ℝ}, Continuous Ψ →
        Integrable (fun v' : Fin k → E ↦
          (∏ i : Fin k, (shell t).indicator (fun _ ↦ (1 : ℝ)) (v' i)) * Ψ v')
          (Measure.pi fun _ ↦ μ) := by
      intro t ht_pos ht_le Ψ hΨ
      obtain ⟨M, hM⟩ := hbox_comp.exists_bound_of_continuousOn hΨ.continuousOn
      have hmeas : Measurable (fun v' : Fin k → E ↦
          (∏ i : Fin k, (shell t).indicator (fun _ ↦ (1 : ℝ)) (v' i)) * Ψ v') := by
        refine Measurable.mul ?_ hΨ.measurable
        exact Finset.measurable_prod _ fun i _ ↦
          (measurable_const.indicator (hshell_meas ht_pos ht_le)).comp (measurable_pi_apply i)
      have heq_ind : (fun v' : Fin k → E ↦
          (∏ i : Fin k, (shell t).indicator (fun _ ↦ (1 : ℝ)) (v' i)) * Ψ v') =
          box.indicator (fun v' : Fin k → E ↦
            (∏ i : Fin k, (shell t).indicator (fun _ ↦ (1 : ℝ)) (v' i)) * Ψ v') := by
        funext v'
        by_cases hv' : v' ∈ box
        · rw [indicator_of_mem hv']
        · rw [indicator_of_notMem hv']
          have h0 : (∏ i : Fin k, (shell t).indicator (fun _ ↦ (1 : ℝ)) (v' i)) = 0 := by
            by_contra hne
            exact hv' (h_supp ht_pos ht_le v' hne)
          rw [h0, zero_mul]
      rw [heq_ind]
      refine (Measure.integrableOn_of_bounded (M := max M 0) hbox_comp.measure_lt_top.ne
        hmeas.aestronglyMeasurable ?_).integrable_indicator hbox_comp.measurableSet
      filter_upwards [ae_restrict_mem hbox_comp.measurableSet] with v' hv'
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h_ind_nn t v')]
      calc
        (∏ i : Fin k, (shell t).indicator (fun _ ↦ (1 : ℝ)) (v' i)) * |Ψ v'|
          ≤ 1 * max M 0 :=
            mul_le_mul (prod_setIndicator_one_le_one Finset.univ (shell t) v')
              (le_trans (hM v' hv') (le_max_left _ _)) (abs_nonneg _) zero_le_one
        _ = max M 0 := one_mul _
    have hunif_F : ∀ ε > 0, ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
        ∀ v₀ ∈ K, |F t v₀ - F₀ v₀| < ε := by
      intro ε hε
      let C₁ : ℝ := c₀ ^ k + 1
      have hC₁ : 0 < C₁ := by linarith [pow_pos hc₀ k]
      let η : ℝ := ε / (3 * C₁)
      have hη : 0 < η := by positivity
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif η hη
      have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
      obtain ⟨s, hs⟩ := (isCompact_univ : IsCompact (univ : Set K)).elim_nhds_subcover
        (fun c : K ↦ ball c δ) (fun c _ ↦ ball_mem_nhds c hδ_pos)
      have hev_centers : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
          ∀ c ∈ s, |F t (c : E) - F₀ (c : E)| < ε / 3 := by
        rw [eventually_all_finset]
        intro c _
        have hct : Continuous (fun v' : Fin k → E ↦ Φ (Fin.cons (c : E) v')) :=
          hcont_cons.comp (continuous_const.prodMk continuous_id)
        simpa [F, F₀, Real.dist_eq] using
          Metric.tendsto_nhds.mp
            (tendsto_one_div_pow_integral_pi_shell μ S ν shell K c₀
              hK_comp hK_ne hshell_meas hshell_sub hS_sub hc₀ h1d k hct)
            (ε / 3) (by positivity)
      have hev_mass : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
          ((t⁻¹) ^ k * ∫ v' : Fin k → E,
            ∏ i : Fin k, (shell t).indicator (fun _ ↦ (1 : ℝ)) (v' i)
            ∂Measure.pi fun _ ↦ μ) < C₁ := by
        have hev := Metric.tendsto_nhds.mp hshell_one_lim 1 zero_lt_one
        filter_upwards [hev] with t ht
        rw [Real.dist_eq, abs_lt] at ht
        linarith [ht.2]
      have hIoo : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), t ∈ Ioo (0 : ℝ) 1 :=
        Ioo_mem_nhdsGT zero_lt_one
      filter_upwards [hIoo, hev_centers, hev_mass] with t ht hcent hmass v₀ hv₀
      have ht_pos : 0 < t := ht.1
      have ht_le : t ≤ 1 := ht.2.le
      obtain ⟨c, hc_mem, hv₀_ball⟩ := mem_iUnion₂.mp (hs.2 (mem_univ ⟨v₀, hv₀⟩))
      have hdist_vc : dist v₀ (c : E) < δ := Metric.mem_ball.mp hv₀_ball
      have hF_vc : |F t v₀ - F t (c : E)| ≤ η * C₁ := by
        dsimp [F]
        have hint_v₀ := hint_box ht_pos ht_le (Ψ := fun v' : Fin k → E ↦ Φ (Fin.cons v₀ v'))
          (hcont_cons.comp (continuous_const.prodMk continuous_id))
        have hint_c := hint_box ht_pos ht_le (Ψ := fun v' : Fin k → E ↦ Φ (Fin.cons (c : E) v'))
          (hcont_cons.comp (continuous_const.prodMk continuous_id))
        have hint_one : Integrable
            (fun v' : Fin k → E ↦ ∏ i : Fin k, (shell t).indicator (fun _ ↦ (1 : ℝ)) (v' i))
            (Measure.pi fun _ ↦ μ) := by
          simpa only [mul_one] using
            hint_box ht_pos ht_le (Ψ := fun _ : Fin k → E ↦ (1 : ℝ)) continuous_const
        rw [← mul_sub, ← integral_sub hint_v₀ hint_c, abs_mul,
          abs_of_nonneg (pow_nonneg (inv_nonneg.mpr ht_pos.le) k)]
        have h_int_le :
            |∫ v' : Fin k → E,
              ((∏ i : Fin k, (shell t).indicator (fun _ ↦ (1 : ℝ)) (v' i)) *
                  Φ (Fin.cons v₀ v') -
                (∏ i : Fin k, (shell t).indicator (fun _ ↦ (1 : ℝ)) (v' i)) *
                  Φ (Fin.cons (c : E) v')) ∂Measure.pi fun _ ↦ μ| ≤
            ∫ v' : Fin k → E,
              η * (∏ i : Fin k, (shell t).indicator (fun _ ↦ (1 : ℝ)) (v' i))
              ∂Measure.pi fun _ ↦ μ := by
          refine le_trans abs_integral_le_integral_abs (integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) (hint_one.const_mul η)
            (Filter.Eventually.of_forall fun v' ↦ ?_))
          dsimp only
          rw [← mul_sub, abs_mul, abs_of_nonneg (h_ind_nn t v'), mul_comm η]
          by_cases hv'_supp :
              (∏ i : Fin k, (shell t).indicator (fun _ ↦ (1 : ℝ)) (v' i)) = 0
          · simp [hv'_supp]
          · have hv'_box := h_supp ht_pos ht_le v' hv'_supp
            have hpair : dist (v₀, v') ((c : E), v') < δ := by
              rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
              exact hdist_vc
            have hΦ_diff : |Φ (Fin.cons v₀ v') - Φ (Fin.cons (c : E) v')| ≤ η := by
              simpa [Real.dist_eq] using
                (hδ (v₀, v') ⟨hv₀, hv'_box⟩ ((c : E), v') ⟨c.2, hv'_box⟩ hpair).le
            exact mul_le_mul_of_nonneg_left hΦ_diff (h_ind_nn t v')
        rw [integral_const_mul] at h_int_le
        calc
          (t⁻¹) ^ k *
              |∫ v' : Fin k → E,
                ((∏ i : Fin k, (shell t).indicator (fun _ ↦ (1 : ℝ)) (v' i)) *
                    Φ (Fin.cons v₀ v') -
                  (∏ i : Fin k, (shell t).indicator (fun _ ↦ (1 : ℝ)) (v' i)) *
                    Φ (Fin.cons (c : E) v')) ∂Measure.pi fun _ ↦ μ|
            ≤ (t⁻¹) ^ k *
                (η * ∫ v' : Fin k → E,
                  ∏ i : Fin k, (shell t).indicator (fun _ ↦ (1 : ℝ)) (v' i)
                  ∂Measure.pi fun _ ↦ μ) :=
              mul_le_mul_of_nonneg_left h_int_le (pow_nonneg (inv_nonneg.mpr ht_pos.le) k)
          _ = η * ((t⁻¹) ^ k * ∫ v' : Fin k → E,
                ∏ i : Fin k, (shell t).indicator (fun _ ↦ (1 : ℝ)) (v' i)
                ∂Measure.pi fun _ ↦ μ) := by ring
          _ ≤ η * C₁ := mul_le_mul_of_nonneg_left hmass.le hη.le
      have hF₀_cv : |F₀ (c : E) - F₀ v₀| ≤ η * C₁ := by
        dsimp [F₀]
        rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hc₀.le k)]
        have h_int_le :
            |(∫ x' : Fin k → S, Φ (Fin.cons (c : E) (fun i ↦ (x' i : E)))
                ∂Measure.pi fun _ ↦ ν) -
              (∫ x' : Fin k → S, Φ (Fin.cons v₀ (fun i ↦ (x' i : E)))
                ∂Measure.pi fun _ ↦ ν)| ≤ η := by
          have hintS : ∀ w ∈ K, Integrable
              (fun x' : Fin k → S ↦ Φ (Fin.cons w (fun i ↦ (x' i : E))))
              (Measure.pi fun _ ↦ ν) := by
            intro w _
            have hcS : Continuous (fun x' : Fin k → S ↦
                Φ (Fin.cons w (fun i ↦ (x' i : E)))) :=
              hcont_cons.comp ((continuous_const.prodMk continuous_id).comp
                (continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)))
            obtain ⟨M, hM⟩ := hbox_comp.exists_bound_of_continuousOn
              (hcont_cons.comp (continuous_const.prodMk continuous_id)).continuousOn
            exact Integrable.of_bound hcS.aestronglyMeasurable M
              (Filter.Eventually.of_forall fun x' ↦
                hM (fun i ↦ (x' i : E)) fun i _ ↦ hS_sub (x' i).2)
          rw [← integral_sub (hintS (c : E) c.2) (hintS v₀ hv₀)]
          refine le_trans abs_integral_le_integral_abs ?_
          have hprob : IsProbabilityMeasure (Measure.pi fun _ : Fin k ↦ ν) := inferInstance
          calc
            (∫ x' : Fin k → S,
                |Φ (Fin.cons (c : E) (fun i ↦ (x' i : E))) -
                  Φ (Fin.cons v₀ (fun i ↦ (x' i : E)))| ∂Measure.pi fun _ ↦ ν)
              ≤ (∫ _ : Fin k → S, η ∂Measure.pi fun _ ↦ ν) := by
                refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
                  (integrable_const η) (Filter.Eventually.of_forall fun x' ↦ ?_)
                have hx'_box : (fun i : Fin k ↦ (x' i : E)) ∈ box := fun i _ ↦ hS_sub (x' i).2
                have hpair :
                    dist ((c : E), fun i ↦ (x' i : E)) (v₀, fun i ↦ (x' i : E)) < δ := by
                  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]
                  exact hdist_vc
                simpa [Real.dist_eq] using
                  (hδ ((c : E), fun i ↦ (x' i : E)) ⟨c.2, hx'_box⟩
                    (v₀, fun i ↦ (x' i : E)) ⟨hv₀, hx'_box⟩ hpair).le
            _ = η := by simp
        calc
          c₀ ^ k *
              |(∫ x' : Fin k → S, Φ (Fin.cons (c : E) (fun i ↦ (x' i : E)))
                  ∂Measure.pi fun _ ↦ ν) -
                (∫ x' : Fin k → S, Φ (Fin.cons v₀ (fun i ↦ (x' i : E)))
                  ∂Measure.pi fun _ ↦ ν)|
            ≤ c₀ ^ k * η := mul_le_mul_of_nonneg_left h_int_le (pow_nonneg hc₀.le k)
          _ ≤ C₁ * η := by
              have hle : c₀ ^ k ≤ C₁ := by dsimp [C₁]; linarith
              exact mul_le_mul_of_nonneg_right hle hη.le
          _ = η * C₁ := mul_comm _ _
      have hηC : η * C₁ = ε / 3 := by
        dsimp [η]
        field_simp
      have htri : |F t v₀ - F₀ v₀| ≤
          |F t v₀ - F t (c : E)| + |F t (c : E) - F₀ (c : E)| + |F₀ (c : E) - F₀ v₀| := by
        have h1 : F t v₀ - F₀ v₀ =
            (F t v₀ - F t (c : E) + (F t (c : E) - F₀ (c : E))) +
              (F₀ (c : E) - F₀ v₀) := by ring
        rw [h1]
        linarith [abs_add_le (F t v₀ - F t (c : E) + (F t (c : E) - F₀ (c : E)))
            (F₀ (c : E) - F₀ v₀),
          abs_add_le (F t v₀ - F t (c : E)) (F t (c : E) - F₀ (c : E))]
      linarith [htri, hF_vc, hcent c hc_mem, hF₀_cv]
    have hshell0_lim :
        Tendsto
          (fun t : ℝ ↦ t⁻¹ * ∫ v₀ : E, (shell t).indicator (fun _ ↦ (1 : ℝ)) v₀ ∂μ)
          (nhdsWithin 0 (Ioi 0)) (nhds c₀) := by
      simpa using h1d (q := fun _ : E ↦ (1 : ℝ)) continuous_const
    have hdiff : Tendsto
        (fun t : ℝ ↦
          t⁻¹ * ∫ v₀ : E, (shell t).indicator (fun _ ↦ (1 : ℝ)) v₀ * F t v₀ ∂μ -
          t⁻¹ * ∫ v₀ : E, (shell t).indicator (fun _ ↦ (1 : ℝ)) v₀ * F₀ v₀ ∂μ)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      let M₀ : ℝ := c₀ + 1
      have hM₀ : 0 < M₀ := by linarith
      have hev1 := hunif_F (ε / (2 * M₀)) (by positivity)
      have hev2 : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
          (t⁻¹ * ∫ v₀ : E, (shell t).indicator (fun _ ↦ (1 : ℝ)) v₀ ∂μ) < M₀ := by
        have h := Metric.tendsto_nhds.mp hshell0_lim 1 zero_lt_one
        filter_upwards [h] with t ht
        rw [Real.dist_eq, abs_lt] at ht
        linarith [ht.2]
      have hIoo : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), t ∈ Ioo (0 : ℝ) 1 :=
        Ioo_mem_nhdsGT zero_lt_one
      have hev_all := hIoo.and (hev1.and hev2)
      rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hev_all
      obtain ⟨δ, hδ_pos, hδ⟩ := hev_all
      refine ⟨δ, hδ_pos, fun {t} ht_mem ht_dist ↦ ?_⟩
      obtain ⟨⟨ht_pos, ht_lt1⟩, hF_unif, hmass0⟩ := hδ ⟨ht_dist, ht_mem⟩
      have hset0_meas : MeasurableSet (shell t) := hshell_meas ht_pos ht_lt1.le
      have hsub0 : shell t ⊆ K := hshell_sub ht_pos ht_lt1.le
      have hint_Ft : Integrable
          (fun v₀ : E ↦ (shell t).indicator (fun _ ↦ (1 : ℝ)) v₀ * F t v₀) μ := by
        simp_rw [indicator_one_mul_eq_indicator]
        have hF_smeas : StronglyMeasurable (F t) := by
          dsimp [F]
          refine (StronglyMeasurable.integral_prod_right'
            (f := fun p : E × (Fin k → E) ↦
              (∏ i : Fin k, (shell t).indicator (fun _ ↦ (1 : ℝ)) (p.2 i)) *
                Φ (Fin.cons p.1 p.2)) ?_).const_mul ((t⁻¹) ^ k)
          refine (Measurable.mul ?_ hcont_cons.measurable).stronglyMeasurable
          exact Finset.measurable_prod _ fun i _ ↦
            (measurable_const.indicator hset0_meas).comp
              ((measurable_pi_apply i).comp measurable_snd)
        obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hF₀_cont.continuousOn
        refine (Measure.integrableOn_of_bounded (M := M + ε / (2 * M₀))
          (lt_of_le_of_lt (measure_mono hsub0) hK_comp.measure_lt_top).ne
          hF_smeas.aestronglyMeasurable ?_).integrable_indicator hset0_meas
        filter_upwards [ae_restrict_mem hset0_meas] with v₀ hv₀
        have hv₀_b := hsub0 hv₀
        have h1 := (hF_unif v₀ hv₀_b).le
        have h2 := hM v₀ hv₀_b
        rw [Real.norm_eq_abs] at h2 ⊢
        linarith [abs_sub_abs_le_abs_sub (F t v₀) (F₀ v₀)]
      have hint_F₀ : Integrable
          (fun v₀ : E ↦ (shell t).indicator (fun _ ↦ (1 : ℝ)) v₀ * F₀ v₀) μ := by
        simp_rw [indicator_one_mul_eq_indicator]
        obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hF₀_cont.continuousOn
        refine (Measure.integrableOn_of_bounded (M := M)
          (lt_of_le_of_lt (measure_mono hsub0) hK_comp.measure_lt_top).ne
          hF₀_cont.aestronglyMeasurable ?_).integrable_indicator hset0_meas
        filter_upwards [ae_restrict_mem hset0_meas] with v₀ hv₀
        exact hM v₀ (hsub0 hv₀)
      rw [Real.dist_eq, sub_zero, ← mul_sub, ← integral_sub hint_Ft hint_F₀, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr ht_pos.le)]
      have hint_one : Integrable ((shell t).indicator (fun _ ↦ (1 : ℝ))) μ :=
        (Measure.integrableOn_of_bounded (M := 1)
          (lt_of_le_of_lt (measure_mono hsub0) hK_comp.measure_lt_top).ne
          aestronglyMeasurable_const
          (Filter.Eventually.of_forall fun _ ↦ by simp)).integrable_indicator hset0_meas
      have h_le :
          |∫ v₀ : E,
            ((shell t).indicator (fun _ ↦ (1 : ℝ)) v₀ * F t v₀ -
              (shell t).indicator (fun _ ↦ (1 : ℝ)) v₀ * F₀ v₀) ∂μ| ≤
          (ε / (2 * M₀)) * ∫ v₀ : E, (shell t).indicator (fun _ ↦ (1 : ℝ)) v₀ ∂μ := by
        rw [← integral_const_mul]
        refine le_trans abs_integral_le_integral_abs (integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (hint_one.const_mul _) (Filter.Eventually.of_forall fun v₀ ↦ ?_))
        by_cases hv₀ : v₀ ∈ shell t
        · simp only [indicator_of_mem hv₀, one_mul, mul_one]
          exact (hF_unif v₀ (hsub0 hv₀)).le
        · simp [indicator_of_notMem hv₀]
      calc
        t⁻¹ * |∫ v₀ : E,
            ((shell t).indicator (fun _ ↦ (1 : ℝ)) v₀ * F t v₀ -
              (shell t).indicator (fun _ ↦ (1 : ℝ)) v₀ * F₀ v₀) ∂μ|
          ≤ t⁻¹ * ((ε / (2 * M₀)) *
              ∫ v₀ : E, (shell t).indicator (fun _ ↦ (1 : ℝ)) v₀ ∂μ) :=
            mul_le_mul_of_nonneg_left h_le (inv_nonneg.mpr ht_pos.le)
        _ = (ε / (2 * M₀)) *
              (t⁻¹ * ∫ v₀ : E, (shell t).indicator (fun _ ↦ (1 : ℝ)) v₀ ∂μ) := by ring
        _ ≤ (ε / (2 * M₀)) * M₀ := mul_le_mul_of_nonneg_left hmass0.le (by positivity)
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε
    have hrew : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
        ((t⁻¹) ^ (k + 1) * ∫ v : Fin (k + 1) → E,
          (∏ i : Fin (k + 1), (shell t).indicator (fun _ ↦ (1 : ℝ)) (v i)) * Φ v
          ∂Measure.pi fun _ ↦ μ) =
        t⁻¹ * ∫ v₀ : E, (shell t).indicator (fun _ ↦ (1 : ℝ)) v₀ * F t v₀ ∂μ := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have ht_pos : 0 < t := ht.1
      have ht_le : t ≤ 1 := ht.2.le
      have hmpE := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ) 0
      rw [← hmpE.symm.integral_comp'
        (fun v : Fin (k + 1) → E ↦
          (∏ i : Fin (k + 1), (shell t).indicator (fun _ ↦ (1 : ℝ)) (v i)) * Φ v)]
      have hcont_symm : Continuous (fun p : E × (Fin k → E) ↦ eE.symm p) := by
        have hcons : ∀ p : E × (Fin k → E), eE.symm p = Fin.cons p.1 p.2 := fun p ↦
          MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons p.1 p.2
        simp_rw [hcons]
        refine continuous_pi fun j ↦ ?_
        exact Fin.cases continuous_fst (fun i ↦ (continuous_apply i).comp continuous_snd) j
      let pbox : Set (E × (Fin k → E)) := K ×ˢ box
      have hpbox_comp : IsCompact pbox := hK_comp.prod hbox_comp
      have hint_prod : Integrable (fun p : E × (Fin k → E) ↦
          (∏ i : Fin (k + 1), (shell t).indicator (fun _ ↦ (1 : ℝ)) (eE.symm p i)) *
            Φ (eE.symm p)) (μ.prod (Measure.pi fun _ ↦ μ)) := by
        obtain ⟨M, hM⟩ := hpbox_comp.exists_bound_of_continuousOn
          (hΦ.comp hcont_symm).continuousOn
        have hmeas_int : Measurable (fun p : E × (Fin k → E) ↦
            (∏ i : Fin (k + 1), (shell t).indicator (fun _ ↦ (1 : ℝ)) (eE.symm p i)) *
              Φ (eE.symm p)) := by
          refine Measurable.mul ?_ (hΦ.measurable.comp hcont_symm.measurable)
          exact Finset.measurable_prod _ fun j _ ↦
            (measurable_const.indicator (hshell_meas ht_pos ht_le)).comp
              ((measurable_pi_apply j).comp hcont_symm.measurable)
        have heq_pind : (fun p : E × (Fin k → E) ↦
            (∏ i : Fin (k + 1), (shell t).indicator (fun _ ↦ (1 : ℝ)) (eE.symm p i)) *
              Φ (eE.symm p)) =
            pbox.indicator (fun p : E × (Fin k → E) ↦
              (∏ i : Fin (k + 1), (shell t).indicator (fun _ ↦ (1 : ℝ)) (eE.symm p i)) *
                Φ (eE.symm p)) := by
          funext p
          by_cases hp : p ∈ pbox
          · rw [indicator_of_mem hp]
          · rw [indicator_of_notMem hp]
            have h0 : (∏ i : Fin (k + 1),
                (shell t).indicator (fun _ ↦ (1 : ℝ)) (eE.symm p i)) = 0 := by
              by_contra hne
              apply hp
              have hall : ∀ j : Fin (k + 1), eE.symm p j ∈ shell t := by
                intro j
                by_contra hnj
                exact hne (Finset.prod_eq_zero (Finset.mem_univ j) (indicator_of_notMem hnj _))
              refine ⟨?_, fun i _ ↦ ?_⟩
              · have h0' := hall 0
                rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons,
                  Fin.cons_zero] at h0'
                exact hshell_sub ht_pos ht_le h0'
              · have hi' := hall i.succ
                rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons,
                  Fin.cons_succ] at hi'
                exact hshell_sub ht_pos ht_le hi'
            rw [h0, zero_mul]
        rw [heq_pind]
        refine (Measure.integrableOn_of_bounded (M := max M 0) hpbox_comp.measure_lt_top.ne
          hmeas_int.aestronglyMeasurable ?_).integrable_indicator hpbox_comp.measurableSet
        filter_upwards [ae_restrict_mem hpbox_comp.measurableSet] with p hp
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg
            (Finset.prod_nonneg fun j _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
        calc
          (∏ i : Fin (k + 1), _) * |Φ (eE.symm p)|
            ≤ 1 * max M 0 :=
              mul_le_mul (prod_setIndicator_one_le_one Finset.univ (shell t) (eE.symm p))
                (le_trans (hM p hp) (le_max_left _ _)) (abs_nonneg _) zero_le_one
          _ = max M 0 := one_mul _
      rw [integral_prod _ hint_prod, pow_succ', mul_assoc, ← integral_const_mul]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun v₀ ↦ ?_)
      have h_split : ∀ v' : Fin k → E,
          (∏ i : Fin (k + 1),
            (shell t).indicator (fun _ ↦ (1 : ℝ)) (eE.symm (v₀, v') i)) *
            Φ (eE.symm (v₀, v')) =
          (shell t).indicator (fun _ ↦ (1 : ℝ)) v₀ *
            ((∏ i : Fin k, (shell t).indicator (fun _ ↦ (1 : ℝ)) (v' i)) *
              Φ (Fin.cons v₀ v')) := by
        intro v'
        have hcons : eE.symm (v₀, v') = Fin.cons v₀ v' := by
          funext j
          rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
        rw [hcons, Fin.prod_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
        ring
      simp_rw [h_split, integral_const_mul]
      by_cases hv₀ : v₀ ∈ shell t
      · rw [indicator_of_mem hv₀]
        dsimp [F]
        ring
      · rw [indicator_of_notMem hv₀]
        ring
    have hlim_sum := hdiff.add hlim₀
    rw [zero_add] at hlim_sum
    refine hlim_sum.congr' ?_
    filter_upwards [hrew] with t ht
    simp only [indicator_one_mul_eq_indicator] at ht ⊢
    rw [ht]
    ring

/-- `k`-fold radial shell limit on `(EuclideanSpace ℝ (Fin n)) ^ k`: for `n ≥ 1` and continuous
`Φ : (Fin k → EuclideanSpace ℝ (Fin n)) → ℝ`,
`(t⁻¹) ^ k * ∫ v, (∏ i, (Icc 1 (1 + t)).indicator (fun _ ↦ 1) ‖v i‖) * Φ v` converges as
`t → 0⁺` to `(MvPolynomial.sphereSurfaceArea n) ^ k * ∫ x, Φ (fun i ↦ (x i : ...))` against the
`k`-fold product of `TauCeti.Probability.uniformSphereMeasure`. -/
theorem tendsto_one_div_pow_integral_cols_shell (n : ℕ) [NeZero n] (k : ℕ)
    {Φ : (Fin k → EuclideanSpace ℝ (Fin n)) → ℝ} (hΦ : Continuous Φ) :
    Tendsto
      (fun t : ℝ ↦
        (t⁻¹) ^ k * ∫ v : Fin k → EuclideanSpace ℝ (Fin n),
          (∏ i : Fin k, (Icc (1 : ℝ) (1 + t)).indicator (fun _ ↦ (1 : ℝ)) ‖v i‖) * Φ v)
      (nhdsWithin 0 (Ioi 0))
      (nhds ((MvPolynomial.sphereSurfaceArea n) ^ k *
        ∫ x : Fin k → sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          Φ (fun i ↦ (x i : EuclideanSpace ℝ (Fin n)))
          ∂Measure.pi fun _ ↦
            TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))) := by
  rw [volume_pi]
  exact tendsto_one_div_pow_integral_pi_shell
    (volume : Measure (EuclideanSpace ℝ (Fin n)))
    (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
    (fun t ↦ {v : EuclideanSpace ℝ (Fin n) | ‖v‖ ∈ Icc (1 : ℝ) (1 + t)})
    (closedBall (0 : EuclideanSpace ℝ (Fin n)) 2) (MvPolynomial.sphereSurfaceArea n)
    (isCompact_closedBall 0 2) ⟨0, mem_closedBall_self (by norm_num)⟩
    (fun _ _ ↦ measurableSet_Icc.preimage continuous_norm.measurable)
    (fun {t} _ ht_le v hv ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [hv.2])
    (fun v hv ↦ by
      rw [mem_sphere_zero_iff_norm] at hv
      rw [Metric.mem_closedBall, dist_zero_right, hv]
      norm_num)
    (MvPolynomial.sphereSurfaceArea_pos (NeZero.pos n))
    (fun {q} hq ↦ by
      simpa [indicator_one_mul_eq_indicator] using
        tendsto_one_div_mul_integral_indicator_norm_Icc n hq.continuousOn)
    k hΦ

/-- `k`-fold quadratic-perturbation shell limit on `Fin k → ℝ`: for `c > 0` and continuous
`B : (Fin k → ℝ) → ℝ`,
`(t⁻¹) ^ k * ∫ d, (∏ i, (Icc 1 (1 + t + c * t ^ 2)).indicator (fun _ ↦ 1) (d i)) * B d`
converges as `t → 0⁺` to `B fun _ ↦ 1`. -/
theorem tendsto_one_div_pow_integral_quad_shell (c : ℝ) (hc : 0 < c) (k : ℕ)
    {B : (Fin k → ℝ) → ℝ} (hB : Continuous B) :
    Tendsto
      (fun t : ℝ ↦
        (t⁻¹) ^ k * ∫ d : Fin k → ℝ,
          (∏ i : Fin k, (Icc (1 : ℝ) (1 + t + c * t ^ 2)).indicator (fun _ ↦ (1 : ℝ)) (d i)) *
            B d)
      (nhdsWithin 0 (Ioi 0))
      (nhds (B fun _ ↦ 1)) := by
  let p1 : ({(1 : ℝ)} : Set ℝ) := ⟨1, mem_singleton 1⟩
  have hrhs : ((1 : ℝ) ^ k * ∫ x : Fin k → ({(1 : ℝ)} : Set ℝ),
      B (fun i ↦ (x i : ℝ)) ∂Measure.pi fun _ ↦ Measure.dirac p1) = B fun _ ↦ 1 := by
    have hunique : ∀ x : Fin k → ({(1 : ℝ)} : Set ℝ), x = fun _ ↦ p1 := by
      intro x
      funext i
      exact Subtype.ext (mem_singleton_iff.mp (x i).2)
    have hconst : (fun x : Fin k → ({(1 : ℝ)} : Set ℝ) ↦ B (fun i ↦ (x i : ℝ))) =
        fun _ ↦ B fun _ ↦ 1 := by
      funext x
      rw [hunique x]
    rw [one_pow, one_mul, hconst, integral_const, Measure.real, measure_univ,
      ENNReal.toReal_one, one_smul]
  rw [volume_pi, ← hrhs]
  exact tendsto_one_div_pow_integral_pi_shell (volume : Measure ℝ)
    ({(1 : ℝ)} : Set ℝ) (Measure.dirac p1)
    (fun t ↦ Icc (1 : ℝ) (1 + t + c * t ^ 2)) (Icc (0 : ℝ) (2 + c)) 1
    isCompact_Icc ⟨(1 : ℝ), ⟨zero_le_one, by linarith⟩⟩
    (fun _ _ ↦ measurableSet_Icc)
    (fun {t} ht_pos ht_le x hx ↦ by
      have hsq : t ^ 2 ≤ 1 := by nlinarith [ht_pos, ht_le]
      exact ⟨by linarith [hx.1], by nlinarith [hx.2]⟩)
    (fun x hx ↦ by
      rw [mem_singleton_iff] at hx
      rw [hx]
      exact ⟨zero_le_one, by linarith⟩)
    zero_lt_one
    (fun {q} hq ↦ by
      simpa [indicator_one_mul_eq_indicator, p1] using
        tendsto_one_div_mul_integral_indicator_Icc_quad_univ hc hq)
    k hB

end Papers.arxiv_2506_02220

end
