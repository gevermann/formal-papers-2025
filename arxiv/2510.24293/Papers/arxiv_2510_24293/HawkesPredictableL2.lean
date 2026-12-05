module

/- Source paper attribution (adapted work):
   Title: "Functional Laws of Large Numbers for Marked Hawkes Processes and Compound Marked
     Hawkes Processes"
   Authors: Tomasz R. Bielecki, Jacek Jakubowski, Mariusz Niewęgłowski, and Anatoliy Swishchuk
   Source: arXiv:2510.24293 (arXiv:2510.24293v1), https://arxiv.org/abs/2510.24293
   Copyright © 2025 Tomasz R. Bielecki, Jacek Jakubowski, Mariusz Niewęgłowski, and
     Anatoliy Swishchuk.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
     https://creativecommons.org/licenses/by/4.0/
     Legal code (including Section 5 disclaimer of warranties, provided without warranties):
     https://creativecommons.org/licenses/by/4.0/legalcode
   Adaptation notice: This Lean 4 module is an AI-generated formalization adapted and modified
     from the source preprint above. No endorsement by the original authors is implied. -/

public import Papers.arxiv_2510_24293.HawkesFirstMoment

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Predictable Stochastic Integral $L^2$ Bounds (Lemma 3.5)

Formalizes Lemma 3.5 (`\label{lem:predict}`, `(3.21)` and `(3.22)`) of `arXiv:2510.24293v1`
(Section 3), bounding the uniform second moments on $[0, T]$ of the predictable stochastic
integrals $\int_0^t (\int_0^{t-s} F(w)\,dw)\,dM(s, A)$ and
$\int_0^t \int_{\mathcal{X}} (\int_0^{t-u} f(s, x)\,ds)\,\widetilde{N}(du, dx)$ via the
Kabanov–Itô $L^2$-isometry and the uniform first-moment intensity bound `(3.9)`.

## Main declarations

- `IsMarkedHawkesThinning.integral_sq_predict_meanKernel_le`: Lemma 3.5 (`\label{lem:predict}`,
  `(3.21)`).
- `IsMarkedHawkesThinning.integral_sq_predict_kernel_le`: Lemma 3.5 (`\label{lem:predict}`,
  `(3.22)`).

## Source correspondence

`arXiv:2510.24293v1`, Section 3:
- Lemma 3.5 (`\label{lem:predict}`, `(3.21)`): `integral_sq_predict_meanKernel_le`.
- Lemma 3.5 (`\label{lem:predict}`, `(3.22)`): `integral_sq_predict_kernel_le`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_24293

section PredictableL2

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  {P : Measure Ω} {Q : Measure 𝒳} {m : ℝ} {f : ℝ × 𝒳 → ℝ}
  {N : MarkedPointProcess Ω 𝒳} {𝒩 : Ω → Measure (ℝ × (𝒳 × ℝ))}

namespace IsMarkedHawkesThinning

/-- Pointwise-in-$t$ version of Lemma 3.5, part 1 (`\label{lem:predict}`, `(3.21)`) for
$0 \le t \le T$. -/
theorem integral_sq_predict_meanKernel_at_le [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {A : Set 𝒳} (hA : MeasurableSet A)
    {t T : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ∫ ω,
        ((∫ p in Ioc 0 t ×ˢ univ,
            A.indicator (fun _ ↦ (1 : ℝ)) p.2 *
              (∫ w in Ioc 0 (t - p.1), hawkesMeanKernel Q f w) ∂(N.pointMeasure ω)) -
          Q.real A * ∫ s in Ioc 0 t,
            (∫ w in Ioc 0 (t - s), hawkesMeanKernel Q f w) *
              hawkesIntensityOfMeasure m f (N.pointMeasure ω) s) ^ 2 ∂P ≤
      Q.real A * (∫ w in Ici 0, hawkesMeanKernel Q f w) ^ 2 *
        m * (1 + ∫ r in Ici 0, hawkesResolvent Q f r) * T := by
  have ht : t ∈ Icc 0 T := ⟨ht0, htT⟩
  let F := hawkesMeanKernel Q f
  have hF₀ : ∀ u ≥ 0, 0 ≤ F u := fun u _ ↦ hawkesMeanKernel_nonneg Q hf₀ u
  let F1 := ∫ w in Ici 0, F w
  have hF1_nn : 0 ≤ F1 :=
    setIntegral_nonneg measurableSet_Ici fun w _ ↦ hawkesMeanKernel_nonneg Q hf₀ w
  let Mlam := m * (1 + ∫ r in Ici 0, hawkesResolvent Q f r)
  have hM_nn : 0 ≤ Mlam := mul_nonneg hm (add_nonneg zero_le_one
    (setIntegral_nonneg measurableSet_Ici fun r _ ↦ hawkesResolvent_nonneg Q f r))
  have hm_intF : Measurable (fun u : ℝ ↦ ∫ w in Ioc 0 (t - u), F w) := by
    have h_ind : Measurable (fun q : ℝ × ℝ ↦ if 0 < q.1 ∧ q.1 ≤ t - q.2 then F q.1 else 0) :=
      Measurable.ite
        ((measurableSet_Ioi.preimage measurable_fst).inter
          (measurableSet_le measurable_fst (measurable_const.sub measurable_snd)))
        ((measurable_hawkesMeanKernel hf).comp measurable_fst)
        measurable_const
    have heq : (fun u : ℝ ↦ ∫ w in Ioc 0 (t - u), F w) =
        fun u ↦ ∫ w, (if 0 < w ∧ w ≤ t - u then F w else 0) ∂volume := by
      ext u
      rw [← integral_indicator measurableSet_Ioc]
      congr 1; ext w; simp [Set.indicator_apply, mem_Ioc]
    rw [heq]
    exact h_ind.stronglyMeasurable.integral_prod_left'.measurable
  let g : ℝ × 𝒳 → ℝ := fun p ↦
    A.indicator (fun _ ↦ (1 : ℝ)) p.2 * ∫ w in Ioc 0 (t - p.1), F w
  have hg : Measurable g :=
    (measurable_const.indicator (measurable_snd hA)).mul (hm_intF.comp measurable_fst)
  have hC : ∀ s x, |g (s, x)| ≤ F1 := fun s x ↦ by
    dsimp only [g]
    have hnn : 0 ≤ ∫ w in Ioc 0 (t - s), F w :=
      setIntegral_nonneg measurableSet_Ioc fun w hw ↦ hF₀ w hw.1.le
    have hle : ∫ w in Ioc 0 (t - s), F w ≤ F1 :=
      setIntegral_mono_set hFi (ae_restrict_of_forall_mem measurableSet_Ici fun w hw ↦ hF₀ w hw)
        (Eventually.of_forall fun w hw ↦ hw.1.le)
    by_cases hx : x ∈ A
    · simp [hx, abs_of_nonneg hnn, hle]
    · simp [hx, hF1_nn]
  have hsq := h.integral_sq_compensated_eq hm hf hf₀ hbdd ht.1
    (fun s _ ↦ h.integrable_hawkesIntensity hm hf hf₀ hbdd hFi hFlt s)
    (fun s _ ↦ h.integral_hawkesIntensity_le hm hf hf₀ hbdd hFi hFlt s) hg hC
  have hrewrite :
      (∫ ω, ((∫ p in Ioc 0 t ×ˢ univ,
          A.indicator (fun _ ↦ (1 : ℝ)) p.2 *
            (∫ w in Ioc 0 (t - p.1), F w) ∂(N.pointMeasure ω)) -
        Q.real A * ∫ s in Ioc 0 t,
          (∫ w in Ioc 0 (t - s), F w) *
            hawkesIntensityOfMeasure m f (N.pointMeasure ω) s) ^ 2 ∂P) =
      ∫ s in Ioc 0 t, (∫ x, (g (s, x)) ^ 2 ∂Q) *
        ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) s ∂P := by
    refine (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)).trans hsq
    congr 2
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    have hg_int : (∫ x, g (s, x) ∂Q) = Q.real A * ∫ w in Ioc 0 (t - s), F w := by
      dsimp only [g]
      rw [integral_mul_const, integral_indicator_const _ hA, smul_eq_mul, mul_one]
    rw [hg_int, mul_assoc]
  rw [hrewrite]
  have hgsq (s : ℝ) : (∫ x, (g (s, x)) ^ 2 ∂Q) =
      Q.real A * (∫ w in Ioc 0 (t - s), F w) ^ 2 := by
    have hfun : (fun x ↦ (g (s, x)) ^ 2) =
        A.indicator (fun _ ↦ (∫ w in Ioc 0 (t - s), F w) ^ 2) := by
      ext x; dsimp only [g]; by_cases hx : x ∈ A <;> simp [hx]
    rw [hfun, integral_indicator_const _ hA, smul_eq_mul]
  simp_rw [hgsq]
  have hinner_le (s : ℝ) :
      Q.real A * (∫ w in Ioc 0 (t - s), F w) ^ 2 *
        (∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) s ∂P) ≤
      Q.real A * F1 ^ 2 * Mlam := by
    have hnn_w : 0 ≤ ∫ w in Ioc 0 (t - s), F w :=
      setIntegral_nonneg measurableSet_Ioc fun w hw ↦ hF₀ w hw.1.le
    have hle_w : ∫ w in Ioc 0 (t - s), F w ≤ F1 :=
      setIntegral_mono_set hFi (ae_restrict_of_forall_mem measurableSet_Ici fun w hw ↦ hF₀ w hw)
        (Eventually.of_forall fun w hw ↦ hw.1.le)
    have hsq_le : (∫ w in Ioc 0 (t - s), F w) ^ 2 ≤ F1 ^ 2 :=
      pow_le_pow_left₀ hnn_w hle_w 2
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hsq_le measureReal_nonneg)
      (h.integral_hawkesIntensity_le hm hf hf₀ hbdd hFi hFlt s)
      (integral_nonneg fun ω ↦ hawkesIntensityOfMeasure_nonneg hm hf₀ _ s)
      (mul_nonneg measureReal_nonneg (sq_nonneg F1))
  have hint_lhs : IntegrableOn (fun s ↦ Q.real A * (∫ w in Ioc 0 (t - s), F w) ^ 2 *
      ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) s ∂P) (Ioc 0 t) := by
    have hcfg_m : Measurable (fun q : Ω × ℝ ↦ hawkesIntensityCfg m f (𝒩 q.1) q.2) :=
      @Measurable.comp (Ω × ℝ) (Measure (ℝ × (𝒳 × ℝ)) × ℝ) ℝ
        inferInstance inferInstance inferInstance
        (fun p ↦ hawkesIntensityCfg m f p.1 p.2)
        (fun q ↦ (𝒩 q.1, q.2))
        (measurable_hawkesIntensityCfg m hf hf₀)
        (Measurable.prodMk (h.isPoissonRandomMeasure.measurable.comp measurable_fst) measurable_snd)
    have haesm_elam : AEStronglyMeasurable
        (fun s ↦ ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) s ∂P) volume :=
      (hcfg_m.stronglyMeasurable.integral_prod_left' (μ := P)).aestronglyMeasurable.congr
        (Eventually.of_forall fun s ↦ integral_congr_ae
          (h.ae_hawkesIntensity_eq_hawkesIntensityCfg.mono fun ω hω ↦ (hω s).symm))
    have hm_w : Measurable (fun s : ℝ ↦ Q.real A * (∫ w in Ioc 0 (t - s), F w) ^ 2) :=
      measurable_const.mul (hm_intF.pow_const 2)
    exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)
      (C := Q.real A * F1 ^ 2 * Mlam)).mono'
      (hm_w.aestronglyMeasurable.mul haesm_elam).restrict
      ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
          (mul_nonneg measureReal_nonneg (sq_nonneg _))
          (integral_nonneg fun ω ↦ hawkesIntensityOfMeasure_nonneg hm hf₀ _ s))]
        exact hinner_le s)
  calc
    ∫ s in Ioc 0 t, Q.real A * (∫ w in Ioc 0 (t - s), F w) ^ 2 *
        ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) s ∂P
        ≤ ∫ _ in Ioc 0 t, Q.real A * F1 ^ 2 * Mlam :=
          setIntegral_mono_on hint_lhs (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            measurableSet_Ioc fun s _ ↦ hinner_le s
    _ = Q.real A * F1 ^ 2 * Mlam * t := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal ht.1, mul_comm]
    _ ≤ Q.real A * (∫ w in Ici 0, hawkesMeanKernel Q f w) ^ 2 *
          m * (1 + ∫ r in Ici 0, hawkesResolvent Q f r) * T := by
          have hle := mul_le_mul_of_nonneg_left ht.2
            (mul_nonneg (mul_nonneg (measureReal_nonneg (μ := Q) (s := A)) (sq_nonneg F1)) hM_nn)
          exact hle.trans_eq (by dsimp only [F1, F, Mlam]; ring)

/-- **Lemma 3.5, part 1** (`\label{lem:predict}`, `(3.21)`):
$$\sup_{t \in [0, T]} \mathbb{E}\left[\left|\int_0^t
  \left(\int_0^{t-s} F(w)\,dw\right)\,dM(s, A)\right|^2\right]
  \le Q(A) \|F\|_{L^1}^2 m (1 + \|R\|_{L^1}) T.$$ -/
theorem integral_sq_predict_meanKernel_le [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {A : Set 𝒳} (hA : MeasurableSet A)
    {T : ℝ} (hT : 0 ≤ T) :
    sSup ((fun t : ℝ ↦ ∫ ω,
        ((∫ p in Ioc 0 t ×ˢ univ,
            A.indicator (fun _ ↦ (1 : ℝ)) p.2 *
              (∫ w in Ioc 0 (t - p.1), hawkesMeanKernel Q f w) ∂(N.pointMeasure ω)) -
          Q.real A * ∫ s in Ioc 0 t,
            (∫ w in Ioc 0 (t - s), hawkesMeanKernel Q f w) *
              hawkesIntensityOfMeasure m f (N.pointMeasure ω) s) ^ 2 ∂P) '' Icc 0 T) ≤
      Q.real A * (∫ w in Ici 0, hawkesMeanKernel Q f w) ^ 2 *
        m * (1 + ∫ r in Ici 0, hawkesResolvent Q f r) * T := by
  refine csSup_le ⟨_, 0, ⟨le_rfl, hT⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact h.integral_sq_predict_meanKernel_at_le hm hf hf₀ hbdd hFi hFlt hA ht.1 ht.2

/-- Pointwise-in-$t$ version of Lemma 3.5, part 2 (`\label{lem:predict}`, `(3.22)`) for
$0 \le t \le T$. -/
theorem integral_sq_predict_kernel_at_le [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hf_int : ∀ᵐ x ∂Q, IntegrableOn (fun t ↦ f (t, x)) (Ici 0))
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (hH_int : Integrable (fun x ↦ (hawkesMarkL1Norm f x) ^ 2) Q)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {t T : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ∫ ω,
        ((∫ p in Ioc 0 t ×ˢ univ, (∫ s in Ioc 0 (t - p.1), f (s, p.2)) ∂(N.pointMeasure ω)) -
          ∫ u in Ioc 0 t, (∫ x, (∫ s in Ioc 0 (t - u), f (s, x)) ∂Q) *
            hawkesIntensityOfMeasure m f (N.pointMeasure ω) u) ^ 2 ∂P ≤
      (∫ x, (hawkesMarkL1Norm f x) ^ 2 ∂Q) *
        m * (1 + ∫ r in Ici 0, hawkesResolvent Q f r) * T := by
  have ht : t ∈ Icc 0 T := ⟨ht0, htT⟩
  let H2 := ∫ x, (hawkesMarkL1Norm f x) ^ 2 ∂Q
  have hH2_nn : 0 ≤ H2 := integral_nonneg fun x ↦ sq_nonneg _
  let Mlam := m * (1 + ∫ r in Ici 0, hawkesResolvent Q f r)
  have hM_nn : 0 ≤ Mlam := mul_nonneg hm (add_nonneg zero_le_one
    (setIntegral_nonneg measurableSet_Ici fun r _ ↦ hawkesResolvent_nonneg Q f r))
  rcases hbdd with ⟨B, hB⟩
  let B₀ := max B 0
  have hB₀ : 0 ≤ B₀ := le_max_right B 0
  have hB' : ∀ a b, f (a, b) ≤ B₀ := fun a b ↦ (hB a b).trans (le_max_left B 0)
  let g : ℝ × 𝒳 → ℝ := fun p ↦
    if 0 < p.1 ∧ p.1 ≤ t then ∫ s in Ioc 0 (t - p.1), f (s, p.2) else 0
  have hg : Measurable g := by
    have h_ind : Measurable (fun q : ℝ × (ℝ × 𝒳) ↦
        if (0 < q.2.1 ∧ q.2.1 ≤ t) ∧ 0 < q.1 ∧ q.1 ≤ t - q.2.1 then f (q.1, q.2.2) else 0) :=
      Measurable.ite
        (((measurableSet_Ioc.preimage (measurable_fst.comp measurable_snd))).inter
          ((measurableSet_Ioi.preimage measurable_fst).inter
            (measurableSet_le measurable_fst
              (measurable_const.sub (measurable_fst.comp measurable_snd)))))
        (hf.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
        measurable_const
    have heq_g : g = fun p ↦ ∫ s,
        (if (0 < p.1 ∧ p.1 ≤ t) ∧ 0 < s ∧ s ≤ t - p.1 then f (s, p.2) else 0) ∂volume := by
      ext p
      dsimp only [g]
      by_cases hp : 0 < p.1 ∧ p.1 ≤ t
      · simp only [hp, true_and, ite_true]
        rw [← integral_indicator measurableSet_Ioc]
        congr 1; ext s; simp [Set.indicator_apply, mem_Ioc]
      · simp [hp]
    rw [heq_g]
    exact h_ind.stronglyMeasurable.integral_prod_left'.measurable
  have hC : ∀ u x, |g (u, x)| ≤ B₀ * max t 0 := fun u x ↦ by
    dsimp only [g]
    split_ifs with hu
    · have htu : 0 ≤ t - u := sub_nonneg.mpr hu.2
      have hnn : 0 ≤ ∫ s in Ioc 0 (t - u), f (s, x) :=
        setIntegral_nonneg measurableSet_Ioc fun s _ ↦ hf₀ s x
      rw [abs_of_nonneg hnn]
      calc
        ∫ s in Ioc 0 (t - u), f (s, x)
            ≤ ∫ _ in Ioc 0 (t - u), B₀ :=
              setIntegral_mono_on
                ((integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := B₀)).mono'
                  (hf.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable.restrict
                  ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ by
                    rw [Real.norm_eq_abs, abs_of_nonneg (hf₀ s x)]; exact hB' s x))
                (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
                fun s _ ↦ hB' s x
        _ = B₀ * (t - u) := by
              rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_zero,
                ENNReal.toReal_ofReal htu, mul_comm]
        _ ≤ B₀ * max t 0 :=
              mul_le_mul_of_nonneg_left
                ((sub_le_self t hu.1.le).trans (le_max_left t 0)) hB₀
    · simp [mul_nonneg hB₀ (le_max_right t 0)]
  have hsq := h.integral_sq_compensated_eq hm hf hf₀ ⟨B, hB⟩ ht.1
    (fun s _ ↦ h.integrable_hawkesIntensity hm hf hf₀ ⟨B, hB⟩ hFi hFlt s)
    (fun s _ ↦ h.integral_hawkesIntensity_le hm hf hf₀ ⟨B, hB⟩ hFi hFlt s) hg hC
  have hrewrite :
      (∫ ω, ((∫ p in Ioc 0 t ×ˢ univ, (∫ s in Ioc 0 (t - p.1), f (s, p.2)) ∂(N.pointMeasure ω)) -
        ∫ u in Ioc 0 t, (∫ x, (∫ s in Ioc 0 (t - u), f (s, x)) ∂Q) *
          hawkesIntensityOfMeasure m f (N.pointMeasure ω) u) ^ 2 ∂P) =
      ∫ u in Ioc 0 t, (∫ x, (g (u, x)) ^ 2 ∂Q) *
        ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) u ∂P := by
    refine (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)).trans hsq
    congr 2
    · refine setIntegral_congr_fun (measurableSet_Ioc.prod MeasurableSet.univ) fun p hp ↦ ?_
      dsimp only [g]; simp [hp.1.1, hp.1.2]
    · refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [g]; simp [hu.1, hu.2]
  rw [hrewrite]
  have hgsq_le (u : ℝ) : (∫ x, (g (u, x)) ^ 2 ∂Q) ≤ H2 := by
    have hgm_u : Measurable (fun x ↦ (g (u, x)) ^ 2) :=
      (hg.comp (measurable_const.prodMk measurable_id)).pow_const 2
    have hae_le : ∀ᵐ x ∂Q, (g (u, x)) ^ 2 ≤ (hawkesMarkL1Norm f x) ^ 2 := by
      filter_upwards [hf_int] with x hx
      have hnn_g : 0 ≤ g (u, x) := by
        dsimp only [g]; split_ifs
        · exact setIntegral_nonneg measurableSet_Ioc fun s _ ↦ hf₀ s x
        · exact le_rfl
      have hle_H : g (u, x) ≤ hawkesMarkL1Norm f x := by
        dsimp only [g]; split_ifs
        · rw [hawkesMarkL1Norm_apply]
          exact setIntegral_mono_set hx
            (ae_restrict_of_forall_mem measurableSet_Ici fun s _ ↦ hf₀ s x)
            (Eventually.of_forall fun s hs ↦ hs.1.le)
        · exact hawkesMarkL1Norm_nonneg hf₀ x
      exact pow_le_pow_left₀ hnn_g hle_H 2
    have hgu_int : Integrable (fun x ↦ (g (u, x)) ^ 2) Q :=
      hH_int.mono' hgm_u.aestronglyMeasurable
        (hae_le.mono fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hx)
    exact integral_mono_ae hgu_int hH_int hae_le
  have hinner_le (u : ℝ) :
      (∫ x, (g (u, x)) ^ 2 ∂Q) *
        (∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) u ∂P) ≤ H2 * Mlam :=
    mul_le_mul (hgsq_le u)
      (h.integral_hawkesIntensity_le hm hf hf₀ ⟨B, hB⟩ hFi hFlt u)
      (integral_nonneg fun ω ↦ hawkesIntensityOfMeasure_nonneg hm hf₀ _ u)
      hH2_nn
  have hint_lhs : IntegrableOn (fun u ↦ (∫ x, (g (u, x)) ^ 2 ∂Q) *
      ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) u ∂P) (Ioc 0 t) := by
    have hcfg_m : Measurable (fun q : Ω × ℝ ↦ hawkesIntensityCfg m f (𝒩 q.1) q.2) :=
      @Measurable.comp (Ω × ℝ) (Measure (ℝ × (𝒳 × ℝ)) × ℝ) ℝ
        inferInstance inferInstance inferInstance
        (fun p ↦ hawkesIntensityCfg m f p.1 p.2)
        (fun q ↦ (𝒩 q.1, q.2))
        (measurable_hawkesIntensityCfg m hf hf₀)
        (Measurable.prodMk (h.isPoissonRandomMeasure.measurable.comp measurable_fst) measurable_snd)
    have haesm_elam : AEStronglyMeasurable
        (fun u ↦ ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) u ∂P) volume :=
      (hcfg_m.stronglyMeasurable.integral_prod_left' (μ := P)).aestronglyMeasurable.congr
        (Eventually.of_forall fun u ↦ integral_congr_ae
          (h.ae_hawkesIntensity_eq_hawkesIntensityCfg.mono fun ω hω ↦ (hω u).symm))
    have hm_g2 : Measurable (fun u : ℝ ↦ ∫ x, (g (u, x)) ^ 2 ∂Q) :=
      (hg.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
    exact (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := H2 * Mlam)).mono'
      (hm_g2.aestronglyMeasurable.mul haesm_elam).restrict
      ((ae_restrict_mem measurableSet_Ioc).mono fun u _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
          (integral_nonneg fun x ↦ sq_nonneg _)
          (integral_nonneg fun ω ↦ hawkesIntensityOfMeasure_nonneg hm hf₀ _ u))]
        exact hinner_le u)
  calc
    ∫ u in Ioc 0 t, (∫ x, (g (u, x)) ^ 2 ∂Q) *
        ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) u ∂P
        ≤ ∫ _ in Ioc 0 t, H2 * Mlam :=
          setIntegral_mono_on hint_lhs (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            measurableSet_Ioc fun u _ ↦ hinner_le u
    _ = H2 * Mlam * t := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal ht.1, mul_comm]
    _ ≤ (∫ x, (hawkesMarkL1Norm f x) ^ 2 ∂Q) *
          m * (1 + ∫ r in Ici 0, hawkesResolvent Q f r) * T := by
          have hle := mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hH2_nn hM_nn)
          exact hle.trans_eq (by dsimp only [H2, Mlam]; ring)

/-- **Lemma 3.5, part 2** (`\label{lem:predict}`, `(3.22)`):
$$\sup_{t \in [0, T]} \mathbb{E}\left[\left|\int_0^t \int_{\mathcal{X}}
  \left(\int_0^{t-u} f(s, x)\,ds\right)\,\widetilde{N}(du, dx)\right|^2\right]
  \le \left(\int_{\mathcal{X}} \|f(\cdot, x)\|_{L^1}^2\,Q(dx)\right) m (1 + \|R\|_{L^1}) T.$$ -/
theorem integral_sq_predict_kernel_le [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hf_int : ∀ᵐ x ∂Q, IntegrableOn (fun t ↦ f (t, x)) (Ici 0))
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (hH_int : Integrable (fun x ↦ (hawkesMarkL1Norm f x) ^ 2) Q)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {T : ℝ} (hT : 0 ≤ T) :
    sSup ((fun t : ℝ ↦ ∫ ω,
        ((∫ p in Ioc 0 t ×ˢ univ, (∫ s in Ioc 0 (t - p.1), f (s, p.2)) ∂(N.pointMeasure ω)) -
          ∫ u in Ioc 0 t, (∫ x, (∫ s in Ioc 0 (t - u), f (s, x)) ∂Q) *
            hawkesIntensityOfMeasure m f (N.pointMeasure ω) u) ^ 2 ∂P) '' Icc 0 T) ≤
      (∫ x, (hawkesMarkL1Norm f x) ^ 2 ∂Q) *
        m * (1 + ∫ r in Ici 0, hawkesResolvent Q f r) * T := by
  refine csSup_le ⟨_, 0, ⟨le_rfl, hT⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact h.integral_sq_predict_kernel_at_le hm hf hf₀ hbdd hf_int hFi hFlt hH_int ht.1 ht.2

end IsMarkedHawkesThinning

end PredictableL2

end Papers.arxiv_2510_24293
