module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yi C. Huang, "Refined Qualitative Properties of Euclidean Heat Content", arXiv:2504.19217v1
(staged 2025-04-27 source), https://arxiv.org/abs/2504.19217v1. Original paper copyright (c) 2025
Yi C. Huang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2504_19217.Derivatives

/-!
# Counterexamples to Quantitative Heat Content Bounds

Formalizes universal counterexamples and concrete Euclidean witnesses showing that the claimed
second-order and derivative heat-content bounds `(0.6)` (`(e:main1)`), `(0.8)` (`(e:main2)`),
`(0.9)` (`(e:main3)`), `(0.10)` (`(e:main3small)`), and `(0.11)` (`(e:main2small)`) (together with
the `2 * t` form of `(e:main1)`) fail under the paper's standing assumptions.

## Main declarations

* `Papers.arxiv_2504_19217.iteratedDeriv_two_heatContent_lt_paperMain1`: universal failure of
  `(e:main1)` for all finite-dimensional real inner product spaces of dimension `m ≥ 2`, all
  nonempty open bounded `Ω`, and all `t ≥ 2 * (diam Ω)^2`.
* `Papers.arxiv_2504_19217.iteratedDeriv_two_mul_heatContent_lt_paperMain1`: universal failure of
  the `2 * t` form of `(e:main1)` for `m ≥ 2` and `t ≥ (diam Ω)^2`.
* `Papers.arxiv_2504_19217.not_paperMain1_ball_fin_two`: concrete counterexample in
  `EuclideanSpace ℝ (Fin 2)` on `Metric.ball 0 1` at `t = 8`.
* `Papers.arxiv_2504_19217.iteratedDeriv_two_heatContent_lt_paperMain2`,
  `Papers.arxiv_2504_19217.paperMain3_rhs_lt_deriv_heatContent`: universal failure of `(e:main2)`
  and `(e:main3)` for all `m ≥ 3`, all nonempty open bounded `Ω`, and `t ≥ 2 * (diam Ω)^2`.
* `Papers.arxiv_2504_19217.ball_fin_three_not_paperMain1`,
  `Papers.arxiv_2504_19217.ball_fin_three_not_paperMain2`,
  `Papers.arxiv_2504_19217.ball_fin_three_not_paperMain3`,
  `Papers.arxiv_2504_19217.ball_fin_three_not_paperMain2small`,
  `Papers.arxiv_2504_19217.ball_fin_three_not_paperMain3small`: concrete unit-ball witnesses in
  `EuclideanSpace ℝ (Fin 3)` at `t = 8`.
* `Papers.arxiv_2504_19217.twoBallOmega`, `Papers.arxiv_2504_19217.isOpen_twoBallOmega`,
  `Papers.arxiv_2504_19217.nonempty_twoBallOmega`,
  `Papers.arxiv_2504_19217.isBounded_twoBallOmega`,
  `Papers.arxiv_2504_19217.twoBallOmega_iteratedDeriv_two_le`,
  `Papers.arxiv_2504_19217.twoBallOmega_neg_deriv_le`,
  `Papers.arxiv_2504_19217.twoBallOmega_not_paperMain2`,
  `Papers.arxiv_2504_19217.twoBallOmega_not_paperMain3`,
  `Papers.arxiv_2504_19217.twoBallOmega_not_paperMain2small`,
  `Papers.arxiv_2504_19217.twoBallOmega_not_paperMain3small`: two-ball witness in
  `EuclideanSpace ℝ (Fin 2)` refuting `(e:main2)`, `(e:main3)`, `(e:main2small)`, and
  `(e:main3small)` at `t = 2 * (diam twoBallOmega)^2`.

## Source correspondence

* Source: Yi C. Huang, *Refined Qualitative Properties of Euclidean Heat Content*,
  `arXiv:2504.19217v1` (staged 2025-04-27 source), equations line 403 (`2 * t` form),
  `(e:main1)`, `(e:main2)`, `(e:main3)`, `(e:main3small)`, and `(e:main2small)`. See
  `README.md#formalization-notes` for details on the coefficient discrepancy in dimensions
  `m ≥ 2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_19217

open Filter MeasureTheory Metric Module Real Set Topology

/-! ### 1. Domain Properties and Double-Integral Kernel Bounds -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma continuous_heatKernel_sub (t : ℝ) :
    Continuous (fun p : E × E ↦ TauCeti.heatKernel t (p.1 - p.2)) :=
  (TauCeti.contDiff_heatKernel t (k := 0)).continuous.comp (continuous_fst.sub continuous_snd)

variable [FiniteDimensional ℝ E]

private lemma diam_pos_of_isOpen_nonempty (hE : 1 ≤ Module.finrank ℝ E) {Ω : Set E}
    (hΩopen : IsOpen Ω) (hΩne : Ω.Nonempty) (hΩbd : Bornology.IsBounded Ω) :
    0 < Metric.diam Ω := by
  have _ : Nontrivial E := Module.finrank_pos_iff.mp hE
  obtain ⟨x, hx⟩ := hΩne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩopen x hx
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let z : E := x + ((r / 2) / ‖v‖) • v
  have hz_dist : dist z x = r / 2 := by
    rw [dist_eq_norm, show z - x = ((r / 2) / ‖v‖) • v from add_sub_cancel_left _ _, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    field_simp [hv_pos.ne']
  have hz_mem : z ∈ Ω := hball (by rw [mem_ball, hz_dist]; linarith)
  have hlt : 0 < dist z x := by rw [hz_dist]; positivity
  exact hlt.trans_le (Metric.dist_le_diam_of_mem hΩbd hz_mem hx)

private lemma continuous_deriv_heatKernel_sub {t : ℝ} (ht : 0 < t) :
    Continuous (fun p : E × E ↦ deriv (fun s ↦ TauCeti.heatKernel s (p.1 - p.2)) t) := by
  have hcont : Continuous (fun p : E × E ↦
      (1 / t) * (-(Module.finrank ℝ E : ℝ) / 2 + ‖p.1 - p.2‖ ^ 2 / (4 * t)) *
        TauCeti.heatKernel t (p.1 - p.2)) :=
    (continuous_const.mul (continuous_const.add
      (((continuous_fst.sub continuous_snd).norm.pow 2).div_const _))).mul
      (continuous_heatKernel_sub t)
  exact hcont.congr fun p ↦ (deriv_heatKernel_eq ht (p.1 - p.2)).symm

private lemma continuous_iteratedDeriv_two_heatKernel_sub {t : ℝ} (ht : 0 < t) :
    Continuous (fun p : E × E ↦ iteratedDeriv 2 (fun s ↦ TauCeti.heatKernel s (p.1 - p.2)) t) := by
  have hpoly : Continuous (fun p : E × E ↦
      heatKernelSecondPoly (Module.finrank ℝ E : ℝ) (‖p.1 - p.2‖ ^ 2 / t)) := by
    simp only [heatKernelSecondPoly_def]
    exact ((((continuous_fst.sub continuous_snd).norm.pow 2).div_const t).pow 2 |>.div_const 16
      |>.sub (continuous_const.mul
        (((continuous_fst.sub continuous_snd).norm.pow 2).div_const t))).add continuous_const
  have hcont : Continuous (fun p : E × E ↦
      heatKernelSecondPoly (Module.finrank ℝ E : ℝ) (‖p.1 - p.2‖ ^ 2 / t) *
        TauCeti.heatKernel t (p.1 - p.2) / t ^ 2) :=
    (hpoly.mul (continuous_heatKernel_sub t)).div_const _
  exact hcont.congr fun p ↦ (iteratedDeriv_two_heatKernel_eq ht (p.1 - p.2)).symm

private lemma pos_of_diam_sq_le (hE : 1 ≤ Module.finrank ℝ E) {Ω : Set E}
    (hΩopen : IsOpen Ω) (hΩne : Ω.Nonempty) (hΩbd : Bornology.IsBounded Ω)
    {c t : ℝ} (hc : 0 < c) (ht : c * Metric.diam Ω ^ 2 ≤ t) : 0 < t := by
  have hd : 0 < Metric.diam Ω := diam_pos_of_isOpen_nonempty hE hΩopen hΩne hΩbd
  exact lt_of_lt_of_le (by positivity) ht

variable [MeasurableSpace E] [BorelSpace E]

private lemma volume_real_pos_of_isOpen_nonempty {Ω : Set E} (hΩopen : IsOpen Ω)
    (hΩne : Ω.Nonempty) (hΩbd : Bornology.IsBounded Ω) : 0 < volume.real Ω :=
  ENNReal.toReal_pos (hΩopen.measure_pos volume hΩne).ne' hΩbd.measure_lt_top.ne

private lemma measure_real_prod_eq_mul (Ω₁ Ω₂ : Set E) :
    ((volume : Measure E).prod (volume : Measure E)).real (Ω₁ ×ˢ Ω₂) =
      volume.real Ω₁ * volume.real Ω₂ := by
  simp [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul]

private lemma integrableOn_prod_of_continuous_of_bound {Ω₁ Ω₂ : Set E}
    (hΩ₁m : MeasurableSet Ω₁) (hΩ₂m : MeasurableSet Ω₂)
    (hΩ₁fin : volume Ω₁ ≠ ⊤) (hΩ₂fin : volume Ω₂ ≠ ⊤)
    {F : E × E → ℝ} (hF : Continuous F) {B : ℝ}
    (hB : ∀ x ∈ Ω₁, ∀ y ∈ Ω₂, ‖F (x, y)‖ ≤ B) :
    IntegrableOn F (Ω₁ ×ˢ Ω₂) ((volume : Measure E).prod (volume : Measure E)) := by
  have hfin : (volume : Measure E).prod (volume : Measure E) (Ω₁ ×ˢ Ω₂) ≠ ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top hΩ₁fin hΩ₂fin
  refine (integrableOn_const hfin (C := B)).mono' hF.aestronglyMeasurable.restrict ?_
  refine ae_restrict_of_forall_mem (hΩ₁m.prod hΩ₂m) fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_
  exact hB x hx y hy

private lemma integrableOn_deriv_heatKernel_prod {Ω₁ Ω₂ : Set E}
    (hΩ₁m : MeasurableSet Ω₁) (hΩ₂m : MeasurableSet Ω₂)
    (hΩ₁fin : volume Ω₁ ≠ ⊤) (hΩ₂fin : volume Ω₂ ≠ ⊤) {R : ℝ}
    (hR : ∀ x ∈ Ω₁, ∀ y ∈ Ω₂, ‖x - y‖ ≤ R) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun p : E × E ↦ deriv (fun s ↦ TauCeti.heatKernel s (p.1 - p.2)) t)
      (Ω₁ ×ˢ Ω₂) ((volume : Measure E).prod (volume : Measure E)) := by
  have hR0 : 0 ≤ R ∨ (Ω₁ ×ˢ Ω₂) = ∅ := by
    by_cases hne : (Ω₁ ×ˢ Ω₂).Nonempty
    · obtain ⟨⟨x, y⟩, hx, hy⟩ := hne
      exact Or.inl ((norm_nonneg _).trans (hR x hx y hy))
    · exact Or.inr (Set.not_nonempty_iff_eq_empty.mp hne)
  rcases hR0 with hR_nn | hemp
  · set m : ℝ := (Module.finrank ℝ E : ℝ)
    let B : ℝ := (1 / t) * (m / 2 + R ^ 2 / (4 * t)) * (4 * π * t) ^ (-m / 2)
    refine integrableOn_prod_of_continuous_of_bound hΩ₁m hΩ₂m hΩ₁fin hΩ₂fin
      (continuous_deriv_heatKernel_sub ht) (B := B) fun x hx y hy ↦ ?_
    rw [deriv_heatKernel_eq ht, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (one_div_pos.mpr ht), abs_of_pos (TauCeti.heatKernel_pos ht _)]
    have hcoeff : |-m / 2 + ‖x - y‖ ^ 2 / (4 * t)| ≤ m / 2 + R ^ 2 / (4 * t) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos zero_lt_two,
        abs_of_nonneg (by positivity)]
      have hsq : ‖x - y‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hR x hx y hy) 2
      gcongr
    exact mul_le_mul (mul_le_mul_of_nonneg_left hcoeff (by positivity))
      (TauCeti.heatKernel_le ht _) (TauCeti.heatKernel_pos ht _).le (by positivity)
  · rw [hemp]
    exact integrableOn_empty

private lemma integrableOn_iteratedDeriv_two_heatKernel_prod {Ω₁ Ω₂ : Set E}
    (hΩ₁m : MeasurableSet Ω₁) (hΩ₂m : MeasurableSet Ω₂)
    (hΩ₁fin : volume Ω₁ ≠ ⊤) (hΩ₂fin : volume Ω₂ ≠ ⊤) {R : ℝ}
    (hR : ∀ x ∈ Ω₁, ∀ y ∈ Ω₂, ‖x - y‖ ≤ R) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun p : E × E ↦ iteratedDeriv 2 (fun s ↦ TauCeti.heatKernel s (p.1 - p.2)) t)
      (Ω₁ ×ˢ Ω₂) ((volume : Measure E).prod (volume : Measure E)) := by
  have hR0 : 0 ≤ R ∨ (Ω₁ ×ˢ Ω₂) = ∅ := by
    by_cases hne : (Ω₁ ×ˢ Ω₂).Nonempty
    · obtain ⟨⟨x, y⟩, hx, hy⟩ := hne
      exact Or.inl ((norm_nonneg _).trans (hR x hx y hy))
    · exact Or.inr (Set.not_nonempty_iff_eq_empty.mp hne)
  rcases hR0 with hR_nn | hemp
  · set m : ℝ := (Module.finrank ℝ E : ℝ)
    set U : ℝ := R ^ 2 / t
    let B : ℝ := (U ^ 2 / 16 + (m + 2) / 4 * U + m * (m + 2) / 4) *
      (4 * π * t) ^ (-m / 2) / t ^ 2
    refine integrableOn_prod_of_continuous_of_bound hΩ₁m hΩ₂m hΩ₁fin hΩ₂fin
      (continuous_iteratedDeriv_two_heatKernel_sub ht) (B := B) fun x hx y hy ↦ ?_
    rw [iteratedDeriv_two_heatKernel_eq ht, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos (sq_pos_of_pos ht), abs_of_pos (TauCeti.heatKernel_pos ht _)]
    set u : ℝ := ‖x - y‖ ^ 2 / t
    have huU : u ≤ U := by
      dsimp only [u, U]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hR x hx y hy) 2) ht.le
    have hu0 : 0 ≤ u := by positivity
    have hU0 : 0 ≤ U := hu0.trans huU
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    have hpoly : |heatKernelSecondPoly m u| ≤ U ^ 2 / 16 + (m + 2) / 4 * U + m * (m + 2) / 4 := by
      rw [heatKernelSecondPoly_def]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ m * (m + 2) / 4)]
      have hsub : |u ^ 2 / 16 - (m + 2) / 4 * u| ≤ U ^ 2 / 16 + (m + 2) / 4 * U := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        have hsq : u ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ hu0 huU 2
        have hlin : (m + 2) / 4 * u ≤ (m + 2) / 4 * U :=
          mul_le_mul_of_nonneg_left huU (by positivity)
        linarith
      linarith
    have hmul : |heatKernelSecondPoly m u| * TauCeti.heatKernel t (x - y) ≤
        (U ^ 2 / 16 + (m + 2) / 4 * U + m * (m + 2) / 4) * (4 * π * t) ^ (-m / 2) :=
      mul_le_mul hpoly (TauCeti.heatKernel_le ht _) (TauCeti.heatKernel_pos ht _).le (by positivity)
    exact div_le_div_of_nonneg_right hmul (sq_nonneg t)
  · rw [hemp]
    exact integrableOn_empty

private lemma heatContent_pos_of_isOpen_nonempty {Ω : Set E} (hΩopen : IsOpen Ω)
    (hΩne : Ω.Nonempty) (hΩbd : Bornology.IsBounded Ω) {t : ℝ} (ht : 0 < t) :
    0 < heatContent Ω t := by
  have hΩm : MeasurableSet Ω := hΩopen.measurableSet
  have hΩfin : volume Ω ≠ ⊤ := hΩbd.measure_lt_top.ne
  have hvol : 0 < volume.real Ω := volume_real_pos_of_isOpen_nonempty hΩopen hΩne hΩbd
  let c : ℝ := (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    Real.exp (-Metric.diam Ω ^ 2 / (4 * t))
  have hc_pos : 0 < c := by positivity
  have hK_int : IntegrableOn (fun p : E × E ↦ TauCeti.heatKernel t (p.1 - p.2)) (Ω ×ˢ Ω)
      ((volume : Measure E).prod (volume : Measure E)) :=
    integrableOn_prod_of_continuous_of_bound hΩm hΩm hΩfin hΩfin (continuous_heatKernel_sub t)
      (B := (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) fun x _ y _ ↦ by
        rw [Real.norm_of_nonneg (TauCeti.heatKernel_pos ht _).le]
        exact TauCeti.heatKernel_le ht _
  have hfin : (volume : Measure E).prod (volume : Measure E) (Ω ×ˢ Ω) ≠ ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top hΩfin hΩfin
  have hle : c * volume.real Ω ^ 2 ≤ heatContent Ω t := by
    rw [heatContent_of_pos Ω ht, ← setIntegral_prod _ hK_int]
    calc c * volume.real Ω ^ 2
        = ∫ _ in Ω ×ˢ Ω, c ∂((volume : Measure E).prod (volume : Measure E)) := by
          rw [setIntegral_const, smul_eq_mul, measure_real_prod_eq_mul Ω Ω, sq, mul_comm]
      _ ≤ ∫ p in Ω ×ˢ Ω, TauCeti.heatKernel t (p.1 - p.2)
            ∂((volume : Measure E).prod (volume : Measure E)) := by
          refine setIntegral_mono_on (integrableOn_const hfin) hK_int (hΩm.prod hΩm)
            fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_
          rw [TauCeti.heatKernel_apply]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          rw [neg_div, neg_div, neg_le_neg_iff]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hd : ‖x - y‖ ≤ Metric.diam Ω := by
            simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem hΩbd hx hy
          exact pow_le_pow_left₀ (norm_nonneg _) hd 2
  exact (mul_pos hc_pos (sq_pos_of_pos hvol)).trans_le hle

private lemma heatKernelSecondPoly_le_const {m u : ℝ} (hm : 0 ≤ m) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    heatKernelSecondPoly m u ≤ m * (m + 2) / 4 := by
  rw [heatKernelSecondPoly_def]
  have hsub : m * (m + 2) / 4 - (u ^ 2 / 16 - (m + 2) / 4 * u + m * (m + 2) / 4) =
      u * (4 * (m + 2) - u) / 16 := by ring
  have hnn : 0 ≤ u * (4 * (m + 2) - u) / 16 := by
    have h4 : 0 ≤ 4 * (m + 2) - u := by linarith
    positivity
  linarith

private lemma iteratedDeriv_two_heatContent_le_mul_heatContent {Ω : Set E}
    (hΩopen : IsOpen Ω) (hΩbd : Bornology.IsBounded Ω) {t : ℝ} (ht : 0 < t)
    (htd : 2 * Metric.diam Ω ^ 2 ≤ t) :
    iteratedDeriv 2 (heatContent Ω) t ≤
      ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2) / 4) *
        (heatContent Ω t / t ^ 2) := by
  have hΩm : MeasurableSet Ω := hΩopen.measurableSet
  have hΩfin : volume Ω ≠ ⊤ := hΩbd.measure_lt_top.ne
  set m : ℝ := (Module.finrank ℝ E : ℝ)
  have hR : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ Metric.diam Ω := fun x hx y hy ↦ by
    simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem hΩbd hx hy
  have hD2_int := integrableOn_iteratedDeriv_two_heatKernel_prod hΩm hΩm hΩfin hΩfin hR ht
  have hK_int : IntegrableOn
      (fun p : E × E ↦ (m * (m + 2) / 4) * (TauCeti.heatKernel t (p.1 - p.2) / t ^ 2)) (Ω ×ˢ Ω)
      ((volume : Measure E).prod (volume : Measure E)) := by
    have hbase := integrableOn_prod_of_continuous_of_bound hΩm hΩm hΩfin hΩfin
      (continuous_heatKernel_sub t) (B := (4 * π * t) ^ (-m / 2)) fun x _ y _ ↦ by
        rw [Real.norm_of_nonneg (TauCeti.heatKernel_pos ht _).le]
        exact TauCeti.heatKernel_le ht _
    exact (hbase.div_const (t ^ 2)).const_mul (m * (m + 2) / 4)
  rw [iteratedDeriv_two_heatContent_eq_integral hΩfin ht, ← setIntegral_prod _ hD2_int]
  calc ∫ p in Ω ×ˢ Ω, iteratedDeriv 2 (fun s ↦ TauCeti.heatKernel s (p.1 - p.2)) t
        ∂((volume : Measure E).prod (volume : Measure E))
      ≤ ∫ p in Ω ×ˢ Ω, (m * (m + 2) / 4) * (TauCeti.heatKernel t (p.1 - p.2) / t ^ 2)
          ∂((volume : Measure E).prod (volume : Measure E)) := by
        refine setIntegral_mono_on hD2_int hK_int (hΩm.prod hΩm) fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_
        rw [iteratedDeriv_two_heatKernel_eq ht]
        set u : ℝ := ‖x - y‖ ^ 2 / t
        have hu0 : 0 ≤ u := by positivity
        have hu1 : u ≤ 1 := by
          have hsq : ‖x - y‖ ^ 2 ≤ Metric.diam Ω ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hR x hx y hy) 2
          rw [div_le_one ht]
          linarith [sq_nonneg (Metric.diam Ω)]
        have hpoly := heatKernelSecondPoly_le_const (Nat.cast_nonneg (Module.finrank ℝ E)) hu0 hu1
        calc heatKernelSecondPoly m u * TauCeti.heatKernel t (x - y) / t ^ 2
            ≤ (m * (m + 2) / 4) * TauCeti.heatKernel t (x - y) / t ^ 2 := by
              refine div_le_div_of_nonneg_right ?_ (sq_nonneg t)
              exact mul_le_mul_of_nonneg_right hpoly (TauCeti.heatKernel_pos ht _).le
          _ = (m * (m + 2) / 4) * (TauCeti.heatKernel t (x - y) / t ^ 2) := by ring
    _ = ∫ x in Ω, ∫ y in Ω, (m * (m + 2) / 4) * (TauCeti.heatKernel t (x - y) / t ^ 2) :=
        setIntegral_prod _ hK_int
    _ = (m * (m + 2) / 4) * (heatContent Ω t / t ^ 2) := by
        simp_rw [integral_const_mul, integral_div, ← heatContent_of_pos Ω ht]

private lemma rpow_neg_half_div_sq {m t : ℝ} (ht : 0 < t) :
    (4 * π * t) ^ (-m / 2) / t ^ 2 = 1 / ((4 * π) ^ (m / 2) * t ^ (m / 2 + 2)) := by
  have h4π : 0 < 4 * π := by positivity
  rw [show -m / 2 = -(m / 2) by ring, mul_rpow h4π.le ht.le, rpow_neg h4π.le, rpow_neg ht.le,
    rpow_add ht, rpow_two]
  field_simp

private lemma one_div_mul_rpow_neg_half {m t : ℝ} (ht : 0 < t) :
    (1 / t) * (4 * π * t) ^ (-m / 2) = 1 / ((4 * π) ^ (m / 2) * t ^ (m / 2 + 1)) := by
  have h4π : 0 < 4 * π := by positivity
  rw [show -m / 2 = -(m / 2) by ring, mul_rpow h4π.le ht.le, rpow_neg h4π.le, rpow_neg ht.le,
    rpow_add ht, rpow_one]
  field_simp

end Helpers

/-! ### 2. Universal Counterexamples in Higher Dimensions -/

section UniversalCounterexamples

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For any finite-dimensional real inner product space `E` with `2 ≤ dim E`, any nonempty open
bounded `Ω ⊆ E`, and any `t ≥ 2 * (diam Ω)²`,
`H_Ω''(t) < ((2 * dim E - 1) / 2)² * (H_Ω(t) / t²)`. -/
theorem iteratedDeriv_two_heatContent_lt_paperMain1 (hm : 2 ≤ Module.finrank ℝ E)
    {Ω : Set E} (hΩopen : IsOpen Ω) (hΩne : Ω.Nonempty) (hΩbd : Bornology.IsBounded Ω)
    {t : ℝ} (ht : 2 * Metric.diam Ω ^ 2 ≤ t) :
    iteratedDeriv 2 (heatContent Ω) t <
      ((2 * (Module.finrank ℝ E : ℝ) - 1) / 2) ^ 2 * (heatContent Ω t / t ^ 2) := by
  have ht_pos : 0 < t := pos_of_diam_sq_le (by omega) hΩopen hΩne hΩbd zero_lt_two ht
  have hH_pos : 0 < heatContent Ω t := heatContent_pos_of_isOpen_nonempty hΩopen hΩne hΩbd ht_pos
  have hle := iteratedDeriv_two_heatContent_le_mul_heatContent hΩopen hΩbd ht_pos ht
  have hm_real : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hm
  set m : ℝ := (Module.finrank ℝ E : ℝ)
  have hcoeff : m * (m + 2) / 4 < ((2 * m - 1) / 2) ^ 2 := by nlinarith
  have hratio_pos : 0 < heatContent Ω t / t ^ 2 := div_pos hH_pos (sq_pos_of_pos ht_pos)
  exact hle.trans_lt (mul_lt_mul_of_pos_right hcoeff hratio_pos)

/-- For any finite-dimensional real inner product space `E` with `2 ≤ dim E`, any nonempty open
bounded `Ω ⊆ E`, and any `t ≥ (diam Ω)²`,
`iteratedDeriv 2 (fun s ↦ H_Ω(2s)) t < 4 * ((2 * dim E - 1) / 4)² * (H_Ω(2t) / t²)`. -/
theorem iteratedDeriv_two_mul_heatContent_lt_paperMain1 (hm : 2 ≤ Module.finrank ℝ E)
    {Ω : Set E} (hΩopen : IsOpen Ω) (hΩne : Ω.Nonempty) (hΩbd : Bornology.IsBounded Ω)
    {t : ℝ} (ht : Metric.diam Ω ^ 2 ≤ t) :
    iteratedDeriv 2 (fun s ↦ heatContent Ω (2 * s)) t <
      4 * ((2 * (Module.finrank ℝ E : ℝ) - 1) / 4) ^ 2 * (heatContent Ω (2 * t) / t ^ 2) := by
  have ht_pos : 0 < t := pos_of_diam_sq_le (by omega) hΩopen hΩne hΩbd zero_lt_one
    (by simpa only [one_mul] using ht)
  have heq : iteratedDeriv 2 (fun s ↦ heatContent Ω (2 * s)) t =
      4 * iteratedDeriv 2 (heatContent Ω) (2 * t) := by
    rw [iteratedDeriv_two_mul_heatContent_two_mul_eq hΩopen.measurableSet hΩbd.measure_lt_top.ne
        ht_pos,
      iteratedDeriv_two_heatContent_two_mul_eq hΩopen.measurableSet hΩbd.measure_lt_top.ne ht_pos]
  have hlt := iteratedDeriv_two_heatContent_lt_paperMain1 hm hΩopen hΩne hΩbd (t := 2 * t)
    (by linarith)
  rw [heq]
  calc 4 * iteratedDeriv 2 (heatContent Ω) (2 * t)
      < 4 * (((2 * (Module.finrank ℝ E : ℝ) - 1) / 2) ^ 2 *
          (heatContent Ω (2 * t) / (2 * t) ^ 2)) := by linarith
    _ = 4 * ((2 * (Module.finrank ℝ E : ℝ) - 1) / 4) ^ 2 * (heatContent Ω (2 * t) / t ^ 2) := by
        ring

/-- For any finite-dimensional real inner product space `E` with `3 ≤ dim E`, any nonempty open
bounded `Ω ⊆ E`, and any `t ≥ 2 * (diam Ω)²`,
`H_Ω''(t) < ((2 * dim E - 1) / 2)² * (exp(-1 / 8) / (4π) ^ (dim E / 2)) *`
`(|Ω|² / t ^ (dim E / 2 + 2))`. -/
theorem iteratedDeriv_two_heatContent_lt_paperMain2 (hm : 3 ≤ Module.finrank ℝ E)
    {Ω : Set E} (hΩopen : IsOpen Ω) (hΩne : Ω.Nonempty) (hΩbd : Bornology.IsBounded Ω)
    {t : ℝ} (ht : 2 * Metric.diam Ω ^ 2 ≤ t) :
    iteratedDeriv 2 (heatContent Ω) t <
      ((2 * (Module.finrank ℝ E : ℝ) - 1) / 2) ^ 2 *
        (Real.exp (-(1 / 8)) / (4 * π) ^ ((Module.finrank ℝ E : ℝ) / 2)) *
        (volume.real Ω ^ 2 / t ^ ((Module.finrank ℝ E : ℝ) / 2 + 2)) := by
  have ht_pos : 0 < t := pos_of_diam_sq_le (by omega) hΩopen hΩne hΩbd zero_lt_two ht
  have hΩm : MeasurableSet Ω := hΩopen.measurableSet
  have hΩfin : volume Ω ≠ ⊤ := hΩbd.measure_lt_top.ne
  have hvol_pos : 0 < volume.real Ω := volume_real_pos_of_isOpen_nonempty hΩopen hΩne hΩbd
  have hm_real : (3 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hm
  set m : ℝ := (Module.finrank ℝ E : ℝ)
  have hH_le : heatContent Ω t ≤ (4 * π * t) ^ (-m / 2) * volume.real Ω ^ 2 := by
    have hK_int : IntegrableOn (fun p : E × E ↦ TauCeti.heatKernel t (p.1 - p.2)) (Ω ×ˢ Ω)
        ((volume : Measure E).prod (volume : Measure E)) :=
      integrableOn_prod_of_continuous_of_bound hΩm hΩm hΩfin hΩfin (continuous_heatKernel_sub t)
        (B := (4 * π * t) ^ (-m / 2)) fun x _ y _ ↦ by
          rw [Real.norm_of_nonneg (TauCeti.heatKernel_pos ht_pos _).le]
          exact TauCeti.heatKernel_le ht_pos _
    have hfin : (volume : Measure E).prod (volume : Measure E) (Ω ×ˢ Ω) ≠ ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top hΩfin hΩfin
    rw [heatContent_of_pos Ω ht_pos, ← setIntegral_prod _ hK_int]
    calc ∫ p in Ω ×ˢ Ω, TauCeti.heatKernel t (p.1 - p.2)
          ∂((volume : Measure E).prod (volume : Measure E))
        ≤ ∫ _ in Ω ×ˢ Ω, (4 * π * t) ^ (-m / 2)
            ∂((volume : Measure E).prod (volume : Measure E)) :=
          setIntegral_mono_on hK_int (integrableOn_const hfin) (hΩm.prod hΩm)
            fun ⟨x, y⟩ _ ↦ TauCeti.heatKernel_le ht_pos _
      _ = (4 * π * t) ^ (-m / 2) * volume.real Ω ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, measure_real_prod_eq_mul Ω Ω, sq, mul_comm]
  have hD2_le : iteratedDeriv 2 (heatContent Ω) t ≤
      (m * (m + 2) / 4) * (volume.real Ω ^ 2 / ((4 * π) ^ (m / 2) * t ^ (m / 2 + 2))) := by
    have h1 := iteratedDeriv_two_heatContent_le_mul_heatContent hΩopen hΩbd ht_pos ht
    have h2 : heatContent Ω t / t ^ 2 ≤
        volume.real Ω ^ 2 / ((4 * π) ^ (m / 2) * t ^ (m / 2 + 2)) :=
      calc heatContent Ω t / t ^ 2
          ≤ ((4 * π * t) ^ (-m / 2) * volume.real Ω ^ 2) / t ^ 2 :=
            div_le_div_of_nonneg_right hH_le (sq_nonneg t)
        _ = volume.real Ω ^ 2 * ((4 * π * t) ^ (-m / 2) / t ^ 2) := by ring
        _ = volume.real Ω ^ 2 * (1 / ((4 * π) ^ (m / 2) * t ^ (m / 2 + 2))) := by
            rw [rpow_neg_half_div_sq ht_pos]
        _ = volume.real Ω ^ 2 / ((4 * π) ^ (m / 2) * t ^ (m / 2 + 2)) := by ring
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hexp : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8)) := by
    have h := Real.add_one_le_exp (-(1 / 8 : ℝ))
    linarith
  have hcoeff : m * (m + 2) / 4 < ((2 * m - 1) / 2) ^ 2 * Real.exp (-(1 / 8)) := by
    have h1 : m * (m + 2) / 4 < ((2 * m - 1) / 2) ^ 2 * (7 / 8) := by nlinarith
    have h2 : ((2 * m - 1) / 2) ^ 2 * (7 / 8) ≤ ((2 * m - 1) / 2) ^ 2 * Real.exp (-(1 / 8)) :=
      mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
    exact h1.trans_le h2
  have hfactor_pos : 0 < volume.real Ω ^ 2 / ((4 * π) ^ (m / 2) * t ^ (m / 2 + 2)) :=
    div_pos (sq_pos_of_pos hvol_pos) (mul_pos (rpow_pos_of_pos (by positivity) _)
      (rpow_pos_of_pos ht_pos _))
  calc iteratedDeriv 2 (heatContent Ω) t
      ≤ (m * (m + 2) / 4) * (volume.real Ω ^ 2 / ((4 * π) ^ (m / 2) * t ^ (m / 2 + 2))) := hD2_le
    _ < (((2 * m - 1) / 2) ^ 2 * Real.exp (-(1 / 8))) *
          (volume.real Ω ^ 2 / ((4 * π) ^ (m / 2) * t ^ (m / 2 + 2))) :=
        mul_lt_mul_of_pos_right hcoeff hfactor_pos
    _ = ((2 * m - 1) / 2) ^ 2 * (Real.exp (-(1 / 8)) / (4 * π) ^ (m / 2)) *
          (volume.real Ω ^ 2 / t ^ (m / 2 + 2)) := by ring

/-- For any finite-dimensional real inner product space `E` with `3 ≤ dim E`, any nonempty open
bounded `Ω ⊆ E`, and any `t ≥ 2 * (diam Ω)²`,
`-(1 / (dim E / 2 + 1)) * ((2 * dim E - 1) / 2)² * (exp(-1 / 8) / (4π) ^ (dim E / 2)) *`
`(|Ω|² / t ^ (dim E / 2 + 1)) < H_Ω'(t)`. -/
theorem paperMain3_rhs_lt_deriv_heatContent (hm : 3 ≤ Module.finrank ℝ E)
    {Ω : Set E} (hΩopen : IsOpen Ω) (hΩne : Ω.Nonempty) (hΩbd : Bornology.IsBounded Ω)
    {t : ℝ} (ht : 2 * Metric.diam Ω ^ 2 ≤ t) :
    -(1 / ((Module.finrank ℝ E : ℝ) / 2 + 1)) *
        ((2 * (Module.finrank ℝ E : ℝ) - 1) / 2) ^ 2 *
        (Real.exp (-(1 / 8)) / (4 * π) ^ ((Module.finrank ℝ E : ℝ) / 2)) *
        (volume.real Ω ^ 2 / t ^ ((Module.finrank ℝ E : ℝ) / 2 + 1)) <
      deriv (heatContent Ω) t := by
  have ht_pos : 0 < t := pos_of_diam_sq_le (by omega) hΩopen hΩne hΩbd zero_lt_two ht
  have hΩm : MeasurableSet Ω := hΩopen.measurableSet
  have hΩfin : volume Ω ≠ ⊤ := hΩbd.measure_lt_top.ne
  have hvol_pos : 0 < volume.real Ω := volume_real_pos_of_isOpen_nonempty hΩopen hΩne hΩbd
  have hm_real : (3 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hm
  set m : ℝ := (Module.finrank ℝ E : ℝ)
  have hR : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ Metric.diam Ω := fun x hx y hy ↦ by
    simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem hΩbd hx hy
  have hD_int := integrableOn_deriv_heatKernel_prod hΩm hΩm hΩfin hΩfin hR ht_pos
  have hfin : (volume : Measure E).prod (volume : Measure E) (Ω ×ˢ Ω) ≠ ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top hΩfin hΩfin
  have hneg_le : -deriv (heatContent Ω) t ≤
      (m / 2) * (volume.real Ω ^ 2 / ((4 * π) ^ (m / 2) * t ^ (m / 2 + 1))) := by
    rw [deriv_heatContent_eq_integral hΩfin ht_pos, ← setIntegral_prod _ hD_int,
      ← integral_neg]
    have hlow : ∫ p in Ω ×ˢ Ω, -deriv (fun s ↦ TauCeti.heatKernel s (p.1 - p.2)) t
          ∂((volume : Measure E).prod (volume : Measure E)) ≤
        ∫ _ in Ω ×ˢ Ω, (m / 2) * ((1 / t) * (4 * π * t) ^ (-m / 2))
          ∂((volume : Measure E).prod (volume : Measure E)) := by
      refine setIntegral_mono_on hD_int.neg (integrableOn_const hfin) (hΩm.prod hΩm)
        fun ⟨x, y⟩ _ ↦ ?_
      rw [deriv_heatKernel_eq ht_pos]
      have hK0 : 0 ≤ TauCeti.heatKernel t (x - y) := (TauCeti.heatKernel_pos ht_pos _).le
      have hu0 : 0 ≤ ‖x - y‖ ^ 2 / (4 * t) := by positivity
      have h1 : (1 / t) * (-m / 2) * TauCeti.heatKernel t (x - y) ≤
          (1 / t) * (-m / 2 + ‖x - y‖ ^ 2 / (4 * t)) * TauCeti.heatKernel t (x - y) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) (one_div_pos.mpr ht_pos).le) hK0
      have h2 : (m / 2) * ((1 / t) * TauCeti.heatKernel t (x - y)) ≤
          (m / 2) * ((1 / t) * (4 * π * t) ^ (-m / 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (TauCeti.heatKernel_le ht_pos _) (one_div_pos.mpr ht_pos).le)
          (by positivity)
      linarith
    calc ∫ p in Ω ×ˢ Ω, -deriv (fun s ↦ TauCeti.heatKernel s (p.1 - p.2)) t
          ∂((volume : Measure E).prod (volume : Measure E))
        ≤ ∫ _ in Ω ×ˢ Ω, (m / 2) * ((1 / t) * (4 * π * t) ^ (-m / 2))
            ∂((volume : Measure E).prod (volume : Measure E)) := hlow
      _ = (m / 2) * ((1 / t) * (4 * π * t) ^ (-m / 2)) * volume.real Ω ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, measure_real_prod_eq_mul Ω Ω, sq, mul_comm]
      _ = (m / 2) * (volume.real Ω ^ 2 / ((4 * π) ^ (m / 2) * t ^ (m / 2 + 1))) := by
          rw [one_div_mul_rpow_neg_half ht_pos]
          ring
  have hexp : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8)) := by
    have h := Real.add_one_le_exp (-(1 / 8 : ℝ))
    linarith
  have hm2_pos : 0 < m / 2 + 1 := by linarith
  have hcoeff : m / 2 < (1 / (m / 2 + 1)) * ((2 * m - 1) / 2) ^ 2 * Real.exp (-(1 / 8)) := by
    have h1 : m / 2 < (1 / (m / 2 + 1)) * ((2 * m - 1) / 2) ^ 2 * (7 / 8) := by
      have hsub : ((2 * m - 1) / 2) ^ 2 * (7 / 8) - (m / 2) * (m / 2 + 1) =
          (20 * (m - 3) ^ 2 + 76 * (m - 3) + 55) / 32 := by ring
      have hpos : 0 < (20 * (m - 3) ^ 2 + 76 * (m - 3) + 55) / 32 := by positivity
      have hmul : (m / 2) * (m / 2 + 1) < ((2 * m - 1) / 2) ^ 2 * (7 / 8) := by linarith
      calc m / 2 = ((m / 2) * (m / 2 + 1)) / (m / 2 + 1) := by field_simp [hm2_pos.ne']
        _ < (((2 * m - 1) / 2) ^ 2 * (7 / 8)) / (m / 2 + 1) :=
            div_lt_div_of_pos_right hmul hm2_pos
        _ = (1 / (m / 2 + 1)) * ((2 * m - 1) / 2) ^ 2 * (7 / 8) := by ring
    have h2 : (1 / (m / 2 + 1)) * ((2 * m - 1) / 2) ^ 2 * (7 / 8) ≤
        (1 / (m / 2 + 1)) * ((2 * m - 1) / 2) ^ 2 * Real.exp (-(1 / 8)) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    exact h1.trans_le h2
  have hfactor_pos : 0 < volume.real Ω ^ 2 / ((4 * π) ^ (m / 2) * t ^ (m / 2 + 1)) :=
    div_pos (sq_pos_of_pos hvol_pos) (mul_pos (rpow_pos_of_pos (by positivity) _)
      (rpow_pos_of_pos ht_pos _))
  have hneg_lt : -deriv (heatContent Ω) t <
      (1 / (m / 2 + 1)) * ((2 * m - 1) / 2) ^ 2 * (Real.exp (-(1 / 8)) / (4 * π) ^ (m / 2)) *
        (volume.real Ω ^ 2 / t ^ (m / 2 + 1)) := by
    calc -deriv (heatContent Ω) t
        ≤ (m / 2) * (volume.real Ω ^ 2 / ((4 * π) ^ (m / 2) * t ^ (m / 2 + 1))) := hneg_le
      _ < ((1 / (m / 2 + 1)) * ((2 * m - 1) / 2) ^ 2 * Real.exp (-(1 / 8))) *
            (volume.real Ω ^ 2 / ((4 * π) ^ (m / 2) * t ^ (m / 2 + 1))) :=
          mul_lt_mul_of_pos_right hcoeff hfactor_pos
      _ = (1 / (m / 2 + 1)) * ((2 * m - 1) / 2) ^ 2 * (Real.exp (-(1 / 8)) / (4 * π) ^ (m / 2)) *
            (volume.real Ω ^ 2 / t ^ (m / 2 + 1)) := by ring
  linarith

end UniversalCounterexamples

/-! ### 3. Concrete Unit-Ball Witnesses in `EuclideanSpace ℝ (Fin 2)` and `Fin 3` -/

section BallWitnesses

private lemma unitBall_facts {d : ℕ} (hd : 1 ≤ d) :
    IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ∧
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty ∧
      Bornology.IsBounded (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ∧
      Metric.diam (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) = 2 ∧
      2 * Metric.diam (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ^ 2 = 8 := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.finrank_pos_iff (R := ℝ).mp (by simp; omega)
  refine ⟨Metric.isOpen_ball, ⟨0, Metric.mem_ball_self zero_lt_one⟩, Metric.isBounded_ball, ?_, ?_⟩
  · simpa using Metric.diam_ball_eq (0 : EuclideanSpace ℝ (Fin d)) zero_le_one
  · rw [Metric.diam_ball_eq (0 : EuclideanSpace ℝ (Fin d)) zero_le_one]
    norm_num

/-- Concrete witness on the open unit ball `B = Metric.ball 0 1` in `EuclideanSpace ℝ (Fin 2)` at
`t = 8`: `B` is open, nonempty, and bounded with `2 * (diam B)² ≤ 8`, and
`¬ (((2 * 2 - 1) / 2)² * (H_B(8) / 8²) ≤ H_B''(8))`. -/
theorem not_paperMain1_ball_fin_two :
    IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty ∧
      Bornology.IsBounded (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      (0 : ℝ) < 8 ∧
      2 * Metric.diam (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 ≤ (8 : ℝ) ∧
      ¬ (((2 * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1) / 2) ^ 2 *
          (heatContent (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) 8 / (8 : ℝ) ^ 2) ≤
        iteratedDeriv 2 (heatContent (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) 8) := by
  obtain ⟨ho, hne, hbd, _, h2d⟩ := unitBall_facts (d := 2) (by decide)
  have ht : 2 * Metric.diam (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 ≤ (8 : ℝ) := by
    rw [h2d]
  refine ⟨ho, hne, hbd, by norm_num, ht, not_le_of_gt ?_⟩
  exact iteratedDeriv_two_heatContent_lt_paperMain1 (by simp) ho hne hbd ht

/-- Concrete witness on the open unit ball `B = Metric.ball 0 1` in `EuclideanSpace ℝ (Fin 3)` at
`t = 8`: `B` is open, nonempty, and bounded with `2 * (diam B)² ≤ 8`, and
`¬ (((2 * 3 - 1) / 2)² * (H_B(8) / 8²) ≤ H_B''(8))`. -/
theorem ball_fin_three_not_paperMain1 :
    IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1).Nonempty ∧
      Bornology.IsBounded (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      (0 : ℝ) < 8 ∧
      2 * Metric.diam (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 ≤ (8 : ℝ) ∧
      ¬ (((2 * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - 1) / 2) ^ 2 *
          (heatContent (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) 8 / (8 : ℝ) ^ 2) ≤
        iteratedDeriv 2 (heatContent (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) 8) := by
  obtain ⟨ho, hne, hbd, _, h2d⟩ := unitBall_facts (d := 3) (by decide)
  have ht : 2 * Metric.diam (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 ≤ (8 : ℝ) := by
    rw [h2d]
  refine ⟨ho, hne, hbd, by norm_num, ht, not_le_of_gt ?_⟩
  exact iteratedDeriv_two_heatContent_lt_paperMain1 (by simp) ho hne hbd ht

/-- Concrete witness on the open unit ball `B = Metric.ball 0 1` in `EuclideanSpace ℝ (Fin 3)` at
`t = 8`: `B` is open, nonempty, and bounded with `2 * (diam B)² ≤ 8`, and
`¬ (((2 * 3 - 1) / 2)² * (exp(-1 / 8) / (4π) ^ (3 / 2)) *`
`(|B|² / 8 ^ (3 / 2 + 2)) ≤ H_B''(8))`. -/
theorem ball_fin_three_not_paperMain2 :
    IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1).Nonempty ∧
      Bornology.IsBounded (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      (0 : ℝ) < 8 ∧
      2 * Metric.diam (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 ≤ (8 : ℝ) ∧
      ¬ (((2 * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - 1) / 2) ^ 2 *
          (Real.exp (-(1 / 8)) /
            (4 * π) ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) / 2)) *
          (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 /
            (8 : ℝ) ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) / 2 + 2)) ≤
        iteratedDeriv 2 (heatContent (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) 8) := by
  obtain ⟨ho, hne, hbd, _, h2d⟩ := unitBall_facts (d := 3) (by decide)
  have ht : 2 * Metric.diam (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 ≤ (8 : ℝ) := by
    rw [h2d]
  refine ⟨ho, hne, hbd, by norm_num, ht, not_le_of_gt ?_⟩
  exact iteratedDeriv_two_heatContent_lt_paperMain2 (by simp) ho hne hbd ht

/-- Concrete witness on the open unit ball `B = Metric.ball 0 1` in `EuclideanSpace ℝ (Fin 3)` at
`t = 8`: `B` is open, nonempty, and bounded with `2 * (diam B)² ≤ 8`, and
`¬ (H_B'(8) ≤ -(1 / (3 / 2 + 1)) * ((2 * 3 - 1) / 2)² *`
`(exp(-1 / 8) / (4π) ^ (3 / 2)) * (|B|² / 8 ^ (3 / 2 + 1)))`. -/
theorem ball_fin_three_not_paperMain3 :
    IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1).Nonempty ∧
      Bornology.IsBounded (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      (0 : ℝ) < 8 ∧
      2 * Metric.diam (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 ≤ (8 : ℝ) ∧
      ¬ (deriv (heatContent (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) 8 ≤
        -(1 / ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) / 2 + 1)) *
          ((2 * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - 1) / 2) ^ 2 *
          (Real.exp (-(1 / 8)) /
            (4 * π) ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) / 2)) *
          (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 /
            (8 : ℝ) ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) / 2 + 1))) := by
  obtain ⟨ho, hne, hbd, _, h2d⟩ := unitBall_facts (d := 3) (by decide)
  have ht : 2 * Metric.diam (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 ≤ (8 : ℝ) := by
    rw [h2d]
  refine ⟨ho, hne, hbd, by norm_num, ht, not_le_of_gt ?_⟩
  exact paperMain3_rhs_lt_deriv_heatContent (by simp) ho hne hbd ht

/-- Concrete small-time witness on the open unit ball `B = Metric.ball 0 1` in
`EuclideanSpace ℝ (Fin 3)` at `t = 8`: `B` is open, nonempty, and bounded with
`0 < 8 ≤ 2 * (diam B)²`, and
`¬ (((2 * 3 - 1) / 2)² * (exp(-1 / 8) / (4π) ^ (3 / 2)) *`
`(|B|² / (2 * (diam B)²) ^ (3 / 2 + 2)) ≤ H_B''(8))`. -/
theorem ball_fin_three_not_paperMain2small :
    IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1).Nonempty ∧
      Bornology.IsBounded (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      (0 : ℝ) < 8 ∧
      (8 : ℝ) ≤ 2 * Metric.diam (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 ∧
      ¬ (((2 * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - 1) / 2) ^ 2 *
          (Real.exp (-(1 / 8)) /
            (4 * π) ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) / 2)) *
          (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 /
            (2 * Metric.diam (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ^ 2) ^
              ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) / 2 + 2)) ≤
        iteratedDeriv 2 (heatContent (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) 8) := by
  obtain ⟨ho, hne, hbd, _, h2d⟩ := unitBall_facts (d := 3) (by decide)
  have hle : (8 : ℝ) ≤ 2 * Metric.diam (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 := by
    rw [h2d]
  refine ⟨ho, hne, hbd, by norm_num, hle, not_le_of_gt ?_⟩
  rw [h2d]
  exact iteratedDeriv_two_heatContent_lt_paperMain2 (by simp) ho hne hbd (by rw [h2d])

/-- Concrete small-time witness on the open unit ball `B = Metric.ball 0 1` in
`EuclideanSpace ℝ (Fin 3)` at `t = 8`: `B` is open, nonempty, and bounded with
`0 < 8 ≤ 2 * (diam B)²`, and
`¬ (H_B'(8) ≤ -(1 / (3 / 2 + 1)) * ((2 * 3 - 1) / 2)² *`
`(exp(-1 / 8) / (4π) ^ (3 / 2)) * (|B|² / (2 * (diam B)²) ^ (3 / 2 + 1)))`. -/
theorem ball_fin_three_not_paperMain3small :
    IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1).Nonempty ∧
      Bornology.IsBounded (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      (0 : ℝ) < 8 ∧
      (8 : ℝ) ≤ 2 * Metric.diam (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 ∧
      ¬ (deriv (heatContent (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) 8 ≤
        -(1 / ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) / 2 + 1)) *
          ((2 * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - 1) / 2) ^ 2 *
          (Real.exp (-(1 / 8)) /
            (4 * π) ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) / 2)) *
          (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 /
            (2 * Metric.diam (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ^ 2) ^
              ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) / 2 + 1))) := by
  obtain ⟨ho, hne, hbd, _, h2d⟩ := unitBall_facts (d := 3) (by decide)
  have hle : (8 : ℝ) ≤ 2 * Metric.diam (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 := by
    rw [h2d]
  refine ⟨ho, hne, hbd, by norm_num, hle, not_le_of_gt ?_⟩
  rw [h2d]
  exact paperMain3_rhs_lt_deriv_heatContent (by simp) ho hne hbd (by rw [h2d])

end BallWitnesses

/-! ### 4. Dimension `m = 2` Two-Ball Counterexamples -/

section TwoBallDimensionTwo

/-- Disjoint union of two open balls of radius `1 / 20` in `EuclideanSpace ℝ (Fin 2)` centered at
`0` and `(1, 0)`. -/
@[expose] def twoBallOmega : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball 0 (1 / 20) ∪ Metric.ball (EuclideanSpace.single 0 (1 : ℝ)) (1 / 20)

/-- Definitional expansion of `twoBallOmega`. -/
theorem twoBallOmega_def :
    twoBallOmega =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 20) ∪
        Metric.ball (EuclideanSpace.single 0 (1 : ℝ)) (1 / 20) :=
  rfl

/-- `twoBallOmega` is an open subset of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_twoBallOmega : IsOpen twoBallOmega :=
  Metric.isOpen_ball.union Metric.isOpen_ball

/-- `twoBallOmega` is nonempty. -/
theorem nonempty_twoBallOmega : twoBallOmega.Nonempty :=
  ⟨0, Or.inl (Metric.mem_ball_self (by norm_num))⟩

/-- `twoBallOmega` is bounded. -/
theorem isBounded_twoBallOmega : Bornology.IsBounded twoBallOmega :=
  Metric.isBounded_ball.union Metric.isBounded_ball

private lemma norm_e0_twoBall :
    ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
  simp [EuclideanSpace.single, PiLp.norm_single]

private lemma dist_zero_e0_twoBall :
    dist (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 (1 : ℝ)) = 1 := by
  rw [dist_zero_left, norm_e0_twoBall]

private lemma cross_dist_ge_twoBall {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 20))
    (hy : y ∈ Metric.ball (EuclideanSpace.single 0 (1 : ℝ)) (1 / 20)) :
    (9 / 10 : ℝ) ≤ dist x y := by
  have hx' : dist x 0 < 1 / 20 := mem_ball.mp hx
  have hy' : dist y (EuclideanSpace.single 0 (1 : ℝ)) < 1 / 20 := mem_ball.mp hy
  have h1 : dist (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 (1 : ℝ)) ≤
      dist 0 x + dist x y + dist y (EuclideanSpace.single 0 (1 : ℝ)) :=
    (dist_triangle4 0 x y (EuclideanSpace.single 0 (1 : ℝ)))
  rw [dist_zero_e0_twoBall, dist_comm 0 x] at h1
  linarith

private lemma disjoint_twoBall :
    Disjoint (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 20))
      (Metric.ball (EuclideanSpace.single 0 (1 : ℝ)) (1 / 20)) := by
  refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
  have hd := cross_dist_ge_twoBall hz1 hz2
  rw [dist_self] at hd
  linarith

private lemma diam_twoBallOmega_bounds :
    (1 : ℝ) ≤ Metric.diam twoBallOmega ∧ Metric.diam twoBallOmega ≤ 11 / 10 := by
  refine ⟨?_, ?_⟩
  · have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ twoBallOmega :=
      Or.inl (Metric.mem_ball_self (by norm_num))
    have he : EuclideanSpace.single 0 (1 : ℝ) ∈ twoBallOmega :=
      Or.inr (Metric.mem_ball_self (by norm_num))
    have hd := Metric.dist_le_diam_of_mem isBounded_twoBallOmega h0 he
    rwa [dist_zero_e0_twoBall] at hd
  · refine Metric.diam_le_of_forall_dist_le (by norm_num) fun x hx y hy ↦ ?_
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    rcases hx with hx0 | hxe <;> rcases hy with hy0 | hye
    · have hx' : dist x 0 < 1 / 20 := mem_ball.mp hx0
      have hy' : dist y 0 < 1 / 20 := mem_ball.mp hy0
      have htri := dist_triangle_right x y (0 : EuclideanSpace ℝ (Fin 2))
      linarith
    · have hx' : dist x 0 < 1 / 20 := mem_ball.mp hx0
      have hy' : dist y e₀ < 1 / 20 := mem_ball.mp hye
      have htri : dist x y ≤ dist x 0 + dist (0 : EuclideanSpace ℝ (Fin 2)) e₀ + dist e₀ y :=
        dist_triangle4 x 0 e₀ y
      rw [dist_zero_e0_twoBall, dist_comm e₀ y] at htri
      linarith
    · have hx' : dist x e₀ < 1 / 20 := mem_ball.mp hxe
      have hy' : dist y 0 < 1 / 20 := mem_ball.mp hy0
      have htri : dist x y ≤ dist x e₀ + dist e₀ 0 + dist (0 : EuclideanSpace ℝ (Fin 2)) y :=
        dist_triangle4 x e₀ 0 y
      rw [dist_comm e₀ 0, dist_zero_e0_twoBall, dist_comm 0 y] at htri
      linarith
    · have hx' : dist x e₀ < 1 / 20 := mem_ball.mp hxe
      have hy' : dist y e₀ < 1 / 20 := mem_ball.mp hye
      have htri := dist_triangle_right x y e₀
      linarith

private lemma volume_real_twoBallOmega :
    volume.real twoBallOmega =
      2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 20)) := by
  rw [twoBallOmega_def,
    measureReal_union disjoint_twoBall Metric.isOpen_ball.measurableSet
      Metric.isBounded_ball.measure_lt_top.ne Metric.isBounded_ball.measure_lt_top.ne,
    Measure.addHaar_real_ball_center volume (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (1 / 20)]
  ring

private lemma double_integral_twoBall_le {F : EuclideanSpace ℝ (Fin 2) ×
    EuclideanSpace ℝ (Fin 2) → ℝ}
    (hF_int : IntegrableOn F (twoBallOmega ×ˢ twoBallOmega)
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod
        (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    {c_same c_cross : ℝ}
    (hsame0 : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 20),
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 20), F (x, y) ≤ c_same)
    (hsame1 : ∀ x ∈ Metric.ball (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (1 / 20),
      ∀ y ∈ Metric.ball (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (1 / 20), F (x, y) ≤ c_same)
    (hcross01 : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 20),
      ∀ y ∈ Metric.ball (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (1 / 20), F (x, y) ≤ c_cross)
    (hcross10 : ∀ x ∈ Metric.ball (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (1 / 20),
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 20), F (x, y) ≤ c_cross) :
    (∫ x in twoBallOmega, ∫ y in twoBallOmega, F (x, y)) ≤
      ((c_same + c_cross) / 2) * volume.real twoBallOmega ^ 2 := by
  let B₀ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 (1 / 20)
  let B₁ : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.ball (EuclideanSpace.single 0 (1 : ℝ)) (1 / 20)
  have hB₀m : MeasurableSet B₀ := Metric.isOpen_ball.measurableSet
  have hB₁m : MeasurableSet B₁ := Metric.isOpen_ball.measurableSet
  have hB₀fin : volume B₀ ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  have hB₁fin : volume B₁ ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  have hdisj_L : Disjoint (B₀ ×ˢ twoBallOmega) (B₁ ×ˢ twoBallOmega) :=
    Disjoint.set_prod_left disjoint_twoBall twoBallOmega twoBallOmega
  have hdisj_0 : Disjoint (B₀ ×ˢ B₀) (B₀ ×ˢ B₁) :=
    Disjoint.set_prod_right disjoint_twoBall B₀ B₀
  have hdisj_1 : Disjoint (B₁ ×ˢ B₀) (B₁ ×ˢ B₁) :=
    Disjoint.set_prod_right disjoint_twoBall B₁ B₁
  have hΩm : MeasurableSet twoBallOmega := isOpen_twoBallOmega.measurableSet
  have hsub0 : B₀ ⊆ twoBallOmega := Set.subset_union_left
  have hsub1 : B₁ ⊆ twoBallOmega := Set.subset_union_right
  have hI00 : IntegrableOn F (B₀ ×ˢ B₀) (volume.prod volume) :=
    hF_int.mono_set (Set.prod_mono hsub0 hsub0)
  have hI01 : IntegrableOn F (B₀ ×ˢ B₁) (volume.prod volume) :=
    hF_int.mono_set (Set.prod_mono hsub0 hsub1)
  have hI10 : IntegrableOn F (B₁ ×ˢ B₀) (volume.prod volume) :=
    hF_int.mono_set (Set.prod_mono hsub1 hsub0)
  have hI11 : IntegrableOn F (B₁ ×ˢ B₁) (volume.prod volume) :=
    hF_int.mono_set (Set.prod_mono hsub1 hsub1)
  have hIL0 : IntegrableOn F (B₀ ×ˢ twoBallOmega) (volume.prod volume) :=
    hF_int.mono_set (Set.prod_mono hsub0 Subset.rfl)
  have hIL1 : IntegrableOn F (B₁ ×ˢ twoBallOmega) (volume.prod volume) :=
    hF_int.mono_set (Set.prod_mono hsub1 Subset.rfl)
  have hprod_split : twoBallOmega ×ˢ twoBallOmega =
      (B₀ ×ˢ twoBallOmega) ∪ (B₁ ×ˢ twoBallOmega) := Set.union_prod
  have hsplit0 : B₀ ×ˢ twoBallOmega = (B₀ ×ˢ B₀) ∪ (B₀ ×ˢ B₁) := Set.prod_union
  have hsplit1 : B₁ ×ˢ twoBallOmega = (B₁ ×ˢ B₀) ∪ (B₁ ×ˢ B₁) := Set.prod_union
  have hsum : (∫ x in twoBallOmega, ∫ y in twoBallOmega, F (x, y)) =
      (∫ p in B₀ ×ˢ B₀, F p ∂(volume.prod volume)) +
        (∫ p in B₀ ×ˢ B₁, F p ∂(volume.prod volume)) +
        ((∫ p in B₁ ×ˢ B₀, F p ∂(volume.prod volume)) +
          (∫ p in B₁ ×ˢ B₁, F p ∂(volume.prod volume))) := by
    rw [← setIntegral_prod _ hF_int, hprod_split,
      setIntegral_union hdisj_L (hB₁m.prod hΩm) hIL0 hIL1,
      hsplit0, setIntegral_union hdisj_0 (hB₀m.prod hB₁m) hI00 hI01,
      hsplit1, setIntegral_union hdisj_1 (hB₁m.prod hB₁m) hI10 hI11]
  have hfin00 : (volume.prod volume) (B₀ ×ˢ B₀) ≠ ⊤ := by
    rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hB₀fin hB₀fin
  have hfin01 : (volume.prod volume) (B₀ ×ˢ B₁) ≠ ⊤ := by
    rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hB₀fin hB₁fin
  have hfin10 : (volume.prod volume) (B₁ ×ˢ B₀) ≠ ⊤ := by
    rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hB₁fin hB₀fin
  have hfin11 : (volume.prod volume) (B₁ ×ˢ B₁) ≠ ⊤ := by
    rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hB₁fin hB₁fin
  have hvB₁ : volume.real B₁ = volume.real B₀ := Measure.addHaar_real_ball_center volume _ _
  have hb00 : (∫ p in B₀ ×ˢ B₀, F p ∂(volume.prod volume)) ≤ c_same * volume.real B₀ ^ 2 := by
    refine (setIntegral_mono_on hI00 (integrableOn_const hfin00) (hB₀m.prod hB₀m)
      fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ hsame0 x hx y hy).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, measure_real_prod_eq_mul, sq, mul_comm]
  have hb11 : (∫ p in B₁ ×ˢ B₁, F p ∂(volume.prod volume)) ≤ c_same * volume.real B₀ ^ 2 := by
    refine (setIntegral_mono_on hI11 (integrableOn_const hfin11) (hB₁m.prod hB₁m)
      fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ hsame1 x hx y hy).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, measure_real_prod_eq_mul, hvB₁, sq, mul_comm]
  have hb01 : (∫ p in B₀ ×ˢ B₁, F p ∂(volume.prod volume)) ≤ c_cross * volume.real B₀ ^ 2 := by
    refine (setIntegral_mono_on hI01 (integrableOn_const hfin01) (hB₀m.prod hB₁m)
      fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ hcross01 x hx y hy).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, measure_real_prod_eq_mul, hvB₁, sq, mul_comm]
  have hb10 : (∫ p in B₁ ×ˢ B₀, F p ∂(volume.prod volume)) ≤ c_cross * volume.real B₀ ^ 2 := by
    refine (setIntegral_mono_on hI10 (integrableOn_const hfin10) (hB₁m.prod hB₀m)
      fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ hcross10 x hx y hy).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, measure_real_prod_eq_mul, hvB₁, sq, mul_comm]
  rw [hsum, volume_real_twoBallOmega]
  dsimp only [B₀] at hb00 hb11 hb01 hb10
  linarith

private lemma exp_neg_le_inv_one_add {a : ℝ} (ha : -1 < a) :
    Real.exp (-a) ≤ (1 + a)⁻¹ := by
  have ha_pos : 0 < 1 + a := by linarith
  rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos a) ha_pos]
  linarith [Real.add_one_le_exp a]

private lemma heatKernel_fin_two_eq (t : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.heatKernel t z = (4 * π * t)⁻¹ * Real.exp (-‖z‖ ^ 2 / (4 * t)) := by
  rw [TauCeti.heatKernel_apply]
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by simp
  rw [hfin, show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]

private lemma cross_u_bounds_twoBall {x y : EuclideanSpace ℝ (Fin 2)}
    (hd_ge : (9 / 10 : ℝ) ≤ dist x y) (hx : x ∈ twoBallOmega) (hy : y ∈ twoBallOmega) :
    (1 / 3 : ℝ) ≤ ‖x - y‖ ^ 2 / (2 * Metric.diam twoBallOmega ^ 2) ∧
      ‖x - y‖ ^ 2 / (2 * Metric.diam twoBallOmega ^ 2) ≤ 1 / 2 := by
  set t : ℝ := 2 * Metric.diam twoBallOmega ^ 2
  obtain ⟨hd1, hd_upper⟩ := diam_twoBallOmega_bounds
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  have ht_upper : t ≤ 121 / 50 := by
    dsimp only [t]
    nlinarith
  have hnorm_ge : (9 / 10 : ℝ) ≤ ‖x - y‖ := by rwa [← dist_eq_norm]
  have hsq_ge : (81 / 100 : ℝ) ≤ ‖x - y‖ ^ 2 := by nlinarith
  have hnorm_le : ‖x - y‖ ≤ Metric.diam twoBallOmega := by
    simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem isBounded_twoBallOmega hx hy
  have hsq_le : ‖x - y‖ ^ 2 ≤ Metric.diam twoBallOmega ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ zero_lt_three ht_pos]
    linarith
  · rw [div_le_div_iff₀ ht_pos zero_lt_two]
    dsimp only [t]
    linarith

/-- Quantitative upper bound on `H_Ω''(t)` at `t = 2 * (diam twoBallOmega)^2` for `twoBallOmega`:
`H_Ω''(t) ≤ (553 / 312) * |Ω|^2 / (4 * π * t^3)`. -/
theorem twoBallOmega_iteratedDeriv_two_le :
    iteratedDeriv 2 (heatContent twoBallOmega) (2 * Metric.diam twoBallOmega ^ 2) ≤
      (553 / 312) *
        (volume.real twoBallOmega ^ 2 / (4 * π * (2 * Metric.diam twoBallOmega ^ 2) ^ 3)) := by
  set t : ℝ := 2 * Metric.diam twoBallOmega ^ 2
  obtain ⟨hd1, _⟩ := diam_twoBallOmega_bounds
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  have hΩm : MeasurableSet twoBallOmega := isOpen_twoBallOmega.measurableSet
  have hΩfin : volume twoBallOmega ≠ ⊤ := isBounded_twoBallOmega.measure_lt_top.ne
  have hR : ∀ x ∈ twoBallOmega, ∀ y ∈ twoBallOmega, ‖x - y‖ ≤ Metric.diam twoBallOmega :=
    fun x hx y hy ↦ by
      simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem isBounded_twoBallOmega hx hy
  have hF_int := integrableOn_iteratedDeriv_two_heatKernel_prod hΩm hΩm hΩfin hΩfin hR ht_pos
  have hsame : ∀ x y : EuclideanSpace ℝ (Fin 2), x ∈ twoBallOmega → y ∈ twoBallOmega →
      iteratedDeriv 2 (fun s ↦ TauCeti.heatKernel s (x - y)) t ≤
        2 / (4 * π * t ^ 3) := by
    intro x y hx hy
    rw [iteratedDeriv_two_heatKernel_eq ht_pos, heatKernel_fin_two_eq t]
    have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by simp
    rw [hfin]
    set u : ℝ := ‖x - y‖ ^ 2 / t
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u ≤ 1 := by
      have hsq : ‖x - y‖ ^ 2 ≤ Metric.diam twoBallOmega ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hR x hx y hy) 2
      rw [div_le_one ht_pos]
      dsimp only [t]
      linarith [sq_nonneg (Metric.diam twoBallOmega)]
    have hpoly : heatKernelSecondPoly 2 u ≤ 2 := by
      have hp := heatKernelSecondPoly_le_const (by norm_num : (0 : ℝ) ≤ 2) hu0 hu1
      linarith
    have hexp : Real.exp (-‖x - y‖ ^ 2 / (4 * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have hprod : heatKernelSecondPoly 2 u * ((4 * π * t)⁻¹ * Real.exp (-‖x - y‖ ^ 2 / (4 * t))) ≤
        2 * (4 * π * t)⁻¹ := by
      have hK_le : (4 * π * t)⁻¹ * Real.exp (-‖x - y‖ ^ 2 / (4 * t)) ≤ (4 * π * t)⁻¹ :=
        mul_le_of_le_one_right (by positivity) hexp
      have hK_nn : 0 ≤ (4 * π * t)⁻¹ * Real.exp (-‖x - y‖ ^ 2 / (4 * t)) := by positivity
      exact mul_le_mul hpoly hK_le hK_nn zero_le_two
    calc heatKernelSecondPoly 2 u *
          ((4 * π * t)⁻¹ * Real.exp (-‖x - y‖ ^ 2 / (4 * t))) / t ^ 2
        ≤ (2 * (4 * π * t)⁻¹) / t ^ 2 := div_le_div_of_nonneg_right hprod (sq_nonneg t)
      _ = 2 / (4 * π * t ^ 3) := by field_simp [ht_pos.ne']
  have hcross : ∀ x y : EuclideanSpace ℝ (Fin 2),
      (9 / 10 : ℝ) ≤ dist x y → x ∈ twoBallOmega → y ∈ twoBallOmega →
      iteratedDeriv 2 (fun s ↦ TauCeti.heatKernel s (x - y)) t ≤
        (241 / 156) / (4 * π * t ^ 3) := by
    intro x y hd_ge hx hy
    obtain ⟨hu_lo, hu_hi⟩ := cross_u_bounds_twoBall hd_ge hx hy
    rw [iteratedDeriv_two_heatKernel_eq ht_pos, heatKernel_fin_two_eq t]
    have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by simp
    rw [hfin]
    set u : ℝ := ‖x - y‖ ^ 2 / t
    have hpoly_nn : 0 ≤ heatKernelSecondPoly 2 u := by
      rw [heatKernelSecondPoly_def]
      nlinarith
    have hpoly_le : heatKernelSecondPoly 2 u ≤ 241 / 144 := by
      rw [heatKernelSecondPoly_def]
      nlinarith
    have hexp : Real.exp (-‖x - y‖ ^ 2 / (4 * t)) ≤ 12 / 13 := by
      have heq : -‖x - y‖ ^ 2 / (4 * t) = -(u / 4) := by dsimp only [u]; ring
      rw [heq]
      have h1 := exp_neg_le_inv_one_add (a := u / 4) (by linarith)
      have h2 : (1 + u / 4)⁻¹ ≤ 12 / 13 := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        linarith
      exact h1.trans h2
    have hprod : heatKernelSecondPoly 2 u * ((4 * π * t)⁻¹ * Real.exp (-‖x - y‖ ^ 2 / (4 * t))) ≤
        (241 / 156) * (4 * π * t)⁻¹ := by
      calc heatKernelSecondPoly 2 u * ((4 * π * t)⁻¹ * Real.exp (-‖x - y‖ ^ 2 / (4 * t)))
          = (4 * π * t)⁻¹ * (heatKernelSecondPoly 2 u * Real.exp (-‖x - y‖ ^ 2 / (4 * t))) := by
            ring
        _ ≤ (4 * π * t)⁻¹ * ((241 / 144) * (12 / 13)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul hpoly_le hexp (Real.exp_pos _).le (by norm_num)
        _ = (241 / 156) * (4 * π * t)⁻¹ := by ring
    calc heatKernelSecondPoly 2 u *
          ((4 * π * t)⁻¹ * Real.exp (-‖x - y‖ ^ 2 / (4 * t))) / t ^ 2
        ≤ ((241 / 156) * (4 * π * t)⁻¹) / t ^ 2 := div_le_div_of_nonneg_right hprod (sq_nonneg t)
      _ = (241 / 156) / (4 * π * t ^ 3) := by field_simp [ht_pos.ne']
  rw [iteratedDeriv_two_heatContent_eq_integral hΩfin ht_pos]
  have hquad := double_integral_twoBall_le hF_int
    (fun x hx y hy ↦ hsame x y (Or.inl hx) (Or.inl hy))
    (fun x hx y hy ↦ hsame x y (Or.inr hx) (Or.inr hy))
    (fun x hx y hy ↦ hcross x y (cross_dist_ge_twoBall hx hy) (Or.inl hx) (Or.inr hy))
    (fun x hx y hy ↦ hcross x y
      (by rw [dist_comm]; exact cross_dist_ge_twoBall hy hx) (Or.inr hx) (Or.inl hy))
  calc (∫ x in twoBallOmega, ∫ y in twoBallOmega,
        iteratedDeriv 2 (fun s ↦ TauCeti.heatKernel s (x - y)) t)
      ≤ ((2 / (4 * π * t ^ 3) + (241 / 156) / (4 * π * t ^ 3)) / 2) *
          volume.real twoBallOmega ^ 2 := hquad
    _ = (553 / 312) * (volume.real twoBallOmega ^ 2 / (4 * π * t ^ 3)) := by ring

/-- Quantitative upper bound on `-H_Ω'(t)` at `t = 2 * (diam twoBallOmega)^2` for `twoBallOmega`:
`-H_Ω'(t) ≤ (12 / 13) * |Ω|^2 / (4 * π * t^2)`. -/
theorem twoBallOmega_neg_deriv_le :
    -deriv (heatContent twoBallOmega) (2 * Metric.diam twoBallOmega ^ 2) ≤
      (12 / 13) *
        (volume.real twoBallOmega ^ 2 / (4 * π * (2 * Metric.diam twoBallOmega ^ 2) ^ 2)) := by
  set t : ℝ := 2 * Metric.diam twoBallOmega ^ 2
  obtain ⟨hd1, _⟩ := diam_twoBallOmega_bounds
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  have hΩm : MeasurableSet twoBallOmega := isOpen_twoBallOmega.measurableSet
  have hΩfin : volume twoBallOmega ≠ ⊤ := isBounded_twoBallOmega.measure_lt_top.ne
  have hR : ∀ x ∈ twoBallOmega, ∀ y ∈ twoBallOmega, ‖x - y‖ ≤ Metric.diam twoBallOmega :=
    fun x hx y hy ↦ by
      simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem isBounded_twoBallOmega hx hy
  have hF_int : IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        -deriv (fun s ↦ TauCeti.heatKernel s (p.1 - p.2)) t)
      (twoBallOmega ×ˢ twoBallOmega) (volume.prod volume) :=
    (integrableOn_deriv_heatKernel_prod hΩm hΩm hΩfin hΩfin hR ht_pos).neg
  have hsame : ∀ x y : EuclideanSpace ℝ (Fin 2),
      -deriv (fun s ↦ TauCeti.heatKernel s (x - y)) t ≤ 1 / (4 * π * t ^ 2) := by
    intro x y
    rw [deriv_heatKernel_eq ht_pos, heatKernel_fin_two_eq t]
    have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by simp
    rw [hfin]
    have hexp : Real.exp (-‖x - y‖ ^ 2 / (4 * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have hfactor : 1 - ‖x - y‖ ^ 2 / (4 * t) ≤ 1 := by
      have h0 : 0 ≤ ‖x - y‖ ^ 2 / (4 * t) := by positivity
      linarith
    have heq : -((1 / t) * (-(2 : ℝ) / 2 + ‖x - y‖ ^ 2 / (4 * t)) *
        ((4 * π * t)⁻¹ * Real.exp (-‖x - y‖ ^ 2 / (4 * t)))) =
        (1 / t) * (4 * π * t)⁻¹ *
          ((1 - ‖x - y‖ ^ 2 / (4 * t)) * Real.exp (-‖x - y‖ ^ 2 / (4 * t))) := by ring
    rw [heq]
    calc (1 / t) * (4 * π * t)⁻¹ *
          ((1 - ‖x - y‖ ^ 2 / (4 * t)) * Real.exp (-‖x - y‖ ^ 2 / (4 * t)))
        ≤ (1 / t) * (4 * π * t)⁻¹ * (1 * 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 : (1 - ‖x - y‖ ^ 2 / (4 * t)) * Real.exp (-‖x - y‖ ^ 2 / (4 * t)) ≤
              1 * Real.exp (-‖x - y‖ ^ 2 / (4 * t)) :=
            mul_le_mul_of_nonneg_right hfactor (Real.exp_pos _).le
          exact h1.trans (by linarith)
      _ = 1 / (4 * π * t ^ 2) := by field_simp [ht_pos.ne']
  have hcross : ∀ x y : EuclideanSpace ℝ (Fin 2),
      (9 / 10 : ℝ) ≤ dist x y → x ∈ twoBallOmega → y ∈ twoBallOmega →
      -deriv (fun s ↦ TauCeti.heatKernel s (x - y)) t ≤ (11 / 13) / (4 * π * t ^ 2) := by
    intro x y hd_ge hx hy
    obtain ⟨hu_lo, hu_hi⟩ := cross_u_bounds_twoBall hd_ge hx hy
    rw [deriv_heatKernel_eq ht_pos, heatKernel_fin_two_eq t]
    have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by simp
    rw [hfin]
    set u : ℝ := ‖x - y‖ ^ 2 / t
    have hfac_nn : 0 ≤ 1 - u / 4 := by linarith
    have hfac_le : 1 - u / 4 ≤ 11 / 12 := by linarith
    have hexp : Real.exp (-‖x - y‖ ^ 2 / (4 * t)) ≤ 12 / 13 := by
      have heq : -‖x - y‖ ^ 2 / (4 * t) = -(u / 4) := by dsimp only [u]; ring
      rw [heq]
      have h1 := exp_neg_le_inv_one_add (a := u / 4) (by linarith)
      have h2 : (1 + u / 4)⁻¹ ≤ 12 / 13 := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        linarith
      exact h1.trans h2
    have heq : -((1 / t) * (-(2 : ℝ) / 2 + ‖x - y‖ ^ 2 / (4 * t)) *
        ((4 * π * t)⁻¹ * Real.exp (-‖x - y‖ ^ 2 / (4 * t)))) =
        (1 / t) * (4 * π * t)⁻¹ * ((1 - u / 4) * Real.exp (-‖x - y‖ ^ 2 / (4 * t))) := by
      dsimp only [u]
      ring
    rw [heq]
    calc (1 / t) * (4 * π * t)⁻¹ * ((1 - u / 4) * Real.exp (-‖x - y‖ ^ 2 / (4 * t)))
        ≤ (1 / t) * (4 * π * t)⁻¹ * ((11 / 12) * (12 / 13)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul hfac_le hexp (Real.exp_pos _).le (by norm_num)
      _ = (11 / 13) / (4 * π * t ^ 2) := by field_simp [ht_pos.ne']
  rw [deriv_heatContent_eq_integral hΩfin ht_pos,
    ← setIntegral_prod _ (integrableOn_deriv_heatKernel_prod hΩm hΩm hΩfin hΩfin hR ht_pos),
    ← integral_neg, setIntegral_prod _ hF_int]
  have hquad := double_integral_twoBall_le hF_int
    (fun x _ y _ ↦ hsame x y)
    (fun x _ y _ ↦ hsame x y)
    (fun x hx y hy ↦ hcross x y (cross_dist_ge_twoBall hx hy) (Or.inl hx) (Or.inr hy))
    (fun x hx y hy ↦ hcross x y
      (by rw [dist_comm]; exact cross_dist_ge_twoBall hy hx) (Or.inr hx) (Or.inl hy))
  calc (∫ x in twoBallOmega, ∫ y in twoBallOmega,
        -deriv (fun s ↦ TauCeti.heatKernel s (x - y)) t)
      ≤ ((1 / (4 * π * t ^ 2) + (11 / 13) / (4 * π * t ^ 2)) / 2) *
          volume.real twoBallOmega ^ 2 := hquad
    _ = (12 / 13) * (volume.real twoBallOmega ^ 2 / (4 * π * t ^ 2)) := by ring

private lemma twoBallOmega_time_pos : 0 < 2 * Metric.diam twoBallOmega ^ 2 := by
  obtain ⟨hd1, _⟩ := diam_twoBallOmega_bounds
  positivity

private lemma twoBallOmega_lt_paperMain2_core :
    iteratedDeriv 2 (heatContent twoBallOmega) (2 * Metric.diam twoBallOmega ^ 2) <
      ((2 * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1) / 2) ^ 2 *
        (Real.exp (-(1 / 8)) /
          (4 * π) ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2)) *
        (volume.real twoBallOmega ^ 2 /
          (2 * Metric.diam twoBallOmega ^ 2) ^
            ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2 + 2)) := by
  have ht_pos : 0 < 2 * Metric.diam twoBallOmega ^ 2 := twoBallOmega_time_pos
  have hvol_pos : 0 < volume.real twoBallOmega :=
    volume_real_pos_of_isOpen_nonempty isOpen_twoBallOmega nonempty_twoBallOmega
      isBounded_twoBallOmega
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by simp
  rw [hfin, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one,
    show (1 : ℝ) + 2 = 3 by norm_num, Real.rpow_ofNat]
  have hexp : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8)) := by
    have h := Real.add_one_le_exp (-(1 / 8 : ℝ))
    linarith
  have hcoeff : (553 / 312 : ℝ) < ((2 * 2 - 1) / 2) ^ 2 * Real.exp (-(1 / 8)) := by
    have h1 : (553 / 312 : ℝ) < ((2 * 2 - 1) / 2) ^ 2 * (7 / 8) := by norm_num
    have h2 : ((2 * 2 - 1) / 2) ^ 2 * (7 / 8 : ℝ) ≤
        ((2 * 2 - 1) / 2) ^ 2 * Real.exp (-(1 / 8)) :=
      mul_le_mul_of_nonneg_left hexp (by norm_num)
    exact h1.trans_le h2
  set t : ℝ := 2 * Metric.diam twoBallOmega ^ 2
  have hfac_pos : 0 < volume.real twoBallOmega ^ 2 / (4 * π * t ^ 3) := by positivity
  calc iteratedDeriv 2 (heatContent twoBallOmega) t
      ≤ (553 / 312) * (volume.real twoBallOmega ^ 2 / (4 * π * t ^ 3)) :=
        twoBallOmega_iteratedDeriv_two_le
    _ < (((2 * 2 - 1) / 2) ^ 2 * Real.exp (-(1 / 8))) *
          (volume.real twoBallOmega ^ 2 / (4 * π * t ^ 3)) :=
        mul_lt_mul_of_pos_right hcoeff hfac_pos
    _ = ((2 * 2 - 1) / 2) ^ 2 * (Real.exp (-(1 / 8)) / (4 * π)) *
          (volume.real twoBallOmega ^ 2 / t ^ 3) := by ring

private lemma twoBallOmega_gt_paperMain3_core :
    -(1 / ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2 + 1)) *
        ((2 * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1) / 2) ^ 2 *
        (Real.exp (-(1 / 8)) /
          (4 * π) ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2)) *
        (volume.real twoBallOmega ^ 2 /
          (2 * Metric.diam twoBallOmega ^ 2) ^
            ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2 + 1)) <
      deriv (heatContent twoBallOmega) (2 * Metric.diam twoBallOmega ^ 2) := by
  have ht_pos : 0 < 2 * Metric.diam twoBallOmega ^ 2 := twoBallOmega_time_pos
  have hvol_pos : 0 < volume.real twoBallOmega :=
    volume_real_pos_of_isOpen_nonempty isOpen_twoBallOmega nonempty_twoBallOmega
      isBounded_twoBallOmega
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by simp
  rw [hfin, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one,
    show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]
  have hexp : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8)) := by
    have h := Real.add_one_le_exp (-(1 / 8 : ℝ))
    linarith
  have hcoeff : (12 / 13 : ℝ) < (1 / 2) * ((2 * 2 - 1) / 2) ^ 2 * Real.exp (-(1 / 8)) := by
    have h1 : (12 / 13 : ℝ) < (1 / 2) * ((2 * 2 - 1) / 2) ^ 2 * (7 / 8) := by norm_num
    have h2 : (1 / 2) * ((2 * 2 - 1) / 2) ^ 2 * (7 / 8 : ℝ) ≤
        (1 / 2) * ((2 * 2 - 1) / 2) ^ 2 * Real.exp (-(1 / 8)) :=
      mul_le_mul_of_nonneg_left hexp (by norm_num)
    exact h1.trans_le h2
  set t : ℝ := 2 * Metric.diam twoBallOmega ^ 2
  have hfac_pos : 0 < volume.real twoBallOmega ^ 2 / (4 * π * t ^ 2) := by positivity
  have hneg_lt : -deriv (heatContent twoBallOmega) t <
      (1 / 2) * ((2 * 2 - 1) / 2) ^ 2 * (Real.exp (-(1 / 8)) / (4 * π)) *
        (volume.real twoBallOmega ^ 2 / t ^ 2) := by
    calc -deriv (heatContent twoBallOmega) t
        ≤ (12 / 13) * (volume.real twoBallOmega ^ 2 / (4 * π * t ^ 2)) :=
          twoBallOmega_neg_deriv_le
      _ < ((1 / 2) * ((2 * 2 - 1) / 2) ^ 2 * Real.exp (-(1 / 8))) *
            (volume.real twoBallOmega ^ 2 / (4 * π * t ^ 2)) :=
          mul_lt_mul_of_pos_right hcoeff hfac_pos
      _ = (1 / 2) * ((2 * 2 - 1) / 2) ^ 2 * (Real.exp (-(1 / 8)) / (4 * π)) *
            (volume.real twoBallOmega ^ 2 / t ^ 2) := by ring
  linarith

/-- On `twoBallOmega ⊆ EuclideanSpace ℝ (Fin 2)`, `twoBallOmega` is open, nonempty, and bounded,
and there exists `t > 0` with `2 * (diam twoBallOmega)² ≤ t` such that
`¬ (((2 * 2 - 1) / 2)² * (exp(-1 / 8) / (4π) ^ (2 / 2)) *`
`(|twoBallOmega|² / t ^ (2 / 2 + 2)) ≤ H_{twoBallOmega}''(t))`. -/
theorem twoBallOmega_not_paperMain2 :
    IsOpen twoBallOmega ∧
      twoBallOmega.Nonempty ∧
      Bornology.IsBounded twoBallOmega ∧
      ∃ t > 0, 2 * Metric.diam twoBallOmega ^ 2 ≤ t ∧
        ¬ (((2 * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1) / 2) ^ 2 *
            (Real.exp (-(1 / 8)) /
              (4 * π) ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2)) *
            (volume.real twoBallOmega ^ 2 /
              t ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2 + 2)) ≤
          iteratedDeriv 2 (heatContent twoBallOmega) t) :=
  ⟨isOpen_twoBallOmega, nonempty_twoBallOmega, isBounded_twoBallOmega,
    2 * Metric.diam twoBallOmega ^ 2, twoBallOmega_time_pos, le_rfl,
    not_le_of_gt twoBallOmega_lt_paperMain2_core⟩

/-- On `twoBallOmega ⊆ EuclideanSpace ℝ (Fin 2)`, `twoBallOmega` is open, nonempty, and bounded,
and there exists `t > 0` with `2 * (diam twoBallOmega)² ≤ t` such that
`¬ (H_{twoBallOmega}'(t) ≤ -(1 / (2 / 2 + 1)) * ((2 * 2 - 1) / 2)² *`
`(exp(-1 / 8) / (4π) ^ (2 / 2)) * (|twoBallOmega|² / t ^ (2 / 2 + 1)))`. -/
theorem twoBallOmega_not_paperMain3 :
    IsOpen twoBallOmega ∧
      twoBallOmega.Nonempty ∧
      Bornology.IsBounded twoBallOmega ∧
      ∃ t > 0, 2 * Metric.diam twoBallOmega ^ 2 ≤ t ∧
        ¬ (deriv (heatContent twoBallOmega) t ≤
          -(1 / ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2 + 1)) *
            ((2 * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1) / 2) ^ 2 *
            (Real.exp (-(1 / 8)) /
              (4 * π) ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2)) *
            (volume.real twoBallOmega ^ 2 /
              t ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2 + 1))) :=
  ⟨isOpen_twoBallOmega, nonempty_twoBallOmega, isBounded_twoBallOmega,
    2 * Metric.diam twoBallOmega ^ 2, twoBallOmega_time_pos, le_rfl,
    not_le_of_gt twoBallOmega_gt_paperMain3_core⟩

/-- On `twoBallOmega ⊆ EuclideanSpace ℝ (Fin 2)`, `twoBallOmega` is open, nonempty, and bounded,
and there exists `t > 0` with `t ≤ 2 * (diam twoBallOmega)²` such that
`¬ (((2 * 2 - 1) / 2)² * (exp(-1 / 8) / (4π) ^ (2 / 2)) *`
`(|twoBallOmega|² / (2 * (diam twoBallOmega)²) ^ (2 / 2 + 2)) ≤ H_{twoBallOmega}''(t))`. -/
theorem twoBallOmega_not_paperMain2small :
    IsOpen twoBallOmega ∧
      twoBallOmega.Nonempty ∧
      Bornology.IsBounded twoBallOmega ∧
      ∃ t > 0, t ≤ 2 * Metric.diam twoBallOmega ^ 2 ∧
        ¬ (((2 * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1) / 2) ^ 2 *
            (Real.exp (-(1 / 8)) /
              (4 * π) ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2)) *
            (volume.real twoBallOmega ^ 2 /
              (2 * Metric.diam twoBallOmega ^ 2) ^
                ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2 + 2)) ≤
          iteratedDeriv 2 (heatContent twoBallOmega) t) :=
  ⟨isOpen_twoBallOmega, nonempty_twoBallOmega, isBounded_twoBallOmega,
    2 * Metric.diam twoBallOmega ^ 2, twoBallOmega_time_pos, le_rfl,
    not_le_of_gt twoBallOmega_lt_paperMain2_core⟩

/-- On `twoBallOmega ⊆ EuclideanSpace ℝ (Fin 2)`, `twoBallOmega` is open, nonempty, and bounded,
and there exists `t > 0` with `t ≤ 2 * (diam twoBallOmega)²` such that
`¬ (H_{twoBallOmega}'(t) ≤ -(1 / (2 / 2 + 1)) * ((2 * 2 - 1) / 2)² *`
`(exp(-1 / 8) / (4π) ^ (2 / 2)) *`
`(|twoBallOmega|² / (2 * (diam twoBallOmega)²) ^ (2 / 2 + 1)))`. -/
theorem twoBallOmega_not_paperMain3small :
    IsOpen twoBallOmega ∧
      twoBallOmega.Nonempty ∧
      Bornology.IsBounded twoBallOmega ∧
      ∃ t > 0, t ≤ 2 * Metric.diam twoBallOmega ^ 2 ∧
        ¬ (deriv (heatContent twoBallOmega) t ≤
          -(1 / ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2 + 1)) *
            ((2 * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1) / 2) ^ 2 *
            (Real.exp (-(1 / 8)) /
              (4 * π) ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2)) *
            (volume.real twoBallOmega ^ 2 /
              (2 * Metric.diam twoBallOmega ^ 2) ^
                ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2 + 1))) :=
  ⟨isOpen_twoBallOmega, nonempty_twoBallOmega, isBounded_twoBallOmega,
    2 * Metric.diam twoBallOmega ^ 2, twoBallOmega_time_pos, le_rfl,
    not_le_of_gt twoBallOmega_gt_paperMain3_core⟩

end TwoBallDimensionTwo

end Papers.arxiv_2504_19217

end
