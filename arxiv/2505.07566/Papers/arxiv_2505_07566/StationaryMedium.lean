module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josselin Garnier, Laure Giovangigli,
   Quentin Goepfert, Pierre Millien, "Probing the speckle to estimate the effective speed of
   sound, a first step towards quantitative ultrasound imaging", arXiv:2505.07566,
   https://arxiv.org/abs/2505.07566. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.SpatialMixing
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2505_07566.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Incoherent Second-Moment Bound and Asymptotics (`lem:incoh`)

Proves the repaired quantitative and asymptotic incoherent second-moment estimates for stationary
integrable-covariance random media on $\mathbb{R}^d$ ($d \ge 2$) under standard Lean axioms,
corresponding to Lemma `lem:incoh` and Remark `rem:remarkA1` of
Garnier--Giovangigli--Goepfert--Millien (`arXiv:2505.07566`).

## Main declarations

* `incoherent_second_moment_bound`: repaired quantitative second-moment estimate for
  $\mathbb{E}[|\int_D (n_\varepsilon(y) - n^\star) F(y)\,\mathrm{d}y|^2]$ with explicit
  Lipschitz, boundary-collar, and exterior-covariance-tail error terms.
* `incoherent_second_moment_asymptotic_scale`: micro-scale $o((\eta^\alpha)^d)$ form of Lemma
  `lem:incoh` for $d \ge 3$ and $p > 0$ under paraxial scaling and $R(\eta) \to +\infty$.
* `incoherent_second_moment_asymptotic`: $o(\eta^{(d-1)/2})$ form of Lemma `lem:incoh` for
  $d \ge 2$ and $p \ge 0$ under paraxial scaling with $1 \le R(\eta)$ and
  $\eta^\alpha R(\eta) = o(\eta)$.

## Source correspondence

Corresponds to `article_amsart.tex` (`arXiv:2505.07566`)
Section 4.3 and Appendix A.

## Formalization notes

In `lem:incoh` (`L949--958`), the change of variables $y = \tilde{y} + \varepsilon x$ restricts
the inner integral to $\tilde{y} \in D \cap (D - \varepsilon x)$; replacing
$F(\tilde{y} + \varepsilon x)$ by $F(\tilde{y})$ over all of $D$ produces an explicit
boundary-collar error proportional to
$\mathrm{vol}(\{y \in D \mid \exists x \in B(0, R),\; y + \varepsilon x \notin D\})$ alongside
the $O(\varepsilon^{d+1} R)$ Lipschitz error and $O(\varepsilon^d \int_{\|s\|\ge R}|C|)$ tail
error.
-/

noncomputable section

namespace Papers.arxiv_2505_07566

open Asymptotics Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ComplexConjugate ENNReal NNReal Pointwise Topology

section IncoherentSecondMoment

private lemma measurableSet_collar {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : MeasurableSet D) (ε R : ℝ) (hε : 0 < ε) :
    MeasurableSet
      {y ∈ D | ∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, y + ε • x ∉ D} := by
  have heq :
      {y ∈ D | ∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, y + ε • x ∉ D} =
        D ∩ ⋃ s ∈ Dᶜ, Metric.ball s (ε * R) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_compl_iff,
      exists_prop, Metric.mem_ball, dist_zero_right]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨x, hxR, hxD⟩
      refine ⟨y + ε • x, hxD, ?_⟩
      rw [dist_eq_norm, show y - (y + ε • x) = -(ε • x) by abel, norm_neg, norm_smul,
        Real.norm_of_nonneg hε.le]
      exact mul_lt_mul_of_pos_left hxR hε
    · rintro ⟨s, hsD, hys⟩
      refine ⟨ε⁻¹ • (s - y), ?_, by simpa [smul_inv_smul₀ hε.ne'] using hsD⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), ← dist_eq_norm, dist_comm]
      exact (inv_mul_lt_iff₀ hε).mpr hys
  rw [heq]
  exact hD.inter (isOpen_biUnion fun _ _ ↦ isOpen_ball).measurableSet

private lemma continuousOn_of_lipschitz {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℂ} {L_F : ℝ} (hLF : 0 ≤ L_F)
    (hF_lip : ∀ y ∈ D, ∀ z ∈ D, ‖F y - F z‖ ≤ L_F * ‖y - z‖) :
    ContinuousOn F D := by
  rw [Metric.continuousOn_iff]
  intro y hy δ hδ
  by_cases hL : L_F = 0
  · refine ⟨1, zero_lt_one, fun z hz _ ↦ ?_⟩
    rw [dist_eq_norm]
    exact (hF_lip z hz y hy).trans_lt (by simpa [hL] using hδ)
  · have hLpos : 0 < L_F := lt_of_le_of_ne hLF (Ne.symm hL)
    refine ⟨δ / L_F, div_pos hδ hLpos, fun z hz hzy ↦ ?_⟩
    rw [dist_eq_norm] at hzy ⊢
    exact (hF_lip z hz y hy).trans_lt ((mul_lt_mul_of_pos_left hzy hLpos).trans_eq
      (mul_div_cancel₀ δ hLpos.ne'))

private lemma integral_mul_eq_fieldCovariance {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    [AddAction (EuclideanSpace ℝ (Fin d)) Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : EuclideanSpace ℝ (Fin d) → Ω → ℝ} {nStar M : ℝ}
    (hn_stat : IsStationaryField P n)
    (hP_mp : ∀ y : EuclideanSpace ℝ (Fin d), MeasurePreserving (y +ᵥ ·) P P)
    (hn_mean : ∀ x, ∫ ω, n x ω ∂P = nStar)
    (hn_bdd : ∀ x ω, |n x ω - nStar| ≤ M)
    (a b : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, (n a ω - nStar) * (n b ω - nStar) ∂P = fieldCovariance P n (a - b) := by
  have hn_meas : ∀ z, Measurable (n z) := fun z ↦
    (isStationaryField_iff.mp hn_stat).1.comp (measurable_const.prodMk measurable_id)
  have hne : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hu : (Set.univ : Set Ω) = ∅ := Set.eq_empty_of_isEmpty _
    simpa [hu] using (measure_univ : P Set.univ = 1)
  obtain ⟨ω₀⟩ := hne
  have hM : 0 ≤ M := (abs_nonneg _).trans (hn_bdd 0 ω₀)
  have hL2 : ∀ z, MemLp (n z) 2 P := fun z ↦
    MemLp.of_bound (hn_meas z).aestronglyMeasurable (|nStar| + M)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        calc |n z ω| = |(n z ω - nStar) + nStar| := by ring_nf
          _ ≤ |n z ω - nStar| + |nStar| := abs_add_le _ _
          _ ≤ M + |nStar| := add_le_add (hn_bdd z ω) le_rfl
          _ = |nStar| + M := add_comm _ _)
  have hae1 := (isStationaryField_iff.mp hn_stat).2 (a - b) b
  have hae2 := (isStationaryField_iff.mp hn_stat).2 0 b
  rw [sub_add_cancel] at hae1
  rw [zero_add] at hae2
  have hcongr : (fun ω ↦ (n a ω - nStar) * (n b ω - nStar)) =ᵐ[P]
      fun ω ↦ (n (a - b) (b +ᵥ ω) - nStar) * (n 0 (b +ᵥ ω) - nStar) := by
    filter_upwards [hae1, hae2] with ω h1 h2
    rw [h1, h2]
  rw [integral_congr_ae hcongr]
  have hm_prod : Measurable fun ω ↦ (n (a - b) ω - nStar) * (n 0 ω - nStar) :=
    ((hn_meas (a - b)).sub measurable_const).mul ((hn_meas 0).sub measurable_const)
  have hshift : (∫ ω, (n (a - b) (b +ᵥ ω) - nStar) * (n 0 (b +ᵥ ω) - nStar) ∂P) =
      ∫ ω, (n (a - b) ω - nStar) * (n 0 ω - nStar) ∂P := by
    have h1 := MeasureTheory.integral_map (μ := P) (hP_mp b).measurable.aemeasurable
      hm_prod.aestronglyMeasurable
    rw [(hP_mp b).map_eq] at h1
    exact h1.symm
  rw [hshift, fieldCovariance_apply, covariance_eq_sub (hL2 (a - b)) (hL2 0),
    hn_mean (a - b), hn_mean 0]
  simp only [Pi.mul_apply]
  have h1_int : Integrable (n (a - b)) P := (hL2 (a - b)).integrable one_le_two
  have h2_int : Integrable (n 0) P := (hL2 0).integrable one_le_two
  have h12_int : Integrable (fun ω ↦ n (a - b) ω * n 0 ω) P :=
    (hL2 (a - b)).integrable_mul (hL2 0)
  have hexp : (fun ω ↦ (n (a - b) ω - nStar) * (n 0 ω - nStar)) =
      fun ω ↦ n (a - b) ω * n 0 ω - nStar * n (a - b) ω - nStar * n 0 ω + nStar ^ 2 := by
    ext ω; ring
  rw [hexp, integral_add, integral_sub, integral_sub, integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul, hn_mean (a - b), hn_mean 0]
  · ring
  · exact h12_int
  · exact h1_int.const_mul _
  · exact h12_int.sub (h1_int.const_mul _)
  · exact h2_int.const_mul _
  · exact (h12_int.sub (h1_int.const_mul _)).sub (h2_int.const_mul _)
  · exact integrable_const _

private lemma norm_indicator_sub_mul_conj_le {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {F : EuclideanSpace ℝ (Fin d) → ℂ} {M_F : ℝ}
    (hMF : 0 ≤ M_F) (hF_bdd : ∀ y ∈ D, ‖F y‖ ≤ M_F) (ε : ℝ)
    (x y' : EuclideanSpace ℝ (Fin d)) (hy' : y' ∈ D) :
    ‖(D.indicator F (y' + ε • x) - F y') * starRingEnd ℂ (F y')‖ ≤ 2 * M_F ^ 2 := by
  rw [norm_mul, RCLike.norm_conj]
  have hind_bd : ‖D.indicator F (y' + ε • x)‖ ≤ M_F := by
    by_cases h : y' + ε • x ∈ D
    · rw [Set.indicator_of_mem h]; exact hF_bdd _ h
    · rw [Set.indicator_of_notMem h, norm_zero]; exact hMF
  have h1 : ‖D.indicator F (y' + ε • x) - F y'‖ ≤ 2 * M_F :=
    (norm_sub_le _ _).trans ((add_le_add hind_bd (hF_bdd y' hy')).trans_eq (by ring))
  calc ‖D.indicator F (y' + ε • x) - F y'‖ * ‖F y'‖
      ≤ (2 * M_F) * M_F := mul_le_mul h1 (hF_bdd y' hy') (norm_nonneg _) (by linarith)
    _ = 2 * M_F ^ 2 := by ring

end IncoherentSecondMoment

public section

/-- **Repaired Lemma `lem:incoh` (quantitative second-moment estimate)**: for any stationary,
mean-$n^\star$, $M$-bounded random field $n$ with integrable covariance $C$, bounded measurable
domain $D \subseteq \mathbb{R}^d$, and bounded $L_F$-Lipschitz test function $F : D \to \mathbb{C}$,
the error between $\mathbb{E}[|\int_D (n_\varepsilon(y) - n^\star) F(y)\,\mathrm{d}y|^2]$ and
$\varepsilon^d (\int_{\mathbb{R}^d} C(s)\,\mathrm{d}s) \int_D |F(y)|^2\,\mathrm{d}y$ is
bounded explicitly by the sum of the $O(\varepsilon^{d+1} R)$ Lipschitz term, the explicit
boundary-collar term
$\mathrm{vol}(\{y \in D \mid \exists x \in B(0, R),\; y + \varepsilon x \notin D\})$,
and the exterior covariance tail $\varepsilon^d \int_{\|s\| \ge R} |C(s)|\,\mathrm{d}s$. -/
theorem incoherent_second_moment_bound {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    [AddAction (EuclideanSpace ℝ (Fin d)) Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : EuclideanSpace ℝ (Fin d) → Ω → ℝ} {nStar M : ℝ}
    (hn_stat : IsStationaryField P n)
    (hP_mp : ∀ y : EuclideanSpace ℝ (Fin d), MeasurePreserving (y +ᵥ ·) P P)
    (hn_mean : ∀ x, ∫ ω, n x ω ∂P = nStar)
    (hn_bdd : ∀ x ω, |n x ω - nStar| ≤ M)
    (hC_int : Integrable (fieldCovariance P n) volume)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_meas : MeasurableSet D)
    (hD_bdd : Bornology.IsBounded D)
    {F : EuclideanSpace ℝ (Fin d) → ℂ} {M_F L_F : ℝ} (hMF : 0 ≤ M_F) (hLF : 0 ≤ L_F)
    (hF_bdd : ∀ y ∈ D, ‖F y‖ ≤ M_F)
    (hF_lip : ∀ y ∈ D, ∀ z ∈ D, ‖F y - F z‖ ≤ L_F * ‖y - z‖)
    {ε R : ℝ} (hε : 0 < ε) (_hR : 0 < R) :
    |(∫ ω, ‖∫ y in D, ((rescaledField ε n y ω - nStar : ℝ) : ℂ) * F y‖ ^ 2 ∂P) -
      ε ^ d * (∫ s, fieldCovariance P n s) * (∫ y in D, ‖F y‖ ^ 2)| ≤
      ε ^ d * (
        (∫ s, |fieldCovariance P n s|) *
          (L_F * M_F * volume.real D * (ε * R) +
            2 * M_F ^ 2 *
              volume.real {y ∈ D | ∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
                y + ε • x ∉ D}) +
        2 * M_F ^ 2 * volume.real D *
          ∫ s in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, |fieldCovariance P n s|) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let C := fieldCovariance P n
  let μD : Measure E := (volume : Measure E).restrict D
  have hD_fin : volume D < ∞ := hD_bdd.measure_lt_top
  have _ : IsFiniteMeasure μD := isFiniteMeasure_restrict.mpr hD_fin.ne
  have hne : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hu : (Set.univ : Set Ω) = ∅ := Set.eq_empty_of_isEmpty _
    simpa [hu] using (measure_univ : P Set.univ = 1)
  obtain ⟨ω₀⟩ := hne
  have hM : 0 ≤ M := (abs_nonneg _).trans (hn_bdd 0 ω₀)
  have hF_cont : ContinuousOn F D := continuousOn_of_lipschitz hLF hF_lip
  have hF_aesm : AEStronglyMeasurable F μD := hF_cont.aestronglyMeasurable hD_meas
  let F0 : E → ℂ := hF_aesm.mk F
  have hF0_meas : Measurable F0 := hF_aesm.stronglyMeasurable_mk.measurable
  let F1 : E → ℂ := fun y ↦ if ‖F0 y‖ ≤ M_F then F0 y else 0
  have hF1_meas : Measurable F1 :=
    Measurable.ite (measurableSet_le hF0_meas.norm measurable_const) hF0_meas measurable_const
  have hF1_bdd : ∀ y : E, ‖F1 y‖ ≤ M_F := fun y ↦ by
    dsimp only [F1]; split_ifs with h
    · exact h
    · simpa using hMF
  have hF_ae_F1 : F =ᵐ[μD] F1 := by
    filter_upwards [hF_aesm.ae_eq_mk, ae_restrict_mem hD_meas] with y hy hyD
    dsimp only [F1]
    change F y = F0 y at hy
    have hbd : ‖F0 y‖ ≤ M_F := by rw [← hy]; exact hF_bdd y hyD
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hbd h, ← hy]
  have hFD_ae : D.indicator F =ᵐ[volume] D.indicator F1 := by
    filter_upwards [(ae_restrict_iff' hD_meas).mp hF_ae_F1] with y hy
    by_cases hyD : y ∈ D <;> simp [hyD, hy]
  let C0 : E → ℝ := hC_int.aestronglyMeasurable.mk C
  have hC0_meas : Measurable C0 := hC_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hC_ae : C =ᵐ[volume] C0 := hC_int.aestronglyMeasurable.ae_eq_mk
  have hC0_int : Integrable C0 volume := hC_int.congr hC_ae
  let q : E → Ω → ℝ := fun x ω ↦ n x ω - nStar
  have hq_meas : Measurable (Function.uncurry q) :=
    (isStationaryField_iff.mp hn_stat).1.sub measurable_const
  let g1 : Ω → E → ℂ := fun ω y ↦ (q (ε⁻¹ • y) ω : ℂ) * F1 y
  have hg1_meas : Measurable (Function.uncurry g1) := by
    have hq_eps : Measurable fun p : Ω × E ↦ (q (ε⁻¹ • p.2) p.1 : ℂ) :=
      Complex.continuous_ofReal.measurable.comp
        (hq_meas.comp ((measurable_const_smul ε⁻¹).comp measurable_snd |>.prodMk measurable_fst))
    exact hq_eps.mul (hF1_meas.comp measurable_snd)
  let H1 : (E × E) × Ω → ℂ := fun p ↦ g1 p.2 p.1.1 * starRingEnd ℂ (g1 p.2 p.1.2)
  have hH1_meas : Measurable H1 :=
    (hg1_meas.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).mul
      (Complex.continuous_conj.measurable.comp
        (hg1_meas.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
  have hH1_int : Integrable H1 ((μD.prod μD).prod P) := by
    refine Integrable.of_bound hH1_meas.aestronglyMeasurable ((M * M_F) ^ 2)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [H1, norm_mul, RCLike.norm_conj, g1, Complex.norm_real, Real.norm_eq_abs, sq]
    exact mul_le_mul
      (mul_le_mul (hn_bdd _ _) (hF1_bdd _) (norm_nonneg _) hM)
      (mul_le_mul (hn_bdd _ _) (hF1_bdd _) (norm_nonneg _) hM)
      (by positivity) (by positivity)
  have hI_coe : ((∫ ω, ‖∫ y in D, ((rescaledField ε n y ω - nStar : ℝ) : ℂ) * F y‖ ^ 2 ∂P : ℝ) :
      ℂ) = ∫ y' in D, ∫ y in D, (C (ε⁻¹ • (y - y')) : ℂ) * (F1 y * starRingEnd ℂ (F1 y')) := by
    have hres (ω : Ω) :
        ((‖∫ y in D, ((rescaledField ε n y ω - nStar : ℝ) : ℂ) * F y‖ ^ 2 : ℝ) : ℂ) =
          ∫ p : E × E, H1 (p, ω) ∂(μD.prod μD) := by
      have heq : (∫ y in D, ((rescaledField ε n y ω - nStar : ℝ) : ℂ) * F y) =
          ∫ y, g1 ω y ∂μD := by
        refine integral_congr_ae ?_
        filter_upwards [hF_ae_F1] with y hy
        dsimp only [g1]
        rw [rescaledField_apply, hy]
      rw [Complex.ofReal_pow, heq, ← Complex.mul_conj', ← integral_conj,
        ← integral_prod_mul (g1 ω) (fun y ↦ starRingEnd ℂ (g1 ω y))]
    have hcoe : ((∫ ω, ‖∫ y in D, ((rescaledField ε n y ω - nStar : ℝ) : ℂ) * F y‖ ^ 2 ∂P : ℝ) :
        ℂ) = ∫ ω, ((‖∫ y in D, ((rescaledField ε n y ω - nStar : ℝ) : ℂ) * F y‖ ^ 2 : ℝ) : ℂ)
          ∂P := by
      simpa only [RCLike.ofReal_eq_complex_ofReal] using
        (integral_ofReal (𝕜 := ℂ) (μ := P) (f := fun ω ↦
          ‖∫ y in D, ((rescaledField ε n y ω - nStar : ℝ) : ℂ) * F y‖ ^ 2)).symm
    rw [hcoe, integral_congr_ae (Filter.Eventually.of_forall hres),
      ← integral_prod_symm H1 hH1_int, integral_prod H1 hH1_int,
      integral_prod_symm _ hH1_int.integral_prod_left]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y' ↦
      integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_))
    dsimp only
    have hfact : (fun ω ↦ H1 ((y, y'), ω)) = fun ω ↦
        (F1 y * starRingEnd ℂ (F1 y')) * ((q (ε⁻¹ • y) ω * q (ε⁻¹ • y') ω : ℝ) : ℂ) := by
      ext ω; simp only [H1, g1, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]; ring
    rw [hfact, integral_const_mul, show (∫ ω, ((q (ε⁻¹ • y) ω * q (ε⁻¹ • y') ω : ℝ) : ℂ) ∂P) =
      ((∫ ω, q (ε⁻¹ • y) ω * q (ε⁻¹ • y') ω ∂P : ℝ) : ℂ) from by
        simpa only [RCLike.ofReal_eq_complex_ofReal] using
          (integral_ofReal (𝕜 := ℂ) (μ := P) (f := fun ω ↦ q (ε⁻¹ • y) ω * q (ε⁻¹ • y') ω)),
      integral_mul_eq_fieldCovariance hn_stat hP_mp hn_mean hn_bdd (ε⁻¹ • y) (ε⁻¹ • y'),
      ← smul_sub]
    ring
  let G0 : E × E → ℂ := fun p ↦ (C0 p.2 : ℂ) * (D.indicator F1 (p.1 + ε • p.2) *
    starRingEnd ℂ (F1 p.1))
  let G1 : E × E → ℂ := fun p ↦ (C0 p.2 : ℂ) * (F1 p.1 * starRingEnd ℂ (F1 p.1))
  have hG0_meas : Measurable G0 :=
    (Complex.continuous_ofReal.measurable.comp (hC0_meas.comp measurable_snd)).mul
      (((hF1_meas.indicator hD_meas).comp
        (measurable_fst.add ((measurable_const_smul ε).comp measurable_snd))).mul
        (Complex.continuous_conj.measurable.comp (hF1_meas.comp measurable_fst)))
  have hG1_meas : Measurable G1 :=
    (Complex.continuous_ofReal.measurable.comp (hC0_meas.comp measurable_snd)).mul
      ((hF1_meas.comp measurable_fst).mul
        (Complex.continuous_conj.measurable.comp (hF1_meas.comp measurable_fst)))
  have hG0_int : Integrable G0 (μD.prod volume) := by
    refine ((hC0_int.abs.mul_const (M_F ^ 2)).comp_snd μD).mono' hG0_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [G0, norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj]
    have hind_bd : ‖D.indicator F1 (p.1 + ε • p.2)‖ ≤ M_F := by
      by_cases h : p.1 + ε • p.2 ∈ D
      · rw [Set.indicator_of_mem h]; exact hF1_bdd _
      · rw [Set.indicator_of_notMem h, norm_zero]; exact hMF
    calc |C0 p.2| * (‖D.indicator F1 (p.1 + ε • p.2)‖ * ‖F1 p.1‖)
        ≤ |C0 p.2| * (M_F * M_F) := mul_le_mul_of_nonneg_left
          (mul_le_mul hind_bd (hF1_bdd _) (norm_nonneg _) hMF) (abs_nonneg _)
      _ = |C0 p.2| * M_F ^ 2 := by ring
  have hG1_int : Integrable G1 (μD.prod volume) := by
    refine ((hC0_int.abs.mul_const (M_F ^ 2)).comp_snd μD).mono' hG1_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [G1, norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj]
    calc |C0 p.2| * (‖F1 p.1‖ * ‖F1 p.1‖)
        ≤ |C0 p.2| * (M_F * M_F) := mul_le_mul_of_nonneg_left
          (mul_le_mul (hF1_bdd _) (hF1_bdd _) (norm_nonneg _) hMF) (abs_nonneg _)
      _ = |C0 p.2| * M_F ^ 2 := by ring
  have hcov_var (y' : E) :
      (∫ y in D, (C (ε⁻¹ • (y - y')) : ℂ) * (F1 y * starRingEnd ℂ (F1 y'))) =
        ((ε ^ d : ℝ) : ℂ) * ∫ x, G0 (y', x) := by
    have hind : (∫ y in D, (C (ε⁻¹ • (y - y')) : ℂ) * (F1 y * starRingEnd ℂ (F1 y'))) =
        ∫ y, (C (ε⁻¹ • (y - y')) : ℂ) * (D.indicator F1 y * starRingEnd ℂ (F1 y')) := by
      rw [← integral_indicator hD_meas]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ D <;> simp [hy]
    rw [hind, ← integral_add_left_eq_self (fun y ↦
      (C (ε⁻¹ • (y - y')) : ℂ) * (D.indicator F1 y * starRingEnd ℂ (F1 y'))) y']
    have hshift_eq : (fun y ↦ (C (ε⁻¹ • ((y' + y) - y')) : ℂ) *
        (D.indicator F1 (y' + y) * starRingEnd ℂ (F1 y'))) =
        fun y ↦ (C (ε⁻¹ • y) : ℂ) * (D.indicator F1 (y' + y) * starRingEnd ℂ (F1 y')) := by
      ext y; simp only [add_sub_cancel_left]
    rw [hshift_eq]
    have hsmul := Measure.integral_comp_smul (volume : Measure E)
      (fun u ↦ (C (ε⁻¹ • u) : ℂ) * (D.indicator F1 (y' + u) * starRingEnd ℂ (F1 y'))) ε
    rw [finrank_euclideanSpace_fin, abs_inv, abs_of_pos (pow_pos hε d)] at hsmul
    have hsmul' : (∫ u, (C (ε⁻¹ • u) : ℂ) * (D.indicator F1 (y' + u) * starRingEnd ℂ (F1 y'))) =
        (ε ^ d : ℝ) • ∫ x, (C x : ℂ) * (D.indicator F1 (y' + ε • x) * starRingEnd ℂ (F1 y')) := by
      have heq1 : (fun x ↦ (C (ε⁻¹ • (ε • x)) : ℂ) *
          (D.indicator F1 (y' + ε • x) * starRingEnd ℂ (F1 y'))) =
          fun x ↦ (C x : ℂ) * (D.indicator F1 (y' + ε • x) * starRingEnd ℂ (F1 y')) := by
        ext x; rw [inv_smul_smul₀ hε.ne']
      rw [heq1] at hsmul
      calc (∫ u, (C (ε⁻¹ • u) : ℂ) * (D.indicator F1 (y' + u) * starRingEnd ℂ (F1 y')))
          = (ε ^ d) • ((ε ^ d)⁻¹ • ∫ u, (C (ε⁻¹ • u) : ℂ) *
              (D.indicator F1 (y' + u) * starRingEnd ℂ (F1 y'))) := by
            rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero d hε.ne'), one_smul]
        _ = (ε ^ d) • ∫ x, (C x : ℂ) * (D.indicator F1 (y' + ε • x) * starRingEnd ℂ (F1 y')) := by
            rw [← hsmul]
    rw [hsmul', Complex.real_smul]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hC_ae] with x hx
    dsimp only [G0]; rw [hx]
  have hLHS_eq : ((∫ ω, ‖∫ y in D, ((rescaledField ε n y ω - nStar : ℝ) : ℂ) * F y‖ ^ 2 ∂P : ℝ) :
      ℂ) = ((ε ^ d : ℝ) : ℂ) * ∫ x, ∫ y' in D, G0 (y', x) := by
    rw [hI_coe, integral_congr_ae (Filter.Eventually.of_forall hcov_var), integral_const_mul]
    congr 1
    exact integral_integral_swap hG0_int
  have hRHS_eq : ((ε ^ d * (∫ s, C s) * (∫ y in D, ‖F y‖ ^ 2) : ℝ) : ℂ) =
      ((ε ^ d : ℝ) : ℂ) * ∫ x, ∫ y' in D, G1 (y', x) := by
    have hF_sq : ((∫ y in D, ‖F y‖ ^ 2 : ℝ) : ℂ) = ∫ y' in D, F1 y' * starRingEnd ℂ (F1 y') := by
      have heq : (∫ y in D, ((‖F y‖ ^ 2 : ℝ) : ℂ)) = ∫ y' in D, F1 y' * starRingEnd ℂ (F1 y') := by
        refine integral_congr_ae ?_
        filter_upwards [hF_ae_F1] with y hy
        rw [hy, Complex.ofReal_pow, ← Complex.mul_conj']
      rw [← heq]
      simpa only [RCLike.ofReal_eq_complex_ofReal] using
        (integral_ofReal (𝕜 := ℂ) (μ := μD) (f := fun y ↦ ‖F y‖ ^ 2)).symm
    have hC_coe : ((∫ s, C s : ℝ) : ℂ) = ∫ x, (C0 x : ℂ) := by
      rw [integral_congr_ae hC_ae]
      simpa only [RCLike.ofReal_eq_complex_ofReal] using
        (integral_ofReal (𝕜 := ℂ) (μ := volume) (f := C0)).symm
    rw [Complex.ofReal_mul, Complex.ofReal_mul, hF_sq, hC_coe, mul_assoc]
    congr 1
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [G1]; rw [integral_const_mul]
  let diffInt : E → ℂ := fun x ↦ ∫ y' in D, (G0 (y', x) - G1 (y', x))
  have hdiff_int : Integrable diffInt volume :=
    (hG0_int.sub hG1_int).integral_prod_right
  have hdiff_eq : (∫ x, ∫ y' in D, G0 (y', x)) - (∫ x, ∫ y' in D, G1 (y', x)) =
      ∫ x, diffInt x := by
    rw [← integral_sub hG0_int.integral_prod_right hG1_int.integral_prod_right]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hx0 : Integrable (fun y' ↦ G0 (y', x)) μD := by
      refine Integrable.of_bound (hG0_meas.comp (measurable_id.prodMk measurable_const)
        |>.aestronglyMeasurable) (|C0 x| * M_F ^ 2) (Filter.Eventually.of_forall fun y' ↦ ?_)
      simp only [G0, norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj]
      have hind_bd : ‖D.indicator F1 (y' + ε • x)‖ ≤ M_F := by
        by_cases h : y' + ε • x ∈ D
        · rw [Set.indicator_of_mem h]; exact hF1_bdd _
        · rw [Set.indicator_of_notMem h, norm_zero]; exact hMF
      calc |C0 x| * (‖D.indicator F1 (y' + ε • x)‖ * ‖F1 y'‖)
          ≤ |C0 x| * (M_F * M_F) := mul_le_mul_of_nonneg_left
            (mul_le_mul hind_bd (hF1_bdd _) (norm_nonneg _) hMF) (abs_nonneg _)
        _ = |C0 x| * M_F ^ 2 := by ring
    have hx1 : Integrable (fun y' ↦ G1 (y', x)) μD := by
      refine Integrable.of_bound (hG1_meas.comp (measurable_id.prodMk measurable_const)
        |>.aestronglyMeasurable) (|C0 x| * M_F ^ 2) (Filter.Eventually.of_forall fun y' ↦ ?_)
      simp only [G1, norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj]
      calc |C0 x| * (‖F1 y'‖ * ‖F1 y'‖)
          ≤ |C0 x| * (M_F * M_F) := mul_le_mul_of_nonneg_left
            (mul_le_mul (hF1_bdd _) (hF1_bdd _) (norm_nonneg _) hMF) (abs_nonneg _)
        _ = |C0 x| * M_F ^ 2 := by ring
    exact (integral_sub hx0 hx1).symm
  have hnorm_sub : |(∫ ω, ‖∫ y in D, ((rescaledField ε n y ω - nStar : ℝ) : ℂ) * F y‖ ^ 2 ∂P) -
      ε ^ d * (∫ s, C s) * (∫ y in D, ‖F y‖ ^ 2)| =
      ε ^ d * ‖∫ x, diffInt x‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, hLHS_eq, hRHS_eq, ← mul_sub,
      hdiff_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_pos hε d).le]
  let collar : Set E := {y ∈ D | ∃ x ∈ Metric.ball (0 : E) R, y + ε • x ∉ D}
  have hm_col : MeasurableSet collar := measurableSet_collar hD_meas ε R hε
  have hcol_sub : collar ⊆ D := fun _ hy ↦ hy.1
  have hdiff_ae_F (x : E) : diffInt x =
      (C0 x : ℂ) * ∫ y' in D, (D.indicator F (y' + ε • x) - F y') * starRingEnd ℂ (F y') := by
    have htran : (fun y' ↦ D.indicator F1 (y' + ε • x)) =ᵐ[μD]
        fun y' ↦ D.indicator F (y' + ε • x) :=
      ae_restrict_of_ae (hFD_ae.symm.comp_tendsto
        (measurePreserving_add_right volume (ε • x)).quasiMeasurePreserving.tendsto_ae)
    have hcongr : (fun y' ↦ G0 (y', x) - G1 (y', x)) =ᵐ[μD]
        fun y' ↦ (C0 x : ℂ) * ((D.indicator F (y' + ε • x) - F y') * starRingEnd ℂ (F y')) := by
      filter_upwards [htran, hF_ae_F1] with y' hy1 hy2
      dsimp only [G0, G1]; rw [hy1, ← hy2]; ring
    rw [← integral_const_mul]
    exact integral_congr_ae hcongr
  have hbd_all (x : E) : ‖diffInt x‖ ≤ |C0 x| * (2 * M_F ^ 2 * volume.real D) := by
    rw [hdiff_ae_F x, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (norm_setIntegral_le_of_norm_le_const hD_fin (norm_indicator_sub_mul_conj_le hMF hF_bdd ε x))
      (abs_nonneg _)
  have hbd_ball : ∀ x ∈ Metric.ball (0 : E) R,
      ‖diffInt x‖ ≤ |C0 x| * (L_F * M_F * volume.real D * (ε * R) +
        2 * M_F ^ 2 * volume.real collar) := fun x hx ↦ by
    rw [hdiff_ae_F x, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    let g_err : E → ℂ := fun y' ↦ (D.indicator F (y' + ε • x) - F y') * starRingEnd ℂ (F y')
    have hg_aesm : AEStronglyMeasurable g_err μD := by
      have hae : g_err =ᵐ[μD] fun y' ↦ (D.indicator F1 (y' + ε • x) - F1 y') *
          starRingEnd ℂ (F1 y') := by
        have htran : (fun y' ↦ D.indicator F (y' + ε • x)) =ᵐ[μD]
            fun y' ↦ D.indicator F1 (y' + ε • x) :=
          ae_restrict_of_ae (hFD_ae.comp_tendsto
            (measurePreserving_add_right volume (ε • x)).quasiMeasurePreserving.tendsto_ae)
        filter_upwards [htran, hF_ae_F1] with y' hy1 hy2
        dsimp only [g_err]; rw [hy1, hy2]
      refine AEStronglyMeasurable.congr ?_ hae.symm
      exact (((hF1_meas.indicator hD_meas).comp
        (measurable_id.add_const (ε • x))).sub hF1_meas).mul
        (Complex.continuous_conj.measurable.comp hF1_meas) |>.aestronglyMeasurable
    have hg_intD : IntegrableOn g_err D volume := by
      refine Integrable.of_bound hg_aesm (2 * M_F ^ 2) ?_
      filter_upwards [ae_restrict_mem hD_meas] with y' hy'
      exact norm_indicator_sub_mul_conj_le hMF hF_bdd ε x y' hy'
    have hsplit : ∫ y' in D, g_err y' =
        (∫ y' in D \ collar, g_err y') + ∫ y' in collar, g_err y' :=
      eq_add_of_sub_eq (setIntegral_sdiff hm_col hg_intD hcol_sub).symm
    rw [hsplit]
    have hxR : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hcore_pt : ∀ y' ∈ D \ collar, ‖g_err y'‖ ≤ L_F * M_F * (ε * R) := fun y' ⟨hy'D, hy'c⟩ ↦ by
      have hy_in : y' + ε • x ∈ D := by
        by_contra hnot
        exact hy'c ⟨hy'D, x, hx, hnot⟩
      dsimp only [g_err]
      rw [Set.indicator_of_mem hy_in, norm_mul, RCLike.norm_conj]
      have hlip : ‖F (y' + ε • x) - F y'‖ ≤ L_F * (ε * R) := by
        calc ‖F (y' + ε • x) - F y'‖
            ≤ L_F * ‖(y' + ε • x) - y'‖ := hF_lip _ hy_in y' hy'D
          _ = L_F * (ε * ‖x‖) := by
              rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
          _ ≤ L_F * (ε * R) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxR.le hε.le) hLF
      calc ‖F (y' + ε • x) - F y'‖ * ‖F y'‖
          ≤ (L_F * (ε * R)) * M_F :=
            mul_le_mul hlip (hF_bdd y' hy'D) (norm_nonneg _) (by positivity)
        _ = L_F * M_F * (ε * R) := by ring
    have hcol_pt : ∀ y' ∈ collar, ‖g_err y'‖ ≤ 2 * M_F ^ 2 := fun y' hy' ↦
      norm_indicator_sub_mul_conj_le hMF hF_bdd ε x y' (hcol_sub hy')
    have hvol_diff : volume.real (D \ collar) ≤ volume.real D := by
      rw [Measure.real_def, Measure.real_def]
      exact ENNReal.toReal_mono hD_fin.ne (measure_mono Set.sdiff_subset)
    have h1 := (norm_setIntegral_le_of_norm_le_const
      ((measure_mono Set.sdiff_subset).trans_lt hD_fin) hcore_pt).trans
      (mul_le_mul_of_nonneg_left hvol_diff (by positivity))
    have h2 := norm_setIntegral_le_of_norm_le_const
      ((measure_mono hcol_sub).trans_lt hD_fin) hcol_pt
    calc ‖(∫ y' in D \ collar, g_err y') + ∫ y' in collar, g_err y'‖
        ≤ ‖∫ y' in D \ collar, g_err y'‖ + ‖∫ y' in collar, g_err y'‖ := norm_add_le _ _
      _ ≤ (L_F * M_F * (ε * R)) * volume.real D + (2 * M_F ^ 2) * volume.real collar :=
          add_le_add h1 h2
      _ = L_F * M_F * volume.real D * (ε * R) + 2 * M_F ^ 2 * volume.real collar := by ring
  have hsplit_int : ∫ x, diffInt x =
      (∫ x in Metric.ball (0 : E) R, diffInt x) +
        ∫ x in (Metric.ball (0 : E) R)ᶜ, diffInt x :=
    (integral_add_compl measurableSet_ball hdiff_int).symm
  have h1_ball : ‖∫ x in Metric.ball (0 : E) R, diffInt x‖ ≤
      (∫ s, |C s|) * (L_F * M_F * volume.real D * (ε * R) +
        2 * M_F ^ 2 * volume.real collar) := by
    let K1 := L_F * M_F * volume.real D * (ε * R) + 2 * M_F ^ 2 * volume.real collar
    have hK1_nn : 0 ≤ K1 := by positivity
    calc ‖∫ x in Metric.ball (0 : E) R, diffInt x‖
        ≤ ∫ x in Metric.ball (0 : E) R, ‖diffInt x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Metric.ball (0 : E) R, |C0 x| * K1 :=
          setIntegral_mono_on hdiff_int.norm.integrableOn
            (hC0_int.abs.mul_const K1).integrableOn measurableSet_ball hbd_ball
      _ ≤ ∫ x, |C0 x| * K1 :=
          setIntegral_le_integral (hC0_int.abs.mul_const K1)
            (Filter.Eventually.of_forall fun _ ↦ by positivity)
      _ = (∫ x, |C0 x|) * K1 := integral_mul_const _ _
      _ = (∫ s, |C s|) * K1 := by
          congr 1; exact integral_congr_ae (hC_ae.symm.fun_comp abs)
  have h2_compl : ‖∫ x in (Metric.ball (0 : E) R)ᶜ, diffInt x‖ ≤
      2 * M_F ^ 2 * volume.real D * ∫ s in (Metric.ball (0 : E) R)ᶜ, |C s| := by
    let K2 := 2 * M_F ^ 2 * volume.real D
    have hK2_nn : 0 ≤ K2 := by positivity
    calc ‖∫ x in (Metric.ball (0 : E) R)ᶜ, diffInt x‖
        ≤ ∫ x in (Metric.ball (0 : E) R)ᶜ, ‖diffInt x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in (Metric.ball (0 : E) R)ᶜ, |C0 x| * K2 :=
          setIntegral_mono_on hdiff_int.norm.integrableOn
            (hC0_int.abs.mul_const K2).integrableOn measurableSet_ball.compl
            fun x _ ↦ hbd_all x
      _ = K2 * ∫ x in (Metric.ball (0 : E) R)ᶜ, |C0 x| := by
          rw [integral_mul_const, mul_comm]
      _ = K2 * ∫ s in (Metric.ball (0 : E) R)ᶜ, |C s| := by
          congr 1; exact setIntegral_congr_ae measurableSet_ball.compl
            (hC_ae.symm.fun_comp abs |>.mono fun _ hx _ ↦ hx)
  rw [hnorm_sub, hsplit_int]
  refine mul_le_mul_of_nonneg_left ?_ (pow_pos hε d).le
  exact (norm_add_le _ _).trans (add_le_add h1_ball h2_compl)

end

section IncoherentAsymptoticHelpers

private lemma incoherent_second_moment_err_isBigO {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    [AddAction (EuclideanSpace ℝ (Fin d)) Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : EuclideanSpace ℝ (Fin d) → Ω → ℝ} {nStar M : ℝ}
    (hn_stat : IsStationaryField P n)
    (hP_mp : ∀ y : EuclideanSpace ℝ (Fin d), MeasurePreserving (y +ᵥ ·) P P)
    (hn_mean : ∀ x, ∫ ω, n x ω ∂P = nStar)
    (hn_bdd : ∀ x ω, |n x ω - nStar| ≤ M)
    (hC_int : Integrable (fieldCovariance P n) volume)
    {Φ : ℝ → ℝ} {p : ℝ} (hp : 0 ≤ p)
    (hC_le : ∀ x, |fieldCovariance P n x| ≤ Φ ‖x‖)
    (hmom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Φ ‖x‖ * ‖x‖ ^ p) volume)
    {α : ℝ} {R : ℝ → ℝ}
    (hR_pos : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < R η)
    (hεR : (fun η ↦ η ^ α * R η) =o[𝓝[>] (0 : ℝ)] id)
    {D : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hD_meas : ∀ᶠ η in 𝓝[>] (0 : ℝ), MeasurableSet (D η))
    (hD_bdd : ∀ᶠ η in 𝓝[>] (0 : ℝ), Bornology.IsBounded (D η))
    {F : ℝ → EuclideanSpace ℝ (Fin d) → ℂ} {M_F L_F : ℝ → ℝ}
    (hMF_nn : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 ≤ M_F η)
    (hLF_nn : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 ≤ L_F η)
    (hF_bdd : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ y ∈ D η, ‖F η y‖ ≤ M_F η)
    (hF_lip : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ y ∈ D η, ∀ z ∈ D η, ‖F η y - F η z‖ ≤ L_F η * ‖y - z‖)
    (hM_scale : M_F =O[𝓝[>] (0 : ℝ)] fun η ↦ η⁻¹)
    (hL_scale : L_F =O[𝓝[>] (0 : ℝ)] fun η ↦ η ^ (-2 : ℝ))
    (hD_scale : (fun η ↦ volume.real (D η)) =O[𝓝[>] (0 : ℝ)] fun η ↦ η ^ (((d : ℝ) + 1) / 2))
    (hCollar_scale : (fun η ↦
      volume.real {y ∈ D η | ∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R η),
        y + (η ^ α) • x ∉ D η}) =O[𝓝[>] (0 : ℝ)]
      fun η ↦ (η ^ α * R η) * η ^ (((d : ℝ) - 1) / 2)) :
    (fun η ↦ (∫ ω, ‖∫ y in D η, ((rescaledField (η ^ α) n y ω - nStar : ℝ) : ℂ) * F η y‖ ^ 2 ∂P) -
      (η ^ α) ^ d * (∫ s, fieldCovariance P n s) * (∫ y in D η, ‖F η y‖ ^ 2))
      =O[𝓝[>] (0 : ℝ)]
        (fun η ↦ (η ^ α) ^ d * (
          (∫ s, |fieldCovariance P n s|) *
            (L_F η * M_F η * volume.real (D η) * (η ^ α * R η)) +
          (∫ s, |fieldCovariance P n s|) *
            (2 * M_F η ^ 2 * volume.real
              {y ∈ D η | ∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R η),
                y + (η ^ α) • x ∉ D η}) +
          2 * M_F η ^ 2 * volume.real (D η) *
            (R η ^ (-p) * ∫ x : EuclideanSpace ℝ (Fin d), Φ ‖x‖ * ‖x‖ ^ p))) ∧
      (fun η ↦ (∫ s, |fieldCovariance P n s|) *
        (L_F η * M_F η * volume.real (D η) * (η ^ α * R η)))
        =o[𝓝[>] (0 : ℝ)] (fun η ↦ η ^ (((d : ℝ) - 3) / 2)) ∧
      (fun η ↦ (∫ s, |fieldCovariance P n s|) *
        (2 * M_F η ^ 2 * volume.real
          {y ∈ D η | ∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R η),
            y + (η ^ α) • x ∉ D η}))
        =o[𝓝[>] (0 : ℝ)] (fun η ↦ η ^ (((d : ℝ) - 3) / 2)) ∧
      (fun η ↦ M_F η ^ 2 * volume.real (D η))
        =O[𝓝[>] (0 : ℝ)] (fun η ↦ η ^ (((d : ℝ) - 3) / 2)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let C := fieldCovariance P n
  let I_C : ℝ := ∫ s, |C s|
  let I_m : ℝ := ∫ x : E, Φ ‖x‖ * ‖x‖ ^ p
  let err : ℝ → ℝ := fun η ↦
    (∫ ω, ‖∫ y in D η, ((rescaledField (η ^ α) n y ω - nStar : ℝ) : ℂ) * F η y‖ ^ 2 ∂P) -
      (η ^ α) ^ d * (∫ s, C s) * (∫ y in D η, ‖F η y‖ ^ 2)
  let t1 : ℝ → ℝ := fun η ↦ I_C * (L_F η * M_F η * volume.real (D η) * (η ^ α * R η))
  let t2 : ℝ → ℝ := fun η ↦
    I_C * (2 * M_F η ^ 2 * volume.real
      {y ∈ D η | ∃ x ∈ Metric.ball (0 : E) (R η), y + (η ^ α) • x ∉ D η})
  let t3 : ℝ → ℝ := fun η ↦ 2 * M_F η ^ 2 * volume.real (D η) * (R η ^ (-p) * I_m)
  have hη_pos : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η := eventually_mem_nhdsWithin
  have htail : ∀ η, 0 < R η →
      ∫ s in (Metric.ball (0 : E) (R η))ᶜ, |C s| ≤ R η ^ (-p) * I_m := fun η hR0 ↦ by
    have hsub : (∫ s, |C s|) - ∫ s in Metric.ball (0 : E) (R η), |C s| =
        ∫ s in (Metric.ball (0 : E) (R η))ᶜ, |C s| :=
      sub_eq_iff_eq_add'.mpr (integral_add_compl measurableSet_ball hC_int.abs).symm
    have hnorm := norm_integral_compl_ball_le_rpow hp hR0 hC_int.abs
      (fun x ↦ by simpa [Real.norm_eq_abs] using hC_le x) hmom
    rw [hsub, Real.norm_of_nonneg (setIntegral_nonneg measurableSet_ball.compl
      fun _ _ ↦ abs_nonneg _)] at hnorm
    exact hnorm
  have herr_le : err =O[𝓝[>] (0 : ℝ)] fun η ↦ (η ^ α) ^ d * (t1 η + t2 η + t3 η) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hη_pos, hR_pos, hD_meas, hD_bdd, hMF_nn, hLF_nn, hF_bdd, hF_lip] with
      η hη0 hR0 hDm hDb hMF hLF hFb hFl
    have hbd := incoherent_second_moment_bound hn_stat hP_mp hn_mean hn_bdd hC_int
      hDm hDb hMF hLF hFb hFl (Real.rpow_pos_of_pos hη0 α) hR0
    have htail_η := htail η hR0
    have hC_nn : 0 ≤ I_C := integral_nonneg fun _ ↦ abs_nonneg _
    have hcol_nn : 0 ≤ volume.real
        {y ∈ D η | ∃ x ∈ Metric.ball (0 : E) (R η), y + (η ^ α) • x ∉ D η} := measureReal_nonneg
    have hmono : I_C * (L_F η * M_F η * volume.real (D η) * (η ^ α * R η) +
          2 * M_F η ^ 2 * volume.real
            {y ∈ D η | ∃ x ∈ Metric.ball (0 : E) (R η), y + (η ^ α) • x ∉ D η}) +
          2 * M_F η ^ 2 * volume.real (D η) * ∫ s in (Metric.ball (0 : E) (R η))ᶜ, |C s| ≤
        t1 η + t2 η + t3 η := by
      have h3 := mul_le_mul_of_nonneg_left htail_η
        (by positivity : 0 ≤ 2 * M_F η ^ 2 * volume.real (D η))
      dsimp only [t1, t2, t3]
      linarith
    have hfinal := hbd.trans
      (mul_le_mul_of_nonneg_left hmono (pow_pos (Real.rpow_pos_of_pos hη0 α) d).le)
    have hrhs_nn : 0 ≤ (η ^ α) ^ d * (t1 η + t2 η + t3 η) := by
      refine mul_nonneg (pow_pos (Real.rpow_pos_of_pos hη0 α) d).le ?_
      have hR_nn : 0 ≤ R η ^ (-p) := Real.rpow_nonneg hR0.le _
      have hIm_nn : 0 ≤ I_m := integral_nonneg fun x ↦ mul_nonneg
        ((abs_nonneg _).trans (hC_le x)) (Real.rpow_nonneg (norm_nonneg x) p)
      have h1 : 0 ≤ t1 η := by
        have hεR_nn : 0 ≤ η ^ α * R η := mul_nonneg (Real.rpow_pos_of_pos hη0 α).le hR0.le
        exact mul_nonneg hC_nn
          (mul_nonneg (mul_nonneg (mul_nonneg hLF hMF) measureReal_nonneg) hεR_nn)
      have h2 : 0 ≤ t2 η := mul_nonneg hC_nn
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hcol_nn)
      have h3 : 0 ≤ t3 η := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        measureReal_nonneg) (mul_nonneg hR_nn hIm_nn)
      exact add_nonneg (add_nonneg h1 h2) h3
    change |err η| ≤ _ at hfinal
    simpa [Real.norm_eq_abs, one_mul, Real.norm_of_nonneg hrhs_nn] using hfinal
  have h1_scale : (fun η : ℝ ↦ η ^ (-2 : ℝ) * η⁻¹ * η ^ (((d : ℝ) + 1) / 2) * η) =O[𝓝[>] (0 : ℝ)]
      fun η ↦ η ^ (((d : ℝ) - 3) / 2) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hη_pos] with η hη0
    have hexp : η ^ (-2 : ℝ) * η⁻¹ * η ^ (((d : ℝ) + 1) / 2) * η = η ^ (((d : ℝ) - 3) / 2) := by
      calc η ^ (-2 : ℝ) * η⁻¹ * η ^ (((d : ℝ) + 1) / 2) * η
          = η ^ (-2 : ℝ) * (η⁻¹ * η) * η ^ (((d : ℝ) + 1) / 2) := by ring
        _ = η ^ (-2 : ℝ) * η ^ (((d : ℝ) + 1) / 2) := by rw [inv_mul_cancel₀ hη0.ne', mul_one]
        _ = η ^ (((d : ℝ) - 3) / 2) := by rw [← Real.rpow_add hη0]; congr 1; ring
    rw [hexp, one_mul]
  have ht1_o : t1 =o[𝓝[>] (0 : ℝ)] fun η ↦ η ^ (((d : ℝ) - 3) / 2) :=
    ((((hL_scale.mul hM_scale).mul hD_scale).mul_isLittleO hεR).trans_isBigO
      h1_scale).const_mul_left I_C
  have hM2_scale : (fun η ↦ M_F η ^ 2) =O[𝓝[>] (0 : ℝ)] fun η ↦ (η⁻¹) ^ 2 := by
    simpa only [sq] using hM_scale.mul hM_scale
  have h2_scale : (fun η : ℝ ↦ (η⁻¹) ^ 2 * (η * η ^ (((d : ℝ) - 1) / 2))) =O[𝓝[>] (0 : ℝ)]
      fun η ↦ η ^ (((d : ℝ) - 3) / 2) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hη_pos] with η hη0
    have hexp : (η⁻¹) ^ 2 * (η * η ^ (((d : ℝ) - 1) / 2)) = η ^ (((d : ℝ) - 3) / 2) := by
      calc (η⁻¹) ^ 2 * (η * η ^ (((d : ℝ) - 1) / 2))
          = η⁻¹ * (η⁻¹ * η) * η ^ (((d : ℝ) - 1) / 2) := by ring
        _ = η ^ (-1 : ℝ) * η ^ (((d : ℝ) - 1) / 2) := by
            rw [inv_mul_cancel₀ hη0.ne', mul_one, Real.rpow_neg_one]
        _ = η ^ (((d : ℝ) - 3) / 2) := by rw [← Real.rpow_add hη0]; congr 1; ring
    rw [hexp, one_mul]
  have ht2_o : t2 =o[𝓝[>] (0 : ℝ)] fun η ↦ η ^ (((d : ℝ) - 3) / 2) := by
    have hcol_o := hCollar_scale.trans_isLittleO (hεR.mul_isBigO (isBigO_refl _ _))
    have hpre := (hM2_scale.mul_isLittleO hcol_o).trans_isBigO h2_scale
    have ht2_eq : t2 = fun η ↦ I_C * (2 * (M_F η ^ 2 * volume.real
        {y ∈ D η | ∃ x ∈ Metric.ball (0 : E) (R η), y + (η ^ α) • x ∉ D η})) := by
      ext η; dsimp only [t2]; ring
    rw [ht2_eq]
    exact (hpre.const_mul_left 2).const_mul_left I_C
  have h3_scale : (fun η : ℝ ↦ (η⁻¹) ^ 2 * η ^ (((d : ℝ) + 1) / 2)) =O[𝓝[>] (0 : ℝ)]
      fun η ↦ η ^ (((d : ℝ) - 3) / 2) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hη_pos] with η hη0
    have hexp : (η⁻¹) ^ 2 * η ^ (((d : ℝ) + 1) / 2) = η ^ (((d : ℝ) - 3) / 2) := by
      calc (η⁻¹) ^ 2 * η ^ (((d : ℝ) + 1) / 2)
          = η ^ (-1 : ℝ) * η ^ (-1 : ℝ) * η ^ (((d : ℝ) + 1) / 2) := by
            rw [sq, Real.rpow_neg_one]
        _ = η ^ (((d : ℝ) - 3) / 2) := by
            rw [← Real.rpow_add hη0, ← Real.rpow_add hη0]; congr 1; ring
    rw [hexp, one_mul]
  have hMD_O : (fun η ↦ M_F η ^ 2 * volume.real (D η)) =O[𝓝[>] (0 : ℝ)]
      fun η ↦ η ^ (((d : ℝ) - 3) / 2) :=
    (hM2_scale.mul hD_scale).trans h3_scale
  exact ⟨herr_le, ht1_o, ht2_o, hMD_O⟩

end IncoherentAsymptoticHelpers

public section

/-- **Repaired Lemma `lem:incoh` (micro-scale $o(\varepsilon^d)$ asymptotic form, $d \ge 3$)**:
under the paraxial scaling $M_F = O(\eta^{-1})$, $L_F = O(\eta^{-2})$,
$\mathrm{vol}(D_\eta) = O(\eta^{(d+1)/2})$, and boundary-collar volume
$O((\varepsilon R)\,\eta^{(d-1)/2})$ with $R(\eta) \to +\infty$ and $\varepsilon(\eta) R(\eta) =
o(\eta)$ (Remark `rem:remarkA1`), the second-moment discrepancy is $o((\eta^\alpha)^d)$ as
$\eta \to 0^+$. -/
theorem incoherent_second_moment_asymptotic_scale {d : ℕ} (hd : 3 ≤ d) {Ω : Type*}
    [MeasurableSpace Ω] [AddAction (EuclideanSpace ℝ (Fin d)) Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : EuclideanSpace ℝ (Fin d) → Ω → ℝ} {nStar M : ℝ}
    (hn_stat : IsStationaryField P n)
    (hP_mp : ∀ y : EuclideanSpace ℝ (Fin d), MeasurePreserving (y +ᵥ ·) P P)
    (hn_mean : ∀ x, ∫ ω, n x ω ∂P = nStar)
    (hn_bdd : ∀ x ω, |n x ω - nStar| ≤ M)
    (hC_int : Integrable (fieldCovariance P n) volume)
    {Φ : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hC_le : ∀ x, |fieldCovariance P n x| ≤ Φ ‖x‖)
    (hmom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Φ ‖x‖ * ‖x‖ ^ p) volume)
    {α : ℝ} {R : ℝ → ℝ}
    (hR_pos : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < R η)
    (hR_top : Tendsto R (𝓝[>] (0 : ℝ)) atTop)
    (hεR : (fun η ↦ η ^ α * R η) =o[𝓝[>] (0 : ℝ)] id)
    {D : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hD_meas : ∀ᶠ η in 𝓝[>] (0 : ℝ), MeasurableSet (D η))
    (hD_bdd : ∀ᶠ η in 𝓝[>] (0 : ℝ), Bornology.IsBounded (D η))
    {F : ℝ → EuclideanSpace ℝ (Fin d) → ℂ} {M_F L_F : ℝ → ℝ}
    (hMF_nn : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 ≤ M_F η)
    (hLF_nn : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 ≤ L_F η)
    (hF_bdd : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ y ∈ D η, ‖F η y‖ ≤ M_F η)
    (hF_lip : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ y ∈ D η, ∀ z ∈ D η, ‖F η y - F η z‖ ≤ L_F η * ‖y - z‖)
    (hM_scale : M_F =O[𝓝[>] (0 : ℝ)] fun η ↦ η⁻¹)
    (hL_scale : L_F =O[𝓝[>] (0 : ℝ)] fun η ↦ η ^ (-2 : ℝ))
    (hD_scale : (fun η ↦ volume.real (D η)) =O[𝓝[>] (0 : ℝ)] fun η ↦ η ^ (((d : ℝ) + 1) / 2))
    (hCollar_scale : (fun η ↦
      volume.real {y ∈ D η | ∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R η),
        y + (η ^ α) • x ∉ D η}) =O[𝓝[>] (0 : ℝ)]
      fun η ↦ (η ^ α * R η) * η ^ (((d : ℝ) - 1) / 2)) :
    (fun η ↦ (∫ ω, ‖∫ y in D η, ((rescaledField (η ^ α) n y ω - nStar : ℝ) : ℂ) * F η y‖ ^ 2 ∂P) -
      (η ^ α) ^ d * (∫ s, fieldCovariance P n s) * (∫ y in D η, ‖F η y‖ ^ 2))
      =o[𝓝[>] (0 : ℝ)] fun η ↦ (η ^ α) ^ d := by
  let E := EuclideanSpace ℝ (Fin d)
  let I_m : ℝ := ∫ x : E, Φ ‖x‖ * ‖x‖ ^ p
  obtain ⟨herr_le, ht1_pow, ht2_pow, hMD_pow⟩ :=
    incoherent_second_moment_err_isBigO hn_stat hP_mp hn_mean hn_bdd hC_int hp.le hC_le hmom
      hR_pos hεR hD_meas hD_bdd hMF_nn hLF_nn hF_bdd hF_lip hM_scale hL_scale hD_scale
      hCollar_scale
  have hη_pos : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η := eventually_mem_nhdsWithin
  have hη_lt1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds zero_lt_one)
  have hpow_O1 : (fun η : ℝ ↦ η ^ (((d : ℝ) - 3) / 2)) =O[𝓝[>] (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hη_pos, hη_lt1] with η hη0 hη1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hη0.le _), norm_one, one_mul]
    have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
    exact Real.rpow_le_one hη0.le hη1.le (by linarith)
  have ht1_o := ht1_pow.trans_isBigO hpow_O1
  have ht2_o := ht2_pow.trans_isBigO hpow_O1
  have hRp : (fun η ↦ R η ^ (-p)) =o[𝓝[>] (0 : ℝ)] fun _ ↦ (1 : ℝ) :=
    (Asymptotics.isLittleO_const_iff (by norm_num : (1 : ℝ) ≠ 0)).mpr
      ((tendsto_rpow_neg_atTop hp).comp hR_top)
  have ht3_o : (fun η ↦ 2 * M_F η ^ 2 * volume.real (D η) * (R η ^ (-p) * I_m)) =o[𝓝[>] (0 : ℝ)]
      fun _ ↦ (1 : ℝ) := by
    have hmid : (fun η ↦ (M_F η ^ 2 * volume.real (D η)) * R η ^ (-p)) =o[𝓝[>] (0 : ℝ)]
        fun _ ↦ (1 : ℝ) := by
      simpa only [mul_one] using (hMD_pow.trans hpow_O1).mul_isLittleO hRp
    have heq : (fun η ↦ 2 * M_F η ^ 2 * volume.real (D η) * (R η ^ (-p) * I_m)) =
        fun η ↦ (2 * I_m) * ((M_F η ^ 2 * volume.real (D η)) * R η ^ (-p)) := by
      ext η; ring
    rw [heq]
    exact hmid.const_mul_left (2 * I_m)
  have hprod_o : (fun η ↦ (η ^ α) ^ d * (
      (∫ s, |fieldCovariance P n s|) *
        (L_F η * M_F η * volume.real (D η) * (η ^ α * R η)) +
      (∫ s, |fieldCovariance P n s|) *
        (2 * M_F η ^ 2 * volume.real
          {y ∈ D η | ∃ x ∈ Metric.ball (0 : E) (R η), y + (η ^ α) • x ∉ D η}) +
      2 * M_F η ^ 2 * volume.real (D η) * (R η ^ (-p) * I_m))) =o[𝓝[>] (0 : ℝ)]
      fun η ↦ (η ^ α) ^ d := by
    simpa only [mul_one] using (isBigO_refl (fun η ↦ (η ^ α) ^ d) (𝓝[>] (0 : ℝ))).mul_isLittleO
      ((ht1_o.add ht2_o).add ht3_o)
  exact herr_le.trans_isLittleO hprod_o

/-- **Repaired Lemma `lem:incoh` (paraxial $o(\eta^{(d-1)/2})$ asymptotic form, $d \ge 2$)**:
under the paraxial scaling $M_F = O(\eta^{-1})$, $L_F = O(\eta^{-2})$,
$\mathrm{vol}(D_\eta) = O(\eta^{(d+1)/2})$, and boundary-collar volume
$O((\varepsilon R)\,\eta^{(d-1)/2})$ with $1 \le R(\eta)$ and $\eta^\alpha R(\eta) = o(\eta)$
(Remark `rem:remarkA1`), the second-moment discrepancy is $o(\eta^{(d-1)/2})$ as
$\eta \to 0^+$. -/
theorem incoherent_second_moment_asymptotic {d : ℕ} (hd : 2 ≤ d) {Ω : Type*}
    [MeasurableSpace Ω] [AddAction (EuclideanSpace ℝ (Fin d)) Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : EuclideanSpace ℝ (Fin d) → Ω → ℝ} {nStar M : ℝ}
    (hn_stat : IsStationaryField P n)
    (hP_mp : ∀ y : EuclideanSpace ℝ (Fin d), MeasurePreserving (y +ᵥ ·) P P)
    (hn_mean : ∀ x, ∫ ω, n x ω ∂P = nStar)
    (hn_bdd : ∀ x ω, |n x ω - nStar| ≤ M)
    (hC_int : Integrable (fieldCovariance P n) volume)
    {Φ : ℝ → ℝ} {p : ℝ} (hp : 0 ≤ p)
    (hC_le : ∀ x, |fieldCovariance P n x| ≤ Φ ‖x‖)
    (hmom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Φ ‖x‖ * ‖x‖ ^ p) volume)
    {α : ℝ} {R : ℝ → ℝ}
    (hR_ge : ∀ᶠ η in 𝓝[>] (0 : ℝ), 1 ≤ R η)
    (hεR : (fun η ↦ η ^ α * R η) =o[𝓝[>] (0 : ℝ)] id)
    {D : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hD_meas : ∀ᶠ η in 𝓝[>] (0 : ℝ), MeasurableSet (D η))
    (hD_bdd : ∀ᶠ η in 𝓝[>] (0 : ℝ), Bornology.IsBounded (D η))
    {F : ℝ → EuclideanSpace ℝ (Fin d) → ℂ} {M_F L_F : ℝ → ℝ}
    (hMF_nn : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 ≤ M_F η)
    (hLF_nn : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 ≤ L_F η)
    (hF_bdd : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ y ∈ D η, ‖F η y‖ ≤ M_F η)
    (hF_lip : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ y ∈ D η, ∀ z ∈ D η, ‖F η y - F η z‖ ≤ L_F η * ‖y - z‖)
    (hM_scale : M_F =O[𝓝[>] (0 : ℝ)] fun η ↦ η⁻¹)
    (hL_scale : L_F =O[𝓝[>] (0 : ℝ)] fun η ↦ η ^ (-2 : ℝ))
    (hD_scale : (fun η ↦ volume.real (D η)) =O[𝓝[>] (0 : ℝ)] fun η ↦ η ^ (((d : ℝ) + 1) / 2))
    (hCollar_scale : (fun η ↦
      volume.real {y ∈ D η | ∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R η),
        y + (η ^ α) • x ∉ D η}) =O[𝓝[>] (0 : ℝ)]
      fun η ↦ (η ^ α * R η) * η ^ (((d : ℝ) - 1) / 2)) :
    (fun η ↦ (∫ ω, ‖∫ y in D η, ((rescaledField (η ^ α) n y ω - nStar : ℝ) : ℂ) * F η y‖ ^ 2 ∂P) -
      (η ^ α) ^ d * (∫ s, fieldCovariance P n s) * (∫ y in D η, ‖F η y‖ ^ 2))
      =o[𝓝[>] (0 : ℝ)] fun η ↦ η ^ (((d : ℝ) - 1) / 2) := by
  let E := EuclideanSpace ℝ (Fin d)
  let I_m : ℝ := ∫ x : E, Φ ‖x‖ * ‖x‖ ^ p
  have hR_pos : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < R η := hR_ge.mono fun _ h ↦ zero_lt_one.trans_le h
  obtain ⟨herr_le, ht1_pow, ht2_pow, hMD_pow⟩ :=
    incoherent_second_moment_err_isBigO hn_stat hP_mp hn_mean hn_bdd hC_int hp hC_le hmom
      hR_pos hεR hD_meas hD_bdd hMF_nn hLF_nn hF_bdd hF_lip hM_scale hL_scale hD_scale
      hCollar_scale
  have hη_pos : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η := eventually_mem_nhdsWithin
  have hη_lt1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds zero_lt_one)
  have hRp_O1 : (fun η ↦ R η ^ (-p)) =O[𝓝[>] (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hR_ge] with η hR1
    have hR0 := zero_lt_one.trans_le hR1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hR0.le _), norm_one, one_mul]
    simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hR1 (neg_nonpos.mpr hp)
  have ht3_pow : (fun η ↦ 2 * M_F η ^ 2 * volume.real (D η) * (R η ^ (-p) * I_m))
      =O[𝓝[>] (0 : ℝ)] fun η ↦ η ^ (((d : ℝ) - 3) / 2) := by
    have hmid : (fun η ↦ (M_F η ^ 2 * volume.real (D η)) * R η ^ (-p)) =O[𝓝[>] (0 : ℝ)]
        fun η ↦ η ^ (((d : ℝ) - 3) / 2) := by
      simpa only [mul_one] using hMD_pow.mul hRp_O1
    have heq : (fun η ↦ 2 * M_F η ^ 2 * volume.real (D η) * (R η ^ (-p) * I_m)) =
        fun η ↦ (2 * I_m) * ((M_F η ^ 2 * volume.real (D η)) * R η ^ (-p)) := by
      ext η; ring
    rw [heq]
    exact hmid.const_mul_left (2 * I_m)
  have hsum_O : (fun η ↦
      (∫ s, |fieldCovariance P n s|) * (L_F η * M_F η * volume.real (D η) * (η ^ α * R η)) +
      (∫ s, |fieldCovariance P n s|) * (2 * M_F η ^ 2 * volume.real
        {y ∈ D η | ∃ x ∈ Metric.ball (0 : E) (R η), y + (η ^ α) • x ∉ D η}) +
      2 * M_F η ^ 2 * volume.real (D η) * (R η ^ (-p) * I_m)) =O[𝓝[>] (0 : ℝ)]
      fun η ↦ η ^ (((d : ℝ) - 3) / 2) :=
    (ht1_pow.isBigO.add ht2_pow.isBigO).add ht3_pow
  have hε_le : (fun η : ℝ ↦ η ^ α) =O[𝓝[>] (0 : ℝ)] fun η ↦ η ^ α * R η := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hη_pos, hR_ge] with η hη0 hR1
    have hε0 := Real.rpow_pos_of_pos hη0 α
    rw [Real.norm_of_nonneg hε0.le,
      Real.norm_of_nonneg (mul_nonneg hε0.le (zero_lt_one.trans_le hR1).le), one_mul]
    exact le_mul_of_one_le_right hε0.le hR1
  have hε_id : (fun η : ℝ ↦ η ^ α) =o[𝓝[>] (0 : ℝ)] fun η ↦ η :=
    hε_le.trans_isLittleO hεR
  have hid_O1 : (fun η : ℝ ↦ η) =O[𝓝[>] (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hη_pos, hη_lt1] with η hη0 hη1
    rw [Real.norm_of_nonneg hη0.le, norm_one, one_mul]
    exact hη1.le
  have hε_O1 : (fun η : ℝ ↦ η ^ α) =O[𝓝[>] (0 : ℝ)] fun _ ↦ (1 : ℝ) :=
    (hε_id.trans_isBigO hid_O1).isBigO
  have hε_d : (fun η : ℝ ↦ (η ^ α) ^ d) =o[𝓝[>] (0 : ℝ)] fun η ↦ η ^ (2 : ℕ) := by
    have hpow_eq : (fun η : ℝ ↦ (η ^ α) ^ d) = fun η ↦ (η ^ α) ^ 2 * (η ^ α) ^ (d - 2) := by
      ext η; rw [← pow_add, Nat.add_sub_of_le hd]
    rw [hpow_eq]
    have hε2 : (fun η : ℝ ↦ (η ^ α) ^ 2) =o[𝓝[>] (0 : ℝ)] fun η ↦ η ^ (2 : ℕ) := by
      simpa only [sq] using hε_id.mul hε_id
    have hεd2 : (fun η : ℝ ↦ (η ^ α) ^ (d - 2)) =O[𝓝[>] (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
      simpa only [one_pow] using hε_O1.pow (d - 2)
    simpa only [mul_one] using hε2.mul_isBigO hεd2
  have hprod_o := hε_d.mul_isBigO hsum_O
  have hrhs_O : (fun η : ℝ ↦ η ^ (2 : ℕ) * η ^ (((d : ℝ) - 3) / 2)) =O[𝓝[>] (0 : ℝ)]
      fun η ↦ η ^ (((d : ℝ) - 1) / 2) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hη_pos, hη_lt1] with η hη0 hη1
    have hexp : η ^ (2 : ℕ) * η ^ (((d : ℝ) - 3) / 2) = η ^ (((d : ℝ) + 1) / 2) := by
      rw [← Real.rpow_natCast η 2, ← Real.rpow_add hη0]; congr 1; norm_num; ring
    rw [hexp, Real.norm_of_nonneg (Real.rpow_nonneg hη0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hη0.le _), one_mul]
    exact Real.rpow_le_rpow_of_exponent_ge hη0 hη1.le (by linarith)
  exact herr_le.trans_isLittleO (hprod_o.trans_isBigO hrhs_O)

end

end Papers.arxiv_2505_07566

end
