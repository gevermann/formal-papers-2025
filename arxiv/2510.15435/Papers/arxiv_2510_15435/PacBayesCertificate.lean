module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luo Long, Coralia Cartis, Paz Fink Shustin,
   "Nonlinear Dimensionality Reduction Techniques for Bayesian Optimization", arXiv:2510.15435,
   https://arxiv.org/abs/2510.15435. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2510_15435.Defs

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# PAC–Bayes Population Reconstruction Certificate for Fixed-VAE LSBO

This module proves the PAC–Bayes population reconstruction certificate (Lemma 1) of Luo Long,
Coralia Cartis, and Paz Fink Shustin, *Nonlinear Dimensionality Reduction Techniques for Bayesian
Optimization* (`arXiv:2510.15435`), entirely under standard Lean axioms by proving the specialized
PAC–Bayes generalization bound of Mbacke–Clerc–Germain (2023, Theorem 4.3) directly from
Donsker–Varadhan duality, KL tensorization, Fubini's theorem, Hoeffding's lemma, Markov's
inequality, and Kantorovich–Rubinstein weak duality.

## Main declarations

* KL tensorization: `klDiv_pi_fin`.
* Encoder-shift Kantorovich–Rubinstein bounds: `popReconLoss_sub_integral_le`,
  `popReconLoss_sub_integral_le_mul_diam`.
* Centered empirical reconstruction gap and exponential moment bounds: `reconGap`, `reconGap_def`,
  `integral_exp_reconGap_le`, `integral_integral_exp_reconGap_le`.
* High-probability certificate events and main theorems: `expMomentGoodEvent`,
  `expMomentGoodEvent_def`, `mem_expMomentGoodEvent_iff`, `measure_expMomentGoodEvent_ge`,
  `integral_popReconLoss_le_pacBayesBound_of_mem_expMomentGoodEvent`, `pacBayesCertEvent`,
  `pacBayesCertEvent_def`, `mem_pacBayesCertEvent_iff`, `isClosed_pacBayesCertEvent`,
  `measurableSet_pacBayesCertEvent`, `mbacke_pacBayes_population_bound`,
  `pacBayes_population_certificate`, `pacBayes_population_certificate_toReal`.

## Source correspondence

Formalizes Appendix C.1 of
`sn-article.tex` (`arXiv:2510.15435`), together with the cited
specialization of Mbacke–Clerc–Germain (2023), Theorem 4.3.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_15435

/-! ### 1. KL Tensorization on Finite Product Measures -/

section KLTensorization

private lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    InformationTheory.klDiv (μ.map e) (ν.map e) = InformationTheory.klDiv μ ν := by
  refine le_antisymm (InformationTheory.klDiv_map_le μ ν e.measurable) ?_
  have hback := InformationTheory.klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rw [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable] at hback
  simpa [e.symm_comp_self] using hback

/-- Relative entropy tensorizes across finite `Fin N` products of probability measures:
`klDiv (Measure.pi p) (Measure.pi q) = ∑ i, klDiv (p i) (q i)`. -/
theorem klDiv_pi_fin {α : Type*} [MeasurableSpace α] :
    ∀ {N : ℕ} (p q : Fin N → Measure α)
      [∀ i, IsProbabilityMeasure (p i)] [∀ i, IsProbabilityMeasure (q i)],
      InformationTheory.klDiv (Measure.pi p) (Measure.pi q) =
        ∑ i : Fin N, InformationTheory.klDiv (p i) (q i)
  | 0, p, q, _, _ => by
      have hEq : Measure.pi p = Measure.pi q := by
        ext s _
        rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
        · simp
        · have hs : s = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y x ▸ hx
          rw [hs, measure_univ, measure_univ]
      rw [hEq, InformationTheory.klDiv_self, Finset.univ_eq_empty, Finset.sum_empty]
  | N + 1, p, q, _, _ => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ α) 0
      have hp : (Measure.pi p).map e = (p 0).prod (Measure.pi fun j : Fin N ↦ p j.succ) := by
        simpa [e, Fin.zero_succAbove] using
          (MeasureTheory.measurePreserving_piFinSuccAbove p 0).map_eq
      have hq : (Measure.pi q).map e = (q 0).prod (Measure.pi fun j : Fin N ↦ q j.succ) := by
        simpa [e, Fin.zero_succAbove] using
          (MeasureTheory.measurePreserving_piFinSuccAbove q 0).map_eq
      calc
        InformationTheory.klDiv (Measure.pi p) (Measure.pi q)
            = InformationTheory.klDiv ((Measure.pi p).map e) ((Measure.pi q).map e) :=
              (klDiv_map_measurableEquiv e (Measure.pi p) (Measure.pi q)).symm
        _ = InformationTheory.klDiv ((p 0).prod (Measure.pi fun j : Fin N ↦ p j.succ))
              ((q 0).prod (Measure.pi fun j : Fin N ↦ q j.succ)) := by
              rw [hp, hq]
        _ = InformationTheory.klDiv (p 0) (q 0) +
              InformationTheory.klDiv (Measure.pi fun j : Fin N ↦ p j.succ)
                (Measure.pi fun j : Fin N ↦ q j.succ) :=
              TauCeti.klDiv_prod_prod
        _ = InformationTheory.klDiv (p 0) (q 0) +
              ∑ j : Fin N, InformationTheory.klDiv (p j.succ) (q j.succ) := by
              rw [klDiv_pi_fin (fun j : Fin N ↦ p j.succ) (fun j : Fin N ↦ q j.succ)]
        _ = ∑ i : Fin (N + 1), InformationTheory.klDiv (p i) (q i) :=
              (Fin.sum_univ_succ fun i : Fin (N + 1) ↦ InformationTheory.klDiv (p i) (q i)).symm

end KLTensorization

/-! ### 2. Encoder-Shift Bound via Kantorovich–Rubinstein -/

section EncoderShift

variable {D d : ℕ}

private lemma lipschitzWith_inv_mul_norm_sub_decoder
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)} {K_θ : NNReal}
    (hr : LipschitzWith K_θ r) (hKθ : 0 < K_θ) (x : EuclideanSpace ℝ (Fin D)) :
    LipschitzWith 1 (fun z ↦ (K_θ : ℝ)⁻¹ * ‖x - r z‖) := by
  have hKθpos : (0 : ℝ) < (K_θ : ℝ) := NNReal.coe_pos.mpr hKθ
  refine LipschitzWith.of_dist_le_mul fun z z' ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.mpr hKθpos)]
  calc
    (K_θ : ℝ)⁻¹ * |‖x - r z‖ - ‖x - r z'‖|
        ≤ (K_θ : ℝ)⁻¹ * ((K_θ : ℝ) * ‖z - z'‖) :=
          mul_le_mul_of_nonneg_left (abs_norm_sub_decoder_le hr x z z') (inv_nonneg.mpr hKθpos.le)
    _ = ‖z - z'‖ := inv_mul_cancel_left₀ hKθpos.ne' ‖z - z'‖

/-- Shifting the diagonal Gaussian encoder from `x` to `y` changes the expected reconstruction loss
at `x` by at most `K_φ * K_θ * ‖x - y‖`. -/
theorem popReconLoss_sub_integral_le
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)}
    {K_θ : NNReal} {K_φ : ℝ} (hr : LipschitzWith K_θ r) (hs : ∀ x, ∀ j, 0 < s x j)
    (hEnc : ∀ x y, Real.sqrt (‖m x - m y‖ ^ 2 + ‖s x - s y‖ ^ 2) ≤ K_φ * ‖x - y‖)
    (hKφ : 0 ≤ K_φ) (x y : EuclideanSpace ℝ (Fin D)) :
    popReconLoss r m s x - ∫ z, ‖x - r z‖ ∂(diagGaussian (m y) (s y)) ≤
      K_φ * (K_θ : ℝ) * ‖x - y‖ := by
  rw [popReconLoss_apply]
  rcases eq_or_lt_of_le (zero_le : 0 ≤ K_θ) with hKθ0 | hKθpos
  · have hr_const : ∀ z, r z = r 0 := fun z ↦ by
      have hdist := hr.dist_le_mul z 0
      rw [← hKθ0, NNReal.coe_zero, zero_mul] at hdist
      exact dist_le_zero.mp hdist
    simp only [hr_const, integral_const, probReal_univ, one_smul, sub_self]
    rw [← hKθ0, NNReal.coe_zero, mul_zero, zero_mul]
  · have hKθr : (0 : ℝ) < (K_θ : ℝ) := NNReal.coe_pos.mpr hKθpos
    have hLip : LipschitzWith 1 (fun z ↦ (K_θ : ℝ)⁻¹ * ‖x - r z‖) :=
      lipschitzWith_inv_mul_norm_sub_decoder hr hKθpos x
    have hint_x : Integrable (fun z ↦ (K_θ : ℝ)⁻¹ * ‖x - r z‖) (diagGaussian (m x) (s x)) :=
      (integrable_norm_sub_decoder_diagGaussian_of_lipschitzWith hr x (m x) (s x)).const_mul _
    have hint_y : Integrable (fun z ↦ (K_θ : ℝ)⁻¹ * ‖x - r z‖) (diagGaussian (m y) (s y)) :=
      (integrable_norm_sub_decoder_diagGaussian_of_lipschitzWith hr x (m y) (s y)).const_mul _
    have hkr := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hLip hint_x hint_y
    have hw1 := wassersteinEDist_one_diagGaussian_le (hs x) (hs y) (hEnc x y)
    have hle_enn := hkr.trans hw1
    have hle_real :
        (∫ z, (K_θ : ℝ)⁻¹ * ‖x - r z‖ ∂(diagGaussian (m x) (s x))) -
          (∫ z, (K_θ : ℝ)⁻¹ * ‖x - r z‖ ∂(diagGaussian (m y) (s y))) ≤
          K_φ * ‖x - y‖ :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hKφ (norm_nonneg _))).mp hle_enn
    rw [integral_const_mul, integral_const_mul, ← mul_sub] at hle_real
    have hmul := mul_le_mul_of_nonneg_left hle_real hKθr.le
    rw [mul_inv_cancel_left₀ hKθr.ne'] at hmul
    linarith

/-- On a bounded domain `X`, shifting the diagonal Gaussian encoder from `x ∈ X` to `y ∈ X`
changes the expected reconstruction loss at `x` by at most `K_φ * K_θ * diam X`. -/
theorem popReconLoss_sub_integral_le_mul_diam
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)}
    {X : Set (EuclideanSpace ℝ (Fin D))} {K_θ : NNReal} {K_φ : ℝ}
    (hr : LipschitzWith K_θ r) (hs : ∀ x, ∀ j, 0 < s x j)
    (hEnc : ∀ x y, Real.sqrt (‖m x - m y‖ ^ 2 + ‖s x - s y‖ ^ 2) ≤ K_φ * ‖x - y‖)
    (hKφ : 0 ≤ K_φ) (hX : Bornology.IsBounded X)
    {x y : EuclideanSpace ℝ (Fin D)} (hx : x ∈ X) (hy : y ∈ X) :
    popReconLoss r m s x - ∫ z, ‖x - r z‖ ∂(diagGaussian (m y) (s y)) ≤
      K_φ * (K_θ : ℝ) * Metric.diam X := by
  have hxy : ‖x - y‖ ≤ Metric.diam X := by
    simpa only [dist_eq_norm] using Metric.dist_le_diam_of_mem hX hx hy
  exact (popReconLoss_sub_integral_le hr hs hEnc hKφ x y).trans
    (mul_le_mul_of_nonneg_left hxy (mul_nonneg hKφ K_θ.coe_nonneg))

private lemma continuous_m_and_s_of_encLip
    {m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)} {K_φ : ℝ}
    (hEnc : ∀ x y, Real.sqrt (‖m x - m y‖ ^ 2 + ‖s x - s y‖ ^ 2) ≤ K_φ * ‖x - y‖)
    (hKφ : 0 ≤ K_φ) :
    Continuous m ∧ Continuous s := by
  let Kφnn : ℝ≥0 := ⟨K_φ, hKφ⟩
  have hm : LipschitzWith Kφnn m := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    calc
      ‖m x - m y‖ = Real.sqrt (‖m x - m y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (‖m x - m y‖ ^ 2 + ‖s x - s y‖ ^ 2) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
      _ ≤ (Kφnn : ℝ) * ‖x - y‖ := hEnc x y
  have hs : LipschitzWith Kφnn s := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    calc
      ‖s x - s y‖ = Real.sqrt (‖s x - s y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (‖m x - m y‖ ^ 2 + ‖s x - s y‖ ^ 2) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
      _ ≤ (Kφnn : ℝ) * ‖x - y‖ := hEnc x y
  exact ⟨hm.continuous, hs.continuous⟩

private lemma continuous_popReconLoss
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)}
    {K_θ : NNReal} {K_φ : ℝ} (hr : LipschitzWith K_θ r) (hs : ∀ x, ∀ j, 0 < s x j)
    (hEnc : ∀ x y, Real.sqrt (‖m x - m y‖ ^ 2 + ‖s x - s y‖ ^ 2) ≤ K_φ * ‖x - y‖)
    (hKφ : 0 ≤ K_φ) :
    Continuous (popReconLoss r m s) := by
  have hLip_one_side : ∀ x y : EuclideanSpace ℝ (Fin D),
      popReconLoss r m s x - popReconLoss r m s y ≤ (1 + K_φ * (K_θ : ℝ)) * ‖x - y‖ := by
    intro x y
    have h1 := popReconLoss_sub_integral_le hr hs hEnc hKφ x y
    have hint_x := integrable_norm_sub_decoder_diagGaussian_of_lipschitzWith hr x (m y) (s y)
    have hint_y := integrable_norm_sub_decoder_diagGaussian_of_lipschitzWith hr y (m y) (s y)
    have h2 : (∫ z, ‖x - r z‖ ∂(diagGaussian (m y) (s y))) - popReconLoss r m s y ≤ ‖x - y‖ := by
      rw [popReconLoss_apply, ← integral_sub hint_x hint_y]
      calc
        ∫ z, (‖x - r z‖ - ‖y - r z‖) ∂(diagGaussian (m y) (s y))
            ≤ ∫ _z, ‖x - y‖ ∂(diagGaussian (m y) (s y)) := by
              refine integral_mono (hint_x.sub hint_y) (integrable_const _) fun z ↦ ?_
              have htri := abs_norm_sub_norm_le (x - r z) (y - r z)
              rw [sub_sub_sub_cancel_right] at htri
              exact (le_abs_self _).trans htri
        _ = ‖x - y‖ := by simp
    linarith
  let Knn : ℝ≥0 := ⟨1 + K_φ * (K_θ : ℝ), by positivity⟩
  have hLip : LipschitzWith Knn (popReconLoss r m s) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, dist_eq_norm, abs_le]
    refine ⟨?_, hLip_one_side x y⟩
    have hsym := hLip_one_side y x
    rw [norm_sub_rev] at hsym
    change -((1 + K_φ * (K_θ : ℝ)) * ‖x - y‖) ≤ popReconLoss r m s x - popReconLoss r m s y
    linarith
  exact hLip.continuous

end EncoderShift

/-! ### 3. Centered Empirical Reconstruction Gap, Hoeffding's Lemma, and Fubini -/

section ExponentialMoment

variable {D d : ℕ}

/-- Centered empirical reconstruction gap averaged over `N` certificate samples `S` and latent
draws `z`: `N⁻¹ * ∑ i, ((∫ x in M, ‖x - r (z i)‖ ∂μ) - ‖S i - r (z i)‖)`. -/
noncomputable def reconGap (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (μ : Measure (EuclideanSpace ℝ (Fin D))) (M : Set (EuclideanSpace ℝ (Fin D)))
    {N : ℕ} (S : Fin N → EuclideanSpace ℝ (Fin D))
    (z : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((N : ℝ)⁻¹) * ∑ i : Fin N, ((∫ x in M, ‖x - r (z i)‖ ∂μ) - ‖S i - r (z i)‖)

/-- Definitional unfolding of `reconGap`. -/
theorem reconGap_def (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (μ : Measure (EuclideanSpace ℝ (Fin D))) (M : Set (EuclideanSpace ℝ (Fin D)))
    {N : ℕ} (S : Fin N → EuclideanSpace ℝ (Fin D))
    (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    reconGap r μ M S z =
      ((N : ℝ)⁻¹) * ∑ i : Fin N, ((∫ x in M, ‖x - r (z i)‖ ∂μ) - ‖S i - r (z i)‖) :=
  (rfl)

private lemma ae_mem_of_compl_zero {α : Type*} [MeasurableSpace α] {μ : Measure α} {M : Set α}
    (hμM : μ Mᶜ = 0) :
    ∀ᵐ x ∂μ, x ∈ M :=
  mem_ae_iff.mpr hμM

private lemma restrict_eq_self_of_compl_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {M : Set α} (hμM : μ Mᶜ = 0) :
    μ.restrict M = μ :=
  Measure.restrict_eq_self_of_ae_mem (ae_mem_of_compl_zero hμM)

private lemma integrable_norm_sub_point {μ : Measure (EuclideanSpace ℝ (Fin D))}
    [IsProbabilityMeasure μ] {M X : Set (EuclideanSpace ℝ (Fin D))}
    (hμM : μ Mᶜ = 0) (hMX : M ⊆ X) (hX : Bornology.IsBounded X)
    {y : EuclideanSpace ℝ (Fin D)} (hy : y ∈ X) :
    Integrable (fun x : EuclideanSpace ℝ (Fin D) ↦ ‖x - y‖) μ := by
  refine Integrable.of_bound (continuous_id.sub continuous_const).norm.aestronglyMeasurable
    (Metric.diam X) ?_
  filter_upwards [ae_mem_of_compl_zero hμM] with x hx
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  simpa only [dist_eq_norm] using Metric.dist_le_diam_of_mem hX (hMX hx) hy

private lemma integral_norm_sub_point_le_diam {μ : Measure (EuclideanSpace ℝ (Fin D))}
    [IsProbabilityMeasure μ] {M X : Set (EuclideanSpace ℝ (Fin D))}
    (hμM : μ Mᶜ = 0) (hMX : M ⊆ X) (hX : Bornology.IsBounded X)
    {y : EuclideanSpace ℝ (Fin D)} (hy : y ∈ X) :
    ∫ x in M, ‖x - y‖ ∂μ ≤ Metric.diam X := by
  rw [restrict_eq_self_of_compl_zero hμM]
  calc
    ∫ x, ‖x - y‖ ∂μ ≤ ∫ _x, Metric.diam X ∂μ := by
      refine integral_mono_ae (integrable_norm_sub_point hμM hMX hX hy) (integrable_const _) ?_
      filter_upwards [ae_mem_of_compl_zero hμM] with x hx
      simpa only [dist_eq_norm] using Metric.dist_le_diam_of_mem hX (hMX hx) hy
    _ = Metric.diam X := by simp

private lemma continuous_integral_norm_sub_decoder
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {μ : Measure (EuclideanSpace ℝ (Fin D))} [IsProbabilityMeasure μ]
    {M X : Set (EuclideanSpace ℝ (Fin D))}
    (hμM : μ Mᶜ = 0) (hMX : M ⊆ X) (hX : Bornology.IsBounded X)
    (hr : Continuous r) (hrX : ∀ z, r z ∈ X) :
    Continuous fun z : EuclideanSpace ℝ (Fin d) ↦ ∫ x in M, ‖x - r z‖ ∂μ := by
  rw [restrict_eq_self_of_compl_zero hμM]
  have h1 : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin d),
      dist (∫ x, ‖x - r z₁‖ ∂μ) (∫ x, ‖x - r z₂‖ ∂μ) ≤ dist (r z₁) (r z₂) := by
    intro z₁ z₂
    have hi₁ := integrable_norm_sub_point hμM hMX hX (hrX z₁)
    have hi₂ := integrable_norm_sub_point hμM hMX hX (hrX z₂)
    rw [Real.dist_eq, ← integral_sub hi₁ hi₂, ← Real.norm_eq_abs]
    calc
      ‖∫ x, (‖x - r z₁‖ - ‖x - r z₂‖) ∂μ‖
          ≤ ∫ x, ‖‖x - r z₁‖ - ‖x - r z₂‖‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _x, dist (r z₁) (r z₂) ∂μ := by
          refine integral_mono (hi₁.sub hi₂).norm (integrable_const _) fun x ↦ ?_
          rw [Real.norm_eq_abs, dist_eq_norm]
          calc
            |‖x - r z₁‖ - ‖x - r z₂‖| ≤ ‖(x - r z₁) - (x - r z₂)‖ := abs_norm_sub_norm_le _ _
            _ = ‖r z₁ - r z₂‖ := by rw [sub_sub_sub_cancel_left, norm_sub_rev]
      _ = dist (r z₁) (r z₂) := by simp
  refine Metric.continuous_iff.mpr fun z₀ ε hε ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hr z₀ ε hε
  exact ⟨δ, hδ, fun z hz ↦ (h1 z z₀).trans_lt (hball z hz)⟩

private lemma continuous_reconGap
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {μ : Measure (EuclideanSpace ℝ (Fin D))} [IsProbabilityMeasure μ]
    {M X : Set (EuclideanSpace ℝ (Fin D))}
    (hμM : μ Mᶜ = 0) (hMX : M ⊆ X) (hX : Bornology.IsBounded X)
    (hr : Continuous r) (hrX : ∀ z, r z ∈ X) (N : ℕ) :
    Continuous fun p : (Fin N → EuclideanSpace ℝ (Fin D)) × (Fin N → EuclideanSpace ℝ (Fin d)) ↦
      reconGap r μ M p.1 p.2 := by
  have hint_cont := continuous_integral_norm_sub_decoder hμM hMX hX hr hrX
  simp_rw [reconGap_def]
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
  have h1 : Continuous fun p :
      (Fin N → EuclideanSpace ℝ (Fin D)) × (Fin N → EuclideanSpace ℝ (Fin d)) ↦
      ∫ x in M, ‖x - r (p.2 i)‖ ∂μ :=
    hint_cont.comp ((continuous_apply i).comp continuous_snd)
  have h2 : Continuous fun p :
      (Fin N → EuclideanSpace ℝ (Fin D)) × (Fin N → EuclideanSpace ℝ (Fin d)) ↦
      ‖p.1 i - r (p.2 i)‖ :=
    (((continuous_apply i).comp continuous_fst).sub
      (hr.comp ((continuous_apply i).comp continuous_snd))).norm
  exact h1.sub h2

private lemma abs_reconGap_le_diam
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {μ : Measure (EuclideanSpace ℝ (Fin D))} [IsProbabilityMeasure μ]
    {M X : Set (EuclideanSpace ℝ (Fin D))}
    (hμM : μ Mᶜ = 0) (hMX : M ⊆ X) (hX : Bornology.IsBounded X) (hrX : ∀ z, r z ∈ X)
    {N : ℕ} {S : Fin N → EuclideanSpace ℝ (Fin D)} (hS : ∀ i, S i ∈ M)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    |reconGap r μ M S z| ≤ Metric.diam X := by
  rw [reconGap_def]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Metric.diam_nonneg]
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
    have hterm : ∀ i : Fin N,
        |(∫ x in M, ‖x - r (z i)‖ ∂μ) - ‖S i - r (z i)‖| ≤ Metric.diam X := fun i ↦ by
      have ha0 : 0 ≤ ∫ x in M, ‖x - r (z i)‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
      have ha1 : ∫ x in M, ‖x - r (z i)‖ ∂μ ≤ Metric.diam X :=
        integral_norm_sub_point_le_diam hμM hMX hX (hrX (z i))
      have hb0 : 0 ≤ ‖S i - r (z i)‖ := norm_nonneg _
      have hb1 : ‖S i - r (z i)‖ ≤ Metric.diam X := by
        simpa only [dist_eq_norm] using Metric.dist_le_diam_of_mem hX (hMX (hS i)) (hrX (z i))
      rw [abs_le]
      constructor <;> linarith
    calc
      (N : ℝ)⁻¹ * |∑ i : Fin N, ((∫ x in M, ‖x - r (z i)‖ ∂μ) - ‖S i - r (z i)‖)|
          ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, |(∫ x in M, ‖x - r (z i)‖ ∂μ) - ‖S i - r (z i)‖| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hNpos.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, Metric.diam X :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
              (inv_nonneg.mpr hNpos.le)
      _ = Metric.diam X := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            exact inv_mul_cancel_left₀ hNpos.ne' (Metric.diam X)

private lemma ae_pi_mem_of_compl_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {M : Set α} (hμM : μ Mᶜ = 0) (N : ℕ) :
    ∀ᵐ S ∂(Measure.pi fun _ : Fin N ↦ μ), ∀ i : Fin N, S i ∈ M := by
  rw [ae_all_iff]
  intro i
  have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ μ) i
  exact hmp.quasiMeasurePreserving.ae (ae_mem_of_compl_zero hμM)

private lemma integrable_uncurry_exp_reconGap
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {μ : Measure (EuclideanSpace ℝ (Fin D))} [IsProbabilityMeasure μ]
    {M X : Set (EuclideanSpace ℝ (Fin D))}
    (hμM : μ Mᶜ = 0) (hMX : M ⊆ X) (hX : Bornology.IsBounded X)
    (hr : Continuous r) (hrX : ∀ z, r z ∈ X) (lam : ℝ) (N : ℕ) :
    Integrable
      (fun p : (Fin N → EuclideanSpace ℝ (Fin D)) × (Fin N → EuclideanSpace ℝ (Fin d)) ↦
        Real.exp (lam * reconGap r μ M p.1 p.2))
      ((Measure.pi fun _ : Fin N ↦ μ).prod
        (Measure.pi fun _ : Fin N ↦ stdGaussianPrior d)) := by
  have hcont : Continuous fun p :
      (Fin N → EuclideanSpace ℝ (Fin D)) × (Fin N → EuclideanSpace ℝ (Fin d)) ↦
      Real.exp (lam * reconGap r μ M p.1 p.2) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_reconGap hμM hMX hX hr hrX N))
  refine Integrable.of_bound hcont.aestronglyMeasurable (Real.exp (|lam| * Metric.diam X)) ?_
  have hfst : ∀ᵐ p ∂((Measure.pi fun _ : Fin N ↦ μ).prod
      (Measure.pi fun _ : Fin N ↦ stdGaussianPrior d)), ∀ i : Fin N, p.1 i ∈ M :=
    Measure.quasiMeasurePreserving_fst.ae (ae_pi_mem_of_compl_zero hμM N)
  filter_upwards [hfst] with p hp
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.mpr ?_
  calc
    lam * reconGap r μ M p.1 p.2 ≤ |lam * reconGap r μ M p.1 p.2| := le_abs_self _
    _ = |lam| * |reconGap r μ M p.1 p.2| := abs_mul lam _
    _ ≤ |lam| * Metric.diam X :=
        mul_le_mul_of_nonneg_left (abs_reconGap_le_diam hμM hMX hX hrX hp p.2) (abs_nonneg lam)

private lemma mgf_reconGap_coord_le
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {μ : Measure (EuclideanSpace ℝ (Fin D))} [IsProbabilityMeasure μ]
    {M X : Set (EuclideanSpace ℝ (Fin D))}
    (hμM : μ Mᶜ = 0) (hMX : M ⊆ X) (hX : Bornology.IsBounded X) (hrX : ∀ z, r z ∈ X)
    (z₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ∫ x, Real.exp (t * ((∫ x' in M, ‖x' - r z₀‖ ∂μ) - ‖x - r z₀‖)) ∂μ ≤
      Real.exp (t ^ 2 * (Metric.diam X) ^ 2 / 8) := by
  set c : ℝ := ∫ x' in M, ‖x' - r z₀‖ ∂μ
  let Y : EuclideanSpace ℝ (Fin D) → ℝ := fun x ↦ c - ‖x - r z₀‖
  have hY_meas : AEMeasurable Y μ :=
    (continuous_const.sub (continuous_id.sub continuous_const).norm).aemeasurable
  have hY_mem : ∀ᵐ x ∂μ, Y x ∈ Set.Icc (c - Metric.diam X) c := by
    filter_upwards [ae_mem_of_compl_zero hμM] with x hx
    have h0 : 0 ≤ ‖x - r z₀‖ := norm_nonneg _
    have h1 : ‖x - r z₀‖ ≤ Metric.diam X := by
      simpa only [dist_eq_norm] using Metric.dist_le_diam_of_mem hX (hMX hx) (hrX z₀)
    exact ⟨by dsimp only [Y]; linarith, by dsimp only [Y]; linarith⟩
  have hY_mean : ∫ x, Y x ∂μ = 0 := by
    have hint := integrable_norm_sub_point hμM hMX hX (hrX z₀)
    dsimp only [Y]
    rw [integral_sub (integrable_const c) hint, integral_const, probReal_univ, one_smul]
    simp only [c, restrict_eq_self_of_compl_zero hμM, sub_self]
  have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    hY_meas hY_mem hY_mean
  have hmgf := hsg.mgf_le t
  have hparam :
      (((‖c - (c - Metric.diam X)‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / 2 =
        t ^ 2 * (Metric.diam X) ^ 2 / 8 := by
    have hsub : c - (c - Metric.diam X) = Metric.diam X := by ring
    rw [hsub]
    push_cast
    rw [Real.norm_of_nonneg Metric.diam_nonneg]
    ring
  simpa only [ProbabilityTheory.mgf, Y, hparam] using hmgf

/-- For every fixed latent tuple `z`, Hoeffding's lemma on the independent certificate draws
`S ~ μ^{\otimes N}` bounds the exponential moment of `lam * reconGap r μ M S z` by
`exp (lam^2 * (diam X)^2 / (8 * N))`. -/
theorem integral_exp_reconGap_le
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {μ : Measure (EuclideanSpace ℝ (Fin D))} [IsProbabilityMeasure μ]
    {M X : Set (EuclideanSpace ℝ (Fin D))}
    (hμM : μ Mᶜ = 0) (hMX : M ⊆ X) (hX : Bornology.IsBounded X) (hrX : ∀ z, r z ∈ X)
    {N : ℕ} (hN : 0 < N) (lam : ℝ) (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∫ S, Real.exp (lam * reconGap r μ M S z) ∂(Measure.pi fun _ : Fin N ↦ μ) ≤
      Real.exp (lam ^ 2 * (Metric.diam X) ^ 2 / (8 * (N : ℝ))) := by
  let g : Fin N → EuclideanSpace ℝ (Fin D) → ℝ := fun i x ↦
    Real.exp ((lam / (N : ℝ)) * ((∫ x' in M, ‖x' - r (z i)‖ ∂μ) - ‖x - r (z i)‖))
  have hfun : (fun S : Fin N → EuclideanSpace ℝ (Fin D) ↦ Real.exp (lam * reconGap r μ M S z)) =
      fun S ↦ ∏ i : Fin N, g i (S i) := by
    funext S
    dsimp only [g]
    rw [reconGap_def, ← Real.exp_sum, ← mul_assoc, Finset.mul_sum]
    simp_rw [div_eq_mul_inv]
  rw [hfun,
    MeasureTheory.integral_fintype_prod_eq_prod
      (E := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin D)) g]
  have hprod_le :
      ∏ i : Fin N, ∫ x, g i x ∂μ ≤
        ∏ _i : Fin N, Real.exp ((lam / (N : ℝ)) ^ 2 * (Metric.diam X) ^ 2 / 8) := by
    refine Finset.prod_le_prod₀ (fun i _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      fun i _ ↦ ?_
    exact mgf_reconGap_coord_le hμM hMX hX hrX (z i) (lam / (N : ℝ))
  refine hprod_le.trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  congr 1
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp

/-- Averaging the exponential moment over the product prior `z ~ N(0, I_d)^{\otimes N}` and
exchanging integrals via Fubini's theorem bounds the joint exponential moment of `lam * reconGap`
by `exp (lam^2 * (diam X)^2 / (8 * N))`. -/
theorem integral_integral_exp_reconGap_le
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {μ : Measure (EuclideanSpace ℝ (Fin D))} [IsProbabilityMeasure μ]
    {M X : Set (EuclideanSpace ℝ (Fin D))}
    (hμM : μ Mᶜ = 0) (hMX : M ⊆ X) (hX : Bornology.IsBounded X)
    (hr : Continuous r) (hrX : ∀ z, r z ∈ X)
    {N : ℕ} (hN : 0 < N) (lam : ℝ) :
    ∫ S, (∫ z, Real.exp (lam * reconGap r μ M S z)
        ∂(Measure.pi fun _ : Fin N ↦ stdGaussianPrior d))
      ∂(Measure.pi fun _ : Fin N ↦ μ) ≤
      Real.exp (lam ^ 2 * (Metric.diam X) ^ 2 / (8 * (N : ℝ))) := by
  have hint := integrable_uncurry_exp_reconGap hμM hMX hX hr hrX lam N
  rw [MeasureTheory.integral_integral_swap hint]
  calc
    ∫ z, (∫ S, Real.exp (lam * reconGap r μ M S z) ∂(Measure.pi fun _ : Fin N ↦ μ))
        ∂(Measure.pi fun _ : Fin N ↦ stdGaussianPrior d)
        ≤ ∫ _z, Real.exp (lam ^ 2 * (Metric.diam X) ^ 2 / (8 * (N : ℝ)))
          ∂(Measure.pi fun _ : Fin N ↦ stdGaussianPrior d) :=
          integral_mono hint.integral_prod_right (integrable_const _) fun z ↦
            integral_exp_reconGap_le hμM hMX hX hrX hN lam z
    _ = Real.exp (lam ^ 2 * (Metric.diam X) ^ 2 / (8 * (N : ℝ))) := by simp

end ExponentialMoment

/-! ### 4. Markov's Inequality, Donsker–Varadhan, Mbacke Theorem 4.3, and Lemma 1 -/

section PacBayesMain

variable {D d : ℕ}

/-- The high-probability certificate sample event on which all draws lie in `M` and the prior
exponential moment of `lam * reconGap` obeys Markov's bound at confidence level `η`. -/
def expMomentGoodEvent (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (μ : Measure (EuclideanSpace ℝ (Fin D))) (M X : Set (EuclideanSpace ℝ (Fin D)))
    (lam η : ℝ) (N : ℕ) :
    Set (Fin N → EuclideanSpace ℝ (Fin D)) :=
  {X_sample |
    (∀ i, X_sample i ∈ M) ∧
    ∫ z, Real.exp (lam * reconGap r μ M X_sample z)
        ∂(Measure.pi fun _ : Fin N ↦ stdGaussianPrior d) ≤
      η⁻¹ * Real.exp (lam ^ 2 * (Metric.diam X) ^ 2 / (8 * (N : ℝ)))}

/-- Definitional unfolding of `expMomentGoodEvent`. -/
theorem expMomentGoodEvent_def (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (μ : Measure (EuclideanSpace ℝ (Fin D))) (M X : Set (EuclideanSpace ℝ (Fin D)))
    (lam η : ℝ) (N : ℕ) :
    expMomentGoodEvent r μ M X lam η N =
      {X_sample |
        (∀ i, X_sample i ∈ M) ∧
        ∫ z, Real.exp (lam * reconGap r μ M X_sample z)
            ∂(Measure.pi fun _ : Fin N ↦ stdGaussianPrior d) ≤
          η⁻¹ * Real.exp (lam ^ 2 * (Metric.diam X) ^ 2 / (8 * (N : ℝ)))} :=
  (rfl)

/-- Membership characterization for `expMomentGoodEvent`. -/
@[simp]
theorem mem_expMomentGoodEvent_iff (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (μ : Measure (EuclideanSpace ℝ (Fin D))) (M X : Set (EuclideanSpace ℝ (Fin D)))
    (lam η : ℝ) {N : ℕ} (X_sample : Fin N → EuclideanSpace ℝ (Fin D)) :
    X_sample ∈ expMomentGoodEvent r μ M X lam η N ↔
      (∀ i, X_sample i ∈ M) ∧
      ∫ z, Real.exp (lam * reconGap r μ M X_sample z)
          ∂(Measure.pi fun _ : Fin N ↦ stdGaussianPrior d) ≤
        η⁻¹ * Real.exp (lam ^ 2 * (Metric.diam X) ^ 2 / (8 * (N : ℝ))) :=
  Iff.rfl

/-- By Markov's inequality on the prior exponential moment, `expMomentGoodEvent` has probability at
least `1 - η` under the product measure `μ^{\otimes N}`. -/
theorem measure_expMomentGoodEvent_ge
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {μ : Measure (EuclideanSpace ℝ (Fin D))} [IsProbabilityMeasure μ]
    {M X : Set (EuclideanSpace ℝ (Fin D))}
    (hμM : μ Mᶜ = 0) (hMX : M ⊆ X) (hX : Bornology.IsBounded X)
    (hr : Continuous r) (hrX : ∀ z, r z ∈ X)
    {N : ℕ} (hN : 0 < N) (lam : ℝ) {η : ℝ} (hη : 0 < η) :
    ENNReal.ofReal (1 - η) ≤
      (Measure.pi fun _ : Fin N ↦ μ) (expMomentGoodEvent r μ M X lam η N) := by
  set μN : Measure (Fin N → EuclideanSpace ℝ (Fin D)) := Measure.pi fun _ : Fin N ↦ μ
  set pN : Measure (Fin N → EuclideanSpace ℝ (Fin d)) :=
    Measure.pi fun _ : Fin N ↦ stdGaussianPrior d
  set C : ℝ := Real.exp (lam ^ 2 * (Metric.diam X) ^ 2 / (8 * (N : ℝ)))
  set U : (Fin N → EuclideanSpace ℝ (Fin D)) → ℝ :=
    fun S ↦ ∫ z, Real.exp (lam * reconGap r μ M S z) ∂pN
  have hCpos : 0 < C := Real.exp_pos _
  have hintU : Integrable U μN :=
    (integrable_uncurry_exp_reconGap hμM hMX hX hr hrX lam N).integral_prod_left
  have hUnonneg : 0 ≤ᵐ[μN] U :=
    Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hEU : ∫ S, U S ∂μN ≤ C := integral_integral_exp_reconGap_le hμM hMX hX hr hrX hN lam
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hUnonneg hintU (η⁻¹ * C)
  have hbad_real : μN.real {S | η⁻¹ * C < U S} ≤ η := by
    have hsub : {S | η⁻¹ * C < U S} ⊆ {S | η⁻¹ * C ≤ U S} :=
      fun _ hS ↦ Set.mem_ofPred.mpr (le_of_lt (Set.mem_ofPred.mp hS))
    have hmono : μN.real {S | η⁻¹ * C < U S} ≤ μN.real {S | η⁻¹ * C ≤ U S} :=
      measureReal_mono hsub
    have hmul : (η⁻¹ * C) * μN.real {S | η⁻¹ * C < U S} ≤ C :=
      (mul_le_mul_of_nonneg_left hmono (by positivity)).trans (hmarkov.trans hEU)
    have hinv_le : η⁻¹ * μN.real {S | η⁻¹ * C < U S} ≤ 1 := by
      have h1 : C * (η⁻¹ * μN.real {S | η⁻¹ * C < U S}) ≤ C * 1 := by linarith
      exact le_of_mul_le_mul_left h1 hCpos
    have h2 := mul_le_mul_of_nonneg_left hinv_le hη.le
    rw [mul_inv_cancel_left₀ hη.ne', mul_one] at h2
    exact h2
  have hbad_enn : μN {S | η⁻¹ * C < U S} ≤ ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μN _)]
    exact ENNReal.ofReal_le_ofReal hbad_real
  have hnull_M : μN {S | ¬ ∀ i : Fin N, S i ∈ M} = 0 :=
    ae_iff.mp (ae_pi_mem_of_compl_zero hμM N)
  have hcompl_sub :
      (expMomentGoodEvent r μ M X lam η N)ᶜ ⊆
        {S | ¬ ∀ i : Fin N, S i ∈ M} ∪ {S | η⁻¹ * C < U S} := by
    intro S hS
    simp only [Set.mem_compl_iff, mem_expMomentGoodEvent_iff, not_and_or, not_le] at hS
    exact hS
  have hcompl_le : μN (expMomentGoodEvent r μ M X lam η N)ᶜ ≤ ENNReal.ofReal η := by
    calc
      μN (expMomentGoodEvent r μ M X lam η N)ᶜ
          ≤ μN ({S | ¬ ∀ i : Fin N, S i ∈ M} ∪ {S | η⁻¹ * C < U S}) := measure_mono hcompl_sub
      _ ≤ μN {S | ¬ ∀ i : Fin N, S i ∈ M} + μN {S | η⁻¹ * C < U S} := measure_union_le _ _
      _ = μN {S | η⁻¹ * C < U S} := by rw [hnull_M, zero_add]
      _ ≤ ENNReal.ofReal η := hbad_enn
  rcases le_or_gt η 1 with hη1 | hη1
  · have hsum : (1 : ℝ≥0∞) ≤ μN (expMomentGoodEvent r μ M X lam η N) + ENNReal.ofReal η := by
      calc
        (1 : ℝ≥0∞) = μN Set.univ := measure_univ.symm
        _ = μN (expMomentGoodEvent r μ M X lam η N ∪
              (expMomentGoodEvent r μ M X lam η N)ᶜ) := by rw [Set.union_compl_self]
        _ ≤ μN (expMomentGoodEvent r μ M X lam η N) +
              μN (expMomentGoodEvent r μ M X lam η N)ᶜ := measure_union_le _ _
        _ ≤ μN (expMomentGoodEvent r μ M X lam η N) + ENNReal.ofReal η :=
              add_le_add le_rfl hcompl_le
    have hsplit : ENNReal.ofReal (1 - η) + ENNReal.ofReal η = 1 := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hη1) hη.le, sub_add_cancel, ENNReal.ofReal_one]
    rw [← hsplit] at hsum
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hsum
  · rw [ENNReal.ofReal_eq_zero.mpr (by linarith)]
    exact zero_le

private lemma integrable_popReconLoss_on_support
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)}
    {μ : Measure (EuclideanSpace ℝ (Fin D))} [IsProbabilityMeasure μ]
    {M X : Set (EuclideanSpace ℝ (Fin D))} {K_θ : NNReal} {K_φ : ℝ}
    (hμM : μ Mᶜ = 0) (hMX : M ⊆ X) (hX : Bornology.IsBounded X)
    (hr : LipschitzWith K_θ r) (hrX : ∀ z, r z ∈ X) (hs : ∀ x, ∀ j, 0 < s x j)
    (hEnc : ∀ x y, Real.sqrt (‖m x - m y‖ ^ 2 + ‖s x - s y‖ ^ 2) ≤ K_φ * ‖x - y‖)
    (hKφ : 0 ≤ K_φ) :
    Integrable (popReconLoss r m s) μ := by
  refine Integrable.of_bound (continuous_popReconLoss hr hs hEnc hKφ).aestronglyMeasurable
    (Metric.diam X) ?_
  filter_upwards [ae_mem_of_compl_zero hμM] with x hx
  rw [Real.norm_of_nonneg (popReconLoss_nonneg r m s x)]
  exact popReconLoss_le_diam m s (hMX hx) hrX hX

private lemma integral_popReconLoss_le_diam
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)}
    {μ : Measure (EuclideanSpace ℝ (Fin D))} [IsProbabilityMeasure μ]
    {M X : Set (EuclideanSpace ℝ (Fin D))} {K_θ : NNReal} {K_φ : ℝ}
    (hμM : μ Mᶜ = 0) (hMX : M ⊆ X) (hX : Bornology.IsBounded X)
    (hr : LipschitzWith K_θ r) (hrX : ∀ z, r z ∈ X) (hs : ∀ x, ∀ j, 0 < s x j)
    (hEnc : ∀ x y, Real.sqrt (‖m x - m y‖ ^ 2 + ‖s x - s y‖ ^ 2) ≤ K_φ * ‖x - y‖)
    (hKφ : 0 ≤ K_φ) :
    ∫ x in M, popReconLoss r m s x ∂μ ≤ Metric.diam X := by
  rw [restrict_eq_self_of_compl_zero hμM]
  calc
    ∫ x, popReconLoss r m s x ∂μ ≤ ∫ _x, Metric.diam X ∂μ := by
      refine integral_mono_ae
        (integrable_popReconLoss_on_support hμM hMX hX hr hrX hs hEnc hKφ)
        (integrable_const _) ?_
      filter_upwards [ae_mem_of_compl_zero hμM] with x hx
      exact popReconLoss_le_diam m s (hMX hx) hrX hX
    _ = Metric.diam X := by simp

private lemma integral_reconGap_ge_pop_sub_emp
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)}
    {μ : Measure (EuclideanSpace ℝ (Fin D))} [IsProbabilityMeasure μ]
    {M X : Set (EuclideanSpace ℝ (Fin D))} {K_θ : NNReal} {K_φ : ℝ} {N : ℕ}
    (hμM : μ Mᶜ = 0) (hMX : M ⊆ X) (hX : Bornology.IsBounded X)
    (hr : LipschitzWith K_θ r) (hrX : ∀ z, r z ∈ X) (hs : ∀ x, ∀ j, 0 < s x j)
    (hEnc : ∀ x y, Real.sqrt (‖m x - m y‖ ^ 2 + ‖s x - s y‖ ^ 2) ≤ K_φ * ‖x - y‖)
    (hKφ : 0 ≤ K_φ) (hN : 0 < N)
    {X_sample : Fin N → EuclideanSpace ℝ (Fin D)} (hS : ∀ i, X_sample i ∈ M) :
    (∫ x in M, popReconLoss r m s x ∂μ) - K_φ * (K_θ : ℝ) * Metric.diam X -
        empReconLoss r m s X_sample ≤
      ∫ z, reconGap r μ M X_sample z
        ∂(Measure.pi fun i : Fin N ↦ diagGaussian (m (X_sample i)) (s (X_sample i))) := by
  set q : Fin N → Measure (EuclideanSpace ℝ (Fin d)) :=
    fun i ↦ diagGaussian (m (X_sample i)) (s (X_sample i))
  have hpop_int := integrable_popReconLoss_on_support hμM hMX hX hr hrX hs hEnc hKφ
  have hcoord : ∀ i : Fin N,
      (∫ x in M, popReconLoss r m s x ∂μ) - K_φ * (K_θ : ℝ) * Metric.diam X -
          popReconLoss r m s (X_sample i) ≤
        ∫ z₀, ((∫ x in M, ‖x - r z₀‖ ∂μ) - ‖X_sample i - r z₀‖) ∂(q i) := by
    intro i
    have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin d) ↦
        ‖p.1 - r p.2‖) (μ.prod (q i)) := by
      refine Integrable.of_bound
        (continuous_fst.sub (hr.continuous.comp continuous_snd)).norm.aestronglyMeasurable
        (Metric.diam X) ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_mem_of_compl_zero hμM)] with p hp
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      simpa only [dist_eq_norm] using Metric.dist_le_diam_of_mem hX (hMX hp) (hrX p.2)
    have hshift :
        (∫ x in M, popReconLoss r m s x ∂μ) - K_φ * (K_θ : ℝ) * Metric.diam X ≤
          ∫ x, (∫ z₀, ‖x - r z₀‖ ∂(q i)) ∂μ := by
      rw [restrict_eq_self_of_compl_zero hμM]
      calc
        (∫ x, popReconLoss r m s x ∂μ) - K_φ * (K_θ : ℝ) * Metric.diam X
            = ∫ x, (popReconLoss r m s x - K_φ * (K_θ : ℝ) * Metric.diam X) ∂μ := by
              rw [integral_sub hpop_int (integrable_const _), integral_const,
                probReal_univ, one_smul]
        _ ≤ ∫ x, (∫ z₀, ‖x - r z₀‖ ∂(q i)) ∂μ := by
              refine integral_mono_ae (hpop_int.sub (integrable_const _))
                hprod_int.integral_prod_left ?_
              filter_upwards [ae_mem_of_compl_zero hμM] with x hx
              have hle := popReconLoss_sub_integral_le_mul_diam hr hs hEnc hKφ hX
                (hMX hx) (hMX (hS i))
              linarith
    have hfub : ∫ x, (∫ z₀, ‖x - r z₀‖ ∂(q i)) ∂μ =
        ∫ z₀, (∫ x in M, ‖x - r z₀‖ ∂μ) ∂(q i) := by
      rw [MeasureTheory.integral_integral_swap hprod_int, restrict_eq_self_of_compl_zero hμM]
    have hfirst_int : Integrable (fun z₀ ↦ ∫ x in M, ‖x - r z₀‖ ∂μ) (q i) := by
      rw [restrict_eq_self_of_compl_zero hμM]
      exact hprod_int.integral_prod_right
    have hsec_int : Integrable (fun z₀ ↦ ‖X_sample i - r z₀‖) (q i) :=
      integrable_norm_sub_decoder_diagGaussian_of_lipschitzWith hr (X_sample i)
        (m (X_sample i)) (s (X_sample i))
    rw [integral_sub hfirst_int hsec_int, ← hfub]
    have hqi : ∫ z₀, ‖X_sample i - r z₀‖ ∂(q i) = popReconLoss r m s (X_sample i) :=
      (popReconLoss_apply r m s (X_sample i)).symm
    rw [hqi]
    linarith
  have hterm_int_coord : ∀ i : Fin N,
      Integrable (fun z₀ ↦ (∫ x in M, ‖x - r z₀‖ ∂μ) - ‖X_sample i - r z₀‖) (q i) := fun i ↦ by
    have h1 : Integrable (fun z₀ ↦ ∫ x in M, ‖x - r z₀‖ ∂μ) (q i) := by
      refine Integrable.of_bound
        (continuous_integral_norm_sub_decoder hμM hMX hX hr.continuous hrX).aestronglyMeasurable
        (Metric.diam X) (.of_forall fun z₀ ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact integral_norm_sub_point_le_diam hμM hMX hX (hrX z₀)
    have h2 : Integrable (fun z₀ ↦ ‖X_sample i - r z₀‖) (q i) :=
      integrable_norm_sub_decoder_diagGaussian_of_lipschitzWith hr (X_sample i)
        (m (X_sample i)) (s (X_sample i))
    exact h1.sub h2
  have hQS_eq :
      ∫ z, reconGap r μ M X_sample z ∂(Measure.pi q) =
        (N : ℝ)⁻¹ * ∑ i : Fin N,
          ∫ z₀, ((∫ x in M, ‖x - r z₀‖ ∂μ) - ‖X_sample i - r z₀‖) ∂(q i) := by
    simp_rw [reconGap_def]
    rw [integral_const_mul,
      integral_finsetSum Finset.univ fun i _ ↦
        MeasureTheory.integrable_comp_eval
          (X := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) (μ := q) (i := i) (hterm_int_coord i)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact MeasureTheory.integral_comp_eval
      (X := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) (μ := q) (i := i)
      (hterm_int_coord i).aestronglyMeasurable
  rw [hQS_eq, empReconLoss_def]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum_le :
      (N : ℝ) * ((∫ x in M, popReconLoss r m s x ∂μ) - K_φ * (K_θ : ℝ) * Metric.diam X) -
          ∑ i : Fin N, popReconLoss r m s (X_sample i) ≤
        ∑ i : Fin N, ∫ z₀, ((∫ x in M, ‖x - r z₀‖ ∂μ) - ‖X_sample i - r z₀‖) ∂(q i) := by
    have hrew :
        (N : ℝ) * ((∫ x in M, popReconLoss r m s x ∂μ) - K_φ * (K_θ : ℝ) * Metric.diam X) -
            ∑ i : Fin N, popReconLoss r m s (X_sample i) =
          ∑ i : Fin N,
            ((∫ x in M, popReconLoss r m s x ∂μ) - K_φ * (K_θ : ℝ) * Metric.diam X -
              popReconLoss r m s (X_sample i)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hrew]
    exact Finset.sum_le_sum fun i _ ↦ hcoord i
  have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hNpos.le)
  rw [mul_sub, inv_mul_cancel_left₀ hNpos.ne'] at hmul
  exact hmul

private lemma donskerVaradhan_pi_fin {α : Type*} [MeasurableSpace α] {N : ℕ}
    (p q : Fin N → Measure α) [∀ i, IsProbabilityMeasure (p i)] [∀ i, IsProbabilityMeasure (q i)]
    (hkl : ∀ i, InformationTheory.klDiv (p i) (q i) ≠ ⊤)
    {f : (Fin N → α) → ℝ} (hf : Integrable f (Measure.pi p))
    (hef : Integrable (fun z ↦ Real.exp (f z)) (Measure.pi q)) :
    (∫ z, f z ∂(Measure.pi p)) - Real.log (∫ z, Real.exp (f z) ∂(Measure.pi q)) ≤
      ∑ i : Fin N, (InformationTheory.klDiv (p i) (q i)).toReal := by
  have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hf hef
  have hkl_eq := klDiv_pi_fin p q
  have hkl_ne_top : InformationTheory.klDiv (Measure.pi p) (Measure.pi q) ≠ ⊤ := by
    rw [hkl_eq]
    exact ENNReal.sum_ne_top.mpr fun i _ ↦ hkl i
  have hkl_toReal :
      (InformationTheory.klDiv (Measure.pi p) (Measure.pi q)).toReal =
        ∑ i : Fin N, (InformationTheory.klDiv (p i) (q i)).toReal := by
    rw [hkl_eq, ENNReal.toReal_sum fun i _ ↦ hkl i]
  rw [← hkl_toReal]
  exact (ENNReal.ofReal_le_iff_le_toReal hkl_ne_top).mp hdv

private lemma pacBayes_combine_real {lam P E K_φ K_θ D_X K L L₁ L₂ R : ℝ} (hlam : 0 < lam)
    (h1 : P - K_φ * K_θ * D_X - E ≤ R) (h2 : lam * R - L ≤ K) (hlog : L ≤ L₁ + L₂) :
    P ≤ E + lam⁻¹ * (K + lam * K_φ * K_θ * D_X + L₁ + L₂) := by
  have h3 : lam * (P - K_φ * K_θ * D_X - E) ≤ K + L :=
    (mul_le_mul_of_nonneg_left h1 hlam.le).trans (sub_le_iff_le_add.mp h2)
  have h4 : lam * P ≤ lam * E + (K + lam * K_φ * K_θ * D_X + L₁ + L₂) := by linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr hlam.le)
  rw [inv_mul_cancel_left₀ hlam.ne', mul_add, inv_mul_cancel_left₀ hlam.ne'] at h5
  exact h5

private lemma continuous_reconGap_right
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {μ : Measure (EuclideanSpace ℝ (Fin D))} [IsProbabilityMeasure μ]
    {M X : Set (EuclideanSpace ℝ (Fin D))}
    (hμM : μ Mᶜ = 0) (hMX : M ⊆ X) (hX : Bornology.IsBounded X)
    (hr : Continuous r) (hrX : ∀ z, r z ∈ X)
    {N : ℕ} (X_sample : Fin N → EuclideanSpace ℝ (Fin D)) :
    Continuous fun z : Fin N → EuclideanSpace ℝ (Fin d) ↦ reconGap r μ M X_sample z := by
  have hint_cont := continuous_integral_norm_sub_decoder hμM hMX hX hr hrX
  simp_rw [reconGap_def]
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
  have h1 : Continuous fun z : Fin N → EuclideanSpace ℝ (Fin d) ↦
      ∫ x in M, ‖x - r (z i)‖ ∂μ :=
    hint_cont.comp (continuous_apply i)
  have h2 : Continuous fun z : Fin N → EuclideanSpace ℝ (Fin d) ↦
      ‖X_sample i - r (z i)‖ :=
    (continuous_const.sub (hr.comp (continuous_apply i))).norm
  exact h1.sub h2

private lemma integrable_mul_reconGap_pi
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {μ : Measure (EuclideanSpace ℝ (Fin D))} [IsProbabilityMeasure μ]
    {M X : Set (EuclideanSpace ℝ (Fin D))} {lam : ℝ} {N : ℕ}
    (hμM : μ Mᶜ = 0) (hMX : M ⊆ X) (hX : Bornology.IsBounded X)
    (hr : Continuous r) (hrX : ∀ z, r z ∈ X) (hlam : 0 < lam)
    {X_sample : Fin N → EuclideanSpace ℝ (Fin D)} (hS : ∀ i, X_sample i ∈ M)
    (q : Fin N → Measure (EuclideanSpace ℝ (Fin d))) [∀ i, IsProbabilityMeasure (q i)] :
    Integrable (fun z ↦ lam * reconGap r μ M X_sample z) (Measure.pi q) := by
  have hcont_z := continuous_reconGap_right hμM hMX hX hr hrX X_sample
  refine Integrable.of_bound (continuous_const.mul hcont_z).aestronglyMeasurable
    (lam * Metric.diam X) (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hlam]
  exact mul_le_mul_of_nonneg_left (abs_reconGap_le_diam hμM hMX hX hrX hS z) hlam.le

private lemma integrable_exp_mul_reconGap_pi
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {μ : Measure (EuclideanSpace ℝ (Fin D))} [IsProbabilityMeasure μ]
    {M X : Set (EuclideanSpace ℝ (Fin D))} {lam : ℝ} {N : ℕ}
    (hμM : μ Mᶜ = 0) (hMX : M ⊆ X) (hX : Bornology.IsBounded X)
    (hr : Continuous r) (hrX : ∀ z, r z ∈ X) (hlam : 0 < lam)
    {X_sample : Fin N → EuclideanSpace ℝ (Fin D)} (hS : ∀ i, X_sample i ∈ M)
    (p : Fin N → Measure (EuclideanSpace ℝ (Fin d))) [∀ i, IsProbabilityMeasure (p i)] :
    Integrable (fun z ↦ Real.exp (lam * reconGap r μ M X_sample z)) (Measure.pi p) := by
  have hcont_z := continuous_reconGap_right hμM hMX hX hr hrX X_sample
  refine Integrable.of_bound
    (Real.continuous_exp.comp (continuous_const.mul hcont_z)).aestronglyMeasurable
    (Real.exp (lam * Metric.diam X)) (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (abs_reconGap_le_diam hμM hMX hX hrX hS z)) hlam.le)

/-- On `expMomentGoodEvent`, Donsker–Varadhan duality, KL tensorization, and the encoder-shift
bound yield the Mbacke–Clerc–Germain PAC–Bayes bound `∫ x in M, h(x) ∂μ ≤ ε_N^{PB}`. -/
theorem integral_popReconLoss_le_pacBayesBound_of_mem_expMomentGoodEvent
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)}
    {μ : Measure (EuclideanSpace ℝ (Fin D))} [IsProbabilityMeasure μ]
    {M X : Set (EuclideanSpace ℝ (Fin D))} {K_θ : NNReal} {K_φ lam η : ℝ} {N : ℕ}
    (hμM : μ Mᶜ = 0) (hMX : M ⊆ X) (hX : Bornology.IsBounded X)
    (hr : LipschitzWith K_θ r) (hrX : ∀ z, r z ∈ X) (hs : ∀ x, ∀ j, 0 < s x j)
    (hEnc : ∀ x y, Real.sqrt (‖m x - m y‖ ^ 2 + ‖s x - s y‖ ^ 2) ≤ K_φ * ‖x - y‖)
    (hKφ : 0 ≤ K_φ) (hN : 0 < N) (hlam : 0 < lam) (hη : 0 < η)
    {X_sample : Fin N → EuclideanSpace ℝ (Fin D)}
    (hgood : X_sample ∈ expMomentGoodEvent r μ M X lam η N) :
    ∫ x in M, popReconLoss r m s x ∂μ ≤
      pacBayesBound r m s (Metric.diam X) K_φ (K_θ : ℝ) lam η X_sample := by
  obtain ⟨hS, hmom⟩ := (mem_expMomentGoodEvent_iff r μ M X lam η X_sample).mp hgood
  let q : Fin N → Measure (EuclideanSpace ℝ (Fin d)) :=
    fun i ↦ diagGaussian (m (X_sample i)) (s (X_sample i))
  let p : Fin N → Measure (EuclideanSpace ℝ (Fin d)) := fun _ ↦ stdGaussianPrior d
  have hf_int : Integrable (fun z ↦ lam * reconGap r μ M X_sample z) (Measure.pi q) :=
    integrable_mul_reconGap_pi hμM hMX hX hr.continuous hrX hlam hS q
  have hef_int : Integrable (fun z ↦ Real.exp (lam * reconGap r μ M X_sample z)) (Measure.pi p) :=
    integrable_exp_mul_reconGap_pi hμM hMX hX hr.continuous hrX hlam hS p
  have hdv_real := donskerVaradhan_pi_fin q p
    (fun i ↦ klDiv_diagGaussian_stdGaussianPrior_ne_top (m (X_sample i)) (hs (X_sample i)))
    hf_int hef_int
  rw [integral_const_mul] at hdv_real
  have hlog_le :
      Real.log (∫ z, Real.exp (lam * reconGap r μ M X_sample z) ∂(Measure.pi p)) ≤
        Real.log η⁻¹ + lam ^ 2 * (Metric.diam X) ^ 2 / (8 * (N : ℝ)) := by
    have hpos : 0 < ∫ z, Real.exp (lam * reconGap r μ M X_sample z) ∂(Measure.pi p) :=
      integral_exp_pos hef_int
    calc
      Real.log (∫ z, Real.exp (lam * reconGap r μ M X_sample z) ∂(Measure.pi p))
          ≤ Real.log (η⁻¹ * Real.exp (lam ^ 2 * (Metric.diam X) ^ 2 / (8 * (N : ℝ)))) :=
            Real.log_le_log hpos hmom
      _ = Real.log η⁻¹ + Real.log (Real.exp (lam ^ 2 * (Metric.diam X) ^ 2 / (8 * (N : ℝ)))) :=
            Real.log_mul (inv_ne_zero hη.ne') (Real.exp_pos _).ne'
      _ = Real.log η⁻¹ + lam ^ 2 * (Metric.diam X) ^ 2 / (8 * (N : ℝ)) := by rw [Real.log_exp]
  have hgap := integral_reconGap_ge_pop_sub_emp hμM hMX hX hr hrX hs hEnc hKφ hN hS
  rw [pacBayesBound_def]
  exact pacBayes_combine_real hlam hgap hdv_real hlog_le

/-- The certificate event `{X_sample | ∫ x in M, popReconLoss r m s x ∂μ ≤ ε̄_N^{PB}(X_sample)}`
appearing in Lemma 1 (`lem:pac-bayes-population-certificate`). -/
def pacBayesCertEvent (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin D))) (M : Set (EuclideanSpace ℝ (Fin D)))
    (D_X K_φ K_θ lam η : ℝ) (N : ℕ) :
    Set (Fin N → EuclideanSpace ℝ (Fin D)) :=
  {X_sample |
    ∫ x in M, popReconLoss r m s x ∂μ ≤
      truncPacBayesBound r m s D_X K_φ K_θ lam η X_sample}

/-- Definitional unfolding of `pacBayesCertEvent`. -/
theorem pacBayesCertEvent_def (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin D))) (M : Set (EuclideanSpace ℝ (Fin D)))
    (D_X K_φ K_θ lam η : ℝ) (N : ℕ) :
    pacBayesCertEvent r m s μ M D_X K_φ K_θ lam η N =
      {X_sample |
        ∫ x in M, popReconLoss r m s x ∂μ ≤
          truncPacBayesBound r m s D_X K_φ K_θ lam η X_sample} :=
  (rfl)

/-- Membership characterization for `pacBayesCertEvent`. -/
@[simp]
theorem mem_pacBayesCertEvent_iff (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin D))) (M : Set (EuclideanSpace ℝ (Fin D)))
    (D_X K_φ K_θ lam η : ℝ) {N : ℕ} (X_sample : Fin N → EuclideanSpace ℝ (Fin D)) :
    X_sample ∈ pacBayesCertEvent r m s μ M D_X K_φ K_θ lam η N ↔
      ∫ x in M, popReconLoss r m s x ∂μ ≤
        truncPacBayesBound r m s D_X K_φ K_θ lam η X_sample :=
  Iff.rfl

/-- Under Lipschitz decoder and Lipschitz diagonal Gaussian encoder with strictly positive
standard deviations, the PAC–Bayes certificate event `pacBayesCertEvent` is closed. -/
theorem isClosed_pacBayesCertEvent
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)}
    (μ : Measure (EuclideanSpace ℝ (Fin D))) (M : Set (EuclideanSpace ℝ (Fin D)))
    {K_θ_dec : NNReal} {K_φ_enc : ℝ} (D_X K_φ K_θ lam η : ℝ) (N : ℕ)
    (hr : LipschitzWith K_θ_dec r) (hs : ∀ x, ∀ j, 0 < s x j)
    (hEnc : ∀ x y, Real.sqrt (‖m x - m y‖ ^ 2 + ‖s x - s y‖ ^ 2) ≤ K_φ_enc * ‖x - y‖)
    (hKφ : 0 ≤ K_φ_enc) :
    IsClosed (pacBayesCertEvent r m s μ M D_X K_φ K_θ lam η N) := by
  obtain ⟨hm_cont, hs_cont⟩ := continuous_m_and_s_of_encLip hEnc hKφ
  have hpop_cont := continuous_popReconLoss hr hs hEnc hKφ
  have hkl_cont : Continuous fun x : EuclideanSpace ℝ (Fin D) ↦
      (InformationTheory.klDiv (diagGaussian (m x) (s x)) (stdGaussianPrior d)).toReal := by
    have heq : (fun x : EuclideanSpace ℝ (Fin D) ↦
        (InformationTheory.klDiv (diagGaussian (m x) (s x)) (stdGaussianPrior d)).toReal) =
        fun x ↦ (1 / 2 : ℝ) * ∑ j : Fin d,
          ((s x j) ^ 2 + (m x j) ^ 2 - 1 - Real.log ((s x j) ^ 2)) :=
      funext fun x ↦ toReal_klDiv_diagGaussian_stdGaussianPrior (m x) (hs x)
    rw [heq]
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦ ?_)
    have hsj : Continuous fun x ↦ s x j := (EuclideanSpace.proj j).continuous.comp hs_cont
    have hmj : Continuous fun x ↦ m x j := (EuclideanSpace.proj j).continuous.comp hm_cont
    have hsj_sq : Continuous fun x ↦ (s x j) ^ 2 := hsj.pow 2
    have hlog : Continuous fun x ↦ Real.log ((s x j) ^ 2) :=
      hsj_sq.log fun x ↦ pow_ne_zero 2 (hs x j).ne'
    exact ((hsj_sq.add (hmj.pow 2)).sub continuous_const).sub hlog
  have hemp_cont : Continuous fun X_sample : Fin N → EuclideanSpace ℝ (Fin D) ↦
      empReconLoss r m s X_sample := by
    simp_rw [empReconLoss_def]
    exact continuous_const.mul
      (continuous_finsetSum Finset.univ fun i _ ↦ hpop_cont.comp (continuous_apply i))
  have hpb_cont : Continuous fun X_sample : Fin N → EuclideanSpace ℝ (Fin D) ↦
      pacBayesBound r m s D_X K_φ K_θ lam η X_sample := by
    simp_rw [pacBayesBound_def]
    refine hemp_cont.add (continuous_const.mul ?_)
    have hsum_kl : Continuous fun X_sample : Fin N → EuclideanSpace ℝ (Fin D) ↦
        ∑ i : Fin N, (InformationTheory.klDiv
          (diagGaussian (m (X_sample i)) (s (X_sample i))) (stdGaussianPrior d)).toReal :=
      continuous_finsetSum Finset.univ fun i _ ↦ hkl_cont.comp (continuous_apply i)
    exact ((hsum_kl.add continuous_const).add continuous_const).add continuous_const
  have htrunc_cont : Continuous fun X_sample : Fin N → EuclideanSpace ℝ (Fin D) ↦
      truncPacBayesBound r m s D_X K_φ K_θ lam η X_sample := by
    simp_rw [truncPacBayesBound_def]
    exact continuous_const.min hpb_cont
  rw [pacBayesCertEvent_def]
  exact isClosed_le continuous_const htrunc_cont

/-- Under Lipschitz decoder and Lipschitz diagonal Gaussian encoder with strictly positive
standard deviations, the PAC–Bayes certificate event `pacBayesCertEvent` is measurable. -/
theorem measurableSet_pacBayesCertEvent
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)}
    (μ : Measure (EuclideanSpace ℝ (Fin D))) (M : Set (EuclideanSpace ℝ (Fin D)))
    {K_θ_dec : NNReal} {K_φ_enc : ℝ} (D_X K_φ K_θ lam η : ℝ) (N : ℕ)
    (hr : LipschitzWith K_θ_dec r) (hs : ∀ x, ∀ j, 0 < s x j)
    (hEnc : ∀ x y, Real.sqrt (‖m x - m y‖ ^ 2 + ‖s x - s y‖ ^ 2) ≤ K_φ_enc * ‖x - y‖)
    (hKφ : 0 ≤ K_φ_enc) :
    MeasurableSet (pacBayesCertEvent r m s μ M D_X K_φ K_θ lam η N) :=
  (isClosed_pacBayesCertEvent μ M D_X K_φ K_θ lam η N hr hs hEnc hKφ).measurableSet

/-- Specialized PAC–Bayes generalization bound (Mbacke–Clerc–Germain 2023, Theorem 4.3): with
probability at least `1 - η` over the independent certificate sample `X_sample ~ μ^{\otimes N}`,
the population reconstruction loss satisfies `∫ x in M, popReconLoss r m s x ∂μ ≤ ε_N^{PB}`. -/
theorem mbacke_pacBayes_population_bound
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)}
    {μ : Measure (EuclideanSpace ℝ (Fin D))} [IsProbabilityMeasure μ]
    {M X : Set (EuclideanSpace ℝ (Fin D))} {K_θ : NNReal} {K_φ lam η : ℝ} {N : ℕ}
    (hμM : μ Mᶜ = 0) (hMX : M ⊆ X) (hX : Bornology.IsBounded X)
    (hr : LipschitzWith K_θ r) (hrX : ∀ z, r z ∈ X)
    (hs : ∀ x, ∀ j, 0 < s x j)
    (hEnc : ∀ x y, Real.sqrt (‖m x - m y‖ ^ 2 + ‖s x - s y‖ ^ 2) ≤ K_φ * ‖x - y‖)
    (hKφ : 0 ≤ K_φ) (hN : 0 < N) (hlam : 0 < lam) (hη : 0 < η) :
    ENNReal.ofReal (1 - η) ≤
      (Measure.pi fun _ : Fin N ↦ μ)
        {X_sample |
          ∫ x in M, popReconLoss r m s x ∂μ ≤
            pacBayesBound r m s (Metric.diam X) K_φ (K_θ : ℝ) lam η X_sample} := by
  refine (measure_expMomentGoodEvent_ge hμM hMX hX hr.continuous hrX hN lam hη).trans
    (measure_mono fun X_sample hgood ↦ ?_)
  exact integral_popReconLoss_le_pacBayesBound_of_mem_expMomentGoodEvent
    hμM hMX hX hr hrX hs hEnc hKφ hN hlam hη hgood

/-- PAC–Bayes population reconstruction certificate: with probability at least `1 - η` over the
independent certificate sample `X_sample ~ μ^{\otimes N}`, the population reconstruction loss is
bounded above by the truncated PAC–Bayes certificate `ε̄_N^{PB} = min(diam X, ε_N^{PB})`. -/
theorem pacBayes_population_certificate
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)}
    {μ : Measure (EuclideanSpace ℝ (Fin D))} [IsProbabilityMeasure μ]
    {M X : Set (EuclideanSpace ℝ (Fin D))} {K_θ : NNReal} {K_φ lam η : ℝ} {N : ℕ}
    (hμM : μ Mᶜ = 0) (hMX : M ⊆ X) (hX : Bornology.IsBounded X)
    (hr : LipschitzWith K_θ r) (hrX : ∀ z, r z ∈ X)
    (hs : ∀ x, ∀ j, 0 < s x j)
    (hEnc : ∀ x y, Real.sqrt (‖m x - m y‖ ^ 2 + ‖s x - s y‖ ^ 2) ≤ K_φ * ‖x - y‖)
    (hKφ : 0 ≤ K_φ) (hN : 0 < N) (hlam : 0 < lam) (hη : 0 < η) :
    ENNReal.ofReal (1 - η) ≤
      (Measure.pi fun _ : Fin N ↦ μ)
        (pacBayesCertEvent r m s μ M (Metric.diam X) K_φ (K_θ : ℝ) lam η N) := by
  have hdiam := integral_popReconLoss_le_diam hμM hMX hX hr hrX hs hEnc hKφ
  refine (measure_expMomentGoodEvent_ge hμM hMX hX hr.continuous hrX hN lam hη).trans
    (measure_mono fun X_sample hgood ↦ ?_)
  rw [mem_pacBayesCertEvent_iff, truncPacBayesBound_def]
  exact le_min hdiam
    (integral_popReconLoss_le_pacBayesBound_of_mem_expMomentGoodEvent
      hμM hMX hX hr hrX hs hEnc hKφ hN hlam hη hgood)

/-- Real-valued probability form of the PAC–Bayes population reconstruction certificate:
`1 - η ≤ ((μ^{\otimes N}) (pacBayesCertEvent ...)).toReal`. -/
theorem pacBayes_population_certificate_toReal
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)}
    {μ : Measure (EuclideanSpace ℝ (Fin D))} [IsProbabilityMeasure μ]
    {M X : Set (EuclideanSpace ℝ (Fin D))} {K_θ : NNReal} {K_φ lam η : ℝ} {N : ℕ}
    (hμM : μ Mᶜ = 0) (hMX : M ⊆ X) (hX : Bornology.IsBounded X)
    (hr : LipschitzWith K_θ r) (hrX : ∀ z, r z ∈ X)
    (hs : ∀ x, ∀ j, 0 < s x j)
    (hEnc : ∀ x y, Real.sqrt (‖m x - m y‖ ^ 2 + ‖s x - s y‖ ^ 2) ≤ K_φ * ‖x - y‖)
    (hKφ : 0 ≤ K_φ) (hN : 0 < N) (hlam : 0 < lam) (hη : 0 < η) :
    1 - η ≤
      ((Measure.pi fun _ : Fin N ↦ μ)
        (pacBayesCertEvent r m s μ M (Metric.diam X) K_φ (K_θ : ℝ) lam η N)).toReal := by
  have hcert := pacBayes_population_certificate hμM hMX hX hr hrX hs hEnc hKφ hN hlam hη
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hcert

end PacBayesMain

end Papers.arxiv_2510_15435
