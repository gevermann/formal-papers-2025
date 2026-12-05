module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Devraj Duggal, "Weighted
   CKP Inequalities Involving Rényi Divergence Powers", arXiv:2510.26002 (v1),
   https://arxiv.org/abs/2510.26002. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2510_26002.TransportEntropy
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# $W_1$ Transport–Entropy Characterization and Moment Sufficiency

Bobkov–Ding characterization `(3.2)` of the $W_1$ Rényi–Tsallis transport–entropy inequality
via Kantorovich–Rubinstein duality (`TauCeti.wassersteinEDist_one_eq_iSup_apply_eq_zero`) and
Theorem 2.3, together with sufficiency of finite $(2\beta^* - 2)$-th metric moment.

## Main declarations

* `Papers.arxiv_2510_26002.IsW1TsallisBound`: admissibility predicate for
  $W_1(\mu, \nu) \le K \sqrt{T_\alpha(\nu \Vert \mu)}$ over $\nu \in \mathcal{P}_1(E)$ (`(3.2)`).
* `Papers.arxiv_2510_26002.exists_isW1TsallisBound_of_eLorentzTail_ne_top`: sufficiency direction
  of `(3.2)`.
* `Papers.arxiv_2510_26002.exists_isW1TsallisBound_iff_eLorentzTail_ne_top`,
  `Papers.arxiv_2510_26002.exists_isW1TsallisBound_of_eMetricMoment_ne_top`: Section 3
  characterization `(3.2)` and sufficiency of finite $(2\beta^* - 2)$-th metric moment.

## Source correspondence

* `Weighted_CKP_inequalities.tex` (`arXiv:2510.26002v1`),
  Section 3 (Kantorovich duality characterization `(3.2)`, lines `344`–`361`).

## Formalization Notes

None (see `TransportEntropyWitness.lean` for concrete counterexamples to printed Corollary 3.2).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_26002

/-! ### $W_1$ transport–entropy characterization -/

section W1CharacterizationDefs

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

/-- Admissibility of $K \ge 0$ in the $W_1$ transport–entropy inequality
$W_1(\mu, \nu) \le K \sqrt{T_\alpha(\nu \Vert \mu)}$ across all $\nu \in \mathcal{P}_1(E)$ with
finite Rényi divergence power. -/
def IsW1TsallisBound (α : ℝ) (μ : Measure E) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ ν : Measure E, IsProbabilityMeasure ν → TauCeti.HasFiniteMoment 1 ν →
    tsallisDiv α ν μ ≠ ∞ →
    (TauCeti.wassersteinEDist 1 μ ν).toReal ≤ K * Real.sqrt (tsallisDiv α ν μ).toReal

/-- Definitional unfolding of `IsW1TsallisBound`. -/
theorem isW1TsallisBound_def (α : ℝ) (μ : Measure E) (K : ℝ) :
    IsW1TsallisBound α μ K ↔
      0 ≤ K ∧ ∀ ν : Measure E, IsProbabilityMeasure ν → TauCeti.HasFiniteMoment 1 ν →
        tsallisDiv α ν μ ≠ ∞ →
        (TauCeti.wassersteinEDist 1 μ ν).toReal ≤ K * Real.sqrt (tsallisDiv α ν μ).toReal := by
  rfl

/-- Monotonicity of `IsW1TsallisBound` in the constant $K$. -/
theorem IsW1TsallisBound.mono {α : ℝ} {μ : Measure E} {K₁ K₂ : ℝ}
    (hK : IsW1TsallisBound α μ K₁) (hK₁₂ : K₁ ≤ K₂) : IsW1TsallisBound α μ K₂ :=
  ⟨hK.1.trans hK₁₂, fun ν hν hν_mom hfin ↦
    (hK.2 ν hν hν_mom hfin).trans (mul_le_mul_of_nonneg_right hK₁₂ (Real.sqrt_nonneg _))⟩

end W1CharacterizationDefs

private lemma real_add_rpow_le_two_rpow {p : ℝ} (hp : 1 ≤ p) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow (ENNReal.ofReal a) (ENNReal.ofReal b) hp
  rw [← ENNReal.ofReal_add ha hb, ENNReal.ofReal_rpow_of_nonneg (add_nonneg ha hb) hp0.le,
    ENNReal.ofReal_rpow_of_nonneg ha hp0.le, ENNReal.ofReal_rpow_of_nonneg hb hp0.le,
    ← ENNReal.ofReal_add (Real.rpow_nonneg ha p) (Real.rpow_nonneg hb p),
    ← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_nonneg zero_le_two (sub_nonneg.mpr hp),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

section W1Characterization

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

omit [PseudoMetricSpace E] [OpensMeasurableSpace E] in
private lemma toReal_eLpNorm_two_sq_duality {σ : Measure E} {v : E → ℝ} (hv : MemLp v 2 σ) :
    (eLpNorm v 2 σ).toReal ^ 2 = ∫ x, v x ^ 2 ∂σ := by
  have hr := eLpNorm_toReal_rpow_eq_integral_abs_rpow zero_lt_two (ENNReal.ofReal_ofNat 2 ▸ hv)
  rw [ENNReal.ofReal_ofNat 2] at hr
  simpa [Real.rpow_two, sq_abs] using hr

private lemma eLorentzTail_sub_mean_le_of_le_dist {μ : Measure E} [IsProbabilityMeasure μ]
    {β : ℝ} (hβ : 2 ≤ β) (hμ : TauCeti.HasFiniteMoment 1 μ) (x₀ : E)
    (hL_fin : eLorentzTail β μ (fun x ↦ dist x x₀) ≠ ∞) {u : E → ℝ}
    (hu : LipschitzWith 1 u) (hux₀ : u x₀ = 0) :
    let L := lorentzTail β μ (fun x ↦ dist x x₀)
    let M₁ := metricMoment 1 μ x₀
    eLorentzTailPow β μ (fun x ↦ u x - ∫ y, u y ∂μ) ≤
      ENNReal.ofReal ((2 * M₁) ^ (β - 2) * 2 ^ (β - 1) * (2 * L ^ β + M₁ ^ β) +
        2 ^ (2 * β - 2) * L ^ (2 * β - 2)) := by
  intro L M₁
  have hβ0 : 0 < β := by linarith
  have hL_nn : 0 ≤ L := by
    dsimp only [L]; rw [lorentzTail_def]; exact ENNReal.toReal_nonneg
  have hM₁_ne_top : eMetricMoment 1 μ x₀ ≠ ∞ := by
    have h := (eMetricMoment_ne_top_iff_hasFiniteMoment one_pos (μ := μ) x₀).mpr
    rw [ENNReal.ofReal_one] at h
    exact h hμ
  have hM₁_nn : 0 ≤ M₁ := metricMoment_nonneg 1 μ x₀
  have hdist_int : Integrable (fun x ↦ dist x x₀) μ := by
    have hmem : MemLp (fun x ↦ dist x x₀) 1 μ := by
      rw [memLp_iff, ← ENNReal.ofReal_one, ← eMetricMoment_def]
      exact lt_top_iff_ne_top.mpr hM₁_ne_top
    exact hmem.integrable le_rfl
  have hM₁_eq : M₁ = ∫ x, dist x x₀ ∂μ := by
    simpa [Real.rpow_one] using metricMoment_eq_integral_rpow one_pos x₀ hM₁_ne_top
  have hu_le_dist : ∀ x, |u x| ≤ dist x x₀ := fun x ↦ by
    have h := hu.dist_le_mul x x₀
    rwa [hux₀, Real.dist_eq, sub_zero, NNReal.coe_one, one_mul] at h
  have hu_int : Integrable u μ := hμ.integrable_of_lipschitzWith hu
  set c : ℝ := ∫ y, u y ∂μ
  have hc_abs : |c| ≤ M₁ :=
    abs_integral_le_integral_abs.trans ((integral_mono hu_int.abs hdist_int hu_le_dist).trans_eq
      hM₁_eq.symm)
  have hdist_meas : Measurable (fun x ↦ dist x x₀) :=
    (continuous_id.dist continuous_const).measurable
  have hdist_rpow_le := integral_rpow_le_two_mul_lorentzTail hβ hdist_meas.aemeasurable hL_fin
  have hdist_rpow_eq : ∫ x, |dist x x₀| ^ β ∂μ = ∫ x, dist x x₀ ^ β ∂μ :=
    integral_congr_ae (.of_forall fun _ ↦ by dsimp only; rw [abs_of_nonneg dist_nonneg])
  rw [hdist_rpow_eq] at hdist_rpow_le
  have hdist_lp := memLp_of_eLorentzTail_ne_top hβ hdist_meas.aemeasurable hL_fin
  have hdist_β_int : Integrable (fun x ↦ dist x x₀ ^ β) μ := by
    simpa [abs_of_nonneg (dist_nonneg (x := _))] using integrable_abs_rpow_of_memLp hβ0 hdist_lp
  have huc_lp : MemLp (fun x ↦ u x - c) (ENNReal.ofReal β) μ := by
    refine (hdist_lp.add (memLp_const M₁)).mono
      (hu.continuous.sub continuous_const).measurable.aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Pi.add_apply, Real.norm_eq_abs, Real.norm_of_nonneg (add_nonneg dist_nonneg hM₁_nn)]
    exact (abs_sub (u x) c).trans (add_le_add (hu_le_dist x) hc_abs)
  have huc_int_β : Integrable (fun x ↦ |u x - c| ^ β) μ := integrable_abs_rpow_of_memLp hβ0 huc_lp
  have huc_mom : ∫ x, |u x - c| ^ β ∂μ ≤ 2 ^ (β - 1) * (2 * L ^ β + M₁ ^ β) := by
    have hpt : ∀ x, |u x - c| ^ β ≤ 2 ^ (β - 1) * (dist x x₀ ^ β + M₁ ^ β) := fun x ↦
      (Real.rpow_le_rpow (abs_nonneg _)
        ((abs_sub (u x) c).trans (add_le_add (hu_le_dist x) hc_abs)) hβ0.le).trans
        (real_add_rpow_le_two_rpow (by linarith) dist_nonneg hM₁_nn)
    calc ∫ x, |u x - c| ^ β ∂μ
        ≤ ∫ x, (2 ^ (β - 1) * (dist x x₀ ^ β + M₁ ^ β)) ∂μ :=
          integral_mono huc_int_β ((hdist_β_int.add (integrable_const _)).const_mul _) hpt
      _ = 2 ^ (β - 1) * ((∫ x, dist x x₀ ^ β ∂μ) + M₁ ^ β) := by
          rw [integral_const_mul, integral_add hdist_β_int (integrable_const _), integral_const,
            probReal_univ, smul_eq_mul, one_mul]
      _ ≤ 2 ^ (β - 1) * (2 * L ^ β + M₁ ^ β) := by gcongr
  have hpow_eq : eLorentzTailPow β μ (fun x ↦ dist x x₀) = ENNReal.ofReal (L ^ (2 * β - 2)) := by
    have h2β : 0 < 2 * β - 2 := by linarith
    have hrw : eLorentzTailPow β μ (fun x ↦ dist x x₀) =
        eLorentzTail β μ (fun x ↦ dist x x₀) ^ (2 * β - 2) := by
      rw [eLorentzTail_def, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ h2β.ne', ENNReal.rpow_one]
    rw [hrw, ← ENNReal.ofReal_toReal hL_fin, ← lorentzTail_def,
      ENNReal.ofReal_rpow_of_nonneg hL_nn h2β.le]
  rw [eLorentzTailPow_def]
  refine iSup₂_le fun r hr ↦ ?_
  have hadd_rhs : ∀ A : ℝ, 0 ≤ A → A ≤ (2 * M₁) ^ (β - 2) * 2 ^ (β - 1) * (2 * L ^ β + M₁ ^ β) ∨
      A ≤ 2 ^ (2 * β - 2) * L ^ (2 * β - 2) →
      ENNReal.ofReal A ≤ ENNReal.ofReal ((2 * M₁) ^ (β - 2) * 2 ^ (β - 1) *
        (2 * L ^ β + M₁ ^ β) + 2 ^ (2 * β - 2) * L ^ (2 * β - 2)) := fun A _ hdisj ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    rcases hdisj with h1 | h2
    · linarith [mul_nonneg (Real.rpow_nonneg zero_le_two (2 * β - 2))
        (Real.rpow_nonneg hL_nn (2 * β - 2))]
    · linarith [mul_nonneg (mul_nonneg (Real.rpow_nonneg (mul_nonneg zero_le_two hM₁_nn) (β - 2))
        (Real.rpow_nonneg zero_le_two (β - 1)))
        (add_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hL_nn β))
          (Real.rpow_nonneg hM₁_nn β))]
  rcases le_or_gt r (2 * M₁) with hr_le | hr_gt
  · have hsub_le : ENNReal.ofReal (r ^ (β - 2)) *
        ∫⁻ x in {x | r ≤ |u x - c|}, ENNReal.ofReal (|u x - c| ^ β) ∂μ ≤
        ENNReal.ofReal (r ^ (β - 2) * ∫ x, |u x - c| ^ β ∂μ) := by
      calc ENNReal.ofReal (r ^ (β - 2)) *
            ∫⁻ x in {x | r ≤ |u x - c|}, ENNReal.ofReal (|u x - c| ^ β) ∂μ
          ≤ ENNReal.ofReal (r ^ (β - 2)) * ∫⁻ x, ENNReal.ofReal (|u x - c| ^ β) ∂μ :=
            mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le
        _ = ENNReal.ofReal (r ^ (β - 2) * ∫ x, |u x - c| ^ β ∂μ) := by
            rw [← ofReal_integral_eq_lintegral_ofReal huc_int_β
              (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
              ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    refine hsub_le.trans (hadd_rhs _ (mul_nonneg (Real.rpow_nonneg hr.le _)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)) (Or.inl ?_))
    have hrpow_le : r ^ (β - 2) ≤ (2 * M₁) ^ (β - 2) :=
      Real.rpow_le_rpow hr.le hr_le (sub_nonneg.mpr hβ)
    rw [mul_assoc ((2 * M₁) ^ (β - 2))]
    exact mul_le_mul hrpow_le huc_mom (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (mul_nonneg zero_le_two hM₁_nn) _)
  · have hr2_pos : 0 < r / 2 := half_pos hr
    have hS_sub : {x : E | r ≤ |u x - c|} ⊆ {x : E | r / 2 ≤ |dist x x₀|} := fun x hx ↦ by
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [abs_of_nonneg dist_nonneg]
      have htri : r ≤ dist x x₀ + M₁ := hx.trans ((abs_sub (u x) c).trans
        (add_le_add (hu_le_dist x) hc_abs))
      linarith
    have hpt_set : ∀ x ∈ {x : E | r ≤ |u x - c|},
        ENNReal.ofReal (|u x - c| ^ β) ≤ ENNReal.ofReal (2 ^ β * |dist x x₀| ^ β) := fun x hx ↦ by
      simp only [Set.mem_ofPred_eq] at hx
      have htri : |u x - c| ≤ dist x x₀ + M₁ := (abs_sub (u x) c).trans
        (add_le_add (hu_le_dist x) hc_abs)
      have h2d : |u x - c| ≤ 2 * |dist x x₀| := by
        rw [abs_of_nonneg dist_nonneg]; linarith
      rw [← Real.mul_rpow zero_le_two (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) h2d hβ0.le)
    have hS_meas : MeasurableSet {x : E | r ≤ |u x - c|} :=
      measurableSet_le measurable_const
        (continuous_abs.measurable.comp (hu.continuous.sub continuous_const).measurable)
    have h1 : ∫⁻ x in {x | r ≤ |u x - c|}, ENNReal.ofReal (|u x - c| ^ β) ∂μ ≤
        ENNReal.ofReal (2 ^ β) *
          ∫⁻ x in {x | r / 2 ≤ |dist x x₀|}, ENNReal.ofReal (|dist x x₀| ^ β) ∂μ := by
      calc ∫⁻ x in {x | r ≤ |u x - c|}, ENNReal.ofReal (|u x - c| ^ β) ∂μ
          ≤ ∫⁻ x in {x | r ≤ |u x - c|}, ENNReal.ofReal (2 ^ β * |dist x x₀| ^ β) ∂μ :=
            setLIntegral_mono' hS_meas hpt_set
        _ = ∫⁻ x in {x | r ≤ |u x - c|},
              ENNReal.ofReal (2 ^ β) * ENNReal.ofReal (|dist x x₀| ^ β) ∂μ :=
            lintegral_congr fun x ↦ ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two β)
        _ ≤ ∫⁻ x in {x | r / 2 ≤ |dist x x₀|},
              ENNReal.ofReal (2 ^ β) * ENNReal.ofReal (|dist x x₀| ^ β) ∂μ :=
            lintegral_mono_set (μ := μ) hS_sub
        _ = ENNReal.ofReal (2 ^ β) *
              ∫⁻ x in {x | r / 2 ≤ |dist x x₀|}, ENNReal.ofReal (|dist x x₀| ^ β) ∂μ :=
            lintegral_const_mul _ (((continuous_abs.measurable.comp
              hdist_meas).pow_const β).ennreal_ofReal)
    have hr_eq : r ^ (β - 2) = 2 ^ (β - 2) * (r / 2) ^ (β - 2) := by
      rw [← Real.mul_rpow zero_le_two hr2_pos.le]; congr 1; ring
    have htail := (setLIntegral_rpow_le_eLorentzTailPow β μ (fun x ↦ dist x x₀) hr2_pos).trans_eq
      hpow_eq
    have hbound : ENNReal.ofReal (r ^ (β - 2)) *
        ∫⁻ x in {x | r ≤ |u x - c|}, ENNReal.ofReal (|u x - c| ^ β) ∂μ ≤
        ENNReal.ofReal (2 ^ (2 * β - 2) * L ^ (2 * β - 2)) := by
      calc ENNReal.ofReal (r ^ (β - 2)) *
            ∫⁻ x in {x | r ≤ |u x - c|}, ENNReal.ofReal (|u x - c| ^ β) ∂μ
          ≤ ENNReal.ofReal (2 ^ (β - 2) * (r / 2) ^ (β - 2)) *
              (ENNReal.ofReal (2 ^ β) *
                ∫⁻ x in {x | r / 2 ≤ |dist x x₀|}, ENNReal.ofReal (|dist x x₀| ^ β) ∂μ) := by
            rw [hr_eq]; exact mul_le_mul_of_nonneg_left h1 zero_le
        _ = ENNReal.ofReal (2 ^ (β - 2)) * ENNReal.ofReal (2 ^ β) *
              (ENNReal.ofReal ((r / 2) ^ (β - 2)) *
                ∫⁻ x in {x | r / 2 ≤ |dist x x₀|}, ENNReal.ofReal (|dist x x₀| ^ β) ∂μ) := by
            rw [ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]; ring
        _ ≤ ENNReal.ofReal (2 ^ (β - 2)) * ENNReal.ofReal (2 ^ β) *
              ENNReal.ofReal (L ^ (2 * β - 2)) := by gcongr
        _ = ENNReal.ofReal (2 ^ (2 * β - 2) * L ^ (2 * β - 2)) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
              ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg zero_le_two _)
                (Real.rpow_nonneg zero_le_two _)),
              ← Real.rpow_add two_pos, show β - 2 + β = 2 * β - 2 by ring]
    exact hbound.trans (by
      refine ENNReal.ofReal_le_ofReal ?_
      linarith [mul_nonneg (mul_nonneg (Real.rpow_nonneg (mul_nonneg zero_le_two hM₁_nn) (β - 2))
        (Real.rpow_nonneg zero_le_two (β - 1)))
        (add_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hL_nn β))
          (Real.rpow_nonneg hM₁_nn β))])

/-- Sufficiency of Lorentz-tail finiteness for a $W_1$ transport–entropy inequality: if
$\mu \in \mathcal{P}_1(E)$ and `eLorentzTail (renyiConjStar α) μ (fun x ↦ dist x x₀) ≠ ∞`, then
`∃ K, IsW1TsallisBound α μ K`. -/
theorem exists_isW1TsallisBound_of_eLorentzTail_ne_top [SecondCountableTopology E]
    [StandardBorelSpace E] {α : ℝ} (hα : 1 < α) {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (x₀ : E)
    (hfin : eLorentzTail (renyiConjStar α) μ (fun x ↦ dist x x₀) ≠ ∞) :
    ∃ K : ℝ, IsW1TsallisBound α μ K := by
  have hdist_meas : Measurable (fun x : E ↦ dist x x₀) :=
    (continuous_id.dist continuous_const).measurable
  rcases le_or_gt 2 α with hα2 | hα2
  · rw [renyiConjStar_of_two_le hα2, eLorentzTail_two_eq_eLpNorm hdist_meas.aemeasurable] at hfin
    let K : ℝ := (eLpNorm (fun x ↦ dist x x₀) 2 μ).toReal
    refine ⟨K, ENNReal.toReal_nonneg, fun ν _ hν hT_fin ↦ ?_⟩
    have hW_fin : TauCeti.wassersteinEDist 1 μ ν ≠ ∞ :=
      (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
        hμ).mp hν
    have hle : TauCeti.wassersteinEDist 1 μ ν ≤
        ENNReal.ofReal (K * Real.sqrt (tsallisDiv α ν μ).toReal) := by
      rw [TauCeti.wassersteinEDist_one_eq_iSup_apply_eq_zero hμ hν x₀]
      refine iSup₂_le fun f hf ↦ iSup_le fun hfx₀ ↦ ?_
      have hf_lp : MemLp f 2 μ := by
        have hmem : MemLp (fun x ↦ dist x x₀) 2 μ := lt_top_iff_ne_top.mpr hfin
        refine hmem.mono hf.continuous.measurable.aestronglyMeasurable (.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, Real.norm_of_nonneg dist_nonneg]
        have h := hf.dist_le_mul x x₀
        rwa [hfx₀, Real.dist_eq, sub_zero, NNReal.coe_one, one_mul] at h
      have hf_int : Integrable f μ := hf_lp.integrable one_le_two
      have hc_le : (eLpNorm (fun x ↦ f x - ∫ y, f y ∂μ) 2 μ).toReal ≤ K := by
        have hsub_le : (eLpNorm (fun x ↦ f x - ∫ y, f y ∂μ) 2 μ).toReal ≤
            (eLpNorm f 2 μ).toReal := by
          have hsq1 : (eLpNorm (fun x ↦ f x - ∫ y, f y ∂μ) 2 μ).toReal ^ 2 =
              ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ :=
            toReal_eLpNorm_two_sq_duality (hf_lp.sub (memLp_const (∫ y, f y ∂μ)))
          have hsq2 := toReal_eLpNorm_two_sq_duality hf_lp
          have hvar_le : ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ ≤ ∫ x, f x ^ 2 ∂μ := by
            have heq : (fun x ↦ (f x - ∫ y, f y ∂μ) ^ 2) =
                fun x ↦ (f x ^ 2 - 2 * (∫ y, f y ∂μ) * f x) + (∫ y, f y ∂μ) ^ 2 :=
              funext fun _ ↦ by ring
            have hf2_int : Integrable (fun x ↦ f x ^ 2) μ := by
              simpa [Real.rpow_two, sq_abs] using
                integrable_abs_rpow_of_memLp zero_lt_two (ENNReal.ofReal_ofNat 2 ▸ hf_lp)
            have hmul_int : Integrable (fun x ↦ 2 * (∫ y, f y ∂μ) * f x) μ := hf_int.const_mul _
            have hdiff_int : Integrable (fun x ↦ f x ^ 2 - 2 * (∫ y, f y ∂μ) * f x) μ :=
              hf2_int.sub hmul_int
            rw [heq, integral_add hdiff_int (integrable_const _),
              integral_sub hf2_int hmul_int, integral_const_mul, integral_const,
              probReal_univ, smul_eq_mul, one_mul]
            nlinarith [sq_nonneg (∫ y, f y ∂μ)]
          have hle_sq : (eLpNorm (fun x ↦ f x - ∫ y, f y ∂μ) 2 μ).toReal ^ 2 ≤
              (eLpNorm f 2 μ).toReal ^ 2 := by
            rw [hsq1, hsq2]; exact hvar_le
          nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (fun x ↦ f x - ∫ y, f y ∂μ) 2 μ),
            ENNReal.toReal_nonneg (a := eLpNorm f 2 μ)]
        have hf_norm_le : (eLpNorm f 2 μ).toReal ≤ K := by
          refine ENNReal.toReal_mono hfin
            (eLpNorm_mono_real hf.continuous.measurable.aestronglyMeasurable fun x ↦ ?_)
          rw [Real.norm_eq_abs]
          have h := hf.dist_le_mul x x₀
          rwa [hfx₀, Real.dist_eq, sub_zero, NNReal.coe_one, one_mul] at h
        exact hsub_le.trans hf_norm_le
      have hbd := abs_integral_sub_le_centered_eLpNorm_mul_sqrt_tsallisDiv hα (ν := ν) (μ := μ)
        (by rw [renyiConjStar_of_two_le hα2, show (2 * (2 : ℝ) - 2) = 2 by norm_num,
          ENNReal.ofReal_ofNat 2]; exact hf_lp) hT_fin
      rw [renyiLinearLpConst_of_two_le hα2, one_mul, renyiConjStar_of_two_le hα2,
        show (2 * (2 : ℝ) - 2) = 2 by norm_num, ENNReal.ofReal_ofNat 2] at hbd
      have hsub_abs : ∫ x, f x ∂μ - ∫ x, f x ∂ν ≤ K * Real.sqrt (tsallisDiv α ν μ).toReal := by
        rw [← neg_sub (∫ x, f x ∂ν) (∫ x, f x ∂μ)]
        exact (neg_le_abs _).trans
          (hbd.trans (mul_le_mul_of_nonneg_right hc_le (Real.sqrt_nonneg _)))
      exact ENNReal.ofReal_le_ofReal hsub_abs
    have hK_nn : 0 ≤ K := ENNReal.toReal_nonneg
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hK_nn (Real.sqrt_nonneg _)))
  · have hα_le2 : α ≤ 2 := hα2.le
    set β := renyiConj α
    have hβ2 : 2 ≤ β := (two_le_renyiConj_iff hα).mpr hα_le2
    have hβ0 : 0 < β := by linarith
    have h2β : 0 < 2 * β - 2 := by linarith
    rw [renyiConjStar_of_le_two hα hα_le2] at hfin
    set L := lorentzTail β μ (fun x ↦ dist x x₀)
    set M₁ := metricMoment 1 μ x₀
    let C₀ : ℝ := (2 * M₁) ^ (β - 2) * 2 ^ (β - 1) * (2 * L ^ β + M₁ ^ β) +
      2 ^ (2 * β - 2) * L ^ (2 * β - 2)
    have hC₀_nn : 0 ≤ C₀ := by
      have hL_nn : 0 ≤ L := by
        dsimp only [L]; rw [lorentzTail_def]; exact ENNReal.toReal_nonneg
      have hM₁_nn : 0 ≤ M₁ := metricMoment_nonneg 1 μ x₀
      dsimp only [C₀]
      positivity
    let K : ℝ := 2 * β ^ β * C₀ ^ (1 / (2 * β - 2))
    have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
    refine ⟨K, hK_nn, fun ν _ hν hT_fin ↦ ?_⟩
    have hW_fin : TauCeti.wassersteinEDist 1 μ ν ≠ ∞ :=
      (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
        hμ).mp hν
    have hνμ : ν ≪ μ := ac_of_tsallisDiv_ne_top hα hT_fin
    have hle : TauCeti.wassersteinEDist 1 μ ν ≤
        ENNReal.ofReal (K * Real.sqrt (tsallisDiv α ν μ).toReal) := by
      rw [TauCeti.wassersteinEDist_one_eq_iSup_apply_eq_zero hμ hν x₀]
      refine iSup₂_le fun f hf ↦ iSup_le fun hfx₀ ↦ ?_
      have hf_int_μ : Integrable f μ := hμ.integrable_of_lipschitzWith hf
      have hf_int_ν : Integrable f ν := hν.integrable_of_lipschitzWith hf
      set c := ∫ y, f y ∂μ
      have htail_f := eLorentzTail_sub_mean_le_of_le_dist hβ2 hμ x₀ hfin hf hfx₀
      have hL_f_le : lorentzTail β μ (fun x ↦ f x - c) ≤ C₀ ^ (1 / (2 * β - 2)) := by
        have he_le : eLorentzTail β μ (fun x ↦ f x - c) ≤
            ENNReal.ofReal (C₀ ^ (1 / (2 * β - 2))) := by
          rw [eLorentzTail_def, ← ENNReal.ofReal_rpow_of_nonneg hC₀_nn (by positivity)]
          exact ENNReal.rpow_le_rpow htail_f (by positivity)
        simpa [lorentzTail_def, ENNReal.toReal_ofReal (Real.rpow_nonneg hC₀_nn _)] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top he_le
      have hL_f_fin : eLorentzTail β μ (fun x ↦ f x - c) ≠ ∞ := by
        rw [eLorentzTail_def]
        exact ENNReal.rpow_ne_top_of_nonneg (by positivity)
          ((htail_f.trans_lt ENNReal.ofReal_lt_top).ne)
      have hmean_sub : ∫ x, (f x - c) ∂μ = 0 := by
        rw [integral_sub hf_int_μ (integrable_const c), integral_const, probReal_univ,
          smul_eq_mul, one_mul, sub_self]
      have hv_int_μ : Integrable (fun x ↦ f x - c) μ := hf_int_μ.sub (integrable_const c)
      have hlin := isRenyiLinearConst_two_mul_rpow_lorentzTail_of_le_two hα hα_le2
        hv_int_μ hmean_sub hL_f_fin
      have hv_int_ν : Integrable (fun x ↦ f x - c) ν := hf_int_ν.sub (integrable_const c)
      have hineq := ((isRenyiLinearConst_def _ _ _ _).mp hlin).2 ν inferInstance hνμ
        (hasERealIntegral_of_integrable hv_int_ν)
      have hL_f_nn : 0 ≤ lorentzTail β μ (fun x ↦ f x - c) := by
        rw [lorentzTail_def]; exact ENNReal.toReal_nonneg
      have hrhs_eq :
          ((ENNReal.ofReal (2 * β ^ β * lorentzTail β μ (fun x ↦ f x - c)) *
              tsallisDiv α ν μ ^ (1 / 2 : ℝ) : ℝ≥0∞) : EReal) =
            (((2 * β ^ β * lorentzTail β μ (fun x ↦ f x - c) *
              Real.sqrt (tsallisDiv α ν μ).toReal) : ℝ) : EReal) := by
        have henn : ENNReal.ofReal (2 * β ^ β * lorentzTail β μ (fun x ↦ f x - c)) *
            tsallisDiv α ν μ ^ (1 / 2 : ℝ) =
            ENNReal.ofReal (2 * β ^ β * lorentzTail β μ (fun x ↦ f x - c) *
              Real.sqrt (tsallisDiv α ν μ).toReal) := by
          conv_rhs =>
            rw [ENNReal.ofReal_mul (mul_nonneg (by positivity) hL_f_nn), Real.sqrt_eq_rpow,
              ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
              ENNReal.ofReal_toReal hT_fin]
        rw [henn, EReal.coe_ennreal_ofReal,
          max_eq_left (mul_nonneg (mul_nonneg (by positivity) hL_f_nn) (Real.sqrt_nonneg _))]
      rw [erealIntegral_of_integrable hv_int_ν, integral_sub hf_int_ν (integrable_const c),
        integral_const, probReal_univ, smul_eq_mul, one_mul, hrhs_eq] at hineq
      have hsub_neg : ∫ x, f x ∂μ - ∫ x, f x ∂ν ≤
          2 * β ^ β * lorentzTail β μ (fun x ↦ f x - c) * Real.sqrt (tsallisDiv α ν μ).toReal := by
        have h1 := EReal.coe_le_coe_iff.mp ((le_max_right _ _).trans hineq)
        linarith
      have hbound : ∫ x, f x ∂μ - ∫ x, f x ∂ν ≤ K * Real.sqrt (tsallisDiv α ν μ).toReal := by
        refine hsub_neg.trans ?_
        dsimp only [K]
        gcongr
      exact ENNReal.ofReal_le_ofReal hbound
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hK_nn (Real.sqrt_nonneg _)))

private lemma isRenyiLinearConst_of_isW1TsallisBound {α K M : ℝ} (hα : 1 < α)
    (hd : Measurable fun z : E × E ↦ edist z.1 z.2)
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 1 μ)
    (hW : IsW1TsallisBound α μ K) {u : E → ℝ} (hu : LipschitzWith 1 u)
    (hu_bdd : ∀ x, |u x| ≤ M) :
    IsRenyiLinearConst α μ (fun x ↦ u x - ∫ y, u y ∂μ) (K + 1) := by
  have hK1_pos : 0 < K + 1 := by linarith [hW.1]
  rw [isRenyiLinearConst_def]
  refine ⟨hK1_pos.le, fun ν _ hνμ hvν ↦ ?_⟩
  by_cases hT_top : tsallisDiv α ν μ = ∞
  · rw [hT_top, ENNReal.top_rpow_of_pos (by norm_num),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hK1_pos).ne', EReal.coe_ennreal_top]
    exact le_top
  have hu_int_μ : Integrable u μ := Integrable.of_bound hu.continuous.aestronglyMeasurable M
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hu_bdd x)
  have hu_int_ν : Integrable u ν := Integrable.of_bound hu.continuous.aestronglyMeasurable M
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hu_bdd x)
  have hv_int_ν : Integrable (fun x ↦ u x - ∫ y, u y ∂μ) ν := hu_int_ν.sub (integrable_const _)
  have : Nonempty E := Measure.nonempty_of_neZero μ
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hu_bdd (Classical.arbitrary E))
  have hv_bdd : ∀ x, |u x - ∫ y, u y ∂μ| ≤ 2 * M := fun x ↦ by
    have hm : |∫ y, u y ∂μ| ≤ M := abs_integral_le_integral_abs.trans
      ((integral_mono hu_int_μ.abs (integrable_const M) hu_bdd).trans_eq (by simp))
    linarith [abs_sub (u x) (∫ y, u y ∂μ), hu_bdd x]
  set f : E → ℝ := fun x ↦ (ν.rnDeriv μ x).toReal
  have hf_meas : Measurable f := (Measure.measurable_rnDeriv ν μ).ennreal_toReal
  have hf_prob : IsProbDensity μ f := isProbDensity_toReal_rnDeriv_of_ac hνμ
  have hf_lp : MemLp f (ENNReal.ofReal α) μ := memLp_toReal_rnDeriv_of_tsallisDiv_ne_top hα hT_top
  have hfa_int : Integrable (fun x ↦ f x ^ α) μ :=
    (integrable_abs_rpow_of_memLp (zero_lt_one.trans hα) hf_lp).congr
      (.of_forall fun x ↦ by dsimp only [f]; rw [abs_of_nonneg ENNReal.toReal_nonneg])
  let fn : ℕ → E → ℝ := fun n x ↦ min (f x) (n : ℝ)
  have hfn_meas (n : ℕ) : Measurable (fn n) := hf_meas.min measurable_const
  have hfn_nn (n : ℕ) (x : E) : 0 ≤ fn n x := le_min ENNReal.toReal_nonneg (Nat.cast_nonneg n)
  have hfn_le_f (n : ℕ) (x : E) : fn n x ≤ f x := min_le_left _ _
  have hfn_le_n (n : ℕ) (x : E) : fn n x ≤ (n : ℝ) := min_le_right _ _
  have hfn_lim : ∀ x, Tendsto (fun n : ℕ ↦ fn n x) atTop (𝓝 (f x)) := fun x ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge (f x)
    exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ by
      dsimp only [fn]; exact (min_eq_left (hN.trans (Nat.cast_le.mpr hn))).symm⟩)
  let In : ℕ → ℝ := fun n ↦ ∫ x, fn n x ∂μ
  have hIn_lim : Tendsto In atTop (𝓝 1) := by
    rw [← hf_prob.integral_eq_one]
    exact tendsto_integral_of_dominated_convergence f (fun n ↦ (hfn_meas n).aestronglyMeasurable)
      hf_prob.integrable (fun n ↦ .of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hfn_nn n x)]; exact hfn_le_f n x)
      (.of_forall hfn_lim)
  have hI_half : ∀ᶠ n in atTop, (1 / 2 : ℝ) ≤ In n :=
    ((tendsto_order.1 hIn_lim).1 (1 / 2) (by norm_num)).mono fun _ h ↦ h.le
  have hstep : ∀ᶠ n in atTop,
      |(In n)⁻¹ * ∫ x, fn n x * (u x - ∫ y, u y ∂μ) ∂μ| ≤
        K * Real.sqrt ((α - 1)⁻¹ * (In n ^ (-α) * ∫ x, fn n x ^ α ∂μ - 1)) := by
    filter_upwards [hI_half] with n hn_half
    have hIn_pos : 0 < In n := lt_of_lt_of_le (by norm_num) hn_half
    let gn : E → ℝ := fun x ↦ (In n)⁻¹ * fn n x
    have hgn_meas : Measurable gn := (hfn_meas n).const_mul _
    have hgn_nn : ∀ x, 0 ≤ gn x := fun x ↦ mul_nonneg (inv_nonneg.mpr hIn_pos.le) (hfn_nn n x)
    have hgn_bdd : ∀ x, gn x ≤ 2 * (n : ℝ) := fun x ↦ by
      have hinv : (In n)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ hIn_pos zero_lt_two]; norm_num; exact hn_half
      calc gn x ≤ 2 * fn n x := mul_le_mul_of_nonneg_right hinv (hfn_nn n x)
        _ ≤ 2 * (n : ℝ) := mul_le_mul_of_nonneg_left (hfn_le_n n x) zero_le_two
    have hfn_int : Integrable (fn n) μ := hf_prob.integrable.mono' (hfn_meas n).aestronglyMeasurable
      (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hfn_nn n x)]; exact hfn_le_f n x)
    have hgn_prob : IsProbDensity μ gn := by
      refine isProbDensity_iff.mpr ⟨hgn_meas.aemeasurable, .of_forall hgn_nn,
        hfn_int.const_mul _, ?_⟩
      rw [integral_const_mul, ← show In n = ∫ x, fn n x ∂μ from rfl, inv_mul_cancel₀ hIn_pos.ne']
    let νn : Measure E := μ.withDensity (fun x ↦ ENNReal.ofReal (gn x))
    have hνn_prob : IsProbabilityMeasure νn := hgn_prob.isProbabilityMeasure_withDensity
    have hνn_le : νn ≤ ENNReal.ofReal (2 * (n : ℝ)) • μ := by
      refine Measure.le_iff.2 fun s hs ↦ ?_
      rw [withDensity_apply _ hs, smul_apply, smul_eq_mul, ← setLIntegral_const]
      exact setLIntegral_mono' hs fun x _ ↦ ENNReal.ofReal_le_ofReal (hgn_bdd x)
    have hνn_mom : TauCeti.HasFiniteMoment 1 νn := by
      obtain ⟨x₀, hx₀⟩ := TauCeti.hasFiniteMoment_def.1 hμ
      refine TauCeti.hasFiniteMoment_def.2 ⟨x₀, ?_⟩
      rw [memLp_iff]
      calc eLpNorm (fun y ↦ edist x₀ y) 1 νn
          ≤ eLpNorm (fun y ↦ edist x₀ y) 1 (ENNReal.ofReal (2 * (n : ℝ)) • μ) :=
            eLpNorm_mono_measure _ hνn_le
        _ ≤ ENNReal.ofReal (2 * (n : ℝ)) * eLpNorm (fun y ↦ edist x₀ y) 1 μ := by
            by_cases hn0 : (2 * (n : ℝ)) = 0
            · simp [hn0]
            · rw [eLpNorm_smul_measure_of_ne_zero_of_ne_top one_ne_zero ENNReal.one_ne_top]
              simp
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx₀.eLpNorm_lt_top
    have hgn_lp : MemLp gn (ENNReal.ofReal α) μ :=
      MemLp.of_bound hgn_meas.aestronglyMeasurable (2 * (n : ℝ)) (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hgn_nn x)]; exact hgn_bdd x)
    have hT_νn : tsallisDiv α νn μ =
        ENNReal.ofReal ((α - 1)⁻¹ * (In n ^ (-α) * ∫ x, fn n x ^ α ∂μ - 1)) := by
      rw [tsallisDiv_withDensity_of_memLp hα hgn_prob hgn_lp]
      have hpow_eq : (fun x ↦ gn x ^ α) = fun x ↦ In n ^ (-α) * fn n x ^ α := funext fun x ↦ by
        dsimp only [gn]
        rw [Real.mul_rpow (inv_nonneg.mpr hIn_pos.le) (hfn_nn n x), Real.inv_rpow hIn_pos.le,
          Real.rpow_neg hIn_pos.le]
      rw [hpow_eq, integral_const_mul]
    have hT_νn_fin : tsallisDiv α νn μ ≠ ∞ := by rw [hT_νn]; exact ENNReal.ofReal_ne_top
    have hW_bound := hW.2 νn hνn_prob hνn_mom hT_νn_fin
    have hW_fin : TauCeti.wassersteinEDist 1 μ νn ≠ ∞ :=
      (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment hd hμ).mp hνn_mom
    have hu_int_νn : Integrable u νn := Integrable.of_bound hu.continuous.aestronglyMeasurable M
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hu_bdd x)
    have hu_neg_lip : LipschitzWith 1 (fun x ↦ -u x) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa [Real.dist_eq, abs_neg] using hu.dist_le_mul x y
    have hdu1 := ENNReal.toReal_mono hW_fin
      (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hu hu_int_μ hu_int_νn)
    have hdu2 := ENNReal.toReal_mono hW_fin
      (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hu_neg_lip hu_int_μ.neg
        hu_int_νn.neg)
    rw [integral_neg, integral_neg] at hdu2
    have habs_le_W : |∫ x, u x ∂νn - ∫ x, u x ∂μ| ≤ (TauCeti.wassersteinEDist 1 μ νn).toReal := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have hle := hdu1
        rcases le_total 0 (∫ x, u x ∂μ - ∫ x, u x ∂νn) with h | h
        · rw [ENNReal.toReal_ofReal h] at hle; linarith
        · linarith [ENNReal.toReal_nonneg (a := TauCeti.wassersteinEDist 1 μ νn)]
      · have hle := hdu2
        rcases le_total 0 (-(∫ x, u x ∂μ) - -(∫ x, u x ∂νn)) with h | h
        · rw [ENNReal.toReal_ofReal h] at hle; linarith
        · linarith [ENNReal.toReal_nonneg (a := TauCeti.wassersteinEDist 1 μ νn)]
    have hsub_eval : ∫ x, u x ∂νn - ∫ x, u x ∂μ =
        (In n)⁻¹ * ∫ x, fn n x * (u x - ∫ y, u y ∂μ) ∂μ := by
      have hv_int_νn : Integrable (fun x ↦ u x - ∫ y, u y ∂μ) νn :=
        hu_int_νn.sub (integrable_const _)
      have h_eq1 : ∫ x, u x ∂νn - ∫ x, u x ∂μ = ∫ x, (u x - ∫ y, u y ∂μ) ∂νn := by
        rw [integral_sub hu_int_νn (integrable_const _), integral_const, probReal_univ,
          smul_eq_mul, one_mul]
      rw [h_eq1]
      dsimp only [νn]
      rw [integral_withDensity_eq_integral_toReal_smul hgn_meas.ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      have heq_in : (fun x ↦ (ENNReal.ofReal (gn x)).toReal • (u x - ∫ y, u y ∂μ)) =
          fun x ↦ (In n)⁻¹ * (fn n x * (u x - ∫ y, u y ∂μ)) := funext fun x ↦ by
        simp only [gn, ENNReal.toReal_ofReal (hgn_nn x), smul_eq_mul, mul_assoc]
      rw [heq_in, integral_const_mul]
    rw [← hsub_eval]
    refine habs_le_W.trans (hW_bound.trans_eq ?_)
    rw [hT_νn, ENNReal.toReal_ofReal (by
      have hfn_a_int : Integrable (fun x ↦ fn n x ^ α) μ :=
        hfa_int.mono' ((hfn_meas n).pow_const α).aestronglyMeasurable (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (hfn_nn n x) _)]
          exact Real.rpow_le_rpow (hfn_nn n x) (hfn_le_f n x) (by linarith))
      have hgn_a_eq : ∫ x, gn x ^ α ∂μ = In n ^ (-α) * ∫ x, fn n x ^ α ∂μ := by
        have h : (fun x ↦ gn x ^ α) = fun x ↦ In n ^ (-α) * fn n x ^ α := funext fun x ↦ by
          dsimp only [gn]
          rw [Real.mul_rpow (inv_nonneg.mpr hIn_pos.le) (hfn_nn n x), Real.inv_rpow hIn_pos.le,
            Real.rpow_neg hIn_pos.le]
        rw [h, integral_const_mul]
      rw [← hgn_a_eq]
      have h1_le : 1 ≤ ∫ x, gn x ^ α ∂μ := by
        have hle := one_le_eLpNorm_of_probDensity hα hgn_prob
        have hpow := ENNReal.toReal_mono hgn_lp.eLpNorm_ne_top hle
        rw [ENNReal.toReal_one] at hpow
        have hr := Real.one_le_rpow hpow (z := α) (by linarith)
        rw [eLpNorm_toReal_rpow_eq_integral_abs_rpow (by linarith) hgn_lp] at hr
        exact hr.trans_eq (integral_congr_ae (.of_forall fun x ↦ by
          dsimp only; rw [abs_of_nonneg (hgn_nn x)]))
      exact mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hα).le) (sub_nonneg.mpr h1_le))]
  have hlhs_lim :
      Tendsto (fun n : ℕ ↦ |(In n)⁻¹ * ∫ x, fn n x * (u x - ∫ y, u y ∂μ) ∂μ|) atTop
        (𝓝 |∫ x, (u x - ∫ y, u y ∂μ) ∂ν|) := by
    have hv_int_f : Integrable (fun x ↦ f x * (u x - ∫ y, u y ∂μ)) μ :=
      (hf_prob.integrable.const_mul (2 * M)).mono'
        (hf_meas.mul (hu.continuous.sub continuous_const).measurable).aestronglyMeasurable
        (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, mul_comm]
          exact mul_le_mul_of_nonneg_right (hv_bdd x) ENNReal.toReal_nonneg)
    have hint_lim : Tendsto (fun n : ℕ ↦ ∫ x, fn n x * (u x - ∫ y, u y ∂μ) ∂μ) atTop
        (𝓝 (∫ x, f x * (u x - ∫ y, u y ∂μ) ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun x ↦ 2 * M * f x)
        (fun n ↦ ((hfn_meas n).mul
          (hu.continuous.sub continuous_const).measurable).aestronglyMeasurable)
        (hf_prob.integrable.const_mul _)
        (fun n ↦ .of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hfn_nn n x)]
          exact (mul_le_mul_of_nonneg_left (hv_bdd x) (hfn_nn n x)).trans
            (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hfn_le_f n x) (by positivity)))
        (.of_forall fun x ↦ (hfn_lim x).mul_const _)
    have hinv_lim : Tendsto (fun n : ℕ ↦ (In n)⁻¹) atTop (𝓝 ((1 : ℝ)⁻¹)) :=
      hIn_lim.inv₀ one_ne_zero
    have hprod_lim := (hinv_lim.mul hint_lim).abs
    have hv_eq : ∫ x, (u x - ∫ y, u y ∂μ) ∂ν = ∫ x, f x * (u x - ∫ y, u y ∂μ) ∂μ := by
      conv_lhs => rw [← withDensity_toReal_rnDeriv_eq hνμ]
      rw [integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (.of_forall fun x ↦ by
        simp only [f, ENNReal.toReal_ofReal ENNReal.toReal_nonneg, smul_eq_mul])
    simpa [hv_eq, inv_one, one_mul] using hprod_lim
  have hrhs_lim :
      Tendsto (fun n : ℕ ↦ K * Real.sqrt ((α - 1)⁻¹ * (In n ^ (-α) * ∫ x, fn n x ^ α ∂μ - 1)))
        atTop (𝓝 (K * Real.sqrt (tsallisDiv α ν μ).toReal)) := by
    have hfa_lim : Tendsto (fun n : ℕ ↦ ∫ x, fn n x ^ α ∂μ) atTop (𝓝 (∫ x, f x ^ α ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun x ↦ f x ^ α)
        (fun n ↦ ((hfn_meas n).pow_const α).aestronglyMeasurable) hfa_int
        (fun n ↦ .of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (hfn_nn n x) _)]
          exact Real.rpow_le_rpow (hfn_nn n x) (hfn_le_f n x) (by linarith))
        (.of_forall fun x ↦ (hfn_lim x).rpow_const (Or.inr (by linarith)))
    have hpow_lim : Tendsto (fun n : ℕ ↦ In n ^ (-α)) atTop (𝓝 ((1 : ℝ) ^ (-α))) :=
      hIn_lim.rpow_const (Or.inl one_ne_zero)
    have hT_eq : (tsallisDiv α ν μ).toReal = (α - 1)⁻¹ * (∫ x, f x ^ α ∂μ - 1) := by
      have heq := tsallisDiv_withDensity_of_memLp hα hf_prob hf_lp
      have hwd : μ.withDensity (fun x ↦ ENNReal.ofReal (f x)) = ν :=
        withDensity_toReal_rnDeriv_eq hνμ
      rw [hwd] at heq
      have h1_le : 1 ≤ ∫ x, f x ^ α ∂μ := by
        have hle := one_le_eLpNorm_of_probDensity hα hf_prob
        have hpow := ENNReal.toReal_mono hf_lp.eLpNorm_ne_top hle
        rw [ENNReal.toReal_one] at hpow
        have hr := Real.one_le_rpow hpow (z := α) (by linarith)
        rw [eLpNorm_toReal_rpow_eq_integral_abs_rpow (by linarith) hf_lp] at hr
        exact hr.trans_eq (integral_congr_ae (.of_forall fun x ↦ by
          dsimp only; rw [abs_of_nonneg ENNReal.toReal_nonneg]))
      rw [heq, ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hα).le)
        (sub_nonneg.mpr h1_le))]
    have hinner := (((hpow_lim.mul hfa_lim).sub_const 1).const_mul (α - 1)⁻¹).sqrt.const_mul K
    simpa [Real.one_rpow, one_mul, hT_eq] using hinner
  have hreal_bound :
      |∫ x, (u x - ∫ y, u y ∂μ) ∂ν| ≤ (K + 1) * Real.sqrt (tsallisDiv α ν μ).toReal :=
    (le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hstep).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  rw [erealIntegral_of_integrable hv_int_ν]
  have h1 : ∫ x, (u x - ∫ y, u y ∂μ) ∂ν ≤ (K + 1) * Real.sqrt (tsallisDiv α ν μ).toReal :=
    (le_abs_self _).trans hreal_bound
  have h2 : -(∫ x, (u x - ∫ y, u y ∂μ) ∂ν) ≤ (K + 1) * Real.sqrt (tsallisDiv α ν μ).toReal :=
    (neg_le_abs _).trans hreal_bound
  have hrhs_eq :
      ((ENNReal.ofReal (K + 1) * tsallisDiv α ν μ ^ (1 / 2 : ℝ) : ℝ≥0∞) : EReal) =
        (((K + 1) * Real.sqrt (tsallisDiv α ν μ).toReal : ℝ) : EReal) := by
    have henn : ENNReal.ofReal (K + 1) * tsallisDiv α ν μ ^ (1 / 2 : ℝ) =
        ENNReal.ofReal ((K + 1) * Real.sqrt (tsallisDiv α ν μ).toReal) := by
      rw [ENNReal.ofReal_mul hK1_pos.le, Real.sqrt_eq_rpow,
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
        ENNReal.ofReal_toReal hT_top]
    rw [henn, EReal.coe_ennreal_ofReal, max_eq_left (mul_nonneg hK1_pos.le (Real.sqrt_nonneg _))]
  rw [hrhs_eq]
  exact max_le (EReal.coe_le_coe_iff.mpr h1)
    (EReal.coe_neg (∫ x, (u x - ∫ y, u y ∂μ) ∂ν) ▸ EReal.coe_le_coe_iff.mpr h2)

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
private lemma LipschitzWith.min_const_dist {x₀ : E} (N : ℕ) :
    LipschitzWith 1 (fun x : E ↦ min (dist x x₀) (N : ℝ)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  have htri : |dist x x₀ - dist y x₀| ≤ dist x y := abs_dist_sub_le x y x₀
  have h1 := neg_abs_le (dist x x₀ - dist y x₀)
  have h2 := le_abs_self (dist x x₀ - dist y x₀)
  have hmin : |min (dist x x₀) (N : ℝ) - min (dist y x₀) (N : ℝ)| ≤ |dist x x₀ - dist y x₀| := by
    rw [abs_le]
    rcases le_total (dist x x₀) (N : ℝ) with hx | hx <;>
      rcases le_total (dist y x₀) (N : ℝ) with hy | hy
    · rw [min_eq_left hx, min_eq_left hy]; exact ⟨h1, h2⟩
    · rw [min_eq_left hx, min_eq_right hy]; exact ⟨by linarith, by linarith⟩
    · rw [min_eq_right hx, min_eq_left hy]; exact ⟨by linarith, by linarith⟩
    · rw [min_eq_right hx, min_eq_right hy, sub_self]; exact ⟨by simp, abs_nonneg _⟩
  exact hmin.trans htri

/-- Necessity of Lorentz-tail finiteness for a $W_1$ transport–entropy inequality: on a separable
metric space, if $\mu \in \mathcal{P}_1(E)$ satisfies `IsW1TsallisBound α μ K` for some $K \ge 0$,
then `eLorentzTail (renyiConjStar α) μ (fun x ↦ dist x x₀) ≠ ∞`. -/
theorem eLorentzTail_ne_top_of_exists_isW1TsallisBound [SecondCountableTopology E]
    {α : ℝ} (hα : 1 < α) {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (x₀ : E) (hex : ∃ K : ℝ, IsW1TsallisBound α μ K) :
    eLorentzTail (renyiConjStar α) μ (fun x ↦ dist x x₀) ≠ ∞ := by
  obtain ⟨K, hW⟩ := hex
  have hdist_meas : Measurable (fun x : E ↦ dist x x₀) :=
    (continuous_id.dist continuous_const).measurable
  have hM₁_ne_top : eMetricMoment 1 μ x₀ ≠ ∞ := by
    have h := (eMetricMoment_ne_top_iff_hasFiniteMoment one_pos (μ := μ) x₀).mpr
    rw [ENNReal.ofReal_one] at h
    exact h hμ
  have hdist_int : Integrable (fun x ↦ dist x x₀) μ := by
    have hmem : MemLp (fun x ↦ dist x x₀) 1 μ := by
      rw [memLp_iff, ← ENNReal.ofReal_one, ← eMetricMoment_def]
      exact lt_top_iff_ne_top.mpr hM₁_ne_top
    exact hmem.integrable le_rfl
  set M₁ : ℝ := metricMoment 1 μ x₀
  have hM₁_nn : 0 ≤ M₁ := metricMoment_nonneg 1 μ x₀
  have hM₁_eq : M₁ = ∫ x, dist x x₀ ∂μ := by
    simpa [Real.rpow_one] using metricMoment_eq_integral_rpow one_pos x₀ hM₁_ne_top
  let uN : ℕ → E → ℝ := fun N x ↦ min (dist x x₀) (N : ℝ)
  have huN_lip : ∀ N : ℕ, LipschitzWith 1 (uN N) := LipschitzWith.min_const_dist
  have huN_meas : ∀ N : ℕ, Measurable (uN N) := fun N ↦ (huN_lip N).continuous.measurable
  have huN_nn : ∀ N : ℕ, ∀ x : E, 0 ≤ uN N x := fun _ _ ↦ le_min dist_nonneg (Nat.cast_nonneg _)
  have huN_le_dist : ∀ N : ℕ, ∀ x : E, uN N x ≤ dist x x₀ := fun _ _ ↦ min_le_left _ _
  have huN_bdd : ∀ N : ℕ, ∀ x : E, |uN N x| ≤ (N : ℝ) := fun N x ↦ by
    rw [abs_of_nonneg (huN_nn N x)]; exact min_le_right _ _
  have huN_int : ∀ N : ℕ, Integrable (uN N) μ := fun N ↦
    Integrable.of_bound (huN_meas N).aestronglyMeasurable (N : ℝ)
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact huN_bdd N x)
  have huN_mono : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ x : E, uN m x ≤ uN n x := fun m n hmn x ↦
    min_le_min_left (dist x x₀) (Nat.cast_le.mpr hmn)
  have hcN_le : ∀ N : ℕ, |∫ y, uN N y ∂μ| ≤ M₁ := fun N ↦ by
    have h0 : 0 ≤ ∫ y, uN N y ∂μ := integral_nonneg (huN_nn N)
    rw [abs_of_nonneg h0, hM₁_eq]
    exact integral_mono (huN_int N) hdist_int (huN_le_dist N)
  have hlin : ∀ N : ℕ, IsRenyiLinearConst α μ (fun x ↦ uN N x - ∫ y, uN N y ∂μ) (K + 1) :=
    fun N ↦ isRenyiLinearConst_of_isW1TsallisBound hα measurable_edist hμ hW (huN_lip N) (huN_bdd N)
  rcases le_or_gt 2 α with hα2 | hα2
  · rw [renyiConjStar_of_two_le hα2, eLorentzTail_two_eq_eLpNorm hdist_meas.aemeasurable]
    have hsq_unif : ∀ N : ℕ, ∫ x, uN N x ^ 2 ∂μ ≤ (K + 1) ^ 2 * α + 2 * M₁ ^ 2 := fun N ↦ by
      set c := ∫ y, uN N y ∂μ
      have hsub_int : Integrable (fun x ↦ uN N x - c) μ := (huN_int N).sub (integrable_const c)
      obtain ⟨hsub_lp, hsub_sq⟩ := memLp_two_and_integral_sq_le_of_isRenyiLinearConst hα hsub_int
        (hlin N)
      have hsub2_int : Integrable (fun x ↦ (uN N x - c) ^ 2) μ := by
        simpa [Real.rpow_two, sq_abs] using
          integrable_abs_rpow_of_memLp zero_lt_two (ENNReal.ofReal_ofNat 2 ▸ hsub_lp)
      have huN2_int : Integrable (fun x ↦ uN N x ^ 2) μ :=
        Integrable.of_mem_Icc 0 ((N : ℝ) ^ 2) ((huN_meas N).pow_const 2).aemeasurable
          (.of_forall fun x ↦
            ⟨sq_nonneg _, by nlinarith [abs_le.mp (huN_bdd N x), sq_abs (uN N x)]⟩)
      have hpt : ∀ x : E, uN N x ^ 2 ≤ 2 * (uN N x - c) ^ 2 + 2 * c ^ 2 := fun x ↦ by
        nlinarith [sq_nonneg (uN N x - 2 * c)]
      have hint := (integral_mono huN2_int
        ((hsub2_int.const_mul 2).add (integrable_const (2 * c ^ 2))) hpt).trans_eq
        (integral_add (hsub2_int.const_mul 2) (integrable_const (2 * c ^ 2)))
      rw [integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hint
      have hc2_le : c ^ 2 ≤ M₁ ^ 2 := by
        rw [← sq_abs c]; exact pow_le_pow_left₀ (abs_nonneg c) (hcN_le N) 2
      linarith
    have hsup : (fun x : E ↦ ‖dist x x₀‖ₑ ^ (2 : ℝ)) =
        fun x ↦ ⨆ N : ℕ, ENNReal.ofReal (uN N x ^ 2) := by
      ext x
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg dist_nonneg,
        ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two, Real.rpow_two]
      refine le_antisymm ?_ (iSup_le fun N ↦ ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (huN_nn N x) (huN_le_dist N x) 2))
      obtain ⟨N, hN⟩ := exists_nat_ge (dist x x₀)
      have heq : uN N x = dist x x₀ := min_eq_left hN
      exact (by rw [heq] : ENNReal.ofReal (dist x x₀ ^ 2) ≤ ENNReal.ofReal (uN N x ^ 2)).trans
        (le_iSup (fun n : ℕ ↦ ENNReal.ofReal (uN n x ^ 2)) N)
    have hmono : ∀ᵐ x ∂μ, Monotone (fun N : ℕ ↦ ENNReal.ofReal (uN N x ^ 2)) :=
      .of_forall fun x m n hmn ↦ ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (huN_nn m x) (huN_mono hmn x) 2)
    have hlint_le : ∫⁻ x, ‖dist x x₀‖ₑ ^ (2 : ℝ) ∂μ ≤
        ENNReal.ofReal ((K + 1) ^ 2 * α + 2 * M₁ ^ 2) := by
      rw [hsup, lintegral_iSup' (fun N ↦ ((huN_meas N).pow_const 2).ennreal_ofReal.aemeasurable)
        hmono]
      refine iSup_le fun N ↦ ?_
      have huN2_int : Integrable (fun x ↦ uN N x ^ 2) μ :=
        Integrable.of_mem_Icc 0 ((N : ℝ) ^ 2) ((huN_meas N).pow_const 2).aemeasurable
          (.of_forall fun x ↦
            ⟨sq_nonneg _, by nlinarith [abs_le.mp (huN_bdd N x), sq_abs (uN N x)]⟩)
      rw [← ofReal_integral_eq_lintegral_ofReal huN2_int (.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hsq_unif N)
    exact ((eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero (by norm_num)
      hdist_meas.aestronglyMeasurable).mpr (by
        rw [ENNReal.toReal_ofNat]
        exact hlint_le.trans_lt ENNReal.ofReal_lt_top)).ne
  · have hα_le2 : α ≤ 2 := hα2.le
    set β := renyiConj α
    have hβ2 : 2 ≤ β := (two_le_renyiConj_iff hα).mpr hα_le2
    have hβ0 : 0 < β := by linarith
    have h2β : 0 < 2 * β - 2 := by linarith
    rw [renyiConjStar_of_le_two hα hα_le2]
    let B : ℝ := 4 * β ^ β * (K + 1)
    have hB_nn : 0 ≤ B := by
      have hK1 : 0 ≤ K + 1 := by linarith [hW.1]
      dsimp only [B]; positivity
    let C₁ : ℝ := (2 * M₁) ^ (β - 2) * 2 ^ (β - 1) * (2 * B ^ β + M₁ ^ β) +
      2 ^ (2 * β - 2) * B ^ (2 * β - 2)
    have hC₁_nn : 0 ≤ C₁ := by dsimp only [C₁]; positivity
    have hadd_rhs : ∀ A : ℝ, A ≤ (2 * M₁) ^ (β - 2) * 2 ^ (β - 1) * (2 * B ^ β + M₁ ^ β) ∨
        A ≤ 2 ^ (2 * β - 2) * B ^ (2 * β - 2) → ENNReal.ofReal A ≤ ENNReal.ofReal C₁ :=
      fun A hdisj ↦ by
        refine ENNReal.ofReal_le_ofReal ?_
        rcases hdisj with h1 | h2
        · dsimp only [C₁]; linarith [mul_nonneg (Real.rpow_nonneg zero_le_two (2 * β - 2))
            (Real.rpow_nonneg hB_nn (2 * β - 2))]
        · dsimp only [C₁]; linarith [mul_nonneg (mul_nonneg (Real.rpow_nonneg
            (mul_nonneg zero_le_two hM₁_nn) (β - 2)) (Real.rpow_nonneg zero_le_two (β - 1)))
            (add_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hB_nn β))
              (Real.rpow_nonneg hM₁_nn β))]
    have hunif_N : ∀ N : ℕ, ∀ r : ℝ, 0 < r →
        ENNReal.ofReal (r ^ (β - 2)) *
          ∫⁻ x in {x | r ≤ uN N x}, ENNReal.ofReal (uN N x ^ β) ∂μ ≤ ENNReal.ofReal C₁ := by
      intro N r hr
      set c := ∫ y, uN N y ∂μ
      let v := fun x ↦ uN N x - c
      have hv_meas : Measurable v := (huN_meas N).sub measurable_const
      have hv_int : Integrable v μ := (huN_int N).sub (integrable_const c)
      have hv_fin : eLorentzTail β μ v ≠ ∞ :=
        eLorentzTail_ne_top_of_isRenyiLinearConst_of_le_two hα hα_le2 hv_int (hlin N)
      have hv_nn : 0 ≤ lorentzTail β μ v := by
        rw [lorentzTail_def]; exact ENNReal.toReal_nonneg
      have hv_le_B : lorentzTail β μ v ≤ B := by
        have hlow := lorentzTail_le_of_isRenyiLinearConst_of_le_two hα hα_le2 hv_int (hlin N)
        have hmul := mul_le_mul_of_nonneg_left hlow (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
          (Real.rpow_nonneg hβ0.le β))
        have hid : 4 * β ^ β * (1 / 4 * β ^ (-β) * lorentzTail β μ v) = lorentzTail β μ v := by
          have hinv : β ^ β * β ^ (-β) = 1 := by
            rw [← Real.rpow_add hβ0, add_neg_cancel, Real.rpow_zero]
          calc 4 * β ^ β * (1 / 4 * β ^ (-β) * lorentzTail β μ v)
              = (β ^ β * β ^ (-β)) * lorentzTail β μ v := by ring
            _ = lorentzTail β μ v := by rw [hinv, one_mul]
        rw [hid] at hmul
        exact hmul
      have hv_pow_le : eLorentzTailPow β μ v ≤ ENNReal.ofReal (B ^ (2 * β - 2)) := by
        have hpow_eq : eLorentzTailPow β μ v =
            ENNReal.ofReal (lorentzTail β μ v ^ (2 * β - 2)) := by
          have hrw : eLorentzTailPow β μ v = eLorentzTail β μ v ^ (2 * β - 2) := by
            rw [eLorentzTail_def, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ h2β.ne',
              ENNReal.rpow_one]
          rw [hrw, ← ENNReal.ofReal_toReal hv_fin,
            ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg h2β.le, ← lorentzTail_def]
        rw [hpow_eq]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hv_nn hv_le_B h2β.le)
      have hv_mom : ∫ x, |v x| ^ β ∂μ ≤ 2 * B ^ β :=
        (integral_rpow_le_two_mul_lorentzTail hβ2 hv_int.aemeasurable hv_fin).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv_nn hv_le_B hβ0.le) zero_le_two)
      have huN_lp : MemLp (uN N) (ENNReal.ofReal β) μ :=
        MemLp.of_bound (huN_meas N).aestronglyMeasurable (N : ℝ)
          (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact huN_bdd N x)
      have huN_int_β : Integrable (fun x ↦ uN N x ^ β) μ :=
        (integrable_abs_rpow_of_memLp hβ0 huN_lp).congr
          (.of_forall fun x ↦ by dsimp only; rw [abs_of_nonneg (huN_nn N x)])
      have hv_int_β : Integrable (fun x ↦ |v x| ^ β) μ :=
        integrable_abs_rpow_of_memLp hβ0
          (memLp_of_eLorentzTail_ne_top hβ2 hv_int.aemeasurable hv_fin)
      have hc_abs : |c| ≤ M₁ := hcN_le N
      have huN_le_vc : ∀ x : E, uN N x ≤ |v x| + M₁ := fun x ↦ by
        calc uN N x = (uN N x - c) + c := by ring
          _ ≤ |v x| + |c| := add_le_add (le_abs_self _) (le_abs_self _)
          _ ≤ |v x| + M₁ := add_le_add_right hc_abs |v x|
      rcases le_or_gt r (2 * M₁) with hr_le | hr_gt
      · have huN_mom : ∫ x, uN N x ^ β ∂μ ≤ 2 ^ (β - 1) * (2 * B ^ β + M₁ ^ β) := by
          have hpt : ∀ x, uN N x ^ β ≤ 2 ^ (β - 1) * (|v x| ^ β + M₁ ^ β) := fun x ↦
            (Real.rpow_le_rpow (huN_nn N x) (huN_le_vc x) hβ0.le).trans
              (real_add_rpow_le_two_rpow (by linarith) (abs_nonneg _) hM₁_nn)
          calc ∫ x, uN N x ^ β ∂μ
              ≤ ∫ x, 2 ^ (β - 1) * (|v x| ^ β + M₁ ^ β) ∂μ :=
                integral_mono huN_int_β ((hv_int_β.add (integrable_const _)).const_mul _) hpt
            _ = 2 ^ (β - 1) * ((∫ x, |v x| ^ β ∂μ) + M₁ ^ β) := by
                rw [integral_const_mul, integral_add hv_int_β (integrable_const _), integral_const,
                  probReal_univ, smul_eq_mul, one_mul]
            _ ≤ 2 ^ (β - 1) * (2 * B ^ β + M₁ ^ β) := by gcongr
        have hsub_le : ENNReal.ofReal (r ^ (β - 2)) *
            ∫⁻ x in {x | r ≤ uN N x}, ENNReal.ofReal (uN N x ^ β) ∂μ ≤
            ENNReal.ofReal (r ^ (β - 2) * ∫ x, uN N x ^ β ∂μ) := by
          calc ENNReal.ofReal (r ^ (β - 2)) *
                ∫⁻ x in {x | r ≤ uN N x}, ENNReal.ofReal (uN N x ^ β) ∂μ
              ≤ ENNReal.ofReal (r ^ (β - 2)) * ∫⁻ x, ENNReal.ofReal (uN N x ^ β) ∂μ :=
                mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le
            _ = ENNReal.ofReal (r ^ (β - 2) * ∫ x, uN N x ^ β ∂μ) := by
                rw [← ofReal_integral_eq_lintegral_ofReal huN_int_β
                  (.of_forall fun _ ↦ Real.rpow_nonneg (huN_nn N _) _),
                  ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
        refine hsub_le.trans (hadd_rhs _ (Or.inl ?_))
        have hrpow_le : r ^ (β - 2) ≤ (2 * M₁) ^ (β - 2) :=
          Real.rpow_le_rpow hr.le hr_le (sub_nonneg.mpr hβ2)
        rw [mul_assoc ((2 * M₁) ^ (β - 2))]
        exact mul_le_mul hrpow_le huN_mom
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (huN_nn N _) _)
          (Real.rpow_nonneg (mul_nonneg zero_le_two hM₁_nn) _)
      · have hr2_pos : 0 < r / 2 := half_pos hr
        have hS_sub : {x : E | r ≤ uN N x} ⊆ {x : E | r / 2 ≤ |v x|} := fun x hx ↦ by
          simp only [Set.mem_ofPred_eq] at hx ⊢
          linarith [huN_le_vc x]
        have hpt_set : ∀ x ∈ {x : E | r ≤ uN N x},
            ENNReal.ofReal (uN N x ^ β) ≤ ENNReal.ofReal (2 ^ β * |v x| ^ β) := fun x hx ↦ by
          simp only [Set.mem_ofPred_eq] at hx
          have h2v : uN N x ≤ 2 * |v x| := by linarith [huN_le_vc x]
          rw [← Real.mul_rpow zero_le_two (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (huN_nn N x) h2v hβ0.le)
        have hS_meas_N : MeasurableSet {x : E | r ≤ uN N x} :=
          measurableSet_le measurable_const (huN_meas N)
        have h1 : ∫⁻ x in {x | r ≤ uN N x}, ENNReal.ofReal (uN N x ^ β) ∂μ ≤
            ENNReal.ofReal (2 ^ β) *
              ∫⁻ x in {x | r / 2 ≤ |v x|}, ENNReal.ofReal (|v x| ^ β) ∂μ := by
          calc ∫⁻ x in {x | r ≤ uN N x}, ENNReal.ofReal (uN N x ^ β) ∂μ
              ≤ ∫⁻ x in {x | r ≤ uN N x}, ENNReal.ofReal (2 ^ β * |v x| ^ β) ∂μ :=
                setLIntegral_mono' hS_meas_N hpt_set
            _ = ∫⁻ x in {x | r ≤ uN N x},
                  ENNReal.ofReal (2 ^ β) * ENNReal.ofReal (|v x| ^ β) ∂μ :=
                lintegral_congr fun x ↦ ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two β)
            _ ≤ ∫⁻ x in {x | r / 2 ≤ |v x|},
                  ENNReal.ofReal (2 ^ β) * ENNReal.ofReal (|v x| ^ β) ∂μ :=
                lintegral_mono_set (μ := μ) hS_sub
            _ = ENNReal.ofReal (2 ^ β) *
                  ∫⁻ x in {x | r / 2 ≤ |v x|}, ENNReal.ofReal (|v x| ^ β) ∂μ :=
                lintegral_const_mul _ (((continuous_abs.measurable.comp
                  hv_meas).pow_const β).ennreal_ofReal)
        have hr_eq : r ^ (β - 2) = 2 ^ (β - 2) * (r / 2) ^ (β - 2) := by
          rw [← Real.mul_rpow zero_le_two hr2_pos.le]; congr 1; ring
        have htail := (setLIntegral_rpow_le_eLorentzTailPow β μ v hr2_pos).trans hv_pow_le
        have hbound : ENNReal.ofReal (r ^ (β - 2)) *
            ∫⁻ x in {x | r ≤ uN N x}, ENNReal.ofReal (uN N x ^ β) ∂μ ≤
            ENNReal.ofReal (2 ^ (2 * β - 2) * B ^ (2 * β - 2)) := by
          calc ENNReal.ofReal (r ^ (β - 2)) *
                ∫⁻ x in {x | r ≤ uN N x}, ENNReal.ofReal (uN N x ^ β) ∂μ
              ≤ ENNReal.ofReal (2 ^ (β - 2) * (r / 2) ^ (β - 2)) *
                  (ENNReal.ofReal (2 ^ β) *
                    ∫⁻ x in {x | r / 2 ≤ |v x|}, ENNReal.ofReal (|v x| ^ β) ∂μ) := by
                rw [hr_eq]; exact mul_le_mul_of_nonneg_left h1 zero_le
            _ = ENNReal.ofReal (2 ^ (β - 2)) * ENNReal.ofReal (2 ^ β) *
                  (ENNReal.ofReal ((r / 2) ^ (β - 2)) *
                    ∫⁻ x in {x | r / 2 ≤ |v x|}, ENNReal.ofReal (|v x| ^ β) ∂μ) := by
                rw [ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]; ring
            _ ≤ ENNReal.ofReal (2 ^ (β - 2)) * ENNReal.ofReal (2 ^ β) *
                  ENNReal.ofReal (B ^ (2 * β - 2)) := by gcongr
            _ = ENNReal.ofReal (2 ^ (2 * β - 2) * B ^ (2 * β - 2)) := by
                rw [← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
                  ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg zero_le_two _)
                    (Real.rpow_nonneg zero_le_two _)),
                  ← Real.rpow_add two_pos, show β - 2 + β = 2 * β - 2 by ring]
        exact hbound.trans (hadd_rhs _ (Or.inr le_rfl))
    have hpow_le : eLorentzTailPow β μ (fun x ↦ dist x x₀) ≤ ENNReal.ofReal C₁ := by
      rw [eLorentzTailPow_def]
      refine iSup₂_le fun r hr ↦ ?_
      let gN : ℕ → E → ℝ≥0∞ := fun N ↦
        {x | r ≤ uN N x}.indicator (fun x ↦ ENNReal.ofReal (uN N x ^ β))
      let g : E → ℝ≥0∞ :=
        {x | r ≤ |dist x x₀|}.indicator (fun x ↦ ENNReal.ofReal (|dist x x₀| ^ β))
      have hgN_meas : ∀ N : ℕ, AEMeasurable (gN N) μ := fun N ↦
        ((huN_meas N).pow_const β).ennreal_ofReal.aemeasurable.indicator
          (measurableSet_le measurable_const (huN_meas N))
      have hgN_mono : ∀ᵐ x ∂μ, Monotone (fun N : ℕ ↦ gN N x) :=
        .of_forall fun x m n hmn ↦ by
          dsimp only [gN]
          by_cases hxm : x ∈ {y | r ≤ uN m y}
          · have hxn : x ∈ {y | r ≤ uN n y} := hxm.trans (huN_mono hmn x)
            rw [Set.indicator_of_mem hxm, Set.indicator_of_mem hxn]
            exact ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow (huN_nn m x) (huN_mono hmn x) hβ0.le)
          · rw [Set.indicator_of_notMem hxm]; exact zero_le
      have hg_sup : g = fun x ↦ ⨆ N : ℕ, gN N x := by
        ext x
        refine le_antisymm ?_ (iSup_le fun N ↦ ?_)
        · dsimp only [g]
          by_cases hx : x ∈ {y | r ≤ |dist y x₀|}
          · rw [Set.indicator_of_mem hx, abs_of_nonneg dist_nonneg]
            obtain ⟨N, hN⟩ := exists_nat_ge (dist x x₀)
            have heq : uN N x = dist x x₀ := min_eq_left hN
            have hmem : x ∈ {y | r ≤ uN N y} := by
              simp only [Set.mem_ofPred_eq] at hx ⊢
              rw [heq]; rwa [abs_of_nonneg dist_nonneg] at hx
            exact (by dsimp only [gN]; rw [Set.indicator_of_mem hmem, heq] :
              ENNReal.ofReal (dist x x₀ ^ β) ≤ gN N x).trans (le_iSup (fun n : ℕ ↦ gN n x) N)
          · rw [Set.indicator_of_notMem hx]; exact zero_le
        · dsimp only [gN, g]
          by_cases hx : x ∈ {y | r ≤ uN N y}
          · have hxd : x ∈ {y | r ≤ |dist y x₀|} := by
              simp only [Set.mem_ofPred_eq] at hx ⊢
              rw [abs_of_nonneg dist_nonneg]
              exact hx.trans (huN_le_dist N x)
            rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxd, abs_of_nonneg dist_nonneg]
            exact ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow (huN_nn N x) (huN_le_dist N x) hβ0.le)
          · rw [Set.indicator_of_notMem hx]; exact zero_le
      have hS_null : NullMeasurableSet {x : E | r ≤ |dist x x₀|} μ :=
        (measurableSet_le measurable_const
          (continuous_abs.measurable.comp hdist_meas)).nullMeasurableSet
      have hS_null_N : ∀ N : ℕ, NullMeasurableSet {x : E | r ≤ uN N x} μ := fun N ↦
        (measurableSet_le measurable_const (huN_meas N)).nullMeasurableSet
      rw [← lintegral_indicator₀ hS_null]
      change ENNReal.ofReal (r ^ (β - 2)) * ∫⁻ x, g x ∂μ ≤ ENNReal.ofReal C₁
      rw [congrArg (fun f : E → ℝ≥0∞ ↦ ∫⁻ x, f x ∂μ) hg_sup,
        lintegral_iSup' hgN_meas hgN_mono, ENNReal.mul_iSup]
      refine iSup_le fun N ↦ ?_
      rw [lintegral_indicator₀ (hS_null_N N)]
      exact hunif_N N r hr
    rw [eLorentzTail_def]
    exact ((ENNReal.rpow_le_rpow hpow_le (by positivity)).trans_lt
      (by
        rw [ENNReal.ofReal_rpow_of_nonneg hC₁_nn (by positivity)]
        exact ENNReal.ofReal_lt_top)).ne

/-- Characterization of $W_1$ Rényi-power transport–entropy inequalities: for $\alpha > 1$, a
separable standard Borel metric probability measure $\mu \in \mathcal{P}_1(E)$, and any $x_0 \in E$,
there exists $K \ge 0$ such that `IsW1TsallisBound α μ K` iff
`eLorentzTail (renyiConjStar α) μ (dist · x₀) ≠ ∞`. -/
theorem exists_isW1TsallisBound_iff_eLorentzTail_ne_top [SecondCountableTopology E]
    [StandardBorelSpace E] {α : ℝ} (hα : 1 < α) {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (x₀ : E) :
    (∃ K : ℝ, IsW1TsallisBound α μ K) ↔
      eLorentzTail (renyiConjStar α) μ (fun x ↦ dist x x₀) ≠ ∞ :=
  ⟨eLorentzTail_ne_top_of_exists_isW1TsallisBound hα hμ x₀,
    exists_isW1TsallisBound_of_eLorentzTail_ne_top hα hμ x₀⟩

/-- Metric-moment sufficiency for $W_1$ Rényi-power transport–entropy inequalities: if $\alpha > 1$
and $M_{2\beta^* - 2}(\mu, x_0) < \infty$ on a separable standard Borel metric probability space,
then `∃ K, IsW1TsallisBound α μ K`. -/
theorem exists_isW1TsallisBound_of_eMetricMoment_ne_top [SecondCountableTopology E]
    [StandardBorelSpace E] {α : ℝ} (hα : 1 < α) {μ : Measure E} [IsProbabilityMeasure μ]
    (x₀ : E) (hfin : eMetricMoment (2 * renyiConjStar α - 2) μ x₀ ≠ ∞) :
    ∃ K : ℝ, IsW1TsallisBound α μ K := by
  have hdist_meas : Measurable (fun x : E ↦ dist x x₀) :=
    (continuous_id.dist continuous_const).measurable
  have h2_le : 2 ≤ 2 * renyiConjStar α - 2 := by linarith [two_le_renyiConjStar hα]
  have hmem_p : MemLp (fun x ↦ dist x x₀) (ENNReal.ofReal (2 * renyiConjStar α - 2)) μ := by
    rw [memLp_iff, ← eMetricMoment_def]
    exact lt_top_iff_ne_top.mpr hfin
  have hmem_1 : MemLp (fun x ↦ dist x x₀) 1 μ := by
    refine hmem_p.mono_exponent ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hM₁_ne_top : eMetricMoment 1 μ x₀ ≠ ∞ := by
    rw [eMetricMoment_def, ENNReal.ofReal_one]
    exact hmem_1.eLpNorm_ne_top
  have hμ : TauCeti.HasFiniteMoment 1 μ := by
    have h := (eMetricMoment_ne_top_iff_hasFiniteMoment one_pos (μ := μ) x₀).mp
    rw [ENNReal.ofReal_one] at h
    exact h hM₁_ne_top
  have htail : eLorentzTail (renyiConjStar α) μ (fun x ↦ dist x x₀) ≠ ∞ :=
    ((eLorentzTail_le_eLpNorm (two_le_renyiConjStar hα) hdist_meas.aemeasurable).trans_lt
      (by rw [← eMetricMoment_def]; exact lt_top_iff_ne_top.mpr hfin)).ne
  exact exists_isW1TsallisBound_of_eLorentzTail_ne_top hα hμ x₀ htail

end W1Characterization

end Papers.arxiv_2510_26002
