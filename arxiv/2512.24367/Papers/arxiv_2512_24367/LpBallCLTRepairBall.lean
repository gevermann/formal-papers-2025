module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Alonso-Gutiérrez, Javier Martín
   Goñi, Joscha Prochno, "Limit theorems for the distance between two random points in
   $l_p^n$-balls", arXiv:2512.24367, https://arxiv.org/abs/2512.24367v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24367.Defs
public import Papers.arxiv_2512_24367.GeneralizedGaussian
public import Papers.arxiv_2512_24367.LpBallCLT
public import Papers.arxiv_2512_24367.LpBallCLTRepair
public import Papers.arxiv_2512_24367.LpBallCLTRepair5D
public import Papers.arxiv_2512_24367.Preliminaries
public import Papers.arxiv_2512_24367.SchechtmanZinn

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.StrongLaw

/-!
# Central Limit Theorem for the Solid Ball $B_p^{n+1}$

Formalization of the solid-ball case of Theorem `Thm:CLTforlpballs` (`20261026_distance.tex`,
`arXiv:2512.24367v2`, Section 1.1, lines 182–195, and Section 4.1, lines 818–940): asymptotic
equivalence between the solid-ball distance
$\sqrt{n+1}(\mathrm{dist}_p(U^{1/(n+1)} X, U'^{1/(n+1)} Y) - c_p)$ and its boundary counterpart via
the Schechtman–Zinn solid-ball coupling (`clt_lpBall_corrected`, where `cltVarianceCorrected p` is
definitionally `cltVariance p`).

## Main declarations

- `Papers.arxiv_2512_24367.clt_lpBall_corrected`.

## Source correspondence

- `20261026_distance.tex` (`arXiv:2512.24367v2`):
  - Section 1.1, Theorem `Thm:CLTforlpballs` (lines 182–195) and Section 4.1 (lines 818–940):
    `clt_lpBall_corrected`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2512_24367

private lemma ae_tendsto_l2Norm_fst {p : ℝ} (hp : 1 ≤ p) :
    ∀ᵐ ω ∂genGaussianPairSeqMeasure p,
      Tendsto (fun n : ℕ ↦
        (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ω i).1| ^ 2) ^ (1 / 2 : ℝ)))
        atTop (nhds (p ^ (1 / p) * Real.sqrt (momentRatio p 2))) := by
  have hp0 : 0 < p := by linarith
  have hm2 : 0 < momentRatio p 2 := momentRatio_pos hp (by norm_num)
  have hm_pos : 0 < p ^ (2 / p) * momentRatio p 2 := mul_pos (Real.rpow_pos_of_pos hp0 _) hm2
  have : IsProbabilityMeasure (genGaussianMeasure p) := isProbabilityMeasure_genGaussianMeasure hp
  let ν := (genGaussianMeasure p).prod (genGaussianMeasure p)
  have hint : Integrable (fun q : ℝ × ℝ ↦ |q.1| ^ (2 : ℝ)) ν :=
    (integrable_abs_rpow_genGaussian hp (by norm_num)).comp_fst (ν := genGaussianMeasure p)
  have hmean : ∫ q : ℝ × ℝ, |q.1| ^ (2 : ℝ) ∂ν = p ^ (2 / p) * momentRatio p 2 := by
    dsimp only [ν]
    have hmul : ∫ q : ℝ × ℝ, |q.1| ^ (2 : ℝ) * (1 : ℝ)
        ∂((genGaussianMeasure p).prod (genGaussianMeasure p)) =
        (∫ x : ℝ, |x| ^ (2 : ℝ) ∂genGaussianMeasure p) * (∫ _ : ℝ, (1 : ℝ) ∂genGaussianMeasure p) :=
      integral_prod_mul (μ := genGaussianMeasure p) (ν := genGaussianMeasure p)
        (fun x : ℝ ↦ |x| ^ (2 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ))
    simp only [mul_one, integral_const, probReal_univ, one_smul,
      integral_abs_rpow_genGaussian hp (α := 2) (by norm_num)] at hmul
    exact hmul
  have hslln : ∀ᵐ ω ∂genGaussianPairSeqMeasure p,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, |(ω i).1| ^ (2 : ℝ))
        atTop (nhds (p ^ (2 / p) * momentRatio p 2)) := by
    rw [genGaussianPairSeqMeasure_def, ← hmean]
    exact TauCeti.Probability.strong_law_ae_infinitePi ν hint
  have hlim_eq : (p ^ (2 / p) * momentRatio p 2) ^ (1 / 2 : ℝ) =
      p ^ (1 / p) * Real.sqrt (momentRatio p 2) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hp0.le _) hm2.le, ← Real.rpow_mul hp0.le,
      ← Real.sqrt_eq_rpow]
    congr 2; ring
  filter_upwards [hslln] with ω hω
  rw [← hlim_eq]
  exact (((hω.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
    simp [smul_eq_mul]).rpow_const (Or.inl hm_pos.ne'))

private lemma rpow_mul_norm_radialProj_eq {p : ℝ} (hp : 0 < p) (n : ℕ) (x : ℕ → ℝ)
    (hx : 0 < (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |x i| ^ p) ^ (1 / p))) :
    (n + 1 : ℝ) ^ (1 / p - 1 / 2) *
        ‖radialProj p (WithLp.toLp 2 (fun i : Fin (n + 1) ↦ x i.1))‖ =
      (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |x i| ^ p) ^ (1 / p))⁻¹ *
        (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |x i| ^ 2) ^ (1 / 2 : ℝ)) := by
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  have hG_eq : lpNorm p (WithLp.toLp 2 (fun i : Fin (n + 1) ↦ x i.1)) = (n + 1 : ℝ) ^ (1 / p) *
      (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |x i| ^ p) ^ (1 / p)) :=
    lpNorm_genGaussianVec_eq hp n x
  have hG_pos : 0 < lpNorm p (WithLp.toLp 2 (fun i : Fin (n + 1) ↦ x i.1)) := by
    rw [hG_eq]; exact mul_pos (Real.rpow_pos_of_pos hn0 _) hx
  have h1 : (lpNorm p (WithLp.toLp 2 (fun i : Fin (n + 1) ↦ x i.1)))⁻¹ =
      (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |x i| ^ p) ^ (1 / p))⁻¹ *
        (n + 1 : ℝ) ^ (-(1 / p)) := by
    rw [hG_eq, mul_inv_rev, ← Real.rpow_neg hn0.le]
  have h2 : ‖WithLp.toLp 2 (fun i : Fin (n + 1) ↦ x i.1)‖ =
      (∑ i ∈ Finset.range (n + 1), |x i| ^ 2) ^ (1 / 2 : ℝ) := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_rpow]
    dsimp only [WithLp.ofLp_toLp]; simp_rw [Real.norm_eq_abs]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ |x k| ^ 2) (n + 1)]
  have h3 : (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |x i| ^ 2) ^ (1 / 2 : ℝ)) =
      (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
        (∑ i ∈ Finset.range (n + 1), |x i| ^ 2) ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (inv_nonneg.mpr hn0.le) (by positivity), Real.inv_rpow hn0.le,
      ← Real.rpow_neg hn0.le]
  have hexp : (n + 1 : ℝ) ^ (1 / p - 1 / 2) * (n + 1 : ℝ) ^ (-(1 / p)) =
      (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hn0]; congr 1; ring
  rw [radialProj_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hG_pos.le), h1, h2, h3]
  calc
    (n + 1 : ℝ) ^ (1 / p - 1 / 2) *
        ((((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |x i| ^ p) ^ (1 / p))⁻¹ *
          (n + 1 : ℝ) ^ (-(1 / p)) *
          (∑ i ∈ Finset.range (n + 1), |x i| ^ 2) ^ (1 / 2 : ℝ))
        = (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |x i| ^ p) ^ (1 / p))⁻¹ *
            (((n + 1 : ℝ) ^ (1 / p - 1 / 2) * (n + 1 : ℝ) ^ (-(1 / p))) *
              (∑ i ∈ Finset.range (n + 1), |x i| ^ 2) ^ (1 / 2 : ℝ)) := by ring
    _ = _ := by rw [hexp]

private theorem clt_lpBall_coupling_aux {p : ℝ} (hp : 1 ≤ p) (μ₀ : ℝ) (hμ₀ : μ₀ = cltMean p)
    (v : ℝ≥0) (hv : (v : ℝ) = cltVarianceCorrected p) :
    @TendstoInDistribution ℕ ℝ ℝ (fun _ : ℕ ↦ (ℝ × ℝ) × (ℕ → ℝ × ℝ)) _ _ _ _ _
      (fun (n : ℕ) (ξ : (ℝ × ℝ) × (ℕ → ℝ × ℝ)) ↦
        Real.sqrt (n + 1 : ℝ) *
          (normDist p (n + 1)
            ((ξ.1.1 ^ ((n + 1 : ℝ)⁻¹)) • radialProj p (genGaussianVecFst n ξ.2))
            ((ξ.1.2 ^ ((n + 1 : ℝ)⁻¹)) • radialProj p (genGaussianVecSnd n ξ.2)) - μ₀))
      atTop id (fun _ : ℕ ↦ ballCouplingMeasure p)
      (fun _ ↦ isProbabilityMeasure_ballCouplingMeasure hp)
      (gaussianReal 0 v) (instIsProbabilityMeasureGaussianReal 0 v) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have : IsProbabilityMeasure (genGaussianPairSeqMeasure p) :=
    isProbabilityMeasure_genGaussianPairSeqMeasure hp
  have : IsProbabilityMeasure (ballCouplingMeasure p) :=
    isProbabilityMeasure_ballCouplingMeasure hp
  have : IsProbabilityMeasure (gaussianReal 0 v) := instIsProbabilityMeasureGaussianReal 0 v
  let S (n : ℕ) (ξ : (ℝ × ℝ) × (ℕ → ℝ × ℝ)) : ℝ :=
    Real.sqrt (n + 1 : ℝ) *
      (normDist p (n + 1) (radialProj p (genGaussianVecFst n ξ.2))
        (radialProj p (genGaussianVecSnd n ξ.2)) - μ₀)
  let B (n : ℕ) (ξ : (ℝ × ℝ) × (ℕ → ℝ × ℝ)) : ℝ :=
    Real.sqrt (n + 1 : ℝ) *
      (normDist p (n + 1)
        ((ξ.1.1 ^ ((n + 1 : ℝ)⁻¹)) • radialProj p (genGaussianVecFst n ξ.2))
        ((ξ.1.2 ^ ((n + 1 : ℝ)⁻¹)) • radialProj p (genGaussianVecSnd n ξ.2)) - μ₀)
  have hS_meas (n : ℕ) : Measurable (S n) := by
    simp_rw [S, normDist_def]
    exact measurable_const.mul ((measurable_const.mul
      (((measurable_radialProj p (n + 1)).comp
        (measurable_fst.comp ((measurable_genGaussianVecPair5 n).comp measurable_snd))).sub
        ((measurable_radialProj p (n + 1)).comp
          (measurable_snd.comp
            ((measurable_genGaussianVecPair5 n).comp measurable_snd)))).norm).sub_const _)
  have hB_meas (n : ℕ) : Measurable (B n) := by
    simp_rw [B, normDist_def]
    exact measurable_const.mul ((measurable_const.mul
      ((((measurable_fst.comp measurable_fst).pow_const _).smul
        ((measurable_radialProj p (n + 1)).comp
          (measurable_fst.comp ((measurable_genGaussianVecPair5 n).comp measurable_snd)))).sub
        (((measurable_snd.comp measurable_fst).pow_const _).smul
          ((measurable_radialProj p (n + 1)).comp
            (measurable_snd.comp
              ((measurable_genGaussianVecPair5 n).comp
                measurable_snd))))).norm).sub_const _)
  have hS_clt :
      TendstoInDistribution S atTop (id : ℝ → ℝ) (fun _ : ℕ ↦ ballCouplingMeasure p)
        (gaussianReal 0 v) := by
    let S₀ (n : ℕ) (ω : ℕ → ℝ × ℝ) : ℝ :=
      Real.sqrt (n + 1 : ℝ) *
        (normDist p (n + 1) (radialProj p (genGaussianVecFst n ω))
          (radialProj p (genGaussianVecSnd n ω)) - μ₀)
    have hS₀_meas (n : ℕ) : Measurable (S₀ n) := by
      simp_rw [S₀, normDist_def]
      exact measurable_const.mul ((measurable_const.mul
        (((measurable_radialProj p (n + 1)).comp
          (measurable_fst.comp (measurable_genGaussianVecPair5 n))).sub
          ((measurable_radialProj p (n + 1)).comp
            (measurable_snd.comp (measurable_genGaussianVecPair5 n)))).norm).sub_const _)
    have hseq_eq :
        (fun n ↦ (⟨(ballCouplingMeasure p).map (S n), inferInstance⟩ : ProbabilityMeasure ℝ)) =
        fun n ↦ ⟨(genGaussianPairSeqMeasure p).map (S₀ n), inferInstance⟩ := by
      ext1 n
      have hmap : (ballCouplingMeasure p).map (S n) = (genGaussianPairSeqMeasure p).map (S₀ n) := by
        have hcomp : S n = S₀ n ∘ Prod.snd := rfl
        rw [hcomp, ← Measure.map_map (hS₀_meas n) measurable_snd, ballCouplingMeasure_def,
          Measure.map_snd_prod, measure_univ, one_smul]
      exact ProbabilityMeasure.toMeasure_injective hmap
    refine ⟨fun n ↦ (hS_meas n).aemeasurable, aemeasurable_id, ?_⟩
    rw [hseq_eq]
    exact (clt_lpSphere_coupling_aux hp μ₀ hμ₀ v hv).tendsto
  have hae_u : ∀ᵐ ξ ∂ballCouplingMeasure p,
      ξ.1.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ ξ.1.2 ∈ Set.Ioc (0 : ℝ) 1 := by
    have hae1 : ∀ᵐ u ∂TauCeti.Probability.uniformMeasure 0 1, u ∈ Set.Ioc (0 : ℝ) 1 :=
      TauCeti.Probability.ae_mem_Ioc_uniformMeasure
    rw [ballCouplingMeasure_def]
    have hq_outer : QuasiMeasurePreserving Prod.fst
        (((TauCeti.Probability.uniformMeasure 0 1).prod
          (TauCeti.Probability.uniformMeasure 0 1)).prod (genGaussianPairSeqMeasure p))
        ((TauCeti.Probability.uniformMeasure 0 1).prod (TauCeti.Probability.uniformMeasure 0 1)) :=
      ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
    have hq_fst : QuasiMeasurePreserving Prod.fst
        ((TauCeti.Probability.uniformMeasure 0 1).prod (TauCeti.Probability.uniformMeasure 0 1))
        (TauCeti.Probability.uniformMeasure 0 1) :=
      ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
    have hq_snd : QuasiMeasurePreserving Prod.snd
        ((TauCeti.Probability.uniformMeasure 0 1).prod (TauCeti.Probability.uniformMeasure 0 1))
        (TauCeti.Probability.uniformMeasure 0 1) :=
      ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
    exact hq_outer.ae ((hq_fst.ae hae1).and (hq_snd.ae hae1))
  have hae_seq : ∀ᵐ ξ ∂ballCouplingMeasure p,
      Tendsto (fun n : ℕ ↦
        (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ξ.2 i).1| ^ p) ^ (1 / p)))
        atTop (nhds 1) ∧
      Tendsto (fun n : ℕ ↦
        (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ξ.2 i).2| ^ p) ^ (1 / p)))
        atTop (nhds 1) ∧
      Tendsto (fun n : ℕ ↦
        (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ξ.2 i).1| ^ 2) ^ (1 / 2 : ℝ)))
        atTop (nhds (p ^ (1 / p) * Real.sqrt (momentRatio p 2))) ∧
      Tendsto (fun n : ℕ ↦
        (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ξ.2 i).2| ^ 2) ^ (1 / 2 : ℝ)))
        atTop (nhds (p ^ (1 / p) * Real.sqrt (momentRatio p 2))) := by
    rw [ballCouplingMeasure_def]
    have hq_snd : QuasiMeasurePreserving Prod.snd
        (((TauCeti.Probability.uniformMeasure 0 1).prod
          (TauCeti.Probability.uniformMeasure 0 1)).prod (genGaussianPairSeqMeasure p))
        (genGaussianPairSeqMeasure p) :=
      ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
    exact hq_snd.ae ((ae_tendsto_lpNorm_rpow_fst hp).and ((ae_tendsto_lpNorm_rpow_snd hp).and
      ((ae_tendsto_l2Norm_fst hp).and (ae_tendsto_l2Norm_snd hp))))
  have hae_diff :
      ∀ᵐ ξ ∂ballCouplingMeasure p, Tendsto (fun n ↦ |B n ξ - S n ξ|) atTop (nhds 0) := by
    filter_upwards [hae_u, hae_seq] with ξ hξ ⟨h1p, h2p, h1l2, h2l2⟩
    let e₁ := -Real.log ξ.1.1
    let e₂ := -Real.log ξ.1.2
    have he₁ : 0 ≤ e₁ := neg_nonneg.mpr (Real.log_nonpos hξ.1.1.le hξ.1.2)
    have he₂ : 0 ≤ e₂ := neg_nonneg.mpr (Real.log_nonpos hξ.2.1.le hξ.2.2)
    have hroot : Tendsto (fun n : ℕ ↦ Real.sqrt (n + 1 : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hu_lim (u e : ℝ) (hu0 : 0 < u) (he : 0 ≤ e) (heq : e = -Real.log u) :
        Tendsto (fun n : ℕ ↦ Real.sqrt (n + 1 : ℝ) * |u ^ ((n + 1 : ℝ)⁻¹) - 1|) atTop (nhds 0) := by
      refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_)
        (tendsto_const_nhds.div_atTop hroot :
          Tendsto (fun n : ℕ ↦ e / Real.sqrt (n + 1 : ℝ)) atTop (nhds 0))
      have hn0 : (0 : ℝ) < n + 1 := by positivity
      have hs : 0 < Real.sqrt (n + 1 : ℝ) := Real.sqrt_pos.mpr hn0
      have hexp : u ^ ((n + 1 : ℝ)⁻¹) = Real.exp (-e / (n + 1 : ℝ)) := by
        rw [heq, Real.rpow_def_of_pos hu0]; congr 1; ring
      have hle1 : u ^ ((n + 1 : ℝ)⁻¹) ≤ 1 := by
        rw [hexp, Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he) hn0.le
      have hge1 : 1 - e / (n + 1 : ℝ) ≤ u ^ ((n + 1 : ℝ)⁻¹) := by
        have hle := Real.add_one_le_exp (-e / (n + 1 : ℝ))
        rw [neg_div] at hle
        rw [hexp, neg_div]
        linarith
      rw [abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
      calc
        Real.sqrt (n + 1 : ℝ) * (1 - u ^ ((n + 1 : ℝ)⁻¹))
            ≤ Real.sqrt (n + 1 : ℝ) * (e / (n + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hs.le
        _ = e / Real.sqrt (n + 1 : ℝ) := by
          field_simp [hn0.ne', hs.ne']; rw [Real.sq_sqrt hn0.le]
    have h1_inv : Tendsto (fun n : ℕ ↦
        (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ξ.2 i).1| ^ p) ^ (1 / p))⁻¹)
        atTop (nhds 1) := by simpa only [inv_one] using h1p.inv₀ one_ne_zero
    have h2_inv : Tendsto (fun n : ℕ ↦
        (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ξ.2 i).2| ^ p) ^ (1 / p))⁻¹)
        atTop (nhds 1) := by simpa only [inv_one] using h2p.inv₀ one_ne_zero
    have hdom : Tendsto (fun n : ℕ ↦
        (Real.sqrt (n + 1 : ℝ) * |ξ.1.1 ^ ((n + 1 : ℝ)⁻¹) - 1|) *
          ((((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ξ.2 i).1| ^ p) ^ (1 / p))⁻¹ *
            (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ξ.2 i).1| ^ 2) ^ (1 / 2 : ℝ))) +
        (Real.sqrt (n + 1 : ℝ) * |ξ.1.2 ^ ((n + 1 : ℝ)⁻¹) - 1|) *
          ((((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ξ.2 i).2| ^ p) ^ (1 / p))⁻¹ *
            (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ξ.2 i).2| ^ 2) ^ (1 / 2 : ℝ))))
        atTop (nhds 0) := by
      simpa using ((hu_lim ξ.1.1 e₁ hξ.1.1 he₁ rfl).mul (h1_inv.mul h1l2)).add
        ((hu_lim ξ.1.2 e₂ hξ.2.1 he₂ rfl).mul (h2_inv.mul h2l2))
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [h1p.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      h2p.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn1 hn2
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    let X := radialProj p (genGaussianVecFst n ξ.2)
    let Y := radialProj p (genGaussianVecSnd n ξ.2)
    let u₁ := ξ.1.1 ^ ((n + 1 : ℝ)⁻¹)
    let u₂ := ξ.1.2 ^ ((n + 1 : ℝ)⁻¹)
    have hdiff_id : B n ξ - S n ξ =
        Real.sqrt (n + 1 : ℝ) * (n + 1 : ℝ) ^ (1 / p - 1 / 2) *
          (‖u₁ • X - u₂ • Y‖ - ‖X - Y‖) := by
      simp only [B, S, normDist_def, X, Y, u₁, u₂, Nat.cast_add, Nat.cast_one]; ring
    have hvec_tri : |‖u₁ • X - u₂ • Y‖ - ‖X - Y‖| ≤ |u₁ - 1| * ‖X‖ + |u₂ - 1| * ‖Y‖ := by
      have hsub : (u₁ • X - u₂ • Y) - (X - Y) = (u₁ - 1) • X - (u₂ - 1) • Y := by
        rw [sub_smul, sub_smul, one_smul, one_smul]; abel
      calc
        |‖u₁ • X - u₂ • Y‖ - ‖X - Y‖| ≤ ‖(u₁ • X - u₂ • Y) - (X - Y)‖ := abs_norm_sub_norm_le _ _
        _ = ‖(u₁ - 1) • X - (u₂ - 1) • Y‖ := by rw [hsub]
        _ ≤ ‖(u₁ - 1) • X‖ + ‖(u₂ - 1) • Y‖ := norm_sub_le _ _
        _ = |u₁ - 1| * ‖X‖ + |u₂ - 1| * ‖Y‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hcoef_nn :
        0 ≤ Real.sqrt (n + 1 : ℝ) * (n + 1 : ℝ) ^ (1 / p - 1 / 2) := by positivity
    rw [hdiff_id, abs_mul, abs_of_nonneg hcoef_nn]
    calc
      Real.sqrt (n + 1 : ℝ) * (n + 1 : ℝ) ^ (1 / p - 1 / 2) *
          |‖u₁ • X - u₂ • Y‖ - ‖X - Y‖|
          ≤ Real.sqrt (n + 1 : ℝ) * (n + 1 : ℝ) ^ (1 / p - 1 / 2) *
              (|u₁ - 1| * ‖X‖ + |u₂ - 1| * ‖Y‖) :=
        mul_le_mul_of_nonneg_left hvec_tri hcoef_nn
      _ = (Real.sqrt (n + 1 : ℝ) * |u₁ - 1|) * ((n + 1 : ℝ) ^ (1 / p - 1 / 2) * ‖X‖) +
            (Real.sqrt (n + 1 : ℝ) * |u₂ - 1|) *
              ((n + 1 : ℝ) ^ (1 / p - 1 / 2) * ‖Y‖) := by ring
      _ = (Real.sqrt (n + 1 : ℝ) * |ξ.1.1 ^ ((n + 1 : ℝ)⁻¹) - 1|) *
            ((((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ξ.2 i).1| ^ p) ^ (1 / p))⁻¹ *
              (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ξ.2 i).1| ^ 2) ^ (1 / 2 : ℝ))) +
          (Real.sqrt (n + 1 : ℝ) * |ξ.1.2 ^ ((n + 1 : ℝ)⁻¹) - 1|) *
            ((((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ξ.2 i).2| ^ p) ^ (1 / p))⁻¹ *
              (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ξ.2 i).2| ^ 2) ^ (1 / 2 : ℝ))) := by
        dsimp only [X, Y, u₁, u₂]
        rw [genGaussianVecFst_def, genGaussianVecSnd_def,
          rpow_mul_norm_radialProj_eq (by linarith) n (fun k ↦ (ξ.2 k).1) (by linarith),
          rpow_mul_norm_radialProj_eq (by linarith) n (fun k ↦ (ξ.2 k).2) (by linarith)]
  simp_rw [abs_sub_comm] at hae_diff
  exact TendstoInDistribution.of_asympEquivInDist hS_clt
    (asympEquivInDist_of_ae_tendsto (fun n ↦ (hS_meas n).aemeasurable)
      (fun n ↦ (hB_meas n).aemeasurable) hae_diff)
    (fun n ↦ (hB_meas n).aemeasurable)

/-- **Central limit theorem for random distances in $B_p^{n+1}$** (Theorem `Thm:CLTforlpballs`,
`20261026_distance.tex`, `arXiv:2512.24367v2`, Section 1.1, lines 182–195, and Section 4.1, lines
818–940): for every $1 \le p < \infty$ and independent
$X^{(n+1)}, Y^{(n+1)} \sim \mathrm{Unif}(B_p^{n+1})$,
$$\sqrt{n+1}\bigl(\mathrm{dist}_p(X^{(n+1)}, Y^{(n+1)}) - c_p\bigr) \xrightarrow{d}
\mathcal{N}(0, \sigma_p^2),$$
where `cltVarianceCorrected p` is definitionally `cltVariance p`. -/
theorem clt_lpBall_corrected {p : ℝ} (hp : 1 ≤ p) :
    @TendstoInDistribution ℕ ℝ ℝ
      (fun n ↦ EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) _ _ _ _ _
      (fun (n : ℕ) (q : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) ↦
        Real.sqrt (n + 1 : ℝ) * (normDist p (n + 1) q.1 q.2 - cltMean p))
      atTop id (fun n ↦ (lpBallUniformMeasure p (n + 1)).prod (lpBallUniformMeasure p (n + 1)))
      (fun n ↦
        let _ : IsProbabilityMeasure (lpBallUniformMeasure p (n + 1)) :=
          isProbabilityMeasure_lpBallUniformMeasure hp (Nat.succ_pos n)
        Measure.prod.instIsProbabilityMeasure _ _)
      (gaussianReal 0 ⟨cltVarianceCorrected p, (cltVarianceCorrected_pos hp).le⟩)
      (instIsProbabilityMeasureGaussianReal 0 _) := by
  have : ∀ n : ℕ, IsProbabilityMeasure (lpBallUniformMeasure p (n + 1)) := fun n ↦
    isProbabilityMeasure_lpBallUniformMeasure hp (Nat.succ_pos n)
  have : IsProbabilityMeasure (ballCouplingMeasure p) :=
    isProbabilityMeasure_ballCouplingMeasure hp
  have : IsProbabilityMeasure
      (gaussianReal 0 ⟨cltVarianceCorrected p, (cltVarianceCorrected_pos hp).le⟩) :=
    instIsProbabilityMeasureGaussianReal 0 _
  let f (n : ℕ) (q : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
    Real.sqrt (n + 1 : ℝ) * (normDist p (n + 1) q.1 q.2 - cltMean p)
  have hf_meas (n : ℕ) : Measurable (f n) := by
    simp_rw [f, normDist_def]
    exact measurable_const.mul ((measurable_const.mul
      (continuous_fst.sub continuous_snd).norm.measurable).sub_const _)
  let pairFn (n : ℕ) (ξ : (ℝ × ℝ) × (ℕ → ℝ × ℝ)) :
      EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) :=
    ((ξ.1.1 ^ ((n + 1 : ℝ)⁻¹)) • radialProj p (genGaussianVecFst n ξ.2),
     (ξ.1.2 ^ ((n + 1 : ℝ)⁻¹)) • radialProj p (genGaussianVecSnd n ξ.2))
  have hpair_meas (n : ℕ) : Measurable (pairFn n) :=
    (((measurable_fst.comp measurable_fst).pow_const _).smul
      ((measurable_radialProj p (n + 1)).comp
        (measurable_fst.comp ((measurable_genGaussianVecPair5 n).comp measurable_snd)))).prodMk
    (((measurable_snd.comp measurable_fst).pow_const _).smul
      ((measurable_radialProj p (n + 1)).comp
        (measurable_snd.comp ((measurable_genGaussianVecPair5 n).comp measurable_snd))))
  let g (n : ℕ) (ξ : (ℝ × ℝ) × (ℕ → ℝ × ℝ)) : ℝ := f n (pairFn n ξ)
  have hmap (n : ℕ) :
      ((lpBallUniformMeasure p (n + 1)).prod (lpBallUniformMeasure p (n + 1))).map (f n) =
        (ballCouplingMeasure p).map (g n) := by
    have hcomp : g n = f n ∘ pairFn n := rfl
    rw [hcomp, ← Measure.map_map (hf_meas n) (hpair_meas n), ballCouplingMeasure_map_ballPair hp n]
  have hclt := clt_lpBall_coupling_aux hp (cltMean p) rfl
    ⟨cltVarianceCorrected p, (cltVarianceCorrected_pos hp).le⟩ rfl
  have hseq :
      (fun n ↦ (⟨((lpBallUniformMeasure p (n + 1)).prod
        (lpBallUniformMeasure p (n + 1))).map (f n), inferInstance⟩ : ProbabilityMeasure ℝ)) =
      fun n ↦ ⟨(ballCouplingMeasure p).map (g n), inferInstance⟩ := by
    ext1 n; exact ProbabilityMeasure.toMeasure_injective (hmap n)
  refine ⟨fun n ↦ (hf_meas n).aemeasurable, aemeasurable_id, ?_⟩
  rw [hseq]
  exact hclt.tendsto

end Papers.arxiv_2512_24367
