module

public import Papers.arxiv_2509_07503.WaveletScaling

import Mathlib.Analysis.SpecialFunctions.Log.Base
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Irregular Wavelet Frame Criterion and Shannon Witness

Casazza--Christensen's irregular wavelet frame criterion (`[CC3]`, `[CB, Theorem 19.1.1]`),
standard dyadic/regular wavelet specialization (`[CB, Theorem 15.2.3]`), and a concrete Shannon
tight wavelet frame witness in $L^2(\mathbb{R}, \mathbb{C})$.

## Main declarations

- Irregular wavelet frame criterion: `isHilbertFrame_irregWaveletSystemLp`,
  `isHilbertFrame_irregWaveletSystemLp_of_ae_bounds`,
  `isHilbertFrame_irregWaveletSystemLp_of_offDiag_zero`, `isHilbertFrame_waveletSystemLp`.
- Non-vacuity witness: `shannonWaveletLp`, `coeFn_fourierTransform_shannonWaveletLp`,
  `isTightFrame_waveletSystemLp_shannon`.

## Source correspondence

From `2025Wavelets-arXive-Version.tex` (`arXiv:2509.07503v1`,
Subsection 1.2 `\label{242507c}`):
- Irregular wavelet frame criterion:
  `isHilbertFrame_irregWaveletSystemLp`, `isHilbertFrame_irregWaveletSystemLp_of_ae_bounds`,
  `isHilbertFrame_irregWaveletSystemLp_of_offDiag_zero`, `isHilbertFrame_waveletSystemLp`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2509_07503

public section
noncomputable section

open MeasureTheory Set Filter Topology Gabor InnerProductSpace
open scoped ENNReal NNReal FourierTransform InnerProductSpace ComplexConjugate

private lemma qmp_div_const {c : ℝ} (hc : c ≠ 0) :
    QuasiMeasurePreserving (fun γ : ℝ ↦ γ / c) (volume : Measure ℝ) volume := by
  have h : (fun γ : ℝ ↦ γ / c) = fun γ : ℝ ↦ c⁻¹ • γ :=
    funext fun γ ↦ by rw [div_eq_inv_mul, smul_eq_mul]
  rw [h]
  exact Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hc)

/-! ### General Hilbert-space density criterion for frames -/

private lemma isBesselFamily_of_dense_finset {𝕜 H ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {v : ι → H} {B : ℝ} (hB : 0 ≤ B)
    {D : Set H} (hD : Dense D)
    (hfin : ∀ g ∈ D, ∀ F : Finset ι, ∑ i ∈ F, ‖⟪v i, g⟫_𝕜‖ ^ 2 ≤ B * ‖g‖ ^ 2) :
    IsBesselFamily 𝕜 v B := by
  refine isBesselFamily_iff.mpr ⟨hB, fun x ↦ ?_⟩
  have hbound : ∀ F : Finset ι, ∑ i ∈ F, ‖⟪v i, x⟫_𝕜‖ ^ 2 ≤ B * ‖x‖ ^ 2 := fun F ↦ by
    let lhs : H → ℝ := fun y ↦ ∑ i ∈ F, ‖⟪v i, y⟫_𝕜‖ ^ 2
    let rhs : H → ℝ := fun y ↦ B * ‖y‖ ^ 2
    have hle : closure D ⊆ {y : H | lhs y ≤ rhs y} :=
      (isClosed_le (by fun_prop) (by fun_prop)).closure_subset_iff.mpr fun y hy ↦ hfin y hy F
    rw [hD.closure_eq] at hle
    exact hle (Set.mem_univ x)
  have hsum := summable_of_sum_le (fun _ ↦ sq_nonneg _) hbound
  exact ⟨hsum, hsum.tsum_le_of_sum_le hbound⟩

private lemma isHilbertFrame_of_dense {𝕜 H ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {v : ι → H} {A B : ℝ}
    (hA : 0 < A) (hAB : A ≤ B) {D : Set H} (hD : Dense D)
    (hbound : ∀ g ∈ D, Summable (fun i ↦ ‖⟪v i, g⟫_𝕜‖ ^ 2) ∧
      A * ‖g‖ ^ 2 ≤ (∑' i, ‖⟪v i, g⟫_𝕜‖ ^ 2) ∧ (∑' i, ‖⟪v i, g⟫_𝕜‖ ^ 2) ≤ B * ‖g‖ ^ 2) :
    IsHilbertFrame 𝕜 v A B := by
  have hv : IsBesselFamily 𝕜 v B :=
    isBesselFamily_of_dense_finset (hA.trans_le hAB).le hD fun g hg F ↦
      ((hbound g hg).1.sum_le_tsum F fun _ _ ↦ sq_nonneg _).trans (hbound g hg).2.2
  refine isHilbertFrame_iff.mpr
    ⟨hA, hAB, fun x ↦ ⟨hv.summable x, ?_, hv.tsum_le x⟩⟩
  have hlhs : Continuous (fun y : H ↦ A * ‖y‖ ^ 2) := continuous_const.mul (continuous_norm.pow 2)
  have hrhs : Continuous (fun y : H ↦ ‖hv.analysisCLM y‖ ^ 2) :=
    (hv.analysisCLM.continuous.norm).pow 2
  have hle : closure D ⊆ {y : H | A * ‖y‖ ^ 2 ≤ ‖hv.analysisCLM y‖ ^ 2} :=
    (isClosed_le hlhs hrhs).closure_subset_iff.mpr fun y hy ↦ by
      change A * ‖y‖ ^ 2 ≤ ‖hv.analysisCLM y‖ ^ 2
      rw [hv.norm_analysisCLM_apply_sq]; exact (hbound y hy).2.1
  rw [hD.closure_eq] at hle
  simpa only [Set.mem_ofPred_eq, hv.norm_analysisCLM_apply_sq] using hle (Set.mem_univ x)

private lemma isHilbertFrame_mono {𝕜 H ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {v : ι → H} {A A' B' B : ℝ}
    (h : IsHilbertFrame 𝕜 v A' B') (hA : 0 < A) (hAA' : A ≤ A') (hBB' : B' ≤ B) :
    IsHilbertFrame 𝕜 v A B := by
  have h' := isHilbertFrame_iff.mp h
  refine isHilbertFrame_iff.mpr
    ⟨hA, hAA'.trans (h'.2.1.trans hBB'), fun x ↦ ⟨(h'.2.2 x).1, ?_, ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_right hAA' (sq_nonneg _)).trans (h'.2.2 x).2.1
  · exact (h'.2.2 x).2.2.trans (mul_le_mul_of_nonneg_right hBB' (sq_nonneg _))

/-! ### Dense class of bounded compactly supported `L²` functions -/

private def BoundedCompactLpSet : Set (Lp ℂ 2 (volume : Measure ℝ)) :=
  {g | ∃ R : ℝ, 0 < R ∧ ∃ M : ℝ, 0 < M ∧
    ∀ᵐ γ ∂volume, (R < |γ| → (g : ℝ → ℂ) γ = 0) ∧ ‖(g : ℝ → ℂ) γ‖ ≤ M}

private lemma dense_boundedCompactLpSet : Dense BoundedCompactLpSet := by
  rw [Metric.dense_iff]
  intro g ε hε
  let S : ℕ → Set ℝ := fun n ↦ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ∩
    {γ : ℝ | ‖(g : ℝ → ℂ) γ‖ ≤ (n : ℝ) + 1}
  have hS_meas : ∀ n : ℕ, MeasurableSet (S n) := fun n ↦
    measurableSet_Icc.inter
      (measurableSet_le (Lp.stronglyMeasurable g).measurable.norm measurable_const)
  let fn : ℕ → ℝ → ℂ := fun n ↦ (S n).indicator (g : ℝ → ℂ)
  have hfn_mem : ∀ n : ℕ, MemLp (fn n) 2 volume := fun n ↦
    (Lp.memLp g).indicator (hS_meas n).nullMeasurableSet
  have hfn_dom : ∀ n : ℕ, ∀ᵐ γ ∂volume,
      ‖fn n γ - (g : ℝ → ℂ) γ‖ₑ ≤ ((1 : ℝ≥0) : ℝ≥0∞) * ‖(g : ℝ → ℂ) γ‖ₑ :=
    fun n ↦ .of_forall fun γ ↦ by
      simp only [ENNReal.coe_one, one_mul, fn]
      by_cases hγ : γ ∈ S n <;> simp [hγ]
  have hfn_lim : ∀ᵐ γ ∂volume, Tendsto (fun n : ℕ ↦ fn n γ) atTop (𝓝 ((g : ℝ → ℂ) γ)) := by
    refine .of_forall fun γ ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (max |γ| ‖(g : ℝ → ℂ) γ‖)
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
    have hn_real : max |γ| ‖(g : ℝ → ℂ) γ‖ ≤ (n : ℝ) + 1 :=
      hN.le.trans (by exact_mod_cast (by omega : N ≤ n + 1))
    have hmem : γ ∈ S n := ⟨abs_le.mp ((le_max_left _ _).trans hn_real),
      (le_max_right _ _).trans hn_real⟩
    exact (Set.indicator_of_mem hmem (g : ℝ → ℂ)).symm
  have htend : Tendsto (fun n : ℕ ↦ eLpNorm (fn n - (g : ℝ → ℂ)) 2 volume) atTop (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (m := volume) (q := 2) ENNReal.ofNat_ne_top
      (Eventually.of_forall fun n ↦ (hfn_mem n).aestronglyMeasurable) (Lp.memLp g)
      (Eventually.of_forall hfn_dom) hfn_lim
  have hdist : Tendsto (fun n : ℕ ↦ dist ((hfn_mem n).toLp (fn n)) g) atTop (𝓝 0) := by
    have hd : ∀ n : ℕ,
        dist ((hfn_mem n).toLp (fn n)) g = (eLpNorm (fn n - (g : ℝ → ℂ)) 2 volume).toReal :=
      fun n ↦ by conv_lhs => rw [← Lp.toLp_coeFn g (Lp.memLp g), Lp.dist_edist, Lp.edist_toLp_toLp]
    simp_rw [hd]
    simpa only [ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
  obtain ⟨N, hN⟩ := (hdist.eventually (Metric.ball_mem_nhds 0 hε)).exists
  refine ⟨(hfn_mem N).toLp (fn N), ?_, (N : ℝ) + 1, by positivity, (N : ℝ) + 1, by positivity, ?_⟩
  · simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg dist_nonneg] using hN
  · filter_upwards [(hfn_mem N).coeFn_toLp] with γ hγ
    rw [hγ]; dsimp only [fn]
    refine ⟨fun hgt ↦ Set.indicator_of_notMem (fun hmem ↦ ?_) _, ?_⟩
    · exact absurd (abs_le.mpr (show γ ∈ Set.Icc (-((N : ℝ) + 1)) ((N : ℝ) + 1) ∧
        ‖(g : ℝ → ℂ) γ‖ ≤ (N : ℝ) + 1 from hmem).1) (not_le_of_gt hgt)
    · by_cases hmem : γ ∈ Set.Icc (-((N : ℝ) + 1)) ((N : ℝ) + 1) ∧ ‖(g : ℝ → ℂ) γ‖ ≤ (N : ℝ) + 1
      · rw [Set.indicator_of_mem hmem]; exact hmem.2
      · rw [Set.indicator_of_notMem hmem, norm_zero]; positivity

private lemma boundedCompact_clean_rep {g : Lp ℂ 2 (volume : Measure ℝ)}
    (hg : g ∈ BoundedCompactLpSet) :
    ∃ (R M : ℝ) (_ : 0 < R) (_ : 0 < M) (G : ℝ → ℂ),
      G =ᵐ[volume] (g : ℝ → ℂ) ∧ Measurable G ∧ MemLp G 2 volume ∧
        (∀ γ : ℝ, R < |γ| → G γ = 0) ∧ (∀ γ : ℝ, ‖G γ‖ ≤ M) := by
  obtain ⟨R, hR, M, hM, hae⟩ := hg
  let G : ℝ → ℂ := (Set.Icc (-R) R).indicator
    (fun γ ↦ if ‖(g : ℝ → ℂ) γ‖ ≤ M then (g : ℝ → ℂ) γ else 0)
  have hG_meas : Measurable G :=
    (Measurable.ite (measurableSet_le (Lp.stronglyMeasurable g).measurable.norm measurable_const)
      (Lp.stronglyMeasurable g).measurable measurable_const).indicator measurableSet_Icc
  have hG_ae : G =ᵐ[volume] (g : ℝ → ℂ) := hae.mono fun γ ⟨hsupp, hnorm⟩ ↦ by
    dsimp only [G]
    by_cases hγ : |γ| ≤ R
    · rw [Set.indicator_of_mem (abs_le.mp hγ)]; simp [hnorm]
    · rw [Set.indicator_of_notMem (fun h ↦ hγ (abs_le.mpr h)), hsupp (lt_of_not_ge hγ)]
  refine ⟨R, M, hR, hM, G, hG_ae, hG_meas, (Lp.memLp g).ae_eq hG_ae.symm, fun γ hgt ↦
    Set.indicator_of_notMem (fun h ↦ absurd (abs_le.mpr h) (not_le_of_gt hgt)) _, fun γ ↦ ?_⟩
  dsimp only [G]
  by_cases hγ : γ ∈ Set.Icc (-R) R
  · rw [Set.indicator_of_mem hγ]; split_ifs with h
    · exact h
    · rw [norm_zero]; exact hM.le
  · rw [Set.indicator_of_notMem hγ, norm_zero]; exact hM.le

/-! ### `ℝ≥0∞` off-diagonal Schur bound and Lemma 1.2 -/

private lemma wavelet_offDiag_ennreal_bound {lam : ℤ → ℝ} (hlam : ∀ j, 0 < lam j)
    {b : ℝ} (hb : 0 < b) (ψhat : ℝ → ℂ) (hψhat : Measurable ψhat)
    (G : ℝ → ℂ) (hG : Measurable G) :
    ∑' j : ℤ, ∑' k : {k : ℤ // k ≠ 0}, ∫⁻ γ : ℝ,
        ‖ψhat (γ / lam j) * ψhat (γ / lam j + (k.1 : ℝ) / b)‖ₑ *
          (‖G γ‖ₑ * ‖G (γ + lam j * (k.1 : ℝ) / b)‖ₑ) ∂volume ≤
      ∫⁻ γ : ℝ, waveletOffDiagSum ψhat lam b γ * ‖G γ‖ₑ ^ 2 ∂volume := by
  let a : ℤ → {k : ℤ // k ≠ 0} → ℝ → ℝ≥0∞ := fun j k γ ↦
    ‖ψhat (γ / lam j) * ψhat (γ / lam j + (k.1 : ℝ) / b)‖ₑ
  have ha_meas : ∀ j k, Measurable (a j k) := fun j k ↦
    ((hψhat.comp (measurable_id.div_const _)).mul
      (hψhat.comp ((measurable_id.div_const _).add_const _))).eNorm
  have ha_symm : ∀ (j : ℤ) (k : {k : ℤ // k ≠ 0}) (γ : ℝ),
      a j k (γ - lam j * (k.1 : ℝ) / b) = a j ⟨-k.1, neg_ne_zero.mpr k.2⟩ γ := fun j k γ ↦ by
    dsimp only [a]
    rw [show (γ - lam j * (k.1 : ℝ) / b) / lam j + (k.1 : ℝ) / b = γ / lam j by
        field_simp [(hlam j).ne', hb.ne']; ring,
      show (γ - lam j * (k.1 : ℝ) / b) / lam j = γ / lam j + ((-k.1 : ℤ) : ℝ) / b by
        push_cast; field_simp [(hlam j).ne', hb.ne']; ring,
      mul_comm (ψhat (γ / lam j + ((-k.1 : ℤ) : ℝ) / b))]
  have hinner_j : ∀ j : ℤ,
      ∑' k : {k : ℤ // k ≠ 0}, ∫⁻ γ : ℝ,
          a j k γ * (‖G γ‖ₑ * ‖G (γ + lam j * (k.1 : ℝ) / b)‖ₑ) ∂volume ≤
        ∑' k : {k : ℤ // k ≠ 0}, ∫⁻ γ : ℝ, a j k γ * ‖G γ‖ₑ ^ 2 ∂volume := fun j ↦ by
    have h2_le : ∀ (k : {k : ℤ // k ≠ 0}),
        2 * ∫⁻ γ : ℝ, a j k γ * (‖G γ‖ₑ * ‖G (γ + lam j * (k.1 : ℝ) / b)‖ₑ) ∂volume ≤
          (∫⁻ γ : ℝ, a j k γ * ‖G γ‖ₑ ^ 2 ∂volume) +
          (∫⁻ γ : ℝ, a j ⟨-k.1, neg_ne_zero.mpr k.2⟩ γ * ‖G γ‖ₑ ^ 2 ∂volume) := fun k ↦ by
      have hpt : ∀ γ : ℝ,
          (2 : ℝ≥0∞) * (a j k γ * (‖G γ‖ₑ * ‖G (γ + lam j * (k.1 : ℝ) / b)‖ₑ)) ≤
            a j k γ * ‖G γ‖ₑ ^ 2 + a j k γ * ‖G (γ + lam j * (k.1 : ℝ) / b)‖ₑ ^ 2 := fun γ ↦ by
        have hesq : 2 * (‖G γ‖ₑ * ‖G (γ + lam j * (k.1 : ℝ) / b)‖ₑ) ≤
            ‖G γ‖ₑ ^ 2 + ‖G (γ + lam j * (k.1 : ℝ) / b)‖ₑ ^ 2 := by
          simp_rw [← ofReal_norm]
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (norm_nonneg _),
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_pow (norm_nonneg _),
            ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (by rw [← mul_assoc]; exact two_mul_le_add_sq _ _)
        calc (2 : ℝ≥0∞) * (a j k γ * (‖G γ‖ₑ * ‖G (γ + lam j * (k.1 : ℝ) / b)‖ₑ))
            = a j k γ * (2 * (‖G γ‖ₑ * ‖G (γ + lam j * (k.1 : ℝ) / b)‖ₑ)) := by ring
          _ ≤ a j k γ * (‖G γ‖ₑ ^ 2 + ‖G (γ + lam j * (k.1 : ℝ) / b)‖ₑ ^ 2) :=
              mul_le_mul_right hesq _
          _ = a j k γ * ‖G γ‖ₑ ^ 2 + a j k γ * ‖G (γ + lam j * (k.1 : ℝ) / b)‖ₑ ^ 2 := by ring
      have htrans : ∫⁻ γ : ℝ, a j k γ * ‖G (γ + lam j * (k.1 : ℝ) / b)‖ₑ ^ 2 ∂volume =
          ∫⁻ γ : ℝ, a j ⟨-k.1, neg_ne_zero.mpr k.2⟩ γ * ‖G γ‖ₑ ^ 2 ∂volume := by
        let d : ℝ := -(lam j * (k.1 : ℝ) / b)
        rw [← (measurePreserving_add_right (volume : Measure ℝ) d).lintegral_comp_emb
          (measurableEmbedding_addRight d)
          (fun γ ↦ a j k γ * ‖G (γ + lam j * (k.1 : ℝ) / b)‖ₑ ^ 2)]
        exact lintegral_congr fun γ ↦ by
          rw [show γ + d + lam j * (k.1 : ℝ) / b = γ by dsimp [d]; ring,
            show γ + d = γ - lam j * (k.1 : ℝ) / b by dsimp [d]; ring, ha_symm]
      calc (2 : ℝ≥0∞) *
            ∫⁻ γ : ℝ, a j k γ * (‖G γ‖ₑ * ‖G (γ + lam j * (k.1 : ℝ) / b)‖ₑ) ∂volume
          = ∫⁻ γ : ℝ,
              (2 : ℝ≥0∞) * (a j k γ * (‖G γ‖ₑ * ‖G (γ + lam j * (k.1 : ℝ) / b)‖ₑ)) ∂volume :=
            (lintegral_const_mul' 2 _ (by norm_num)).symm
        _ ≤ ∫⁻ γ : ℝ, (a j k γ * ‖G γ‖ₑ ^ 2 +
              a j k γ * ‖G (γ + lam j * (k.1 : ℝ) / b)‖ₑ ^ 2) ∂volume := lintegral_mono hpt
        _ = (∫⁻ γ : ℝ, a j k γ * ‖G γ‖ₑ ^ 2 ∂volume) +
              (∫⁻ γ : ℝ, a j k γ * ‖G (γ + lam j * (k.1 : ℝ) / b)‖ₑ ^ 2 ∂volume) :=
            lintegral_add_left ((ha_meas j k).mul (hG.eNorm.pow_const 2)) _
        _ = (∫⁻ γ : ℝ, a j k γ * ‖G γ‖ₑ ^ 2 ∂volume) +
              (∫⁻ γ : ℝ, a j ⟨-k.1, neg_ne_zero.mpr k.2⟩ γ * ‖G γ‖ₑ ^ 2 ∂volume) := by rw [htrans]
    let negEquiv : {k : ℤ // k ≠ 0} ≃ {k : ℤ // k ≠ 0} :=
      ⟨fun k ↦ ⟨-k.1, neg_ne_zero.mpr k.2⟩, fun k ↦ ⟨-k.1, neg_ne_zero.mpr k.2⟩,
        fun ⟨k, _⟩ ↦ Subtype.ext (neg_neg k), fun ⟨k, _⟩ ↦ Subtype.ext (neg_neg k)⟩
    have hsum_neg : (∑' k : {k : ℤ // k ≠ 0},
          ∫⁻ γ : ℝ, a j ⟨-k.1, neg_ne_zero.mpr k.2⟩ γ * ‖G γ‖ₑ ^ 2 ∂volume) =
        ∑' k : {k : ℤ // k ≠ 0}, ∫⁻ γ : ℝ, a j k γ * ‖G γ‖ₑ ^ 2 ∂volume :=
      negEquiv.tsum_eq (fun k ↦ ∫⁻ γ : ℝ, a j k γ * ‖G γ‖ₑ ^ 2 ∂volume)
    have h2 : (2 : ℝ≥0∞) * ∑' k : {k : ℤ // k ≠ 0},
          ∫⁻ γ : ℝ, a j k γ * (‖G γ‖ₑ * ‖G (γ + lam j * (k.1 : ℝ) / b)‖ₑ) ∂volume ≤
        (2 : ℝ≥0∞) * ∑' k : {k : ℤ // k ≠ 0}, ∫⁻ γ : ℝ, a j k γ * ‖G γ‖ₑ ^ 2 ∂volume := by
      rw [← ENNReal.tsum_mul_left]
      refine (tsum_le_tsum h2_le).trans_eq ?_
      rw [tsum_add, hsum_neg, ← two_mul]
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h2
  calc ∑' j : ℤ, ∑' k : {k : ℤ // k ≠ 0}, ∫⁻ γ : ℝ,
        a j k γ * (‖G γ‖ₑ * ‖G (γ + lam j * (k.1 : ℝ) / b)‖ₑ) ∂volume
      ≤ ∑' j : ℤ, ∑' k : {k : ℤ // k ≠ 0}, ∫⁻ γ : ℝ, a j k γ * ‖G γ‖ₑ ^ 2 ∂volume :=
        tsum_le_tsum hinner_j
    _ = ∑' k : {k : ℤ // k ≠ 0}, ∑' j : ℤ, ∫⁻ γ : ℝ, a j k γ * ‖G γ‖ₑ ^ 2 ∂volume := tsum_comm
    _ = ∑' k : {k : ℤ // k ≠ 0}, ∫⁻ γ : ℝ, (∑' j : ℤ, a j k γ * ‖G γ‖ₑ ^ 2) ∂volume :=
        tsum_congr fun k ↦ (lintegral_tsum fun j ↦
          ((ha_meas j k).mul (hG.eNorm.pow_const 2)).aemeasurable).symm
    _ = ∫⁻ γ : ℝ, ∑' k : {k : ℤ // k ≠ 0}, (∑' j : ℤ, a j k γ * ‖G γ‖ₑ ^ 2) ∂volume :=
        (lintegral_tsum fun k ↦ (Measurable.tsum fun j ↦
          (ha_meas j k).mul (hG.eNorm.pow_const 2)).aemeasurable).symm
    _ = ∫⁻ γ : ℝ, waveletOffDiagSum ψhat lam b γ * ‖G γ‖ₑ ^ 2 ∂volume :=
        lintegral_congr fun γ ↦ by simp only [waveletOffDiagSum_apply, ENNReal.tsum_mul_right]; rfl

private lemma waveletLowerBoundENN_le_waveletUpperBoundENN (ψ : Lp ℂ 2 (volume : Measure ℝ))
    (lam : ℤ → ℝ) (b : ℝ) : waveletLowerBoundENN ψ lam b ≤ waveletUpperBoundENN ψ lam b := by
  rw [waveletLowerBoundENN_def, waveletUpperBoundENN_def]
  refine mul_le_mul_right (le_trans (liminf_le_limsup (f := ae volume) ?_ ?_)
    (essSup_mono_ae (.of_forall fun γ ↦ (tsub_le_self :
      waveletDiagSum (Lp.fourierTransformₗᵢ ℝ ℂ ψ) lam γ -
        waveletOffDiagSum (Lp.fourierTransformₗᵢ ℝ ℂ ψ) lam b γ ≤
      waveletDiagSum (Lp.fourierTransformₗᵢ ℝ ℂ ψ) lam γ).trans le_self_add))) _ <;>
    isBoundedDefault

private lemma wavelet_frame_bounds_on_boundedCompact {lam : ℤ → ℝ} (hlam : ∀ j, 0 < lam j)
    {b : ℝ} (hb : 0 < b) (ψ : Lp ℂ 2 (volume : Measure ℝ))
    (hB : waveletUpperBoundENN ψ lam b < ⊤) (hA : 0 < waveletLowerBoundENN ψ lam b)
    (hA_ne_top : waveletLowerBoundENN ψ lam b ≠ ⊤)
    {g : Lp ℂ 2 (volume : Measure ℝ)} (hg : g ∈ BoundedCompactLpSet) :
    Summable (fun jk : ℤ × ℤ ↦
      ‖⟪Lp.fourierTransformₗᵢ ℝ ℂ (irregWaveletSystemLp ψ lam hlam b jk), g⟫_ℂ‖ ^ 2) ∧
    (waveletLowerBoundENN ψ lam b).toReal * ‖g‖ ^ 2 ≤
      ∑' jk : ℤ × ℤ, ‖⟪Lp.fourierTransformₗᵢ ℝ ℂ (irregWaveletSystemLp ψ lam hlam b jk), g⟫_ℂ‖ ^ 2 ∧
    ∑' jk : ℤ × ℤ, ‖⟪Lp.fourierTransformₗᵢ ℝ ℂ (irregWaveletSystemLp ψ lam hlam b jk), g⟫_ℂ‖ ^ 2 ≤
      (waveletUpperBoundENN ψ lam b).toReal * ‖g‖ ^ 2 := by
  let ψhat : ℝ → ℂ := (Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ)
  have hψhat_meas : Measurable ψhat := (Lp.stronglyMeasurable _).measurable
  have hψhat_mem : MemLp ψhat 2 volume := Lp.memLp _
  let diag : ℝ → ℝ≥0∞ := fun γ ↦ waveletDiagSum ψhat lam γ
  let off : ℝ → ℝ≥0∞ := fun γ ↦ waveletOffDiagSum ψhat lam b γ
  have hdiag_meas : Measurable diag := by
    simp_rw [diag, waveletDiagSum_apply]
    exact Measurable.tsum fun j ↦
      (hψhat_meas.comp (measurable_id.div_const _)).eNorm.pow_const 2
  obtain ⟨R, M, _, hM, G, hG_ae, hG_meas, hG_mem, hG_supp, hG_bd⟩ := boundedCompact_clean_rep hg
  have hG_norm_sq : ∫⁻ γ : ℝ, ‖G γ‖ₑ ^ 2 ∂volume = ENNReal.ofReal (‖g‖ ^ 2) := by
    have hre : ‖g‖ ^ 2 = ∫ γ : ℝ, ‖G γ‖ ^ 2 ∂volume := by
      have h1 := congrArg (RCLike.re (K := ℂ)) (L2.inner_def (f := g) (g := g))
      rw [inner_self_eq_norm_sq, ← integral_re (L2.integrable_inner g g)] at h1
      simp_rw [inner_self_eq_norm_sq] at h1; rw [h1]
      exact integral_congr_ae (hG_ae.mono fun γ hγ ↦ by simp [hγ])
    rw [hre, ofReal_integral_eq_lintegral_ofReal hG_mem.norm.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun γ ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  let K : ℤ → Finset ℤ := fun j ↦
    (Finset.Icc (-(2 * ((⌈(R / lam j) * b⌉₊ + 2 : ℕ) : ℤ)))
      (2 * ((⌈(R / lam j) * b⌉₊ + 2 : ℕ) : ℤ))).erase 0
  let K₀ : ℤ → Finset {k : ℤ // k ≠ 0} := fun j ↦ (K j).subtype (fun k : ℤ ↦ k ≠ 0)
  have h_row : ∀ j : ℤ,
      Summable (fun k : ℤ ↦ ‖⟪Lp.fourierTransformₗᵢ ℝ ℂ (irregWaveletSystemLp ψ lam hlam b (j, k)),
          g⟫_ℂ‖ ^ 2) ∧
        ∑' k : ℤ,
          ‖⟪Lp.fourierTransformₗᵢ ℝ ℂ (irregWaveletSystemLp ψ lam hlam b (j, k)), g⟫_ℂ‖ ^ 2 =
          (b⁻¹ * ∫ γ : ℝ, ‖ψhat (γ / lam j)‖ ^ 2 * ‖G γ‖ ^ 2 ∂volume) +
          (lam j / b) * ∑ k ∈ K j, ∫ ω : ℝ, RCLike.re ((star (ψhat ω) * G (lam j * ω)) *
            star (star (ψhat (ω + (k : ℝ) / b)) * G (lam j * (ω + (k : ℝ) / b)))) ∂volume := by
    intro j
    have hsum := wavelet_inner_sq_tsum_eq (hlam j) hb hM ψ g hG_ae hG_meas hG_mem hG_supp hG_bd
    have hdec := wavelet_periodized_integral_decomp (hlam j) hb hM ψ hG_meas hG_mem hG_supp hG_bd
    simp_rw [irregWaveletSystemLp_apply]
    exact ⟨hsum.summable, hsum.tsum_eq.trans hdec⟩
  let diag_j : ℤ → ℝ := fun j ↦ b⁻¹ * ∫ γ : ℝ, ‖ψhat (γ / lam j)‖ ^ 2 * ‖G γ‖ ^ 2 ∂volume
  let signed_err_j : ℤ → ℝ := fun j ↦
    (lam j / b) * ∑ k ∈ K j, ∫ ω : ℝ, RCLike.re ((star (ψhat ω) * G (lam j * ω)) *
      star (star (ψhat (ω + (k : ℝ) / b)) * G (lam j * (ω + (k : ℝ) / b)))) ∂volume
  let err_j : ℤ → ℝ := fun j ↦ ∑' k : {k : ℤ // k ≠ 0},
    b⁻¹ * ∫ γ : ℝ, ‖ψhat (γ / lam j) * ψhat (γ / lam j + (k.1 : ℝ) / b)‖ *
      (‖G γ‖ * ‖G (γ + lam j * (k.1 : ℝ) / b)‖) ∂volume
  have hdiag_j_nn : ∀ j : ℤ, 0 ≤ diag_j j := fun j ↦
    mul_nonneg (inv_pos.mpr hb).le (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have herr_j_nn : ∀ j : ℤ, 0 ≤ err_j j := fun j ↦ tsum_nonneg fun _ ↦
    mul_nonneg (inv_pos.mpr hb).le (integral_nonneg fun _ ↦
      mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have h_diag_int : ∀ j : ℤ, Integrable (fun γ : ℝ ↦ ‖ψhat (γ / lam j)‖ ^ 2 * ‖G γ‖ ^ 2) volume :=
    fun j ↦ by
      have hψj : MemLp (fun γ : ℝ ↦ ψhat (γ / lam j)) 2 volume := by
        simpa only [div_eq_inv_mul] using memLp_comp_mul_pos hψhat_mem (inv_pos.mpr (hlam j))
      exact (hψj.norm.integrable_sq.const_mul (M ^ 2)).mono'
        (((hψhat_meas.comp (measurable_id.div_const _)).norm.pow_const 2).mul
          (hG_meas.norm.pow_const 2)).aestronglyMeasurable (.of_forall fun γ ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), mul_comm (M ^ 2)]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hG_bd γ) 2)
              (sq_nonneg _))
  have h_off_int : ∀ (j k : ℤ), Integrable (fun γ : ℝ ↦
      ‖ψhat (γ / lam j) * ψhat (γ / lam j + (k : ℝ) / b)‖ *
        (‖G γ‖ * ‖G (γ + lam j * (k : ℝ) / b)‖)) volume := fun j k ↦ by
    have hψj : MemLp (fun γ : ℝ ↦ ψhat (γ / lam j)) 2 volume := by
      simpa only [div_eq_inv_mul] using memLp_comp_mul_pos hψhat_mem (inv_pos.mpr (hlam j))
    have hψjk : MemLp (fun γ : ℝ ↦ ψhat (γ / lam j + (k : ℝ) / b)) 2 volume := by
      refine (hψj.comp_measurePreserving
        (measurePreserving_add_right volume (lam j * ((k : ℝ) / b)))).ae_eq (.of_forall fun γ ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [add_div, mul_div_cancel_left₀ _ (hlam j).ne']
    refine ((hψj.norm.integrable_mul hψjk.norm).const_mul (M * M)).mono'
      ((((hψhat_meas.comp (measurable_id.div_const _)).mul
        (hψhat_meas.comp ((measurable_id.div_const _).add_const _))).norm).mul
        (hG_meas.norm.mul (hG_meas.comp (measurable_id.add_const
          (lam j * (k : ℝ) / b))).norm)).aestronglyMeasurable
      (.of_forall fun γ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))), norm_mul, mul_comm (M * M)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hG_bd _) (hG_bd _) (norm_nonneg _) hM.le)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have h_off_supp : ∀ (j : ℤ) (k : {k : ℤ // k ≠ 0}), k ∉ K₀ j →
      ∀ γ : ℝ, ‖ψhat (γ / lam j) * ψhat (γ / lam j + (k.1 : ℝ) / b)‖ *
        (‖G γ‖ * ‖G (γ + lam j * (k.1 : ℝ) / b)‖) = 0 := fun j k hk γ ↦ by
    have hk_not : k.1 ∉ Finset.Icc (-(2 * ((⌈(R / lam j) * b⌉₊ + 2 : ℕ) : ℤ)))
        (2 * ((⌈(R / lam j) * b⌉₊ + 2 : ℕ) : ℤ)) := fun h ↦
      hk (Finset.mem_subtype.mpr (Finset.mem_erase.mpr ⟨k.2, h⟩))
    have hpos2 : (0 : ℝ) < 2 * ((⌈(R / lam j) * b⌉₊ + 2 : ℕ) : ℝ) := by positivity
    have hk_gt : 2 * ((⌈(R / lam j) * b⌉₊ + 2 : ℕ) : ℝ) < |(k.1 : ℝ)| := by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk_not
      rcases hk_not with h | h
      · have h1 : (k.1 : ℝ) < -(2 * ((⌈(R / lam j) * b⌉₊ + 2 : ℕ) : ℝ)) := by exact_mod_cast h
        rw [abs_of_neg (by linarith)]; linarith
      · have h1 : 2 * ((⌈(R / lam j) * b⌉₊ + 2 : ℕ) : ℝ) < (k.1 : ℝ) := by exact_mod_cast h
        rw [abs_of_pos (by linarith)]; exact h1
    have hN_gt : (R / lam j) * b < ((⌈(R / lam j) * b⌉₊ + 2 : ℕ) : ℝ) := by
      have h1 : (R / lam j) * b ≤ (⌈(R / lam j) * b⌉₊ : ℝ) := Nat.le_ceil _
      push_cast; linarith
    have hshift_gt : 2 * R < |lam j * (k.1 : ℝ) / b| := by
      rw [abs_div, abs_mul, abs_of_pos (hlam j), abs_of_pos hb, lt_div_iff₀ hb]
      have hmul : (R / lam j) * b * lam j = R * b := by field_simp [(hlam j).ne']
      nlinarith [hlam j]
    by_cases hγ : |γ| ≤ R
    · have hγ2 : R < |γ + lam j * (k.1 : ℝ) / b| := by
        linarith [show |lam j * (k.1 : ℝ) / b| ≤ |γ + lam j * (k.1 : ℝ) / b| + |γ| from
          by simpa [add_sub_cancel_left] using abs_sub (γ + lam j * (k.1 : ℝ) / b) γ]
      rw [hG_supp _ hγ2, norm_zero, mul_zero, mul_zero]
    · rw [hG_supp _ (lt_of_not_ge hγ), norm_zero, zero_mul, mul_zero]
  have hsigned_le : ∀ j : ℤ, |signed_err_j j| ≤ err_j j := fun j ↦ by
    let h_j : ℝ → ℂ := fun ω ↦ star (ψhat ω) * G (lam j * ω)
    have herr_cov : ∀ k : ℤ,
        (lam j / b) * ∫ ω : ℝ, ‖h_j ω * star (h_j (ω + (k : ℝ) / b))‖ ∂volume =
        b⁻¹ * ∫ γ : ℝ, ‖ψhat (γ / lam j) * ψhat (γ / lam j + (k : ℝ) / b)‖ *
          (‖G γ‖ * ‖G (γ + lam j * (k : ℝ) / b)‖) ∂volume := fun k ↦ by
      have hcov := Measure.integral_comp_div
        (fun ω : ℝ ↦ ‖h_j ω * star (h_j (ω + (k : ℝ) / b))‖) (lam j)
      simp only [abs_of_pos (hlam j), smul_eq_mul] at hcov
      have hintegrand : (fun γ : ℝ ↦ ‖h_j (γ / lam j) * star (h_j (γ / lam j + (k : ℝ) / b))‖) =
          fun γ : ℝ ↦ ‖ψhat (γ / lam j) * ψhat (γ / lam j + (k : ℝ) / b)‖ *
            (‖G γ‖ * ‖G (γ + lam j * (k : ℝ) / b)‖) := funext fun γ ↦ by
        simp only [h_j, norm_mul, norm_star]
        rw [mul_div_cancel₀ _ (hlam j).ne', show lam j * (γ / lam j + (k : ℝ) / b) =
          γ + lam j * (k : ℝ) / b by field_simp [(hlam j).ne', hb.ne']]
        ring
      rw [hintegrand] at hcov
      rw [hcov, div_eq_mul_inv, mul_comm (lam j) b⁻¹, mul_assoc]
    have hK_tsum : err_j j = ∑ k ∈ K j, b⁻¹ * ∫ γ : ℝ,
        ‖ψhat (γ / lam j) * ψhat (γ / lam j + (k : ℝ) / b)‖ *
          (‖G γ‖ * ‖G (γ + lam j * (k : ℝ) / b)‖) ∂volume := by
      have ht : err_j j = ∑ k ∈ K₀ j, b⁻¹ * ∫ γ : ℝ,
          ‖ψhat (γ / lam j) * ψhat (γ / lam j + (k.1 : ℝ) / b)‖ *
            (‖G γ‖ * ‖G (γ + lam j * (k.1 : ℝ) / b)‖) ∂volume :=
        tsum_eq_sum fun k hk ↦ by simp_rw [h_off_supp j k hk]; simp
      have hsub : (K₀ j).map (Function.Embedding.subtype _) = K j :=
        Finset.subtype_map_of_mem fun k hk ↦ (Finset.mem_erase.mp hk).1
      rw [ht, ← hsub, Finset.sum_map]
      rfl
    have h_norm_eq : ∀ (k : ℤ) (ω : ℝ),
        ‖ψhat (lam j * ω / lam j) * ψhat (lam j * ω / lam j + (k : ℝ) / b)‖ *
          (‖G (lam j * ω)‖ * ‖G (lam j * ω + lam j * (k : ℝ) / b)‖) =
        ‖h_j ω * star (h_j (ω + (k : ℝ) / b))‖ := fun k ω ↦ by
      dsimp only [h_j]; simp only [norm_mul, norm_star]
      rw [show lam j * ω / lam j = ω by field_simp [(hlam j).ne'],
        show lam j * ω + lam j * (k : ℝ) / b = lam j * (ω + (k : ℝ) / b) by
          field_simp [(hlam j).ne', hb.ne']]; ring
    rw [hK_tsum]; dsimp only [signed_err_j]
    rw [abs_mul, abs_of_pos (div_pos (hlam j) hb)]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ ↦ abs_integral_le_integral_abs.trans
        (integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
          (((h_off_int j k).comp_mul_left' (hlam j).ne').congr (.of_forall (h_norm_eq k)))
          (.of_forall fun _ ↦ RCLike.abs_re_le_norm _))))
      (div_pos (hlam j) hb).le).trans_eq ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ herr_cov k
  have hdiag_enn : ∑' j : ℤ, ENNReal.ofReal (diag_j j) =
      ENNReal.ofReal b⁻¹ * ∫⁻ γ : ℝ, diag γ * ‖G γ‖ₑ ^ 2 ∂volume := by
    have h_each : ∀ j : ℤ, ENNReal.ofReal (diag_j j) =
        ENNReal.ofReal b⁻¹ * ∫⁻ γ : ℝ, ‖ψhat (γ / lam j)‖ₑ ^ 2 * ‖G γ‖ₑ ^ 2 ∂volume := fun j ↦ by
      rw [ENNReal.ofReal_mul (inv_pos.mpr hb).le,
        ofReal_integral_eq_lintegral_ofReal (h_diag_int j)
          (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact congrArg (ENNReal.ofReal b⁻¹ * ·) (lintegral_congr fun γ ↦ by
        rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
          ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm])
    simp_rw [h_each, ENNReal.tsum_mul_left]
    congr 1
    have ht := lintegral_tsum (μ := volume) (f := fun (j : ℤ) (γ : ℝ) ↦
        ‖ψhat (γ / lam j)‖ₑ ^ 2 * ‖G γ‖ₑ ^ 2)
      fun j ↦ (((hψhat_meas.comp (measurable_id.div_const _)).eNorm.pow_const 2).mul
        (hG_meas.eNorm.pow_const 2)).aemeasurable
    rw [← ht]
    exact lintegral_congr fun γ ↦ by simp only [diag, waveletDiagSum_apply, ENNReal.tsum_mul_right]
  have herr_enn : ∑' j : ℤ, ENNReal.ofReal (err_j j) ≤
      ENNReal.ofReal b⁻¹ * ∫⁻ γ : ℝ, off γ * ‖G γ‖ₑ ^ 2 ∂volume := by
    have h_each : ∀ j : ℤ, ENNReal.ofReal (err_j j) =
        ENNReal.ofReal b⁻¹ * ∑' k : {k : ℤ // k ≠ 0}, ∫⁻ γ : ℝ,
          ‖ψhat (γ / lam j) * ψhat (γ / lam j + (k.1 : ℝ) / b)‖ₑ *
            (‖G γ‖ₑ * ‖G (γ + lam j * (k.1 : ℝ) / b)‖ₑ) ∂volume := fun j ↦ by
      have hterm_eq : ∀ k : {k : ℤ // k ≠ 0},
          ENNReal.ofReal (b⁻¹ * ∫ γ : ℝ, ‖ψhat (γ / lam j) * ψhat (γ / lam j + (k.1 : ℝ) / b)‖ *
            (‖G γ‖ * ‖G (γ + lam j * (k.1 : ℝ) / b)‖) ∂volume) =
          ENNReal.ofReal b⁻¹ * ∫⁻ γ : ℝ,
            ‖ψhat (γ / lam j) * ψhat (γ / lam j + (k.1 : ℝ) / b)‖ₑ *
              (‖G γ‖ₑ * ‖G (γ + lam j * (k.1 : ℝ) / b)‖ₑ) ∂volume := fun k ↦ by
        rw [ENNReal.ofReal_mul (inv_pos.mpr hb).le,
          ofReal_integral_eq_lintegral_ofReal (h_off_int j k.1)
            (.of_forall fun _ ↦ mul_nonneg (norm_nonneg _)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
        exact congrArg (ENNReal.ofReal b⁻¹ * ·) (lintegral_congr fun γ ↦ by
          rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (norm_nonneg _),
            ofReal_norm, ofReal_norm, ofReal_norm])
      have hfin1 : err_j j = ∑ k ∈ K₀ j, b⁻¹ * ∫ γ : ℝ,
          ‖ψhat (γ / lam j) * ψhat (γ / lam j + (k.1 : ℝ) / b)‖ *
            (‖G γ‖ * ‖G (γ + lam j * (k.1 : ℝ) / b)‖) ∂volume :=
        tsum_eq_sum fun k hk ↦ by simp_rw [h_off_supp j k hk]; simp
      have hfin2 : ∑' k : {k : ℤ // k ≠ 0}, ENNReal.ofReal b⁻¹ * ∫⁻ γ : ℝ,
            ‖ψhat (γ / lam j) * ψhat (γ / lam j + (k.1 : ℝ) / b)‖ₑ *
              (‖G γ‖ₑ * ‖G (γ + lam j * (k.1 : ℝ) / b)‖ₑ) ∂volume =
          ∑ k ∈ K₀ j, ENNReal.ofReal b⁻¹ * ∫⁻ γ : ℝ,
            ‖ψhat (γ / lam j) * ψhat (γ / lam j + (k.1 : ℝ) / b)‖ₑ *
              (‖G γ‖ₑ * ‖G (γ + lam j * (k.1 : ℝ) / b)‖ₑ) ∂volume := by
        refine tsum_eq_sum fun k hk ↦ ?_
        have hzero : ∀ γ : ℝ, ‖ψhat (γ / lam j) * ψhat (γ / lam j + (k.1 : ℝ) / b)‖ₑ *
            (‖G γ‖ₑ * ‖G (γ + lam j * (k.1 : ℝ) / b)‖ₑ) = 0 := fun γ ↦ by
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
            ← ENNReal.ofReal_mul (norm_nonneg _), h_off_supp j k hk γ, ENNReal.ofReal_zero]
        simp only [hzero, lintegral_zero, mul_zero]
      rw [hfin1, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (inv_pos.mpr hb).le
        (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)))), ← ENNReal.tsum_mul_left, hfin2]
      simp_rw [← hterm_eq]
    simp_rw [h_each, ENNReal.tsum_mul_left]
    exact mul_le_mul_right (wavelet_offDiag_ennreal_bound hlam hb ψhat hψhat_meas G hG_meas) _
  let D_int : ℝ≥0∞ := ENNReal.ofReal b⁻¹ * ∫⁻ γ : ℝ, diag γ * ‖G γ‖ₑ ^ 2 ∂volume
  let E_int : ℝ≥0∞ := ENNReal.ofReal b⁻¹ * ∫⁻ γ : ℝ, off γ * ‖G γ‖ₑ ^ 2 ∂volume
  have hDE_le : D_int + E_int ≤ waveletUpperBoundENN ψ lam b * ENNReal.ofReal (‖g‖ ^ 2) := by
    let B_ess := essSup (fun γ ↦ diag γ + off γ) volume
    have h_ae : ∀ᵐ γ ∂volume, (diag γ + off γ) * ‖G γ‖ₑ ^ 2 ≤ B_ess * ‖G γ‖ₑ ^ 2 :=
      (ENNReal.ae_le_essSup (fun γ ↦ diag γ + off γ)).mono fun γ hγ ↦ mul_le_mul_left hγ _
    have hadd_lint : (∫⁻ γ : ℝ, diag γ * ‖G γ‖ₑ ^ 2 ∂volume) +
          ∫⁻ γ : ℝ, off γ * ‖G γ‖ₑ ^ 2 ∂volume =
        ∫⁻ γ : ℝ, (diag γ + off γ) * ‖G γ‖ₑ ^ 2 ∂volume :=
      ((lintegral_add_left (hdiag_meas.mul (hG_meas.eNorm.pow_const 2)) _).symm).trans
        (lintegral_congr fun γ ↦ by simp only [Pi.mul_apply]; ring)
    calc D_int + E_int
        = ENNReal.ofReal b⁻¹ * ((∫⁻ γ : ℝ, diag γ * ‖G γ‖ₑ ^ 2 ∂volume) +
            ∫⁻ γ : ℝ, off γ * ‖G γ‖ₑ ^ 2 ∂volume) := by rw [mul_add]
      _ = ENNReal.ofReal b⁻¹ * ∫⁻ γ : ℝ, (diag γ + off γ) * ‖G γ‖ₑ ^ 2 ∂volume := by rw [hadd_lint]
      _ ≤ ENNReal.ofReal b⁻¹ * ∫⁻ γ : ℝ, B_ess * ‖G γ‖ₑ ^ 2 ∂volume :=
          mul_le_mul_right (lintegral_mono_ae h_ae) _
      _ = waveletUpperBoundENN ψ lam b * ENNReal.ofReal (‖g‖ ^ 2) := by
          rw [waveletUpperBoundENN_def, lintegral_const_mul _ (hG_meas.eNorm.pow_const 2),
            hG_norm_sq, ← mul_assoc]
  have hDE_lt_top : D_int + E_int < ⊤ :=
    hDE_le.trans_lt (ENNReal.mul_lt_top hB ENNReal.ofReal_lt_top)
  have hD_ne_top : D_int ≠ ⊤ := (lt_of_le_of_lt le_self_add hDE_lt_top).ne
  have hE_ne_top : E_int ≠ ⊤ := (lt_of_le_of_lt le_add_self hDE_lt_top).ne
  have hdiag_sum : Summable diag_j := by
    refine (ENNReal.summable_toReal ?_).congr fun j ↦ ENNReal.toReal_ofReal (hdiag_j_nn j)
    rw [hdiag_enn]; exact hD_ne_top
  have herr_sum : Summable err_j := by
    refine (ENNReal.summable_toReal ?_).congr fun j ↦ ENNReal.toReal_ofReal (herr_j_nn j)
    exact (herr_enn.trans_lt (lt_of_le_of_lt le_add_self hDE_lt_top)).ne
  have hsigned_sum : Summable signed_err_j :=
    Summable.of_norm_bounded herr_sum fun j ↦ by simpa [Real.norm_eq_abs] using hsigned_le j
  have hsum_prod : Summable (fun jk : ℤ × ℤ ↦
      ‖⟪Lp.fourierTransformₗᵢ ℝ ℂ (irregWaveletSystemLp ψ lam hlam b jk), g⟫_ℂ‖ ^ 2) :=
    (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mpr
      ⟨fun j ↦ (h_row j).1, (hdiag_sum.add hsigned_sum).congr fun j ↦ ((h_row j).2).symm⟩
  have htsum_eq : ∑' jk : ℤ × ℤ,
        ‖⟪Lp.fourierTransformₗᵢ ℝ ℂ (irregWaveletSystemLp ψ lam hlam b jk), g⟫_ℂ‖ ^ 2 =
      (∑' j : ℤ, diag_j j) + (∑' j : ℤ, signed_err_j j) := by
    rw [hsum_prod.tsum_prod]; simp_rw [fun j ↦ (h_row j).2]; exact hdiag_sum.tsum_add hsigned_sum
  refine ⟨hsum_prod, ?_, ?_⟩
  · let A_ess := essInf (fun γ ↦ diag γ - off γ) volume
    have hA_ess_pos : 0 < A_ess := by
      by_contra h0
      have hle0 : A_ess = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt h0)
      rw [waveletLowerBoundENN_def] at hA
      change 0 < ENNReal.ofReal b⁻¹ * A_ess at hA; simp [hle0] at hA
    have h_ae : ∀ᵐ γ ∂volume, A_ess * ‖G γ‖ₑ ^ 2 + off γ * ‖G γ‖ₑ ^ 2 ≤ diag γ * ‖G γ‖ₑ ^ 2 := by
      filter_upwards [ae_essInf_le (f := fun γ ↦ diag γ - off γ) (μ := volume)] with γ hγ
      have hoff_le : off γ ≤ diag γ := (tsub_pos_iff_lt.mp (hA_ess_pos.trans_le hγ)).le
      calc A_ess * ‖G γ‖ₑ ^ 2 + off γ * ‖G γ‖ₑ ^ 2 = (A_ess + off γ) * ‖G γ‖ₑ ^ 2 := by ring
        _ ≤ ((diag γ - off γ) + off γ) * ‖G γ‖ₑ ^ 2 := mul_le_mul_left (add_le_add_left hγ _) _
        _ = diag γ * ‖G γ‖ₑ ^ 2 := by rw [tsub_add_cancel_of_le hoff_le]
    have h_low_enn : waveletLowerBoundENN ψ lam b * ENNReal.ofReal (‖g‖ ^ 2) + E_int ≤ D_int := by
      have hadd_low : (∫⁻ γ : ℝ, A_ess * ‖G γ‖ₑ ^ 2 ∂volume) +
            ∫⁻ γ : ℝ, off γ * ‖G γ‖ₑ ^ 2 ∂volume =
          ∫⁻ γ : ℝ, (A_ess * ‖G γ‖ₑ ^ 2 + off γ * ‖G γ‖ₑ ^ 2) ∂volume :=
        (lintegral_add_left (measurable_const.mul (hG_meas.eNorm.pow_const 2)) _).symm
      calc waveletLowerBoundENN ψ lam b * ENNReal.ofReal (‖g‖ ^ 2) + E_int
          = ENNReal.ofReal b⁻¹ * ((∫⁻ γ : ℝ, A_ess * ‖G γ‖ₑ ^ 2 ∂volume) +
              ∫⁻ γ : ℝ, off γ * ‖G γ‖ₑ ^ 2 ∂volume) := by
            rw [waveletLowerBoundENN_def, mul_assoc, ← hG_norm_sq,
              ← lintegral_const_mul _ (hG_meas.eNorm.pow_const 2), mul_add]
        _ = ENNReal.ofReal b⁻¹ * ∫⁻ γ : ℝ, (A_ess * ‖G γ‖ₑ ^ 2 + off γ * ‖G γ‖ₑ ^ 2) ∂volume := by
            rw [hadd_low]
        _ ≤ ENNReal.ofReal b⁻¹ * ∫⁻ γ : ℝ, diag γ * ‖G γ‖ₑ ^ 2 ∂volume :=
            mul_le_mul_right (lintegral_mono_ae h_ae) _
        _ = D_int := rfl
    have h_low_real := ENNReal.toReal_mono hD_ne_top h_low_enn
    rw [ENNReal.toReal_add (ENNReal.mul_lt_top hA_ne_top.lt_top ENNReal.ofReal_lt_top).ne hE_ne_top,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at h_low_real
    have hD_real : D_int.toReal = ∑' j : ℤ, diag_j j := by
      dsimp only [D_int]; rw [← hdiag_enn, ← ENNReal.ofReal_tsum_of_nonneg hdiag_j_nn hdiag_sum,
        ENNReal.toReal_ofReal (tsum_nonneg hdiag_j_nn)]
    have herr_le_E : ∑' j : ℤ, err_j j ≤ E_int.toReal := by
      refine (ENNReal.toReal_ofReal (tsum_nonneg herr_j_nn)).symm.trans_le
        (ENNReal.toReal_mono hE_ne_top ?_)
      rw [ENNReal.ofReal_tsum_of_nonneg herr_j_nn herr_sum]; exact herr_enn
    have h_neg_err : -(∑' j : ℤ, err_j j) ≤ ∑' j : ℤ, signed_err_j j := by
      rw [← tsum_neg]
      exact herr_sum.neg.tsum_le_tsum (fun j ↦ (abs_le.mp (hsigned_le j)).1) hsigned_sum
    rw [htsum_eq]; linarith
  · have h_signed_le_err := hsigned_sum.tsum_le_tsum (fun j ↦ (abs_le.mp (hsigned_le j)).2) herr_sum
    have h_sum_enn : ENNReal.ofReal ((∑' j : ℤ, diag_j j) + (∑' j : ℤ, err_j j)) ≤
        D_int + E_int := by
      rw [ENNReal.ofReal_add (tsum_nonneg hdiag_j_nn) (tsum_nonneg herr_j_nn),
        ENNReal.ofReal_tsum_of_nonneg hdiag_j_nn hdiag_sum,
        ENNReal.ofReal_tsum_of_nonneg herr_j_nn herr_sum, hdiag_enn]
      exact add_le_add le_rfl herr_enn
    have h_up_real := ENNReal.toReal_mono (ENNReal.mul_lt_top hB ENNReal.ofReal_lt_top).ne
      (h_sum_enn.trans hDE_le)
    rw [ENNReal.toReal_ofReal (add_nonneg (tsum_nonneg hdiag_j_nn) (tsum_nonneg herr_j_nn)),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at h_up_real
    rw [htsum_eq]; linarith

/-- **Irregular wavelet frame criterion**: if `{lam j}_{j ∈ ℤ}` are positive scales, `b > 0`,
`ψ ∈ L²(ℝ, ℂ)`, `waveletUpperBoundENN ψ lam b < ⊤`, and `0 < waveletLowerBoundENN ψ lam b`, then
`irregWaveletSystemLp ψ lam hlam b` is a Hilbert frame for `L²(ℝ, ℂ)` with frame bounds
`(waveletLowerBoundENN ψ lam b).toReal` and `(waveletUpperBoundENN ψ lam b).toReal`. -/
theorem isHilbertFrame_irregWaveletSystemLp {lam : ℤ → ℝ} (hlam : ∀ j, 0 < lam j)
    {b : ℝ} (hb : 0 < b) (ψ : Lp ℂ 2 (volume : Measure ℝ))
    (hB : waveletUpperBoundENN ψ lam b < ⊤)
    (hA : 0 < waveletLowerBoundENN ψ lam b) :
    IsHilbertFrame ℂ (irregWaveletSystemLp ψ lam hlam b)
      (waveletLowerBoundENN ψ lam b).toReal (waveletUpperBoundENN ψ lam b).toReal := by
  have hle_enn := waveletLowerBoundENN_le_waveletUpperBoundENN ψ lam b
  have hA_ne_top : waveletLowerBoundENN ψ lam b ≠ ⊤ := (hle_enn.trans_lt hB).ne
  have hA_pos : 0 < (waveletLowerBoundENN ψ lam b).toReal := ENNReal.toReal_pos hA.ne' hA_ne_top
  have hAB_real : (waveletLowerBoundENN ψ lam b).toReal ≤ (waveletUpperBoundENN ψ lam b).toReal :=
    ENNReal.toReal_mono hB.ne hle_enn
  rw [← isHilbertFrame_map_linearIsometryEquiv_iff (Lp.fourierTransformₗᵢ ℝ ℂ)]
  exact isHilbertFrame_of_dense hA_pos hAB_real dense_boundedCompactLpSet fun g hg ↦
    wavelet_frame_bounds_on_boundedCompact hlam hb ψ hB hA hA_ne_top hg

/-! ### Real-bound corollaries and standard wavelet specialization -/

private lemma waveletDiagSum_of_summable {ψhat : ℝ → ℂ} {lam : ℤ → ℝ} {γ : ℝ}
    (hs : Summable (fun j : ℤ ↦ ‖ψhat (γ / lam j)‖ ^ 2)) :
    waveletDiagSum ψhat lam γ = ENNReal.ofReal (∑' j : ℤ, ‖ψhat (γ / lam j)‖ ^ 2) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs, waveletDiagSum_apply]
  exact tsum_congr fun j ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private lemma isHilbertFrame_irregWaveletSystemLp_of_ennBounds
    {lam : ℤ → ℝ} (hlam : ∀ j, 0 < lam j) {b C₁ C₂ : ℝ} (hb : 0 < b)
    (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂) (ψ : Lp ℂ 2 (volume : Measure ℝ))
    (hup : ∀ᵐ γ ∂volume,
      waveletDiagSum (Lp.fourierTransformₗᵢ ℝ ℂ ψ) lam γ +
        waveletOffDiagSum (Lp.fourierTransformₗᵢ ℝ ℂ ψ) lam b γ ≤ ENNReal.ofReal C₂)
    (hlow : ∀ᵐ γ ∂volume,
      ENNReal.ofReal C₁ ≤ waveletDiagSum (Lp.fourierTransformₗᵢ ℝ ℂ ψ) lam γ -
        waveletOffDiagSum (Lp.fourierTransformₗᵢ ℝ ℂ ψ) lam b γ) :
    IsHilbertFrame ℂ (irregWaveletSystemLp ψ lam hlam b)
      (C₁ / b) (C₂ / b) := by
  have hB_enn : waveletUpperBoundENN ψ lam b ≤ ENNReal.ofReal (C₂ / b) := by
    rw [waveletUpperBoundENN_def, div_eq_mul_inv, mul_comm C₂ b⁻¹,
      ENNReal.ofReal_mul (inv_pos.mpr hb).le]
    exact mul_le_mul_right (essSup_le_of_ae_le (ENNReal.ofReal C₂) hup) _
  have hA_enn : ENNReal.ofReal (C₁ / b) ≤ waveletLowerBoundENN ψ lam b := by
    rw [waveletLowerBoundENN_def, div_eq_mul_inv, mul_comm C₁ b⁻¹,
      ENNReal.ofReal_mul (inv_pos.mpr hb).le]
    exact mul_le_mul_right (le_essInf_of_ae_le (ENNReal.ofReal C₁) hlow) _
  have hB_lt : waveletUpperBoundENN ψ lam b < ⊤ := hB_enn.trans_lt ENNReal.ofReal_lt_top
  have hA_pos : 0 < waveletLowerBoundENN ψ lam b :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (div_pos hC₁ hb)) hA_enn
  have hA_ne_top : waveletLowerBoundENN ψ lam b ≠ ⊤ :=
    ((waveletLowerBoundENN_le_waveletUpperBoundENN ψ lam b).trans_lt hB_lt).ne
  refine isHilbertFrame_mono (isHilbertFrame_irregWaveletSystemLp hlam hb ψ hB_lt hA_pos)
    (div_pos hC₁ hb)
    (by simpa only [ENNReal.toReal_ofReal (div_pos hC₁ hb).le] using
      ENNReal.toReal_mono hA_ne_top hA_enn)
    (by simpa only [ENNReal.toReal_ofReal (div_pos (hC₁.trans_le hC₁₂) hb).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hB_enn)

/-- Real-valued formulation of the irregular wavelet frame criterion via almost-everywhere
upper and lower bounds `C₁ ≤ diag - off` and `diag + off ≤ C₂`. -/
theorem isHilbertFrame_irregWaveletSystemLp_of_ae_bounds
    {lam : ℤ → ℝ} (hlam : ∀ j, 0 < lam j) {b C₁ C₂ : ℝ} (hb : 0 < b)
    (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂) (ψ : Lp ℂ 2 (volume : Measure ℝ))
    (hbounds : ∀ᵐ γ ∂volume,
      Summable (fun j : ℤ ↦ ‖(Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) (γ / lam j)‖ ^ 2) ∧
      (∀ k : {k : ℤ // k ≠ 0}, Summable (fun j : ℤ ↦
        ‖(Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) (γ / lam j) *
          (Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) (γ / lam j + (k.1 : ℝ) / b)‖)) ∧
      Summable (fun k : {k : ℤ // k ≠ 0} ↦ ∑' j : ℤ,
        ‖(Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) (γ / lam j) *
          (Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) (γ / lam j + (k.1 : ℝ) / b)‖) ∧
      C₁ ≤ (∑' j : ℤ, ‖(Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) (γ / lam j)‖ ^ 2) -
        (∑' k : {k : ℤ // k ≠ 0}, ∑' j : ℤ,
          ‖(Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) (γ / lam j) *
            (Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) (γ / lam j + (k.1 : ℝ) / b)‖) ∧
      (∑' j : ℤ, ‖(Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) (γ / lam j)‖ ^ 2) +
        (∑' k : {k : ℤ // k ≠ 0}, ∑' j : ℤ,
          ‖(Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) (γ / lam j) *
            (Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) (γ / lam j + (k.1 : ℝ) / b)‖) ≤ C₂) :
    IsHilbertFrame ℂ (irregWaveletSystemLp ψ lam hlam b)
      (C₁ / b) (C₂ / b) := by
  let ψhat : ℝ → ℂ := (Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ)
  have hoff_eq : ∀ᵐ γ ∂volume, waveletOffDiagSum ψhat lam b γ =
      ENNReal.ofReal (∑' k : {k : ℤ // k ≠ 0}, ∑' j : ℤ,
        ‖ψhat (γ / lam j) * ψhat (γ / lam j + (k.1 : ℝ) / b)‖) :=
    hbounds.mono fun γ ⟨_, hs_in, hs_out, _⟩ ↦ by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hs_out,
        waveletOffDiagSum_apply]
      exact tsum_congr fun k ↦ by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) (hs_in k)]
        exact tsum_congr fun j ↦ by rw [ofReal_norm]
  refine isHilbertFrame_irregWaveletSystemLp_of_ennBounds hlam hb hC₁ hC₁₂ ψ ?_ ?_
  · filter_upwards [hbounds, hoff_eq] with γ ⟨hs, _, _, _, hup⟩ ho
    rw [waveletDiagSum_of_summable hs, ho, ← ENNReal.ofReal_add (tsum_nonneg fun _ ↦ sq_nonneg _)
      (tsum_nonneg fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hup
  · filter_upwards [hbounds, hoff_eq] with γ ⟨hs, _, _, hlow, _⟩ ho
    rw [waveletDiagSum_of_summable hs, ho,
      ← ENNReal.ofReal_sub _ (tsum_nonneg fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hlow

/-- Painless bandlimited irregular wavelet frame criterion: when the off-diagonal cross-sum
`waveletOffDiagSum` vanishes almost everywhere and the diagonal sum lies a.e. in `[C₁, C₂]`
with `0 < C₁ ≤ C₂`, `irregWaveletSystemLp ψ lam hlam b` is a `(C₁ / b, C₂ / b)`-Hilbert frame. -/
theorem isHilbertFrame_irregWaveletSystemLp_of_offDiag_zero
    {lam : ℤ → ℝ} (hlam : ∀ j, 0 < lam j) {b C₁ C₂ : ℝ} (hb : 0 < b)
    (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂) (ψ : Lp ℂ 2 (volume : Measure ℝ))
    (hoff : waveletOffDiagSum (Lp.fourierTransformₗᵢ ℝ ℂ ψ) lam b =ᵐ[volume] 0)
    (hdiag : ∀ᵐ γ ∂volume,
      Summable (fun j : ℤ ↦ ‖(Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) (γ / lam j)‖ ^ 2) ∧
      C₁ ≤ (∑' j : ℤ, ‖(Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) (γ / lam j)‖ ^ 2) ∧
      (∑' j : ℤ, ‖(Lp.fourierTransformₗᵢ ℝ ℂ ψ : ℝ → ℂ) (γ / lam j)‖ ^ 2) ≤ C₂) :
    IsHilbertFrame ℂ (irregWaveletSystemLp ψ lam hlam b)
      (C₁ / b) (C₂ / b) := by
  refine isHilbertFrame_irregWaveletSystemLp_of_ennBounds hlam hb hC₁ hC₁₂ ψ ?_ ?_
  · filter_upwards [hdiag, hoff] with γ ⟨hs, _, hup⟩ ho
    rw [waveletDiagSum_of_summable hs, ho, Pi.zero_apply, add_zero]
    exact ENNReal.ofReal_le_ofReal hup
  · filter_upwards [hdiag, hoff] with γ ⟨hs, hlow, _⟩ ho
    rw [waveletDiagSum_of_summable hs, ho, Pi.zero_apply, tsub_zero]
    exact ENNReal.ofReal_le_ofReal hlow

/-- Standard wavelet specialization of the frame criterion for
`{D_{a ^ j} T_{k b} ψ}_{j, k ∈ ℤ}`. -/
theorem isHilbertFrame_waveletSystemLp {a : ℝ} (ha : 0 < a) {b : ℝ} (hb : 0 < b)
    (ψ : Lp ℂ 2 (volume : Measure ℝ))
    (hB : waveletUpperBoundENN ψ (fun j ↦ a ^ j) b < ⊤)
    (hA : 0 < waveletLowerBoundENN ψ (fun j ↦ a ^ j) b) :
    IsHilbertFrame ℂ (waveletSystemLp ψ a ha b)
      (waveletLowerBoundENN ψ (fun j ↦ a ^ j) b).toReal
      (waveletUpperBoundENN ψ (fun j ↦ a ^ j) b).toReal := by
  rw [waveletSystemLp_def]
  exact isHilbertFrame_irregWaveletSystemLp (fun j ↦ zpow_pos ha j) hb ψ hB hA

/-! ### Concrete non-vacuity witness: Shannon tight wavelet frame -/

private def shannonFreqSet : Set ℝ := Set.Ico (-1 : ℝ) (-(1 / 2)) ∪ Set.Ico (1 / 2 : ℝ) 1

private lemma measurableSet_shannonFreqSet : MeasurableSet shannonFreqSet :=
  measurableSet_Ico.union measurableSet_Ico

private lemma volume_shannonFreqSet_ne_top : volume shannonFreqSet ≠ ⊤ :=
  ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
    ⟨by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top,
     by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩)).ne

/-- The Shannon wavelet in `L²(ℝ, ℂ)`, defined via the inverse Fourier transform as the unique
`L²` function whose Fourier transform is `1_{[-1, -1/2) ∪ [1/2, 1)}`. -/
def shannonWaveletLp : Lp ℂ 2 (volume : Measure ℝ) :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).symm
    (indicatorConstLp 2 measurableSet_shannonFreqSet volume_shannonFreqSet_ne_top (1 : ℂ))

/-- Almost-everywhere Fourier transform of `shannonWaveletLp`:
`𝓕 shannonWaveletLp =ᵐ[volume] indicator ([-1, -1/2) ∪ [1/2, 1)) 1`. -/
theorem coeFn_fourierTransform_shannonWaveletLp :
    (⇑(Lp.fourierTransformₗᵢ ℝ ℂ shannonWaveletLp) : ℝ → ℂ) =ᵐ[volume]
      (Set.Ico (-1 : ℝ) (-(1 / 2)) ∪ Set.Ico (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) := by
  rw [shannonWaveletLp, (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply]
  exact indicatorConstLp_coeFn

/-- **Concrete tight wavelet frame witness**: the Shannon wavelet generates a `1`-tight (Parseval)
frame `{D_{2 ^ j} T_k ψ}_{j, k ∈ ℤ}` for `L²(ℝ, ℂ)`. -/
theorem isTightFrame_waveletSystemLp_shannon :
    IsTightFrame ℂ (waveletSystemLp shannonWaveletLp 2 two_pos 1) 1 := by
  rw [isTightFrame_iff, waveletSystemLp_def]
  let φ : ℝ → ℂ := shannonFreqSet.indicator (fun _ ↦ (1 : ℂ))
  have hlam_ne : ∀ j : ℤ, ((2 : ℝ) ^ j) ≠ 0 := fun j ↦ (zpow_pos two_pos j).ne'
  have hoff_φ : ∀ γ : ℝ, waveletOffDiagSum φ (fun j ↦ (2 : ℝ) ^ j) 1 γ = 0 := fun γ ↦ by
    rw [waveletOffDiagSum_apply]
    refine (tsum_congr fun k ↦ (tsum_congr fun j ↦ ?_).trans tsum_zero).trans tsum_zero
    set ω : ℝ := γ / (2 : ℝ) ^ j
    simp only [div_one]
    by_cases hω : ω ∈ shannonFreqSet
    · have hnot : ω + (k.1 : ℝ) ∉ shannonFreqSet := by
        have hk0 : k.1 ≠ 0 := k.2
        rcases hω with ⟨_, _⟩ | ⟨_, _⟩
        · rcases (show (1 : ℤ) ≤ k.1 ∨ k.1 ≤ -1 by omega) with hk | hk
          · by_cases hk' : k.1 = 1
            · rw [hk', Int.cast_one]; rintro (⟨_, _⟩ | ⟨_, _⟩) <;> linarith
            · have : (2 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast (by omega : 2 ≤ k.1)
              rintro (⟨_, _⟩ | ⟨_, _⟩) <;> linarith
          · have : (k.1 : ℝ) ≤ -1 := by exact_mod_cast hk
            rintro (⟨_, _⟩ | ⟨_, _⟩) <;> linarith
        · rcases (show (1 : ℤ) ≤ k.1 ∨ k.1 ≤ -1 by omega) with hk | hk
          · have : (1 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast hk
            rintro (⟨_, _⟩ | ⟨_, _⟩) <;> linarith
          · by_cases hk' : k.1 = -1
            · rw [hk', Int.cast_neg, Int.cast_one]; rintro (⟨_, _⟩ | ⟨_, _⟩) <;> linarith
            · have : (k.1 : ℝ) ≤ -2 := by exact_mod_cast (by omega : k.1 ≤ -2)
              rintro (⟨_, _⟩ | ⟨_, _⟩) <;> linarith
      simp [φ, Set.indicator_of_notMem hnot]
    · simp [φ, hω]
  have hoff_ae : waveletOffDiagSum (Lp.fourierTransformₗᵢ ℝ ℂ shannonWaveletLp)
      (fun j ↦ (2 : ℝ) ^ j) 1 =ᵐ[volume] 0 :=
    (waveletOffDiagSum_congr_ae coeFn_fourierTransform_shannonWaveletLp hlam_ne 1).trans
      (.of_forall fun γ ↦ hoff_φ γ)
  have hdiag_φ : ∀ γ : ℝ, γ ≠ 0 →
      ∃ j₀ : ℤ, ∀ j : ℤ, ‖φ (γ / (2 : ℝ) ^ j)‖ ^ 2 = if j = j₀ then 1 else 0 := fun γ hγ ↦ by
    have h2 : (1 : ℝ) < 2 := by norm_num
    have hzpow : ∀ j : ℤ, (2 : ℝ) ^ (j : ℝ) = (2 : ℝ) ^ j := fun j ↦ Real.rpow_intCast 2 j
    rcases lt_or_gt_of_ne hγ with hγ_neg | hγ_pos
    · let j₀ : ℤ := ⌈Real.logb 2 (-γ)⌉
      refine ⟨j₀, fun j ↦ ?_⟩
      have hpos : 0 < -γ := neg_pos.mpr hγ_neg
      have hpow_lt : (2 : ℝ) ^ (j₀ - 1 : ℤ) < -γ := by
        rw [← hzpow, Int.cast_sub, Int.cast_one, ← Real.lt_logb_iff_rpow_lt h2 hpos]
        simpa [j₀] using sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one (Real.logb 2 (-γ)))
      have hpow_le : -γ ≤ (2 : ℝ) ^ j₀ := by
        rw [← hzpow, ← Real.logb_le_iff_le_rpow h2 hpos]; exact Int.le_ceil _
      have hdiv_pos : (0 : ℝ) < (2 : ℝ) ^ j₀ := zpow_pos two_pos j₀
      have hdiv_sub : (2 : ℝ) ^ (j₀ - 1 : ℤ) = (2 : ℝ) ^ j₀ * (1 / 2) := by
        rw [zpow_sub₀ two_ne_zero, zpow_one]; ring
      by_cases hj : j = j₀
      · have hmem : γ / (2 : ℝ) ^ j₀ ∈ shannonFreqSet := by
          left; exact ⟨(le_div_iff₀ hdiv_pos).mpr (by linarith),
            (div_lt_iff₀ hdiv_pos).mpr (by linarith)⟩
        subst hj; simp [φ, Set.indicator_of_mem hmem]
      · have hnot : γ / (2 : ℝ) ^ j ∉ shannonFreqSet := by
          have hj_pos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos two_pos j
          rintro (⟨h1, h2'⟩ | ⟨h1, _⟩)
          · have hlt1 : (2 : ℝ) ^ (j - 1 : ℤ) < -γ := by
              rw [zpow_sub₀ two_ne_zero, zpow_one, div_lt_iff₀ two_pos]
              linarith [(div_lt_iff₀ hj_pos).mp h2']
            have hle2 : -γ ≤ (2 : ℝ) ^ j := by linarith [(le_div_iff₀ hj_pos).mp h1]
            rw [← hzpow] at hlt1 hle2
            rw [Int.cast_sub, Int.cast_one, ← Real.lt_logb_iff_rpow_lt h2 hpos] at hlt1
            rw [← Real.logb_le_iff_le_rpow h2 hpos] at hle2
            exact hj (Int.ceil_eq_iff.mpr ⟨hlt1, hle2⟩).symm
          · linarith [div_neg_of_neg_of_pos hγ_neg hj_pos]
        simp [hj, φ, Set.indicator_of_notMem hnot]
    · let j₀ : ℤ := ⌊Real.logb 2 γ⌋ + 1
      refine ⟨j₀, fun j ↦ ?_⟩
      have hpow_le : (2 : ℝ) ^ (j₀ - 1 : ℤ) ≤ γ := by
        rw [← hzpow, Int.cast_sub, Int.cast_one, ← Real.le_logb_iff_rpow_le h2 hγ_pos]
        simp [j₀, Int.floor_le]
      have hpow_lt : γ < (2 : ℝ) ^ j₀ := by
        rw [← hzpow, ← Real.logb_lt_iff_lt_rpow h2 hγ_pos]; simp [j₀, Int.lt_floor_add_one]
      have hdiv_pos : (0 : ℝ) < (2 : ℝ) ^ j₀ := zpow_pos two_pos j₀
      have hdiv_sub : (2 : ℝ) ^ (j₀ - 1 : ℤ) = (2 : ℝ) ^ j₀ * (1 / 2) := by
        rw [zpow_sub₀ two_ne_zero, zpow_one]; ring
      by_cases hj : j = j₀
      · have hmem : γ / (2 : ℝ) ^ j₀ ∈ shannonFreqSet := by
          right; exact ⟨(le_div_iff₀ hdiv_pos).mpr (by linarith),
            (div_lt_iff₀ hdiv_pos).mpr (by linarith)⟩
        subst hj; simp [φ, Set.indicator_of_mem hmem]
      · have hnot : γ / (2 : ℝ) ^ j ∉ shannonFreqSet := by
          have hj_pos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos two_pos j
          rintro (⟨_, h2'⟩ | ⟨h1, h2'⟩)
          · linarith [div_pos hγ_pos hj_pos]
          · have hle1 : (2 : ℝ) ^ (j - 1 : ℤ) ≤ γ := by
              rw [zpow_sub₀ two_ne_zero, zpow_one, div_le_iff₀ two_pos]
              linarith [(le_div_iff₀ hj_pos).mp h1]
            have hlt2 : γ < (2 : ℝ) ^ j := (div_lt_iff₀ hj_pos).mp h2' |>.trans_eq (one_mul _)
            rw [← hzpow] at hle1 hlt2
            rw [Int.cast_sub, Int.cast_one, ← Real.le_logb_iff_rpow_le h2 hγ_pos] at hle1
            rw [← Real.logb_lt_iff_lt_rpow h2 hγ_pos] at hlt2
            exact hj (by
              have hfl : ⌊Real.logb 2 γ⌋ = j - 1 :=
                Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
              dsimp [j₀]; omega)
        simp [hj, φ, Set.indicator_of_notMem hnot]
  have hdiag_ae : ∀ᵐ γ ∂volume,
      Summable (fun j : ℤ ↦ ‖(Lp.fourierTransformₗᵢ ℝ ℂ shannonWaveletLp : ℝ → ℂ)
        (γ / (2 : ℝ) ^ j)‖ ^ 2) ∧
      (1 : ℝ) ≤ (∑' j : ℤ, ‖(Lp.fourierTransformₗᵢ ℝ ℂ shannonWaveletLp : ℝ → ℂ)
        (γ / (2 : ℝ) ^ j)‖ ^ 2) ∧
      (∑' j : ℤ, ‖(Lp.fourierTransformₗᵢ ℝ ℂ shannonWaveletLp : ℝ → ℂ)
        (γ / (2 : ℝ) ^ j)‖ ^ 2) ≤ 1 := by
    have hall : ∀ j : ℤ, ∀ᵐ γ ∂volume,
        (Lp.fourierTransformₗᵢ ℝ ℂ shannonWaveletLp : ℝ → ℂ) (γ / (2 : ℝ) ^ j) =
          φ (γ / (2 : ℝ) ^ j) :=
      fun j ↦ (qmp_div_const (hlam_ne j)).ae_eq_comp coeFn_fourierTransform_shannonWaveletLp
    filter_upwards [ae_all_iff.mpr hall, compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))]
      with γ hγ hγ0
    obtain ⟨j₀, hj₀⟩ := hdiag_φ γ hγ0
    rw [show (fun j : ℤ ↦ ‖(Lp.fourierTransformₗᵢ ℝ ℂ shannonWaveletLp : ℝ → ℂ)
        (γ / (2 : ℝ) ^ j)‖ ^ 2) = fun j : ℤ ↦ if j = j₀ then (1 : ℝ) else 0 from
      funext fun j ↦ by rw [hγ j, hj₀ j]]
    refine ⟨summable_of_ne_finset_zero (s := {j₀}) fun j hj ↦ by simp_all, ?_⟩
    rw [tsum_ite_eq]; exact ⟨le_rfl, le_rfl⟩
  simpa only [div_one] using isHilbertFrame_irregWaveletSystemLp_of_offDiag_zero
    (fun j ↦ zpow_pos two_pos j) one_pos zero_lt_one le_rfl shannonWaveletLp hoff_ae hdiag_ae

end
end

end Papers.arxiv_2509_07503
