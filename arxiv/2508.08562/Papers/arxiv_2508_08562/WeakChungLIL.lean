module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Carfagnini, "A note on small
   probabilities for spherical random fields at a critical regime", arXiv:2508.08562 (v1),
   https://arxiv.org/abs/2508.08562. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_08562.Defs
public import Papers.arxiv_2508_08562.GradientSmallBall
public import Papers.arxiv_2508_08562.HarmonicProjection
public import Papers.arxiv_2508_08562.MetricGeometry
public import Papers.arxiv_2508_08562.RemainderField
public import Papers.arxiv_2508_08562.SmallBall
public import Papers.arxiv_2508_08562.TalagrandSmallBall

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Moments.Variance

/-!
# Failure of Chung's Law of the Iterated Logarithm at the Critical Regime

Formalizes the almost-sure frequent smallness (`ae_frequently_phi_mul_ballSup_lt`) and the
sharp critical small-radius Chung LIL limit $\liminf_{r \to 0^+} \phi(r) M_r(x) = 0$ almost
surely in `EReal` and coboundedly in `ℝ` (`ae_liminf_phi_mul_ballSup_eq_zero`) for any centered
isotropic spherical Gaussian field $T$ with critical $\ell^{-4}$ angular power spectrum decay,
deduces Proposition 3.3(i) (`prop_weak_Chung_part_i`, `prop_weak_Chung_part_i_of_smallBall`), and
refutes both Proposition 3.3(ii) (`not_prop_weak_Chung_part_ii`,
`not_prop_weak_Chung_part_ii_eventually`) and Theorem 2.4's Chung LIL
(`not_thm_main_new_chung_lil`, `not_thm_main_new_chung_lil_forall`).

## Main declarations

* `Papers.arxiv_2508_08562.ae_frequently_phi_mul_ballSup_lt`:
  almost surely, for every $\delta > 0$, $\phi(r) M_r(x) < \delta$ frequently as $r \to 0^+$.
* `Papers.arxiv_2508_08562.ae_liminf_phi_mul_ballSup_eq_zero`:
  $\liminf_{r \to 0^+} \phi(r) M_r(x) = 0$ almost surely in `EReal` (together with
  `Filter.IsCoboundedUnder (· ≥ ·)` and real `liminf`) under `IsotropicSphericalGaussianField`
  and `HasCriticalPowerSpectrum`.
* `Papers.arxiv_2508_08562.prop_weak_Chung_part_i`,
  `Papers.arxiv_2508_08562.prop_weak_Chung_part_i_of_smallBall`:
  Proposition 3.3(i) upper bound $p \le 2\sqrt{A_1}$ a.s. in
  `EReal`.
* `Papers.arxiv_2508_08562.not_prop_weak_Chung_part_ii`,
  `Papers.arxiv_2508_08562.not_prop_weak_Chung_part_ii_eventually`:
  refutations of Proposition 3.3(ii) both in `EReal` `liminf` and
  in eventual lower-bound form.
* `Papers.arxiv_2508_08562.not_thm_main_new_chung_lil`,
  `Papers.arxiv_2508_08562.not_thm_main_new_chung_lil_forall`:
  refutation of Theorem 2.4's Chung LIL (`\eqref{eqn.Chung.lil.sphere}`) in `EReal`.

## Source correspondence

* `Final_Paper.tex`:
  - Section 2.3 (lines 267–276, Theorem `\label{thm.main.new}`, `\eqref{eqn.Chung.lil.sphere}`):
    `not_thm_main_new_chung_lil`, `not_thm_main_new_chung_lil_forall`.
  - Section 3.2 (lines 405–420, Proposition `\label{prop.weak.Chung}`):
    `ae_frequently_phi_mul_ballSup_lt`, `ae_liminf_phi_mul_ballSup_eq_zero`,
    `prop_weak_Chung_part_i`, `prop_weak_Chung_part_i_of_smallBall`,
    `not_prop_weak_Chung_part_ii`, `not_prop_weak_Chung_part_ii_eventually`.

## Formalization notes

* `Final_Paper.tex:267-276`,
  `Final_Paper.tex:415-419` (`\label{prop.weak.Chung}` part (ii), `arXiv:2508.08562v1`):
  the claimed positive lower bound $p \ge \sqrt{A_2}$ and positive Chung LIL limit $p > 0$ do not
  hold; under critical $\ell^{-4}$ spectrum decay, $\liminf_{r \to 0^+} \phi(r) M_r(x) = 0$ a.s.
  in `EReal` (avoiding `Real.sSup Set.univ = 0` totalization artifacts).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2508_08562

/-! ### 1. Multivariate Gaussian Marginal Characterization and Dudley Entropy Helpers -/

private lemma one_half_lt_log_two_wk : (1 / 2 : ℝ) < Real.log 2 :=
  lt_trans (by norm_num) Real.log_two_gt_d9

private lemma isGaussianProcess_centered_map_eq_multivariateGaussian
    {K Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : K → Ω → ℝ} (hX_gp : IsGaussianProcess X P) (hX_meas : ∀ t, Measurable (X t))
    (hX_mem : ∀ t, MemLp (X t) 2 P) (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0)
    (F : Finset K) [DecidableEq F] :
    ∃ S : Matrix F F ℝ,
      P.map (fun ω ↦ WithLp.toLp 2 (fun i : F ↦ X i.1 ω)) = multivariateGaussian 0 S := by
  let S : Matrix F F ℝ := Matrix.of fun i j ↦ cov[X i.1, X j.1; P]
  have hS_psd : S.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; simp [S, covariance_comm])
      fun x ↦ ?_
    have hint_ij (i j : F) : Integrable (fun ω ↦ x i * X i.1 ω * (x j * X j.1 ω)) P :=
      ((hX_mem i.1).const_mul (x i)).integrable_mul ((hX_mem j.1).const_mul (x j))
    have hcov_eq (i j : F) : cov[X i.1, X j.1; P] = ∫ ω, X i.1 ω * X j.1 ω ∂P := by
      rw [covariance_eq_sub (hX_mem i.1) (hX_mem j.1), hX_mean i.1, hX_mean j.1, zero_mul,
        sub_zero]; rfl
    have hdot : star x ⬝ᵥ S.mulVec x = ∫ ω, (∑ i : F, x i * X i.1 ω) ^ 2 ∂P := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, S, Matrix.of_apply, hcov_eq]
      rw [show (fun ω ↦ (∑ i : F, x i * X i.1 ω) ^ 2) = fun ω ↦
          ∑ i : F, ∑ j : F, x i * X i.1 ω * (x j * X j.1 ω) from funext fun ω ↦ by
        rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _,
        integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [show (fun ω ↦ x i * X i.1 ω * (x j * X j.1 ω)) =
            fun ω ↦ (x i * x j) * (X i.1 ω * X j.1 ω) from funext fun _ ↦ by ring,
          integral_const_mul]; ring
    exact hdot ▸ integral_nonneg fun _ ↦ sq_nonneg _
  refine ⟨S, ?_⟩
  let Φ : Ω → EuclideanSpace ℝ F := fun ω ↦ WithLp.toLp 2 (fun i : F ↦ X i.1 ω)
  have hΦ_meas : Measurable Φ := (EuclideanSpace.equiv F ℝ).symm.continuous.measurable.comp
    (measurable_pi_iff.mpr fun i ↦ hX_meas i.1)
  let L : (F → ℝ) →L[ℝ] EuclideanSpace ℝ F :=
    (EuclideanSpace.equiv F ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hG1 : IsGaussian (P.map Φ) :=
    (((hX_gp.hasGaussianLaw F).map L).congr (.of_forall fun _ ↦ rfl)).isGaussian_map
  change P.map Φ = multivariateGaussian 0 S; refine IsGaussian.ext ?_ ?_
  · simp only [id_eq]; rw [integral_id_multivariateGaussian]; ext i
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (ι := F) i).integral_comp_comm
      (IsGaussian.integrable_id (μ := P.map Φ))
    simp only [id_eq] at hproj
    have hproj_map : ∫ u, u i ∂(P.map Φ) = ∫ ω, X i.1 ω ∂P :=
      integral_map hΦ_meas.aemeasurable
        (PiLp.continuous_apply 2 (fun _ : F ↦ ℝ) i).aestronglyMeasurable
    change (EuclideanSpace.proj (𝕜 := ℝ) (ι := F) i) (∫ u, u ∂(P.map Φ)) = 0
    rw [← hproj]; change ∫ u : EuclideanSpace ℝ F, u i ∂(P.map Φ) = 0; rw [hproj_map, hX_mean i.1]
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun F ℝ).toBasis fun i j ↦ ?_
    have hcoord (k : F) : (fun u : EuclideanSpace ℝ F ↦
        @inner ℝ _ _ ((EuclideanSpace.basisFun F ℝ).toBasis k) u) ∘ Φ =
        fun ω ↦ X k.1 ω := by ext ω; simp [Φ, PiLp.inner_apply]
    have haesm (k : F) : AEStronglyMeasurable (fun u : EuclideanSpace ℝ F ↦
        @inner ℝ _ _ ((EuclideanSpace.basisFun F ℝ).toBasis k) u) (P.map Φ) :=
      (continuous_const.inner continuous_id).aestronglyMeasurable
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov hG1.memLp_two_id,
      covariance_map (haesm i) (haesm j) hΦ_meas.aemeasurable,
      hcoord, hcoord, covarianceBilin_multivariateGaussian hS_psd]
    simp [S]

/-! ### 2. Dudley Entropy Bound and Tail Borel–Cantelli for the Remainder Field -/

private lemma dudley_remField_entropy_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Sphere2 → Ω → ℝ} {x : Sphere2} {r D_m K₀ δ_cov C_cov : ℝ}
    (hK₀ : 1 ≤ K₀) (hr : 0 < r) (hr_le : r ≤ D_m) (hδ_cov : δ_cov ∈ Set.Ioo 0 (1 / 2))
    (hC_cov : 0 < C_cov) {L_log : ℝ} (hL_log : 1 ≤ L_log)
    (hL_log_le : -Real.log D_m ≤ L_log)
    (m_T : MetricSpace (CanonicalMetricBall P T x r))
    (hdist_T : ∀ a b : CanonicalMetricBall P T x r,
      @dist _ m_T.toDist a b = canonicalMetric P T a.val b.val)
    (hcomp_T : @CompactSpace (CanonicalMetricBall P T x r) m_T.toUniformSpace.toTopologicalSpace)
    (hdiam_T : ∀ a b : CanonicalMetricBall P T x r, @dist _ m_T.toDist a b ≤ δ_cov)
    (hcov_T : ∀ ε ∈ Set.Ioo (0 : ℝ) δ_cov,
      ((@Metric.coveringNumber (CanonicalMetricBall P T x r)
        m_T.toPseudoEMetricSpace (Real.toNNReal ε) Set.univ).toNat : ℝ) ≤ C_cov * psi r ε)
    (pm' : PseudoMetricSpace (CanonicalMetricBall P T x r))
    (hpm'_dist : ∀ a b : CanonicalMetricBall P T x r,
      @dist _ pm'.toDist a b = min (K₀ * canonicalMetric P T a.val b.val) D_m) :
    @TotallyBounded (CanonicalMetricBall P T x r) pm'.toUniformSpace (Set.univ) ∧
      IntegrableOn (fun ε ↦ √(Real.log ((@Metric.coveringNumber (CanonicalMetricBall P T x r)
        pm'.toPseudoEMetricSpace (Real.toNNReal ε) Set.univ).toNat : ℝ))) (Set.Ioc 0 D_m) ∧
      @ProbabilityTheory.dudleyEntropyIntegral (CanonicalMetricBall P T x r)
        pm' D_m Set.univ ≤
          D_m * (√(Real.log (max 1 (C_cov * K₀ ^ 2 * (Real.log K₀ + L_log)))) + 4) := by
  let K := CanonicalMetricBall P T x r
  let B_log := Real.log K₀ + L_log
  let A := max 1 (C_cov * K₀ ^ 2 * B_log)
  have hDm_pos : 0 < D_m := lt_of_lt_of_le hr hr_le
  have hK₀_pos : 0 < K₀ := by linarith
  have hB_ge1 : 1 ≤ B_log := by linarith [Real.log_nonneg hK₀]
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA_pos : 0 < A := by linarith
  have hm_ed (a b : K) :
      @edist K m_T.toPseudoEMetricSpace.toEDist a b = ENNReal.ofReal (@dist K m_T.toDist a b) :=
    m_T.edist_dist a b
  have hcover_pull (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε / K₀ < δ_cov) :
      @Metric.coveringNumber K pm'.toPseudoEMetricSpace (Real.toNNReal ε) Set.univ ≤
        @Metric.coveringNumber K m_T.toPseudoEMetricSpace (Real.toNNReal (ε / K₀)) Set.univ ∧
      @Metric.coveringNumber K m_T.toPseudoEMetricSpace (Real.toNNReal (ε / K₀)) Set.univ ≠ ⊤ := by
    have hm_ne_top :
        @Metric.coveringNumber K m_T.toPseudoEMetricSpace
          (Real.toNNReal (ε / K₀)) (Set.univ : Set K) ≠ ⊤ := by
      have hcomp_tb : @TotallyBounded K m_T.toUniformSpace (Set.univ : Set K) :=
        @IsCompact.totallyBounded K m_T.toUniformSpace Set.univ
          (@CompactSpace.isCompact_univ K m_T.toUniformSpace.toTopologicalSpace hcomp_T)
      obtain ⟨F, hF_fin, hF_cov⟩ :=
        (@Metric.totallyBounded_iff K m_T.toPseudoMetricSpace Set.univ).mp hcomp_tb
          (ε / K₀) (div_pos hε0 hK₀_pos)
      refine ne_top_of_le_ne_top (Set.Finite.encard_lt_top hF_fin).ne
        (@Metric.IsCover.coveringNumber_le_encard K m_T.toPseudoEMetricSpace
          _ _ _ (Set.subset_univ _) fun y _ ↦ ?_)
      obtain ⟨c, hcF, hyc⟩ := Set.mem_iUnion₂.mp (hF_cov (Set.mem_univ y))
      refine ⟨c, hcF, ?_⟩
      change @edist K m_T.toPseudoEMetricSpace.toEDist y c ≤ (Real.toNNReal (ε / K₀) : ℝ≥0∞)
      rw [hm_ed, ← ENNReal.ofReal_coe_nnreal,
        Real.coe_toNNReal (ε / K₀) (div_pos hε0 hK₀_pos).le]
      exact ENNReal.ofReal_le_ofReal
        ((@Metric.mem_ball K m_T.toPseudoMetricSpace c y (ε / K₀)).mp hyc).le
    refine ⟨(@Metric.IsCover.coveringNumber_le_encard K pm'.toPseudoEMetricSpace
        _ _ _ (Set.subset_univ _) ?_).trans_eq
      (@Metric.encard_minimalCover K m_T.toPseudoEMetricSpace _ _ hm_ne_top), hm_ne_top⟩
    intro a _
    obtain ⟨c, hc_mem, hc_ed⟩ :=
      @Metric.isCover_minimalCover K m_T.toPseudoEMetricSpace _ _ hm_ne_top a (Set.mem_univ a)
    refine ⟨c, hc_mem, ?_⟩
    change @edist K pm'.toPseudoEMetricSpace.toEDist a c ≤ (Real.toNNReal ε : ℝ≥0∞)
    change @edist K m_T.toPseudoEMetricSpace.toEDist a c ≤ (Real.toNNReal (ε / K₀) : ℝ≥0∞) at hc_ed
    rw [hm_ed, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal (ε / K₀) (div_pos hε0 hK₀_pos).le,
      ENNReal.ofReal_le_ofReal_iff (div_pos hε0 hK₀_pos).le, hdist_T] at hc_ed
    rw [@edist_dist K pm' a c, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal ε hε0.le, hpm'_dist]
    exact ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans ((le_div_iff₀' hK₀_pos).mp hc_ed))
  have htb : @TotallyBounded K pm'.toUniformSpace (Set.univ : Set K) := by
    rw [@Metric.totallyBounded_iff K pm' Set.univ]; intro ε hε
    let ε' : ℝ := min (ε / 2) (K₀ * δ_cov / 2)
    have hδ0 : 0 < δ_cov := hδ_cov.1
    have hε'0 : 0 < ε' := lt_min (by positivity) (by positivity)
    have hε'1 : ε' / K₀ < δ_cov :=
      (div_le_div_of_nonneg_right (min_le_right _ _) hK₀_pos.le).trans_lt (by
        have hlt : (K₀ * δ_cov / 2) / K₀ = δ_cov / 2 := by field_simp [hK₀_pos.ne']
        linarith)
    let C := @Metric.minimalCover K m_T.toPseudoEMetricSpace (Real.toNNReal (ε' / K₀)) Set.univ
    have hm_ne_top := (hcover_pull ε' hε'0 hε'1).2
    have hC_fin : C.Finite := Set.encard_lt_top_iff.mp <| by
      rw [@Metric.encard_minimalCover K m_T.toPseudoEMetricSpace _ _ hm_ne_top]
      exact lt_top_iff_ne_top.mpr hm_ne_top
    refine ⟨C, hC_fin, fun a _ ↦ Set.mem_iUnion₂.mpr ?_⟩
    obtain ⟨c, hcC, hc_ed⟩ :=
      @Metric.isCover_minimalCover K m_T.toPseudoEMetricSpace _ _ hm_ne_top a (Set.mem_univ a)
    refine ⟨c, hcC, ?_⟩
    change @edist K m_T.toPseudoEMetricSpace.toEDist a c ≤ (Real.toNNReal (ε' / K₀) : ℝ≥0∞) at hc_ed
    rw [hm_ed, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal (ε' / K₀) (div_pos hε'0 hK₀_pos).le,
      ENNReal.ofReal_le_ofReal_iff (div_pos hε'0 hK₀_pos).le, hdist_T] at hc_ed
    have hd : @dist K pm'.toDist a c ≤ ε' :=
      (hpm'_dist a c).le.trans ((min_le_left _ _).trans ((le_div_iff₀' hK₀_pos).mp hc_ed))
    exact (@Metric.mem_ball K pm' c a ε).mpr
      (lt_of_le_of_lt hd ((min_le_left _ _).trans_lt (half_lt_self hε)))
  have hcov_ne_top (s : ℝ) (hs : 0 < s) :
      @Metric.coveringNumber K pm'.toPseudoEMetricSpace (Real.toNNReal s) Set.univ ≠ ⊤ := by
    obtain ⟨t, ht_fin, ht_cov⟩ := (@Metric.totallyBounded_iff K pm' Set.univ).mp htb s hs
    refine ne_top_of_le_ne_top (Set.Finite.encard_lt_top ht_fin).ne
      (@Metric.IsCover.coveringNumber_le_encard K pm'.toPseudoEMetricSpace
        _ _ _ (Set.subset_univ _) fun y _ ↦ ?_)
    obtain ⟨c, hct, hyc⟩ := Set.mem_iUnion₂.mp (ht_cov (Set.mem_univ y))
    refine ⟨c, hct, ?_⟩
    change @edist K pm'.toPseudoEMetricSpace.toEDist y c ≤ (Real.toNNReal s : ℝ≥0∞)
    rw [@edist_dist K pm' y c, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal s hs.le]
    exact ENNReal.ofReal_le_ofReal ((@Metric.mem_ball K pm' c y s).mp hyc).le
  have haesm : AEStronglyMeasurable
      (fun ε : ℝ ↦ √(Real.log ((@Metric.coveringNumber K pm'.toPseudoEMetricSpace
        (Real.toNNReal ε) Set.univ).toNat : ℝ))) (volume.restrict (Set.Ioc 0 D_m)) := by
    let g : ℕ → ℝ → ℝ := fun n ε ↦
      √(Real.log ((@Metric.coveringNumber K pm'.toPseudoEMetricSpace
        (Real.toNNReal (max ε (1 / (n + 1 : ℝ)))) Set.univ).toNat : ℝ))
    refine aestronglyMeasurable_of_tendsto_ae (f := g) Filter.atTop ?_ ?_
    · intro n
      have hanti : Antitone (fun ε : ℝ ↦
          ((@Metric.coveringNumber K pm'.toPseudoEMetricSpace
            (Real.toNNReal (max ε (1 / (n + 1 : ℝ)))) Set.univ).toNat : ℝ)) := fun a b hab ↦
        Nat.cast_le.mpr (ENat.toNat_le_toNat
          (@Metric.coveringNumber_anti K pm'.toPseudoEMetricSpace
            Set.univ _ _ (Real.toNNReal_le_toNNReal (max_le_max_right _ hab)))
          (hcov_ne_top (max a (1 / (n + 1 : ℝ))) (lt_max_of_lt_right (by positivity))))
      exact (Real.continuous_sqrt.measurable.comp
        (Real.measurable_log.comp hanti.measurable)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with ε hε
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε.1
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have hlt : 1 / (n + 1 : ℝ) ≤ ε :=
        (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.succ_le_succ hn)).trans hN.le
      simp only [g, max_eq_left hlt]
  let rhs : ℝ → ℝ := fun ε ↦ √(Real.log A) + √6 * (ε * D_m⁻¹) ^ (-1 / 4 : ℝ)
  have hpt (ε : ℝ) (hε : ε ∈ Set.Ioc 0 D_m) :
      √(Real.log ((@Metric.coveringNumber K pm'.toPseudoEMetricSpace
        (Real.toNNReal ε) Set.univ).toNat : ℝ)) ≤ rhs ε := by
    let u : ℝ := ε / D_m
    have hu0 : 0 < u := div_pos hε.1 hDm_pos
    have hu1 : u ≤ 1 := (div_le_one hDm_pos).mpr hε.2
    have hrhs_eq : rhs ε = √(Real.log A) + √6 * u ^ (-1 / 4 : ℝ) := by
      dsimp [rhs, u]; rw [div_eq_mul_inv ε D_m]
    have hsqrt_bnd : √(Real.log (A * u ^ (-3 : ℝ))) ≤ rhs ε := by
      have hlogA_nn : 0 ≤ Real.log A := Real.log_nonneg hA1
      have hneg_log_nn : 0 ≤ -Real.log u := neg_nonneg.mpr (Real.log_nonpos hu0.le hu1)
      have hlog_urpow : -Real.log u ≤ 2 * (u ^ (-1 / 4 : ℝ)) ^ 2 := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 (-1 / 2 : ℝ))
        rw [Real.log_rpow hu0] at h1
        have hsq : (u ^ (-1 / 4 : ℝ)) ^ 2 = u ^ (-1 / 2 : ℝ) := by
          rw [← Real.rpow_two, ← Real.rpow_mul hu0.le]; norm_num
        linarith
      have hlog_prod : Real.log (A * u ^ (-3 : ℝ)) ≤
          Real.log A + (√6 * u ^ (-1 / 4 : ℝ)) ^ 2 := by
        rw [Real.log_mul hA_pos.ne' (Real.rpow_pos_of_pos hu0 (-3 : ℝ)).ne', Real.log_rpow hu0]
        have hsq6 : (√6 * u ^ (-1 / 4 : ℝ)) ^ 2 = 6 * (u ^ (-1 / 4 : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]
        linarith
      rw [hrhs_eq]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, hlog_prod.trans ?_⟩
      have h2 := mul_nonneg (Real.sqrt_nonneg (Real.log A))
        (mul_nonneg (Real.sqrt_nonneg 6) (Real.rpow_nonneg hu0.le (-1 / 4 : ℝ)))
      nlinarith [Real.sq_sqrt hlogA_nn]
    by_cases hε_cov : ε / K₀ < δ_cov
    · obtain ⟨hle_cov, hm_ne⟩ := hcover_pull ε hε.1 hε_cov
      have hnat_le : ((@Metric.coveringNumber K pm'.toPseudoEMetricSpace
          (Real.toNNReal ε) Set.univ).toNat : ℝ) ≤ A * u ^ (-3 : ℝ) := by
        have htoNat := ENat.toNat_le_toNat hle_cov hm_ne
        have hN_le := (Nat.cast_le (α := ℝ).mpr htoNat).trans
          (hcov_T (ε / K₀) ⟨div_pos hε.1 hK₀_pos, hε_cov⟩)
        have hεK_lt1 : ε / K₀ < 1 / 2 := hε_cov.trans hδ_cov.2
        have hrat : r / (ε / K₀) ≤ K₀ * u⁻¹ := by
          have : r / ε ≤ D_m / ε := div_le_div_of_nonneg_right hr_le hε.1.le
          calc r / (ε / K₀) = K₀ * (r / ε) := by field_simp [hε.1.ne', hK₀_pos.ne']
            _ ≤ K₀ * (D_m / ε) := mul_le_mul_of_nonneg_left this hK₀_pos.le
            _ = K₀ * u⁻¹ := by dsimp [u]; field_simp [hε.1.ne', hDm_pos.ne']
        have hlog_εK : |Real.log (ε / K₀)| ≤ B_log * u⁻¹ := by
          have hεK_pos : 0 < ε / K₀ := div_pos hε.1 hK₀_pos
          rw [abs_of_neg (Real.log_neg hεK_pos (by linarith)),
            show ε / K₀ = u * (D_m / K₀) by dsimp [u]; field_simp [hDm_pos.ne', hK₀_pos.ne'],
            Real.log_mul hu0.ne' (div_pos hDm_pos hK₀_pos).ne',
            Real.log_div hDm_pos.ne' hK₀_pos.ne']
          have h1u : 1 + (-Real.log u) ≤ u⁻¹ := by
            have := Real.log_le_sub_one_of_pos (inv_pos.mpr hu0)
            rw [Real.log_inv] at this; linarith
          have hneg_u : 0 ≤ -Real.log u := neg_nonneg.mpr (Real.log_nonpos hu0.le hu1)
          have hsum_le : -Real.log u + B_log ≤ B_log * (1 + (-Real.log u)) := by
            nlinarith [hB_ge1, hneg_u]
          calc -(Real.log u + (Real.log D_m - Real.log K₀))
              = -Real.log u + -(Real.log D_m - Real.log K₀) := neg_add _ _
            _ ≤ -Real.log u + B_log := by dsimp [B_log]; linarith [hL_log_le]
            _ ≤ B_log * u⁻¹ := hsum_le.trans (mul_le_mul_of_nonneg_left h1u (by linarith))
        have hrpow_u : u ^ (-3 : ℝ) = u⁻¹ ^ 3 := by
          rw [Real.rpow_neg hu0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            inv_pow]
        refine hN_le.trans ?_
        rw [psi_eq_mul, show r ^ 2 * |Real.log (ε / K₀)| / (ε / K₀) ^ 2 =
            (r / (ε / K₀)) ^ 2 * |Real.log (ε / K₀)| by ring]
        calc C_cov * ((r / (ε / K₀)) ^ 2 * |Real.log (ε / K₀)|)
            ≤ C_cov * ((K₀ * u⁻¹) ^ 2 * (B_log * u⁻¹)) := by
              gcongr; exact div_nonneg hr.le (div_pos hε.1 hK₀_pos).le
          _ = (C_cov * K₀ ^ 2 * B_log) * u ^ (-3 : ℝ) := by rw [hrpow_u]; ring
          _ ≤ A * u ^ (-3 : ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      rcases eq_or_lt_of_le (Nat.zero_le ((@Metric.coveringNumber K pm'.toPseudoEMetricSpace
          (Real.toNNReal ε) Set.univ).toNat)) with h0 | hpos
      · rw [← h0]; simp only [Nat.cast_zero, Real.log_zero, Real.sqrt_zero]
        have hε1 := hε.1; dsimp [rhs]; positivity
      · exact (Real.sqrt_le_sqrt (Real.log_le_log (Nat.cast_pos.mpr hpos) hnat_le)).trans hsqrt_bnd
    · push Not at hε_cov
      have hdiam_le :
          @Metric.ediam K pm'.toPseudoEMetricSpace.toEDist (Set.univ : Set K) ≤
            (Real.toNNReal ε : ℝ≥0∞) :=
        @Metric.ediam_le K Set.univ pm'.toUniformSpace.toTopologicalSpace
          pm'.toPseudoEMetricSpace.toWeakPseudoEMetricSpace (Real.toNNReal ε)
          fun a _ b _ ↦ by
          change @edist K pm'.toPseudoEMetricSpace.toEDist a b ≤ (Real.toNNReal ε : ℝ≥0∞)
          rw [@edist_dist K pm' a b, ← ENNReal.ofReal_coe_nnreal,
            Real.coe_toNNReal ε hε.1.le, hpm'_dist, ← hdist_T a b]
          refine ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans ?_)
          exact (mul_le_mul_of_nonneg_left (hdiam_T a b) hK₀_pos.le).trans
            ((le_div_iff₀' hK₀_pos).mp hε_cov)
      have hnat1 : (@Metric.coveringNumber K pm'.toPseudoEMetricSpace
          (Real.toNNReal ε) Set.univ).toNat ≤ 1 :=
        ENat.toNat_le_of_le_natCast (by
          simpa using @Metric.coveringNumber_le_one_of_ediam_le K pm'.toPseudoEMetricSpace
            Set.univ (Real.toNNReal ε) hdiam_le)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hnat1 with h0 | h1
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero, Real.sqrt_zero]
        have hε1 := hε.1; dsimp [rhs]; positivity
      · rw [h1]; simp only [Nat.cast_one, Real.log_one, Real.sqrt_zero]
        have hε1 := hε.1; dsimp [rhs]; positivity
  have hi1 : IntervalIntegrable (fun _ : ℝ ↦ √(Real.log A)) volume 0 D_m := intervalIntegrable_const
  have hi0 : IntervalIntegrable (fun ε : ℝ ↦ (ε * D_m⁻¹) ^ (-1 / 4 : ℝ)) volume 0 D_m := by
    simpa using (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
      (r := (-1 / 4 : ℝ)) (by norm_num)).comp_mul_right (c := D_m⁻¹) (by simp) (by simp)
  have hi_rhs : IntegrableOn rhs (Set.Ioc 0 D_m) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hDm_pos.le).mp (hi1.add (hi0.const_mul (√6)))
  have hi_cov : IntegrableOn (fun ε ↦ √(Real.log ((@Metric.coveringNumber K
      pm'.toPseudoEMetricSpace (Real.toNNReal ε) Set.univ).toNat : ℝ))) (Set.Ioc 0 D_m) :=
    hi_rhs.mono' haesm (ae_restrict_of_forall_mem measurableSet_Ioc fun ε hε ↦ by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact hpt ε hε)
  refine ⟨htb, hi_cov, ?_⟩
  rw [ProbabilityTheory.dudleyEntropyIntegral_def]
  have hint_le : ∫ ε in Set.Ioc 0 D_m, √(Real.log ((@Metric.coveringNumber K
      pm'.toPseudoEMetricSpace (Real.toNNReal ε) Set.univ).toNat : ℝ)) ≤
      ∫ ε in Set.Ioc 0 D_m, rhs ε :=
    integral_mono_of_nonneg (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _) hi_rhs
      (ae_restrict_of_forall_mem measurableSet_Ioc fun ε hε ↦ hpt ε hε)
  have hint_eq : ∫ ε in Set.Ioc 0 D_m, rhs ε = D_m * (√(Real.log A) + √6 * (4 / 3 : ℝ)) := by
    rw [← intervalIntegral.integral_of_le hDm_pos.le]
    dsimp [rhs]
    rw [intervalIntegral.integral_add hi1 (hi0.const_mul (√6)),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_right (fun t : ℝ ↦ t ^ (-1 / 4 : ℝ))
        (inv_ne_zero hDm_pos.ne'),
      zero_mul, mul_inv_cancel₀ hDm_pos.ne', inv_inv, smul_eq_mul,
      integral_rpow (Or.inl (by norm_num))]
    norm_num; ring
  have hsqrt6 : √6 * (4 / 3 : ℝ) ≤ 4 := by
    nlinarith [Real.sqrt_nonneg 6, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  exact hint_le.trans (hint_eq.le.trans (mul_le_mul_of_nonneg_left (by linarith) hDm_pos.le))

private lemma tendsto_remField_entropy_scale {C₀ K₀ c : ℝ} (hC₀ : 0 < C₀) (hK₀ : 1 ≤ K₀)
    (hc : 1 ≤ c) :
    let D_m (m : ℕ) : ℝ := Real.sqrt (28 * c) * (lilL m : ℝ)⁻¹
    let A_m (m : ℕ) : ℝ := max 1 (C₀ * K₀ ^ 2 * (Real.log K₀ + Real.log (lilL m : ℝ)))
    Tendsto (fun m : ℕ ↦ phi (lilR m) * D_m m * (√(Real.log (A_m m)) + 4)) atTop (𝓝 0) ∧
      Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) * (phi (lilR m) * D_m m) ^ 2) atTop (𝓝 0) := by
  intro D_m A_m
  let M₀ : ℝ := max 1 (C₀ * K₀ ^ 2 * (Real.log K₀ + 1))
  have hM₀_ge1 : 1 ≤ M₀ := le_max_left _ _
  have hM₀_pos : 0 < M₀ := by linarith
  have hc_pos : 0 < c := by linarith
  have hphi_D_sq (m : ℕ) (hm : 1 ≤ m) :
      (phi (lilR m) * D_m m) ^ 2 ≤
        224 * c * ((m + 2 : ℕ) : ℝ) ^ 2 * Real.exp (-(m : ℝ)) ∧
      Real.log (A_m m) ≤ (Real.log M₀ + 3) * ((m + 2 : ℕ) : ℝ) ^ 2 := by
    set t : ℝ := ((m + 2 : ℕ) : ℝ)
    have ht_ge3 : (3 : ℝ) ≤ t := by dsimp [t]; exact_mod_cast (by omega : 3 ≤ m + 2)
    have ht_pos : 0 < t := by linarith
    have hexp_m : Real.exp (m : ℝ) ≤ t ^ (m + 2) := by
      have h1 : Real.exp 1 ≤ t := (lt_trans Real.exp_one_lt_d9 (by norm_num)).le.trans ht_ge3
      calc Real.exp (m : ℝ) = (Real.exp 1) ^ m := by rw [← Real.exp_nat_mul, mul_one]
        _ ≤ t ^ m := pow_le_pow_left₀ (Real.exp_pos 1).le h1 m
        _ ≤ t ^ (m + 2) := pow_le_pow_right₀ (by linarith) (by omega)
    have hexp_2m : Real.exp (2 * (m : ℝ)) ≤ t ^ (2 * (m + 2)) := by
      rw [two_mul, Real.exp_add, ← sq, two_mul, pow_add, ← sq]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_m 2
    have hlogR_lo : (1 / 2 : ℝ) * t ^ (3 * (m + 2)) ≤ |Real.log (lilR m)| := by
      have h1 := (abs_log_lilR_bounds m).1; rw [log_lilL_eq] at h1
      have hpow_nn : 0 ≤ t ^ (3 * (m + 2)) := by positivity
      nlinarith [one_half_lt_log_two_wk]
    have hinv_t : (t ^ (m + 2))⁻¹ ≤ Real.exp (-(m : ℝ)) := by
      rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) hexp_m
    have hratio : Real.exp (2 * (m : ℝ)) / |Real.log (lilR m)| ≤ 2 * Real.exp (-(m : ℝ)) := by
      have hpow_split : t ^ (3 * (m + 2)) = t ^ (2 * (m + 2)) * t ^ (m + 2) := by
        rw [← pow_add]; congr 1; omega
      have hlogR_pos : 0 < |Real.log (lilR m)| := lt_of_lt_of_le (by positivity) hlogR_lo
      rw [div_le_iff₀ hlogR_pos]
      calc Real.exp (2 * (m : ℝ)) ≤ t ^ (2 * (m + 2)) := hexp_2m
        _ = 2 * (t ^ (m + 2))⁻¹ * ((1 / 2 : ℝ) * t ^ (3 * (m + 2))) := by
            rw [hpow_split]; field_simp [ht_pos.ne']
        _ ≤ 2 * Real.exp (-(m : ℝ)) * |Real.log (lilR m)| :=
            mul_le_mul (mul_le_mul_of_nonneg_left hinv_t zero_le_two) hlogR_lo (by positivity)
              (by positivity)
    have hlogt : Real.log t ≤ t := (Real.log_le_sub_one_of_pos ht_pos).trans (by linarith)
    have hlog2R : Real.log |Real.log (lilR m)| ≤ 4 * t ^ 2 := by
      calc Real.log |Real.log (lilR m)| ≤ 4 * t * Real.log t := by
            simpa [t, Nat.cast_add] using (log_abs_log_lilR_bounds m).2
        _ ≤ 4 * t * t := mul_le_mul_of_nonneg_left hlogt (by positivity)
        _ = 4 * t ^ 2 := by ring
    have hD_eq : phi (lilR m) * D_m m =
        Real.sqrt (28 * c) * Real.exp (m : ℝ) * (phi (lilR m) * lilR m) := by
      dsimp [D_m]; rw [lilR_def]; field_simp [(Real.exp_pos (m : ℝ)).ne']
    have hsq_phiD : (phi (lilR m) * D_m m) ^ 2 ≤
        224 * c * t ^ 2 * Real.exp (-(m : ℝ)) := by
      have hlog_nn : 0 ≤ Real.log |Real.log (lilR m)| :=
        le_trans (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))
          (log_abs_log_lilR_bounds m).1
      rw [hD_eq, phi_lilR_mul_lilR, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (div_nonneg hlog_nn (abs_nonneg _)), ← Real.exp_nat_mul, Nat.cast_ofNat,
        show (2 : ℝ) * m = 2 * (m : ℝ) by ring]
      calc 28 * c * Real.exp (2 * (m : ℝ)) * (Real.log |Real.log (lilR m)| / |Real.log (lilR m)|)
          = 28 * c * (Real.exp (2 * (m : ℝ)) / |Real.log (lilR m)|) *
              Real.log |Real.log (lilR m)| := by ring
        _ ≤ 28 * c * (2 * Real.exp (-(m : ℝ))) * (4 * t ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hratio (by positivity)) hlog2R hlog_nn
              (by positivity)
        _ = 224 * c * t ^ 2 * Real.exp (-(m : ℝ)) := by ring
    have hA_le : A_m m ≤ M₀ * t ^ (3 * (m + 2)) := by
      have hlog2_le : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
      have ht_pow1 : 1 ≤ t ^ (3 * (m + 2)) := one_le_pow₀ (by linarith)
      have hlogK₀_nn : 0 ≤ Real.log K₀ := Real.log_nonneg hK₀
      refine max_le (one_le_mul_of_one_le_of_one_le hM₀_ge1 ht_pow1) ?_
      have h1 : Real.log K₀ + Real.log (lilL m : ℝ) ≤ (Real.log K₀ + 1) * t ^ (3 * (m + 2)) := by
        rw [log_lilL_eq]
        calc Real.log K₀ + t ^ (3 * (m + 2)) * Real.log 2
            ≤ Real.log K₀ * t ^ (3 * (m + 2)) + t ^ (3 * (m + 2)) * 1 :=
              add_le_add (le_mul_of_one_le_right hlogK₀_nn ht_pow1)
                (mul_le_mul_of_nonneg_left hlog2_le (by positivity))
          _ = (Real.log K₀ + 1) * t ^ (3 * (m + 2)) := by ring
      calc C₀ * K₀ ^ 2 * (Real.log K₀ + Real.log (lilL m : ℝ))
          ≤ C₀ * K₀ ^ 2 * ((Real.log K₀ + 1) * t ^ (3 * (m + 2))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (C₀ * K₀ ^ 2 * (Real.log K₀ + 1)) * t ^ (3 * (m + 2)) := by ring
        _ ≤ M₀ * t ^ (3 * (m + 2)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hlogA_le : Real.log (A_m m) ≤ (Real.log M₀ + 3) * t ^ 2 := by
      have h1 : 1 ≤ A_m m := le_max_left _ _
      have hlogM₀_nn : 0 ≤ Real.log M₀ := Real.log_nonneg hM₀_ge1
      have h1t : 1 ≤ t ^ 2 := by nlinarith
      have h3t : ((3 * (m + 2) : ℕ) : ℝ) = 3 * t := by dsimp [t]; push_cast; ring
      calc Real.log (A_m m) ≤ Real.log (M₀ * t ^ (3 * (m + 2))) :=
            Real.log_le_log (by linarith) hA_le
        _ = Real.log M₀ + 3 * t * Real.log t := by
            rw [Real.log_mul hM₀_pos.ne' (pow_ne_zero _ ht_pos.ne'), Real.log_pow, h3t]
        _ ≤ Real.log M₀ * t ^ 2 + 3 * t * t :=
            add_le_add (le_mul_of_one_le_right hlogM₀_nn h1t)
              (mul_le_mul_of_nonneg_left hlogt (by positivity))
        _ = (Real.log M₀ + 3) * t ^ 2 := by ring
    exact ⟨hsq_phiD, hlogA_le⟩
  have ht_exp_lim (k : ℕ) :
      Tendsto (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) ^ k * Real.exp (-(m : ℝ))) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    have h2 : (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) ^ k * Real.exp (-(m : ℝ))) =
        fun m : ℕ ↦ Real.exp 2 * (((m + 2 : ℕ) : ℝ) ^ k * Real.exp (-((m + 2 : ℕ) : ℝ))) := by
      ext m; push_cast
      rw [show Real.exp (-(m : ℝ)) = Real.exp 2 * Real.exp (-((m : ℝ) + 2)) by
        rw [← Real.exp_add]; congr 1; ring]
      ring
    rw [h2]; simpa using h1.const_mul (Real.exp 2)
  have hlim_sq : Tendsto (fun m : ℕ ↦
      (phi (lilR m) * D_m m * (√(Real.log (A_m m)) + 4)) ^ 2) atTop (𝓝 0) := by
    let C_ent : ℝ := 224 * c * (2 * Real.log M₀ + 38)
    have hbound : ∀ᶠ m : ℕ in atTop,
        (phi (lilR m) * D_m m * (√(Real.log (A_m m)) + 4)) ^ 2 ≤
          C_ent * (((m + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-(m : ℝ))) := by
      refine eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
      obtain ⟨hsq1, hlogA⟩ := hphi_D_sq m hm
      have hlogA_nn : 0 ≤ Real.log (A_m m) := Real.log_nonneg (le_max_left _ _)
      have hsq2 : (√(Real.log (A_m m)) + 4) ^ 2 ≤
          (2 * Real.log M₀ + 38) * ((m + 2 : ℕ) : ℝ) ^ 2 := by
        have h1 : (√(Real.log (A_m m)) + 4) ^ 2 ≤ 2 * Real.log (A_m m) + 32 := by
          nlinarith [sq_nonneg (√(Real.log (A_m m)) - 4), Real.sq_sqrt hlogA_nn]
        have ht2 : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 2)
          nlinarith
        calc (√(Real.log (A_m m)) + 4) ^ 2 ≤ 2 * ((Real.log M₀ + 3) * ((m + 2 : ℕ) : ℝ) ^ 2) +
              32 * ((m + 2 : ℕ) : ℝ) ^ 2 := by
              nlinarith [h1, hlogA, ht2]
          _ = (2 * Real.log M₀ + 38) * ((m + 2 : ℕ) : ℝ) ^ 2 := by ring
      rw [mul_pow]
      exact (mul_le_mul hsq1 hsq2 (sq_nonneg _) (by positivity)).trans_eq (by dsimp [C_ent]; ring)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (ht_exp_lim 4).const_mul C_ent) (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hbound
  have hlim1 : Tendsto (fun m : ℕ ↦ phi (lilR m) * D_m m * (√(Real.log (A_m m)) + 4)) atTop
      (𝓝 0) := by
    have hsq := (Real.continuous_sqrt.tendsto 0).comp hlim_sq
    rw [Real.sqrt_zero] at hsq
    refine hsq.congr fun m ↦ Real.sqrt_sq (mul_nonneg (mul_nonneg (phi_lilR_pos m).le
      (by dsimp [D_m]; positivity)) (by positivity))
  have hlim2 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) * (phi (lilR m) * D_m m) ^ 2) atTop (𝓝 0) := by
    have hbound : ∀ᶠ m : ℕ in atTop,
        ((m : ℝ) + 1) * (phi (lilR m) * D_m m) ^ 2 ≤
          (224 * c) * (((m + 2 : ℕ) : ℝ) ^ 3 * Real.exp (-(m : ℝ))) := by
      refine eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
      obtain ⟨hsq1, _⟩ := hphi_D_sq m hm
      have hm_le : (m : ℝ) + 1 ≤ ((m + 2 : ℕ) : ℝ) := by push_cast; linarith
      calc ((m : ℝ) + 1) * (phi (lilR m) * D_m m) ^ 2
          ≤ ((m + 2 : ℕ) : ℝ) * (224 * c * ((m + 2 : ℕ) : ℝ) ^ 2 * Real.exp (-(m : ℝ))) :=
            mul_le_mul hm_le hsq1 (sq_nonneg _) (by positivity)
        _ = (224 * c) * (((m + 2 : ℕ) : ℝ) ^ 3 * Real.exp (-(m : ℝ))) := by ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (ht_exp_lim 3).const_mul (224 * c))
      (Eventually.of_forall fun m ↦ mul_nonneg (by positivity) (sq_nonneg _)) hbound
  exact ⟨hlim1, hlim2⟩

private lemma ae_eventually_remField_small
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C) (hC : HasCriticalPowerSpectrum C)
    (x v₀ v₁ : Sphere2)
    (hx₀ : @inner ℝ _ _ x.1 v₀.1 = 0) (hx₁ : @inner ℝ _ _ x.1 v₁.1 = 0)
    (hv₀₁ : @inner ℝ _ _ v₀.1 v₁.1 = 0)
    (hframe : ∀ u : EuclideanSpace ℝ (Fin 3), u = (@inner ℝ _ _ u x.1) • x.1 +
      (@inner ℝ _ _ u v₀.1) • v₀.1 + (@inner ℝ _ _ u v₁.1) • v₁.1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∀ᶠ m in atTop, ∀ y ∈ closedGeodesicBall x (lilR m),
      phi (lilR m) * |remField T x v₀ v₁ m y ω| ≤ δ / 2 := by
  classical
  obtain ⟨D_eq, hD_eq, ε₁, hε₁, hequiv⟩ := canonicalMetric_equiv_rho hT hC
  obtain ⟨r₀, ε₀, δ_cov, C_cov, hr₀, hε₀, hC_cov, hδ_cov, hcov⟩ :=
    exists_canonicalMetric_covering_bound hT hC
  obtain ⟨c, hc, hC_b⟩ := hC
  obtain ⟨c₁, hc₁, hTal_diam⟩ := lemma_talagrand_diameter.{0, _}
  let K₀ : ℝ := Real.sqrt (6 * c * D_eq + 1)
  have hK₀ : 1 ≤ K₀ := Real.one_le_sqrt.mpr (by nlinarith [hc, hD_eq])
  let D_m : ℕ → ℝ := fun m ↦ Real.sqrt (28 * c) * (lilL m : ℝ)⁻¹
  let A_m : ℕ → ℝ := fun m ↦ max 1 (C_cov * K₀ ^ 2 * (Real.log K₀ + Real.log (lilL m : ℝ)))
  have hmin_pos : 0 < min ε₁ (Real.exp (-1)) := lt_min hε₁.1 (Real.exp_pos (-1))
  have hev_r₀ : ∀ᶠ m in atTop, lilR m < r₀ :=
    (tendsto_nhdsWithin_iff.mp tendsto_lilR_nhdsGT_zero).1.eventually (gt_mem_nhds hr₀.1)
  have hev_2r : ∀ᶠ m in atTop, 2 * lilR m ≤ min ε₁ (Real.exp (-1)) := by
    have h := (tendsto_nhdsWithin_iff.mp tendsto_lilR_nhdsGT_zero).1.eventually
      (gt_mem_nhds (by positivity : 0 < min ε₁ (Real.exp (-1)) / 2))
    exact h.mono fun m hm ↦ by linarith
  obtain ⟨hlim1, hlim2⟩ := tendsto_remField_entropy_scale hC_cov hK₀ hc
  have hev_ent : ∀ᶠ m in atTop,
      c₁ * (D_m m * (√(Real.log (A_m m)) + 4)) ≤ (δ / 4) * (phi (lilR m))⁻¹ := by
    have h := hlim1.eventually (gt_mem_nhds (by positivity : 0 < δ / (4 * c₁)))
    refine h.mono fun m hm ↦ ?_
    have hphi := phi_lilR_pos m
    calc c₁ * (D_m m * (√(Real.log (A_m m)) + 4))
        = (c₁ * (phi (lilR m) * D_m m * (√(Real.log (A_m m)) + 4))) * (phi (lilR m))⁻¹ := by
          field_simp [hphi.ne']
      _ ≤ (c₁ * (δ / (4 * c₁))) * (phi (lilR m))⁻¹ := by gcongr
      _ = (δ / 4) * (phi (lilR m))⁻¹ := by field_simp [hc₁.ne']
  have hev_exp : ∀ᶠ m : ℕ in atTop,
      (m : ℝ) ≤ (((δ / (4 * c₁)) * (phi (lilR m))⁻¹) / D_m m) ^ 2 := by
    have h := hlim2.eventually (gt_mem_nhds (by positivity : 0 < (δ / (4 * c₁)) ^ 2))
    refine h.mono fun m hm ↦ ?_
    have hphi := phi_lilR_pos m
    have hDm : 0 < D_m m := by dsimp [D_m]; have := lilL_ge_four m; positivity
    have hsq : ((m : ℝ) + 1) * (phi (lilR m) * D_m m) ^ 2 ≤ (δ / (4 * c₁)) ^ 2 := hm.le
    calc (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
      _ ≤ (δ / (4 * c₁)) ^ 2 / (phi (lilR m) * D_m m) ^ 2 := (le_div_iff₀ (by positivity)).mpr hsq
      _ = (((δ / (4 * c₁)) * (phi (lilR m))⁻¹) / D_m m) ^ 2 := by
          field_simp [hphi.ne', hDm.ne']
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev_r₀.and (hev_2r.and (hev_ent.and hev_exp)))
  let bad : ℕ → Set Ω := fun m ↦ if N₀ ≤ m then
    {ω | ∃ y ∈ closedGeodesicBall x (lilR m), δ / 2 < phi (lilR m) * |remField T x v₀ v₁ m y ω|}
    else ∅
  have hbad_prob (m : ℕ) : P.real (bad m) ≤ Real.exp (-(m : ℝ)) := by
    by_cases hm : N₀ ≤ m
    · obtain ⟨hm_r₀, hm_2r, hm_ent, hm_exp⟩ := hN₀ m hm
      let K := CanonicalMetricBall P T x (lilR m)
      obtain ⟨m_T, hdist_T, hcomp_T, _, hdiam_T, hcov_T⟩ := hcov x ⟨lilR_pos m, hm_r₀⟩
      let pm' : PseudoMetricSpace K :=
        { dist := fun a b ↦ min (K₀ * canonicalMetric P T a.val b.val) (D_m m)
          dist_self := fun a ↦ by
            simp only [canonicalMetric_self, mul_zero]
            exact min_eq_left (by dsimp [D_m]; positivity)
          dist_comm := fun a b ↦ by rw [canonicalMetric_symm]
          dist_triangle := fun a b c ↦ by
            rcases le_total (K₀ * canonicalMetric P T a.val b.val) (D_m m) with hab | hab
            · rcases le_total (K₀ * canonicalMetric P T b.val c.val) (D_m m) with hbc | hbc
              · rw [min_eq_left hab, min_eq_left hbc, ← mul_add]
                exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left
                  (canonicalMetric_triangle hT a.val b.val c.val) (by linarith))
              · rw [min_eq_right hbc]
                exact (min_le_right _ _).trans (le_add_of_nonneg_of_le
                  (le_min (mul_nonneg (by linarith) (canonicalMetric_nonneg _ _ _ _))
                    (by dsimp [D_m]; positivity)) le_rfl)
            · rw [min_eq_right hab]
              exact (min_le_right _ _).trans (le_add_of_le_of_nonneg le_rfl
                (le_min (mul_nonneg (by linarith) (canonicalMetric_nonneg _ _ _ _))
                  (by dsimp [D_m]; positivity)))
          edist_dist := fun a b ↦ (ENNReal.ofReal_eq_coe_nnreal (le_min (mul_nonneg (by linarith)
            (canonicalMetric_nonneg _ _ _ _)) (by dsimp [D_m]; positivity))).symm }
      have hL_pos : (0 : ℝ) < lilL m := by
        exact_mod_cast lt_of_lt_of_le (by norm_num) (lilL_ge_four m)
      have hr_le_Dm : lilR m ≤ D_m m := by
        have h1 : (1 : ℝ) ≤ Real.sqrt (28 * c) := Real.one_le_sqrt.mpr (by linarith)
        have h2 : (Real.exp (m : ℝ))⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (Real.one_le_exp (by positivity))
        dsimp [D_m]; rw [lilR_def, mul_inv]; nlinarith [inv_nonneg.mpr hL_pos.le]
      have hL_log1 : 1 ≤ Real.log (lilL m : ℝ) := by
        have h4 : Real.exp 1 ≤ (lilL m : ℝ) :=
          (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 4)).le.trans
            (by exact_mod_cast lilL_ge_four m)
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h4
      have hL_log_le : -Real.log (D_m m) ≤ Real.log (lilL m : ℝ) := by
        have hsqrt1 : 0 ≤ Real.log (Real.sqrt (28 * c)) :=
          Real.log_nonneg (Real.one_le_sqrt.mpr (by linarith))
        dsimp [D_m]
        rw [Real.log_mul (by positivity) (inv_ne_zero hL_pos.ne'), Real.log_inv]
        linarith
      obtain ⟨htb, hint, hent⟩ := dudley_remField_entropy_le hK₀ (lilR_pos m) hr_le_Dm
        ⟨(hδ_cov _ ⟨lilR_pos m, hm_r₀⟩).1, lt_of_le_of_lt (hδ_cov _ ⟨lilR_pos m, hm_r₀⟩).2 hε₀.2⟩
        hC_cov hL_log1 hL_log_le m_T hdist_T hcomp_T hdiam_T hcov_T pm' fun _ _ ↦ rfl
      let _ : PseudoMetricSpace K := pm'
      have : CompactSpace Sphere2 := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
      have : Nonempty (closedGeodesicBall x (lilR m)) := ⟨⟨x, by simp [(lilR_pos m).le]⟩⟩
      obtain ⟨D_std, hD_std_count, hD_std_dense⟩ :=
        TopologicalSpace.exists_countable_dense (closedGeodesicBall x (lilR m))
      let ctr : K := CanonicalMetricBall.center P T x (lilR_pos m).le
      let φ : closedGeodesicBall x (lilR m) → K := fun y ↦ ⟨y.1, y.2⟩
      let D₀ : Set K := insert ctr (φ '' D_std)
      let u_m : ℝ := (δ / (4 * c₁)) * (phi (lilR m))⁻¹
      have hu_m : 0 < u_m := mul_pos (div_pos hδ (by linarith)) (inv_pos.mpr (phi_lilR_pos m))
      have hDm_pos : 0 < D_m m := by dsimp [D_m]; positivity
      have htal := hTal_diam (K := K) (X := fun (y : K) ω ↦ remField T x v₀ v₁ m y.val ω)
        (fun y ↦ measurable_remField hT x v₀ v₁ m y.val)
        (isGaussianProcess_centered_map_eq_multivariateGaussian
          ((isGaussianProcess_remField hT x v₀ v₁ m).comp_right CanonicalMetricBall.val)
          (fun y ↦ measurable_remField hT x v₀ v₁ m y.val)
          (fun y ↦ memLp_two_remField hT x v₀ v₁ m y.val)
          (fun y ↦ integral_remField_eq_zero hT x v₀ v₁ m y.val))
        (fun s t ↦ remField_l2_increment_le hT hc (fun ℓ hℓ ↦ (hC_b ℓ hℓ).2)
          (by linarith) (fun y z hzy ↦ (hequiv y z hzy).1) hx₀ hx₁ hv₀₁ hframe hm_2r s.mem t.mem)
        htb hDm_pos (fun _ _ _ _ ↦ min_le_right _ _) hint
        ((hD_std_count.image φ).insert ctr) (Set.subset_univ _) hu_m
      have hsub : bad m ⊆ {ω | c₁ * (u_m + @dudleyEntropyIntegral K pm' (D_m m) Set.univ) ≤
          ⨆ s : D₀, ⨆ t : D₀,
            |remField T x v₀ v₁ m s.1.val ω - remField T x v₀ v₁ m t.1.val ω|} := by
        intro ω hω; simp only [bad, hm, ↓reduceIte, mem_ofPred_eq] at hω
        by_contra hnot; simp only [mem_ofPred_eq, not_le] at hnot
        have hlt_sup : (⨆ s : D₀, ⨆ t : D₀,
            |remField T x v₀ v₁ m s.1.val ω - remField T x v₀ v₁ m t.1.val ω|) <
            (δ / 2) * (phi (lilR m))⁻¹ := by
          refine hnot.trans_le ?_
          have h1 : c₁ * u_m = (δ / 4) * (phi (lilR m))⁻¹ := by
            dsimp [u_m]; field_simp [hc₁.ne']
          linarith [mul_add c₁ u_m (@dudleyEntropyIntegral K pm' (D_m m) Set.univ),
            mul_le_mul_of_nonneg_left hent hc₁.le]
        obtain ⟨M_ω, hM_ω⟩ : ∃ M_ω : ℝ, ∀ y ∈ closedGeodesicBall x (lilR m),
            |remField T x v₀ v₁ m y ω| ≤ M_ω := by
          have hc_img := (isCompact_closedGeodesicBall x (lilR m)).image
            (continuous_remField hT x v₀ v₁ m ω).abs
          rcases hc_img.bddAbove with ⟨M, hM⟩
          exact ⟨M, fun y hy ↦ hM ⟨y, hy, rfl⟩⟩
        have hbdd_t (s : D₀) : BddAbove (Set.range fun t : D₀ ↦
            |remField T x v₀ v₁ m s.1.val ω - remField T x v₀ v₁ m t.1.val ω|) :=
          ⟨2 * M_ω, by
            rintro _ ⟨t, rfl⟩
            exact (abs_sub _ _).trans (by linarith [hM_ω s.1.val s.1.mem, hM_ω t.1.val t.1.mem])⟩
        have hbdd_s : BddAbove (Set.range fun s : D₀ ↦
            ⨆ t : D₀, |remField T x v₀ v₁ m s.1.val ω - remField T x v₀ v₁ m t.1.val ω|) :=
          ⟨2 * M_ω, by
            rintro _ ⟨s, rfl⟩
            have : Nonempty D₀ := ⟨⟨ctr, Set.mem_insert ctr _⟩⟩
            exact ciSup_le fun t ↦ (abs_sub _ _).trans
              (by linarith [hM_ω s.1.val s.1.mem, hM_ω t.1.val t.1.mem])⟩
        have hd_bound : ∀ d ∈ D_std,
            |remField T x v₀ v₁ m d.1 ω| ≤ (δ / 2) * (phi (lilR m))⁻¹ := fun d hd ↦ by
          let s₀ : D₀ := ⟨φ d, Set.mem_insert_of_mem ctr ⟨d, hd, rfl⟩⟩
          let t₀ : D₀ := ⟨ctr, Set.mem_insert ctr _⟩
          have hrem0 : remField T x v₀ v₁ m t₀.1.val ω = 0 :=
            remField_x_eq_zero T hx₀ hx₁ m ω
          calc |remField T x v₀ v₁ m d.1 ω|
              = |remField T x v₀ v₁ m s₀.1.val ω - remField T x v₀ v₁ m t₀.1.val ω| := by
                rw [hrem0, sub_zero]
            _ ≤ ⨆ t : D₀, |remField T x v₀ v₁ m s₀.1.val ω - remField T x v₀ v₁ m t.1.val ω| :=
                le_ciSup (hbdd_t s₀) t₀
            _ ≤ ⨆ s : D₀, ⨆ t : D₀,
                  |remField T x v₀ v₁ m s.1.val ω - remField T x v₀ v₁ m t.1.val ω| :=
                le_ciSup hbdd_s s₀
            _ ≤ (δ / 2) * (phi (lilR m))⁻¹ := hlt_sup.le
        have hclosed : IsClosed {z : closedGeodesicBall x (lilR m) |
            |remField T x v₀ v₁ m z.1 ω| ≤ (δ / 2) * (phi (lilR m))⁻¹} :=
          isClosed_le ((continuous_remField hT x v₀ v₁ m ω).comp continuous_subtype_val).abs
            continuous_const
        have hall : ∀ y ∈ closedGeodesicBall x (lilR m),
            phi (lilR m) * |remField T x v₀ v₁ m y ω| ≤ δ / 2 := fun y hy ↦ by
          have hy_le : |remField T x v₀ v₁ m y ω| ≤ (δ / 2) * (phi (lilR m))⁻¹ :=
            (hclosed.closure_subset_iff.mpr hd_bound) (hD_std_dense ⟨y, hy⟩)
          calc phi (lilR m) * |remField T x v₀ v₁ m y ω|
              ≤ phi (lilR m) * ((δ / 2) * (phi (lilR m))⁻¹) :=
                mul_le_mul_of_nonneg_left hy_le (phi_lilR_pos m).le
            _ = δ / 2 := by field_simp [(phi_lilR_pos m).ne']
        obtain ⟨y, hy, hy_gt⟩ := hω
        exact hy_gt.not_ge (hall y hy)
      have hexp_le : Real.exp (-(u_m ^ 2) / D_m m ^ 2) ≤ Real.exp (-(m : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [neg_div, neg_le_neg_iff, ← div_pow]
        exact hm_exp
      exact (measureReal_mono hsub).trans (htal.trans hexp_le)
    · simp only [bad, hm, ↓reduceIte, measureReal_empty]; exact (Real.exp_pos _).le
  have hsum : Summable (fun m : ℕ ↦ Real.exp (-(m : ℝ))) :=
    (summable_geometric_of_lt_one (Real.exp_pos (-1)).le
      (Real.exp_lt_one_iff.mpr (by norm_num))).congr fun m ↦ by rw [← Real.exp_nat_mul]; simp
  have hle_enn : ∀ m : ℕ, P (bad m) ≤ ENNReal.ofReal (Real.exp (-(m : ℝ))) := fun m ↦ by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P (bad m))]
    exact ENNReal.ofReal_le_ofReal (hbad_prob m)
  have hne_top : ∑' m : ℕ, P (bad m) ≠ ⊤ := ne_top_of_le_ne_top
    (by rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hsum]
        exact ENNReal.ofReal_ne_top)
    (tsum_le_tsum hle_enn)
  have h0 := MeasureTheory.measure_limsup_atTop_eq_zero hne_top
  filter_upwards [compl_mem_ae_iff.mpr h0] with ω hω
  simp only [mem_compl_iff, Filter.limsup_eq_iInf_iSup, Set.iInf_eq_iInter, Set.iSup_eq_iUnion,
    Set.mem_iInter, Set.mem_iUnion, not_forall, not_exists] at hω
  obtain ⟨s, hs, hω_ev⟩ := hω
  obtain ⟨N, hN⟩ := eventually_atTop.mp hs
  refine eventually_atTop.mpr ⟨max N N₀, fun m hm y hy ↦ ?_⟩
  have hnot : ω ∉ bad m := hω_ev m (hN m (le_trans (le_max_left _ _) hm))
  simp only [bad, le_trans (le_max_right _ _) hm, ↓reduceIte, mem_ofPred_eq, not_exists, not_and,
    not_lt] at hnot
  exact hnot y hy

/-! ### 3. Failure of Chung's LIL and Public Main Theorems -/

/-- Almost sure frequent smallness of $\phi(r) M_r(x)$ as $r \to 0^+$ for any centered
isotropic spherical Gaussian field $T$ with critical $\ell^{-4}$ angular power spectrum decay. -/
theorem ae_frequently_phi_mul_ballSup_lt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C)
    (hC : HasCriticalPowerSpectrum C) (x : Sphere2) :
    ∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ →
      ∃ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0), phi r * ballSup T x r ω < δ := by
  obtain ⟨v₀, v₁, hx₀, hx₁, hv₀₁, hframe⟩ := exists_tangent_frame x
  have hgrad (k : ℕ) : ∀ᵐ ω ∂P, ∃ᶠ n in atTop,
      phi (lilR (n + 1)) * lilR (n + 1) *
        (|gradPartial T x ![v₀, v₁] (Finset.Icc 1 (lilL (n + 1))) 0 ω| +
          |gradPartial T x ![v₀, v₁] (Finset.Icc 1 (lilL (n + 1))) 1 ω|) ≤
        (((k + 1 : ℕ) : ℝ)⁻¹) / 2 :=
    ae_frequently_grad_small hT hC x v₀ v₁ hx₀ hx₁ hv₀₁ (by positivity)
  have hrem (k : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, ∀ y ∈ closedGeodesicBall x (lilR m),
      phi (lilR m) * |remField T x v₀ v₁ m y ω| ≤ (((k + 1 : ℕ) : ℝ)⁻¹) / 2 :=
    ae_eventually_remField_small hT hC x v₀ v₁ hx₀ hx₁ hv₀₁ hframe (by positivity)
  filter_upwards [ae_all_iff.mpr hgrad, ae_all_iff.mpr hrem] with ω hω_grad hω_rem δ hδ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hδ)
  let ε : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹
  have hε_lt : ε < δ := by
    have h1 : ε < δ / 2 := by simpa [ε, one_div] using hk
    linarith
  have hrem_shift : ∀ᶠ n in atTop, ∀ y ∈ closedGeodesicBall x (lilR (n + 1)),
      phi (lilR (n + 1)) * |remField T x v₀ v₁ (n + 1) y ω| ≤ ε / 2 := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hω_rem k)
    exact eventually_atTop.mpr ⟨N, fun n hn ↦ hN (n + 1) (by omega)⟩
  have hfreq_n : ∃ᶠ n in atTop, phi (lilR (n + 1)) * ballSup T x (lilR (n + 1)) ω ≤ ε := by
    refine ((hω_grad k).and_eventually hrem_shift).mono fun n ⟨hg, hr_b⟩ ↦ ?_
    have hphi_pos := phi_lilR_pos (n + 1)
    have hr_pos := lilR_pos (n + 1)
    have hsup_eq := ballSup_eq_closedGeodesicBall T x hr_pos ω (hT.continuous_paths ω)
    have hpt_le (y : Sphere2) (hy : y ∈ closedGeodesicBall x (lilR (n + 1))) :
        |T y ω - T x ω| ≤ ε * (phi (lilR (n + 1)))⁻¹ := by
      have hinner0 : |@inner ℝ _ _ y.1 v₀.1| ≤ lilR (n + 1) := by
        rw [show @inner ℝ _ _ y.1 v₀.1 = @inner ℝ _ _ (y.1 - x.1) v₀.1 by
          rw [inner_sub_left, hx₀, sub_zero]]
        calc |@inner ℝ _ _ (y.1 - x.1) v₀.1| ≤ ‖y.1 - x.1‖ * ‖v₀.1‖ := abs_real_inner_le_norm _ _
          _ = ‖y.1 - x.1‖ := by rw [mem_sphere_zero_iff_norm.mp v₀.2, mul_one]
          _ ≤ geodesicDist y x := norm_sub_le_geodesicDist y x
          _ = geodesicDist x y := geodesicDist_comm y x
          _ ≤ lilR (n + 1) := mem_closedGeodesicBall.mp hy
      have hinner1 : |@inner ℝ _ _ y.1 v₁.1| ≤ lilR (n + 1) := by
        rw [show @inner ℝ _ _ y.1 v₁.1 = @inner ℝ _ _ (y.1 - x.1) v₁.1 by
          rw [inner_sub_left, hx₁, sub_zero]]
        calc |@inner ℝ _ _ (y.1 - x.1) v₁.1| ≤ ‖y.1 - x.1‖ * ‖v₁.1‖ := abs_real_inner_le_norm _ _
          _ = ‖y.1 - x.1‖ := by rw [mem_sphere_zero_iff_norm.mp v₁.2, mul_one]
          _ ≤ geodesicDist y x := norm_sub_le_geodesicDist y x
          _ = geodesicDist x y := geodesicDist_comm y x
          _ ≤ lilR (n + 1) := mem_closedGeodesicBall.mp hy
      let g0 : ℝ := gradPartial T x ![v₀, v₁] (Finset.Icc 1 (lilL (n + 1))) 0 ω
      let g1 : ℝ := gradPartial T x ![v₀, v₁] (Finset.Icc 1 (lilL (n + 1))) 1 ω
      let r0 : ℝ := remField T x v₀ v₁ (n + 1) y ω
      have hdecomp : T y ω - T x ω = (@inner ℝ _ _ y.1 v₀.1 * g0 + @inner ℝ _ _ y.1 v₁.1 * g1) +
          r0 := by dsimp [g0, g1, r0]; rw [remField_def]; ring
      have hdiff_le : |T y ω - T x ω| ≤ lilR (n + 1) * (|g0| + |g1|) + |r0| := by
        rw [hdecomp]
        calc |(@inner ℝ _ _ y.1 v₀.1 * g0 + @inner ℝ _ _ y.1 v₁.1 * g1) + r0|
            ≤ |@inner ℝ _ _ y.1 v₀.1 * g0 + @inner ℝ _ _ y.1 v₁.1 * g1| + |r0| :=
              abs_add_le _ _
          _ ≤ (|@inner ℝ _ _ y.1 v₀.1| * |g0| + |@inner ℝ _ _ y.1 v₁.1| * |g1|) + |r0| := by
              gcongr; exact (abs_add_le _ _).trans (by simp [abs_mul])
          _ ≤ (lilR (n + 1) * |g0| + lilR (n + 1) * |g1|) + |r0| := by gcongr
          _ = lilR (n + 1) * (|g0| + |g1|) + |r0| := by ring
      have hphi_mul : phi (lilR (n + 1)) * |T y ω - T x ω| ≤ ε := by
        calc phi (lilR (n + 1)) * |T y ω - T x ω|
            ≤ phi (lilR (n + 1)) * (lilR (n + 1) * (|g0| + |g1|) + |r0|) :=
              mul_le_mul_of_nonneg_left hdiff_le hphi_pos.le
          _ = phi (lilR (n + 1)) * lilR (n + 1) * (|g0| + |g1|) +
                phi (lilR (n + 1)) * |r0| := by ring
          _ ≤ ε / 2 + ε / 2 := add_le_add hg (hr_b y hy)
          _ = ε := by ring
      exact (le_mul_inv_iff₀' hphi_pos).mpr
        (mul_comm (phi (lilR (n + 1))) |T y ω - T x ω| ▸ hphi_mul)
    have hsup_le : ballSup T x (lilR (n + 1)) ω ≤ ε * (phi (lilR (n + 1)))⁻¹ := by
      rw [hsup_eq]
      refine csSup_le ⟨|T x ω - T x ω|, ⟨x, by simp [hr_pos.le], rfl⟩⟩ ?_
      rintro _ ⟨y, hy, rfl⟩; exact hpt_le y hy
    calc phi (lilR (n + 1)) * ballSup T x (lilR (n + 1)) ω
        ≤ phi (lilR (n + 1)) * (ε * (phi (lilR (n + 1)))⁻¹) :=
          mul_le_mul_of_nonneg_left hsup_le hphi_pos.le
      _ = ε := by field_simp [hphi_pos.ne']
  exact ((tendsto_lilR_nhdsGT_zero.comp (tendsto_add_atTop_nat 1)).frequently hfreq_n).mono
    fun r hr ↦ lt_of_le_of_lt hr hε_lt

/-- Almost sure vanishing of the critical Chung LIL lower limit
$\liminf_{r \to 0^+} \phi(r) M_r(x) = 0$ in `EReal` (together with coboundedness and real
`liminf`) for any centered isotropic spherical Gaussian field $T$ with critical $\ell^{-4}$
angular power spectrum decay. -/
theorem ae_liminf_phi_mul_ballSup_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C)
    (hC : HasCriticalPowerSpectrum C) (x : Sphere2) :
    ∀ᵐ ω ∂P,
      Filter.liminf (fun r : ℝ ↦ ((phi r * ballSup T x r ω : ℝ) : EReal))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) = 0 ∧
      Filter.IsCoboundedUnder (· ≥ ·) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (fun r : ℝ ↦ phi r * ballSup T x r ω) ∧
      Filter.liminf (fun r : ℝ ↦ phi r * ballSup T x r ω)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) = 0 := by
  filter_upwards [ae_frequently_phi_mul_ballSup_lt hT hC x] with ω hω
  let u : ℝ → ℝ := fun r ↦ phi r * ballSup T x r ω
  have hu_nonneg : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ u r := by
    filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-Real.exp 1))] with r hr
    exact mul_nonneg (phi_pos hr.1 hr.2).le (ballSup_nonneg T x hr.1 ω)
  have hcobd : Filter.IsCoboundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ)) u :=
    ⟨1, fun a ha ↦ let ⟨r, hr1, hr2⟩ := ((hω 1 zero_lt_one).and_eventually ha).exists
      hr2.trans hr1.le⟩
  have hbd_below : Filter.IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ)) u := ⟨0, hu_nonneg⟩
  have hle_zero_ereal :
      Filter.liminf (fun r : ℝ ↦ ((u r : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) ≤ 0 := by
    refine EReal.le_of_forall_lt_iff_le.mp fun ε hε ↦ ?_
    exact Filter.liminf_le_of_frequently_le
      ((hω ε (EReal.coe_pos.mp hε)).mono fun r hr ↦ EReal.coe_le_coe_iff.mpr hr.le)
      ⟨⊥, Eventually.of_forall fun _ ↦ bot_le⟩
  have hge_zero_ereal :
      (0 : EReal) ≤ Filter.liminf (fun r : ℝ ↦ ((u r : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) :=
    Filter.le_liminf_of_le ⟨⊤, fun _ _ ↦ le_top⟩
      (hu_nonneg.mono fun r hr ↦ EReal.coe_le_coe_iff.mpr hr)
  have hle_zero : Filter.liminf u (𝓝[>] (0 : ℝ)) ≤ 0 :=
    le_of_forall_pos_le_add fun ε hε ↦ by
      rw [zero_add]
      exact Filter.liminf_le_of_frequently_le ((hω ε hε).mono fun r hr ↦ hr.le) hbd_below
  have hge_zero : 0 ≤ Filter.liminf u (𝓝[>] (0 : ℝ)) :=
    Filter.le_liminf_of_le hcobd hu_nonneg
  exact ⟨le_antisymm hle_zero_ereal hge_zero_ereal, hcobd, le_antisymm hle_zero hge_zero⟩

/-- Upper Chung LIL bound (`\label{prop.weak.Chung}`, part (i)): for any $A_1 > 0$,
$\liminf_{r \to 0^+} \phi(r) M_r(x) \le 2 \sqrt{A_1}$ almost surely in `EReal`. -/
theorem prop_weak_Chung_part_i_of_smallBall
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C) (hC : HasCriticalPowerSpectrum C)
    {A₁ : ℝ} (hA₁ : 0 < A₁) (x : Sphere2) :
    ∀ᵐ ω ∂P,
      Filter.liminf (fun r : ℝ ↦ ((phi r * ballSup T x r ω : ℝ) : EReal))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) ≤ ((2 * Real.sqrt A₁ : ℝ) : EReal) := by
  filter_upwards [ae_liminf_phi_mul_ballSup_eq_zero hT hC x] with ω ⟨hω, _, _⟩
  rw [hω, ← EReal.coe_zero, EReal.coe_le_coe_iff]
  exact mul_nonneg zero_le_two (Real.sqrt_pos.mpr hA₁).le

/-- **Proposition** (`\label{prop.weak.Chung}`, part (i)): existence of small-ball constants
$A_1 > 0$ and $\varepsilon_0 \in (0, 1/2)$ together with the almost-sure Chung LIL upper bound
$\liminf_{r \to 0^+} \phi(r) M_r(x) \le 2\sqrt{A_1}$ in `EReal`. -/
theorem prop_weak_Chung_part_i
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C) (hC : HasCriticalPowerSpectrum C) :
    ∃ A₁ > 0, ∃ ε₀ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (∀ (x : Sphere2) {r ε : ℝ}, ε ∈ Set.Ioo 0 ε₀ → ε < r →
        Real.exp (-A₁ * psi r ε) ≤ P.real {ω | ballSup T x r ω < ε}) ∧
      ∀ x : Sphere2, ∀ᵐ ω ∂P,
        Filter.liminf (fun r : ℝ ↦ ((phi r * ballSup T x r ω : ℝ) : EReal))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) ≤ ((2 * Real.sqrt A₁ : ℝ) : EReal) := by
  obtain ⟨A₁, hA₁, ε₀, hε₀, hSB⟩ := prop_weak_SD_part_i hT hC
  exact ⟨A₁, hA₁, ε₀, hε₀, hSB, fun x ↦ prop_weak_Chung_part_i_of_smallBall hT hC hA₁ x⟩

/-- **Refutation of lower Chung LIL bound** (`\label{prop.weak.Chung}`, part (ii)): there is no
$A_2 > 0$ with $\liminf_{r \to 0^+} \phi(r) M_r(x) \ge \sqrt{A_2}$ almost surely in `EReal`. -/
theorem not_prop_weak_Chung_part_ii
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C)
    (hC : HasCriticalPowerSpectrum C) (x : Sphere2) :
    ¬ ∃ A₂ : ℝ, 0 < A₂ ∧
      ∀ᵐ ω ∂P, ((Real.sqrt A₂ : ℝ) : EReal) ≤
        Filter.liminf (fun r : ℝ ↦ ((phi r * ballSup T x r ω : ℝ) : EReal))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
  rintro ⟨A₂, hA₂, hge⟩
  obtain ⟨ω, ⟨h0, _, _⟩, hle⟩ := ((ae_liminf_phi_mul_ballSup_eq_zero hT hC x).and hge).exists
  rw [h0, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hle
  exact (Real.sqrt_pos.mpr hA₂).not_ge hle

/-- **Refutation of eventual lower Chung LIL bound** (`\label{prop.weak.Chung}`, part (ii)): there
is no $A_2 > 0$ such that $\phi(r) M_r(x) \ge \sqrt{A_2}$ eventually as $r \to 0^+$ almost
surely. -/
theorem not_prop_weak_Chung_part_ii_eventually
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C)
    (hC : HasCriticalPowerSpectrum C) (x : Sphere2) :
    ¬ ∃ A₂ : ℝ, 0 < A₂ ∧
      ∀ᵐ ω ∂P, ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        Real.sqrt A₂ ≤ phi r * ballSup T x r ω := by
  rintro ⟨A₂, hA₂, hev⟩
  obtain ⟨ω, hfreq, hω_ev⟩ := ((ae_frequently_phi_mul_ballSup_lt hT hC x).and hev).exists
  obtain ⟨r, hr_lt, hr_ge⟩ :=
    ((hfreq (Real.sqrt A₂) (Real.sqrt_pos.mpr hA₂)).and_eventually hω_ev).exists
  exact hr_lt.not_ge hr_ge

/-- **Refutation of positive Chung LIL limit** (`\label{thm.main.new}`,
`\eqref{eqn.Chung.lil.sphere}`): for any $x \in \mathbb{S}^2$, there is no constant $p > 0$ such
that $\liminf_{r \to 0^+} \phi(r) M_r(x) = p$ almost surely in `EReal`. -/
theorem not_thm_main_new_chung_lil
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C)
    (hC : HasCriticalPowerSpectrum C) (x : Sphere2) :
    ¬ ∃ p : ℝ, 0 < p ∧
      ∀ᵐ ω ∂P, Filter.liminf (fun r : ℝ ↦ ((phi r * ballSup T x r ω : ℝ) : EReal))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) = (p : EReal) := by
  rintro ⟨p, hp, heq⟩
  obtain ⟨ω, ⟨h0, _, _⟩, hp_eq⟩ := ((ae_liminf_phi_mul_ballSup_eq_zero hT hC x).and heq).exists
  rw [h0, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at hp_eq
  linarith

/-- **Refutation of uniform-in-$x$ positive Chung LIL limit** (`\label{thm.main.new}`,
`\eqref{eqn.Chung.lil.sphere}`): there is no constant $p > 0$ such that
$\liminf_{r \to 0^+} \phi(r) M_r(x) = p$ almost surely in `EReal` for all $x \in \mathbb{S}^2$. -/
theorem not_thm_main_new_chung_lil_forall
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C)
    (hC : HasCriticalPowerSpectrum C) :
    ¬ ∃ p : ℝ, 0 < p ∧ ∀ x : Sphere2,
      ∀ᵐ ω ∂P, Filter.liminf (fun r : ℝ ↦ ((phi r * ballSup T x r ω : ℝ) : EReal))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) = (p : EReal) := by
  rintro ⟨p, hp, hall⟩
  let x₀ : Sphere2 := ⟨WithLp.toLp 2 ![1, 0, 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]⟩
  exact not_thm_main_new_chung_lil hT hC x₀ ⟨p, hp, hall x₀⟩

end Papers.arxiv_2508_08562
