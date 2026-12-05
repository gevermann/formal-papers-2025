module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Ceresa Dussel, Julián Fernández
   Bonder, Ariel Salort, "$\Gamma-$convergence of energy functionals in fractional Orlicz spaces
   beyond the $\Delta_2$ condition", arXiv:2502.07568 (v2), https://arxiv.org/abs/2502.07568.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07568.GammaBounds
public import Papers.arxiv_2502_07568.Mollification
public import Papers.arxiv_2502_07568.Spaces
public import Papers.arxiv_2502_07568.UniformConvergence

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# $\Gamma$-Convergence and $\liminf$ Inequality in Fractional Orlicz Spaces (`arXiv:2502.07568v2`)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
main results of Ignacio Ceresa Dussel, Julián Fernández Bonder, and Ariel Salort,
*$\Gamma$-convergence of energy functionals in fractional Orlicz spaces beyond the $\Delta_2$
condition*, `arXiv:2502.07568v2` (`CFBS_arxiv.tex`, Section 1
`\eqref{J.lim}` and Section 3 Remark, `Theorem \ref{teo.liminf}`, `Theorem \ref{coro1}`, and
`Remark \ref{rem.dominio}`).

## Main declarations

* `tendsto_fracEnergy_limitEnergyClassical_seq`: sequential convergence
  `fracEnergy A μ (s k) (u_seq k) → limitEnergyClassical A μ u` on $C^2$-bounded, uniformly
  compactly supported sequences (`CFBS_arxiv.tex`, Section 3 Remark, lines 592–597).
* `limitEnergy_le_liminf_fracEnergy`, `memOrliczSobolev_top_of_liminf_fracEnergy_lt_top`,
  `limitEnergy_le_liminf_fracEnergy_and_memOrliczSobolev`: complete `Theorem \ref{teo.liminf}`
  (`CFBS_arxiv.tex`, lines 603–668): for any $N$-function `A` without $\Delta_2$ assumptions,
  `u ∈ E^A(E)`, `u_k → u` in `E^A(E)`, and `s_k ∈ (0, 1)` with `s_k → 1`,
  `limitEnergy A μ u ≤ liminf_{k→∞} fracEnergy A μ (s_k) (u_k)`, and finiteness of the right-hand
  side implies `u ∈ W^1 L^A(E)`.
* `barFracEnergy`, `barFracEnergy_def`, `barFracEnergy_of_mem`, `barFracEnergy_of_not_mem`,
  `barFracEnergy_congr_ae`, `fracEnergy_le_barFracEnergy`, `barLimitEnergy`, `barLimitEnergy_def`,
  `barLimitEnergy_of_mem`, `barLimitEnergy_of_not_mem`, `barLimitEnergy_congr_ae`,
  `limitEnergy_le_barLimitEnergy`: the extended functionals $\bar{\mathcal{J}}_s$ and
  $\bar{\mathcal{J}}$ on $W^s_0 L^A(\Omega)$ and $W^1_0 L^A(\Omega)$ (`CFBS_arxiv.tex`,
  `\eqref{J.lim}`, lines 182–195).
* `limitEnergy_le_liminf_barFracEnergy`, `barLimitEnergy_le_liminf_barFracEnergy`,
  `barLimitEnergy_le_liminf_barFracEnergy_of_global`: the $\Gamma$-$\liminf$ inequalities for
  $\bar{\mathcal{J}}_s$ (`CFBS_arxiv.tex`, `Theorem \ref{coro1}` (i), lines 710–726).
* `limsup_barFracEnergy_le_barLimitEnergy`, `limsup_nhdsLT_barFracEnergy_le_barLimitEnergy`: the
  $\Gamma$-$\limsup$ inequalities via constant recovery sequences on the whole modular domain
  (`CFBS_arxiv.tex`, `Theorem \ref{coro1}` (ii), lines 710–726).
* `exists_memOrliczSobolevZero_not_memOrliczSobolevZeroHeart`: explicit separation witness showing
  that the effective domain of $\bar{\mathcal{J}}$ is strictly larger than $W^1_0 E^A(\Omega)$
  beyond $\Delta_2$ (`CFBS_arxiv.tex`, `Remark \ref{rem.dominio}`, lines 728–732).

## Source correspondence

Corresponds to `CFBS_arxiv.tex` (`arXiv:2502.07568v2`):
* Section 1, `\eqref{J.lim}` (lines 182–195): `barFracEnergy`, `barLimitEnergy`.
* Section 3, Remark (lines 592–597): `tendsto_fracEnergy_limitEnergyClassical_seq`.
* Section 3, `Theorem \ref{teo.liminf}` (lines 603–668): `limitEnergy_le_liminf_fracEnergy`,
  `memOrliczSobolev_top_of_liminf_fracEnergy_lt_top`,
  `limitEnergy_le_liminf_fracEnergy_and_memOrliczSobolev`.
* Section 3, `Theorem \ref{coro1}` (lines 710–726): `limitEnergy_le_liminf_barFracEnergy`,
  `barLimitEnergy_le_liminf_barFracEnergy`, `barLimitEnergy_le_liminf_barFracEnergy_of_global`,
  `limsup_barFracEnergy_le_barLimitEnergy`, `limsup_nhdsLT_barFracEnergy_le_barLimitEnergy`.
* Section 3, `Remark \ref{rem.dominio}` (lines 728–732):
  `exists_memOrliczSobolevZero_not_memOrliczSobolevZeroHeart`.
-/

public noncomputable section

open Filter Set Topology TopologicalSpace ContinuousLinearMap MeasureTheory
open scoped ENNReal NNReal ContDiff Convolution Distributions InnerProductSpace Gradient

namespace Papers.arxiv_2502_07568

section LiminfTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Existence of a smooth, compactly supported, nonnegative probability mollifier on any
finite-dimensional real inner product space equipped with an additive Haar measure. -/
private lemma exists_standardMollifier (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ ρ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ ∧ HasCompactSupport ρ ∧ (∀ x, 0 ≤ ρ x) ∧
      ∫ x, ρ x ∂μ = 1 := by
  let φ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hpos : 0 < ∫ x, φ x ∂μ :=
    integral_pos_of_integrable_nonneg_ne_zero (x := (0 : E)) φ.continuous
      (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
      (fun _ ↦ φ.nonneg)
      (by simp [φ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)])
  let c : ℝ := ∫ x, φ x ∂μ
  refine ⟨fun x ↦ c⁻¹ * φ x, contDiff_const.mul φ.contDiff,
    φ.hasCompactSupport.comp_left (g := fun y ↦ c⁻¹ * y) (mul_zero _),
    fun _ ↦ mul_nonneg (inv_nonneg.2 hpos.le) φ.nonneg, ?_⟩
  rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- On any compact set `K`, convergence to `0` in `eLuxemburgNorm` implies
`∫⁻ x in K, ‖u_k x - u x‖ₑ ∂μ → 0`. -/
private lemma tendsto_setLIntegral_enorm_sub_of_tendsto_eLuxemburgNorm {F : Type*}
    [SeminormedAddCommGroup F] {A : ℝ → ℝ} (hA : IsNFunction A) {μ : Measure E}
    [μ.IsAddHaarMeasure] {K : Set E} (hK : IsCompact K) {u_seq : ℕ → E → F} {u : E → F}
    (hu_seq : ∀ k, AEStronglyMeasurable (u_seq k) μ) (hu : AEStronglyMeasurable u μ)
    (h_tend : Tendsto (fun k ↦ eLuxemburgNorm (toYoungFunction A) (u_seq k - u) μ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫⁻ x in K, ‖u_seq k x - u x‖ₑ ∂μ) atTop (𝓝 0) := by
  have ht_mod := tendsto_lintegral_sub_of_tendsto_eLuxemburgNorm hA hu_seq hu h_tend
  rw [ENNReal.tendsto_nhds_zero] at ht_mod ⊢
  intro ε hε
  rcases eq_or_ne ε (∞ : ℝ≥0∞) with rfl | hε_top
  · exact Eventually.of_forall fun _ ↦ le_top
  have hε_pos : (0 : ℝ) < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  have hμK_lt : μ K < (∞ : ℝ≥0∞) := hK.measure_lt_top
  have hμK_nn : 0 ≤ μ.real K := ENNReal.toReal_nonneg
  let η : ℝ := ε.toReal / (2 * (μ.real K + 1))
  have hη : 0 < η := by positivity
  have hAη : 0 < A η := hA.pos_of_ne_zero hη.ne'
  let c : ℝ≥0 := ⟨η / A η, by positivity⟩
  have hc0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (by
    rw [← NNReal.coe_ne_zero]; exact (by positivity : η / A η ≠ 0))
  let δ_mod : ℝ≥0∞ := (c : ℝ≥0∞)⁻¹ * ENNReal.ofReal (ε.toReal / 2)
  have hδ_mod : 0 < δ_mod :=
    ENNReal.mul_pos (ENNReal.inv_ne_zero.2 ENNReal.coe_ne_top)
      (ENNReal.ofReal_pos.2 (half_pos hε_pos)).ne'
  refine (ht_mod δ_mod hδ_mod).mono fun k hk ↦ ?_
  have h_pt : ∀ x, ‖u_seq k x - u x‖ₑ ≤
      ENNReal.ofReal η + (c : ℝ≥0∞) * ENNReal.ofReal (A ‖u_seq k x - u x‖) := by
    intro x
    have hc_eq : (c : ℝ≥0∞) = ENNReal.ofReal (η / A η) :=
      (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm
    rw [← ofReal_norm, hc_eq,
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add hη.le (mul_nonneg (by positivity) (hA.nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    set r : ℝ := ‖u_seq k x - u x‖
    by_cases hr : r ≤ η
    · linarith [mul_nonneg (by positivity : 0 ≤ η / A η) (hA.nonneg r)]
    · push Not at hr
      have h1 : 1 ≤ r / η := (one_le_div hη).2 hr.le
      have hsc := isNFunction_le_mul_of_one_le hA h1 hη.le
      rw [div_mul_cancel₀ _ hη.ne'] at hsc
      have h2 : r ≤ (η / A η) * A r := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hAη]
        rw [div_mul_eq_mul_div, div_le_iff₀ hη] at hsc
        linarith
      linarith
  calc
    ∫⁻ x in K, ‖u_seq k x - u x‖ₑ ∂μ
        ≤ ∫⁻ x in K, (ENNReal.ofReal η + (c : ℝ≥0∞) * ENNReal.ofReal (A ‖u_seq k x - u x‖)) ∂μ :=
          setLIntegral_mono' hK.measurableSet fun x _ ↦ h_pt x
    _ = ∫⁻ _ in K, ENNReal.ofReal η ∂μ +
          ∫⁻ x in K, (c : ℝ≥0∞) * ENNReal.ofReal (A ‖u_seq k x - u x‖) ∂μ :=
          lintegral_add_left measurable_const _
    _ = ENNReal.ofReal η * μ K +
          (c : ℝ≥0∞) * ∫⁻ x in K, ENNReal.ofReal (A ‖u_seq k x - u x‖) ∂μ := by
          rw [setLIntegral_const, lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    _ ≤ ENNReal.ofReal (ε.toReal / 2) + (c : ℝ≥0∞) * δ_mod := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left ((setLIntegral_le_lintegral _ _).trans hk)
            zero_le)
          rw [← ENNReal.ofReal_toReal hμK_lt.ne, ← ENNReal.ofReal_mul hη.le]
          refine ENNReal.ofReal_le_ofReal ?_
          change η * μ.real K ≤ ε.toReal / 2
          have hK_lt1 : μ.real K / (μ.real K + 1) < 1 :=
            (div_lt_one (by linarith)).2 (by linarith)
          have h_alg : η * μ.real K = (ε.toReal / 2) * (μ.real K / (μ.real K + 1)) := by
            dsimp [η]; field_simp
          rw [h_alg]
          nlinarith
    _ = ENNReal.ofReal (ε.toReal / 2) + ENNReal.ofReal (ε.toReal / 2) := by
          dsimp [δ_mod]
          rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 ENNReal.coe_ne_top, one_mul]
    _ = ε := by
          rw [← ENNReal.ofReal_add (half_pos hε_pos).le (half_pos hε_pos).le, add_halves,
            ENNReal.ofReal_toReal hε_top]

/-- **Section 3 Remark (`arXiv:2502.07568v2`, `CFBS_arxiv.tex`, lines 592–597)**:
sequential convergence `fracEnergy A μ (s k) (u_seq k) → limitEnergyClassical A μ u` for
`ContDiff ℝ 2` uniformly `ec2Norm`-bounded and uniformly compactly supported functions whose
gradients converge pointwise on `Metric.ball 0 (2 * R)`. -/
theorem tendsto_fracEnergy_limitEnergyClassical_seq {A : ℝ → ℝ} (hA : IsNFunction A)
    {μ : Measure E} [μ.IsAddHaarMeasure] {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    {u_seq : ℕ → E → ℝ} (hu_cd : ∀ k, ContDiff ℝ 2 (u_seq k))
    (hu_bd : ∀ k, ec2Norm (u_seq k) ≤ ENNReal.ofReal C)
    (hu_supp : ∀ k, tsupport (u_seq k) ⊆ Metric.closedBall (0 : E) R)
    {u : E → ℝ} (hu_grad_cont : Continuous (gradient u))
    (hu_grad_tend : ∀ x ∈ Metric.ball (0 : E) (2 * R),
      Tendsto (fun k ↦ gradient (u_seq k) x) atTop (𝓝 (gradient u x)))
    (hu_u_supp : tsupport u ⊆ Metric.closedBall (0 : E) R)
    {s : ℕ → ℝ} (_hs0 : ∀ k, 0 < s k) (hs1 : ∀ k, s k < 1)
    (hs_tend : Tendsto s atTop (𝓝 1)) :
    Tendsto (fun k ↦ fracEnergy A μ (s k) (u_seq k)) atTop (𝓝 (limitEnergyClassical A μ u)) := by
  by_cases hE : Subsingleton E
  · have h_seq0 : ∀ k (y z : E), u_seq k y - u_seq k z = 0 := fun k y z ↦
      sub_eq_zero.2 (congrArg (u_seq k) (Subsingleton.elim y z))
    have h_g0 : ∀ x : E, gradient u x = 0 := fun x ↦ Subsingleton.elim _ _
    have h_lhs0 : ∀ k, fracEnergy A μ (s k) (u_seq k) = 0 := fun k ↦ by
      simp [fracEnergy_def, fracEnergyDensity_def, h_seq0, hA.map_zero]
    have h_rhs0 : limitEnergyClassical A μ u = 0 := by
      simp [limitEnergyClassical_def, h_g0, limitYoungFuncVec_zero A μ hA.map_zero]
    simp [h_lhs0, h_rhs0]
  rw [not_subsingleton_iff_nontrivial] at hE
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : E)
  let e : E := ‖w₀‖⁻¹ • w₀
  have he : ‖e‖ = 1 := by simp [e, norm_smul, hw₀]
  have h_lim_eq : ∀ {v : E → ℝ}, tsupport v ⊆ Metric.closedBall (0 : E) R →
      limitEnergyClassical A μ v =
        ∫⁻ x in Metric.ball (0 : E) (2 * R),
          ENNReal.ofReal (limitYoungFuncVec A μ (gradient v x)) ∂μ := fun {v} hv_supp ↦ by
    rw [limitEnergyClassical_def,
      ← lintegral_add_compl (s := Metric.ball (0 : E) (2 * R)) _ measurableSet_ball]
    suffices h0 : ∫⁻ x in (Metric.ball (0 : E) (2 * R))ᶜ,
        ENNReal.ofReal (limitYoungFuncVec A μ (gradient v x)) ∂μ = 0 by rw [h0, add_zero]
    refine setLIntegral_eq_zero measurableSet_ball.compl fun x hx ↦ ?_
    have hnot : x ∉ tsupport v := fun hm ↦ hx (by
      have hb := hv_supp hm
      rw [Metric.mem_closedBall, dist_zero_right] at hb
      rw [Metric.mem_ball, dist_zero_right]
      linarith)
    have hgrad0 : gradient v x = 0 := by
      have hfd0 : fderiv ℝ v x = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hnot
      simp [gradient, hfd0]
    simp [hgrad0, limitYoungFuncVec_zero A μ hA.map_zero]
  have hint_u : IntegrableOn (fun x : E ↦ limitYoungFuncVec A μ (gradient u x))
      (Metric.ball (0 : E) (2 * R)) μ :=
    (((limitYoungFuncVec_continuous hA).comp hu_grad_cont).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (2 * R))).mono_set Metric.ball_subset_closedBall
  have hint_seq : ∀ k, IntegrableOn (fun x : E ↦ limitYoungFuncVec A μ (gradient (u_seq k) x))
      (Metric.ball (0 : E) (2 * R)) μ := fun k ↦ by
    have hgrad_cont : Continuous (gradient (u_seq k)) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp
        ((hu_cd k).continuous_fderiv (by decide : (2 : WithTop ℕ∞) ≠ 0))
    exact (((limitYoungFuncVec_continuous hA).comp hgrad_cont).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (2 * R))).mono_set Metric.ball_subset_closedBall
  have h_lim_u_eq : (limitEnergyClassical A μ u).toReal =
      ∫ x in Metric.ball (0 : E) (2 * R), limitYoungFuncVec A μ (gradient u x) ∂μ := by
    rw [h_lim_eq hu_u_supp, ← ofReal_integral_eq_lintegral_ofReal hint_u
      (ae_of_all _ fun x ↦ limitYoungFuncVec_nonneg hA μ _),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_ball fun x _ ↦
        limitYoungFuncVec_nonneg hA μ _)]
  have h_lim_u_fin : limitEnergyClassical A μ u < (∞ : ℝ≥0∞) := by
    rw [h_lim_eq hu_u_supp]
    exact (lintegral_congr fun x ↦ by
      dsimp only
      exact (Real.eNorm_of_nonneg (limitYoungFuncVec_nonneg hA μ _)).symm).trans_lt
      hint_u.hasFiniteIntegral.lt_top
  have h_lim_seq_eq : ∀ k, (limitEnergyClassical A μ (u_seq k)).toReal =
      ∫ x in Metric.ball (0 : E) (2 * R), limitYoungFuncVec A μ (gradient (u_seq k) x) ∂μ :=
    fun k ↦ by
      rw [h_lim_eq (hu_supp k), ← ofReal_integral_eq_lintegral_ofReal (hint_seq k)
        (ae_of_all _ fun x ↦ limitYoungFuncVec_nonneg hA μ _),
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_ball fun x _ ↦
          limitYoungFuncVec_nonneg hA μ _)]
  have h_dct : Tendsto (fun k ↦ (limitEnergyClassical A μ (u_seq k)).toReal) atTop
      (𝓝 (limitEnergyClassical A μ u).toReal) := by
    simp_rw [h_lim_seq_eq, h_lim_u_eq]
    let B_dom : ℝ := limitYoungFunc A μ e C
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B_dom) ?_ ?_
      (integrableOn_const measure_ball_lt_top.ne (C := B_dom)) ?_
    · filter_upwards with k
      exact (hint_seq k).aestronglyMeasurable
    · filter_upwards with k
      filter_upwards [ae_restrict_mem measurableSet_ball] with x _
      rw [Real.norm_of_nonneg (limitYoungFuncVec_nonneg hA μ _)]
      dsimp only [B_dom]
      rw [limitYoungFuncVec_eq_limitYoungFunc hA he]
      have hgrad_le : ‖gradient (u_seq k) x‖ ≤ C := by
        rw [gradient, LinearIsometryEquiv.norm_map]
        exact norm_fderiv_le_of_ec2Norm_le hC (hu_bd k) x
      exact (isNFunction_limitYoungFunc hA he).strictMonoOn_Ici.monotoneOn
        (norm_nonneg _) hC hgrad_le
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact (limitYoungFuncVec_continuous hA).continuousAt.tendsto.comp (hu_grad_tend x hx)
  have hs_nhdsLT : Tendsto s atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨hs_tend, Eventually.of_forall hs1⟩
  have h_unif := tendsto_fracEnergy_limitEnergyClassical_of_ec2Norm_le hA (μ := μ) hR hC
  have h_fin_ev : ∀ᶠ k in atTop, fracEnergy A μ (s k) (u_seq k) < (∞ : ℝ≥0∞) :=
    (hs_nhdsLT.eventually (h_unif 1 zero_lt_one)).mono fun k hk ↦
      (hk _ ⟨hu_cd k, hu_bd k, hu_supp k⟩).2
  have h_toReal_tend : Tendsto (fun k ↦ (fracEnergy A μ (s k) (u_seq k)).toReal) atTop
      (𝓝 (limitEnergyClassical A μ u).toReal) := by
    rw [Metric.tendsto_atTop] at h_dct ⊢
    intro δ hδ
    obtain ⟨N₁, hN₁⟩ := h_dct (δ / 2) (half_pos hδ)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
      (hs_nhdsLT.eventually (h_unif (δ / 2) (half_pos hδ)))
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := (hN₂ k ((le_max_right N₁ N₂).trans hk) _ ⟨hu_cd k, hu_bd k, hu_supp k⟩).1
    have h2 : |(limitEnergyClassical A μ (u_seq k)).toReal -
        (limitEnergyClassical A μ u).toReal| < δ / 2 := by
      simpa [Real.dist_eq] using hN₁ k ((le_max_left N₁ N₂).trans hk)
    calc
      |(fracEnergy A μ (s k) (u_seq k)).toReal - (limitEnergyClassical A μ u).toReal|
          ≤ |(fracEnergy A μ (s k) (u_seq k)).toReal -
              (limitEnergyClassical A μ (u_seq k)).toReal| +
            |(limitEnergyClassical A μ (u_seq k)).toReal -
              (limitEnergyClassical A μ u).toReal| := abs_sub_le _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add h1 h2
      _ = δ := add_halves δ
  have h_eq_lim : limitEnergyClassical A μ u =
      ENNReal.ofReal (limitEnergyClassical A μ u).toReal :=
    (ENNReal.ofReal_toReal h_lim_u_fin.ne).symm
  rw [h_eq_lim]
  exact (ENNReal.tendsto_ofReal h_toReal_tend).congr'
    (h_fin_ev.mono fun k hk ↦ ENNReal.ofReal_toReal hk.ne)

/-- **`Theorem \ref{teo.liminf}` (`arXiv:2502.07568v2`, Section 3, `CFBS_arxiv.tex`,
lines 603–668)**: for any $N$-function `A` (without any $\Delta_2$ growth assumption), any
`u ∈ E^A(E)`, any sequence `u_k ∈ E^A(E)` converging to `u` in `E^A(E)`, and any sequence
`s_k ∈ (0, 1)` converging to `1`,
`limitEnergy A μ u ≤ liminf_{k→∞} fracEnergy A μ (s_k) (u_k)`. -/
theorem limitEnergy_le_liminf_fracEnergy {A : ℝ → ℝ} (hA : IsNFunction A)
    {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → ℝ} (hu : MemOrliczHeart A u μ)
    {u_seq : ℕ → E → ℝ} (hu_seq : ∀ k, MemOrliczHeart A (u_seq k) μ)
    (hu_tend : Tendsto (fun k ↦ eLuxemburgNorm (toYoungFunction A) (u_seq k - u) μ) atTop (𝓝 0))
    {s : ℕ → ℝ} (hs0 : ∀ k, 0 < s k) (hs1 : ∀ k, s k < 1) (hs_tend : Tendsto s atTop (𝓝 1)) :
    limitEnergy A μ u ≤ liminf (fun k ↦ fracEnergy A μ (s k) (u_seq k)) atTop := by
  obtain ⟨ρ, hρ_cd, hρ_cpt, hρ_nn, hρ_int⟩ := exists_standardMollifier μ
  let L_lim : ℝ≥0∞ := liminf (fun k ↦ fracEnergy A μ (s k) (u_seq k)) atTop
  have hu_mem : MemOrlicz (toYoungFunction A) u μ := hu.memOrlicz hA
  have hu_seq_mem : ∀ k, MemOrlicz (toYoungFunction A) (u_seq k) μ :=
    fun k ↦ (hu_seq k).memOrlicz hA
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (hu_tend.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1)))
  let M_tail : ℝ≥0∞ := eLuxemburgNorm (toYoungFunction A) u μ + 1
  have hM_tail_lt : M_tail < (∞ : ℝ≥0∞) :=
    ENNReal.add_lt_top.2 ⟨hu_mem.eLuxemburgNorm_lt_top, ENNReal.one_lt_top⟩
  let M_fin : ℝ≥0∞ :=
    M_tail + ∑ k ∈ Finset.range N₀, eLuxemburgNorm (toYoungFunction A) (u_seq k) μ
  have hM_fin_lt : M_fin < (∞ : ℝ≥0∞) := by
    refine ENNReal.add_lt_top.2 ⟨hM_tail_lt, ENNReal.sum_lt_top.2 fun k _ ↦ ?_⟩
    exact (hu_seq_mem k).eLuxemburgNorm_lt_top
  have hu_seq_bd : ∀ k, eLuxemburgNorm (toYoungFunction A) (u_seq k) μ ≤ M_fin := by
    intro k
    by_cases hk : N₀ ≤ k
    · have htri : eLuxemburgNorm (toYoungFunction A) (u_seq k) μ ≤ M_tail := by
        have hdecomp : u_seq k = (u_seq k - u) + u := by ext x; simp
        rw [hdecomp]
        refine (eLuxemburgNorm_add_le hA.isYoungFunction
          ((hu_seq_mem k).sub hA.isYoungFunction hu_mem).aestronglyMeasurable
          hu_mem.aestronglyMeasurable).trans ?_
        dsimp [M_tail]
        rw [add_comm]
        gcongr
        exact (hN₀ k hk).le
      dsimp [M_fin]
      exact htri.trans le_self_add
    · push Not at hk
      dsimp [M_fin]
      exact (Finset.single_le_sum (f := fun j ↦ eLuxemburgNorm (toYoungFunction A) (u_seq j) μ)
        (fun _ _ ↦ zero_le) (Finset.mem_range.2 hk)).trans le_add_self
  have h_eps_bound : ∀ {ε : ℝ}, 0 < ε →
      limitEnergyClassical A μ (mollify μ ρ ε u) ≤ L_lim := by
    intro ε hε
    let u_ε : E → ℝ := mollify μ ρ ε u
    let u_kε : ℕ → E → ℝ := fun k ↦ mollify μ ρ ε (u_seq k)
    have hu_ε_cd : ContDiff ℝ 2 u_ε := by
      dsimp only [u_ε]
      rw [mollify_def]
      exact ((hasCompactSupport_mollifierKernel hρ_cpt hε.ne').contDiff_convolution_right
        (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip (MemOrlicz.locallyIntegrable hA hu_mem)
        (contDiff_mollifierKernel hρ_cd ε)).of_le (by simp)
    have hu_kε_cd : ∀ k, ContDiff ℝ 2 (u_kε k) := fun k ↦ by
      dsimp only [u_kε]
      rw [mollify_def]
      exact ((hasCompactSupport_mollifierKernel hρ_cpt hε.ne').contDiff_convolution_right
        (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip (MemOrlicz.locallyIntegrable hA (hu_seq_mem k))
        (contDiff_mollifierKernel hρ_cd ε)).of_le (by simp)
    have hK_lt : mollifierC2Const A μ (mollifierKernel ρ ε) < (∞ : ℝ≥0∞) :=
      mollifierC2Const_lt_top (A := A) (μ := μ) hA (contDiff_mollifierKernel hρ_cd ε)
        (hasCompactSupport_mollifierKernel hρ_cpt hε.ne')
    let C_ε : ℝ := (mollifierC2Const A μ (mollifierKernel ρ ε) * M_fin).toReal
    have hC_ε_nn : 0 ≤ C_ε := ENNReal.toReal_nonneg
    have hu_kε_bd : ∀ k, ec2Norm (u_kε k) ≤ ENNReal.ofReal C_ε := fun k ↦ by
      have h1 := (ec2Norm_mollify_le hA (hu_seq_mem k) hρ_cd hρ_cpt hε.ne').trans
        (mul_le_mul_of_nonneg_left (hu_seq_bd k) zero_le)
      rwa [ENNReal.ofReal_toReal (ENNReal.mul_lt_top hK_lt hM_fin_lt).ne]
    have hgrad_tend : ∀ x : E,
        Tendsto (fun k ↦ gradient (u_kε k) x) atTop (𝓝 (gradient u_ε x)) := by
      intro x
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h_ec2_tend : Tendsto (fun k ↦ ec2Norm (u_kε k - u_ε)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun k ↦ mollifierC2Const A μ (mollifierKernel ρ ε) *
            eLuxemburgNorm (toYoungFunction A) (u_seq k - u) μ) atTop (𝓝 0) := by
          simpa using ENNReal.Tendsto.const_mul hu_tend (Or.inr hK_lt.ne)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
          (fun _ ↦ zero_le) (fun k ↦ ?_)
        exact ec2Norm_mollify_sub_le hA (hu_seq_mem k) hu_mem hρ_cd hρ_cpt hε.ne'
      have h_norm_le : ∀ k, ‖gradient (u_kε k) x - gradient u_ε x‖ ≤
          (ec2Norm (u_kε k - u_ε)).toReal := fun k ↦ by
        have hsub : gradient (u_kε k) x - gradient u_ε x = gradient (u_kε k - u_ε) x := by
          have h1 : ContDiff ℝ 1 (u_kε k) := (hu_kε_cd k).of_le (by decide)
          have h2 : ContDiff ℝ 1 u_ε := hu_ε_cd.of_le (by decide)
          simp [gradient,
            fderiv_sub (h1.differentiable one_ne_zero x) (h2.differentiable one_ne_zero x)]
        rw [hsub, gradient, LinearIsometryEquiv.norm_map, ← ENNReal.toReal_ofReal (norm_nonneg _),
          ofReal_norm]
        refine ENNReal.toReal_mono ?_ (enorm_fderiv_le_ec2Norm (u_kε k - u_ε) x)
        have h_diff_mem : MemOrlicz (toYoungFunction A) (u_seq k - u) μ :=
          (hu_seq_mem k).sub hA.isYoungFunction hu_mem
        exact ((ec2Norm_mollify_sub_le hA (hu_seq_mem k) hu_mem hρ_cd hρ_cpt hε.ne').trans_lt
          (ENNReal.mul_lt_top hK_lt h_diff_mem.eLuxemburgNorm_lt_top)).ne
      have h_toReal_0 : Tendsto (fun k ↦ (ec2Norm (u_kε k - u_ε)).toReal) atTop (𝓝 0) :=
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h_ec2_tend
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_toReal_0
        (fun _ ↦ norm_nonneg _) h_norm_le
    have hu_ε_grad_cont : Continuous (gradient u_ε) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp
        (hu_ε_cd.continuous_fderiv (by decide : (2 : WithTop ℕ∞) ≠ 0))
    have h_ball_le : ∀ R : ℕ,
        (∫⁻ x in Metric.ball (0 : E) ((R : ℝ) + 1),
          ENNReal.ofReal (limitYoungFuncVec A μ (gradient u_ε x)) ∂μ) ≤ L_lim := by
      intro R
      have ht := tendsto_setLIntegral_fracEnergyDensity_seq (μ := μ) hA hC_ε_nn hu_kε_cd hu_kε_bd
        hu_ε_grad_cont (R := (R : ℝ) + 1) (fun x _ ↦ hgrad_tend x) hs0 hs1 hs_tend
      rw [← ht.liminf_eq]
      refine liminf_le_liminf (Eventually.of_forall fun k ↦ ?_)
      calc
        ∫⁻ x in Metric.ball (0 : E) ((R : ℝ) + 1), fracEnergyDensity A μ (s k) (u_kε k) x ∂μ
            ≤ ∫⁻ x, fracEnergyDensity A μ (s k) (u_kε k) x ∂μ := setLIntegral_le_lintegral _ _
        _ = fracEnergy A μ (s k) (u_kε k) := (fracEnergy_def _ _ _ _).symm
        _ ≤ fracEnergy A μ (s k) (u_seq k) :=
              fracEnergy_mollify_le hA (hu_seq_mem k) hρ_cd hρ_cpt hρ_nn hρ_int hε (s k)
    rw [limitEnergyClassical_def]
    let f_lim : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (limitYoungFuncVec A μ (gradient u_ε x))
    have hf_meas : Measurable f_lim :=
      ENNReal.continuous_ofReal.measurable.comp
        ((limitYoungFuncVec_continuous hA).measurable.comp hu_ε_grad_cont.measurable)
    let f_ball : ℕ → E → ℝ≥0∞ := fun R ↦ (Metric.ball (0 : E) ((R : ℝ) + 1)).indicator f_lim
    have h_sup_eq : (⨆ R : ℕ, f_ball R) = f_lim := by
      ext x
      rw [iSup_apply]
      obtain ⟨R, hR⟩ := exists_nat_gt ‖x‖
      have hx_mem : x ∈ Metric.ball (0 : E) ((R : ℝ) + 1) := by
        rw [Metric.mem_ball, dist_zero_right]; linarith
      refine le_antisymm (iSup_le fun n ↦ Set.indicator_le_self _ _ x) ?_
      exact (Set.indicator_of_mem hx_mem f_lim).symm.trans_le
        (le_iSup (fun n : ℕ ↦ f_ball n x) R)
    calc
      ∫⁻ x, ENNReal.ofReal (limitYoungFuncVec A μ (gradient u_ε x)) ∂μ
          = ∫⁻ x, f_lim x ∂μ := rfl
      _ = ∫⁻ x, (⨆ R : ℕ, f_ball R) x ∂μ := by rw [h_sup_eq]
      _ = ∫⁻ x, ⨆ R : ℕ, f_ball R x ∂μ := lintegral_congr fun x ↦ iSup_apply
      _ = ⨆ R : ℕ, ∫⁻ x, f_ball R x ∂μ :=
            lintegral_iSup (f := f_ball) (μ := μ) (fun R ↦ hf_meas.indicator measurableSet_ball)
              (fun m n hmn x ↦ Set.indicator_le_indicator_of_subset
                (Metric.ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hmn 1))
                (fun _ ↦ zero_le) x)
      _ ≤ L_lim := iSup_le fun R ↦ by
            rw [lintegral_indicator measurableSet_ball]
            exact h_ball_le R
  let ε_seq : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  have hε_pos : ∀ m, 0 < ε_seq m := fun m ↦ by dsimp [ε_seq]; positivity
  have hε_tend : Tendsto ε_seq atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine (limitEnergy_le_liminf_limitEnergyClassical_mollify hA hρ_cd hρ_cpt hρ_nn hρ_int
    hu_mem hε_pos hε_tend).trans ?_
  exact (liminf_le_liminf (Eventually.of_forall fun m ↦ h_eps_bound (hε_pos m))).trans_eq
    (liminf_const L_lim)

/-- **`Theorem \ref{teo.liminf}`, Sobolev membership (`arXiv:2502.07568v2`, Section 3,
`CFBS_arxiv.tex`, line 608)**: if `liminf_{k→∞} fracEnergy A μ (s_k) (u_k) < ∞` under the
hypotheses of `limitEnergy_le_liminf_fracEnergy`, then `u ∈ W^1 L^A(E)`. -/
theorem memOrliczSobolev_top_of_liminf_fracEnergy_lt_top {A : ℝ → ℝ} (hA : IsNFunction A)
    {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → ℝ} (hu : MemOrliczHeart A u μ)
    {u_seq : ℕ → E → ℝ} (hu_seq : ∀ k, MemOrliczHeart A (u_seq k) μ)
    (hu_tend : Tendsto (fun k ↦ eLuxemburgNorm (toYoungFunction A) (u_seq k - u) μ) atTop (𝓝 0))
    {s : ℕ → ℝ} (hs0 : ∀ k, 0 < s k) (hs1 : ∀ k, s k < 1) (hs_tend : Tendsto s atTop (𝓝 1))
    (hfin : liminf (fun k ↦ fracEnergy A μ (s k) (u_seq k)) atTop < (∞ : ℝ≥0∞)) :
    MemOrliczSobolev A μ ⊤ u :=
  memOrliczSobolev_top_of_limitEnergy_lt_top hA (hu.memOrlicz hA)
    ((limitEnergy_le_liminf_fracEnergy hA hu hu_seq hu_tend hs0 hs1 hs_tend).trans_lt hfin)

/-- **Complete `Theorem \ref{teo.liminf}` (`arXiv:2502.07568v2`, Section 3, `CFBS_arxiv.tex`,
lines 603–609)**: combines the $\liminf$ inequality with $W^1 L^A(E)$ membership when the
right-hand side is finite. -/
theorem limitEnergy_le_liminf_fracEnergy_and_memOrliczSobolev {A : ℝ → ℝ} (hA : IsNFunction A)
    {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → ℝ} (hu : MemOrliczHeart A u μ)
    {u_seq : ℕ → E → ℝ} (hu_seq : ∀ k, MemOrliczHeart A (u_seq k) μ)
    (hu_tend : Tendsto (fun k ↦ eLuxemburgNorm (toYoungFunction A) (u_seq k - u) μ) atTop (𝓝 0))
    {s : ℕ → ℝ} (hs0 : ∀ k, 0 < s k) (hs1 : ∀ k, s k < 1) (hs_tend : Tendsto s atTop (𝓝 1)) :
    limitEnergy A μ u ≤ liminf (fun k ↦ fracEnergy A μ (s k) (u_seq k)) atTop ∧
      (liminf (fun k ↦ fracEnergy A μ (s k) (u_seq k)) atTop < (∞ : ℝ≥0∞) →
        MemOrliczSobolev A μ ⊤ u) :=
  ⟨limitEnergy_le_liminf_fracEnergy hA hu hu_seq hu_tend hs0 hs1 hs_tend,
    fun hfin ↦ memOrliczSobolev_top_of_liminf_fracEnergy_lt_top hA hu hu_seq hu_tend hs0 hs1
      hs_tend hfin⟩

end LiminfTheorem

section GammaConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Extended fractional Orlicz energy functional $\bar{\mathcal{J}}_s$ on $W^s_0 L^A(\Omega)$
(`CFBS_arxiv.tex`, `\eqref{J.lim}`, lines 183–187): equal to `fracEnergy A μ s u` when
`u ∈ W^s_0 L^A(Ω)` (`MemFracOrliczSobolevZero A μ s Ω u`), and `∞` otherwise. -/
@[expose] def barFracEnergy (A : ℝ → ℝ) (μ : Measure E) (Ω : Opens E) (s : ℝ)
    (u : E → ℝ) : ℝ≥0∞ :=
  @ite _ (MemFracOrliczSobolevZero A μ s Ω u) (Classical.propDecidable _)
    (fracEnergy A μ s u) (∞ : ℝ≥0∞)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Definitional unfolding of `barFracEnergy`. -/
theorem barFracEnergy_def (A : ℝ → ℝ) (μ : Measure E) (Ω : Opens E) (s : ℝ) (u : E → ℝ) :
    barFracEnergy A μ Ω s u =
      @ite _ (MemFracOrliczSobolevZero A μ s Ω u) (Classical.propDecidable _)
        (fracEnergy A μ s u) (∞ : ℝ≥0∞) :=
  rfl

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem barFracEnergy_of_mem {A : ℝ → ℝ} {μ : Measure E} {Ω : Opens E} {s : ℝ} {u : E → ℝ}
    (hu : MemFracOrliczSobolevZero A μ s Ω u) :
    barFracEnergy A μ Ω s u = fracEnergy A μ s u := by
  classical
  rw [barFracEnergy_def]
  exact ite_eq_left_iff.2 fun h ↦ absurd hu h

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem barFracEnergy_of_not_mem {A : ℝ → ℝ} {μ : Measure E} {Ω : Opens E} {s : ℝ} {u : E → ℝ}
    (hu : ¬ MemFracOrliczSobolevZero A μ s Ω u) :
    barFracEnergy A μ Ω s u = (∞ : ℝ≥0∞) := by
  classical
  rw [barFracEnergy_def]
  exact ite_eq_right_iff.2 fun h ↦ absurd h hu

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem fracEnergy_le_barFracEnergy (A : ℝ → ℝ) (μ : Measure E) (Ω : Opens E) (s : ℝ)
    (u : E → ℝ) : fracEnergy A μ s u ≤ barFracEnergy A μ Ω s u := by
  classical
  rw [barFracEnergy_def]
  split_ifs
  · exact le_rfl
  · exact le_top

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem barFracEnergy_congr_ae {A : ℝ → ℝ} {μ : Measure E} {Ω : Opens E} {s : ℝ}
    {u v : E → ℝ} (huv : u =ᵐ[μ] v) :
    barFracEnergy A μ Ω s u = barFracEnergy A μ Ω s v := by
  by_cases hu : MemFracOrliczSobolevZero A μ s Ω u
  · have hv : MemFracOrliczSobolevZero A μ s Ω v := hu.congr_ae huv
    rw [barFracEnergy_of_mem hu, barFracEnergy_of_mem hv, fracEnergy_congr_ae A μ s huv]
  · have hv : ¬ MemFracOrliczSobolevZero A μ s Ω v := fun h ↦ hu (h.congr_ae huv.symm)
    rw [barFracEnergy_of_not_mem hu, barFracEnergy_of_not_mem hv]

/-- Extended limit Orlicz-Sobolev energy functional $\bar{\mathcal{J}}$ on $W^1_0 L^A(\Omega)$
(`CFBS_arxiv.tex`, `\eqref{J.lim}`, lines 189–193): equal to `limitEnergy A μ u` when
`u ∈ W^1_0 L^A(Ω)` (`MemOrliczSobolevZero A μ Ω u`), and `∞` otherwise. -/
@[expose] def barLimitEnergy (A : ℝ → ℝ) (μ : Measure E) (Ω : Opens E) (u : E → ℝ) : ℝ≥0∞ :=
  @ite _ (MemOrliczSobolevZero A μ Ω u) (Classical.propDecidable _)
    (limitEnergy A μ u) (∞ : ℝ≥0∞)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Definitional unfolding of `barLimitEnergy`. -/
theorem barLimitEnergy_def (A : ℝ → ℝ) (μ : Measure E) (Ω : Opens E) (u : E → ℝ) :
    barLimitEnergy A μ Ω u =
      @ite _ (MemOrliczSobolevZero A μ Ω u) (Classical.propDecidable _)
        (limitEnergy A μ u) (∞ : ℝ≥0∞) :=
  rfl

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem barLimitEnergy_of_mem {A : ℝ → ℝ} {μ : Measure E} {Ω : Opens E} {u : E → ℝ}
    (hu : MemOrliczSobolevZero A μ Ω u) :
    barLimitEnergy A μ Ω u = limitEnergy A μ u := by
  classical
  rw [barLimitEnergy_def]
  exact ite_eq_left_iff.2 fun h ↦ absurd hu h

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem barLimitEnergy_of_not_mem {A : ℝ → ℝ} {μ : Measure E} {Ω : Opens E} {u : E → ℝ}
    (hu : ¬ MemOrliczSobolevZero A μ Ω u) :
    barLimitEnergy A μ Ω u = (∞ : ℝ≥0∞) := by
  classical
  rw [barLimitEnergy_def]
  exact ite_eq_right_iff.2 fun h ↦ absurd h hu

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem limitEnergy_le_barLimitEnergy (A : ℝ → ℝ) (μ : Measure E) (Ω : Opens E) (u : E → ℝ) :
    limitEnergy A μ u ≤ barLimitEnergy A μ Ω u := by
  classical
  rw [barLimitEnergy_def]
  split_ifs
  · exact le_rfl
  · exact le_top

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem barLimitEnergy_congr_ae {A : ℝ → ℝ} {μ : Measure E} {Ω : Opens E} {u v : E → ℝ}
    (huv : u =ᵐ[μ] v) :
    barLimitEnergy A μ Ω u = barLimitEnergy A μ Ω v := by
  by_cases hu : MemOrliczSobolevZero A μ Ω u
  · have hv : MemOrliczSobolevZero A μ Ω v := hu.congr_ae huv
    rw [barLimitEnergy_of_mem hu, barLimitEnergy_of_mem hv, limitEnergy_congr_ae A μ huv]
  · have hv : ¬ MemOrliczSobolevZero A μ Ω v := fun h ↦ hu (h.congr_ae huv.symm)
    rw [barLimitEnergy_of_not_mem hu, barLimitEnergy_of_not_mem hv]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma memOrliczHeart_of_restrict_ae_zero_compl {A : ℝ → ℝ} (hA : IsNFunction A)
    {μ : Measure E} {Ω : Opens E} {u : E → ℝ} (hu_res : MemOrliczHeart A u (μ.restrict Ω))
    (hu_out : u =ᵐ[μ.restrict (Ω : Set E)ᶜ] 0) : MemOrliczHeart A u μ := by
  have hae : u =ᵐ[μ] (Ω : Set E).indicator u := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {x | u x ≠ (Ω : Set E).indicator u x} ⊆ (Ω : Set E)ᶜ ∩ {x | u x ≠ 0} := by
      intro x hx
      by_cases hxΩ : x ∈ (Ω : Set E)
      · exact absurd (Set.indicator_of_mem hxΩ u).symm hx
      · refine ⟨hxΩ, fun hu0 ↦ hx ?_⟩
        rw [Set.indicator_of_notMem hxΩ, hu0]
    have hzero : μ ((Ω : Set E)ᶜ ∩ {x | u x ≠ 0}) = 0 := by
      rw [Set.inter_comm, ← Measure.restrict_apply' Ω.isOpen.measurableSet.compl]
      exact ae_iff.1 hu_out
    exact measure_mono_null hsub hzero
  refine memOrliczHeart_iff.2
    ⟨((aestronglyMeasurable_indicator_iff Ω.isOpen.measurableSet).2
      (memOrliczHeart_iff.1 hu_res).1).congr hae.symm, fun k hk ↦ ?_⟩
  rw [← lintegral_add_compl _ Ω.isOpen.measurableSet]
  have h0 : ∫⁻ x in (Ω : Set E)ᶜ, ENNReal.ofReal (A (‖u x‖ / k)) ∂μ = 0 :=
    (lintegral_congr_ae (hu_out.mono fun x hx ↦ by
      rw [hx, Pi.zero_apply, norm_zero, zero_div, hA.map_zero, ENNReal.ofReal_zero])).trans
      lintegral_zero
  rw [h0, add_zero]
  exact (memOrliczHeart_iff.1 hu_res).2 k hk

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma eLuxemburgNorm_eq_restrict_of_ae_zero_compl {A : ℝ → ℝ} (hA : IsNFunction A)
    {μ : Measure E} {Ω : Opens E} {w : E → ℝ} (hw_out : w =ᵐ[μ.restrict (Ω : Set E)ᶜ] 0) :
    eLuxemburgNorm (toYoungFunction A) w μ =
      eLuxemburgNorm (toYoungFunction A) w (μ.restrict Ω) := by
  rw [eLuxemburgNorm_def, eLuxemburgNorm_def]
  congr 1; ext k; congr 1; ext _
  rw [← lintegral_add_compl _ Ω.isOpen.measurableSet]
  suffices h0 : ∫⁻ x in (Ω : Set E)ᶜ, toYoungFunction A (‖w x‖₊ / k) ∂μ = 0 by rw [h0, add_zero]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [hw_out] with x hx
  simp [hx, toYoungFunction_apply, hA.map_zero]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma exists_strictMono_liminf_lt_add {f : ℕ → ℝ≥0∞}
    (hfin : liminf f atTop < (∞ : ℝ≥0∞)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ m, f (φ m) < liminf f atTop + 1) ∧
      liminf (fun m ↦ f (φ m)) atTop ≤ liminf f atTop := by
  let M : ℝ≥0∞ := liminf f atTop
  let P : ℕ → ℕ → Prop := fun m k ↦ f k < M + ENNReal.ofReal (((m : ℝ) + 1)⁻¹)
  have hfreq : ∀ m : ℕ, ∃ᶠ k in atTop, P m k := fun m ↦
    frequently_lt_of_liminf_lt (by isBoundedDefault)
      (ENNReal.lt_add_right hfin.ne (ENNReal.ofReal_pos.2 (by positivity)).ne')
  have hstep : ∀ m n : ℕ, ∃ k > n, P m k := fun m n ↦ by
    obtain ⟨k, hkP, hnk⟩ := ((hfreq m).and_eventually (eventually_gt_atTop n)).exists
    exact ⟨k, hnk, hkP⟩
  choose next hnext_gt hnext_P using hstep
  let φ : ℕ → ℕ := Nat.rec (next 0 0) (fun m prev ↦ next (m + 1) prev)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦ hnext_gt (m + 1) (φ m)
  have hφ_P : ∀ m, P m (φ m) := fun m ↦ by
    cases m with
    | zero => exact hnext_P 0 0
    | succ m => exact hnext_P (m + 1) (φ m)
  have hφ_lt1 : ∀ m, f (φ m) < M + 1 := fun m ↦ (hφ_P m).trans_le (add_le_add_right (by
    refine ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ ?_)
    linarith [Nat.cast_nonneg (α := ℝ) m]) M)
  have h_err_tend : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (((m : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have h_rhs_tend : Tendsto (fun m : ℕ ↦ M + ENNReal.ofReal (((m : ℝ) + 1)⁻¹)) atTop (𝓝 M) := by
    simpa using (tendsto_const_nhds (x := M)).add h_err_tend
  exact ⟨φ, hφ_mono, hφ_lt1,
    (liminf_le_liminf (Eventually.of_forall fun m ↦ (hφ_P m).le)).trans_eq h_rhs_tend.liminf_eq⟩

/-- **`Theorem \ref{coro1}`, part (i) (`arXiv:2502.07568v2`, Section 3, `CFBS_arxiv.tex`,
lines 717, 723)**: unconditional lower bound
`limitEnergy A μ u ≤ liminf_{k→∞} barFracEnergy A μ Ω (s_k) (u_k)` along any sequence
`u_k → u` in `E^A(E)` and `s_k ∈ (0, 1)` with `s_k → 1`. -/
theorem limitEnergy_le_liminf_barFracEnergy {A : ℝ → ℝ} (hA : IsNFunction A)
    {μ : Measure E} [μ.IsAddHaarMeasure] (Ω : Opens E) {u : E → ℝ} (hu : MemOrliczHeart A u μ)
    {u_seq : ℕ → E → ℝ} (hu_seq : ∀ k, MemOrliczHeart A (u_seq k) μ)
    (hu_tend : Tendsto (fun k ↦ eLuxemburgNorm (toYoungFunction A) (u_seq k - u) μ) atTop (𝓝 0))
    {s : ℕ → ℝ} (hs0 : ∀ k, 0 < s k) (hs1 : ∀ k, s k < 1) (hs_tend : Tendsto s atTop (𝓝 1)) :
    limitEnergy A μ u ≤ liminf (fun k ↦ barFracEnergy A μ Ω (s k) (u_seq k)) atTop :=
  (limitEnergy_le_liminf_fracEnergy hA hu hu_seq hu_tend hs0 hs1 hs_tend).trans
    (liminf_le_liminf
      (Eventually.of_forall fun k ↦ fracEnergy_le_barFracEnergy A μ Ω (s k) (u_seq k)))

/-- **`Theorem \ref{coro1}`, part (i) on $E^A(\Omega)$ (`arXiv:2502.07568v2`, Section 3,
`CFBS_arxiv.tex`, lines 717, 723)**: for every `u ∈ E^A(Ω)` vanishing a.e. outside `Ω`, any
sequence `u_k → u` in `E^A(Ω)`, and any `s_k ∈ (0, 1)` with `s_k → 1`,
`barLimitEnergy A μ Ω u ≤ liminf_{k→∞} barFracEnergy A μ Ω (s_k) (u_k)`. -/
theorem barLimitEnergy_le_liminf_barFracEnergy {A : ℝ → ℝ} (hA : IsNFunction A)
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} {u : E → ℝ}
    (hu : MemOrliczHeart A u (μ.restrict Ω))
    (hu_out : u =ᵐ[μ.restrict (Ω : Set E)ᶜ] 0)
    {u_seq : ℕ → E → ℝ} (hu_seq : ∀ k, MemOrliczHeart A (u_seq k) (μ.restrict Ω))
    (hu_tend : Tendsto (fun k ↦ eLuxemburgNorm (toYoungFunction A) (u_seq k - u)
      (μ.restrict Ω)) atTop (𝓝 0))
    {s : ℕ → ℝ} (hs0 : ∀ k, 0 < s k) (hs1 : ∀ k, s k < 1)
    (hs_tend : Tendsto s atTop (𝓝 1)) :
    barLimitEnergy A μ Ω u ≤ liminf (fun k ↦ barFracEnergy A μ Ω (s k) (u_seq k)) atTop := by
  set M : ℝ≥0∞ := liminf (fun k ↦ barFracEnergy A μ Ω (s k) (u_seq k)) atTop
  rcases eq_or_lt_of_le (le_top : M ≤ (∞ : ℝ≥0∞)) with hM_top | hM_lt
  · rw [hM_top]; exact le_top
  obtain ⟨φ, hφ_mono, hφ_lt, hφ_liminf⟩ := exists_strictMono_liminf_lt_add hM_lt
  have hmem_seq : ∀ m, MemFracOrliczSobolevZero A μ (s (φ m)) Ω (u_seq (φ m)) := fun m ↦ by
    by_contra hnot
    have htop := barFracEnergy_of_not_mem hnot
    have hlt := (hφ_lt m).trans (ENNReal.add_lt_top.2 ⟨hM_lt, ENNReal.one_lt_top⟩)
    rw [htop] at hlt
    exact lt_irrefl (∞ : ℝ≥0∞) hlt
  have h_seq_out : ∀ m, u_seq (φ m) =ᵐ[μ.restrict (Ω : Set E)ᶜ] 0 :=
    fun m ↦ (hmem_seq m).ae_eq_zero_compl
  have hu_g : MemOrliczHeart A u μ := memOrliczHeart_of_restrict_ae_zero_compl hA hu hu_out
  have hu_seq_g : ∀ m, MemOrliczHeart A (u_seq (φ m)) μ :=
    fun m ↦ memOrliczHeart_of_restrict_ae_zero_compl hA (hu_seq (φ m)) (h_seq_out m)
  have hu_tend_g : Tendsto (fun m ↦ eLuxemburgNorm (toYoungFunction A) (u_seq (φ m) - u) μ)
      atTop (𝓝 0) := by
    refine (hu_tend.comp hφ_mono.tendsto_atTop).congr fun m ↦ ?_
    refine (eLuxemburgNorm_eq_restrict_of_ae_zero_compl hA ?_).symm
    filter_upwards [h_seq_out m, hu_out] with x h1 h2
    simp [h1, h2]
  have h_fe_eq : ∀ m, barFracEnergy A μ Ω (s (φ m)) (u_seq (φ m)) =
      fracEnergy A μ (s (φ m)) (u_seq (φ m)) :=
    fun m ↦ barFracEnergy_of_mem (hmem_seq m)
  have h_liminf_fe : liminf (fun m ↦ fracEnergy A μ (s (φ m)) (u_seq (φ m))) atTop ≤ M := by
    simpa [h_fe_eq] using hφ_liminf
  have h_le : limitEnergy A μ u ≤ M :=
    (limitEnergy_le_liminf_fracEnergy hA hu_g hu_seq_g hu_tend_g
      (fun m ↦ hs0 (φ m)) (fun m ↦ hs1 (φ m))
      (hs_tend.comp hφ_mono.tendsto_atTop)).trans h_liminf_fe
  have hu_sob : MemOrliczSobolev A μ ⊤ u :=
    memOrliczSobolev_top_of_liminf_fracEnergy_lt_top hA hu_g hu_seq_g hu_tend_g
      (fun m ↦ hs0 (φ m)) (fun m ↦ hs1 (φ m)) (hs_tend.comp hφ_mono.tendsto_atTop)
      (h_liminf_fe.trans_lt hM_lt)
  rw [barLimitEnergy_of_mem (memOrliczSobolevZero_iff.2 ⟨hu_sob, hu_out⟩)]
  exact h_le

/-- **`Theorem \ref{coro1}`, part (i) (global `E^A(E)` version, `arXiv:2502.07568v2`, Section 3,
`CFBS_arxiv.tex`, lines 717, 723)**: if `u ∈ E^A(E)`, `u_k ∈ E^A(E)` with `u_k → u` in
`E^A(E)`, and `s_k ∈ (0, 1)` with `s_k → 1`, then
`barLimitEnergy A μ Ω u ≤ liminf_{k→∞} barFracEnergy A μ Ω (s_k) (u_k)`. -/
theorem barLimitEnergy_le_liminf_barFracEnergy_of_global {A : ℝ → ℝ} (hA : IsNFunction A)
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} {u : E → ℝ}
    (hu : MemOrliczHeart A u μ)
    {u_seq : ℕ → E → ℝ} (hu_seq : ∀ k, MemOrliczHeart A (u_seq k) μ)
    (hu_tend : Tendsto (fun k ↦ eLuxemburgNorm (toYoungFunction A) (u_seq k - u) μ) atTop (𝓝 0))
    {s : ℕ → ℝ} (hs0 : ∀ k, 0 < s k) (hs1 : ∀ k, s k < 1)
    (hs_tend : Tendsto s atTop (𝓝 1)) :
    barLimitEnergy A μ Ω u ≤ liminf (fun k ↦ barFracEnergy A μ Ω (s k) (u_seq k)) atTop := by
  set M : ℝ≥0∞ := liminf (fun k ↦ barFracEnergy A μ Ω (s k) (u_seq k)) atTop
  rcases eq_or_lt_of_le (le_top : M ≤ (∞ : ℝ≥0∞)) with hM_top | hM_lt
  · rw [hM_top]; exact le_top
  obtain ⟨φ, hφ_mono, hφ_lt, hφ_liminf⟩ := exists_strictMono_liminf_lt_add hM_lt
  have hmem_seq : ∀ m, MemFracOrliczSobolevZero A μ (s (φ m)) Ω (u_seq (φ m)) := fun m ↦ by
    by_contra hnot
    have htop := barFracEnergy_of_not_mem hnot
    have hlt := (hφ_lt m).trans (ENNReal.add_lt_top.2 ⟨hM_lt, ENNReal.one_lt_top⟩)
    rw [htop] at hlt
    exact lt_irrefl (∞ : ℝ≥0∞) hlt
  have h_seq_out : ∀ m, u_seq (φ m) =ᵐ[μ.restrict (Ω : Set E)ᶜ] 0 :=
    fun m ↦ (hmem_seq m).ae_eq_zero_compl
  have hu_out : u =ᵐ[μ.restrict (Ω : Set E)ᶜ] 0 := by
    have h_norm_le : ∀ m, eLuxemburgNorm (toYoungFunction A) u (μ.restrict (Ω : Set E)ᶜ) ≤
        eLuxemburgNorm (toYoungFunction A) (u_seq (φ m) - u) μ := fun m ↦ by
      have hae : u =ᵐ[μ.restrict (Ω : Set E)ᶜ] -(u_seq (φ m) - u) :=
        (h_seq_out m).mono fun x hx ↦ by simp [hx]
      rw [eLuxemburgNorm_congr_ae hae, eLuxemburgNorm_neg,
        eLuxemburgNorm_def, eLuxemburgNorm_def]
      exact le_iInf₂ fun c hc ↦ le_iInf fun hint ↦
        iInf₂_le_of_le c hc <| iInf_le _ <|
          (lintegral_mono' Measure.restrict_le_self le_rfl).trans hint
    have h0 : eLuxemburgNorm (toYoungFunction A) u (μ.restrict (Ω : Set E)ᶜ) = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
        (hu_tend.comp hφ_mono.tendsto_atTop) h_norm_le) zero_le
    exact (eLuxemburgNorm_eq_zero_iff_ae_eq_zero hA.isYoungFunction
      hu.aestronglyMeasurable.restrict).1 h0
  have hu_seq_sub : ∀ m, MemOrliczHeart A (u_seq (φ m)) μ := fun m ↦ hu_seq (φ m)
  have hu_tend_sub : Tendsto (fun m ↦ eLuxemburgNorm (toYoungFunction A) (u_seq (φ m) - u) μ)
      atTop (𝓝 0) :=
    hu_tend.comp hφ_mono.tendsto_atTop
  have h_fe_eq : ∀ m, barFracEnergy A μ Ω (s (φ m)) (u_seq (φ m)) =
      fracEnergy A μ (s (φ m)) (u_seq (φ m)) :=
    fun m ↦ barFracEnergy_of_mem (hmem_seq m)
  have h_liminf_fe : liminf (fun m ↦ fracEnergy A μ (s (φ m)) (u_seq (φ m))) atTop ≤ M := by
    simpa [h_fe_eq] using hφ_liminf
  have h_le : limitEnergy A μ u ≤ M :=
    (limitEnergy_le_liminf_fracEnergy hA hu hu_seq_sub hu_tend_sub
      (fun m ↦ hs0 (φ m)) (fun m ↦ hs1 (φ m))
      (hs_tend.comp hφ_mono.tendsto_atTop)).trans h_liminf_fe
  have hu_sob : MemOrliczSobolev A μ ⊤ u :=
    memOrliczSobolev_top_of_liminf_fracEnergy_lt_top hA hu hu_seq_sub hu_tend_sub
      (fun m ↦ hs0 (φ m)) (fun m ↦ hs1 (φ m)) (hs_tend.comp hφ_mono.tendsto_atTop)
      (h_liminf_fe.trans_lt hM_lt)
  rw [barLimitEnergy_of_mem (memOrliczSobolevZero_iff.2 ⟨hu_sob, hu_out⟩)]
  exact h_le

end GammaConvergence

private lemma barFracEnergy_eq_of_barLimitEnergy_lt_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A : ℝ → ℝ} (hA : IsNFunction A) {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} {u : E → ℝ} (hu : MemOrliczHeart A u (μ.restrict Ω))
    (hfin : barLimitEnergy A μ Ω u < (∞ : ℝ≥0∞)) :
    ∃ (_hu0 : MemOrliczSobolevZero A μ Ω u),
      MemOrliczHeart A u μ ∧
        ∀ {s : ℝ}, 0 < s → s < 1 → barFracEnergy A μ Ω s u = fracEnergy A μ s u := by
  have hu0 : MemOrliczSobolevZero A μ Ω u := by
    by_contra hnot
    have htop := barLimitEnergy_of_not_mem hnot
    rw [htop] at hfin
    exact lt_irrefl (∞ : ℝ≥0∞) hfin
  have hu_global : MemOrliczHeart A u μ :=
    memOrliczHeart_of_restrict_ae_zero_compl hA hu hu0.ae_eq_zero_compl
  have hJ_lt : limitEnergy A μ u < (∞ : ℝ≥0∞) := by rwa [barLimitEnergy_of_mem hu0] at hfin
  have hmod_lt : ∫⁻ x, ENNReal.ofReal (A (2 * |u x|)) ∂μ < (∞ : ℝ≥0∞) := by
    have h2 : (fun x ↦ ENNReal.ofReal (A (2 * |u x|))) =
        fun x ↦ ENNReal.ofReal (A (‖u x‖ / (1 / 2 : ℝ))) := funext fun x ↦ by
      rw [Real.norm_eq_abs, div_eq_mul_inv, show ((1 / 2 : ℝ)⁻¹) = 2 by norm_num, mul_comm]
    rw [h2]
    exact (memOrliczHeart_iff.1 hu_global).2 (1 / 2) (by norm_num)
  refine ⟨hu0, hu_global, fun {s} hs0 hs1 ↦ ?_⟩
  have hfe_lt : fracEnergy A μ s u < (∞ : ℝ≥0∞) :=
    (fracEnergy_le_limitEnergy_add hA hu_global hs0 hs1).trans_lt
      (ENNReal.add_lt_top.2 ⟨hJ_lt, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmod_lt⟩)
  have hfrac_mem : MemFracOrliczSobolev A μ s u :=
    memFracOrliczSobolev_of_fracEnergy_lt_top hA hs1 (hu_global.memOrlicz hA) hfe_lt
  exact barFracEnergy_of_mem (memFracOrliczSobolevZero_iff.2 ⟨hfrac_mem, hu0.ae_eq_zero_compl⟩)

/-- **`Theorem \ref{coro1}`, part (ii) (`arXiv:2502.07568v2`, Section 3, `CFBS_arxiv.tex`,
lines 718, 725)**: for every `u ∈ E^A(Ω)` and every sequence `s_k ∈ (0, 1)` with `s_k → 1`, the
constant sequence `u` is a recovery sequence:
`limsup_{k→∞} barFracEnergy A μ Ω (s_k) u ≤ barLimitEnergy A μ Ω u`. -/
theorem limsup_barFracEnergy_le_barLimitEnergy {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A : ℝ → ℝ} (hA : IsNFunction A) {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} {u : E → ℝ} (hu : MemOrliczHeart A u (μ.restrict Ω))
    {s : ℕ → ℝ} (hs0 : ∀ k, 0 < s k) (hs1 : ∀ k, s k < 1)
    (hs_tend : Tendsto s atTop (𝓝 1)) :
    limsup (fun k ↦ barFracEnergy A μ Ω (s k) u) atTop ≤ barLimitEnergy A μ Ω u := by
  by_cases hfin : barLimitEnergy A μ Ω u < (∞ : ℝ≥0∞)
  · obtain ⟨hu0, hu_global, heq⟩ := barFracEnergy_eq_of_barLimitEnergy_lt_top hA hu hfin
    rw [barLimitEnergy_of_mem hu0]
    have h_fn : (fun k ↦ barFracEnergy A μ Ω (s k) u) = fun k ↦ fracEnergy A μ (s k) u :=
      funext fun k ↦ heq (hs0 k) (hs1 k)
    rw [h_fn]
    exact limsup_seq_fracEnergy_le_limitEnergy hA hu_global hs0 hs1 hs_tend
  · rw [not_lt, top_le_iff] at hfin
    rw [hfin]
    exact le_top

/-- **Continuous `Theorem \ref{coro1}`, part (ii) (`arXiv:2502.07568v2`, Section 3,
`CFBS_arxiv.tex`, lines 718, 725)**: for every `u ∈ E^A(Ω)`,
`limsup_{s ↗ 1} barFracEnergy A μ Ω s u ≤ barLimitEnergy A μ Ω u`. -/
theorem limsup_nhdsLT_barFracEnergy_le_barLimitEnergy {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A : ℝ → ℝ} (hA : IsNFunction A) {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} {u : E → ℝ} (hu : MemOrliczHeart A u (μ.restrict Ω)) :
    limsup (fun s ↦ barFracEnergy A μ Ω s u) (𝓝[<] 1) ≤ barLimitEnergy A μ Ω u := by
  by_cases hfin : barLimitEnergy A μ Ω u < (∞ : ℝ≥0∞)
  · obtain ⟨hu0, hu_global, heq⟩ := barFracEnergy_eq_of_barLimitEnergy_lt_top hA hu hfin
    rw [barLimitEnergy_of_mem hu0]
    have h_ev : ∀ᶠ s in 𝓝[<] 1, barFracEnergy A μ Ω s u = fracEnergy A μ s u := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
      exact heq hs.1 hs.2
    exact (limsup_le_limsup (h_ev.mono fun _ h ↦ h.le)).trans
      (limsup_fracEnergy_le_limitEnergy hA hu_global)
  · rw [not_lt, top_le_iff] at hfin
    rw [hfin]
    exact le_top

/-- **`Remark \ref{rem.dominio}` (`arXiv:2502.07568v2`, Section 3, `CFBS_arxiv.tex`,
lines 728–732)**: beyond the $\Delta_2$ condition, the effective domain of $\bar{\mathcal{J}}$ is
strictly larger than $W^1_0 E^A(\Omega)$. Specifically, for `A = expNFunc` and `Ω = (-1, 1)`,
there exists `u ∈ W^1_0 L^A(Ω) ∩ E^A(Ω)` with `barLimitEnergy A volume Ω u < ∞` and
`u ∉ W^1_0 E^A(Ω)`. -/
theorem exists_memOrliczSobolevZero_not_memOrliczSobolevZeroHeart :
    ∃ (A : ℝ → ℝ) (Ω : TopologicalSpace.Opens ℝ) (u : ℝ → ℝ),
      IsNFunction A ∧ MemOrliczHeart A u (volume.restrict Ω) ∧
        MemOrliczSobolevZero A volume Ω u ∧ barLimitEnergy A volume Ω u < (∞ : ℝ≥0∞) ∧
        ¬ MemOrliczSobolevZeroHeart A volume Ω u := by
  let A : ℝ → ℝ := expNFunc
  have hA : IsNFunction A := isNFunction_expNFunc
  let Ω : Opens ℝ := ⟨Metric.ball (0 : ℝ) 1, Metric.isOpen_ball⟩
  let g_pos : ℝ → ℝ := fun t ↦
    if t ∈ Ioo (0 : ℝ) (1 / 4 : ℝ) then expSeparationProfile (4 * t) else 0
  let g_odd : ℝ → ℝ := fun t ↦ g_pos t - g_pos (-t)
  let u : ℝ → ℝ := fun x ↦ ∫ t in (-1 : ℝ)..x, g_odd t
  have h_scale4 : ∀ {F : ℝ → ℝ≥0∞}, Measurable F →
      ∫⁻ t in Ioo (0 : ℝ) (1 / 4 : ℝ), F (4 * t) =
        ENNReal.ofReal (4 : ℝ)⁻¹ * ∫⁻ s in Ioo (0 : ℝ) 1, F s := by
    intro F hF
    let e4 : ℝ ≃ᵐ ℝ := (Homeomorph.smul (Units.mk0 (4 : ℝ) (by norm_num))).toMeasurableEquiv
    have he4_val : ∀ t : ℝ, e4 t = 4 * t := fun t ↦ by simp [e4, smul_eq_mul]
    have hmap : Measure.map e4 volume = ENNReal.ofReal (4 : ℝ)⁻¹ • volume := by
      have he4_fun : (e4 : ℝ → ℝ) = fun t : ℝ ↦ (4 : ℝ) • t := rfl
      rw [he4_fun]
      simpa using Measure.map_addHaar_smul (volume : Measure ℝ) (by norm_num : (4 : ℝ) ≠ 0)
    have h_eq : ∫⁻ s in Ioo (0 : ℝ) 1, F s ∂(Measure.map e4 volume) =
        ∫⁻ t in Ioo (0 : ℝ) (1 / 4 : ℝ), F (4 * t) := by
      rw [← lintegral_indicator measurableSet_Ioo,
        lintegral_map (hF.indicator measurableSet_Ioo) e4.measurable,
        ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht : t ∈ Ioo (0 : ℝ) (1 / 4 : ℝ)
      · have h4t : e4 t ∈ Ioo (0 : ℝ) 1 := by
          rw [he4_val]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [Set.indicator_of_mem h4t, Set.indicator_of_mem ht, he4_val]
      · have h4t : e4 t ∉ Ioo (0 : ℝ) 1 := fun hm ↦ by
          rw [he4_val] at hm
          exact ht ⟨by linarith [hm.1], by linarith [hm.2]⟩
        rw [Set.indicator_of_notMem h4t, Set.indicator_of_notMem ht]
    rw [← h_eq, hmap, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  have hg_pos_meas : Measurable g_pos := by
    refine Measurable.ite measurableSet_Ioo ?_ measurable_zero
    have heq : (fun t : ℝ ↦ expSeparationProfile (4 * t)) =
        fun t ↦ -(1 / 2 : ℝ) * Real.log (4 * t) := by
      ext t; exact expSeparationProfile_apply (4 * t)
    rw [heq]
    exact (Real.measurable_log.const_mul (-(1 / 2 : ℝ))).comp (measurable_const.mul measurable_id)
  have hg_odd_meas : Measurable g_odd := hg_pos_meas.sub (hg_pos_meas.comp measurable_neg)
  have hmp_neg : MeasurePreserving (fun t : ℝ ↦ -t) volume volume := by
    refine ⟨measurable_neg, ?_⟩
    have hsm := Measure.map_addHaar_smul (volume : Measure ℝ) (by norm_num : (-1 : ℝ) ≠ 0)
    simpa using hsm
  have hA_exp_le : ∀ t : ℝ, ENNReal.ofReal (A t) ≤ expYoung ‖t‖₊ := fun t ↦ by
    have h_eq : A t = Real.exp |t| - |t| - 1 := by
      dsimp only [A]
      rw [expNFunc_def, youngOfRightDeriv_def, intervalIntegral.integral_sub
          (Real.continuous_exp.intervalIntegrable _ _) intervalIntegrable_const,
        integral_exp, intervalIntegral.integral_const, smul_eq_mul, sub_zero, Real.exp_zero,
        mul_one]
      ring
    rw [h_eq, expYoung_apply, coe_nnNorm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (by linarith [abs_nonneg t])
  have hg_odd_split : ∀ k : ℝ, 0 < k →
      (∫⁻ t : ℝ, ENNReal.ofReal (A (‖g_odd t‖ / k))) =
        (∫⁻ t in Ioo (0 : ℝ) (1 / 4 : ℝ),
          ENNReal.ofReal (A (‖expSeparationProfile (4 * t)‖ / k))) +
        ∫⁻ t in Ioo (-(1 / 4 : ℝ)) 0,
          ENNReal.ofReal (A (‖expSeparationProfile (4 * (-t))‖ / k)) := fun k _ ↦ by
    have hpt : ∀ t : ℝ, ENNReal.ofReal (A (‖g_odd t‖ / k)) =
        (Ioo (0 : ℝ) (1 / 4 : ℝ)).indicator
          (fun y ↦ ENNReal.ofReal (A (‖expSeparationProfile (4 * y)‖ / k))) t +
        (Ioo (-(1 / 4 : ℝ)) 0).indicator
          (fun y ↦ ENNReal.ofReal (A (‖expSeparationProfile (4 * (-y))‖ / k))) t := fun t ↦ by
      by_cases ht1 : t ∈ Ioo (0 : ℝ) (1 / 4 : ℝ)
      · have ht2 : t ∉ Ioo (-(1 / 4 : ℝ)) 0 := fun h ↦ by linarith [ht1.1, h.2]
        have hnt : -t ∉ Ioo (0 : ℝ) (1 / 4 : ℝ) := fun h ↦ by linarith [ht1.1, h.1]
        rw [Set.indicator_of_mem ht1, Set.indicator_of_notMem ht2, add_zero]
        dsimp only [g_odd, g_pos]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht1 h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnt), sub_zero]
      · by_cases ht2 : t ∈ Ioo (-(1 / 4 : ℝ)) 0
        · have hnt : -t ∈ Ioo (0 : ℝ) (1 / 4 : ℝ) := ⟨by linarith [ht2.2], by linarith [ht2.1]⟩
          rw [Set.indicator_of_notMem ht1, Set.indicator_of_mem ht2, zero_add]
          dsimp only [g_odd, g_pos]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht1),
            ite_eq_left_iff.mpr (fun h ↦ absurd hnt h), zero_sub, norm_neg]
        · have hnt : -t ∉ Ioo (0 : ℝ) (1 / 4 : ℝ) :=
            fun h ↦ ht2 ⟨by linarith [h.2], by linarith [h.1]⟩
          rw [Set.indicator_of_notMem ht1, Set.indicator_of_notMem ht2, add_zero]
          dsimp only [g_odd, g_pos]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hnt), sub_self, norm_zero, zero_div,
            hA.map_zero, ENNReal.ofReal_zero]
    have hm1 : Measurable ((Ioo (0 : ℝ) (1 / 4 : ℝ)).indicator
        (fun y ↦ ENNReal.ofReal (A (‖expSeparationProfile (4 * y)‖ / k)))) := by
      have hm_sep : Measurable expSeparationProfile := by
        simpa only [expSeparationProfile_def] using Real.measurable_log.const_mul (-(1 / 2 : ℝ))
      exact (ENNReal.continuous_ofReal.measurable.comp (hA.continuous.measurable.comp
        ((continuous_norm.measurable.comp (hm_sep.comp (measurable_id.const_mul (4 : ℝ)))).div_const
          k))).indicator measurableSet_Ioo
    rw [lintegral_congr hpt, lintegral_add_left hm1, lintegral_indicator measurableSet_Ioo,
      lintegral_indicator measurableSet_Ioo]
  have h_neg_eq : ∀ k : ℝ,
      (∫⁻ t in Ioo (-(1 / 4 : ℝ)) 0,
        ENNReal.ofReal (A (‖expSeparationProfile (4 * (-t))‖ / k))) =
      ∫⁻ t in Ioo (0 : ℝ) (1 / 4 : ℝ),
        ENNReal.ofReal (A (‖expSeparationProfile (4 * t)‖ / k)) := fun k ↦ by
    let e_neg : ℝ ≃ᵐ ℝ := MeasurableEquiv.neg ℝ
    have he_val : ∀ t : ℝ, e_neg t = -t := fun _ ↦ rfl
    have hmp : MeasurePreserving e_neg volume volume := hmp_neg
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    rw [← hmp.lintegral_comp_emb e_neg.measurableEmbedding]
    refine lintegral_congr fun t ↦ ?_
    rw [he_val]
    by_cases ht1 : -t ∈ Ioo (-(1 / 4 : ℝ)) 0
    · have ht2 : t ∈ Ioo (0 : ℝ) (1 / 4 : ℝ) := ⟨by linarith [ht1.2], by linarith [ht1.1]⟩
      rw [Set.indicator_of_mem ht1, Set.indicator_of_mem ht2, neg_neg]
    · have ht2 : t ∉ Ioo (0 : ℝ) (1 / 4 : ℝ) :=
        fun hm ↦ ht1 ⟨by linarith [hm.2], by linarith [hm.1]⟩
      rw [Set.indicator_of_notMem ht1, Set.indicator_of_notMem ht2]
  have hg_int_mod : ∫⁻ x : ℝ, ENNReal.ofReal (A ‖g_odd x‖) < (∞ : ℝ≥0∞) := by
    have hmF : Measurable fun s : ℝ ↦ ENNReal.ofReal (A (‖expSeparationProfile s‖ / 1)) :=
      ENNReal.continuous_ofReal.measurable.comp (hA.continuous.measurable.comp
        ((continuous_abs.measurable.comp (by
          simpa only [expSeparationProfile_def] using
            Real.measurable_log.const_mul (-(1 / 2 : ℝ)))).div_const 1))
    have h1 : ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (A ‖expSeparationProfile s‖) <
        (∞ : ℝ≥0∞) := by
      refine (setLIntegral_mono' measurableSet_Ioo fun s _ ↦ hA_exp_le _).trans_lt ?_
      simpa [orliczModular_def] using orliczModular_expYoung_expSeparationProfile_lt_top
    have h_eq : (∫⁻ x : ℝ, ENNReal.ofReal (A ‖g_odd x‖)) =
        (∫⁻ x : ℝ, ENNReal.ofReal (A (‖g_odd x‖ / 1))) := by simp
    rw [h_eq, hg_odd_split 1 zero_lt_one, h_neg_eq 1, ← two_mul, h_scale4 hmF]
    exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simpa using h1))
  have hg_mem : MemOrlicz (toYoungFunction A) g_odd volume := by
    have hmod_lt : orliczModular (toYoungFunction A) g_odd volume < (∞ : ℝ≥0∞) := by
      rw [orliczModular_def]
      simpa [toYoungFunction_apply, coe_nnNorm] using hg_int_mod
    exact memOrlicz_iff.2 ⟨hg_odd_meas.aestronglyMeasurable,
      eLuxemburgNorm_lt_top_of_orliczModular_lt_top hA.isYoungFunction hmod_lt⟩
  have hg_supp_Ioo : ∀ t ∉ Ioo (-1 : ℝ) 1, g_odd t = 0 := fun t ht ↦ by
    have ht1 : t ∉ Ioo (0 : ℝ) (1 / 4 : ℝ) := fun h ↦ ht ⟨by linarith [h.1], by linarith [h.2]⟩
    have ht2 : -t ∉ Ioo (0 : ℝ) (1 / 4 : ℝ) := fun h ↦ ht ⟨by linarith [h.2], by linarith [h.1]⟩
    dsimp only [g_odd, g_pos]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h ht2), sub_self]
  have hg_int : Integrable g_odd volume := by
    have h_on : IntegrableOn g_odd (Ioo (-1 : ℝ) 1) volume :=
      MemOrlicz.integrableOn_of_measure_ne_top hA hg_mem measurableSet_Ioo measure_Ioo_lt_top.ne
    have h_ind : g_odd = (Ioo (-1 : ℝ) 1).indicator g_odd := funext fun t ↦ by
      by_cases ht : t ∈ Ioo (-1 : ℝ) 1
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht, hg_supp_Ioo t ht]
    rw [h_ind]
    exact h_on.integrable_indicator measurableSet_Ioo
  have hg_pos_int : Integrable g_pos volume := by
    have h_on : IntegrableOn g_pos (Ioo (0 : ℝ) (1 / 4 : ℝ)) volume := by
      refine hg_int.integrableOn.mono_set (fun t _ ↦ Set.mem_univ t) |>.congr_fun ?_
        measurableSet_Ioo
      intro t ht
      have hnt : -t ∉ Ioo (0 : ℝ) (1 / 4 : ℝ) := fun h ↦ by linarith [ht.1, h.1]
      dsimp only [g_odd, g_pos]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnt), sub_zero]
    have h_ind : g_pos = (Ioo (0 : ℝ) (1 / 4 : ℝ)).indicator g_pos := funext fun t ↦ by
      by_cases ht : t ∈ Ioo (0 : ℝ) (1 / 4 : ℝ)
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht]
        dsimp only [g_pos]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h ht
    rw [h_ind]
    exact h_on.integrable_indicator measurableSet_Ioo
  have hg_not_heart : ¬ MemOrliczHeart A g_odd (volume.restrict Ω) := by
    intro hmem
    refine not_memOrliczHeart_expNFunc_expSeparationProfile
      (memOrliczHeart_iff.2 ⟨aestronglyMeasurable_expSeparationProfile, fun k hk ↦ ?_⟩)
    have hmF : Measurable fun s : ℝ ↦ ENNReal.ofReal (A (‖expSeparationProfile s‖ / k)) :=
      ENNReal.continuous_ofReal.measurable.comp (hA.continuous.measurable.comp
        ((continuous_abs.measurable.comp (by
          simpa only [expSeparationProfile_def] using
            Real.measurable_log.const_mul (-(1 / 2 : ℝ)))).div_const k))
    have hsub : Ioo (0 : ℝ) (1 / 4 : ℝ) ⊆ (Ω : Set ℝ) := fun t ht ↦ by
      rw [SetLike.mem_coe]
      change t ∈ Metric.ball (0 : ℝ) 1
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
      linarith [ht.2]
    have hle : ∫⁻ t in Ioo (0 : ℝ) (1 / 4 : ℝ),
        ENNReal.ofReal (A (‖expSeparationProfile (4 * t)‖ / k)) ≤
        ∫⁻ t in (Ω : Set ℝ), ENNReal.ofReal (A (‖g_odd t‖ / k)) := by
      calc
        ∫⁻ t in Ioo (0 : ℝ) (1 / 4 : ℝ),
            ENNReal.ofReal (A (‖expSeparationProfile (4 * t)‖ / k))
            = ∫⁻ t in Ioo (0 : ℝ) (1 / 4 : ℝ), ENNReal.ofReal (A (‖g_odd t‖ / k)) := by
              refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
              have hnt : -t ∉ Ioo (0 : ℝ) (1 / 4 : ℝ) := fun h ↦ by linarith [ht.1, h.1]
              dsimp only [g_odd, g_pos]
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht h),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hnt), sub_zero]
        _ ≤ ∫⁻ t in (Ω : Set ℝ), ENNReal.ofReal (A (‖g_odd t‖ / k)) :=
              lintegral_mono_set hsub
    have hlt := hle.trans_lt ((memOrliczHeart_iff.1 hmem).2 k hk)
    rw [h_scale4 hmF] at hlt
    have hc0 : ENNReal.ofReal (4 : ℝ)⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (by norm_num)).ne'
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hc0] at hlt
    exact lt_irrefl (∞ : ℝ≥0∞) hlt
  have hu_cont : Continuous u := hg_int.continuous_primitive (-1)
  have hu_supp : ∀ x ∉ Icc (-(1 / 4 : ℝ)) (1 / 4 : ℝ), u x = 0 := by
    intro x hx
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx_lo | hx_hi
    · dsimp only [u]
      refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
      rw [Set.mem_uIcc] at ht
      have ht_le : t ≤ -(1 / 4 : ℝ) := by
        rcases ht with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
      have ht1 : t ∉ Ioo (0 : ℝ) (1 / 4 : ℝ) := fun h ↦ by linarith [h.1]
      have ht2 : -t ∉ Ioo (0 : ℝ) (1 / 4 : ℝ) := fun h ↦ by linarith [h.2]
      dsimp only [g_odd, g_pos]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h ht2), sub_self]
    · have h1 : ∫ t in (-1 : ℝ)..(-(1 / 4 : ℝ)), g_odd t = 0 := by
        refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
        rw [Set.mem_uIcc] at ht
        have ht_le : t ≤ -(1 / 4 : ℝ) := by
          rcases ht with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
        have ht1 : t ∉ Ioo (0 : ℝ) (1 / 4 : ℝ) := fun h ↦ by linarith [h.1]
        have ht2 : -t ∉ Ioo (0 : ℝ) (1 / 4 : ℝ) := fun h ↦ by linarith [h.2]
        dsimp only [g_odd, g_pos]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h ht2), sub_self]
      have h2 : ∫ t in (-(1 / 4 : ℝ))..(1 / 4 : ℝ), g_odd t = 0 := by
        have h_neg_int : Integrable (fun t ↦ g_pos (-t)) volume :=
          (hmp_neg.integrable_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding).2 hg_pos_int
        have hsub : (∫ t in (-(1 / 4 : ℝ))..(1 / 4 : ℝ), g_odd t) =
            (∫ t in (-(1 / 4 : ℝ))..(1 / 4 : ℝ), g_pos t) -
            ∫ t in (-(1 / 4 : ℝ))..(1 / 4 : ℝ), g_pos (-t) :=
          intervalIntegral.integral_sub hg_pos_int.intervalIntegrable h_neg_int.intervalIntegrable
        rw [hsub, intervalIntegral.integral_comp_neg, neg_neg, sub_self]
      have h3 : ∫ t in (1 / 4 : ℝ)..x, g_odd t = 0 := by
        refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
        rw [Set.mem_uIcc] at ht
        have ht_ge : 1 / 4 ≤ t := by
          rcases ht with ⟨h1', _⟩ | ⟨h1', _⟩ <;> linarith
        have ht1 : t ∉ Ioo (0 : ℝ) (1 / 4 : ℝ) := fun h ↦ by linarith [h.2]
        have ht2 : -t ∉ Ioo (0 : ℝ) (1 / 4 : ℝ) := fun h ↦ by linarith [h.1]
        dsimp only [g_odd, g_pos]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h ht2), sub_self]
      dsimp only [u]
      have h_split1 := intervalIntegral.integral_add_adjacent_intervals
        (hg_int.intervalIntegrable (a := -1) (b := -(1 / 4)))
        (hg_int.intervalIntegrable (a := -(1 / 4)) (b := 1 / 4))
      have h_split2 := intervalIntegral.integral_add_adjacent_intervals
        (hg_int.intervalIntegrable (a := -1) (b := 1 / 4))
        (hg_int.intervalIntegrable (a := 1 / 4) (b := x))
      linarith
  have hu_out : u =ᵐ[volume.restrict (Ω : Set ℝ)ᶜ] 0 := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet.compl] with x hx
    refine hu_supp x fun hmem ↦ hx ?_
    change x ∈ Metric.ball (0 : ℝ) 1
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hu_cpt : HasCompactSupport u :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx ↦ by
      by_contra hnot; exact hx (hu_supp x hnot)
  obtain ⟨M_u, hM_u⟩ := hu_cont.bounded_above_of_compact_support hu_cpt
  have hu_heart : MemOrliczHeart A u volume :=
    memOrliczHeart_of_bdd_support hA hu_cont.aestronglyMeasurable measurableSet_Icc
      measure_Icc_lt_top.ne (le_trans (norm_nonneg _) (hM_u 0)) hM_u hu_supp
  have hu_heart_res : MemOrliczHeart A u (volume.restrict Ω) :=
    memOrliczHeart_of_bdd_support hA hu_cont.aestronglyMeasurable.restrict measurableSet_Icc
      (Measure.restrict_apply_le _ _ |>.trans_lt measure_Icc_lt_top).ne
      (le_trans (norm_nonneg _) (hM_u 0)) hM_u hu_supp
  have hg_weak : TauCeti.HasWeakFDerivOn volume (⊤ : Opens ℝ) u (fun x ↦ innerSL ℝ (g_odd x)) := by
    have hu_Iic : ∀ x : ℝ, u x = ∫ t in Set.Iic x, g_odd t := fun x ↦ by
      rcases le_or_gt x (-1) with hx | hx
      · have h0 : u x = 0 := by
          dsimp only [u]
          refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans
            intervalIntegral.integral_zero
          rw [Set.mem_uIcc] at ht
          have ht_le : t ≤ -1 := by rcases ht with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
          exact hg_supp_Ioo t (fun hm ↦ by linarith [ht_le, hm.1])
        have h0' : ∫ t in Set.Iic x, g_odd t = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
            hg_supp_Ioo t (fun hm ↦ by linarith [hm.1, show t ≤ x from ht])
        rw [h0, h0']
      · dsimp only [u]
        rw [intervalIntegral.integral_of_le hx.le, ← integral_indicator measurableSet_Ioc,
          ← integral_indicator measurableSet_Iic]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        by_cases htx : t ≤ x
        · by_cases ht1 : -1 < t
          · rw [Set.indicator_of_mem (Set.mem_Ioc.2 ⟨ht1, htx⟩),
              Set.indicator_of_mem (Set.mem_Iic.2 htx)]
          · have ht_not : t ∉ Ioo (-1 : ℝ) 1 := fun hm ↦ ht1 hm.1
            rw [Set.indicator_of_notMem (fun hm ↦ ht1 (Set.mem_Ioc.1 hm).1),
              Set.indicator_of_mem (Set.mem_Iic.2 htx), hg_supp_Ioo t ht_not]
        · rw [Set.indicator_of_notMem (fun hm ↦ htx (Set.mem_Ioc.1 hm).2),
            Set.indicator_of_notMem (fun hm ↦ htx (Set.mem_Iic.1 hm))]
    have h1 : TauCeti.HasWeakLineDerivOn volume (⊤ : Opens ℝ) u g_odd 1 := by
      rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
      refine ⟨inferInstance, hu_cont.locallyIntegrable.locallyIntegrableOn _,
        hg_int.locallyIntegrable.locallyIntegrableOn _, fun φ ↦ ?_⟩
      have hφ_cd : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
      have hφ'_cont : Continuous (deriv (φ : ℝ → ℝ)) := hφ_cd.continuous_deriv le_rfl
      have hfderiv_1 : ∀ x : ℝ, fderiv ℝ (φ : ℝ → ℝ) x 1 = deriv (φ : ℝ → ℝ) x := fun x ↦ by
        have hf := ((hφ_cd.differentiable one_ne_zero x).hasDerivAt).hasFDerivAt.fderiv
        rw [hf, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul]
      have hline_eq : ∀ x : ℝ, lineDeriv ℝ (φ : ℝ → ℝ) x 1 = deriv (φ : ℝ → ℝ) x := fun x ↦ by
        rw [(hφ_cd.differentiable one_ne_zero x).lineDeriv_eq_fderiv, hfderiv_1]
      have hφ'_cpt : HasCompactSupport (deriv (φ : ℝ → ℝ)) := by
        rw [show deriv (φ : ℝ → ℝ) = fun x ↦ fderiv ℝ (φ : ℝ → ℝ) x 1 from
          funext fun x ↦ (hfderiv_1 x).symm]
        exact (φ.hasCompactSupport.fderiv ℝ).comp_left (g := fun L : ℝ →L[ℝ] ℝ ↦ L 1) rfl
      have hφ'_int : Integrable (deriv (φ : ℝ → ℝ)) volume :=
        hφ'_cont.integrable_of_hasCompactSupport hφ'_cpt
      obtain ⟨R₀, hR₀⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ)
      let R₁ : ℝ := max R₀ 1 + 1
      have h_vanish : ∀ x : ℝ, R₁ ≤ x → (φ : ℝ → ℝ) x = 0 ∧ deriv (φ : ℝ → ℝ) x = 0 := by
        intro x hx
        have hnot : x ∉ tsupport (φ : ℝ → ℝ) := fun hm ↦ by
          have hb := hR₀ hm
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hb
          linarith [le_max_left R₀ 1]
        refine ⟨image_eq_zero_of_notMem_tsupport hnot, ?_⟩
        rw [← hfderiv_1 x, fderiv_of_notMem_tsupport (𝕜 := ℝ) hnot, zero_apply]
      have h_ftc : ∀ t : ℝ, ∫ x in Set.Ici t, deriv (φ : ℝ → ℝ) x = -(φ : ℝ → ℝ) t := fun t ↦ by
        let b : ℝ := max t R₁
        have h_set : ∫ x in Set.Ici t, deriv (φ : ℝ → ℝ) x =
            ∫ x in Ioc t b, deriv (φ : ℝ → ℝ) x := by
          rw [integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ioi,
            ← integral_indicator measurableSet_Ioc]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          by_cases hxt : t < x
          · by_cases hxb : x ≤ b
            · rw [Set.indicator_of_mem (Set.mem_Ioi.2 hxt),
                Set.indicator_of_mem (Set.mem_Ioc.2 ⟨hxt, hxb⟩)]
            · have hR1 : R₁ ≤ x := le_trans (le_max_right t R₁) (le_of_not_ge hxb)
              rw [Set.indicator_of_mem (Set.mem_Ioi.2 hxt),
                Set.indicator_of_notMem (fun hm ↦ hxb (Set.mem_Ioc.1 hm).2),
                (h_vanish x hR1).2]
          · rw [Set.indicator_of_notMem (fun hm ↦ hxt (Set.mem_Ioi.1 hm)),
              Set.indicator_of_notMem (fun hm ↦ hxt (Set.mem_Ioc.1 hm).1)]
        rw [h_set, ← intervalIntegral.integral_of_le (le_max_left t R₁),
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun x _ ↦ (hφ_cd.differentiable one_ne_zero x).hasDerivAt)
            (hφ'_int.intervalIntegrable (a := t) (b := b)),
          (h_vanish b (le_max_right t R₁)).1, zero_sub]
      let F : ℝ × ℝ → ℝ :=
        {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p ↦ deriv (φ : ℝ → ℝ) p.1 * g_odd p.2)
      have hF_int : Integrable F (volume.prod volume) :=
        (hφ'_int.mul_prod hg_int).indicator
          (isClosed_le continuous_snd continuous_fst).measurableSet
      have h_lhs : ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • u x = ∫ x, ∫ t, F (x, t) := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        have h_in : (∫ t, F (x, t)) = deriv (φ : ℝ → ℝ) x * ∫ t in Set.Iic x, g_odd t := by
          rw [← integral_indicator measurableSet_Iic, ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
          by_cases htx : t ≤ x
          · simp [F, htx]
          · simp [F, htx]
        dsimp only
        rw [h_in, ← hu_Iic x, hline_eq x, smul_eq_mul]
      have h_rhs : -∫ t, (φ : ℝ → ℝ) t • g_odd t = ∫ t, ∫ x, F (x, t) := by
        rw [← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        have h_in : (∫ x, F (x, t)) = (∫ x in Set.Ici t, deriv (φ : ℝ → ℝ) x) * g_odd t := by
          rw [← integral_indicator measurableSet_Ici, ← integral_mul_const]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          by_cases htx : t ≤ x
          · simp [F, htx]
          · simp [F, htx]
        dsimp only
        rw [h_in, h_ftc t, smul_eq_mul, neg_mul]
      rw [h_lhs, h_rhs, integral_integral_swap (f := fun x t ↦ F (x, t)) hF_int]
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    have hsm := h1.smul_direction v
    have heq_dir : (v • (1 : ℝ)) = v := by simp
    have heq_deriv : (v • g_odd) = fun x ↦ (innerSL ℝ (g_odd x)) v := funext fun x ↦ by
      simp [Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
    rwa [heq_dir, heq_deriv] at hsm
  have hu_sob : MemOrliczSobolev A volume ⊤ u := by
    rw [memOrliczSobolev_iff, Opens.coe_top, Measure.restrict_univ]
    exact ⟨hu_heart.memOrlicz hA, g_odd, hg_weak, hg_mem⟩
  have hu_sob_zero : MemOrliczSobolevZero A volume Ω u :=
    memOrliczSobolevZero_iff.2 ⟨hu_sob, hu_out⟩
  have hu_bar_lt : barLimitEnergy A volume Ω u < (∞ : ℝ≥0∞) := by
    rw [barLimitEnergy_of_mem hu_sob_zero]
    exact limitEnergy_lt_top_of_hasWeakFDerivOn_lintegral hA hg_weak hg_int_mod
  have hu_not_heart : ¬ MemOrliczSobolevZeroHeart A volume Ω u := by
    intro h0
    obtain ⟨g, hg', hg'_heart⟩ := (memOrliczSobolevHeart_iff.1 h0.memOrliczSobolevHeart).2
    have hae : (fun x ↦ innerSL ℝ (g_odd x)) =ᵐ[volume.restrict Ω] fun x ↦ innerSL ℝ (g x) :=
      (hg_weak.mono le_top).ae_eq (hg'.mono le_top)
    have hg_ae : g_odd =ᵐ[volume.restrict Ω] g := hae.mono fun x hx ↦ by
      have h1 := DFunLike.congr_fun hx (1 : ℝ)
      simpa [innerSL_apply_apply] using h1
    have hg'_res : MemOrliczHeart A g (volume.restrict Ω) := by
      have hg'_meas : AEStronglyMeasurable g volume := by
        simpa [Opens.coe_top, Measure.restrict_univ] using (memOrliczHeart_iff.1 hg'_heart).1
      refine memOrliczHeart_iff.2 ⟨hg'_meas.restrict, fun k hk ↦ ?_⟩
      have hlt := (memOrliczHeart_iff.1 hg'_heart).2 k hk
      rw [Opens.coe_top, Measure.restrict_univ] at hlt
      exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt hlt
    exact hg_not_heart (hg'_res.congr_ae hg_ae.symm)
  exact ⟨A, Ω, u, hA, hu_heart_res, hu_sob_zero, hu_bar_lt, hu_not_heart⟩

end Papers.arxiv_2502_07568
