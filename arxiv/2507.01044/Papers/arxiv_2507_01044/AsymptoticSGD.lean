module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Borkar, Parthe Pandit, "Asymptotic
   convexity of wide and shallow neural networks", arXiv:2507.01044 (v1),
   https://arxiv.org/abs/2507.01044. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2507_01044.InProbabilityMinimizers
public import Papers.arxiv_2507_01044.Notation
public import Papers.arxiv_2507_01044.SGDConvergence
public import Papers.arxiv_2507_01044.SquaredLoss

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Independence.InfinitePi

/-!
# Asymptotic Stochastic Gradient Descent and Convergence in Probability

Formalizes the end-to-end SGD convergence in probability of Section V (lines 292–324, including
equation `(5.1)` `\label{InProb}`) of Vivek S. Borkar and Parthe Pandit, *"Asymptotic convexity of
wide and shallow neural networks"* (`arXiv:2507.01044v1`), under standard Lean axioms, building on
`Papers.arxiv_2507_01044.InProbabilityMinimizers`:

1. **End-to-end SGD convergence in measure (equation `(5.1)`)**: convexity of population expected
   risk (`convexOn_expectedRisk`), wiring `asymptotic_sgd_expected_loss_and_grad_sq_tendsto` to
   `MeasureTheory.TendstoInMeasure` for expected risk
   (`asymptotic_sgd_tendstoInMeasure_infDist_argminOn_expectedRisk`), realizable random-input
   squared loss (`asymptotic_sgd_tendstoInMeasure_infDist_argminOn_randomInput_zero`), and
   per-sample squared-gradient convergence to zero
   (`asymptotic_sgd_tendsto_integral_per_sample_grad_sq_zero`).
2. **End-to-end non-vacuity witness**: genuine `p = 2, d = 2` stochastic witness
   `nonvacuity_section_5_sgd_witness` instantiating all four Section V SGD theorems.
-/

public section

namespace Papers.arxiv_2507_01044

open Filter Topology Set Finset MeasureTheory ProbabilityTheory Function
open scoped RealInnerProductSpace

variable {p d : ℕ}

/-! ### 1. End-to-End SGD Convergence in Measure (Equation `(5.1)`) -/

/-- Population expected risk `expectedRisk μ F X` inherits convexity on `D` when `u ↦ F u (X ω)`
is convex on `D` for each `ω`. -/
theorem convexOn_expectedRisk {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Set (EuclideanSpace ℝ (Fin p))}
    {F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hD : Convex ℝ D)
    (hF_conv : ∀ ω, ConvexOn ℝ D (fun u ↦ F u (X ω)))
    (hF_int : ∀ u, Integrable (fun ω ↦ F u (X ω)) μ) :
    ConvexOn ℝ D (expectedRisk μ F X) := by
  refine ⟨hD, fun u hu v hv a b ha hb hab ↦ ?_⟩
  simp only [expectedRisk_def, smul_eq_mul]
  have hint_rhs : Integrable (fun ω ↦ a * F u (X ω) + b * F v (X ω)) μ :=
    ((hF_int u).const_mul a).add ((hF_int v).const_mul b)
  refine (integral_mono (hF_int (a • u + b • v)) hint_rhs fun ω ↦ ?_).trans_eq ?_
  · simpa only [smul_eq_mul] using (hF_conv ω).2 hu hv ha hb hab
  · rw [integral_add ((hF_int u).const_mul a) ((hF_int v).const_mul b),
      integral_const_mul, integral_const_mul]

private lemma nonempty_of_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] : Nonempty Ω := by
  by_contra h
  have : IsEmpty Ω := not_nonempty_iff.mp h
  have hu : μ Set.univ = 1 := IsProbabilityMeasure.measure_univ
  rw [Set.univ_eq_empty_iff.mpr this, measure_empty] at hu
  exact zero_ne_one hu

private lemma integrable_comp_of_isCompact {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {D : Set E} {f : E → ℝ} {β : Ω → E} (hD : IsCompact D) (hf : Continuous f)
    (hβ_mem : ∀ ω, β ω ∈ D) (hβ_aem : AEMeasurable β μ) :
    Integrable (fun ω ↦ f (β ω)) μ := by
  obtain ⟨M, hM⟩ := (hD.image_of_continuousOn hf.continuousOn).isBounded.exists_norm_le
  exact Integrable.of_bound (hf.measurable.comp_aemeasurable hβ_aem).aestronglyMeasurable M
    (Eventually.of_forall fun ω ↦ hM (f (β ω)) (mem_image_of_mem f (hβ_mem ω)))

private lemma tendstoInMeasure_zero_of_nonneg_le_mul {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup E]
    {g : ℕ → Ω → ℝ} {Z : ℕ → Ω → E} {C : ℝ} (hC : 0 < C)
    (hg_nn : ∀ n ω, 0 ≤ g n ω) (hbound : ∀ n ω, g n ω ≤ C * ‖Z n ω‖)
    (hZ : TendstoInMeasure μ Z atTop (fun _ ↦ 0)) :
    TendstoInMeasure μ g atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hZ ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hZ (ε / C) (div_pos hε hC)) (fun _ ↦ measureReal_nonneg) fun n ↦ measureReal_mono ?_
  intro ω hω
  simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_of_nonneg (hg_nn n ω)] at hω ⊢
  exact (div_le_iff₀' hC).mpr (hω.trans (hbound n ω))

private lemma continuousOn_of_hasGradientAt_continuous
    {F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)}
    {K_X : Set (EuclideanSpace ℝ (Fin d))} (hKX : IsCompact K_X)
    (hgrad : ∀ u x, HasGradientAt (fun v ↦ F v x) (gradF u x) u)
    (hgrad_cont : Continuous (Function.uncurry gradF))
    {u₀ u : EuclideanSpace ℝ (Fin p)} (hF₀ : ContinuousOn (fun x ↦ F u₀ x) K_X) :
    ContinuousOn (fun x ↦ F u x) K_X := by
  let γ : ℝ → EuclideanSpace ℝ (Fin p) := fun t ↦ u₀ + t • (u - u₀)
  let G_map : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p) :=
    fun q ↦ gradF (γ q.1) q.2
  have hG_cont : Continuous G_map :=
    hgrad_cont.comp (((continuous_const.add (continuous_id.smul continuous_const)).comp
      continuous_fst).prodMk continuous_snd)
  have hG_unif : UniformContinuousOn G_map (Icc (0 : ℝ) 1 ×ˢ K_X) :=
    (isCompact_Icc.prod hKX).uniformContinuousOn_of_continuous hG_cont.continuousOn
  have hdiff_cont : ContinuousOn (fun x ↦ F u x - F u₀ x) K_X := by
    rw [Metric.continuousOn_iff]
    intro x₀ hx₀ ε hε
    let η : ℝ := ε / (‖u - u₀‖ + 1)
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hG_unif η hη
    refine ⟨δ, hδ, fun x hx hdist ↦ ?_⟩
    let ψ : ℝ → ℝ := fun t ↦ F (γ t) x - F (γ t) x₀
    have hψ_fderiv : ∀ t : ℝ, HasFDerivAt ψ
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
          (G_map (t, x) - G_map (t, x₀))).comp
          (ContinuousLinearMap.toSpanSingleton ℝ (u - u₀))) t := fun t ↦ by
      have hγ_fd : HasFDerivAt γ (ContinuousLinearMap.toSpanSingleton ℝ (u - u₀)) t :=
        (ContinuousLinearMap.toSpanSingleton ℝ (u - u₀)).hasFDerivAt.const_add u₀
      have hx_fd : HasFDerivAt (fun s : ℝ ↦ F (γ s) x)
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) (gradF (γ t) x)).comp
            (ContinuousLinearMap.toSpanSingleton ℝ (u - u₀))) t :=
        (hasGradientAt_iff_hasFDerivAt.mp (hgrad (γ t) x)).comp t hγ_fd
      have hx₀_fd : HasFDerivAt (fun s : ℝ ↦ F (γ s) x₀)
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) (gradF (γ t) x₀)).comp
            (ContinuousLinearMap.toSpanSingleton ℝ (u - u₀))) t :=
        (hasGradientAt_iff_hasFDerivAt.mp (hgrad (γ t) x₀)).comp t hγ_fd
      simpa only [G_map, map_sub, ContinuousLinearMap.sub_comp] using hx_fd.fun_sub hx₀_fd
    have hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ ψ t‖ ≤ η * ‖u - u₀‖ := fun t ht ↦ by
      rw [(hψ_fderiv t).fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun s ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        InnerProductSpace.toDual_apply_apply, real_inner_smul_right, Real.norm_eq_abs, abs_mul]
      have hq_dist : dist (t, x) (t, x₀) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hdist
      have hGv : ‖G_map (t, x) - G_map (t, x₀)‖ ≤ η :=
        (hδ_unif (t, x) ⟨ht, hx⟩ (t, x₀) ⟨ht, hx₀⟩ hq_dist).le
      rw [mul_comm |s|]
      exact mul_le_mul_of_nonneg_right
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hGv (norm_nonneg _)))
        (abs_nonneg s)
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun t _ ↦ (hψ_fderiv t).differentiableAt) hbound (convex_Icc (0 : ℝ) 1)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hψ_eq : ψ 1 - ψ 0 = (F u x - F u₀ x) - (F u x₀ - F u₀ x₀) := by
      simp only [ψ, γ, one_smul, add_sub_cancel, zero_smul, add_zero]; ring
    rw [hψ_eq, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 0), sub_zero, mul_one] at hmvt
    rw [Real.dist_eq]
    calc
      |(F u x - F u₀ x) - (F u x₀ - F u₀ x₀)| ≤ η * ‖u - u₀‖ := hmvt
      _ = ε * (‖u - u₀‖ / (‖u - u₀‖ + 1)) := by simp only [η]; ring
      _ < ε * 1 := mul_lt_mul_of_pos_left
            ((div_lt_one (by positivity : 0 < ‖u - u₀‖ + 1)).mpr (by linarith)) hε
      _ = ε := mul_one ε
  exact (hdiff_cont.add hF₀).congr fun x _ ↦ (sub_add_cancel (F u x) (F u₀ x)).symm

private lemma eq_zero_on_of_integral_sq_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K_X : Set (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX_supp : ∀ x ∈ K_X, ∀ U : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen U → x ∈ U → 0 < μ (X ⁻¹' U))
    (hg_cont : ContinuousOn g K_X) (hX_mem : ∀ ω, X ω ∈ K_X)
    (hint : Integrable (fun ω ↦ (g (X ω)) ^ 2) μ)
    (hzero : ∫ ω, (g (X ω)) ^ 2 ∂μ = 0) :
    ∀ x ∈ K_X, g x = 0 := by
  have hae : ∀ᵐ ω ∂μ, (g (X ω)) ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp hzero
  have hnull : μ {ω | (g (X ω)) ^ 2 ≠ 0} = 0 := ae_iff.mp hae
  intro x hx
  by_contra hgx
  have hpos : 0 < (g x) ^ 2 := sq_pos_of_ne_zero hgx
  obtain ⟨r, hr, hr_lt⟩ := Metric.continuousOn_iff.mp (hg_cont.pow 2) x hx ((g x) ^ 2 / 2)
    (half_pos hpos)
  have hsub : X ⁻¹' Metric.ball x r ⊆ {ω | (g (X ω)) ^ 2 ≠ 0} := fun ω hω h0 ↦ by
    have hlt := hr_lt (X ω) (hX_mem ω) (Metric.mem_ball.mp hω)
    rw [Real.dist_eq, Pi.pow_apply, Pi.pow_apply, abs_sub_lt_iff] at hlt
    linarith
  exact (hX_supp x hx (Metric.ball x r) Metric.isOpen_ball (Metric.mem_ball_self hr)).ne'
    (measure_mono_null hsub hnull)

private lemma exists_infDist_lt_of_expectedRisk_lt
    {D S₀ : Set (EuclideanSpace ℝ (Fin p))} {Fbar : EuclideanSpace ℝ (Fin p) → ℝ}
    (hD : IsCompact D) (hFbar_cont : ContinuousOn Fbar D)
    (hFbar_nn : ∀ u ∈ D, 0 ≤ Fbar u)
    (hzero_mem : ∀ u ∈ D, Fbar u = 0 → u ∈ S₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u ∈ D, Fbar u < δ → Metric.infDist u S₀ < ε := by
  let K : Set (EuclideanSpace ℝ (Fin p)) := {u ∈ D | ε ≤ Metric.infDist u S₀}
  have hK_compact : IsCompact K := hD.of_isClosed_subset
    (hD.isClosed.inter (isClosed_le continuous_const (Metric.continuous_infDist_pt S₀)))
    fun _ h ↦ h.1
  rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
  · refine ⟨1, zero_lt_one, fun u hu _ ↦ ?_⟩
    by_contra hge; push Not at hge
    have hmem : u ∈ K := ⟨hu, hge⟩; rw [hK_emp] at hmem; exact hmem
  · obtain ⟨u₀, hu₀K, hmin⟩ := hK_compact.exists_isMinOn hK_ne
      (hFbar_cont.mono fun _ h ↦ h.1)
    have hF₀_ne : Fbar u₀ ≠ 0 := fun hz ↦ by
      linarith [hu₀K.2, Metric.infDist_zero_of_mem (hzero_mem u₀ hu₀K.1 hz)]
    have hF₀_pos : 0 < Fbar u₀ := lt_of_le_of_ne (hFbar_nn u₀ hu₀K.1) (Ne.symm hF₀_ne)
    refine ⟨Fbar u₀, hF₀_pos, fun u hu hlt ↦ ?_⟩
    by_contra hge; push Not at hge
    exact hlt.not_ge (isMinOn_iff.mp hmin u ⟨hu, hge⟩)

private lemma tendstoInMeasure_gradient_expectedRisk_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : Set (EuclideanSpace ℝ (Fin p))}
    {F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {a : ℕ → ℝ}
    {β : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {L G : ℝ} (hL : 0 ≤ L) (hG : 0 ≤ G)
    (hD : IsCompact D) (hF_nn : ∀ u x, 0 ≤ F u x)
    (hgrad : ∀ u x, HasGradientAt (fun v ↦ F v x) (gradient (fun v ↦ F v x) u) u)
    (hLip : ∀ x u v, ‖gradient (fun w ↦ F w x) u - gradient (fun w ↦ F w x) v‖ ≤ L * ‖u - v‖)
    (hgrad_bdd : ∀ u x, ‖gradient (fun v ↦ F v x) u‖ ≤ G)
    (hgrad_cont : Continuous (Function.uncurry fun u x ↦ gradient (fun v ↦ F v x) u))
    (hIdent : ∀ n, IdentDistrib (X n) (X 0) μ μ) (ha : ProbabilityTheory.IsRobbinsMonroStepSize a)
    (hrec : ∀ n ω,
      β (n + 1) ω = sgdStep (a n) (β n ω) (gradient (fun u ↦ F u (X (n + 1) ω)) (β n ω)))
    (hind : ∀ n, IndepFun (β n) (X (n + 1)) μ)
    (hβ_mem : ∀ n ω, β n ω ∈ D) (hβ_aem : ∀ n, AEMeasurable (β n) μ)
    (hX_aem : ∀ n, AEMeasurable (X n) μ)
    (hF_int : ∀ u, Integrable (fun ω ↦ F u (X 0 ω)) μ) :
    (∀ u, HasGradientAt (expectedRisk μ F (X 0)) (gradient (expectedRisk μ F (X 0)) u) u) ∧
      Continuous (gradient (expectedRisk μ F (X 0))) ∧
      TendstoInMeasure μ (fun n ω ↦ gradient (expectedRisk μ F (X 0)) (β n ω)) atTop
        (fun _ ↦ 0) := by
  let Fbar := expectedRisk μ F (X 0)
  let gradF : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p) :=
    fun u x ↦ gradient (fun v ↦ F v x) u
  have hg_int : ∀ u, Integrable (fun ω ↦ gradF u (X 0 ω)) μ := fun u ↦
    Integrable.of_bound ((hgrad_cont.comp (continuous_const.prodMk continuous_id)).measurable
      |>.comp_aemeasurable (hX_aem 0)).aestronglyMeasurable G
      (Eventually.of_forall fun ω ↦ hgrad_bdd u (X 0 ω))
  have hFbar_grad : ∀ u, HasGradientAt Fbar (gradient Fbar u) u := fun u ↦ by
    have hg := hasGradientAt_expectedRisk hL hgrad hLip hF_int (hg_int u)
    rwa [hg.gradient]
  have hFbar_cont : Continuous Fbar :=
    continuous_iff_continuousAt.mpr fun u ↦ (hFbar_grad u).continuousAt
  have hFbar_Lip := gradient_expectedRisk_lipschitz hL hgrad hLip hF_int hg_int
  have hFbar_bdd := norm_gradient_expectedRisk_le hL hgrad hLip hF_int hg_int hgrad_bdd
  have hFbar_grad_cont : Continuous (gradient Fbar) :=
    (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact hFbar_Lip u v).continuous
  have hRisk_int : ∀ n, Integrable (fun ω ↦ Fbar (β n ω)) μ := fun n ↦
    integrable_comp_of_isCompact hD hFbar_cont (hβ_mem n) (hβ_aem n)
  obtain ⟨_, hL2⟩ := asymptotic_sgd_expected_loss_and_grad_sq_tendsto hL hG hF_nn hgrad hLip
    hgrad_bdd hgrad_cont hIdent ha hrec hind hβ_aem hX_aem hRisk_int hF_int
  have hgnorm_int : ∀ n, Integrable (fun ω ↦ ‖gradient Fbar (β n ω)‖ ^ 2) μ := fun n ↦
    Integrable.of_bound (((hFbar_grad_cont.norm).pow 2).measurable.comp_aemeasurable
      (hβ_aem n)).aestronglyMeasurable (G ^ 2) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hFbar_bdd (β n ω)) 2)
  exact ⟨hFbar_grad, hFbar_grad_cont,
    tendstoInMeasure_zero_of_tendsto_integral_norm_sq_zero hgnorm_int hL2⟩

/-- End-to-end SGD convergence in measure to the expected-risk minimizer set
`argminOn D (expectedRisk μ F (X 0))` under compact `D` and convex `L`-smooth loss `F`. -/
theorem asymptotic_sgd_tendstoInMeasure_infDist_argminOn_expectedRisk
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : Set (EuclideanSpace ℝ (Fin p))}
    {F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {a : ℕ → ℝ}
    {β : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {L G : ℝ} (hL : 0 ≤ L) (hG : 0 ≤ G)
    (hD : IsCompact D) (hF_nn : ∀ u x, 0 ≤ F u x)
    (hF_conv : ∀ x, ConvexOn ℝ D (fun u ↦ F u x))
    (hgrad : ∀ u x, HasGradientAt (fun v ↦ F v x) (gradient (fun v ↦ F v x) u) u)
    (hLip : ∀ x u v, ‖gradient (fun w ↦ F w x) u - gradient (fun w ↦ F w x) v‖ ≤ L * ‖u - v‖)
    (hgrad_bdd : ∀ u x, ‖gradient (fun v ↦ F v x) u‖ ≤ G)
    (hgrad_cont : Continuous (Function.uncurry fun u x ↦ gradient (fun v ↦ F v x) u))
    (hIdent : ∀ n, IdentDistrib (X n) (X 0) μ μ) (ha : ProbabilityTheory.IsRobbinsMonroStepSize a)
    (hrec : ∀ n ω,
      β (n + 1) ω = sgdStep (a n) (β n ω) (gradient (fun u ↦ F u (X (n + 1) ω)) (β n ω)))
    (hind : ∀ n, IndepFun (β n) (X (n + 1)) μ)
    (hβ_mem : ∀ n ω, β n ω ∈ D) (hβ_aem : ∀ n, AEMeasurable (β n) μ)
    (hX_aem : ∀ n, AEMeasurable (X n) μ)
    (hF_int : ∀ u, Integrable (fun ω ↦ F u (X 0 ω)) μ) :
    TendstoInMeasure μ
      (fun n ω ↦ Metric.infDist (β n ω) (argminOn D (expectedRisk μ F (X 0))))
      atTop (fun _ ↦ 0) := by
  obtain ⟨hFbar_grad, hFbar_grad_cont, hgrad_meas⟩ :=
    tendstoInMeasure_gradient_expectedRisk_zero hL hG hD hF_nn hgrad hLip hgrad_bdd hgrad_cont
      hIdent ha hrec hind hβ_mem hβ_aem hX_aem hF_int
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hFbar_conv : ConvexOn ℝ D (expectedRisk μ F (X 0)) :=
    convexOn_expectedRisk (hF_conv (X 0 ω₀)).1 (fun ω ↦ hF_conv (X 0 ω)) hF_int
  have hnonzero : ∀ u ∈ D, u ∉ argminOn D (expectedRisk μ F (X 0)) →
      ‖gradient (expectedRisk μ F (X 0)) u‖ ≠ 0 := fun u hu hnot ↦
    norm_gradient_ne_zero_of_not_mem_argminOn_convexOn hFbar_conv hu (hFbar_grad u) hnot
  exact tendstoInMeasure_infDist_argminOn_zero_of_tendstoInMeasure_grad hD
    hFbar_grad_cont.continuousOn hnonzero hβ_mem hβ_aem hgrad_meas

private lemma tendstoInMeasure_expectedRisk_zero_of_realizable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : Set (EuclideanSpace ℝ (Fin p))} {K_X : Set (EuclideanSpace ℝ (Fin d))}
    {fTilde : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {a : ℕ → ℝ}
    {β : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {L G : ℝ} (hL : 0 ≤ L) (hG : 0 ≤ G)
    (hD : IsCompact D) (hKX : IsCompact K_X)
    (hX0_supp : ∀ x ∈ K_X, ∀ U : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen U → x ∈ U → 0 < μ (X 0 ⁻¹' U))
    (hf_cont : ContinuousOn (Function.uncurry fTilde) (D ×ˢ K_X))
    (hf_nn : ∀ u ∈ D, ∀ x ∈ K_X, 0 ≤ fTilde u x)
    (hf_conv : ∀ x ∈ K_X, ConvexOn ℝ D (fun u ↦ fTilde u x))
    {βStar : EuclideanSpace ℝ (Fin p)} (hβStar_mem : βStar ∈ D)
    (hβStar_zero : ∀ x ∈ K_X, fTilde βStar x = 0)
    (hgrad : ∀ u x, HasGradientAt (squaredLoss (fun v ↦ fTilde v x))
      (gradient (squaredLoss (fun v ↦ fTilde v x)) u) u)
    (hLip : ∀ x u v, ‖gradient (squaredLoss (fun w ↦ fTilde w x)) u -
      gradient (squaredLoss (fun w ↦ fTilde w x)) v‖ ≤ L * ‖u - v‖)
    (hgrad_bdd : ∀ u x, ‖gradient (squaredLoss (fun v ↦ fTilde v x)) u‖ ≤ G)
    (hgrad_cont : Continuous
      (Function.uncurry fun u x ↦ gradient (squaredLoss (fun v ↦ fTilde v x)) u))
    (hIdent : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (ha : ProbabilityTheory.IsRobbinsMonroStepSize a)
    (hrec : ∀ n ω, β (n + 1) ω = sgdStep (a n) (β n ω)
      (gradient (squaredLoss (fun u ↦ fTilde u (X (n + 1) ω))) (β n ω)))
    (hind : ∀ n, IndepFun (β n) (X (n + 1)) μ)
    (hβ_mem : ∀ n ω, β n ω ∈ D) (hX_mem : ∀ n ω, X n ω ∈ K_X)
    (hβ_aem : ∀ n, AEMeasurable (β n) μ) (hX_aem : ∀ n, AEMeasurable (X n) μ) :
    Continuous (expectedRisk μ (fun u x ↦ squaredLoss (fun v ↦ fTilde v x) u) (X 0)) ∧
      (∀ u, 0 ≤ expectedRisk μ (fun u x ↦ squaredLoss (fun v ↦ fTilde v x) u) (X 0) u) ∧
      TendstoInMeasure μ (fun n ω ↦ expectedRisk μ
        (fun u x ↦ squaredLoss (fun v ↦ fTilde v x) u) (X 0) (β n ω)) atTop (fun _ ↦ 0) ∧
      (∀ u ∈ D, expectedRisk μ (fun u x ↦ squaredLoss (fun v ↦ fTilde v x) u) (X 0) u = 0 →
        ∀ x ∈ K_X, fTilde u x = 0) := by
  let F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun u x ↦ squaredLoss (fun v ↦ fTilde v x) u
  let Fbar := expectedRisk μ F (X 0)
  have hF_nn : ∀ u x, 0 ≤ F u x := fun u x ↦ squaredLoss_nonneg _ u
  have hf_x_cont : ∀ u ∈ D, ContinuousOn (fun x ↦ fTilde u x) K_X := fun u hu ↦
    hf_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨hu, hx⟩
  have hF_int : ∀ u, Integrable (fun ω ↦ F u (X 0 ω)) μ := fun u ↦ by
    have hF_star_cont : ContinuousOn (fun x ↦ F βStar x) K_X :=
      ((hf_x_cont βStar hβStar_mem).pow 2).congr fun x _ ↦ squaredLoss_apply _ βStar
    have hFu_cont : ContinuousOn (fun x ↦ F u x) K_X :=
      continuousOn_of_hasGradientAt_continuous hKX hgrad hgrad_cont hF_star_cont
    obtain ⟨M, hM⟩ := (hKX.image_of_continuousOn hFu_cont).isBounded.exists_norm_le
    exact Integrable.of_bound
      ((continuousOn_iff_continuous_domRestrict.mp hFu_cont).measurable.comp_aemeasurable
        ((hX_aem 0).subtype_mk (hfs := hX_mem 0))).aestronglyMeasurable M
      (Eventually.of_forall fun ω ↦ hM (F u (X 0 ω)) (mem_image_of_mem _ (hX_mem 0 ω)))
  obtain ⟨hFbar_grad, _, hgrad_meas⟩ :=
    tendstoInMeasure_gradient_expectedRisk_zero hL hG hD hF_nn hgrad hLip hgrad_bdd hgrad_cont
      hIdent ha hrec hind hβ_mem hβ_aem hX_aem hF_int
  have hFbar_cont : Continuous Fbar :=
    continuous_iff_continuousAt.mpr fun u ↦ (hFbar_grad u).continuousAt
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hFbar_conv : ConvexOn ℝ D Fbar := convexOn_expectedRisk
    (hf_conv (X 0 ω₀) (hX_mem 0 ω₀)).1
    (fun ω ↦ convexOn_squaredLoss_of_nonneg (hf_conv (X 0 ω) (hX_mem 0 ω))
      (fun u hu ↦ hf_nn u hu (X 0 ω) (hX_mem 0 ω))) hF_int
  have hFbar_star : Fbar βStar = 0 := by
    simp only [Fbar, expectedRisk_def, F, squaredLoss_apply]
    have h0 : (fun ω ↦ fTilde βStar (X 0 ω) ^ 2) = fun _ ↦ 0 := by
      ext ω; simp [hβStar_zero (X 0 ω) (hX_mem 0 ω)]
    rw [h0, integral_zero]
  have hFbar_nn_pt : ∀ u, 0 ≤ Fbar u := fun u ↦ by
    dsimp only [Fbar]; rw [expectedRisk_def]; exact integral_nonneg fun ω' ↦ squaredLoss_nonneg _ _
  have hFbar_le : ∀ n ω,
      Fbar (β n ω) ≤ (Metric.diam D + 1) * ‖gradient Fbar (β n ω)‖ := fun n ω ↦ by
    have hsupp := inner_gradient_le_sub_of_convexOn hFbar_conv (hβ_mem n ω)
      (hFbar_grad (β n ω)) βStar hβStar_mem
    have h1 : Fbar (β n ω) ≤ ⟪gradient Fbar (β n ω), β n ω - βStar⟫ := by
      rw [hFbar_star, zero_sub, ← neg_sub (β n ω) βStar, inner_neg_right] at hsupp; linarith
    have h2 : ⟪gradient Fbar (β n ω), β n ω - βStar⟫ ≤ ‖gradient Fbar (β n ω)‖ * Metric.diam D :=
      (real_inner_le_norm _ _).trans <| mul_le_mul_of_nonneg_left
        (by simpa only [dist_eq_norm] using
          Metric.dist_le_diam_of_mem hD.isBounded (hβ_mem n ω) hβStar_mem) (norm_nonneg _)
    nlinarith [norm_nonneg (gradient Fbar (β n ω))]
  have hFbar_meas : TendstoInMeasure μ (fun n ω ↦ Fbar (β n ω)) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_zero_of_nonneg_le_mul (by linarith [Metric.diam_nonneg (s := D)])
      (fun n ω ↦ hFbar_nn_pt (β n ω)) hFbar_le hgrad_meas
  have hzero_mem : ∀ u ∈ D, Fbar u = 0 → ∀ x ∈ K_X, fTilde u x = 0 := fun u hu hFu ↦ by
    simp only [Fbar, expectedRisk_def, F, squaredLoss_apply] at hFu
    exact eq_zero_on_of_integral_sq_eq_zero hX0_supp (hf_x_cont u hu) (hX_mem 0)
      (by simpa only [F, squaredLoss_apply] using hF_int u) hFu
  exact ⟨hFbar_cont, hFbar_nn_pt, hFbar_meas, hzero_mem⟩

/-- End-to-end realizable Section V equation `(5.1)` convergence in measure for
the squared loss `F u x = squaredLoss (fun v ↦ fTilde v x) u` on compact convex `D` and compact
full-support input domain `K_X`, without assuming unique minimizers or stochastic gradient
convergence in measure. -/
theorem asymptotic_sgd_tendstoInMeasure_infDist_argminOn_randomInput_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : Set (EuclideanSpace ℝ (Fin p))} {K_X : Set (EuclideanSpace ℝ (Fin d))}
    {fTilde : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {a : ℕ → ℝ}
    {β : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {L G : ℝ} (hL : 0 ≤ L) (hG : 0 ≤ G)
    (hD : IsCompact D) (hKX : IsCompact K_X)
    (hX0_supp : ∀ x ∈ K_X, ∀ U : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen U → x ∈ U → 0 < μ (X 0 ⁻¹' U))
    (hf_cont : ContinuousOn (Function.uncurry fTilde) (D ×ˢ K_X))
    (hf_nn : ∀ u ∈ D, ∀ x ∈ K_X, 0 ≤ fTilde u x)
    (hf_conv : ∀ x ∈ K_X, ConvexOn ℝ D (fun u ↦ fTilde u x))
    {βStar : EuclideanSpace ℝ (Fin p)} (hβStar_mem : βStar ∈ D)
    (hβStar_zero : ∀ x ∈ K_X, fTilde βStar x = 0)
    (hgrad : ∀ u x, HasGradientAt (squaredLoss (fun v ↦ fTilde v x))
      (gradient (squaredLoss (fun v ↦ fTilde v x)) u) u)
    (hLip : ∀ x u v,
      ‖gradient (squaredLoss (fun w ↦ fTilde w x)) u -
        gradient (squaredLoss (fun w ↦ fTilde w x)) v‖ ≤ L * ‖u - v‖)
    (hgrad_bdd : ∀ u x, ‖gradient (squaredLoss (fun v ↦ fTilde v x)) u‖ ≤ G)
    (hgrad_cont : Continuous
      (Function.uncurry fun u x ↦ gradient (squaredLoss (fun v ↦ fTilde v x)) u))
    (hIdent : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (ha : ProbabilityTheory.IsRobbinsMonroStepSize a)
    (hrec : ∀ n ω, β (n + 1) ω = sgdStep (a n) (β n ω)
      (gradient (squaredLoss (fun u ↦ fTilde u (X (n + 1) ω))) (β n ω)))
    (hind : ∀ n, IndepFun (β n) (X (n + 1)) μ)
    (hβ_mem : ∀ n ω, β n ω ∈ D) (hX_mem : ∀ n ω, X n ω ∈ K_X)
    (hβ_aem : ∀ n, AEMeasurable (β n) μ) (hX_aem : ∀ n, AEMeasurable (X n) μ) :
    TendstoInMeasure μ
      (fun n ω ↦ Metric.infDist (β n ω) (argminOn D (fun u ↦ fTilde u (X (n + 1) ω))))
      atTop (fun _ ↦ 0) := by
  obtain ⟨hFbar_cont, hFbar_nn_pt, hFbar_meas, hzero_mem⟩ :=
    tendstoInMeasure_expectedRisk_zero_of_realizable hL hG hD hKX hX0_supp hf_cont hf_nn hf_conv
      hβStar_mem hβStar_zero hgrad hLip hgrad_bdd hgrad_cont hIdent ha hrec hind hβ_mem hX_mem
      hβ_aem hX_aem
  let S₀ : Set (EuclideanSpace ℝ (Fin p)) := {u ∈ D | ∀ x ∈ K_X, fTilde u x = 0}
  have hS₀_ne : S₀.Nonempty := ⟨βStar, hβStar_mem, hβStar_zero⟩
  have hS₀_sub : ∀ x ∈ K_X, S₀ ⊆ argminOn D (fun v ↦ fTilde v x) := fun x hx w hw ↦
    mem_argminOn_iff.mpr ⟨hw.1, fun v hv ↦ (hw.2 x hx).symm ▸ hf_nn v hv x hx⟩
  rw [tendstoInMeasure_iff_measureReal_norm] at hFbar_meas ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδ_imp⟩ := exists_infDist_lt_of_expectedRisk_lt (S₀ := S₀) hD
    hFbar_cont.continuousOn (fun u _ ↦ hFbar_nn_pt u) (fun u hu h0 ↦ ⟨hu, hzero_mem u hu h0⟩) hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hFbar_meas δ hδ)
    (fun _ ↦ measureReal_nonneg) fun n ↦ measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_of_nonneg Metric.infDist_nonneg,
    Real.norm_of_nonneg (hFbar_nn_pt (β n ω))] at hω ⊢
  have hle_S₀ : Metric.infDist (β n ω) (argminOn D (fun u ↦ fTilde u (X (n + 1) ω))) ≤
      Metric.infDist (β n ω) S₀ :=
    Metric.infDist_le_infDist_of_subset (hS₀_sub (X (n + 1) ω) (hX_mem (n + 1) ω)) hS₀_ne
  by_contra hlt; push Not at hlt
  linarith [hδ_imp (β n ω) (hβ_mem n ω) hlt]

/-- Section V (line 311) per-sample squared-gradient convergence to zero for realizable
squared-loss SGD: both `E_{ω, ω'}[‖∇_β F(β_n(ω), X_0(ω'))‖²]` and `E[‖∇_β F(β_n, X_{n+1})‖²]`
converge to `0` as `n → ∞`. -/
theorem asymptotic_sgd_tendsto_integral_per_sample_grad_sq_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : Set (EuclideanSpace ℝ (Fin p))} {K_X : Set (EuclideanSpace ℝ (Fin d))}
    {fTilde : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {a : ℕ → ℝ}
    {β : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {L G : ℝ} (hL : 0 ≤ L) (hG : 0 ≤ G)
    (hD : IsCompact D) (hKX : IsCompact K_X)
    (hX0_supp : ∀ x ∈ K_X, ∀ U : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen U → x ∈ U → 0 < μ (X 0 ⁻¹' U))
    (hf_cont : ContinuousOn (Function.uncurry fTilde) (D ×ˢ K_X))
    (hf_nn : ∀ u ∈ D, ∀ x ∈ K_X, 0 ≤ fTilde u x)
    (hf_conv : ∀ x ∈ K_X, ConvexOn ℝ D (fun u ↦ fTilde u x))
    {βStar : EuclideanSpace ℝ (Fin p)} (hβStar_mem : βStar ∈ D)
    (hβStar_zero : ∀ x ∈ K_X, fTilde βStar x = 0)
    (hgrad : ∀ u x, HasGradientAt (squaredLoss (fun v ↦ fTilde v x))
      (gradient (squaredLoss (fun v ↦ fTilde v x)) u) u)
    (hLip : ∀ x u v, ‖gradient (squaredLoss (fun w ↦ fTilde w x)) u -
      gradient (squaredLoss (fun w ↦ fTilde w x)) v‖ ≤ L * ‖u - v‖)
    (hgrad_bdd : ∀ u x, ‖gradient (squaredLoss (fun v ↦ fTilde v x)) u‖ ≤ G)
    (hgrad_cont : Continuous
      (Function.uncurry fun u x ↦ gradient (squaredLoss (fun v ↦ fTilde v x)) u))
    (hIdent : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (ha : ProbabilityTheory.IsRobbinsMonroStepSize a)
    (hrec : ∀ n ω, β (n + 1) ω = sgdStep (a n) (β n ω)
      (gradient (squaredLoss (fun u ↦ fTilde u (X (n + 1) ω))) (β n ω)))
    (hind : ∀ n, IndepFun (β n) (X (n + 1)) μ)
    (hβ_mem : ∀ n ω, β n ω ∈ D) (hX_mem : ∀ n ω, X n ω ∈ K_X)
    (hβ_aem : ∀ n, AEMeasurable (β n) μ) (hX_aem : ∀ n, AEMeasurable (X n) μ) :
    Tendsto
        (fun n ↦ ∫ ω, ∫ ω',
          ‖gradient (squaredLoss (fun v ↦ fTilde v (X 0 ω'))) (β n ω)‖ ^ 2 ∂μ ∂μ)
        atTop (𝓝 0) ∧
      Tendsto
        (fun n ↦ ∫ ω,
          ‖gradient (squaredLoss (fun v ↦ fTilde v (X (n + 1) ω))) (β n ω)‖ ^ 2 ∂μ)
        atTop (𝓝 0) := by
  obtain ⟨hFbar_cont, hFbar_nn_pt, hFbar_meas, hzero_mem⟩ :=
    tendstoInMeasure_expectedRisk_zero_of_realizable hL hG hD hKX hX0_supp hf_cont hf_nn hf_conv
      hβStar_mem hβStar_zero hgrad hLip hgrad_bdd hgrad_cont hIdent ha hrec hind hβ_mem hX_mem
      hβ_aem hX_aem
  let Fbar := expectedRisk μ (fun u x ↦ squaredLoss (fun v ↦ fTilde v x) u) (X 0)
  let gradSq : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun u x ↦ ‖gradient (squaredLoss (fun v ↦ fTilde v x)) u‖ ^ 2
  have hgradSq_cont : Continuous (Function.uncurry gradSq) := (hgrad_cont.norm).pow 2
  have hgradSq_zero : ∀ u ∈ D, Fbar u = 0 → ∀ x ∈ K_X, gradSq u x = 0 := fun u hu hFu x hx ↦ by
    have hfx : fTilde u x = 0 := hzero_mem u hu hFu x hx
    have hmin : IsLocalMin (squaredLoss (fun v ↦ fTilde v x)) u :=
      Eventually.of_forall fun v ↦ by simp [squaredLoss_apply, hfx, sq_nonneg]
    have hfd := hmin.hasFDerivAt_eq_zero (hasGradientAt_iff_hasFDerivAt.mp (hgrad u x))
    have hg0 := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))).map_eq_zero_iff.mp hfd
    simp [gradSq, hg0]
  have hunif : ∀ ε > 0, ∃ δ > 0, ∀ u ∈ D, Fbar u < δ → ∀ x ∈ K_X, gradSq u x < ε := by
    intro ε hε
    let S : Set (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d)) :=
      {q ∈ D ×ˢ K_X | ε ≤ gradSq q.1 q.2}
    have hS_compact : IsCompact S := (hD.prod hKX).of_isClosed_subset
      ((hD.prod hKX).isClosed.inter (isClosed_le continuous_const hgradSq_cont)) fun _ h ↦ h.1
    rcases S.eq_empty_or_nonempty with hS_emp | hS_ne
    · refine ⟨1, zero_lt_one, fun u hu _ x hx ↦ ?_⟩
      by_contra hge; push Not at hge
      exact Set.eq_empty_iff_forall_notMem.mp hS_emp (u, x) ⟨⟨hu, hx⟩, hge⟩
    · obtain ⟨⟨u₀, x₀⟩, hq₀S, hmin⟩ := hS_compact.exists_isMinOn hS_ne
        (hFbar_cont.comp continuous_fst).continuousOn
      have hF₀_ne : Fbar u₀ ≠ 0 := fun hz ↦ by
        have := hgradSq_zero u₀ hq₀S.1.1 hz x₀ hq₀S.1.2; linarith [hq₀S.2]
      refine ⟨Fbar u₀, lt_of_le_of_ne (hFbar_nn_pt u₀) (Ne.symm hF₀_ne), fun u hu hlt x hx ↦ ?_⟩
      by_contra hge; push Not at hge
      exact hlt.not_ge (isMinOn_iff.mp hmin (u, x) ⟨⟨hu, hx⟩, hge⟩)
  have htendsto_of_bound : ∀ {h : ℕ → Ω → ℝ}, (∀ n, Integrable (h n) μ) →
      (∀ n ω, 0 ≤ h n ω) → (∀ n ω, h n ω ≤ G ^ 2) →
      (∀ ε > 0, ∃ δ > 0, ∀ n ω, Fbar (β n ω) < δ → h n ω ≤ ε) →
      Tendsto (fun n ↦ ∫ ω, h n ω ∂μ) atTop (𝓝 0) := by
    intro h hh_int hh_nn hh_bdd hh_unif
    rw [Metric.tendsto_atTop]; intro η hη
    obtain ⟨δ, hδ, hδ_imp⟩ := hh_unif (η / 2) (half_pos hη)
    have htail : Tendsto (fun n ↦ η / 2 + G ^ 2 * μ.real {ω | δ ≤ Fbar (β n ω)})
        atTop (𝓝 (η / 2)) := by
      have hmeas_zero : Tendsto (fun n ↦ μ.real {ω | δ ≤ Fbar (β n ω)}) atTop (𝓝 0) := by
        simpa only [sub_zero, Real.norm_of_nonneg (hFbar_nn_pt _)] using
          tendstoInMeasure_iff_measureReal_norm.mp hFbar_meas δ hδ
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hmeas_zero)
    rcases eventually_atTop.mp (htail.eventually (gt_mem_nhds (half_lt_self hη))) with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hae_meas : AEMeasurable (fun ω ↦ Fbar (β n ω)) μ :=
      hFbar_cont.measurable.comp_aemeasurable (hβ_aem n)
    let B_n : Set Ω := {ω | δ ≤ hae_meas.mk (fun ω ↦ Fbar (β n ω)) ω}
    have hB_meas : MeasurableSet B_n := measurableSet_le measurable_const hae_meas.measurable_mk
    have hle_ae : h n ≤ᵐ[μ] fun ω ↦ η / 2 + B_n.indicator (fun _ ↦ G ^ 2) ω := by
      filter_upwards [hae_meas.ae_eq_mk] with ω hω
      by_cases hmem : ω ∈ B_n
      · rw [Set.indicator_of_mem hmem]; linarith [hh_bdd n ω]
      · rw [Set.indicator_of_notMem hmem, add_zero]
        exact hδ_imp n ω (by simp only [B_n, Set.mem_ofPred_eq, not_le] at hmem; rwa [hω])
    have hset_eq : μ.real B_n = μ.real {ω | δ ≤ Fbar (β n ω)} := measureReal_congr <| by
      filter_upwards [hae_meas.ae_eq_mk] with ω hω; simp only [B_n, Set.mem_ofPred_eq, hω]
    have hint_upper : (∫ ω, η / 2 + B_n.indicator (fun _ ↦ G ^ 2) ω ∂μ) =
        η / 2 + G ^ 2 * μ.real {ω | δ ≤ Fbar (β n ω)} := by
      rw [integral_add (integrable_const _) ((integrable_const _).indicator hB_meas),
        integral_indicator hB_meas, integral_const, setIntegral_const, probReal_univ, one_smul,
        smul_eq_mul, mul_comm (μ.real B_n), hset_eq]
    have hint_le : ∫ ω, h n ω ∂μ ≤ η / 2 + G ^ 2 * μ.real {ω | δ ≤ Fbar (β n ω)} :=
      (integral_mono_ae (hh_int n) ((integrable_const _).add
        ((integrable_const _).indicator hB_meas)) hle_ae).trans_eq hint_upper
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (hh_nn n))]
    exact hint_le.trans_lt (hN n hn)
  have hint_ω' : ∀ n ω, Integrable (fun ω' ↦ gradSq (β n ω) (X 0 ω')) μ := fun n ω ↦
    Integrable.of_bound (((hgradSq_cont.comp (continuous_const.prodMk
      continuous_id)).measurable.comp_aemeasurable (hX_aem 0)).aestronglyMeasurable) (G ^ 2)
      (Eventually.of_forall fun ω' ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hgrad_bdd (β n ω) (X 0 ω')) 2)
  refine ⟨htendsto_of_bound (fun n ↦ ?_) (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun n ω ↦ (integral_mono (hint_ω' n ω) (integrable_const (G ^ 2)) fun ω' ↦
        pow_le_pow_left₀ (norm_nonneg _) (hgrad_bdd (β n ω) (X 0 ω')) 2).trans_eq
        (by simp [integral_const, probReal_univ])) (fun ε hε ↦ ?_),
    htendsto_of_bound (fun n ↦ ?_) (fun _ _ ↦ sq_nonneg _)
      (fun n ω ↦ pow_le_pow_left₀ (norm_nonneg _) (hgrad_bdd (β n ω) (X (n + 1) ω)) 2)
      (fun ε hε ↦ ?_)⟩
  · exact (Integrable.of_bound
      (hgradSq_cont.measurable.comp_aemeasurable
        (((hβ_aem n).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
          ((hX_aem 0).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
      ).aestronglyMeasurable
      (G ^ 2) (Eventually.of_forall fun q ↦ by
        dsimp only [Function.comp_def, Function.uncurry_apply_pair, gradSq]
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (hgrad_bdd (β n q.1) (X 0 q.2)) 2)).integral_prod_left
  · obtain ⟨δ, hδ, hδ_imp⟩ := hunif ε hε
    exact ⟨δ, hδ, fun n ω hlt ↦ (integral_mono (hint_ω' n ω) (integrable_const ε) fun ω' ↦
      (hδ_imp (β n ω) (hβ_mem n ω) hlt (X 0 ω') (hX_mem 0 ω')).le).trans_eq
      (by simp [integral_const, probReal_univ])⟩
  · exact Integrable.of_bound (hgradSq_cont.measurable.comp_aemeasurable
      ((hβ_aem n).prodMk (hX_aem (n + 1)))).aestronglyMeasurable (G ^ 2)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hgrad_bdd (β n ω) (X (n + 1) ω)) 2)
  · obtain ⟨δ, hδ, hδ_imp⟩ := hunif ε hε
    exact ⟨δ, hδ, fun n ω hlt ↦
      (hδ_imp (β n ω) (hβ_mem n ω) hlt (X (n + 1) ω) (hX_mem (n + 1) ω)).le⟩

/-! ### 2. End-to-End Non-Vacuity Witness -/

private lemma strictConvexOn_witness_radial :
    StrictConvexOn ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))
      (fun u ↦ ‖u‖ ^ 2 / (1 + ‖u‖ ^ 2)) := by
  refine ⟨convex_closedBall 0 (1 / 2), fun u hu v hv huv a b ha hb hab ↦ ?_⟩
  let w : EuclideanSpace ℝ (Fin 2) := v - u
  have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv.symm))
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ u + t • w
  let q : ℝ → ℝ := fun t ↦ ‖γ t‖ ^ 2
  let q' : ℝ → ℝ := fun t ↦ 2 * ⟪u, w⟫ + 2 * ‖w‖ ^ 2 * t
  let h : ℝ → ℝ := fun t ↦ q t / (1 + q t)
  let h' : ℝ → ℝ := fun t ↦ q' t / (1 + q t) ^ 2
  let h'' : ℝ → ℝ := fun t ↦ (2 * ‖w‖ ^ 2 * (1 + q t) - 2 * (q' t) ^ 2) / (1 + q t) ^ 3
  have h1q_pos : ∀ t : ℝ, 0 < 1 + q t := fun t ↦ by dsimp only [q]; positivity
  have hq_eq : ∀ t : ℝ, q t = ‖u‖ ^ 2 + 2 * ⟪u, w⟫ * t + ‖w‖ ^ 2 * t ^ 2 := fun t ↦ by
    simp only [q, γ, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]; ring
  have hq_deriv : ∀ t : ℝ, HasDerivAt q (q' t) t := fun t ↦ by
    have hd := (((hasDerivAt_const t (‖u‖ ^ 2)).fun_add
      ((hasDerivAt_id t).const_mul (2 * ⟪u, w⟫))).fun_add
      (((hasDerivAt_pow 2 t)).const_mul (‖w‖ ^ 2)))
    convert hd using 1
    · funext s; exact hq_eq s
    · dsimp only [q']; ring
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (h' t) t := fun t ↦ by
    convert (hq_deriv t).fun_div ((hq_deriv t).const_add 1) (h1q_pos t).ne' using 1
    dsimp only [h']; field_simp [(h1q_pos t).ne']; ring
  have hq'_deriv : ∀ t : ℝ, HasDerivAt q' (2 * ‖w‖ ^ 2) t := fun t ↦ by
    simpa [q'] using ((hasDerivAt_id t).const_mul (2 * ‖w‖ ^ 2)).const_add (2 * ⟪u, w⟫)
  have hh'_deriv : ∀ t : ℝ, HasDerivAt h' (h'' t) t := fun t ↦ by
    have hden : HasDerivAt (fun s ↦ (1 + q s) ^ 2) (2 * (1 + q t) * q' t) t := by
      convert ((hq_deriv t).const_add 1).fun_pow 2 using 1; ring
    convert (hq'_deriv t).fun_div hden (pow_ne_zero 2 (h1q_pos t).ne') using 1
    dsimp only [h', h'']; field_simp [(h1q_pos t).ne']
  have hh''_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < h'' t := fun t ht ↦ by
    have hγ_mem : γ t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
      rw [show γ t = (1 - t) • u + t • v by dsimp only [γ, w]; module]
      exact convex_closedBall 0 (1 / 2) hu hv (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hnorm_le : ‖γ t‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hγ_mem
    have hqt_le : q t ≤ 1 / 4 := by dsimp only [q]; nlinarith [norm_nonneg (γ t)]
    have hq't_eq : q' t = 2 * ⟪γ t, w⟫ := by
      simp only [q', γ, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
    have hq't_sq : (q' t) ^ 2 ≤ 4 * q t * ‖w‖ ^ 2 := by
      rw [hq't_eq]
      have hcs := abs_real_inner_le_norm (γ t) w
      have hsq : ⟪γ t, w⟫ ^ 2 ≤ (‖γ t‖ * ‖w‖) ^ 2 :=
        sq_le_sq' (by linarith [abs_le.mp hcs]) (abs_le.mp hcs).2
      dsimp only [q]; nlinarith
    exact div_pos (by nlinarith) (pow_pos (h1q_pos t) 3)
  have hh'_mono : StrictMonoOn h' (Set.Icc (0 : ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun t _ ↦ (hh'_deriv t).continuousAt.continuousWithinAt) fun t ht ↦ by
        rw [(hh'_deriv t).deriv]; exact hh''_pos t (interior_subset ht)
  have hh_strict : StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) h := by
    refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc 0 1)
      (fun t _ ↦ (hh_deriv t).continuousAt.continuousWithinAt) ?_
    rw [show deriv h = h' from funext fun t ↦ (hh_deriv t).deriv]
    exact hh'_mono.mono interior_subset
  have hlt := hh_strict.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    zero_ne_one ha hb hab
  have hγb : γ (a • 0 + b • 1) = a • u + b • v := by
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, γ, w]
    rw [show a = 1 - b by linarith]; module
  simpa only [h, q, hγb, show γ 0 = u by simp [γ], show γ 1 = v by simp [γ, w]] using hlt

private lemma hasGradientAt_witness_radial (u : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun v ↦ (‖v‖ ^ 2 / (1 + ‖v‖ ^ 2)) ^ 2)
      ((4 * ‖u‖ ^ 2 / (1 + ‖u‖ ^ 2) ^ 3) • u) u := by
  have hpos : 0 < 1 + ‖u‖ ^ 2 := by positivity
  have hd1 : HasDerivAt (fun r : ℝ ↦ r / (1 + r)) (1 / (1 + ‖u‖ ^ 2) ^ 2) (‖u‖ ^ 2) := by
    convert (hasDerivAt_id' (‖u‖ ^ 2)).fun_div ((hasDerivAt_id' (‖u‖ ^ 2)).const_add 1) hpos.ne'
      using 1
    field_simp [hpos.ne']; ring
  have hd2 : HasDerivAt (fun r : ℝ ↦ (r / (1 + r)) ^ 2) (2 * ‖u‖ ^ 2 / (1 + ‖u‖ ^ 2) ^ 3)
      (‖u‖ ^ 2) := by
    convert hd1.fun_pow 2 using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; field_simp [hpos.ne']
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfd := hd2.comp_hasFDerivAt u (hasStrictFDerivAt_norm_sq u).hasFDerivAt
  simpa only [Function.comp_def] using hfd.congr_fderiv (by
    ext v
    simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_eq_mul]
    ring)

private lemma witness_radialGrad_bound_and_lipschitz :
    (∀ u : EuclideanSpace ℝ (Fin 2), ‖(4 * ‖u‖ ^ 2 / (1 + ‖u‖ ^ 2) ^ 3) • u‖ ≤ 4) ∧
      (∀ u v : EuclideanSpace ℝ (Fin 2), ‖(4 * ‖u‖ ^ 2 / (1 + ‖u‖ ^ 2) ^ 3) • u -
        (4 * ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) ^ 3) • v‖ ≤ 20 * ‖u - v‖) := by
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun u ↦ (4 * ‖u‖ ^ 2 / (1 + ‖u‖ ^ 2) ^ 3) • u
  refine ⟨fun u ↦ ?_, fun u v ↦ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : ‖u‖ ≤ 1 + ‖u‖ ^ 2 := by cases le_total ‖u‖ 1 <;> nlinarith [norm_nonneg u]
    have hdiv : ‖u‖ ^ 3 / (1 + ‖u‖ ^ 2) ^ 3 ≤ 1 :=
      (div_le_one (by positivity : 0 < (1 + ‖u‖ ^ 2) ^ 3)).mpr
        (pow_le_pow_left₀ (norm_nonneg u) h1 3)
    calc 4 * ‖u‖ ^ 2 / (1 + ‖u‖ ^ 2) ^ 3 * ‖u‖ = 4 * (‖u‖ ^ 3 / (1 + ‖u‖ ^ 2) ^ 3) := by ring
      _ ≤ 4 := by linarith
  · have hderiv : ∀ x : EuclideanSpace ℝ (Fin 2), ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2), HasFDerivAt ψ D x ∧ ‖D‖ ≤ 20 := fun x ↦ by
      let r : ℝ := ‖x‖ ^ 2
      have hr0 : 0 ≤ r := sq_nonneg ‖x‖
      have h1r_pos : 0 < 1 + r := by positivity
      have hρ : HasDerivAt (fun t : ℝ ↦ 4 * t / (1 + t) ^ 3)
          (4 * (1 - 2 * r) / (1 + r) ^ 4) r := by
        have hden : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 3) (3 * (1 + r) ^ 2) r := by
          convert ((hasDerivAt_id' r).const_add 1).fun_pow 3 using 1
          simp only [Nat.cast_ofNat]; ring
        convert ((hasDerivAt_id' r).const_mul 4).fun_div hden (pow_ne_zero 3 h1r_pos.ne') using 1
        field_simp [h1r_pos.ne']; ring
      have hfd := (hρ.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt).smul
        (hasFDerivAt_id x)
      refine ⟨_, hfd, ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun h ↦ ?_⟩
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        smul_eq_mul, Function.comp_def, id_eq]
      have hterm1 : ‖((4 * (1 - 2 * r) / (1 + r) ^ 4) * (2 * ⟪x, h⟫)) • x‖ ≤ 16 * ‖h‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (pow_pos h1r_pos 4)]
        have h12 : |1 - 2 * r| ≤ 2 * (1 + r) := abs_le.mpr ⟨by linarith, by linarith⟩
        have hcs : |⟪x, h⟫| ≤ ‖x‖ * ‖h‖ := abs_real_inner_le_norm x h
        have hr1 : r ≤ 1 + r := by linarith
        have h1r2 : 1 ≤ (1 + r) ^ 2 := one_le_pow₀ (by linarith)
        have hnum : (4 * |1 - 2 * r| / (1 + r) ^ 4) * (2 * |⟪x, h⟫|) * ‖x‖ ≤ 16 * ‖h‖ := by
          rw [show (4 * |1 - 2 * r| / (1 + r) ^ 4) * (2 * |⟪x, h⟫|) * ‖x‖ =
            4 * |1 - 2 * r| * (2 * |⟪x, h⟫| * ‖x‖) / (1 + r) ^ 4 by ring,
            div_le_iff₀ (pow_pos h1r_pos 4)]
          have h1 : 4 * |1 - 2 * r| * (2 * |⟪x, h⟫| * ‖x‖) ≤
              4 * (2 * (1 + r)) * (2 * (‖x‖ * ‖h‖) * ‖x‖) := by gcongr
          have hxx : ‖x‖ * ‖x‖ = r := by dsimp only [r]; ring
          have h2 : 4 * (2 * (1 + r)) * (2 * (‖x‖ * ‖h‖) * ‖x‖) =
              16 * (1 + r) * r * ‖h‖ := by
            calc
              4 * (2 * (1 + r)) * (2 * (‖x‖ * ‖h‖) * ‖x‖)
                  = 16 * (1 + r) * (‖x‖ * ‖x‖) * ‖h‖ := by ring
              _ = 16 * (1 + r) * r * ‖h‖ := by rw [hxx]
          have h3 : 16 * (1 + r) * r * ‖h‖ ≤ 16 * (1 + r) * (1 + r) * ‖h‖ := by
            gcongr
          have h4 : 16 * (1 + r) * (1 + r) * ‖h‖ ≤
              16 * (1 + r) * (1 + r) * ‖h‖ * (1 + r) ^ 2 :=
            le_mul_of_one_le_right (by positivity) h1r2
          linarith [show 16 * (1 + r) * (1 + r) * ‖h‖ * (1 + r) ^ 2 =
            16 * ‖h‖ * (1 + r) ^ 4 by ring]
        exact hnum
      have hterm2 : ‖(4 * r / (1 + r) ^ 3) • h‖ ≤ 4 * ‖h‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have h1 : 1 ≤ (1 + r) ^ 2 := one_le_pow₀ (by linarith)
        have hr_le : 4 * r / (1 + r) ^ 3 ≤ 4 := by
          rw [div_le_iff₀ (pow_pos h1r_pos 3)]; nlinarith
        exact mul_le_mul_of_nonneg_right hr_le (norm_nonneg h)
      exact (norm_add_le _ _).trans (by
        have hsym : ‖(4 * r / (1 + r) ^ 3) • h‖ +
            ‖(4 * (1 - 2 * r) / (1 + r) ^ 4 * 2 • ⟪x, h⟫) • x‖ ≤ 20 * ‖h‖ := by
          simpa only [nsmul_eq_mul, Nat.cast_ofNat, mul_assoc] using
            (add_le_add hterm2 hterm1).trans_eq (by ring)
        exact hsym)
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ (Classical.choose_spec (hderiv x)).1.differentiableAt)
      (fun x _ ↦ by obtain ⟨D, hD_fd, hD_le⟩ := hderiv x; rwa [hD_fd.fderiv])
      convex_univ (Set.mem_univ u) (Set.mem_univ v)

/-- Genuine `p = 2, d = 2` stochastic non-vacuity witness on `Ω = ℕ → Bool` with i.i.d.
symmetric Bernoulli inputs `X_n ∈ {0, e₀}`, compact parameter ball `D = closedBall 0 (1 / 2)`,
strictly convex nonnegative minorants `fTilde u x = c(x) ‖u‖² / (1 + ‖u‖²)`, Robbins–Monro
step sizes `a n = 1 / (64 (n + 1))`, and direct instantiation of all four Section V SGD
theorems. -/
theorem nonvacuity_section_5_sgd_witness :
    let Ω : Type := ℕ → Bool
    let μ : Measure Ω := Measure.infinitePi
      (fun _ : ℕ ↦ ProbabilityTheory.bernoulliMeasure (true : Bool) false ⟨1 / 2, by norm_num⟩)
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let K_X : Set (EuclideanSpace ℝ (Fin 2)) := {x₀, x₁}
    let X : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun n ω ↦ if ω n then x₁ else x₀
    let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 (1 / 2)
    let c : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 + ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2)
    let fTilde : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun u x ↦ c x * (‖u‖ ^ 2 / (1 + ‖u‖ ^ 2))
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun u x ↦ squaredLoss (fun v ↦ fTilde v x) u
    let a : ℕ → ℝ := fun n ↦ 1 / (64 * ((n : ℝ) + 1))
    let β₀ : EuclideanSpace ℝ (Fin 2) := (1 / 4 : ℝ) • EuclideanSpace.single 0 1
    let β : ℕ → Ω → EuclideanSpace ℝ (Fin 2) :=
      Nat.rec (fun _ ↦ β₀)
        (fun n prev ω ↦ sgdStep (a n) (prev ω) (gradient (fun u ↦ F u (X (n + 1) ω)) (prev ω)))
    x₀ ≠ x₁ ∧ IsCompact K_X ∧ IsCompact D ∧ Convex ℝ D ∧ β₀ ∈ D ∧
      (∀ ω, β 0 ω ∉ argminOn D (expectedRisk μ F (X 0))) ∧
      (∀ x ∈ K_X, StrictConvexOn ℝ D (fun u ↦ fTilde u x)) ∧
      ProbabilityTheory.IsRobbinsMonroStepSize a ∧
      (∀ n ω, β n ω ∈ D) ∧ (∀ n ω, X n ω ∈ K_X) ∧
      (∀ n ω, β (n + 1) ω = sgdStep (a n) (β n ω)
        (gradient (fun u ↦ F u (X (n + 1) ω)) (β n ω))) ∧
      (∀ n, IndepFun (β n) (X (n + 1)) μ) ∧ (∀ n, IdentDistrib (X n) (X 0) μ μ) ∧
      ((∃ eInf ≥ 0, Tendsto (fun n ↦ ∫ ω, expectedRisk μ F (X 0) (β n ω) ∂μ) atTop (𝓝 eInf)) ∧
        Tendsto (fun n ↦ ∫ ω, ‖gradient (expectedRisk μ F (X 0)) (β n ω)‖ ^ 2 ∂μ)
          atTop (𝓝 0)) ∧
      TendstoInMeasure μ
        (fun n ω ↦ Metric.infDist (β n ω) (argminOn D (expectedRisk μ F (X 0))))
        atTop (fun _ ↦ 0) ∧
      TendstoInMeasure μ
        (fun n ω ↦ Metric.infDist (β n ω) (argminOn D (fun u ↦ fTilde u (X (n + 1) ω))))
        atTop (fun _ ↦ 0) ∧
      (Tendsto (fun n ↦ ∫ ω, ∫ ω',
          ‖gradient (squaredLoss (fun v ↦ fTilde v (X 0 ω'))) (β n ω)‖ ^ 2 ∂μ ∂μ)
          atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ∫ ω,
          ‖gradient (squaredLoss (fun v ↦ fTilde v (X (n + 1) ω))) (β n ω)‖ ^ 2 ∂μ)
          atTop (𝓝 0)) := by
  intro Ω μ x₀ x₁ K_X X D c fTilde F a β₀ β
  have hx₀₁ : x₀ ≠ x₁ := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h; simp [x₀, x₁] at h0
  have hKX : IsCompact K_X := isCompact_singleton.insert x₀
  have hD : IsCompact D := isCompact_closedBall 0 (1 / 2)
  have hD_conv : Convex ℝ D := convex_closedBall 0 (1 / 2)
  have hβ₀_norm : ‖β₀‖ = 1 / 4 := by
    simp only [β₀, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
      PiLp.norm_single, norm_one, mul_one]
  have hβ₀_mem : β₀ ∈ D := by
    simp only [D, Metric.mem_closedBall, dist_zero_right, hβ₀_norm]; norm_num
  have hc_bdd : ∀ x, 1 ≤ c x ∧ c x ≤ 2 := fun x ↦ by
    have hdiv_nn : 0 ≤ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) := by positivity
    have hdiv_le : ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) ≤ 1 :=
      (div_le_one (by positivity : 0 < 1 + ‖x‖ ^ 2)).mpr (by linarith)
    exact ⟨by dsimp only [c]; linarith, by dsimp only [c]; linarith⟩
  have hcsq : ∀ x, 0 ≤ (c x) ^ 2 ∧ (c x) ^ 2 ≤ 4 :=
    fun x ↦ ⟨sq_nonneg _, by nlinarith [(hc_bdd x).1, (hc_bdd x).2]⟩
  have hc_cont : Continuous c := continuous_const.add
    ((continuous_norm.pow 2).div (continuous_const.add (continuous_norm.pow 2)) fun _ ↦ by
      positivity)
  have hf_strict : ∀ x ∈ K_X, StrictConvexOn ℝ D (fun u ↦ fTilde u x) := fun x _ ↦
    ⟨hD_conv, fun u hu v hv huv a₁ a₂ ha₁ ha₂ hsum ↦ by
      have hc_pos : 0 < c x := by linarith [(hc_bdd x).1]
      simpa only [fTilde, smul_eq_mul, mul_add, ← mul_assoc, mul_left_comm (c x)] using
        mul_lt_mul_of_pos_left (strictConvexOn_witness_radial.2 hu hv huv ha₁ ha₂ hsum) hc_pos⟩
  have hf_conv_all : ∀ x, ConvexOn ℝ D (fun u ↦ fTilde u x) := fun x ↦
    ⟨hD_conv, fun u hu v hv a₁ a₂ ha₁ ha₂ hsum ↦ by
      have hc_pos : 0 ≤ c x := by linarith [(hc_bdd x).1]
      simpa only [fTilde, smul_eq_mul, mul_add, ← mul_assoc, mul_left_comm (c x)] using
        mul_le_mul_of_nonneg_left
          (strictConvexOn_witness_radial.convexOn.2 hu hv ha₁ ha₂ hsum) hc_pos⟩
  have hf_nn : ∀ u ∈ D, ∀ x ∈ K_X, 0 ≤ fTilde u x := fun u _ x _ ↦ by
    have hcx : 0 ≤ c x := by linarith [(hc_bdd x).1]
    dsimp only [fTilde]; positivity
  have hf_cont : ContinuousOn (Function.uncurry fTilde) (D ×ˢ K_X) :=
    ((hc_cont.comp continuous_snd).mul
      (((continuous_norm.pow 2).comp continuous_fst).div
        (continuous_const.add ((continuous_norm.pow 2).comp continuous_fst))
        fun q ↦ ne_of_gt (by positivity : 0 < 1 + ‖q.1‖ ^ 2))).continuousOn
  have hF_nn : ∀ u x, 0 ≤ F u x := fun u x ↦ squaredLoss_nonneg _ u
  have hF_conv : ∀ x, ConvexOn ℝ D (fun u ↦ F u x) := fun x ↦
    convexOn_squaredLoss_of_nonneg (hf_conv_all x) fun u _ ↦ by
      have hcx : 0 ≤ c x := by linarith [(hc_bdd x).1]
      dsimp only [fTilde]; positivity
  let gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) := fun u x ↦ ((c x) ^ 2 * (4 * ‖u‖ ^ 2 / (1 + ‖u‖ ^ 2) ^ 3)) • u
  have hgradF_eq : ∀ u x, HasGradientAt (fun v ↦ F v x) (gradF u x) u := fun u x ↦ by
    have hfun : (fun v ↦ F v x) = fun v ↦ (c x) ^ 2 * (‖v‖ ^ 2 / (1 + ‖v‖ ^ 2)) ^ 2 := by
      ext v; simp only [F, squaredLoss_apply, fTilde]; ring
    rw [hfun, hasGradientAt_iff_hasFDerivAt]
    convert (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_witness_radial u)).const_mul
      ((c x) ^ 2) using 1
    ext v
    simp only [gradF, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
      real_inner_smul_left]; ring
  have hgrad : ∀ u x, HasGradientAt (fun v ↦ F v x) (gradient (fun v ↦ F v x) u) u := fun u x ↦ by
    rw [(hgradF_eq u x).gradient]; exact hgradF_eq u x
  obtain ⟨hrad_bdd, hrad_lip⟩ := witness_radialGrad_bound_and_lipschitz
  have hLip : ∀ x u v,
      ‖gradient (fun w ↦ F w x) u - gradient (fun w ↦ F w x) v‖ ≤ 80 * ‖u - v‖ := fun x u v ↦ by
    rw [(hgradF_eq u x).gradient, (hgradF_eq v x).gradient,
      show gradF u x - gradF v x = (c x) ^ 2 • ((4 * ‖u‖ ^ 2 / (1 + ‖u‖ ^ 2) ^ 3) • u -
        (4 * ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) ^ 3) • v) by simp only [gradF, smul_sub, smul_smul],
      norm_smul, Real.norm_of_nonneg (hcsq x).1]
    exact (mul_le_mul (hcsq x).2 (hrad_lip u v) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have hgrad_bdd : ∀ u x, ‖gradient (fun v ↦ F v x) u‖ ≤ 16 := fun u x ↦ by
    rw [(hgradF_eq u x).gradient,
      show gradF u x = (c x) ^ 2 • ((4 * ‖u‖ ^ 2 / (1 + ‖u‖ ^ 2) ^ 3) • u) by
        simp only [gradF, smul_smul], norm_smul, Real.norm_of_nonneg (hcsq x).1]
    exact (mul_le_mul (hcsq x).2 (hrad_bdd u) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have hgrad_cont : Continuous (Function.uncurry fun u x ↦ gradient (fun v ↦ F v x) u) := by
    have heq : (Function.uncurry fun u x ↦ gradient (fun v ↦ F v x) u) =
        fun q ↦ gradF q.1 q.2 := by
      ext ⟨u, x⟩ i; exact congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) (hgradF_eq u x).gradient
    rw [heq]
    exact (((hc_cont.comp continuous_snd).pow 2).mul
      (((continuous_const.mul ((continuous_norm.pow 2).comp continuous_fst))).div
        ((continuous_const.add ((continuous_norm.pow 2).comp continuous_fst)).pow 3)
        fun q ↦ ne_of_gt (pow_pos (by positivity : 0 < 1 + ‖q.1‖ ^ 2) 3))).smul continuous_fst
  have ha : ProbabilityTheory.IsRobbinsMonroStepSize a := by
    convert ProbabilityTheory.isRobbinsMonroStepSize_one_div_succ.const_mul
      (by norm_num : (0 : ℝ) < 1 / 64) using 1
    ext n; dsimp only [a]; field_simp
  have hβ_mem : ∀ n ω, β n ω ∈ D := fun n ω ↦ by
    have hnorm : ∀ n ω, ‖β n ω‖ ≤ 1 / 4 := fun n ↦ by
      induction n with
      | zero => intro ω; change ‖β₀‖ ≤ 1 / 4; rw [hβ₀_norm]
      | succ n ih =>
          intro ω
          change ‖sgdStep (a n) (β n ω) (gradient (fun u ↦ F u (X (n + 1) ω)) (β n ω))‖ ≤ 1 / 4
          rw [sgdStep_def, (hgradF_eq (β n ω) (X (n + 1) ω)).gradient]
          dsimp only [gradF]
          rw [show β n ω - a n • (((c (X (n + 1) ω)) ^ 2 *
              (4 * ‖β n ω‖ ^ 2 / (1 + ‖β n ω‖ ^ 2) ^ 3)) • β n ω) = (1 - a n *
              ((c (X (n + 1) ω)) ^ 2 * (4 * ‖β n ω‖ ^ 2 / (1 + ‖β n ω‖ ^ 2) ^ 3))) • β n ω by
            rw [smul_smul, sub_smul, one_smul], norm_smul, Real.norm_eq_abs]
          have ha_le : a n ≤ 1 / 64 := by
            dsimp only [a]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
          have h1 : 1 ≤ (1 + ‖β n ω‖ ^ 2) ^ 2 := one_le_pow₀ (by linarith [sq_nonneg ‖β n ω‖])
          have hfrac : 4 * ‖β n ω‖ ^ 2 / (1 + ‖β n ω‖ ^ 2) ^ 3 ≤ 4 := by
            rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg ‖β n ω‖]
          have hsc : 0 ≤ (c (X (n + 1) ω)) ^ 2 * (4 * ‖β n ω‖ ^ 2 / (1 + ‖β n ω‖ ^ 2) ^ 3) ∧
              (c (X (n + 1) ω)) ^ 2 * (4 * ‖β n ω‖ ^ 2 / (1 + ‖β n ω‖ ^ 2) ^ 3) ≤ 16 :=
            ⟨by positivity, by nlinarith [(hcsq (X (n + 1) ω)).1, (hcsq (X (n + 1) ω)).2]⟩
          have hmul : |1 - a n * ((c (X (n + 1) ω)) ^ 2 *
              (4 * ‖β n ω‖ ^ 2 / (1 + ‖β n ω‖ ^ 2) ^ 3))| ≤ 1 :=
            abs_le.mpr ⟨by nlinarith [show 0 ≤ a n by dsimp only [a]; positivity],
              by nlinarith [show 0 ≤ a n by dsimp only [a]; positivity]⟩
          exact (mul_le_mul_of_nonneg_right hmul (norm_nonneg _)).trans (by simpa using ih ω)
    simp only [D, Metric.mem_closedBall, dist_zero_right]; exact (hnorm n ω).trans (by norm_num)
  have hX_mem : ∀ n ω, X n ω ∈ K_X := fun n ω ↦ by dsimp only [X, K_X]; cases ω n <;> simp
  have hX_meas : ∀ n, Measurable (X n) := fun n ↦
    (measurable_of_countable (fun b : Bool ↦ if b then x₁ else x₀)).comp (measurable_pi_apply n)
  have hX_aem : ∀ n, AEMeasurable (X n) μ := fun n ↦ (hX_meas n).aemeasurable
  have hIdent_coord : ∀ n, IdentDistrib (fun ω : Ω ↦ ω n) (fun ω : Ω ↦ ω 0) μ μ := fun n ↦
    ⟨(measurable_pi_apply n).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
      dsimp only [μ]; rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]⟩
  have hIdent : ∀ n, IdentDistrib (X n) (X 0) μ μ := fun n ↦
    (hIdent_coord n).comp (measurable_of_countable (fun b : Bool ↦ if b then x₁ else x₀))
  have hX0_supp : ∀ x ∈ K_X, ∀ U : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen U → x ∈ U → 0 < μ (X 0 ⁻¹' U) := fun x hx U _ hxU ↦ by
    have hb_pos : ∀ b : Bool, 0 < μ ((fun ω : Ω ↦ ω 0) ⁻¹' {b}) := fun b ↦ by
      rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton b),
        Measure.infinitePi_map_eval]
      cases b
      · rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem ⟨1 / 2, by norm_num⟩
          (measurableSet_singleton _) (by simp) (by simp)]
        exact ENNReal.coe_pos.mpr (by change (0 : ℝ) < (1 - (1 / 2 : ℝ)); norm_num)
      · rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem ⟨1 / 2, by norm_num⟩
          (measurableSet_singleton _) (by simp) (by simp)]
        exact ENNReal.coe_pos.mpr (NNReal.coe_lt_coe.mp (by norm_num : (0 : ℝ) < 1 / 2))
    rcases (by simpa [K_X] using hx : x = x₀ ∨ x = x₁) with rfl | rfl
    · exact (hb_pos false).trans_le (measure_mono fun ω hω ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω ⊢; simpa [X, hω] using hxU)
    · exact (hb_pos true).trans_le (measure_mono fun ω hω ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω ⊢; simpa [X, hω] using hxU)
  have hβ_fac : ∀ n : ℕ, ∃ Φ : (Finset.range (n + 1) → Bool) → EuclideanSpace ℝ (Fin 2),
      Measurable Φ ∧ ∀ ω, β n ω = Φ (fun i ↦ ω i.1) := fun n ↦ by
    induction n with
    | zero => exact ⟨fun _ ↦ β₀, measurable_const, fun _ ↦ rfl⟩
    | succ n ih =>
        rcases ih with ⟨Φ, hΦ_meas, hΦ_eq⟩
        let rest : (Finset.range (n + 2) → Bool) → (Finset.range (n + 1) → Bool) :=
          fun v i ↦ v ⟨i.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp i.2))⟩
        have hrest_meas : Measurable rest := Measurable.of_eval fun _ ↦ measurable_pi_apply _
        let xNext : (Finset.range (n + 2) → Bool) → EuclideanSpace ℝ (Fin 2) :=
          fun v ↦ if v ⟨n + 1, Finset.self_mem_range_succ (n + 1)⟩ then x₁ else x₀
        have hxNext_meas : Measurable xNext :=
          (measurable_of_countable (fun b : Bool ↦ if b then x₁ else x₀)).comp
            (measurable_pi_apply _)
        have hgradF_meas : Measurable (Function.uncurry gradF) := by
          have heq : Function.uncurry gradF =
              Function.uncurry (fun u x ↦ gradient (fun v ↦ F v x) u) := by
            ext ⟨u, x⟩ i
            exact congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) (hgradF_eq u x).gradient.symm
          rw [heq]; exact hgrad_cont.measurable
        refine ⟨fun v ↦ sgdStep (a n) (Φ (rest v)) (gradF (Φ (rest v)) (xNext v)), ?_, fun ω ↦ by
          change sgdStep (a n) (β n ω) (gradient (fun u ↦ F u (X (n + 1) ω)) (β n ω)) = _
          rw [(hgradF_eq (β n ω) (X (n + 1) ω)).gradient, hΦ_eq ω]⟩
        simp_rw [sgdStep_def]
        exact (hΦ_meas.comp hrest_meas).sub
          ((hgradF_meas.comp ((hΦ_meas.comp hrest_meas).prodMk hxNext_meas)).const_smul (a n))
  have hβ_aem : ∀ n, AEMeasurable (β n) μ := fun n ↦ by
    obtain ⟨Φ, hΦ_meas, hΦ_eq⟩ := hβ_fac n
    rw [show β n = fun ω ↦ Φ (fun i ↦ ω i.1) from funext hΦ_eq]
    exact (hΦ_meas.comp (Measurable.of_eval fun i ↦ measurable_pi_apply i.1)).aemeasurable
  have hind : ∀ n, IndepFun (β n) (X (n + 1)) μ := fun n ↦ by
    obtain ⟨Φ, hΦ_meas, hΦ_eq⟩ := hβ_fac n
    have hiIndep := ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦
      ProbabilityTheory.bernoulliMeasure (true : Bool) false ⟨1 / 2, by norm_num⟩)
      (fun _ ↦ measurable_id)
    have hfin := hiIndep.indepFun_finset (Finset.range (n + 1)) {n + 1} (by simp)
      (fun i ↦ measurable_pi_apply i)
    rw [show β n = fun ω ↦ Φ (fun i : Finset.range (n + 1) ↦ ω i.1) from funext hΦ_eq,
      show X (n + 1) = fun ω ↦ (fun v : ({n + 1} : Finset ℕ) → Bool ↦
        if v ⟨n + 1, by simp⟩ then x₁ else x₀) (fun j ↦ ω j.1) from rfl]
    exact hfin.comp hΦ_meas ((measurable_of_countable
      (fun b : Bool ↦ if b then x₁ else x₀)).comp (measurable_pi_apply _))
  have hF_int : ∀ u, Integrable (fun ω ↦ F u (X 0 ω)) μ := fun u ↦ by
    have hFu_cont : Continuous (fun x ↦ F u x) := by
      simp only [F, squaredLoss_apply, fTilde]
      fun_prop
    exact Integrable.of_bound (hFu_cont.measurable.comp (hX_meas 0)).aestronglyMeasurable
      4 (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hF_nn u (X 0 ω))]
        simp only [F, squaredLoss_apply, fTilde]
        have hfr : 0 ≤ ‖u‖ ^ 2 / (1 + ‖u‖ ^ 2) ∧ ‖u‖ ^ 2 / (1 + ‖u‖ ^ 2) ≤ 1 :=
          ⟨by positivity, (div_le_one (by positivity : 0 < 1 + ‖u‖ ^ 2)).mpr (by linarith)⟩
        have hmul : 0 ≤ c (X 0 ω) * (‖u‖ ^ 2 / (1 + ‖u‖ ^ 2)) ∧
            c (X 0 ω) * (‖u‖ ^ 2 / (1 + ‖u‖ ^ 2)) ≤ 2 :=
          ⟨by nlinarith [(hc_bdd (X 0 ω)).1], by nlinarith [(hc_bdd (X 0 ω)).2]⟩
        nlinarith)
  have hRisk_int : ∀ n, Integrable (fun ω ↦ expectedRisk μ F (X 0) (β n ω)) μ := fun n ↦ by
    have hFbar_grad : ∀ u, HasGradientAt (expectedRisk μ F (X 0))
        (gradient (expectedRisk μ F (X 0)) u) u := fun u ↦ by
      have hg := hasGradientAt_expectedRisk (by norm_num : (0 : ℝ) ≤ 80) hgrad hLip hF_int
        (Integrable.of_bound ((hgrad_cont.comp (continuous_const.prodMk continuous_id)).measurable
          |>.comp (hX_meas 0)).aestronglyMeasurable 16
          (Eventually.of_forall fun ω ↦ hgrad_bdd u (X 0 ω)))
      rwa [hg.gradient]
    exact integrable_comp_of_isCompact hD
      (continuous_iff_continuousAt.mpr fun u ↦ (hFbar_grad u).continuousAt) (hβ_mem n) (hβ_aem n)
  have hβ0_not_min : ∀ ω, β 0 ω ∉ argminOn D (expectedRisk μ F (X 0)) := fun ω hmem ↦ by
    have hle := (mem_argminOn_iff.mp hmem).2 0 (by simp [D, Metric.mem_closedBall])
    have hzero : expectedRisk μ F (X 0) 0 = 0 := by
      simp [expectedRisk_def, F, squaredLoss_apply, fTilde]
    have hge : (1 / 17 : ℝ) ^ 2 ≤ expectedRisk μ F (X 0) (β 0 ω) := by
      rw [expectedRisk_def]
      refine (integral_mono (integrable_const ((1 / 17 : ℝ) ^ 2)) (hF_int β₀) fun ω' ↦ ?_).trans'
        (by simp [integral_const, probReal_univ])
      simp only [F, squaredLoss_apply, fTilde]
      have hrat : 1 / 17 = ‖β₀‖ ^ 2 / (1 + ‖β₀‖ ^ 2) := by rw [hβ₀_norm]; norm_num
      rw [← hrat]; nlinarith [(hc_bdd (X 0 ω')).1]
    linarith
  have hrec' : ∀ n ω, β (n + 1) ω =
      sgdStep (a n) (β n ω) (gradient (fun u ↦ F u (X (n + 1) ω)) (β n ω)) := fun _ _ ↦ rfl
  have hL0 : (0 : ℝ) ≤ 80 := by norm_num
  have hG0 : (0 : ℝ) ≤ 16 := by norm_num
  have h0D : (0 : EuclideanSpace ℝ (Fin 2)) ∈ D := by simp [D, Metric.mem_closedBall]
  have hf0 : ∀ x ∈ K_X, fTilde 0 x = 0 := fun _ _ ↦ by simp [fTilde]
  exact ⟨hx₀₁, hKX, hD, hD_conv, hβ₀_mem, hβ0_not_min, hf_strict, ha, hβ_mem, hX_mem, hrec',
    hind, hIdent,
    asymptotic_sgd_expected_loss_and_grad_sq_tendsto hL0 hG0 hF_nn hgrad hLip hgrad_bdd hgrad_cont
      hIdent ha hrec' hind hβ_aem hX_aem hRisk_int hF_int,
    asymptotic_sgd_tendstoInMeasure_infDist_argminOn_expectedRisk hL0 hG0 hD hF_nn hF_conv hgrad
      hLip hgrad_bdd hgrad_cont hIdent ha hrec' hind hβ_mem hβ_aem hX_aem hF_int,
    asymptotic_sgd_tendstoInMeasure_infDist_argminOn_randomInput_zero hL0 hG0 hD hKX hX0_supp
      hf_cont hf_nn (fun x _ ↦ hf_conv_all x) h0D hf0 hgrad hLip hgrad_bdd hgrad_cont hIdent ha
      hrec' hind hβ_mem hX_mem hβ_aem hX_aem,
    asymptotic_sgd_tendsto_integral_per_sample_grad_sq_zero hL0 hG0 hD hKX hX0_supp hf_cont hf_nn
      (fun x _ ↦ hf_conv_all x) h0D hf0 hgrad hLip hgrad_bdd hgrad_cont hIdent ha hrec' hind
      hβ_mem hX_mem hβ_aem hX_aem⟩

end Papers.arxiv_2507_01044
