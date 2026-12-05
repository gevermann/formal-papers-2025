module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Random Operator-Valued Kernels
   and Moment Dilations", arXiv:2508.10321, https://arxiv.org/abs/2508.10321v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10321.GaussianSeries

import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt

/-!
# Gaussian Process Factorization and Trace-Class Necessity

This module formalizes the converse direction of Theorem 2 (`thm:rpd`) and Corollary 3 of
Section 2 of James Tian, *Random Operator-Valued Kernels and Moment Dilations*
(`arXiv:2508.10321v1`):

* `Papers.arxiv_2508_10321.isHilbertSchmidt_kerFun_iff_isTraceClass`: in the Pedrick RKHS
  Kolmogorov factorization `K(s, t) = V_s^* V_t`, the evaluation operator `V_s : H →L[ℂ] H'` is
  Hilbert–Schmidt if and only if `K(s, s)` is trace class (eq. (2.4)).
* `Papers.arxiv_2508_10321.exists_gaussianProcess_of_isPDKernel_isTraceClass` (**Theorem 2**,
  converse direction): if `K ∈ pd(X, H)` satisfies `IsTraceClass (K s s)` for all `s ∈ X`, then
  on `(ι → ℝ, ⨂_{i : ι} N(0, 1))` indexed by a Hilbert basis `{e_i}_{i ∈ ι}` of the Pedrick
  RKHS `H' = RKHS.OfKernel (Matrix.of K)`, the `L^2`-convergent series
  `W_s = ∑_i (V_s^* e_i) Z_i` defines an `H`-valued Gaussian process in `L^2(Ω, H)` with
  `k(ω, s, t) = |W_s(ω)⟩⟨W_t(ω)| ∈ rpd(Ω, X, H)` pathwise p.d. a.s. and `𝔼[k(·, s, t)] = K(s, t)`.
* `Papers.arxiv_2508_10321.operatorTrace_diag_eq_integral_norm_sq_of_meanKernel_rankOne` and
  `Papers.arxiv_2508_10321.isTraceClass_diag_of_meanKernel_rankOne` (**Corollary 3**, necessity):
  whenever `K(s, t) = 𝔼[|W_s⟩⟨W_t|]` for `{W_s}_{s ∈ X} ⊂ L^2(Ω, H)`, `K(s, s)` is trace class
  and `tr(K(s, s)) = 𝔼‖W_s‖^2`.
* `Papers.arxiv_2508_10321.exists_gaussianProcess_meanKernel_rankOne_iff_isTraceClass`
  (**Corollary 3**, full equivalence): `K ∈ pd(X, H)` is realized by an `H`-valued Gaussian
  process in `L^2` if and only if `K(s, s)` is trace class for all `s ∈ X`.
-/

public section

namespace Papers.arxiv_2508_10321

open ComplexConjugate ContinuousLinearMap Filter InnerProductSpace MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal InnerProductSpace NNReal Topology

section Theorem2ConverseAndCorollary3

universe u v

variable {X : Type u} {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma norm_rankOne_le (u v : H) : ‖rankOne ℂ u v‖ ≤ ‖u‖ * ‖v‖ := by
  refine opNorm_le_bound _ (by positivity) fun x ↦ ?_
  rw [rankOne_apply, norm_smul]
  calc ‖⟪v, x⟫_ℂ‖ * ‖u‖
    _ ≤ (‖v‖ * ‖x‖) * ‖u‖ :=
      mul_le_mul_of_nonneg_right (norm_inner_le_norm v x) (norm_nonneg u)
    _ = ‖u‖ * ‖v‖ * ‖x‖ := by ring

omit [CompleteSpace H] in
private lemma tendsto_rankOne {u₀ v₀ : H} {u v : ℕ → H}
    (hu : Tendsto u atTop (𝓝 u₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun n ↦ rankOne ℂ (u n) (v n)) atTop (𝓝 (rankOne ℂ u₀ v₀)) := by
  rw [Metric.tendsto_nhds] at hu hv ⊢
  intro ε hε
  let δ : ℝ := min 1 (ε / (‖u₀‖ + ‖v₀‖ + 2))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  filter_upwards [hu δ hδ, hv δ hδ] with n hun hvn
  rw [dist_eq_norm] at hun hvn ⊢
  have hv_le : ‖v n‖ ≤ ‖v₀‖ + 1 := by
    have := norm_sub_norm_le (v n) v₀
    have hv1 : ‖v n - v₀‖ ≤ 1 := hvn.le.trans (min_le_left _ _)
    linarith
  have hdiff : rankOne ℂ (u n) (v n) - rankOne ℂ u₀ v₀ =
      rankOne ℂ (u n - u₀) (v n) + rankOne ℂ u₀ (v n - v₀) := by
    ext x
    simp [rankOne_apply]
  rw [hdiff]
  calc ‖rankOne ℂ (u n - u₀) (v n) + rankOne ℂ u₀ (v n - v₀)‖
    _ ≤ ‖rankOne ℂ (u n - u₀) (v n)‖ + ‖rankOne ℂ u₀ (v n - v₀)‖ := norm_add_le _ _
    _ ≤ ‖u n - u₀‖ * ‖v n‖ + ‖u₀‖ * ‖v n - v₀‖ :=
      add_le_add (norm_rankOne_le _ _) (norm_rankOne_le _ _)
    _ ≤ ‖u n - u₀‖ * (‖v₀‖ + 1) + ‖u₀‖ * ‖v n - v₀‖ := by
      gcongr
    _ < δ * (‖v₀‖ + 1) + ‖u₀‖ * δ := by
      by_cases h0 : ‖u₀‖ = 0
      · have h1 : ‖u n - u₀‖ * (‖v₀‖ + 1) < δ * (‖v₀‖ + 1) :=
          mul_lt_mul_of_pos_right hun (by positivity)
        have h2 : ‖u₀‖ * ‖v n - v₀‖ = ‖u₀‖ * δ := by simp [h0]
        linarith
      · have hu0_pos : 0 < ‖u₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        exact add_lt_add (mul_lt_mul_of_pos_right hun (by positivity))
          (mul_lt_mul_of_pos_left hvn hu0_pos)
    _ = (‖u₀‖ + ‖v₀‖ + 1) * δ := by ring
    _ ≤ (‖u₀‖ + ‖v₀‖ + 1) * (ε / (‖u₀‖ + ‖v₀‖ + 2)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    _ < (‖u₀‖ + ‖v₀‖ + 2) * (ε / (‖u₀‖ + ‖v₀‖ + 2)) := by
      have hdiv_pos : 0 < ε / (‖u₀‖ + ‖v₀‖ + 2) := div_pos hε (by positivity)
      exact mul_lt_mul_of_pos_right (by linarith) hdiv_pos
    _ = ε := by field_simp

omit [CompleteSpace H] in
private lemma stronglyMeasurable_rankOne {Ω : Type*} [MeasurableSpace Ω]
    {f g : Ω → H} (hf : StronglyMeasurable f) (hg : StronglyMeasurable g) :
    StronglyMeasurable (fun ω : Ω ↦ rankOne ℂ (f ω) (g ω)) := by
  let s : ℕ → SimpleFunc Ω (H →L[ℂ] H) := fun n ↦
    (hf.approx n).bind fun x ↦ (hg.approx n).map fun y ↦ rankOne ℂ x y
  refine stronglyMeasurable_of_tendsto atTop (fun n ↦ (s n).stronglyMeasurable)
    (tendsto_pi_nhds.2 fun ω ↦ ?_)
  simpa [s, SimpleFunc.bind_apply, SimpleFunc.map_apply] using
    tendsto_rankOne (hf.tendsto_approx ω) (hg.tendsto_approx ω)

omit [CompleteSpace H] in
private lemma aestronglyMeasurable_rankOne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → H} (hf : AEStronglyMeasurable f P) (hg : AEStronglyMeasurable g P) :
    AEStronglyMeasurable (fun ω : Ω ↦ rankOne ℂ (f ω) (g ω)) P := by
  refine (stronglyMeasurable_rankOne hf.stronglyMeasurable_mk
    hg.stronglyMeasurable_mk).aestronglyMeasurable.congr ?_
  filter_upwards [hf.ae_eq_mk, hg.ae_eq_mk] with ω h1 h2
  rw [h1, h2]

omit [CompleteSpace H] in
private lemma integrable_rankOne_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → H} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω : Ω ↦ rankOne ℂ (f ω) (g ω)) P := by
  have hsq_f : Integrable (fun ω : Ω ↦ ‖f ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hsq_g : Integrable (fun ω : Ω ↦ ‖g ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  have haes : AEStronglyMeasurable (fun ω : Ω ↦ rankOne ℂ (f ω) (g ω)) P :=
    aestronglyMeasurable_rankOne hf.aestronglyMeasurable hg.aestronglyMeasurable
  have hdom : Integrable (fun ω : Ω ↦ (‖f ω‖ ^ 2 + ‖g ω‖ ^ 2) / 2) P :=
    (hsq_f.add hsq_g).div_const 2
  refine hdom.mono' haes (Filter.Eventually.of_forall fun ω ↦ ?_)
  have h1 : ‖rankOne ℂ (f ω) (g ω)‖ ≤ ‖f ω‖ * ‖g ω‖ := norm_rankOne_le _ _
  have h2 : 2 * ‖f ω‖ * ‖g ω‖ ≤ ‖f ω‖ ^ 2 + ‖g ω‖ ^ 2 := two_mul_le_add_sq ‖f ω‖ ‖g ω‖
  linarith

/-- In the Pedrick RKHS Kolmogorov factorization `K(s, t) = V_s^* V_t` with
`V_s = RKHS.kerFun (RKHS.OfKernel (Matrix.of K)) s`, the operator `V_s` is Hilbert–Schmidt
if and only if `K(s, s)` is trace class (eq. (2.4)). -/
theorem isHilbertSchmidt_kerFun_iff_isTraceClass {K : X → X → (H →L[ℂ] H)}
    (hK : IsPDKernel K) (s : X) :
    (let _ : Fact (Matrix.of K).PosSemidef := ⟨isPDKernel_iff_matrixPosSemidef.1 hK⟩
     (RKHS.kerFun (RKHS.OfKernel (Matrix.of K)) s).IsHilbertSchmidt) ↔
      IsTraceClass (K s s) := by
  let _ : Fact (Matrix.of K).PosSemidef := ⟨isPDKernel_iff_matrixPosSemidef.1 hK⟩
  let H' := RKHS.OfKernel (Matrix.of K)
  let V : X → (H →L[ℂ] H') := fun t ↦ RKHS.kerFun H' t
  have hVV : (V s).adjoint ∘L V s = K s s := by
    rw [← RKHS.kernel_apply, RKHS.OfKernel.kernel_ofKernel]
    rfl
  constructor
  · intro hV_hs
    rw [← hVV]
    exact ContinuousLinearMap.IsHilbertSchmidt.comp_mem_traceClass hV_hs.adjoint hV_hs
  · intro hTr
    obtain ⟨κ, ⟨b, _⟩⟩ := exists_hilbertBasis ℂ H
    have hsumm_diag : Summable fun j : κ ↦ ‖⟪b j, K s s (b j)⟫_ℂ‖ :=
      summable_norm_inner_apply_of_mem_traceClass hTr b
    have hnorm_eq (j : κ) : ‖V s (b j)‖ ^ 2 = ‖⟪b j, K s s (b j)⟫_ℂ‖ := by
      rw [← hVV, comp_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      simp
    have hsumm_sq : Summable fun j : κ ↦ ‖V s (b j)‖ ^ 2 := by
      simpa only [hnorm_eq] using hsumm_diag
    rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b,
      ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable]
    exact hsumm_sq

/-- **Theorem 2 (`thm:rpd`, converse direction)**: if `K ∈ pd(X, H)` satisfies
`IsTraceClass (K s s)` for every `s ∈ X`, then there exist a probability space `(Ω, P)` and an
`H`-valued Gaussian process `{W_s}_{s ∈ X}` in `L^2(Ω, H)` such that
`K(s, t) = 𝔼[|W_s(·)⟩⟨W_t(·)|]`, with `k(ω, s, t) := |W_s(ω)⟩⟨W_t(ω)| ∈ rpd(Ω, X, H)` and
`k` pathwise positive definite almost surely. -/
theorem exists_gaussianProcess_of_isPDKernel_isTraceClass
    [MeasurableSpace H] [BorelSpace H]
    {K : X → X → (H →L[ℂ] H)} (hK : IsPDKernel K)
    (hTr : ∀ s : X, IsTraceClass (K s s)) :
    ∃ (Ω : Type (max u v)) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (W : X → Ω → H),
      ProbabilityTheory.IsGaussianProcess W P ∧
      (∀ s : X, MemLp (W s) 2 P) ∧
      IsRandomPDKernel P (fun ω s t ↦ rankOne ℂ (W s ω) (W t ω)) ∧
      meanKernel P (fun ω s t ↦ rankOne ℂ (W s ω) (W t ω)) = K ∧
      ∀ᵐ ω ∂P, IsPDKernel (fun s t ↦ rankOne ℂ (W s ω) (W t ω)) := by
  let _ : Fact (Matrix.of K).PosSemidef := ⟨isPDKernel_iff_matrixPosSemidef.1 hK⟩
  let H' := RKHS.OfKernel (Matrix.of K)
  let V : X → (H →L[ℂ] H') := fun s ↦ RKHS.kerFun H' s
  have hVV (s t : X) : (V s).adjoint ∘L V t = K s t := by
    rw [← RKHS.kernel_apply, RKHS.OfKernel.kernel_ofKernel]
    rfl
  obtain ⟨ι, ⟨e, _⟩⟩ := exists_hilbertBasis ℂ H'
  let v : X → ι → H := fun s i ↦ (V s).adjoint (e i)
  have hv_summ (s : X) : Summable fun i : ι ↦ ‖v s i‖ ^ 2 :=
    ((isHilbertSchmidt_kerFun_iff_isTraceClass hK s).2 (hTr s)).adjoint.summable_norm_sq_apply e
  let W : X → (ι → ℝ) → H :=
    fun s ↦ (Lp.memLp (gaussianSeriesLp (hv_summ s))).aestronglyMeasurable.mk _
  have hW_sm (s : X) : StronglyMeasurable (W s) :=
    (Lp.memLp (gaussianSeriesLp (hv_summ s))).aestronglyMeasurable.stronglyMeasurable_mk
  have hW_meas (s : X) : Measurable (W s) := (hW_sm s).measurable
  have hW_ae (s : X) : W s =ᵐ[stdGaussianProduct ι] gaussianSeriesLp (hv_summ s) :=
    (Lp.memLp (gaussianSeriesLp (hv_summ s))).aestronglyMeasurable.ae_eq_mk.symm
  have hW_mem (s : X) : MemLp (W s) 2 (stdGaussianProduct ι) :=
    (Lp.memLp (gaussianSeriesLp (hv_summ s))).ae_eq (hW_ae s).symm
  have hW_gp : ProbabilityTheory.IsGaussianProcess W (stdGaussianProduct ι) :=
    isGaussianProcess_gaussianSeries v hv_summ W hW_meas hW_ae
  let k : (ι → ℝ) → X → X → (H →L[ℂ] H) := fun ω s t ↦ rankOne ℂ (W s ω) (W t ω)
  have hk_sm (s t : X) : StronglyMeasurable (fun ω : ι → ℝ ↦ k ω s t) :=
    stronglyMeasurable_rankOne (hW_sm s) (hW_sm t)
  have hk_int (s t : X) : Integrable (fun ω : ι → ℝ ↦ k ω s t) (stdGaussianProduct ι) :=
    integrable_rankOne_of_memLp (hW_mem s) (hW_mem t)
  have hk_ae_pd : ∀ᵐ ω ∂stdGaussianProduct ι, IsPDKernel (k ω) :=
    Filter.Eventually.of_forall fun ω ↦ isPDKernel_rankOne_fn (fun s ↦ W s ω)
  have hk_rpd : IsRandomPDKernel (stdGaussianProduct ι) k :=
    IsRandomPDKernel.of_ae_isPDKernel hk_sm hk_int hk_ae_pd
  have hmean : meanKernel (stdGaussianProduct ι) k = K := by
    ext s t b
    refine ext_inner_left ℂ fun a ↦ ?_
    let L : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ a).comp (ContinuousLinearMap.apply ℂ H b)
    have hL : ⟪a, meanKernel (stdGaussianProduct ι) k s t b⟫_ℂ =
        L (∫ ω : ι → ℝ, k ω s t ∂stdGaussianProduct ι) := rfl
    rw [hL, ← L.integral_comp_comm (hk_int s t)]
    have h1 :
        (∫ ω : ι → ℝ, L (k ω s t) ∂stdGaussianProduct ι) =
          ∫ ω : ι → ℝ,
            ⟪a, gaussianSeriesLp (hv_summ s) ω⟫_ℂ * ⟪gaussianSeriesLp (hv_summ t) ω, b⟫_ℂ
            ∂stdGaussianProduct ι := by
      refine integral_congr_ae ?_
      filter_upwards [hW_ae s, hW_ae t] with ω hs ht
      simp only [L, k, comp_apply, innerSL_apply_apply, ContinuousLinearMap.apply_apply,
        rankOne_apply, inner_smul_right, hs, ht]
      rw [mul_comm]
    rw [h1, integral_inner_gaussianSeriesLp (hv_summ s) (hv_summ t) a b]
    have hterm (i : ι) : ⟪a, v s i⟫_ℂ * ⟪v t i, b⟫_ℂ = ⟪V s a, e i⟫_ℂ * ⟪e i, V t b⟫_ℂ := by
      simp [v, adjoint_inner_right, adjoint_inner_left]
    simp_rw [hterm]
    rw [e.tsum_inner_mul_inner (V s a) (V t b), ← adjoint_inner_right,
      ← ContinuousLinearMap.comp_apply, hVV s t]
  exact ⟨ι → ℝ, inferInstance, stdGaussianProduct ι, inferInstance, W,
    hW_gp, hW_mem, hk_rpd, hmean, hk_ae_pd⟩

/-- **Corollary 3 (necessity direction)**: if a positive definite kernel `K ∈ pd(X, H)` is
realized as `K(s, t) = 𝔼[|W_s⟩⟨W_t|]` for some `H`-valued process `{W_s}_{s ∈ X}` in `L^2(Ω, H)`,
then `K(s, s)` is trace class for every `s ∈ X`. -/
theorem isTraceClass_diag_of_meanKernel_rankOne
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K : X → X → (H →L[ℂ] H)} (hK : IsPDKernel K)
    {W : X → Ω → H} (hW_mem : ∀ s : X, MemLp (W s) 2 P)
    (hcov : meanKernel P (fun ω s t ↦ rankOne ℂ (W s ω) (W t ω)) = K)
    (s : X) :
    IsTraceClass (K s s) := by
  let _ : Fact (Matrix.of K).PosSemidef := ⟨isPDKernel_iff_matrixPosSemidef.1 hK⟩
  let H' := RKHS.OfKernel (Matrix.of K)
  let V : X → (H →L[ℂ] H') := fun t ↦ RKHS.kerFun H' t
  have hVV : (V s).adjoint ∘L V s = K s s := by
    rw [← RKHS.kernel_apply, RKHS.OfKernel.kernel_ofKernel]
    rfl
  obtain ⟨κ, ⟨b, _⟩⟩ := exists_hilbertBasis ℂ H
  have hW_sq_int : Integrable (fun ω : Ω ↦ ‖W s ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (hW_mem s).aestronglyMeasurable).1 (hW_mem s)
  have hdiag (i : κ) :
      ‖V s (b i)‖ ^ 2 = ∫ ω : Ω, ‖⟪b i, W s ω⟫_ℂ‖ ^ 2 ∂P := by
    have hk_int : Integrable (fun ω : Ω ↦ rankOne ℂ (W s ω) (W s ω)) P :=
      integrable_rankOne_of_memLp (hW_mem s) (hW_mem s)
    let L : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ (b i)).comp (ContinuousLinearMap.apply ℂ H (b i))
    have h1 : ⟪b i, K s s (b i)⟫_ℂ = ∫ ω : Ω, ⟪b i, rankOne ℂ (W s ω) (W s ω) (b i)⟫_ℂ ∂P := by
      have hL : ⟪b i, meanKernel P (fun ω s t ↦ rankOne ℂ (W s ω) (W t ω)) s s (b i)⟫_ℂ =
          L (∫ ω : Ω, rankOne ℂ (W s ω) (W s ω) ∂P) := rfl
      rw [← hcov, hL, ← L.integral_comp_comm hk_int]
      rfl
    have h2 : ⟪b i, K s s (b i)⟫_ℂ = ((‖V s (b i)‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hVV, comp_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      simp
    have h3 :
        (fun ω : Ω ↦ ⟪b i, rankOne ℂ (W s ω) (W s ω) (b i)⟫_ℂ) =
          fun ω : Ω ↦ ((‖⟪b i, W s ω⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      ext ω
      simp only [rankOne_apply, inner_smul_right]
      rw [mul_comm, ← inner_conj_symm (W s ω) (b i), RCLike.mul_conj]
      simp
    rw [h2, h3] at h1
    have hre := congrArg Complex.re h1
    have hint_i : Integrable (fun ω : Ω ↦ ((‖⟪b i, W s ω⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) P := by
      rw [← h3]
      exact L.integrable_comp hk_int
    rw [Complex.ofReal_re, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_i] at hre
    exact hre
  have hfin_bound (F : Finset κ) :
      (∑ i ∈ F, ‖V s (b i)‖ ^ 2) ≤ ∫ ω : Ω, ‖W s ω‖ ^ 2 ∂P := by
    simp_rw [hdiag]
    have hint_i (i : κ) : Integrable (fun ω : Ω ↦ ‖⟪b i, W s ω⟫_ℂ‖ ^ 2) P := by
      have hsub : ∀ ω : Ω, ‖⟪b i, W s ω⟫_ℂ‖ ^ 2 ≤ ‖W s ω‖ ^ 2 := by
        intro ω
        have hle : ‖⟪b i, W s ω⟫_ℂ‖ ≤ ‖W s ω‖ := by
          simpa [b.orthonormal.1 i] using norm_inner_le_norm (b i) (W s ω)
        exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.2 hle
      have hsm : AEStronglyMeasurable (fun ω : Ω ↦ ⟪b i, W s ω⟫_ℂ) P :=
        (innerSL ℂ (b i)).continuous.comp_aestronglyMeasurable (hW_mem s).aestronglyMeasurable
      exact hW_sq_int.mono' (hsm.norm.pow 2)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact hsub ω)
    rw [← MeasureTheory.integral_finsetSum F fun i _ ↦ hint_i i]
    refine integral_mono (MeasureTheory.integrable_finsetSum F fun i _ ↦ hint_i i)
      hW_sq_int fun ω ↦ ?_
    have hbessel := b.orthonormal.sum_inner_products_le (W s ω) (s := F)
    simpa only [norm_inner_symm] using hbessel
  have hsumm_V : Summable fun i : κ ↦ ‖V s (b i)‖ ^ 2 :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin_bound
  have hV_hs : (V s).IsHilbertSchmidt := by
    rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b,
      ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable]
    exact hsumm_V
  rw [← hVV]
  exact ContinuousLinearMap.IsHilbertSchmidt.comp_mem_traceClass hV_hs.adjoint hV_hs

/-- **Corollary 3 (trace identity)**: when `K(s, t) = 𝔼[|W_s⟩⟨W_t|]` for `{W_s}_{s ∈ X}` in
`L^2(Ω, H)`, the operator trace of `K(s, s)` equals `𝔼‖W_s‖^2`:
`tr(K(s, s)) = ∑_i ⟨e_i, K(s, s) e_i⟩ = 𝔼[∑_i |⟨W_s, e_i⟩|^2] = 𝔼‖W_s‖^2`. -/
theorem operatorTrace_diag_eq_integral_norm_sq_of_meanKernel_rankOne
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K : X → X → (H →L[ℂ] H)} (hK : IsPDKernel K)
    {W : X → Ω → H} (hW_mem : ∀ s : X, MemLp (W s) 2 P)
    (hcov : meanKernel P (fun ω s t ↦ rankOne ℂ (W s ω) (W t ω)) = K)
    (s : X) :
    (K s s).operatorTrace = ((∫ ω : Ω, ‖W s ω‖ ^ 2 ∂P : ℝ) : ℂ) := by
  have hTr : IsTraceClass (K s s) := isTraceClass_diag_of_meanKernel_rankOne hK hW_mem hcov s
  obtain ⟨κ, ⟨b, _⟩⟩ := exists_hilbertBasis ℂ H
  rw [← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hTr b]
  have hW_sq_int : Integrable (fun ω : Ω ↦ ‖W s ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (hW_mem s).aestronglyMeasurable).1 (hW_mem s)
  have hk_int : Integrable (fun ω : Ω ↦ rankOne ℂ (W s ω) (W s ω)) P :=
    integrable_rankOne_of_memLp (hW_mem s) (hW_mem s)
  have hint_i (i : κ) : Integrable (fun ω : Ω ↦ ‖⟪W s ω, b i⟫_ℂ‖ ^ 2) P := by
    have hsub : ∀ ω : Ω, ‖⟪W s ω, b i⟫_ℂ‖ ^ 2 ≤ ‖W s ω‖ ^ 2 := by
      intro ω
      have hle : ‖⟪W s ω, b i⟫_ℂ‖ ≤ ‖W s ω‖ := by
        simpa [b.orthonormal.1 i] using norm_inner_le_norm (W s ω) (b i)
      exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.2 hle
    have hsm : AEStronglyMeasurable (fun ω : Ω ↦ ⟪W s ω, b i⟫_ℂ) P := by
      have h0 : AEStronglyMeasurable (fun ω : Ω ↦ ⟪b i, W s ω⟫_ℂ) P :=
        (innerSL ℂ (b i)).continuous.comp_aestronglyMeasurable (hW_mem s).aestronglyMeasurable
      refine (Complex.conjCLE.continuous.comp_aestronglyMeasurable h0).congr ?_
      exact Filter.Eventually.of_forall fun ω ↦ by simp [inner_conj_symm]
    exact hW_sq_int.mono' (hsm.norm.pow 2) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hsub ω)
  have hterm (i : κ) :
      ⟪b i, K s s (b i)⟫_ℂ = ((∫ ω : Ω, ‖⟪W s ω, b i⟫_ℂ‖ ^ 2 ∂P : ℝ) : ℂ) := by
    let L : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ (b i)).comp (ContinuousLinearMap.apply ℂ H (b i))
    have hL : ⟪b i, meanKernel P (fun ω s t ↦ rankOne ℂ (W s ω) (W t ω)) s s (b i)⟫_ℂ =
        L (∫ ω : Ω, rankOne ℂ (W s ω) (W s ω) ∂P) := rfl
    rw [← hcov, hL, ← L.integral_comp_comm hk_int, ← Complex.ofRealCLM_apply,
      ← Complex.ofRealCLM.integral_comp_comm (hint_i i)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [L, comp_apply, innerSL_apply_apply, ContinuousLinearMap.apply_apply,
      rankOne_apply, inner_smul_right, Complex.ofRealCLM_apply]
    rw [← inner_conj_symm (W s ω) (b i), RCLike.conj_mul]
    simp [norm_inner_symm]
  simp_rw [hterm]
  have hfin_bound (F : Finset κ) :
      (∑ i ∈ F, ∫ ω : Ω, ‖⟪W s ω, b i⟫_ℂ‖ ^ 2 ∂P) ≤ ∫ ω : Ω, ‖W s ω‖ ^ 2 ∂P := by
    rw [← MeasureTheory.integral_finsetSum F fun i _ ↦ hint_i i]
    refine integral_mono (MeasureTheory.integrable_finsetSum F fun i _ ↦ hint_i i)
      hW_sq_int fun ω ↦ ?_
    have hbessel := b.orthonormal.sum_inner_products_le (W s ω) (s := F)
    simpa only [norm_inner_symm] using hbessel
  have hsumm_int : Summable fun i : κ ↦ ∫ ω : Ω, ‖⟪W s ω, b i⟫_ℂ‖ ^ 2 ∂P :=
    summable_of_sum_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hfin_bound
  let W₀ : Ω → H := (hW_mem s).aestronglyMeasurable.mk (W s)
  have hW₀_ae : W s =ᵐ[P] W₀ := (hW_mem s).aestronglyMeasurable.ae_eq_mk
  obtain ⟨D, hD_count, hD_dense⟩ :=
    (hW_mem s).aestronglyMeasurable.stronglyMeasurable_mk.isSeparable_range
  let S : Set κ := ⋃ x ∈ D, Function.support (fun i : κ ↦ ⟪b i, x⟫_ℂ)
  have hsupp_count (x : H) : (Function.support (fun i : κ ↦ ⟪b i, x⟫_ℂ)).Countable := by
    refine ((b.hasSum_repr x).summable.countable_support).mono fun i hi ↦ ?_
    simp only [Function.mem_support, ne_eq, smul_eq_zero, b.repr_apply_apply, not_or] at hi ⊢
    exact ⟨hi, b.orthonormal.ne_zero i⟩
  have hS_count : Countable S := (hD_count.biUnion fun x _ ↦ hsupp_count x).to_subtype
  have hS_zero : ∀ i ∉ S, ∀ ω : Ω, ⟪W₀ ω, b i⟫_ℂ = 0 := by
    intro i hiS ω
    have hD_zero : ∀ x ∈ D, ⟪b i, x⟫_ℂ = 0 := by
      intro x hxD
      by_contra hne
      exact hiS (Set.mem_iUnion₂.2 ⟨x, hxD, hne⟩)
    have hcl : IsClosed {x : H | ⟪b i, x⟫_ℂ = 0} :=
      isClosed_eq ((innerSL ℂ (b i)).continuous) continuous_const
    have hrange_sub : Set.range W₀ ⊆ {x : H | ⟪b i, x⟫_ℂ = 0} :=
      (hcl.closure_subset_iff.2 hD_zero).trans' hD_dense
    have hbi0 : ⟪b i, W₀ ω⟫_ℂ = 0 := hrange_sub ⟨ω, rfl⟩
    rw [← inner_conj_symm, hbi0, map_zero]
  have htsum_int_eq :
      (∑' i : κ, ∫ ω : Ω, ‖⟪W s ω, b i⟫_ℂ‖ ^ 2 ∂P) =
        ∑' i : S, ∫ ω : Ω, ‖⟪W s ω, b i⟫_ℂ‖ ^ 2 ∂P := by
    refine (tsum_subtype_eq_of_support_subset (s := S)
      (f := fun i : κ ↦ ∫ ω : Ω, ‖⟪W s ω, b i⟫_ℂ‖ ^ 2 ∂P) fun i hi ↦ ?_).symm
    by_contra hiS
    apply hi
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hW₀_ae] with ω hω
    simp [hω, hS_zero i hiS ω]
  have htsum_comm :
      (∑' i : S, ∫ ω : Ω, ‖⟪W s ω, b i⟫_ℂ‖ ^ 2 ∂P) =
        ∫ ω : Ω, (∑' i : S, ‖⟪W s ω, b i⟫_ℂ‖ ^ 2) ∂P := by
    refine integral_tsum_of_summable_integral_norm (fun i : S ↦ hint_i i.1) ?_
    have heq : (fun i : S ↦ ∫ ω : Ω, ‖‖⟪W s ω, b i.1⟫_ℂ‖ ^ 2‖ ∂P) =
        fun i : S ↦ ∫ ω : Ω, ‖⟪W s ω, b i.1⟫_ℂ‖ ^ 2 ∂P := by
      ext i
      simp [Real.norm_of_nonneg (sq_nonneg _)]
    rw [heq]
    exact hsumm_int.comp_injective Subtype.val_injective
  have hparseval_ae :
      (fun ω : Ω ↦ ∑' i : S, ‖⟪W s ω, b i⟫_ℂ‖ ^ 2) =ᵐ[P]
        fun ω : Ω ↦ ‖W s ω‖ ^ 2 := by
    filter_upwards [hW₀_ae] with ω hω
    have hsub_eq :
        (∑' i : S, ‖⟪W s ω, b i⟫_ℂ‖ ^ 2) = ∑' i : κ, ‖⟪W s ω, b i⟫_ℂ‖ ^ 2 := by
      refine tsum_subtype_eq_of_support_subset (s := S)
        (f := fun i : κ ↦ ‖⟪W s ω, b i⟫_ℂ‖ ^ 2) fun i hi ↦ ?_
      by_contra hiS
      apply hi
      simp [hω, hS_zero i hiS ω]
    rw [hsub_eq]
    have hsum_inner := b.hasSum_inner_mul_inner (W s ω) (W s ω)
    have hsum_norm : HasSum (fun i : κ ↦ ‖⟪W s ω, b i⟫_ℂ‖ ^ 2) (‖W s ω‖ ^ 2) := by
      have hn := Complex.reCLM.hasSum hsum_inner
      have hterm_re (i : κ) :
          Complex.reCLM (⟪W s ω, b i⟫_ℂ * ⟪b i, W s ω⟫_ℂ) = ‖⟪W s ω, b i⟫_ℂ‖ ^ 2 := by
        simp only [Complex.reCLM_apply]
        rw [← inner_conj_symm (W s ω) (b i), RCLike.conj_mul]
        simp [norm_inner_symm, ← Complex.ofReal_pow]
      have hsum_re : Complex.reCLM ⟪W s ω, W s ω⟫_ℂ = ‖W s ω‖ ^ 2 := by
        simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
      simpa only [hterm_re, hsum_re] using hn
    exact hsum_norm.tsum_eq
  rw [← Complex.ofReal_tsum, htsum_int_eq, htsum_comm, integral_congr_ae hparseval_ae]

/-- **Corollary 3 (full equivalence)**: for `K ∈ pd(X, H)`, there exists an `H`-valued Gaussian
process `{W_s}_{s ∈ X}` in `L^2(Ω, H)` with covariance `K(s, t) = 𝔼[|W_s⟩⟨W_t|]` if and only if
`K(s, s)` is trace class for every `s ∈ X`. -/
theorem exists_gaussianProcess_meanKernel_rankOne_iff_isTraceClass
    [MeasurableSpace H] [BorelSpace H]
    {K : X → X → (H →L[ℂ] H)} (hK : IsPDKernel K) :
    (∃ (Ω : Type (max u v)) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (_ : IsProbabilityMeasure P) (W : X → Ω → H),
        ProbabilityTheory.IsGaussianProcess W P ∧
        (∀ s : X, MemLp (W s) 2 P) ∧
        meanKernel P (fun ω s t ↦ rankOne ℂ (W s ω) (W t ω)) = K) ↔
      ∀ s : X, IsTraceClass (K s s) := by
  constructor
  · rintro ⟨Ω, _, P, _, W, _, hW_mem, hcov⟩ s
    exact isTraceClass_diag_of_meanKernel_rankOne hK hW_mem hcov s
  · intro hTr
    obtain ⟨Ω, mΩ, P, hP, W, hgp, hmem, _, hmean, _⟩ :=
      exists_gaussianProcess_of_isPDKernel_isTraceClass hK hTr
    exact ⟨Ω, mΩ, P, hP, W, hgp, hmem, hmean⟩

end Theorem2ConverseAndCorollary3

end Papers.arxiv_2508_10321
