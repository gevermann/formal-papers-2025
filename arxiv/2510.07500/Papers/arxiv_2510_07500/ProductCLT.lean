module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuangyi Chen, Ashish Khisti, "Black-Box
   Detection of LLM-Generated Text Using Generalized Jensen-Shannon Divergence",
   arXiv:2510.07500 (v1), https://arxiv.org/abs/2510.07500. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07500.EdgeMartingaleCLT

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Product-Space Gaussian CLT, State-Frequency Concentration, and GJS Linearization

Formalization of the independent product-space Gaussian linear-combination CLT, state-frequency
concentration for primitive Markov chains, Lipschitz stability of `markovGJS` in the ratio
parameter `α`, empirical-transition-to-edge-sum linearization, and quadratic Taylor remainder
bounds on typical trajectories for `arXiv:2510.07500v1` under standard Lean axioms.

## Main declarations

* **Product-space CLT**: `tendsto_prob_const_dist_ge`, `hasLaw_const_mul_gaussianReal`,
  `tendstoInDistribution_add_mul_prod`.
* **Concentration & mixing**: `primitive_exists_maxTvDist_le_eighth`,
  `tendsto_prob_empStateFreq_dev_zero`.
* **GJS linearization & remainder bounds**: `markovGJS_abs_sub_alpha_le`,
  `sum_weighted_row_sub_eq_edge_sum`, `tendsto_sqrt_mul_log_div_zero`,
  `markovGJS_typical_quad_le`, `empStateFreq_row_sub_le`.

## Source correspondence

* `example_paper.tex`: Appendix D.3.3 (typical-set concentration,
  Taylor linearization, and independent product variance in `\label{thm:asymptotic-normality}`,
  L1898–2008).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal Matrix

namespace Papers.arxiv_2510_07500

/-! ### 1. Product Independence CLT, Concentration, and Taylor Linearization -/

section ProductCLTAndRemainder

/-- A deterministic sequence converging to `c₀` converges in probability to `c₀`. -/
theorem tendsto_prob_const_dist_ge {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    (P : Measure Ω) {c : ℕ → E} {c₀ : E} (hc : Tendsto c atTop (𝓝 c₀)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ P.real {_ω | ε ≤ dist (c m) c₀}) atTop (𝓝 0) :=
  (tendsto_const_nhds (x := (0 : ℝ))).congr' <|
    (hc.eventually (Metric.ball_mem_nhds c₀ hε)).mono fun m hm ↦ by
      dsimp only; symm
      rw [Set.eq_empty_of_forall_notMem (s := {_ω : Ω | ε ≤ dist (c m) c₀})
        fun _ hge ↦ not_le_of_gt hm hge, measureReal_empty]

/-- Scaling a centered real Gaussian random variable by `c` scales its variance by `c²`. -/
theorem hasLaw_const_mul_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {v : ℝ} (hv : 0 ≤ v) (hZ : HasLaw Z (gaussianReal 0 (NNReal.mk v hv)) P)
    (c : ℝ) :
    HasLaw (fun ω ↦ c * Z ω)
      (gaussianReal 0 (NNReal.mk (c ^ 2 * v) (mul_nonneg (sq_nonneg _) hv))) P := by
  have h := gaussianReal_const_mul hZ c
  have hv_eq : NNReal.mk (c ^ 2) (sq_nonneg c) * NNReal.mk v hv =
      NNReal.mk (c ^ 2 * v) (mul_nonneg (sq_nonneg _) hv) := NNReal.eq rfl
  rwa [mul_zero, hv_eq] at h

/-- **Product-space Gaussian linear combination CLT**: if `X m → 𝒩(0, v₁)` under `P₁`,
`Y m → 𝒩(0, v₂)` under `P₂`, and `c m → c₀`, `d m → d₀`, then `c m * X m p.1 + d m * Y m p.2`
converges in distribution on `P₁.prod P₂` to `𝒩(0, c₀² * v₁ + d₀² * v₂)`. -/
theorem tendstoInDistribution_add_mul_prod
    {Ω₁ Ω₂ Ω₁' Ω₂' Ω' : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace Ω₁'] [MeasurableSpace Ω₂'] [MeasurableSpace Ω']
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {P₁' : Measure Ω₁'} [IsProbabilityMeasure P₁'] {P₂' : Measure Ω₂'} [IsProbabilityMeasure P₂']
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω₁ → ℝ} {Y : ℕ → Ω₂ → ℝ} {Z₁ : Ω₁' → ℝ} {Z₂ : Ω₂' → ℝ} {Z : Ω' → ℝ}
    {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    (hX : TendstoInDistribution X atTop Z₁ (fun _ ↦ P₁) P₁')
    (hZ₁ : HasLaw Z₁ (gaussianReal 0 (NNReal.mk v₁ hv₁)) P₁')
    (hY : TendstoInDistribution Y atTop Z₂ (fun _ ↦ P₂) P₂')
    (hZ₂ : HasLaw Z₂ (gaussianReal 0 (NNReal.mk v₂ hv₂)) P₂')
    {c d : ℕ → ℝ} {c₀ d₀ : ℝ}
    (hc : Tendsto c atTop (𝓝 c₀)) (hd : Tendsto d atTop (𝓝 d₀))
    (hZ : HasLaw Z (gaussianReal 0 (NNReal.mk (c₀ ^ 2 * v₁ + d₀ ^ 2 * v₂)
      (add_nonneg (mul_nonneg (sq_nonneg _) hv₁) (mul_nonneg (sq_nonneg _) hv₂)))) P') :
    TendstoInDistribution (fun m (p : Ω₁ × Ω₂) ↦ c m * X m p.1 + d m * Y m p.2)
      atTop Z (fun _ ↦ P₁.prod P₂) P' := by
  have hXc : TendstoInDistribution (fun m ω₁ ↦ c m * X m ω₁) atTop (fun ω₁' ↦ c₀ * Z₁ ω₁')
      (fun _ ↦ P₁) P₁' := by
    simpa only [mul_comm] using hX.continuous_comp_prodMk_of_tendsto_measure_dist_ge
      (W := fun m _ ↦ c m) (c := c₀) (g := fun p : ℝ × ℝ ↦ p.2 * p.1)
      (continuous_snd.mul continuous_fst) (fun _ ↦ aemeasurable_const)
      fun _ hε ↦ tendsto_prob_const_dist_ge P₁ hc hε
  have hYd : TendstoInDistribution (fun m ω₂ ↦ d m * Y m ω₂) atTop (fun ω₂' ↦ d₀ * Z₂ ω₂')
      (fun _ ↦ P₂) P₂' := by
    simpa only [mul_comm] using hY.continuous_comp_prodMk_of_tendsto_measure_dist_ge
      (W := fun m _ ↦ d m) (c := d₀) (g := fun p : ℝ × ℝ ↦ p.2 * p.1)
      (continuous_snd.mul continuous_fst) (fun _ ↦ aemeasurable_const)
      fun _ hε ↦ tendsto_prob_const_dist_ge P₂ hd hε
  have hZ₁c := hasLaw_const_mul_gaussianReal hv₁ hZ₁ c₀
  have hZ₂d := hasLaw_const_mul_gaussianReal hv₂ hZ₂ d₀
  have haem (m : ℕ) :
      AEMeasurable (fun p : Ω₁ × Ω₂ ↦ c m * X m p.1 + d m * Y m p.2) (P₁.prod P₂) :=
    ((hXc.forall_aemeasurable m).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).add
      ((hYd.forall_aemeasurable m).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  refine TendstoInDistribution.of_tendsto_charFun haem hZ.aemeasurable fun t ↦ ?_
  have hcf_prod (m : ℕ) :
      charFun ((P₁.prod P₂).map (fun p : Ω₁ × Ω₂ ↦ c m * X m p.1 + d m * Y m p.2)) t =
        charFun (P₁.map (fun ω₁ ↦ c m * X m ω₁)) t *
          charFun (P₂.map (fun ω₂ ↦ d m * Y m ω₂)) t := by
    have hexp_cont : Continuous (fun r : ℝ ↦ Complex.exp (↑t * ↑r * Complex.I)) := by fun_prop
    rw [charFun_apply_real, charFun_apply_real, charFun_apply_real,
      integral_map (haem m) hexp_cont.aestronglyMeasurable,
      integral_map (hXc.forall_aemeasurable m) hexp_cont.aestronglyMeasurable,
      integral_map (hYd.forall_aemeasurable m) hexp_cont.aestronglyMeasurable]
    have hsplit : (fun p : Ω₁ × Ω₂ ↦ Complex.exp (↑t * ↑(c m * X m p.1 + d m * Y m p.2) *
          Complex.I)) = fun p ↦ Complex.exp (↑t * ↑(c m * X m p.1) * Complex.I) *
          Complex.exp (↑t * ↑(d m * Y m p.2) * Complex.I) := by
      ext p; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hsplit]
    exact integral_prod_mul (μ := P₁) (ν := P₂)
      (fun ω₁ ↦ Complex.exp (↑t * ↑(c m * X m ω₁) * Complex.I))
      (fun ω₂ ↦ Complex.exp (↑t * ↑(d m * Y m ω₂) * Complex.I))
  have hrhs_eq : charFun (P₁'.map (fun ω₁' ↦ c₀ * Z₁ ω₁')) t *
      charFun (P₂'.map (fun ω₂' ↦ d₀ * Z₂ ω₂')) t = charFun (P'.map Z) t := by
    rw [hZ₁c.map_eq, hZ₂d.map_eq, hZ.map_eq, charFun_gaussianReal, charFun_gaussianReal,
      charFun_gaussianReal, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [← hrhs_eq]
  exact ((hXc.tendsto_charFun t).mul (hYd.tendsto_charFun t)).congr fun m ↦ (hcf_prod m).symm

private lemma mixingTime_pos_of_two_le {k : ℕ} (hk : 2 ≤ k)
    {M : Matrix (Fin k) (Fin k) ℝ} {π : Fin k → ℝ} (hπ : IsProbDist π)
    (hmix_ex : ∃ t : ℕ, M.maxTvDist π t ≤ 1 / 8) : 0 < M.mixingTime π (1 / 8) := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  by_contra h0
  have hle : M.maxTvDist π 0 ≤ 1 / 8 :=
    Nat.eq_zero_of_not_pos h0 ▸ Matrix.maxTvDist_mixingTime_le hmix_ex
  obtain ⟨x₀, hx₀⟩ : ∃ x : Fin k, π x ≤ 1 / 2 := by
    by_contra! hall
    have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ ↦ hall x
    rw [hπ.sum_eq_one] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hsum_eq : ∑ y : Fin k, (M ^ 0) x₀ y = ∑ y : Fin k, π y := by
    rw [hπ.sum_eq_one, pow_zero]; simp [Matrix.one_apply]
  have hsing := abs_sum_sub_le_tvDistVec hsum_eq {x₀}
  rw [Finset.sum_singleton, pow_zero, Matrix.one_apply_eq] at hsing
  have hmax : tvDistVec ((M ^ 0) x₀) π ≤ M.maxTvDist π 0 := by
    rw [Matrix.maxTvDist_eq_sup']
    exact Finset.le_sup' (f := fun x : Fin k ↦ tvDistVec ((M ^ 0) x) π) (Finset.mem_univ x₀)
  rw [pow_zero] at hmax; linarith [(le_abs_self _).trans hsing]

/-- Every strictly positive stochastic matrix mixes to total variation distance `≤ 1/8`. -/
theorem primitive_exists_maxTvDist_le_eighth {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    {π : Fin k → ℝ} (hM : IsStochasticMatrix M) (hM_pos : ∀ s a : Fin k, 0 < M s a)
    (hπ : IsProbDist π) (hstat : IsStationaryMeasure M π) :
    ∃ t : ℕ, M.maxTvDist π t ≤ 1 / 8 := by
  have hPrim : M.IsPrimitive :=
    Matrix.IsPrimitive.mk (fun s a ↦ (hM_pos s a).le) ⟨1, zero_lt_one, by simpa using hM_pos⟩
  obtain ⟨t, ht⟩ := hPrim.exists_forall_tvDistVec_vecMul_pow_le hM hstat hπ
    (by norm_num : (0 : ℝ) < 1 / 8)
  exact ⟨t, Matrix.maxTvDist_le_of_forall (by norm_num) ht⟩

/-- Convergence to `0` of the probability that any empirical state frequency deviates from `π(s)`
by more than `π(s) * √(log (N m) / N m)`. -/
theorem tendsto_prob_empStateFreq_dev_zero {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    {π φ : Fin k → ℝ} (hM : IsStochasticMatrix M) (hM_pos : ∀ s a : Fin k, 0 < M s a)
    (hπ : IsProbDist π) (hstat : IsStationaryMeasure M π) (hφ : IsProbDist φ)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun m : ℕ ↦ (markovPathLaw hφ hM).real
        {ω | ∃ s : Fin k, π s * Real.sqrt (Real.log (N m : ℝ) / (N m : ℝ)) <
          |empStateFreq (fun i : Fin (N m + 1) ↦ ω i.1) s - π s|})
      atTop (𝓝 0) := by
  have hπ_pos : ∀ s, 0 < π s := stationary_pos_of_pos hM_pos hπ hstat
  have hmix_ex := primitive_exists_maxTvDist_le_eighth hM hM_pos hπ hstat
  by_cases hk2 : 2 ≤ k
  · have hT_pos := mixingTime_pos_of_two_le hk2 hπ hmix_ex
    let T := M.mixingTime π (1 / 8)
    have hT_real : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
    have hbound (n : ℕ) (hn : 1 ≤ n) :
        (markovPathLaw hφ hM).real
            {ω | ∃ s : Fin k, π s * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) <
              |empStateFreq (fun i : Fin (n + 1) ↦ ω i.1) s - π s|} ≤
          ∑ s : Fin k, (2 * piNorm π φ) * (n : ℝ) ^ (-(π s / (72 * (T : ℝ)))) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hn)
      set δ := Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
      have hδ_nn : 0 ≤ δ := Real.sqrt_nonneg _
      have hδ_le1 : δ ≤ 1 := Real.sqrt_le_one.mpr
        ((div_le_one hn_pos).mpr (by linarith [Real.log_le_sub_one_of_pos hn_pos]))
      have hδ_sq : δ ^ 2 = Real.log (n : ℝ) / (n : ℝ) :=
        Real.sq_sqrt (div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) hn_pos.le)
      have hunion :
          {ω : ℕ → Fin k | ∃ s : Fin k, π s * δ <
              |empStateFreq (fun i : Fin (n + 1) ↦ ω i.1) s - π s|} ⊆
            ⋃ s : Fin k,
              ({ω | (1 + δ) * π s * (n : ℝ) ≤
                  ∑ i : Fin n, (fun x ↦ if x = s then (1 : ℝ) else 0) (ω i.1)} ∪
                {ω | ∑ i : Fin n, (fun x ↦ if x = s then (1 : ℝ) else 0) (ω i.1) ≤
                  (1 - δ) * π s * (n : ℝ)}) := by
        rintro ω ⟨s, hs⟩; rw [Set.mem_iUnion]; refine ⟨s, ?_⟩
        rw [empStateFreq_apply, lt_abs] at hs
        have hcnt_eq : (∑ i : Fin n, (fun x ↦ if x = s then (1 : ℝ) else 0) (ω i.1)) =
            (transitionVisitCount (fun i : Fin (n + 1) ↦ ω i.1) s : ℝ) := by
          simp [transitionVisitCount_def]
        rcases hs with hhi | hlo
        · left; change _ ≤ _; rw [hcnt_eq]
          linarith [(lt_div_iff₀ hn_pos).mp (by linarith :
            π s + π s * δ <
              (transitionVisitCount (fun i : Fin (n + 1) ↦ ω i.1) s : ℝ) / (n : ℝ))]
        · right; change _ ≤ _; rw [hcnt_eq]
          linarith [(div_lt_iff₀ hn_pos).mp (by linarith :
            (transitionVisitCount (fun i : Fin (n + 1) ↦ ω i.1) s : ℝ) / (n : ℝ) <
              π s - π s * δ)]
      refine (measureReal_mono hunion).trans ((measureReal_iUnion_fintype_le _).trans
        (Finset.sum_le_sum fun s _ ↦ (measureReal_union_le _ _).trans ?_))
      let f_s : Fin k → ℝ := fun x ↦ if x = s then 1 else 0
      have hfs_Icc (x : Fin k) : f_s x ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp [f_s]; split_ifs <;> norm_num
      have hμ_eq : ∑ x : Fin k, π x * f_s x = π s := by simp [f_s]
      have hup := markov_state_visit_chernoff_upper (N := n) hM hπ hstat hπ_pos hφ
        le_rfl hmix_ex hT_pos hfs_Icc hδ_nn
      have hlo := markov_state_visit_chernoff_lower (N := n) hM hπ hstat hπ_pos hφ
        le_rfl hmix_ex hT_pos hfs_Icc hδ_nn hδ_le1
      dsimp only at hup hlo; rw [hμ_eq, min_eq_left (by nlinarith)] at hup; rw [hμ_eq] at hlo
      have hexp_eq : Real.exp (-δ ^ 2 * π s * (n : ℝ) / (72 * (T : ℝ))) =
          (n : ℝ) ^ (-(π s / (72 * (T : ℝ)))) := by
        rw [hδ_sq, show -(Real.log (n : ℝ) / (n : ℝ)) * π s * (n : ℝ) / (72 * (T : ℝ)) =
            Real.log (n : ℝ) * (-(π s / (72 * (T : ℝ)))) by field_simp [hn_pos.ne'],
          ← Real.rpow_def_of_pos hn_pos]
      rw [hexp_eq] at hup hlo; linarith
    have ht (s : Fin k) : Tendsto
        (fun m : ℕ ↦ (2 * piNorm π φ) * (N m : ℝ) ^ (-(π s / (72 * (T : ℝ))))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop (div_pos (hπ_pos s) (mul_pos (by norm_num) hT_real))).comp
          (tendsto_natCast_atTop_atTop.comp hN)).const_mul (2 * piNorm π φ)
    have hrhs : Tendsto (fun m : ℕ ↦ ∑ s : Fin k,
        (2 * piNorm π φ) * (N m : ℝ) ^ (-(π s / (72 * (T : ℝ))))) atTop (𝓝 0) := by
      simpa only [Finset.sum_const, nsmul_zero] using tendsto_finsetSum Finset.univ fun s _ ↦ ht s
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      ((hN.eventually (eventually_ge_atTop 1)).mono fun m hm ↦ hbound (N m) hm) hrhs
  · have hk1 : k = 1 := by
      by_contra hne1; have hk0 : k = 0 := by omega
      subst hk0; simpa using hπ.sum_eq_one
    subst hk1
    refine tendsto_const_nhds.congr' ((hN.eventually (eventually_ge_atTop 1)).mono fun m hm ↦ ?_)
    have hn_pos : (0 : ℝ) < (N m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hm)
    have hemp : {ω : ℕ → Fin 1 | ∃ s : Fin 1, π s * Real.sqrt (Real.log (N m : ℝ) / (N m : ℝ)) <
        |empStateFreq (fun i : Fin (N m + 1) ↦ ω i.1) s - π s|} = ∅ := by
      ext ω; simp only [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq, not_exists, not_lt]
      intro s; obtain rfl := Subsingleton.elim s 0
      have hπ0 : π 0 = 1 := by simpa using hπ.sum_eq_one
      have hv0 : transitionVisitCount (fun i : Fin (N m + 1) ↦ ω i.1) 0 = N m := by
        simpa using sum_transitionVisitCount_eq (fun i : Fin (N m + 1) ↦ ω i.1)
      rw [empStateFreq_apply, hv0, div_self hn_pos.ne', hπ0, sub_self, abs_zero, one_mul]
      exact Real.sqrt_nonneg _
    dsimp only; rw [hemp, measureReal_empty]

private lemma abs_log_sub_log_le {δ x y : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) (hy : δ ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / δ := by
  have h1 (u v : ℝ) (hu : δ ≤ u) (hv : δ ≤ v) : Real.log u - Real.log v ≤ |u - v| / δ := by
    have hu0 : 0 < u := hδ.trans_le hu; have hv0 : 0 < v := hδ.trans_le hv
    rw [← Real.log_div hu0.ne' hv0.ne']
    have hdiv : u / v - 1 ≤ |u - v| / δ := by
      rw [div_sub_one hv0.ne']; exact div_le_div₀ (abs_nonneg _) (le_abs_self _) hδ hv
    linarith [Real.log_le_sub_one_of_pos (div_pos hu0 hv0)]
  exact abs_le.mpr ⟨by linarith [(abs_sub_comm y x) ▸ h1 y x hy hx], h1 x y hx hy⟩

private lemma gjsPerspective_abs_sub_weight_le {δ u v w₁ w₂ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hu : δ ≤ u) (hu1 : u ≤ 1) (hv : δ ≤ v) (hv1 : v ≤ 1)
    (hw₁0 : 0 ≤ w₁) (hw₁1 : w₁ ≤ 1) (hw₂0 : 0 ≤ w₂) (hw₂1 : w₂ ≤ 1) :
    |gjsPerspective w₁ u v - gjsPerspective w₂ u v| ≤ (3 * |Real.log δ| + 1 / δ) * |w₁ - w₂| := by
  let m₁ := w₁ * u + (1 - w₁) * v
  let m₂ := w₂ * u + (1 - w₂) * v
  have hm₁_ge : δ ≤ m₁ := by nlinarith
  have hm₂_ge : δ ≤ m₂ := by nlinarith
  have hm₁_pos : 0 < m₁ := hδ.trans_le hm₁_ge
  have hm₂_pos : 0 < m₂ := hδ.trans_le hm₂_ge
  have hpersp (w m : ℝ) (hm_def : m = w * u + (1 - w) * v) (hm_pos : 0 < m) :
      gjsPerspective w u v =
        w * (u * Real.log u) + (1 - w) * (v * Real.log v) - m * Real.log m := by
    rw [gjsPerspective_def, ← hm_def, Real.log_div (hδ.trans_le hu).ne' hm_pos.ne',
      Real.log_div (hδ.trans_le hv).ne' hm_pos.ne', hm_def]; ring
  rw [hpersp w₁ m₁ rfl hm₁_pos, hpersp w₂ m₂ rfl hm₂_pos]
  rw [show (w₁ * (u * Real.log u) + (1 - w₁) * (v * Real.log v) - m₁ * Real.log m₁) -
      (w₂ * (u * Real.log u) + (1 - w₂) * (v * Real.log v) - m₂ * Real.log m₂) =
    (w₁ - w₂) * (u * Real.log u - v * Real.log v) - (m₁ - m₂) * Real.log m₁ -
      m₂ * (Real.log m₁ - Real.log m₂) by ring]
  have hlog_bd {x : ℝ} (hx : δ ≤ x) (hx1 : x ≤ 1) : |Real.log x| ≤ |Real.log δ| := by
    rw [abs_of_nonpos (Real.log_nonpos (hδ.trans_le hx).le hx1),
      abs_of_nonpos (Real.log_nonpos hδ.le hδ1)]
    exact neg_le_neg (Real.log_le_log hδ hx)
  have hx_log {x : ℝ} (hx : δ ≤ x) (hx1 : x ≤ 1) : |x * Real.log x| ≤ |Real.log δ| := by
    rw [abs_mul, abs_of_nonneg (hδ.trans_le hx).le]
    simpa using mul_le_mul hx1 (hlog_bd hx hx1) (abs_nonneg _) zero_le_one
  have hm_diff : |m₁ - m₂| ≤ |w₁ - w₂| := by
    rw [show m₁ - m₂ = (w₁ - w₂) * (u - v) by dsimp [m₁, m₂]; ring, abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_nonneg _)).trans_eq (mul_one _)
  have hlog_diff :=
    (abs_log_sub_log_le hδ hm₁_ge hm₂_ge).trans (div_le_div_of_nonneg_right hm_diff hδ.le)
  calc
    _ ≤ |(w₁ - w₂) * (u * Real.log u - v * Real.log v) - (m₁ - m₂) * Real.log m₁| +
          |m₂ * (Real.log m₁ - Real.log m₂)| := abs_sub _ _
    _ ≤ |(w₁ - w₂) * (u * Real.log u - v * Real.log v)| + |(m₁ - m₂) * Real.log m₁| +
          |m₂ * (Real.log m₁ - Real.log m₂)| := add_le_add (abs_sub _ _) le_rfl
    _ = |w₁ - w₂| * |u * Real.log u - v * Real.log v| + |m₁ - m₂| * |Real.log m₁| +
          m₂ * |Real.log m₁ - Real.log m₂| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hm₂_pos.le]
    _ ≤ |w₁ - w₂| * (2 * |Real.log δ|) + |w₁ - w₂| * |Real.log δ| + 1 * (|w₁ - w₂| / δ) :=
          add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left
              ((abs_sub _ _).trans ((add_le_add (hx_log hu hu1) (hx_log hv hv1)).trans_eq
                (two_mul _).symm)) (abs_nonneg _))
            (mul_le_mul hm_diff (hlog_bd hm₁_ge (by nlinarith)) (abs_nonneg _) (abs_nonneg _)))
            (mul_le_mul (by nlinarith : m₂ ≤ 1) hlog_diff (abs_nonneg _) zero_le_one)
    _ = (3 * |Real.log δ| + 1 / δ) * |w₁ - w₂| := by ring

/-- Lipschitz bound for `markovGJS` in the ratio parameter `α` on matrices bounded below by `δ`. -/
theorem markovGJS_abs_sub_alpha_le {k : ℕ} {M₁ M₂ : Matrix (Fin k) (Fin k) ℝ}
    {π : Fin k → ℝ} {α₁ α₂ δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hπ : IsProbDist π)
    (hM₁ : ∀ s a, δ ≤ M₁ s a ∧ M₁ s a ≤ 1) (hM₂ : ∀ s a, δ ≤ M₂ s a ∧ M₂ s a ≤ 1) :
    |markovGJS M₁ M₂ α₁ π - markovGJS M₁ M₂ α₂ π| ≤
      (k : ℝ) * (3 * |Real.log δ| + 1 / δ) * |α₁ - α₂| := by
  have hw_diff : |gjsWeight α₁ - gjsWeight α₂| ≤ |α₁ - α₂| := by
    have h12 : (1 : ℝ) ≤ (1 + α₁) * (1 + α₂) := by nlinarith
    have heq : gjsWeight α₁ - gjsWeight α₂ = (α₁ - α₂) / ((1 + α₁) * (1 + α₂)) := by
      rw [gjsWeight_apply, gjsWeight_apply]
      field_simp [(by linarith : 1 + α₁ ≠ 0), (by linarith : 1 + α₂ ≠ 0)]; ring
    rw [heq, abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one h12)]
    exact div_le_self (abs_nonneg _) h12
  have hw_nn (α : ℝ) (hα : 0 ≤ α) : 0 ≤ gjsWeight α := by rw [gjsWeight_apply]; positivity
  rw [markovGJS_def, markovGJS_def, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ s : Fin k, |π s * gjsDiv (fun a ↦ M₁ s a) (fun a ↦ M₂ s a) α₁ -
        π s * gjsDiv (fun a ↦ M₁ s a) (fun a ↦ M₂ s a) α₂|
        ≤ ∑ s : Fin k, π s * ((k : ℝ) * (3 * |Real.log δ| + 1 / δ) * |α₁ - α₂|) := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (hπ.nonneg s)]
          refine mul_le_mul_of_nonneg_left ?_ (hπ.nonneg s)
          rw [gjsDiv_eq_sum_gjsPerspective, gjsDiv_eq_sum_gjsPerspective,
            ← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc
            _ ≤ ∑ _a : Fin k, (3 * |Real.log δ| + 1 / δ) * |α₁ - α₂| :=
                  Finset.sum_le_sum fun a _ ↦
                    (gjsPerspective_abs_sub_weight_le hδ hδ1 (hM₁ s a).1 (hM₁ s a).2 (hM₂ s a).1
                      (hM₂ s a).2 (hw_nn α₁ hα₁) (gjsWeight_lt_one hα₁).le (hw_nn α₂ hα₂)
                      (gjsWeight_lt_one hα₂).le).trans
                      (mul_le_mul_of_nonneg_left hw_diff (by positivity))
            _ = _ := by simp [mul_assoc]
    _ = _ := by rw [← Finset.sum_mul, hπ.sum_eq_one, one_mul]

/-- Exact algebraic decomposition of a weighted empirical transition row deviation into a centered
edge-martingale average plus a state-frequency deviation remainder. -/
theorem sum_weighted_row_sub_eq_edge_sum {k N : ℕ} (hN : 0 < N)
    (M : Matrix (Fin k) (Fin k) ℝ) {π w : Fin k → ℝ} (hπ_ne : ∀ s, π s ≠ 0)
    (f : Fin k → Fin k → ℝ) (ω : ℕ → Fin k) :
    let a : Fin (N + 1) → Fin k := fun i ↦ ω i.1
    (∑ s : Fin k, w s * ∑ b : Fin k, (empTransitionMatrix a s b - M s b) * f s b) =
      (1 / (N : ℝ)) * ∑ t ∈ Finset.range N,
          ((w (ω t) / π (ω t)) * f (ω t) (ω (t + 1)) -
            ∑ b : Fin k, M (ω t) b * ((w (ω t) / π (ω t)) * f (ω t) b)) +
        ∑ s : Fin k, (w s / π s) * (π s - empStateFreq a s) *
          ∑ b : Fin k, (empTransitionMatrix a s b - M s b) * f s b := by
  intro a
  have hsplit : (∑ s : Fin k, w s * ∑ b : Fin k, (empTransitionMatrix a s b - M s b) * f s b) =
      (∑ s : Fin k, (w s / π s) * empStateFreq a s *
          ∑ b : Fin k, (empTransitionMatrix a s b - M s b) * f s b) +
        ∑ s : Fin k, (w s / π s) * (π s - empStateFreq a s) *
          ∑ b : Fin k, (empTransitionMatrix a s b - M s b) * f s b := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    conv_lhs => rw [show w s = (w s / π s) * empStateFreq a s +
      (w s / π s) * (π s - empStateFreq a s) by field_simp [hπ_ne s]; ring]
    ring
  rw [hsplit]; congr 1
  have hfirst :
      (∑ s : Fin k, (w s / π s) * empStateFreq a s *
          ∑ b : Fin k, (empTransitionMatrix a s b - M s b) * f s b) =
        (1 / (N : ℝ)) * ∑ s : Fin k, ∑ b : Fin k,
          (transitionPairCount a s b : ℝ) * ((w s / π s) * f s b) -
        (1 / (N : ℝ)) * ∑ s : Fin k,
          (transitionVisitCount a s : ℝ) * ∑ b : Fin k, M s b * ((w s / π s) * f s b) := by
    have hterm (s : Fin k) :
        (w s / π s) * empStateFreq a s *
            ∑ b : Fin k, (empTransitionMatrix a s b - M s b) * f s b =
          (1 / (N : ℝ)) * (∑ b : Fin k, (transitionPairCount a s b : ℝ) * ((w s / π s) * f s b)) -
            (1 / (N : ℝ)) * ((transitionVisitCount a s : ℝ) *
              ∑ b : Fin k, M s b * ((w s / π s) * f s b)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hep : empStateFreq a s * empTransitionMatrix a s b =
          (transitionPairCount a s b : ℝ) / (N : ℝ) := by
        rw [empStateFreq_mul_empTransitionMatrix_eq_empPairFreq hN a s b, empPairFreq_apply]
      rw [show (w s / π s) * empStateFreq a s * ((empTransitionMatrix a s b - M s b) * f s b) =
          (empStateFreq a s * empTransitionMatrix a s b) * ((w s / π s) * f s b) -
            empStateFreq a s * (M s b * ((w s / π s) * f s b)) by ring, hep, empStateFreq_apply]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hpair_sum :
      (∑ s : Fin k, ∑ b : Fin k, (transitionPairCount a s b : ℝ) * ((w s / π s) * f s b)) =
        ∑ t : Fin N, (w (ω t) / π (ω t)) * f (ω t) (ω (t + 1)) := by
    simp_rw [transitionPairCount_def, Nat.cast_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ ↦ by simp [a, ite_and]
  have hvis_sum :
      (∑ s : Fin k, (transitionVisitCount a s : ℝ) *
          ∑ b : Fin k, M s b * ((w s / π s) * f s b)) =
        ∑ t : Fin N, ∑ b : Fin k, M (ω t) b * ((w (ω t) / π (ω t)) * f (ω t) b) := by
    simp_rw [transitionVisitCount_def, Nat.cast_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ ↦ by simp [a]
  rw [hfirst, hpair_sum, hvis_sum, ← mul_sub, ← Finset.sum_sub_distrib,
    Fin.sum_univ_eq_sum_range (fun t : ℕ ↦ (w (ω t) / π (ω t)) * f (ω t) (ω (t + 1)) -
      ∑ b : Fin k, M (ω t) b * ((w (ω t) / π (ω t)) * f (ω t) b))]

private lemma tendsto_log_div_sqrt_atTop :
    Tendsto (fun x : ℝ ↦ Real.log x / Real.sqrt x) atTop (𝓝 0) := by
  have h0 := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    Real.tendsto_sqrt_atTop).const_mul 2
  rw [mul_zero] at h0
  refine h0.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_)
  simp only [Function.comp_def, pow_one, one_mul, add_zero, Real.log_sqrt (by linarith : 0 ≤ x)]
  ring

/-- Asymptotic rate consequences of `√(n m) * (N m / n m - α) → 0` as `n m → ∞`. -/
theorem tendsto_sqrt_mul_log_div_zero {N n : ℕ → ℕ} {α : ℝ} (hα : 0 < α)
    (hn : Tendsto n atTop atTop) (hN_pos : ∀ m, 0 < N m) (hn_pos : ∀ m, 0 < n m)
    (hdiff : Tendsto (fun m ↦ Real.sqrt (n m : ℝ) * ((N m : ℝ) / (n m : ℝ) - α)) atTop (𝓝 0)) :
    Tendsto (fun m ↦ (N m : ℝ) / (n m : ℝ)) atTop (𝓝 α) ∧ Tendsto N atTop atTop ∧
      Tendsto (fun m ↦ Real.sqrt (n m : ℝ) * (Real.log (N m : ℝ) / (N m : ℝ))) atTop (𝓝 0) ∧
      Tendsto (fun m ↦ Real.log (n m : ℝ) / Real.sqrt (n m : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun m ↦ Real.sqrt (Real.log (N m : ℝ) / (N m : ℝ))) atTop (𝓝 0) ∧
      Tendsto (fun m ↦ Real.sqrt (Real.log (n m : ℝ) / (n m : ℝ))) atTop (𝓝 0) := by
  have hn_real : Tendsto (fun m ↦ (n m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hratio_sub : Tendsto (fun m ↦ (N m : ℝ) / (n m : ℝ) - α) atTop (𝓝 0) := by
    have hmul := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hn_real)).mul hdiff
    rw [mul_zero] at hmul
    refine hmul.congr' ((hn.eventually (eventually_ge_atTop 1)).mono fun m _ ↦ ?_)
    dsimp only [Function.comp_def]
    field_simp [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hn_pos m))).ne']
  have hratio : Tendsto (fun m ↦ (N m : ℝ) / (n m : ℝ)) atTop (𝓝 α) := by
    simpa only [sub_add_cancel, zero_add] using hratio_sub.add (tendsto_const_nhds (x := α))
  have hN_real : Tendsto (fun m ↦ (N m : ℝ)) atTop atTop :=
    (hratio.pos_mul_atTop hα hn_real).congr fun m ↦
      div_mul_cancel₀ _ (Nat.cast_pos.mpr (hn_pos m)).ne'
  have hN : Tendsto N atTop atTop := tendsto_natCast_atTop_iff.mp hN_real
  have hlogN_sqrt :
      Tendsto (fun m ↦ Real.sqrt (n m : ℝ) * (Real.log (N m : ℝ) / (N m : ℝ))) atTop (𝓝 0) := by
    have hsqrt_rat :
        Tendsto (fun m ↦ Real.sqrt ((n m : ℝ) / (N m : ℝ))) atTop (𝓝 (Real.sqrt α⁻¹)) :=
      (Real.continuous_sqrt.tendsto α⁻¹).comp (by simpa [inv_div] using hratio.inv₀ hα.ne')
    have hmul := hsqrt_rat.mul (tendsto_log_div_sqrt_atTop.comp hN_real)
    rw [mul_zero] at hmul
    refine hmul.congr fun m ↦ ?_
    dsimp only [Function.comp_def]
    have hN_p : (0 : ℝ) < (N m : ℝ) := Nat.cast_pos.mpr (hN_pos m)
    rw [Real.sqrt_div (Nat.cast_nonneg _), div_mul_div_comm, Real.mul_self_sqrt hN_p.le,
      mul_div_assoc]
  have hsqrt_log {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) (hK_pos : ∀ m, 0 < K m) :
      Tendsto (fun m ↦ Real.sqrt (Real.log (K m : ℝ) / (K m : ℝ))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m ↦ Real.log (K m : ℝ) / (K m : ℝ)) atTop (𝓝 0) :=
      squeeze_zero'
        ((hK.eventually (eventually_ge_atTop 1)).mono fun m hm ↦
          div_nonneg (Real.log_nonneg (by exact_mod_cast hm)) (Nat.cast_nonneg _))
        ((hK.eventually (eventually_ge_atTop 1)).mono fun m hm ↦
          div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast hm))
            (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hK_pos m)))
            (Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, by
              have h1 : (1 : ℝ) ≤ (K m : ℝ) := by exact_mod_cast hm
              nlinarith⟩))
        (tendsto_log_div_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hK))
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h0
  exact ⟨hratio, hN, hlogN_sqrt, tendsto_log_div_sqrt_atTop.comp hn_real,
    hsqrt_log hN hN_pos, hsqrt_log hn hn_pos⟩

/-- Quadratic Taylor remainder bound for `markovGJS` evaluated on typical empirical transitions. -/
theorem markovGJS_typical_quad_le {k N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {M₁ M₂ : Matrix (Fin k) (Fin k) ℝ} {π : Fin k → ℝ} {α δ : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) (hπ : IsProbDist π)
    (hM₁ : ∀ s a, δ ≤ M₁ s a) (hM₂ : ∀ s a, δ ≤ M₂ s a)
    {a₁ : Fin (N + 1) → Fin k} {a₂ : Fin (n + 1) → Fin k}
    (htyp₁ : a₁ ∈ typicalTransitionSet M₁) (htyp₂ : a₂ ∈ typicalTransitionSet M₂)
    (hHat₁ : ∀ s a, δ ≤ empTransitionMatrix a₁ s a)
    (hHat₂ : ∀ s a, δ ≤ empTransitionMatrix a₂ s a) :
    |markovGJS (empTransitionMatrix a₁) (empTransitionMatrix a₂) α π - markovGJS M₁ M₂ α π -
        ∑ s : Fin k, π s *
          ((α / (1 + α)) * ∑ a : Fin k, (empTransitionMatrix a₁ s a - M₁ s a) *
              gjsInfoDensityLeft (fun b ↦ M₁ s b) (fun b ↦ M₂ s b) α a +
            (1 / (1 + α)) * ∑ a : Fin k, (empTransitionMatrix a₂ s a - M₂ s a) *
              gjsInfoDensityRight (fun b ↦ M₁ s b) (fun b ↦ M₂ s b) α a)| ≤
      ((k : ℝ) / δ) * (Real.log (N : ℝ) / (N : ℝ) + Real.log (n : ℝ) / (n : ℝ)) := by
  refine (markovGJS_taylor_remainder_bound hα hδ hπ.nonneg hM₁ hM₂ hHat₁ hHat₂).trans ?_
  have hrow_sq {K : ℕ} (hK : 1 ≤ K) {M : Matrix (Fin k) (Fin k) ℝ} {a : Fin (K + 1) → Fin k}
      (htyp : a ∈ typicalTransitionSet M) (s : Fin k) :
      ∑ b : Fin k, (empTransitionMatrix a s b - M s b) ^ 2 ≤
        (k : ℝ) * (Real.log (K : ℝ) / (K : ℝ)) := by
    have hsq : Real.sqrt (Real.log (K : ℝ) / (K : ℝ)) ^ 2 = Real.log (K : ℝ) / (K : ℝ) :=
      Real.sq_sqrt (div_nonneg (Real.log_nonneg (by exact_mod_cast hK)) (Nat.cast_nonneg _))
    calc ∑ b : Fin k, (empTransitionMatrix a s b - M s b) ^ 2
        ≤ ∑ _b : Fin k, (Real.log (K : ℝ) / (K : ℝ)) := Finset.sum_le_sum fun b _ ↦ by
            rw [← sq_abs, ← hsq]
            exact pow_le_pow_left₀ (abs_nonneg _)
              ((mem_typicalTransitionSet_iff M a).mp htyp s b) 2
      _ = (k : ℝ) * (Real.log (K : ℝ) / (K : ℝ)) := by simp [nsmul_eq_mul]
  calc
    (1 / δ) * ∑ s : Fin k, π s *
        (∑ a : Fin k, (empTransitionMatrix a₁ s a - M₁ s a) ^ 2 +
          ∑ a : Fin k, (empTransitionMatrix a₂ s a - M₂ s a) ^ 2)
        ≤ (1 / δ) * ∑ s : Fin k, π s *
            ((k : ℝ) * (Real.log (N : ℝ) / (N : ℝ) + Real.log (n : ℝ) / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
            (by linarith [hrow_sq hN htyp₁ s, hrow_sq hn htyp₂ s]) (hπ.nonneg s)) (by positivity)
    _ = _ := by rw [← Finset.sum_mul, hπ.sum_eq_one, one_mul]; ring

/-- Bound on the empirical state-frequency deviation remainder in the edge-sum linearization. -/
theorem empStateFreq_row_sub_le {k N : ℕ} (hN : 1 ≤ N)
    {M : Matrix (Fin k) (Fin k) ℝ} {π w : Fin k → ℝ}
    (hπ_pos : ∀ s, 0 < π s) (hw : ∀ s, 0 ≤ w s)
    {a : Fin (N + 1) → Fin k} (htyp : a ∈ typicalTransitionSet M)
    (hfreq : ∀ s, |empStateFreq a s - π s| ≤ π s * Real.sqrt (Real.log (N : ℝ) / (N : ℝ)))
    (f : Fin k → Fin k → ℝ) :
    |∑ s : Fin k, (w s / π s) * (π s - empStateFreq a s) *
        ∑ b : Fin k, (empTransitionMatrix a s b - M s b) * f s b| ≤
      (∑ s : Fin k, ∑ b : Fin k, w s * |f s b|) * (Real.log (N : ℝ) / (N : ℝ)) := by
  have hsqN : Real.sqrt (Real.log (N : ℝ) / (N : ℝ)) ^ 2 = Real.log (N : ℝ) / (N : ℝ) :=
    Real.sq_sqrt (div_nonneg (Real.log_nonneg (by exact_mod_cast hN)) (Nat.cast_nonneg _))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ s : Fin k, |(w s / π s) * (π s - empStateFreq a s) *
        ∑ b : Fin k, (empTransitionMatrix a s b - M s b) * f s b|
        ≤ ∑ s : Fin k, ((w s / π s) * (π s * Real.sqrt (Real.log (N : ℝ) / (N : ℝ)))) *
            ∑ b : Fin k, Real.sqrt (Real.log (N : ℝ) / (N : ℝ)) * |f s b| := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (hw s) (hπ_pos s).le), abs_sub_comm]
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left (hfreq s) (div_nonneg (hw s) (hπ_pos s).le))
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_))
            (abs_nonneg _) (mul_nonneg (div_nonneg (hw s) (hπ_pos s).le)
              (mul_nonneg (hπ_pos s).le (Real.sqrt_nonneg _)))
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right ((mem_typicalTransitionSet_iff M a).mp htyp s b)
            (abs_nonneg _)
    _ = (∑ s : Fin k, ∑ b : Fin k, w s * |f s b|) * (Real.log (N : ℝ) / (N : ℝ)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
          calc (w s / π s) * (π s * Real.sqrt (Real.log (N : ℝ) / (N : ℝ))) *
                (Real.sqrt (Real.log (N : ℝ) / (N : ℝ)) * |f s b|)
                = w s * (Real.sqrt (Real.log (N : ℝ) / (N : ℝ)) ^ 2 * |f s b|) := by
                  field_simp [(hπ_pos s).ne']
            _ = _ := by rw [hsqN]; ring

end ProductCLTAndRemainder

end Papers.arxiv_2510_07500
