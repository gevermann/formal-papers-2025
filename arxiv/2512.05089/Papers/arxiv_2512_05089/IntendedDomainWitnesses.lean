module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Di Santi, "The Blueprints of
   Intelligence: A Functional-Topological Foundation for Perception and Representation",
   arXiv:2512.05089 (v7), https://arxiv.org/abs/2512.05089. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05089.PerceptualSet
public import Papers.arxiv_2512_05089.UniversalApproximation
public import Papers.arxiv_2512_05089.MonteCarloRadius
public import Papers.arxiv_2512_05089.SyntheticGenerators

/-!
# Intended-Domain Joint Non-Vacuity Witnesses

Concrete non-degenerate instantiations verifying that the hypothesis bundles across
`Papers.arxiv_2512_05089.PerceptualSet`, `UniversalApproximation`, `MonteCarloRadius`, and
`SyntheticGenerators` (`arXiv:2512.05089v7` Theorems 3.1, 4.2, 5.1, Propositions 3.2, 4.1, and
the synthetic generator appendices) are jointly satisfied on non-trivial continuous signal
manifolds.

## Main declarations

- `Papers.arxiv_2512_05089.intendedDomain_batteryPerceptualManifold_witness`: concrete
  exponential discharge manifold on `[0, 1]` simultaneously exercising compactness
  (Theorem 3.1), strictly positive finite perceptual radius (`r ≥ 1`, Proposition 3.2), uniform
  continuity (Proposition 4.1), logistic `NeuralNetwork.ANN` universal approximation (Theorem 4.2),
  and i.i.d. uniform Monte Carlo consistency (Theorem 5.1).
- `Papers.arxiv_2512_05089.batteryParamBox_nonempty_compact_witness`: concrete `BatteryParams`
  parameter box instantiation (battery discharge generator).
- `Papers.arxiv_2512_05089.electromechanical_orderedTimes_rms_witness`: concrete
  `ElectromechanicalParams` actuation trace and sliding-window RMS manifold instantiation
  (electromechanical generator).
- `Papers.arxiv_2512_05089.ecgManifolds_nondegenerate_witness`: concrete 5-wave McSharry and
  3-wave Gaussian ECG manifold instantiations (synthetic ECG generators).

## Source correspondence

- `arXiv:2512.05089v7` Sections 3–5 and synthetic generator appendices
  (`the_geometry_of_intelligence.tex`).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_05089

open Filter MeasureTheory Metric ProbabilityTheory Set Topology

private lemma measure_restrict_Icc_pos_of_mem_nhds {a b x : ℝ} (hab : a < b)
    (hx : x ∈ Set.Icc a b) {U : Set ℝ} (hU : U ∈ 𝓝 x) :
    0 < (volume.restrict (Set.Icc a b)) U := by
  obtain ⟨V, hVU, hVopen, hxV⟩ := _root_.mem_nhds_iff.mp hU
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hVopen x hxV
  let lo : ℝ := max a (x - δ / 2)
  let hi : ℝ := min b (x + δ / 2)
  have hlo_lt_hi : lo < hi := by
    rcases hx with ⟨hxa, hxb⟩
    simp only [lo, hi, lt_min_iff, max_lt_iff]
    refine ⟨⟨hab, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hsub : Set.Ioo lo hi ⊆ V ∩ Set.Icc a b := by
    intro y hy
    have hydist : dist y x < δ := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      have h1 : x - δ / 2 < y := lt_of_le_of_lt (le_max_right _ _) hy.1
      have h2 : y < x + δ / 2 := lt_of_lt_of_le hy.2 (min_le_right _ _)
      constructor <;> linarith
    exact ⟨hball hydist, le_trans (le_max_left _ _) hy.1.le, le_trans hy.2.le (min_le_left _ _)⟩
  have hvol : 0 < volume (Set.Ioo lo hi) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlo_lt_hi)
  have hle : volume (Set.Ioo lo hi) ≤ (volume.restrict (Set.Icc a b)) V := by
    rw [Measure.restrict_apply hVopen.measurableSet]
    exact measure_mono hsub
  exact lt_of_lt_of_le hvol (hle.trans (measure_mono hVU))

/-- **Intended-Domain Joint Non-Vacuity Theorem**: consider the family of battery discharge voltage
profiles `f(s, θ)(t) = 3 + (1 + s) * exp(-θ * t)` on `[0, 1]` with internal capacity state
`s ∈ [0, 1]` and discharge rate `θ ∈ [1, 2]`, and perceptual end-voltage drop functional
`Φ(x) = x(0) - x(1)`. Then simultaneously:
1. `𝓜 = perceptualSet f [0, 1] [1, 2]` is nonempty, non-singleton, uniformly bounded, uniformly
   equicontinuous, and compact in `C([0, 1], ℝ)`;
2. relative to the nominal reference curve `x₀ = f 0 1`, `perceptualRadius 𝓜 x₀` is strictly
   positive (`r ≥ 1 > 0`) and finite;
3. `Φ` is uniformly continuous on `𝓜` and universally approximable to within `< 1 / 10` by a
   depth-2 logistic `NeuralNetwork.ANN` composed with uniform grid sampling;
4. under i.i.d. uniform state-condition sampling on `[0, 1] × [1, 2]`, the Monte Carlo empirical
   radius `r̂_n` converges almost surely to `perceptualRadius 𝓜 x₀`. -/
theorem intendedDomain_batteryPerceptualManifold_witness :
    let T : ℝ := 1
    let S : Set ℝ := Set.Icc 0 1
    let Θ : Set ℝ := Set.Icc 1 2
    let f : ℝ → ℝ → SignalSpace T := fun s θ ↦
      ContinuousMap.mk (fun t : SignalTime T ↦ 3 + (1 + s) * Real.exp (-θ * (t : ℝ)))
        (by
          have ht : Continuous (fun t : SignalTime T ↦ (t : ℝ)) := continuous_subtype_val
          exact continuous_const.add (continuous_const.mul
            (Real.continuous_exp.comp (continuous_const.mul ht))))
    let M : Set (SignalSpace T) := perceptualSet f S Θ
    let x₀ : SignalSpace T := f 0 1
    let Φ : SignalSpace T → ℝ := fun x ↦
      x ⟨0, ⟨le_rfl, zero_le_one⟩⟩ - x ⟨1, ⟨zero_le_one, le_rfl⟩⟩
    let ν : Measure (ℝ × ℝ) := (volume.restrict S).prod (volume.restrict Θ)
    let μ : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi (Function.const ℕ ν)
    let Z : ℕ → (ℕ → ℝ × ℝ) → ℝ × ℝ := fun i ω ↦ ω i
    IsCompact M ∧
      IsUniformlyBoundedFamily f S Θ ∧
      IsUniformlyEquicontinuousFamily f S Θ ∧
      1 ≤ perceptualRadius M x₀ ∧
      UniformContinuousOn Φ M ∧
      (∃ (N : ℕ) (_ : 0 < N) (net : NeuralNetwork.ANN)
        (hin : net.inDim = N + 1) (hout : net.outDim = 1),
        ∀ x ∈ M,
          |Φ x - net.realizeEuclidScalar Real.logisticSigmoid hin hout
            (uniformGridEval zero_le_one N x)| < 1 / 10) ∧
      (IsIIDSample Z ν μ ∧
        ∀ᵐ ω ∂μ, Tendsto (empiricalRadius (fun i ↦ f (Z i ω).1 (Z i ω).2) x₀)
          atTop (𝓝 (perceptualRadius M x₀))) := by
  intro T S Θ f M x₀ Φ ν μ Z
  have hjoint : Continuous (fun q : (ℝ × ℝ) × SignalTime T ↦
      3 + (1 + q.1.1) * Real.exp (-q.1.2 * (q.2 : ℝ))) := by
    have hs : Continuous (fun q : (ℝ × ℝ) × SignalTime T ↦ q.1.1) :=
      continuous_fst.comp continuous_fst
    have hθ : Continuous (fun q : (ℝ × ℝ) × SignalTime T ↦ q.1.2) :=
      continuous_snd.comp continuous_fst
    have ht : Continuous (fun q : (ℝ × ℝ) × SignalTime T ↦ (q.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    exact continuous_const.add ((continuous_const.add hs).mul
      (Real.continuous_exp.comp (hθ.neg.mul ht)))
  have hf_cont : Continuous (Function.uncurry f) :=
    (ContinuousMap.curry (ContinuousMap.mk _ hjoint)).continuous
  have hM_comp : IsCompact M :=
    isCompact_perceptualSet_of_isCompact_of_continuousOn isCompact_Icc isCompact_Icc
      hf_cont.continuousOn
  obtain ⟨hbd, hequi⟩ := isUniformlyBounded_and_equicontinuous_of_isCompact_perceptualSet hM_comp
  have hx1_mem : f 1 1 ∈ M :=
    mem_perceptualSet_iff.mpr ⟨1, ⟨zero_le_one, le_rfl⟩, 1, ⟨le_rfl, by norm_num⟩, rfl⟩
  have hrad_ge : 1 ≤ perceptualRadius M x₀ := by
    have hle := norm_sub_le_perceptualRadius hM_comp.isBounded (x₀ := x₀) hx1_mem
    have ht0 : (f 1 1 - x₀) ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = 1 := by
      simp [f, x₀]
    have hnorm_ge : 1 ≤ ‖f 1 1 - x₀‖ := by
      have hpt := ContinuousMap.norm_coe_le_norm (f 1 1 - x₀) ⟨0, ⟨le_rfl, zero_le_one⟩⟩
      rw [ht0, Real.norm_eq_abs, abs_of_pos zero_lt_one] at hpt
      exact hpt
    exact le_trans hnorm_ge hle
  have hΦ_cont : Continuous Φ :=
    (continuous_eval_const (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : SignalTime T)).sub
      (continuous_eval_const (⟨1, ⟨zero_le_one, le_rfl⟩⟩ : SignalTime T))
  have hunifΦ : UniformContinuousOn Φ M :=
    uniformContinuousOn_of_isCompact hM_comp hΦ_cont.continuousOn
  obtain ⟨N, hNpos, net, hin, hout, _, hpt, _⟩ :=
    exists_universal_approx_logistic_ann_on_perceptualSet (T := T) zero_le_one hM_comp
      hΦ_cont.continuousOn (ε := 1 / 10) (by norm_num)
  have hprobS : IsProbabilityMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hprobΘ : IsProbabilityMeasure (volume.restrict Θ) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hprobν : IsProbabilityMeasure ν := inferInstance
  have hiid : IsIIDSample Z ν μ := isIIDSample_eval_infinitePi ν
  have hsupp_in : ν (S ×ˢ Θ)ᶜ = 0 := by
    have hsub : (S ×ˢ Θ)ᶜ ⊆ (Sᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Θᶜ) := by
      rintro ⟨s, θ⟩ hmem
      by_cases hs : s ∈ S
      · right
        exact ⟨Set.mem_univ s, fun hθ ↦ hmem ⟨hs, hθ⟩⟩
      · left
        exact ⟨hs, Set.mem_univ θ⟩
    have h1 : ν (Sᶜ ×ˢ Set.univ) = 0 := by
      rw [Measure.prod_prod]
      have hS0 : (volume.restrict S) Sᶜ = 0 := by
        rw [Measure.restrict_apply isClosed_Icc.measurableSet.compl, Set.compl_inter_self,
          measure_empty]
      simp [hS0]
    have h2 : ν (Set.univ ×ˢ Θᶜ) = 0 := by
      rw [Measure.prod_prod]
      have hΘ0 : (volume.restrict Θ) Θᶜ = 0 := by
        rw [Measure.restrict_apply isClosed_Icc.measurableSet.compl, Set.compl_inter_self,
          measure_empty]
      simp [hΘ0]
    exact le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans (by simp [h1, h2])))
      zero_le
  have hsupp_dense : S ×ˢ Θ ⊆ ν.support := by
    rintro ⟨s, θ⟩ ⟨hsS, hθΘ⟩
    rw [Measure.mem_support_iff_forall]
    intro U hU
    rw [mem_nhds_prod_iff] at hU
    rcases hU with ⟨V, hV, W, hW, hVW⟩
    have hVpos := measure_restrict_Icc_pos_of_mem_nhds zero_lt_one hsS
      (interior_mem_nhds.mpr hV)
    have hWpos := measure_restrict_Icc_pos_of_mem_nhds one_lt_two hθΘ
      (interior_mem_nhds.mpr hW)
    have hprod_pos : 0 < ν (interior V ×ˢ interior W) := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_pos hVpos.ne' hWpos.ne'
    exact lt_of_lt_of_le hprod_pos
      (measure_mono ((Set.prod_mono interior_subset interior_subset).trans hVW))
  have hae_mc := ae_tendsto_empiricalRadius_mc
    ⟨0, by norm_num⟩ ⟨1, by norm_num⟩
    isClosed_Icc.measurableSet isClosed_Icc.measurableSet
    hf_cont.continuousOn hM_comp.isBounded hiid hsupp_in hsupp_dense x₀
  exact ⟨hM_comp, hbd, hequi, hrad_ge, hunifΦ, ⟨N, hNpos, net, hin, hout, hpt⟩, hiid, hae_mc⟩

/-- Non-degenerate concrete instantiation of `BatteryParams`, `batteryParamBox`, `batterySignal`,
and `isCompact_batteryManifold` with positive perceptual radius `r ≥ 1.2 > 0`. -/
theorem batteryParamBox_nonempty_compact_witness :
    let lo : Fin 7 → ℝ := ![3.0, 2.5, 0.5, 0.2, 0.4, 0.1, 0.0]
    let hi : Fin 7 → ℝ := ![4.2, 2.8, 1.5, 0.8, 0.7, 0.5, 0.05]
    let Θ : Set BatteryParams := batteryParamBox lo hi
    let c : Fin 0 → BatteryParams → ℝ := Fin.elim0
    let ψ : Fin 0 → SignalSpace 1 := Fin.elim0
    let θ₀ : BatteryParams := ⟨3.0, 2.5, 0.5, 0.2, 0.4, 0.1, 0.0⟩
    let θ₁ : BatteryParams := ⟨4.2, 2.5, 0.5, 0.2, 0.4, 0.1, 0.0⟩
    θ₀ ∈ Θ ∧ θ₁ ∈ Θ ∧ IsCompact (batterySignal 1 c ψ '' Θ) ∧
      6 / 5 ≤ perceptualRadius (batterySignal 1 c ψ '' Θ) (batterySignal 1 c ψ θ₀) := by
  intro lo hi Θ c ψ θ₀ θ₁
  have hθ₀ : θ₀ ∈ Θ := by
    rw [mem_batteryParamBox_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      fin_cases i <;> norm_num [lo, hi, batteryParamsEquiv_apply, θ₀]
  have hθ₁ : θ₁ ∈ Θ := by
    rw [mem_batteryParamBox_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      fin_cases i <;> norm_num [lo, hi, batteryParamsEquiv_apply, θ₁]
  obtain ⟨hK, _⟩ := isCompact_batteryManifold 1 (isCompact_batteryParamBox lo hi)
    (c := c) (fun j ↦ Fin.elim0 j) ψ
  have hrad : 6 / 5 ≤ perceptualRadius (batterySignal 1 c ψ '' Θ) (batterySignal 1 c ψ θ₀) := by
    have hle := norm_sub_le_perceptualRadius hK.isBounded (x₀ := batterySignal 1 c ψ θ₀)
      ⟨θ₁, hθ₁, rfl⟩
    have hpt := ContinuousMap.norm_coe_le_norm
      (batterySignal 1 c ψ θ₁ - batterySignal 1 c ψ θ₀) ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    have hval : (batterySignal 1 c ψ θ₁ - batterySignal 1 c ψ θ₀)
        ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = 6 / 5 := by
      simp [batterySignal_apply, batteryNominalEnvelope_apply, basisPerturbation_apply, θ₀, θ₁]
      norm_num
    rw [hval, Real.norm_eq_abs, abs_of_pos (by norm_num)] at hpt
    exact hpt.trans hle
  exact ⟨hθ₀, hθ₁, hK, hrad⟩

/-- Non-degenerate concrete instantiation of `ElectromechanicalParams`, `HasOrderedTimes`,
`electromechanicalACSignal`, `rmsGridOp`, and `isCompact_electromechanicalRMSManifold` on
`[0, 1]`. -/
theorem electromechanical_orderedTimes_rms_witness :
    let θ₁ : ElectromechanicalParams :=
      ⟨0.1, 0.05, 1.0, 0.4, 0.6, 0.5, 2.0, 0.05, 0.1, 0.2, 0.3, 0.5, 0.7, 0.8, 50.0, 0.0⟩
    let θ₂ : ElectromechanicalParams :=
      ⟨0.1, 0.05, 2.0, 0.4, 0.6, 0.5, 2.0, 0.05, 0.1, 0.2, 0.3, 0.5, 0.7, 0.8, 50.0, 0.0⟩
    let Θ : Set ElectromechanicalParams := {θ₁, θ₂}
    θ₁ ≠ θ₂ ∧ (∀ θ ∈ Θ, θ.HasOrderedTimes 1) ∧
      IsCompact (rmsGridOp zero_le_one 4 (1 / 16) '' (electromechanicalACSignal 1 0 '' Θ)) := by
  intro θ₁ θ₂ Θ
  have hne : θ₁ ≠ θ₂ := by
    intro h
    have := congrArg ElectromechanicalParams.aPeak h
    norm_num [θ₁, θ₂] at this
  have hord₁ : θ₁.HasOrderedTimes 1 := by
    rw [ElectromechanicalParams.hasOrderedTimes_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  have hord₂ : θ₂.HasOrderedTimes 1 := by
    rw [ElectromechanicalParams.hasOrderedTimes_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  have hord : ∀ θ ∈ Θ, θ.HasOrderedTimes 1 := by
    rintro θ (rfl | rfl)
    · exact hord₁
    · exact hord₂
  have hΘ : IsCompact Θ := isCompact_singleton.insert θ₁
  exact ⟨hne, hord, isCompact_electromechanicalRMSManifold zero_le_one 4 (1 / 16) hΘ hord
    continuousOn_const⟩

/-- Non-degenerate concrete instantiation of `McSharryECGParams` and `GaussianECGParams`
compactness on `[0, 1]`. -/
theorem ecgManifolds_nondegenerate_witness :
    let m₁ : McSharryECGParams :=
      (![0.1, -0.15, 1.0, -0.25, 0.3], ![0.2, 0.38, 0.42, 0.46, 0.7], fun _ ↦ 0.04, 0)
    let m₂ : McSharryECGParams :=
      (![0.12, -0.15, 1.2, -0.25, 0.3], ![0.2, 0.38, 0.42, 0.46, 0.7], fun _ ↦ 0.04, 0)
    let g₁ : GaussianECGParams :=
      (![0.1, 1.0, 0.3], ![0.2, 0.42, 0.7], fun _ ↦ 0.04, 0.0, 0)
    let g₂ : GaussianECGParams :=
      (![0.1, 1.3, 0.3], ![0.2, 0.42, 0.7], fun _ ↦ 0.04, 0.0, 0)
    IsCompact (mcsharryECGSignal 1 (Fin.elim0 : Fin 0 → McSharryECGParams → ℝ) Fin.elim0 ''
        ({m₁, m₂} : Set McSharryECGParams)) ∧
      IsCompact (gaussianECGSignal 1 (Fin.elim0 : Fin 0 → GaussianECGParams → ℝ) Fin.elim0 ''
        ({g₁, g₂} : Set GaussianECGParams)) := by
  intro m₁ m₂ g₁ g₂
  have hm : IsCompact (mcsharryECGSignal 1 (Fin.elim0 : Fin 0 → McSharryECGParams → ℝ)
      Fin.elim0 '' ({m₁, m₂} : Set McSharryECGParams)) :=
    isCompact_mcsharryECGManifold 1 (isCompact_singleton.insert m₁)
      (by rintro k θ (rfl | rfl) <;> norm_num [m₁, m₂]) (fun j ↦ Fin.elim0 j) Fin.elim0
  have hg : IsCompact (gaussianECGSignal 1 (Fin.elim0 : Fin 0 → GaussianECGParams → ℝ)
      Fin.elim0 '' ({g₁, g₂} : Set GaussianECGParams)) :=
    isCompact_gaussianECGManifold 1 (isCompact_singleton.insert g₁)
      (by rintro k θ (rfl | rfl) <;> norm_num [g₁, g₂]) (fun j ↦ Fin.elim0 j) Fin.elim0
  exact ⟨hm, hg⟩

end Papers.arxiv_2512_05089

end
