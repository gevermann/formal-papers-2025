module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Bonafini, Giulia Cavagnari, Antonio
   Marigonda, "Optimal control for multiagent systems with simultaneous aggregation",
   arXiv:2503.09168, https://arxiv.org/abs/2503.09168v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09168.Defs
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prokhorov
import Papers.arxiv_2503_09168.SobolevPaths
import Papers.arxiv_2503_09168.WeakSelector
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence
import TauCeti.Topology.ContinuousMap.Ascoli
import TauCeti.Topology.Instances.ENNReal

/-!
# Section 3 (Part 2b): Existence of Minimizers for the Multiagent Variational Problem

This module formalizes Theorem 3.6 (Existence of minimizers) of Mauro Bonafini, Giulia Cavagnari,
and Antonio Marigonda, *"Optimal control for multiagent systems with simultaneous aggregation"*
(`arXiv:2503.09168v1`), together with its linear-growth corollary and a non-trivial non-vacuity
witness.

## Main declarations

- `Papers.arxiv_2503_09168.thm_existence_minimizers`: Theorem 3.6 (existence of minimizers on
  $\boldsymbol{S}_{[0,T]}(\mu)$ under uniform $L^q$-derivative bounds and $W_2$-compactness).
- `Papers.arxiv_2503_09168.thm_existence_minimizers_of_growth`: linear-growth corollary of
  Theorem 3.6 for $q = 2$ via Gronwall's inequality.
- `Papers.arxiv_2503_09168.nonvacuous_thm_existence_minimizers`: concrete non-trivial joint
  non-vacuity witness for Theorem 3.6 on $[0, 1]$ with a two-point initial distribution and
  set-valued velocity bound.
-/

public section

namespace Papers.arxiv_2503_09168

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set Bornology
open scoped ENNReal NNReal Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev PathProba (a b : ℝ) (d : ℕ) := ProbabilityMeasure (PathSpace a b d)

/-! ## Theorem 3.6: Existence of Minimizers -/

/-- **Theorem 3.6** (`main.tex:314–319`, inside `\label{sec:existence-opt}`):
Given $T > 0$, $\mu \in \mathscr{P}_2(\mathbb{R}^d)$, admissible costs $G, L$ and weights
$\psi, \phi$, $q \in (1, \infty)$ such that
$\boldsymbol{S}_{[0,T]}(\mu) \subseteq \mathscr{P}_2(\Gamma_{[0,T]})$ is nonempty, $W_2$-compact,
and admits a uniform $L^q$-bound on agent velocities, there exists an optimal multiagent plan
$\boldsymbol{\eta}^* \in \boldsymbol{S}_{[0,T]}(\mu)$ solving $(P)$. -/
theorem thm_existence_minimizers (T : ℝ) (hT : 0 < T) {d : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq_gt : 1 < q) (hq_top : q ≠ ⊤)
    (F : Set.Icc 0 T → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)))
    (ψ phi : ℝ → ℝ≥0∞) (hψ : IsAdmissibleWeight ψ) (hphi : IsAdmissibleWeight phi)
    (L : Set.Icc 0 T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (hL : IsAdmissibleRunningCost 0 T d L)
    (G : EuclideanSpace ℝ (Fin d) × ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (hG : IsAdmissibleFinalCost d G) (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)))
    (hS_ne : (liftedSolutions 0 T hT.le F μ).Nonempty)
    (hS_fin : ∀ η ∈ liftedSolutions 0 T hT.le F μ,
      TauCeti.HasFiniteMoment 2 (η : Measure (PathSpace 0 T d)))
    (hS_cpt : IsCompact {w : TauCeti.WassersteinSpace 2 (PathSpace 0 T d) |
      (w : ProbabilityMeasure (PathSpace 0 T d)) ∈ liftedSolutions 0 T hT.le F μ})
    (hS_bound : ∃ C : ℝ, ∀ η ∈ liftedSolutions 0 T hT.le F μ,
      ∫⁻ γ : PathSpace 0 T d, (∫⁻ t in Set.Icc 0 T, if ht : t ∈ Set.Icc 0 T then
        ENNReal.ofReal (‖derivEval 0 T hT.le ⟨t, ht⟩ γ‖ ^ q.toReal) else 0)
        ∂(η : Measure (PathSpace 0 T d)) ≤ ENNReal.ofReal C) :
    ∃ η_opt : ProbabilityMeasure (PathSpace 0 T d),
      IsOptimalMultiagentPlan T hT.le F ψ phi L G μ η_opt := by
  let S := liftedSolutions 0 T hT.le F μ
  let m : ℝ≥0∞ := ⨅ η ∈ S, totalCost 0 T hT.le ψ phi L G η
  by_cases hm : m = ⊤
  · obtain ⟨η₀, hη₀⟩ := hS_ne
    refine ⟨η₀, (isOptimalMultiagentPlan_iff T hT.le F ψ phi L G μ η₀).mpr ⟨hη₀, fun η hη ↦ ?_⟩⟩
    have hm_le : m ≤ totalCost 0 T hT.le ψ phi L G η := iInf₂_le η hη
    rw [hm, top_le_iff] at hm_le; rw [hm_le]; exact le_top
  · have h_ex : ∀ n : ℕ, ∃ η ∈ S, totalCost 0 T hT.le ψ phi L G η ≤ m + 1 / ((n : ℝ≥0∞) + 1) := by
      intro n
      rcases iInf_lt_iff.mp (ENNReal.lt_add_right hm (by simp : 1 / ((n : ℝ≥0∞) + 1) ≠ 0))
        with ⟨η, h_lt'⟩
      rcases iInf_lt_iff.mp h_lt' with ⟨hη, h_cost⟩; exact ⟨η, hη, h_cost.le⟩
    choose η_seq hη_mem hη_cost using h_ex
    let w_seq : ℕ → TauCeti.WassersteinSpace 2 (PathSpace 0 T d) :=
      fun n ↦ TauCeti.WassersteinSpace.mk (η_seq n) (hS_fin (η_seq n) (hη_mem n))
    obtain ⟨w_opt, hw_opt_S, σ, hσ_mono, hw_lim⟩ := hS_cpt.isSeqCompact (x := w_seq) fun n ↦ by
      change (w_seq n : PathProba 0 T d) ∈ S; rw [TauCeti.WassersteinSpace.coe_mk]; exact hη_mem n
    let η_opt : PathProba 0 T d := w_opt
    let η_sub : ℕ → PathProba 0 T d := fun n ↦ η_seq (σ n)
    have hη_lim : Tendsto η_sub atTop (𝓝 η_opt) := by
      simpa only [Function.comp_def, η_sub, η_opt, w_seq, TauCeti.WassersteinSpace.coe_mk] using
        (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.tendsto w_opt).comp hw_lim
    obtain ⟨C, hC⟩ := hS_bound
    let C₀ : ℝ := max C 1
    have h_bd : ∀ n, ∫⁻ γ : PathSpace 0 T d, (∫⁻ t in Set.Icc 0 T, if ht : t ∈ Set.Icc 0 T then
        ENNReal.ofReal (‖derivEval 0 T hT.le ⟨t, ht⟩ γ‖ ^ q.toReal) else 0)
        ∂(η_sub n : Measure (PathSpace 0 T d)) ≤ ENNReal.ofReal C₀ :=
      fun n ↦ (hC (η_sub n) (hη_mem (σ n))).trans (ENNReal.ofReal_le_ofReal (le_max_left C 1))
    let _ : Fact (0 < T) := ⟨hT⟩
    let I_opt : PathSpace 0 T d → ℝ≥0∞ := fun u ↦
      ∫⁻ t in Set.Icc 0 T, if ht : t ∈ Set.Icc 0 T then
        ψ (multiplicity 0 T ⟨t, ht⟩ (u ⟨t, ht⟩) η_opt) *
          L ⟨t, ht⟩ (u ⟨t, ht⟩) (derivEval 0 T hT.le ⟨t, ht⟩ u)
            (evalPushforward 0 T ⟨t, ht⟩ η_opt) else 0
    have hI_meas : Measurable I_opt :=
      measurable_runningCost_integrand 0 T hT.le ψ hψ L hL η_opt
    have h_fin_lsc := isSeqLowerSemicontinuous_finalCost 0 T hT.le phi hphi G hG
    have h_run_sub : ∀ k : ℕ, ∃ (ν : Measure (PathSpace 0 T d)),
        ν ≤ (η_opt : Measure (PathSpace 0 T d)) ∧
        1 - ENNReal.ofReal C₀ / ENNReal.ofReal (((k : ℝ) + 1) ^ q.toReal) ≤ ν Set.univ ∧
        ∫⁻ u, I_opt u ∂ν + finalCost 0 T hT.le phi G η_opt ≤ m := fun k ↦ by
      obtain ⟨ν, φ, hφ_mono, hν_le, hν_mass, hν_run⟩ :=
        runningCost_subseq_liminf_le hq_gt hq_top F ψ hψ L hL μ hη_lim
          (fun n ↦ hη_mem (σ n)) h_bd (by positivity : (0 : ℝ) < (k : ℝ) + 1)
      have h_fin := isSeqLowerSemicontinuous_iff.mp h_fin_lsc (hη_lim.comp hφ_mono.tendsto_atTop)
      have h_tot_lim : liminf (fun j ↦ totalCost 0 T hT.le ψ phi L G (η_sub (φ j))) atTop ≤ m := by
        refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
        obtain ⟨N, hN⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_pos.mpr hε).ne'
        refine Filter.liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
        rcases (hb.and (Filter.eventually_ge_atTop N)).exists with ⟨j, hbj, hjN⟩
        have hj_le : (N : ℝ≥0∞) ≤ (σ (φ j) : ℝ≥0∞) + 1 := by
          exact_mod_cast hjN.trans ((hφ_mono.id_le j).trans
            ((hσ_mono.id_le (φ j)).trans (Nat.le_succ _)))
        have h_step : 1 / ((σ (φ j) : ℝ≥0∞) + 1) ≤ (ε : ℝ≥0∞) := by
          rw [one_div]; exact (ENNReal.inv_le_inv.mpr hj_le).trans hN.le
        exact hbj.trans ((hη_cost (σ (φ j))).trans (by gcongr))
      simp_rw [totalCost_def] at h_tot_lim
      exact ⟨ν, hν_le, hν_mass, (add_le_add hν_run h_fin).trans
        ((ENNReal.le_liminf_add _ _).trans h_tot_lim)⟩
    choose ν hν_le hν_mass hν_cost using h_run_sub
    have h_trunc : ∀ M : ℕ,
        ∫⁻ u, min (M : ℝ≥0∞) (I_opt u) ∂(η_opt : Measure (PathSpace 0 T d)) +
          finalCost 0 T hT.le phi G η_opt ≤ m := fun M ↦ by
      let g : PathSpace 0 T d → ℝ≥0∞ := fun u ↦ min (M : ℝ≥0∞) (I_opt u)
      have hg_meas : Measurable g := measurable_const.min hI_meas
      have h_eq : (fun u ↦ (M : ℝ≥0∞) - g u + g u) = fun _ ↦ (M : ℝ≥0∞) :=
        funext fun u ↦ tsub_add_cancel_of_le (min_le_left _ _)
      have h_step : ∀ k : ℕ,
          (M : ℝ≥0∞) * (1 - ENNReal.ofReal C₀ / ENNReal.ofReal (((k : ℝ) + 1) ^ q.toReal)) +
            (∫⁻ u, g u ∂(η_opt : Measure (PathSpace 0 T d)) +
              finalCost 0 T hT.le phi G η_opt) ≤ (M : ℝ≥0∞) + m := fun k ↦ by
        have h1 : (M : ℝ≥0∞) * ν k Set.univ = ∫⁻ u, ((M : ℝ≥0∞) - g u) ∂ν k + ∫⁻ u, g u ∂ν k := by
          rw [← lintegral_add_right _ hg_meas, h_eq, lintegral_const]
        have h2 : (M : ℝ≥0∞) = ∫⁻ u, ((M : ℝ≥0∞) - g u) ∂(η_opt : Measure (PathSpace 0 T d)) +
            ∫⁻ u, g u ∂(η_opt : Measure (PathSpace 0 T d)) := by
          rw [← lintegral_add_right _ hg_meas, h_eq, lintegral_const, measure_univ, mul_one]
        have h3 : ∫⁻ u, ((M : ℝ≥0∞) - g u) ∂ν k ≤
            ∫⁻ u, ((M : ℝ≥0∞) - g u) ∂(η_opt : Measure (PathSpace 0 T d)) :=
          lintegral_mono' (hν_le k) le_rfl
        have h4 : ∫⁻ u, g u ∂ν k ≤ ∫⁻ u, I_opt u ∂ν k := lintegral_mono fun _ ↦ min_le_right _ _
        calc (M : ℝ≥0∞) * (1 - ENNReal.ofReal C₀ / ENNReal.ofReal (((k : ℝ) + 1) ^ q.toReal)) +
              (∫⁻ u, g u ∂(η_opt : Measure _) + finalCost 0 T hT.le phi G η_opt)
            ≤ (M : ℝ≥0∞) * ν k Set.univ +
              (∫⁻ u, g u ∂(η_opt : Measure _) + finalCost 0 T hT.le phi G η_opt) := by
                gcongr; exact hν_mass k
          _ = ∫⁻ u, ((M : ℝ≥0∞) - g u) ∂ν k + ∫⁻ u, g u ∂(η_opt : Measure _) +
                (∫⁻ u, g u ∂ν k + finalCost 0 T hT.le phi G η_opt) := by rw [h1]; abel
          _ ≤ (∫⁻ u, ((M : ℝ≥0∞) - g u) ∂(η_opt : Measure _) +
                ∫⁻ u, g u ∂(η_opt : Measure _)) +
                (∫⁻ u, I_opt u ∂ν k + finalCost 0 T hT.le phi G η_opt) := by gcongr
          _ ≤ (M : ℝ≥0∞) + m := by rw [← h2]; gcongr; exact hν_cost k
      have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq_top
      have h_pow : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ q.toReal) atTop atTop :=
        (tendsto_rpow_atTop hq_pos).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h_div : Tendsto (fun k : ℕ ↦
          ENNReal.ofReal C₀ / ENNReal.ofReal (((k : ℝ) + 1) ^ q.toReal)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.div_top] using ENNReal.Tendsto.const_div
          (ENNReal.tendsto_ofReal_atTop.comp h_pow) (Or.inr ENNReal.ofReal_ne_top)
      have h_eps_tend : Tendsto (fun k : ℕ ↦
          (M : ℝ≥0∞) * (1 - ENNReal.ofReal C₀ / ENNReal.ofReal (((k : ℝ) + 1) ^ q.toReal)))
          atTop (𝓝 (M : ℝ≥0∞)) := by
        simpa only [tsub_zero, mul_one] using ENNReal.Tendsto.const_mul
          (ENNReal.Tendsto.sub (f := atTop) (tendsto_const_nhds (x := (1 : ℝ≥0∞))) h_div
            (Or.inl ENNReal.one_ne_top))
          (Or.inr (ENNReal.natCast_ne_top M))
      exact (ENNReal.add_le_add_iff_left (ENNReal.natCast_ne_top M)).mp
        (le_of_tendsto (h_eps_tend.add tendsto_const_nhds) (Filter.Eventually.of_forall h_step))
    have h_sup_run : runningCost 0 T hT.le ψ L η_opt =
        ⨆ M : ℕ, ∫⁻ u, min (M : ℝ≥0∞) (I_opt u) ∂(η_opt : Measure (PathSpace 0 T d)) := by
      have h_eq : (fun u ↦ ⨆ M : ℕ, min (M : ℝ≥0∞) (I_opt u)) = I_opt := by
        funext u; refine le_antisymm (iSup_le fun _ ↦ min_le_right _ _) ?_
        by_cases hI : I_opt u = ⊤
        · rw [hI]; refine eq_top_iff.mp (iSup_eq_top.mpr fun b hb ↦ ?_)
          obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hb.ne; exact ⟨M, by simpa [hI] using hM⟩
        · obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hI; exact le_iSup_of_le M (le_min hM.le le_rfl)
      rw [runningCost_def]; change ∫⁻ u, I_opt u ∂_ = _
      nth_rw 1 [← h_eq]
      exact lintegral_iSup (fun M ↦ measurable_const.min hI_meas)
        (fun _ _ h u ↦ min_le_min (Nat.cast_le.mpr h) le_rfl)
    have h_tot_le : totalCost 0 T hT.le ψ phi L G η_opt ≤ m := by
      rw [totalCost_def, h_sup_run, ENNReal.iSup_add]; exact iSup_le h_trunc
    refine ⟨η_opt, (isOptimalMultiagentPlan_iff T hT.le F ψ phi L G μ η_opt).mpr
      ⟨hw_opt_S, fun η hη ↦ h_tot_le.trans (iInf₂_le η hη)⟩⟩

/-! ## Linear-Growth Corollary via Gronwall's Inequality ($q = 2$) -/

private theorem cauchySchwarz_Ioc_norm {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : IntegrableOn (fun s ↦ f s ^ 2) (Set.Ioc 0 t) volume)
    (hf1 : IntegrableOn f (Set.Ioc 0 t) volume) :
    (∫ s in Set.Ioc 0 t, f s) ^ 2 ≤ t * ∫ s in Set.Ioc 0 t, f s ^ 2 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  let a : ℝ := ∫ s in Set.Ioc 0 t, f s
  let b : ℝ := ∫ s in Set.Ioc 0 t, f s ^ 2
  have h_nonneg : 0 ≤ ∫ s in Set.Ioc 0 t, (t * f s - a) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun s _ ↦ sq_nonneg _
  have h_expand :
      ∫ s in Set.Ioc 0 t, (t * f s - a) ^ 2 = t ^ 2 * b - 2 * t * a ^ 2 + a ^ 2 * t := by
    have h1 : (fun s ↦ (t * f s - a) ^ 2) =
        fun s ↦ t ^ 2 * f s ^ 2 + ((-2 * t * a) * f s + a ^ 2) := funext fun s ↦ by ring
    have hint23 : IntegrableOn (fun s ↦ (-2 * t * a) * f s + a ^ 2) (Set.Ioc 0 t) volume :=
      (hf1.const_mul _).add (integrableOn_const (by simp))
    rw [h1, integral_add (hf.const_mul _) hint23, integral_add (hf1.const_mul _)
      (integrableOn_const (by simp)), integral_const_mul, integral_const_mul, setIntegral_const,
      Real.volume_real_Ioc_of_le ht, sub_zero, smul_eq_mul, mul_comm t (a ^ 2)]
    change t ^ 2 * b + (-2 * t * a * a + a ^ 2 * t) = _; ring
  rw [h_expand] at h_nonneg
  linarith [nonneg_of_mul_nonneg_right (by linarith : 0 ≤ t * (t * b - a ^ 2)) ht_pos]

/-- **Linear-growth corollary of Theorem 3.6**:
Under linear velocity growth $\|v\| \le C_g (1 + \|x\| + (\int \|y\|^2\,\mathrm{d}\theta)^{1/2})$,
any nonempty, second-moment-bounded, $W_2$-compact solution family $\boldsymbol{S}_{[0,T]}(\mu)$
admits a uniform $L^2$-derivative bound via Gronwall's inequality, hence an optimal multiagent plan
for $(P)$. -/
theorem thm_existence_minimizers_of_growth (T : ℝ) (hT : 0 < T) {d : ℕ}
    (F : Set.Icc 0 T → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)))
    (ψ phi : ℝ → ℝ≥0∞) (hψ : IsAdmissibleWeight ψ) (hphi : IsAdmissibleWeight phi)
    (L : Set.Icc 0 T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (hL : IsAdmissibleRunningCost 0 T d L)
    (G : EuclideanSpace ℝ (Fin d) × ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (hG : IsAdmissibleFinalCost d G) (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)))
    (C_g : ℝ) (hC_g : 0 ≤ C_g)
    (h_growth : ∀ (t : Set.Icc 0 T) (x : EuclideanSpace ℝ (Fin d))
      (θ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)),
      v ∈ F t x θ →
        ‖v‖ ≤ C_g * (1 + ‖x‖ +
          (∫ y, ‖y‖ ^ 2 ∂((θ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
            Measure (EuclideanSpace ℝ (Fin d)))) ^ (1 / 2 : ℝ)))
    (hS_ne : (liftedSolutions 0 T hT.le F μ).Nonempty)
    (hS_fin : ∀ η ∈ liftedSolutions 0 T hT.le F μ,
      TauCeti.HasFiniteMoment 2 (η : Measure (PathSpace 0 T d)))
    (hS_cpt : IsCompact {w : TauCeti.WassersteinSpace 2 (PathSpace 0 T d) |
      (w : ProbabilityMeasure (PathSpace 0 T d)) ∈ liftedSolutions 0 T hT.le F μ}) :
    ∃ η_opt : ProbabilityMeasure (PathSpace 0 T d),
      IsOptimalMultiagentPlan T hT.le F ψ phi L G μ η_opt := by
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let M₀ : ℝ := ∫ y : Euc d, ‖y‖ ^ 2 ∂((μ : ProbabilityMeasure (Euc d)) : Measure (Euc d))
  let B_M : ℝ := (2 * M₀ + 6 * T ^ 2 * C_g ^ 2) * Real.exp (12 * T * C_g ^ 2 * T)
  let C_bd : ℝ := T * (3 * C_g ^ 2 * (1 + 2 * B_M))
  refine thm_existence_minimizers T hT (q := 2) (by norm_num) (by norm_num)
    F ψ phi hψ hphi L hL G hG μ hS_ne hS_fin hS_cpt ⟨C_bd, fun η hη ↦ ?_⟩
  have h_ext_cont := continuous_uncurry_extendCurve hT.le (d := d)
  have hint_dist : Integrable (fun γ : PathSpace 0 T d ↦ ‖γ‖ ^ 2)
      (η : Measure (PathSpace 0 T d)) := by
    have h := TauCeti.WassersteinSpace.integrable_dist_rpow
      (TauCeti.WassersteinSpace.mk η (hS_fin η hη)) 0
    rw [TauCeti.WassersteinSpace.coe_mk] at h
    simpa only [dist_zero_right, ENNReal.toReal_ofNat, Real.rpow_two] using h
  let M₂ : ℝ → ℝ := fun t ↦ ∫ γ : PathSpace 0 T d, ‖extendCurve 0 T hT.le γ t‖ ^ 2
    ∂(η : Measure (PathSpace 0 T d))
  have h_ext_sq_le : ∀ (t : ℝ) (γ : PathSpace 0 T d),
      ‖‖extendCurve 0 T hT.le γ t‖ ^ 2‖ ≤ ‖γ‖ ^ 2 := fun t γ ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _), extendCurve_def]
    exact sq_le_sq' (by linarith [norm_nonneg (γ (Set.projIcc 0 T hT.le t)),
      ContinuousMap.norm_coe_le_norm γ (Set.projIcc 0 T hT.le t)])
      (ContinuousMap.norm_coe_le_norm γ _)
  have hM₂_cont : Continuous M₂ :=
    continuous_of_dominated (F := fun t γ ↦ ‖extendCurve 0 T hT.le γ t‖ ^ 2)
      (bound := fun γ ↦ ‖γ‖ ^ 2)
      (fun t ↦ ((continuous_norm.pow 2).comp
        (h_ext_cont.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
      (fun t ↦ Filter.Eventually.of_forall (h_ext_sq_le t)) hint_dist
      (Filter.Eventually.of_forall fun γ ↦ (continuous_extendCurve 0 T hT.le γ).norm.pow 2)
  have hM₂_nonneg : ∀ t, 0 ≤ M₂ t := fun t ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hM₂_eval : ∀ t : Set.Icc 0 T,
      ∫ y : Euc d, ‖y‖ ^ 2 ∂((evalPushforward 0 T t η : ProbabilityMeasure (Euc d)) :
        Measure (Euc d)) = M₂ (t : ℝ) := fun t ↦ by
    rw [evalPushforward_toMeasure, integral_map (measurable_evalMap 0 T d t).aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun y : Euc d ↦ ‖y‖ ^ 2) _)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun γ ↦ by
      dsimp only; rw [evalMap_apply, extendCurve_coe])
  have hM₀_eq : M₂ 0 = M₀ := by
    have h0 := hM₂_eval ⟨0, Set.left_mem_Icc.mpr hT.le⟩
    rw [evalPushforward_initial_of_mem_liftedSolutions hη] at h0; exact h0.symm
  have hint_ext : ∀ t : ℝ, Integrable (fun γ : PathSpace 0 T d ↦ ‖extendCurve 0 T hT.le γ t‖ ^ 2)
      (η : Measure (PathSpace 0 T d)) := fun t ↦
    hint_dist.mono' (((continuous_norm.pow 2).comp
      (h_ext_cont.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
      (Filter.Eventually.of_forall (h_ext_sq_le t))
  let hfin := hasFiniteMoment_evalPushforward_of_mem_liftedSolutions hη
  have hae_sol := liftedSolutions_subset_ae hη hfin
  have hae_deriv_bd : ∀ᵐ γ ∂(η : Measure (PathSpace 0 T d)),
      ∀ᵐ s ∂volume.restrict (Set.Icc 0 T),
        ‖deriv (extendCurve 0 T hT.le γ) s‖ ^ 2 ≤
          3 * C_g ^ 2 * (1 + ‖extendCurve 0 T hT.le γ s‖ ^ 2 + M₂ s) := by
    filter_upwards [hae_sol] with γ hγ
    rw [mem_trajectorySolutions_iff] at hγ
    filter_upwards [hγ.2.2, ae_Ioo_restrict_Icc] with s hsF hs_oo
    have hs_cc : s ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self hs_oo
    have h_gr := h_growth ⟨s, hs_cc⟩ (γ ⟨s, hs_cc⟩)
      (TauCeti.WassersteinSpace.mk (evalPushforward 0 T ⟨s, hs_cc⟩ η) (hfin ⟨s, hs_cc⟩))
      (derivEval 0 T hT.le ⟨s, hs_cc⟩ γ) (hsF hs_cc)
    rw [TauCeti.WassersteinSpace.coe_mk, hM₂_eval ⟨s, hs_cc⟩, ← Real.sqrt_eq_rpow] at h_gr
    have h_deriv_eq : deriv (extendCurve 0 T hT.le γ) s = derivEval 0 T hT.le ⟨s, hs_cc⟩ γ := by
      rw [derivEval_def, derivWithin_of_mem_nhds (Icc_mem_nhds hs_oo.1 hs_oo.2)]
    rw [h_deriv_eq, extendCurve_of_mem 0 T hT.le γ hs_cc]
    have h_pos_rhs : 0 ≤ C_g * (1 + ‖γ ⟨s, hs_cc⟩‖ + √(M₂ s)) :=
      mul_nonneg hC_g (by positivity)
    have h_sq : ‖derivEval 0 T hT.le ⟨s, hs_cc⟩ γ‖ ^ 2 ≤
        (C_g * (1 + ‖γ ⟨s, hs_cc⟩‖ + √(M₂ s))) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (derivEval 0 T hT.le ⟨s, hs_cc⟩ γ)]) h_gr
    have h_3 : (1 + ‖γ ⟨s, hs_cc⟩‖ + √(M₂ s)) ^ 2 ≤ 3 * (1 + ‖γ ⟨s, hs_cc⟩‖ ^ 2 + M₂ s) := by
      have hsq : √(M₂ s) ^ 2 = M₂ s := Real.sq_sqrt (hM₂_nonneg s)
      nlinarith [sq_nonneg (1 - ‖γ ⟨s, hs_cc⟩‖), sq_nonneg (‖γ ⟨s, hs_cc⟩‖ - √(M₂ s)),
        sq_nonneg (√(M₂ s) - 1)]
    have h_mul := mul_pow C_g (1 + ‖γ ⟨s, hs_cc⟩‖ + √(M₂ s)) 2
    nlinarith [sq_nonneg C_g]
  have hM₂_gronwall : ∀ t ∈ Set.Icc 0 T,
      M₂ t ≤ (2 * M₀ + 6 * T ^ 2 * C_g ^ 2) + (12 * T * C_g ^ 2) * ∫ s in 0..t, M₂ s := by
    intro t ht
    have h_ae_pt : ∀ᵐ γ ∂(η : Measure (PathSpace 0 T d)),
        ‖extendCurve 0 T hT.le γ t‖ ^ 2 ≤ 2 * ‖extendCurve 0 T hT.le γ 0‖ ^ 2 +
          (6 * T * C_g ^ 2) * ∫ s in Set.Ioc 0 t,
            (1 + ‖extendCurve 0 T hT.le γ s‖ ^ 2 + M₂ s) ∂volume := by
      filter_upwards [hae_sol, hae_deriv_bd] with γ hγ hγ_bd
      rw [mem_trajectorySolutions_iff] at hγ
      have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 T := by
        rw [Set.uIcc_of_le hT.le, Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc le_rfl ht.2
      have hFTC := (hγ.1.mono hsub).integral_deriv_eq_sub_of_finiteDimensional
      have hint_norm_Ioc : IntegrableOn (fun s ↦ ‖deriv (extendCurve 0 T hT.le γ) s‖)
          (Set.Ioc 0 t) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
          ((hγ.1.mono hsub).intervalIntegrable_deriv_of_finiteDimensional).norm
      have h_sub_Icc : Set.Ioc 0 t ⊆ Set.Icc 0 T := fun s hs ↦ ⟨hs.1.le, hs.2.trans ht.2⟩
      have h_bd_Ioc := ae_restrict_of_ae_restrict_of_subset h_sub_Icc hγ_bd
      have h_rhs_int : IntegrableOn (fun s ↦ 3 * C_g ^ 2 * (1 + ‖extendCurve 0 T hT.le γ s‖ ^ 2 +
          M₂ s)) (Set.Ioc 0 t) volume :=
        (ContinuousOn.integrableOn_Icc ((continuous_const.mul ((continuous_const.add
          ((continuous_extendCurve 0 T hT.le γ).norm.pow 2)).add
            hM₂_cont)).continuousOn)).mono_set h_sub_Icc
      have h_sq_int : IntegrableOn (fun s ↦ ‖deriv (extendCurve 0 T hT.le γ) s‖ ^ 2)
          (Set.Ioc 0 t) volume :=
        Integrable.mono' h_rhs_int
          ((measurable_deriv (extendCurve 0 T hT.le γ)).norm.pow_const 2).aestronglyMeasurable
          (h_bd_Ioc.mono fun s hs ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hs)
      have h_norm_le : ‖extendCurve 0 T hT.le γ t‖ ≤ ‖extendCurve 0 T hT.le γ 0‖ +
          ∫ s in Set.Ioc 0 t, ‖deriv (extendCurve 0 T hT.le γ) s‖ := by
        have h1 : extendCurve 0 T hT.le γ t =
            extendCurve 0 T hT.le γ 0 + ∫ s in 0..t, deriv (extendCurve 0 T hT.le γ) s := by
          rw [hFTC]; abel
        calc ‖extendCurve 0 T hT.le γ t‖
            ≤ ‖extendCurve 0 T hT.le γ 0‖ +
                ‖∫ s in 0..t, deriv (extendCurve 0 T hT.le γ) s‖ := by
                  rw [h1]; exact norm_add_le _ _
          _ ≤ ‖extendCurve 0 T hT.le γ 0‖ +
                ∫ s in Set.Ioc 0 t, ‖deriv (extendCurve 0 T hT.le γ) s‖ := by
              rw [← intervalIntegral.integral_of_le ht.1]
              gcongr; exact intervalIntegral.norm_integral_le_integral_norm ht.1
      have h_cs := cauchySchwarz_Ioc_norm ht.1 h_sq_int hint_norm_Ioc
      have h_int_mono : ∫ s in Set.Ioc 0 t, ‖deriv (extendCurve 0 T hT.le γ) s‖ ^ 2 ≤
          3 * C_g ^ 2 * ∫ s in Set.Ioc 0 t, (1 + ‖extendCurve 0 T hT.le γ s‖ ^ 2 + M₂ s) := by
        rw [← integral_const_mul]; exact setIntegral_mono_ae_restrict h_sq_int h_rhs_int h_bd_Ioc
      have h_ab := sq_nonneg (‖extendCurve 0 T hT.le γ 0‖ -
        ∫ s in Set.Ioc 0 t, ‖deriv (extendCurve 0 T hT.le γ) s‖)
      have h_sq_le : ‖extendCurve 0 T hT.le γ t‖ ^ 2 ≤ (‖extendCurve 0 T hT.le γ 0‖ +
          ∫ s in Set.Ioc 0 t, ‖deriv (extendCurve 0 T hT.le γ) s‖) ^ 2 := by
        have hint_nn : 0 ≤ ∫ s in Set.Ioc 0 t, ‖deriv (extendCurve 0 T hT.le γ) s‖ :=
          setIntegral_nonneg measurableSet_Ioc fun s _ ↦ norm_nonneg _
        refine sq_le_sq' ?_ h_norm_le
        linarith [norm_nonneg (extendCurve 0 T hT.le γ t), norm_nonneg (extendCurve 0 T hT.le γ 0),
          hint_nn]
      have h_t_le := mul_le_mul ht.2 h_int_mono
        (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _) hT.le
      linarith
    let μ_t : Measure ℝ := volume.restrict (Set.Ioc 0 t)
    have : IsFiniteMeasure μ_t := isFiniteMeasure_restrict.mpr (by simp)
    let G_prod : PathSpace 0 T d × ℝ → ℝ :=
      fun p ↦ 1 + ‖extendCurve 0 T hT.le p.1 p.2‖ ^ 2 + M₂ p.2
    have hG_int : Integrable G_prod ((η : Measure (PathSpace 0 T d)).prod μ_t) := by
      refine (((integrable_const 1).add (MeasureTheory.Integrable.comp_fst hint_dist μ_t)).add
        (MeasureTheory.Integrable.comp_snd (hM₂_cont.continuousOn.integrableOn_Icc.mono_set
          (show Set.Ioc 0 t ⊆ Set.Icc 0 T from fun s hs ↦ ⟨hs.1.le, hs.2.trans ht.2⟩))
          (η : Measure (PathSpace 0 T d)))).mono'
        (((continuous_const.add (h_ext_cont.norm.pow 2)).add
          (hM₂_cont.comp continuous_snd)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ⟨γ, s⟩ ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity [hM₂_nonneg s])]
      have h_le := h_ext_sq_le s γ
      rw [Real.norm_of_nonneg (sq_nonneg _)] at h_le
      simp only [Pi.add_apply, G_prod]; linarith
    have h_int_mono : M₂ t ≤ 2 * M₂ 0 + 6 * T * C_g ^ 2 *
        ∫ γ, (∫ s, G_prod (γ, s) ∂μ_t) ∂(η : Measure (PathSpace 0 T d)) := by
      have h_le := integral_mono_ae (hint_ext t) (((hint_ext 0).const_mul 2).add
        ((MeasureTheory.Integrable.integral_prod_left hG_int).const_mul _)) h_ae_pt
      refine h_le.trans_eq ?_
      change ∫ γ, (2 * ‖extendCurve 0 T hT.le γ 0‖ ^ 2 +
          6 * T * C_g ^ 2 * ∫ s, G_prod (γ, s) ∂μ_t) ∂(η : Measure (PathSpace 0 T d)) = _
      rw [integral_add ((hint_ext 0).const_mul 2)
        ((MeasureTheory.Integrable.integral_prod_left hG_int).const_mul _),
        integral_const_mul, integral_const_mul]
    rw [MeasureTheory.integral_integral_swap hG_int] at h_int_mono
    have h_swap_eq : ∫ s, (∫ γ, G_prod (γ, s) ∂(η : Measure (PathSpace 0 T d))) ∂μ_t =
        t + 2 * ∫ s in 0..t, M₂ s := by
      have h_in : ∀ s, ∫ γ, G_prod (γ, s) ∂(η : Measure (PathSpace 0 T d)) = 1 + 2 * M₂ s :=
        fun s ↦ by
          dsimp only [G_prod]
          have h_add1 : Integrable (fun γ ↦ 1 + ‖extendCurve 0 T hT.le γ s‖ ^ 2)
              (η : Measure (PathSpace 0 T d)) := (integrable_const (1 : ℝ)).add (hint_ext s)
          rw [integral_add (f := fun γ ↦ 1 + ‖extendCurve 0 T hT.le γ s‖ ^ 2)
              (g := fun _ ↦ M₂ s) h_add1 (integrable_const _),
            integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun γ ↦ ‖extendCurve 0 T hT.le γ s‖ ^ 2)
              (integrable_const _) (hint_ext s),
            integral_const, integral_const]
          simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
          change 1 + M₂ s + M₂ s = 1 + 2 * M₂ s; ring
      simp_rw [h_in]
      have hM₂_int_Ioc : IntegrableOn (fun s ↦ 2 * M₂ s) (Set.Ioc 0 t) volume :=
        (hM₂_cont.continuousOn.integrableOn_Icc.mono_set
          (show Set.Ioc 0 t ⊆ Set.Icc 0 T from fun s hs ↦ ⟨hs.1.le, hs.2.trans ht.2⟩)).const_mul 2
      rw [integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun s ↦ 2 * M₂ s)
          (integrable_const (1 : ℝ)) hM₂_int_Ioc]
      change (∫ s in Set.Ioc 0 t, (1 : ℝ)) + ∫ s in Set.Ioc 0 t, 2 * M₂ s = _
      rw [setIntegral_const, Real.volume_real_Ioc_of_le ht.1, sub_zero, smul_eq_mul, mul_one,
        integral_const_mul, ← intervalIntegral.integral_of_le ht.1]
    rw [h_swap_eq, hM₀_eq] at h_int_mono
    have h_tT : 6 * T * C_g ^ 2 * t ≤ 6 * T ^ 2 * C_g ^ 2 := by
      calc 6 * T * C_g ^ 2 * t ≤ 6 * T * C_g ^ 2 * T :=
            mul_le_mul_of_nonneg_left ht.2 (by positivity)
        _ = 6 * T ^ 2 * C_g ^ 2 := by ring
    linarith
  have hM₂_exp : ∀ t ∈ Set.Icc 0 T, M₂ t ≤ B_M := fun t ht ↦ by
    have h_gr := TauCeti.le_mul_exp_of_le_add_mul_integral hM₂_cont.continuousOn
      (by positivity : 0 ≤ 12 * T * C_g ^ 2) hM₂_gronwall t ht
    refine h_gr.trans ?_
    have hM0_nn : 0 ≤ M₀ := integral_nonneg fun _ ↦ sq_nonneg _
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [sub_zero]; exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
  have h_ptwise_enn : ∀ᵐ γ ∂(η : Measure (PathSpace 0 T d)),
      ∀ᵐ s ∂volume.restrict (Set.Icc 0 T),
        (if hs : s ∈ Set.Icc 0 T then
          ENNReal.ofReal (‖derivEval 0 T hT.le ⟨s, hs⟩ γ‖ ^ (2 : ℝ≥0∞).toReal) else 0) ≤
        ENNReal.ofReal (3 * C_g ^ 2 * (1 + ‖extendCurve 0 T hT.le γ s‖ ^ 2 + B_M)) := by
    filter_upwards [hae_deriv_bd] with γ hγ
    filter_upwards [hγ, ae_Ioo_restrict_Icc] with s hs_bd hs_oo
    have hs_cc : s ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self hs_oo
    have h_deriv_eq : deriv (extendCurve 0 T hT.le γ) s = derivEval 0 T hT.le ⟨s, hs_cc⟩ γ := by
      rw [derivEval_def, derivWithin_of_mem_nhds (Icc_mem_nhds hs_oo.1 hs_oo.2)]
    simp only [hs_cc, ↓reduceDIte, ENNReal.toReal_ofNat, Real.rpow_two, ← h_deriv_eq]
    exact ENNReal.ofReal_le_ofReal (hs_bd.trans (mul_le_mul_of_nonneg_left
      (by gcongr; exact hM₂_exp s hs_cc) (by positivity)))
  let F_bd : PathSpace 0 T d → ℝ → ℝ≥0∞ := fun γ s ↦
    ENNReal.ofReal (3 * C_g ^ 2 * (1 + ‖extendCurve 0 T hT.le γ s‖ ^ 2 + B_M))
  have hF_bd_meas : Measurable (Function.uncurry F_bd) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((continuous_const.mul ((continuous_const.add
        (h_ext_cont.norm.pow 2)).add continuous_const)).measurable)
  calc ∫⁻ γ, (∫⁻ t in Set.Icc 0 T, if ht : t ∈ Set.Icc 0 T then
        ENNReal.ofReal (‖derivEval 0 T hT.le ⟨t, ht⟩ γ‖ ^ (2 : ℝ≥0∞).toReal) else 0)
        ∂(η : Measure (PathSpace 0 T d))
      ≤ ∫⁻ γ, (∫⁻ s in Set.Icc 0 T, F_bd γ s) ∂(η : Measure (PathSpace 0 T d)) :=
          lintegral_mono_ae (h_ptwise_enn.mono fun γ hγ ↦ lintegral_mono_ae hγ)
    _ = ∫⁻ s in Set.Icc 0 T, (∫⁻ γ, F_bd γ s ∂(η : Measure (PathSpace 0 T d))) :=
          lintegral_lintegral_swap hF_bd_meas.aemeasurable
    _ ≤ ∫⁻ _s in Set.Icc 0 T, ENNReal.ofReal (3 * C_g ^ 2 * (1 + 2 * B_M)) := by
          refine setLIntegral_mono' measurableSet_Icc fun s hs ↦ ?_
          have hBM_nn : 0 ≤ B_M :=
            (hM₂_nonneg 0).trans (hM₂_exp 0 (Set.left_mem_Icc.mpr hT.le))
          have hint_F : Integrable (fun γ ↦
              3 * C_g ^ 2 * (1 + ‖extendCurve 0 T hT.le γ s‖ ^ 2 + B_M))
              (η : Measure (PathSpace 0 T d)) :=
            (((integrable_const 1).add (hint_ext s)).add (integrable_const B_M)).const_mul _
          rw [← ofReal_integral_eq_lintegral_ofReal hint_F
            (Filter.Eventually.of_forall fun _ ↦ by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h_add1 : Integrable (fun γ ↦ 1 + ‖extendCurve 0 T hT.le γ s‖ ^ 2)
              (η : Measure (PathSpace 0 T d)) := (integrable_const (1 : ℝ)).add (hint_ext s)
          rw [integral_const_mul,
            integral_add (f := fun γ ↦ 1 + ‖extendCurve 0 T hT.le γ s‖ ^ 2)
              (g := fun _ ↦ B_M) h_add1 (integrable_const B_M),
            integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun γ ↦ ‖extendCurve 0 T hT.le γ s‖ ^ 2)
              (integrable_const _) (hint_ext s),
            integral_const, integral_const]
          simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
          change 3 * C_g ^ 2 * (1 + M₂ s + B_M) ≤ 3 * C_g ^ 2 * (1 + 2 * B_M)
          exact mul_le_mul_of_nonneg_left (by linarith [hM₂_exp s hs]) (by positivity)
    _ = ENNReal.ofReal C_bd := by
          rw [setLIntegral_const, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp only [C_bd]; ring

/-! ## Concrete Non-Vacuity Witness -/

private theorem lipschitz_of_trajectorySolution_closedBall {x₀ x₁ : Euc 1} {γ : PathSpace 0 1 1}
    (hAC : AbsolutelyContinuousOnInterval (extendCurve 0 1 zero_le_one γ) 0 1)
    (hF : ∀ᵐ t ∂volume.restrict (Set.Icc 0 1), ∀ ht : t ∈ Set.Icc 0 1,
      derivEval 0 1 zero_le_one ⟨t, ht⟩ γ ∈ Metric.closedBall (0 : Euc 1) 1)
    (hinit : γ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = x₀ ∨
      γ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = x₁) :
    LipschitzWith 1 γ ∧ (γ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = x₀ ∨
      γ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = x₁) := by
  refine ⟨LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_, hinit⟩
  wlog hle : (t₁ : ℝ) ≤ (t₂ : ℝ) generalizing t₁ t₂
  · rw [dist_comm, dist_comm t₁ t₂]; exact this t₂ t₁ (le_of_not_ge hle)
  have hsub : Set.uIcc (t₁ : ℝ) (t₂ : ℝ) ⊆ Set.uIcc 0 1 :=
    Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le zero_le_one]; exact t₁.2)
      (by rw [Set.uIcc_of_le zero_le_one]; exact t₂.2)
  have hFTC := (hAC.mono hsub).integral_deriv_eq_sub_of_finiteDimensional
  rw [extendCurve_coe, extendCurve_coe] at hFTC
  have hint : IntervalIntegrable (deriv (extendCurve 0 1 zero_le_one γ)) volume
      (t₁ : ℝ) (t₂ : ℝ) := (hAC.mono hsub).intervalIntegrable_deriv_of_finiteDimensional
  have hae_Ioc : ∀ᵐ t ∂volume.restrict (Set.Ioc (t₁ : ℝ) (t₂ : ℝ)),
      ‖deriv (extendCurve 0 1 zero_le_one γ) t‖ ≤ 1 := by
    have hsub_Icc : Set.Ioc (t₁ : ℝ) (t₂ : ℝ) ⊆ Set.Icc 0 1 := fun t ht ↦
      ⟨t₁.2.1.trans ht.1.le, ht.2.trans t₂.2.2⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_Icc hF,
      ae_restrict_of_ae_restrict_of_subset hsub_Icc ae_Ioo_restrict_Icc] with t htF htIoo
    have htIcc : t ∈ Set.Icc 0 1 := Set.Ioo_subset_Icc_self htIoo
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds htIoo.1 htIoo.2),
      ← derivEval_def 0 1 zero_le_one ⟨t, htIcc⟩ γ]
    simpa [Metric.mem_closedBall, dist_zero_right] using htF htIcc
  calc dist (γ t₁) (γ t₂) = ‖γ t₂ - γ t₁‖ := by rw [dist_comm, dist_eq_norm]
    _ = ‖∫ t in (t₁ : ℝ)..(t₂ : ℝ), deriv (extendCurve 0 1 zero_le_one γ) t‖ := by rw [hFTC]
    _ ≤ ∫ t in (t₁ : ℝ)..(t₂ : ℝ), ‖deriv (extendCurve 0 1 zero_le_one γ) t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hle
    _ = ∫ t in Set.Ioc (t₁ : ℝ) (t₂ : ℝ), ‖deriv (extendCurve 0 1 zero_le_one γ) t‖ :=
        intervalIntegral.integral_of_le hle
    _ ≤ ∫ _t in Set.Ioc (t₁ : ℝ) (t₂ : ℝ), (1 : ℝ) :=
        setIntegral_mono_ae_restrict hint.norm.1 (integrableOn_const (by simp)) hae_Ioc
    _ = (1 : ℝ≥0) * dist t₁ t₂ := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le hle, smul_eq_mul, mul_one,
          NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr hle)]

private theorem trajectorySolution_of_lipschitzWith_one
    (θ : Set.Icc (0 : ℝ) 1 → TauCeti.WassersteinSpace 2 (Euc 1))
    {γ : PathSpace 0 1 1} (hLip : LipschitzWith 1 γ) :
    γ ∈ trajectorySolutions 0 1 zero_le_one (fun _ _ _ ↦ Metric.closedBall (0 : Euc 1) 1) θ
      (γ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) := by
  rw [mem_trajectorySolutions_iff]
  have hLip_ext : LipschitzWith 1 (extendCurve 0 1 zero_le_one γ) := by
    refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, extendCurve_def, extendCurve_def]
    refine (hLip.dist_le_mul _ _).trans ?_
    rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
      Set.coe_projIcc, Set.coe_projIcc, max_comm 0 (min 1 s₁), max_comm 0 (min 1 s₂)]
    refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
    cases le_total 1 s₁ <;> cases le_total 1 s₂ <;> simp only [min_eq_left, min_eq_right, *]
      <;> cases le_total s₁ s₂ <;> simp only [abs_of_nonneg, abs_of_nonpos, sub_nonneg,
        sub_nonpos, *] <;> (try linarith)
    all_goals (rw [abs_le]; constructor <;> linarith)
  refine ⟨hLip_ext.lipschitzOnWith.absolutelyContinuousOnInterval, rfl,
    Filter.Eventually.of_forall fun t ht ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases hdiff : DifferentiableWithinAt ℝ (extendCurve 0 1 zero_le_one γ) (Set.Icc 0 1) t
  · have ht_lim : Tendsto (fun s : ℝ ↦ (s - t)⁻¹ •
        (extendCurve 0 1 zero_le_one γ s - extendCurve 0 1 zero_le_one γ t))
        (𝓝[Set.Icc 0 1 \ {t}] t) (𝓝 (derivEval 0 1 zero_le_one ⟨t, ht⟩ γ)) :=
      hasDerivWithinAt_iff_tendsto_slope.mp (by rw [derivEval_def]; exact hdiff.hasDerivWithinAt)
    have h_neBot : (𝓝[Set.Icc 0 1 \ {t}] t).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]; intro ε hε
      by_cases ht1 : t < 1
      · let δ := min (1 - t) ε / 2
        have hδ : 0 < δ := half_pos (lt_min (sub_pos.mpr ht1) hε)
        have hδ1 : δ ≤ (1 - t) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
        have hδε : δ ≤ ε / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        refine ⟨t + δ, ⟨⟨by linarith [ht.1], by linarith⟩,
          fun h ↦ by linarith [Set.mem_singleton_iff.mp h]⟩, ?_⟩
        rw [Real.dist_eq]; refine abs_lt.mpr ⟨?_, ?_⟩ <;> linarith
      · have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one (le_of_not_gt ht1)
        let δ := min t ε / 2
        have hδ : 0 < δ := half_pos (lt_min ht0 hε)
        have hδ0 : δ ≤ t / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
        have hδε : δ ≤ ε / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        refine ⟨t - δ, ⟨⟨by linarith, by linarith [ht.2]⟩,
          fun h ↦ by linarith [Set.mem_singleton_iff.mp h]⟩, ?_⟩
        rw [Real.dist_eq]; refine abs_lt.mpr ⟨?_, ?_⟩ <;> linarith
    have h_ev : ∀ᶠ s in 𝓝[Set.Icc 0 1 \ {t}] t, ‖(s - t)⁻¹ •
        (extendCurve 0 1 zero_le_one γ s - extendCurve 0 1 zero_le_one γ t)‖ ≤ 1 := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [norm_smul, norm_inv, Real.norm_eq_abs, ← dist_eq_norm,
        inv_mul_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hs.2))]
      simpa [Real.dist_eq, mul_one] using hLip_ext.dist_le_mul s t
    exact le_of_tendsto ht_lim.norm h_ev
  · rw [derivEval_of_not_differentiableWithinAt 0 1 zero_le_one ⟨t, ht⟩ γ hdiff, norm_zero]
    exact zero_le_one

/-- Concrete non-trivial joint non-vacuity witness for Theorem 3.6
(`thm_existence_minimizers_of_growth` / `thm_existence_minimizers`) on $[0, 1]$ in dimension
$d = 1$ with two-point initial distribution $\mu = \tfrac12 \delta_0 + \tfrac12 \delta_{e_0}$,
constant closed-ball velocity field $F \equiv \overline{B(0, 1)}$, non-constant aggregation weights
$\psi(s) = \phi(s) = (1 - s)_+$, quadratic running cost $L(t, x, z, \nu) = \|z\|^2$, and norm
terminal cost $G(x, \nu) = \|x\|$. -/
theorem nonvacuous_thm_existence_minimizers :
    ∃ (F : Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 1) →
        TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1)) → Set (EuclideanSpace ℝ (Fin 1)))
      (ψ phi : ℝ → ℝ≥0∞)
      (L : Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)) → ℝ≥0∞)
      (G : EuclideanSpace ℝ (Fin 1) × ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)) → ℝ≥0∞)
      (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1)))
      (C_g : ℝ) (η_opt : ProbabilityMeasure (PathSpace 0 1 1)),
      IsAdmissibleWeight ψ ∧ IsAdmissibleWeight phi ∧
      IsAdmissibleRunningCost 0 1 1 L ∧ IsAdmissibleFinalCost 1 G ∧ 0 ≤ C_g ∧
      (∀ (t : Set.Icc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 1))
        (θ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1)))
        (v : EuclideanSpace ℝ (Fin 1)),
        v ∈ F t x θ →
          ‖v‖ ≤ C_g * (1 + ‖x‖ +
            (∫ y, ‖y‖ ^ 2 ∂((θ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
              Measure (EuclideanSpace ℝ (Fin 1)))) ^ (1 / 2 : ℝ))) ∧
      (liftedSolutions 0 1 zero_le_one F μ).Nonempty ∧
      (∀ η ∈ liftedSolutions 0 1 zero_le_one F μ,
        TauCeti.HasFiniteMoment 2 (η : Measure (PathSpace 0 1 1))) ∧
      IsCompact {w : TauCeti.WassersteinSpace 2 (PathSpace 0 1 1) |
        (w : ProbabilityMeasure (PathSpace 0 1 1)) ∈
          liftedSolutions 0 1 zero_le_one F μ} ∧
      IsOptimalMultiagentPlan 1 zero_le_one F ψ phi L G μ η_opt := by
  let F : Set.Icc (0 : ℝ) 1 → Euc 1 → TauCeti.WassersteinSpace 2 (Euc 1) → Set (Euc 1) :=
    fun _ _ _ ↦ Metric.closedBall 0 1
  let ψ : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (1 - s)
  have hψ : IsAdmissibleWeight ψ :=
    ⟨((ENNReal.continuous_ofReal.comp
        (continuous_const.sub continuous_id)).lowerSemicontinuous).lowerSemicontinuousOn _,
      fun _ _ _ _ hle ↦ ENNReal.ofReal_le_ofReal (sub_le_sub_left hle 1)⟩
  let L : Set.Icc (0 : ℝ) 1 → Euc 1 → Euc 1 → ProbabilityMeasure (Euc 1) → ℝ≥0∞ :=
    fun _ _ z _ ↦ ENNReal.ofReal (‖z‖ ^ 2)
  have hL : IsAdmissibleRunningCost 0 1 1 L :=
    { measurable := ENNReal.continuous_ofReal.measurable.comp
        ((continuous_norm.pow 2).measurable.comp
          (measurable_fst.comp (measurable_snd.comp measurable_snd)))
      ae_seq_lsc := Filter.Eventually.of_forall fun _ _ ↦
        LowerSemicontinuous.isSeqLowerSemicontinuous ((ENNReal.continuous_ofReal.comp
          ((continuous_norm.pow 2).comp (continuous_fst.comp continuous_snd))).lowerSemicontinuous)
      aemeasurable_time := fun _ _ _ ↦ measurable_const.aemeasurable
      convex_velocity := fun _ _ _ ↦ isConvexENNReal_iff.mpr fun z₁ z₂ a b ha hb hab ↦ by
        dsimp only [L]
        rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
          ← ENNReal.ofReal_add (mul_nonneg ha (sq_nonneg _)) (mul_nonneg hb (sq_nonneg _))]
        refine ENNReal.ofReal_le_ofReal ?_
        have h_tri : ‖a • z₁ + b • z₂‖ ^ 2 ≤ (a * ‖z₁‖ + b * ‖z₂‖) ^ 2 := by
          refine sq_le_sq' ?_ ((norm_add_le _ _).trans_eq
            (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]))
          linarith [norm_nonneg (a • z₁ + b • z₂),
            mul_nonneg ha (norm_nonneg z₁), mul_nonneg hb (norm_nonneg z₂)]
        have h1 : 1 - a = b := by linarith
        have h_id : a * ‖z₁‖ ^ 2 + b * ‖z₂‖ ^ 2 - (a * ‖z₁‖ + b * ‖z₂‖) ^ 2 =
            a * b * (‖z₁‖ - ‖z₂‖) ^ 2 := by rw [← h1]; ring
        nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖z₁‖ - ‖z₂‖))] }
  let G : Euc 1 × ProbabilityMeasure (Euc 1) → ℝ≥0∞ := fun p ↦ ENNReal.ofReal ‖p.1‖
  have hG : IsAdmissibleFinalCost 1 G :=
    ⟨ENNReal.continuous_ofReal.measurable.comp (continuous_norm.measurable.comp measurable_fst),
      LowerSemicontinuous.isSeqLowerSemicontinuous ((ENNReal.continuous_ofReal.comp
        (continuous_norm.comp continuous_fst)).lowerSemicontinuous)⟩
  let x₀ : Euc 1 := 0
  let x₁ : Euc 1 := EuclideanSpace.single 0 1
  let μ_m : Measure (Euc 1) := (2⁻¹ : ℝ≥0∞) • Measure.dirac x₀ + (2⁻¹ : ℝ≥0∞) • Measure.dirac x₁
  have hμ_prob : IsProbabilityMeasure μ_m := ⟨by
    simp only [μ_m, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, measure_univ, mul_one]; exact ENNReal.inv_two_add_inv_two⟩
  have hμ_fin : TauCeti.HasFiniteMoment 2 μ_m := by
    rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (by norm_num) (by norm_num) 0]
    simp only [μ_m, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
      ENNReal.toReal_ofNat]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) (by simp [x₀]),
      ENNReal.mul_ne_top (by simp) (by simp)⟩
  let μ : TauCeti.WassersteinSpace 2 (Euc 1) :=
    TauCeti.WassersteinSpace.mk (⟨μ_m, hμ_prob⟩ : ProbabilityMeasure (Euc 1)) hμ_fin
  have hμ_coe : ((μ : ProbabilityMeasure (Euc 1)) : Measure (Euc 1)) = μ_m :=
    congrArg (fun p : ProbabilityMeasure (Euc 1) ↦ (p : Measure (Euc 1)))
      (TauCeti.WassersteinSpace.coe_mk (⟨μ_m, hμ_prob⟩ : ProbabilityMeasure (Euc 1)) hμ_fin)
  have h_growth : ∀ (t : Set.Icc (0 : ℝ) 1) (x : Euc 1)
      (θ : TauCeti.WassersteinSpace 2 (Euc 1)) (v : Euc 1),
      v ∈ F t x θ → ‖v‖ ≤ 1 * (1 + ‖x‖ +
        (∫ y, ‖y‖ ^ 2 ∂((θ : ProbabilityMeasure (Euc 1)) : Measure (Euc 1))) ^ (1 / 2 : ℝ)) := by
    intro _ x θ v hv; rw [Metric.mem_closedBall, dist_zero_right] at hv
    have h_rpow : 0 ≤ (∫ y, ‖y‖ ^ 2 ∂((θ : ProbabilityMeasure (Euc 1)) : Measure (Euc 1))) ^
        (1 / 2 : ℝ) := Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _
    linarith [norm_nonneg x]
  let γ₀ : PathSpace 0 1 1 := ContinuousMap.const _ x₀
  let γ₁ : PathSpace 0 1 1 := ContinuousMap.const _ x₁
  let η₀_m : Measure (PathSpace 0 1 1) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac γ₀ + (2⁻¹ : ℝ≥0∞) • Measure.dirac γ₁
  have hη₀_prob : IsProbabilityMeasure η₀_m := ⟨by
    simp only [η₀_m, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, measure_univ, mul_one]; exact ENNReal.inv_two_add_inv_two⟩
  let η₀ : ProbabilityMeasure (PathSpace 0 1 1) := ⟨η₀_m, hη₀_prob⟩
  have hF_closed :=
    hasClosedSolutionGraph_const_closedBall (d := 1) 0 1 zero_le_one (R := 1) zero_le_one
  have hη₀_ep : ∀ t : Set.Icc (0 : ℝ) 1,
      evalPushforward 0 1 t η₀ = (μ : ProbabilityMeasure (Euc 1)) := fun t ↦ by
    apply ProbabilityMeasure.toMeasure_injective
    rw [evalPushforward_toMeasure, hμ_coe]
    change η₀_m.map (evalMap 0 1 1 t) = μ_m
    dsimp only [η₀_m, γ₀, γ₁, μ_m]
    rw [Measure.map_add _ _ (measurable_evalMap 0 1 1 t),
      Measure.map_smul _ (measurable_evalMap 0 1 1 t).aemeasurable,
      Measure.map_smul _ (measurable_evalMap 0 1 1 t).aemeasurable,
      Measure.map_dirac, Measure.map_dirac, evalMap_apply, evalMap_apply,
      ContinuousMap.const_apply, ContinuousMap.const_apply]
  have hS_ne : (liftedSolutions 0 1 zero_le_one F μ).Nonempty := by
    have hη₀_fin : TauCeti.HasFiniteMoment 2
        ((η₀ : ProbabilityMeasure (PathSpace 0 1 1)) : Measure (PathSpace 0 1 1)) := by
      have : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac γ₁) := ⟨by simp⟩
      change TauCeti.HasFiniteMoment 2 η₀_m
      exact ((TauCeti.hasFiniteMoment_dirac 2 γ₀).smul_measure (by simp)).add_measure
        ((TauCeti.hasFiniteMoment_dirac 2 γ₁).smul_measure (by simp))
    refine ⟨η₀, (mem_liftedSolutions_iff_ae_of_isClosed hF_closed μ η₀ hη₀_fin).mpr ?_⟩
    refine ⟨fun t ↦ by rw [hη₀_ep t, hμ_coe]; exact hμ_fin,
      hη₀_ep ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, ?_⟩
    have h_pair : MeasurableSet ({γ₀, γ₁}ᶜ : Set (PathSpace 0 1 1)) :=
      ((measurableSet_singleton γ₁).insert γ₀).compl
    have h_ae : ∀ᵐ γ ∂η₀_m, γ = γ₀ ∨ γ = γ₁ := by
      rw [ae_iff]
      have h_null : η₀_m ({γ₀, γ₁}ᶜ) = 0 := by simp [η₀_m, Measure.dirac_apply' _ h_pair]
      simpa only [Set.compl_def, Set.mem_insert_iff, Set.mem_singleton_iff] using h_null
    refine h_ae.mono fun γ hγ ↦ ?_
    rcases hγ with rfl | rfl
    · exact trajectorySolution_of_lipschitzWith_one _ (LipschitzWith.const x₀ |>.weaken zero_le_one)
    · exact trajectorySolution_of_lipschitzWith_one _ (LipschitzWith.const x₁ |>.weaken zero_le_one)
  let K_path : Set (PathSpace 0 1 1) :=
    {γ | LipschitzWith 1 γ ∧ γ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = x₀} ∪
      {γ | LipschitzWith 1 γ ∧ γ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = x₁}
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  have hK_cpt : IsCompact K_path :=
    (TauCeti.isCompact_setOf_lipschitzWith_apply_eq 1 t₀ x₀).union
      (TauCeti.isCompact_setOf_lipschitzWith_apply_eq 1 t₀ x₁)
  have hK_bd : ∀ γ ∈ K_path, ‖γ‖ ≤ 2 := fun γ hγ ↦ by
    refine ContinuousMap.norm_le _ (by norm_num) |>.mpr fun t ↦ ?_
    have hLip : LipschitzWith 1 γ := by rcases hγ with h | h <;> exact h.1
    have h0_norm : ‖γ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩‖ ≤ 1 := by
      rcases hγ with ⟨_, h0⟩ | ⟨_, h0⟩
      · rw [h0]; simp [x₀]
      · rw [h0]; simp [x₁, PiLp.norm_single]
    have hd := hLip.dist_le_mul t ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
    rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq, sub_zero,
      abs_of_nonneg t.2.1] at hd
    calc ‖γ t‖ = ‖(γ t - γ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) +
          γ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩‖ := by rw [sub_add_cancel]
      _ ≤ dist (γ t) (γ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) +
            ‖γ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩‖ := by rw [dist_eq_norm]; exact norm_add_le _ _
      _ ≤ 2 := by linarith [hd.trans t.2.2]
  have hS_ae_K : ∀ η ∈ liftedSolutions 0 1 zero_le_one F μ,
      ∀ᵐ γ ∂(η : Measure (PathSpace 0 1 1)), γ ∈ K_path := fun η hη ↦ by
    have h_ae_init : ∀ᵐ γ ∂(η : Measure (PathSpace 0 1 1)),
        γ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = x₀ ∨
        γ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = x₁ := by
      have h_pair : MeasurableSet ({x₀, x₁}ᶜ : Set (Euc 1)) :=
        ((measurableSet_singleton x₁).insert x₀).compl
      have h_null : (η : Measure (PathSpace 0 1 1))
          (evalMap 0 1 1 ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ ⁻¹' ({x₀, x₁}ᶜ)) = 0 := by
        rw [← Measure.map_apply (measurable_evalMap 0 1 1 _) h_pair, ← evalPushforward_toMeasure,
          evalPushforward_initial_of_mem_liftedSolutions hη, hμ_coe]
        simp [μ_m, Measure.dirac_apply' _ h_pair]
      rw [ae_iff]; simpa [Set.compl_def, Set.mem_insert_iff, Set.mem_singleton_iff] using h_null
    filter_upwards [liftedSolutions_subset_ae hη
      (hasFiniteMoment_evalPushforward_of_mem_liftedSolutions hη), h_ae_init] with γ hγ h0
    rw [mem_trajectorySolutions_iff] at hγ
    rcases lipschitz_of_trajectorySolution_closedBall hγ.1 hγ.2.2 h0 with ⟨hL1, h | h⟩
    · exact Or.inl ⟨hL1, h⟩
    · exact Or.inr ⟨hL1, h⟩
  have hS_K : ∀ η ∈ liftedSolutions 0 1 zero_le_one F μ,
      (η : Measure (PathSpace 0 1 1)) K_pathᶜ = 0 := fun η hη ↦ ae_iff.mp (hS_ae_K η hη)
  have h_fin_of_bd : ∀ {X : Type} [NormedAddCommGroup X] [MeasurableSpace X]
      [OpensMeasurableSpace X] (ν : ProbabilityMeasure X), (∀ᵐ x ∂(ν : Measure X), ‖x‖ ≤ 2) →
      TauCeti.HasFiniteMoment 2 (ν : Measure X) := fun {X} _ _ _ ν hae ↦ by
    rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (by norm_num) (by norm_num) 0]
    have hae4 : ∀ᵐ x ∂(ν : Measure X), edist (0 : X) x ^ (2 : ℝ) ≤ 4 := by
      filter_upwards [hae] with x hx
      have h1 : edist (0 : X) x ≤ 2 := by
        rw [edist_dist, dist_zero_left]; simpa using ENNReal.ofReal_le_ofReal hx
      exact (ENNReal.rpow_le_rpow h1 (by positivity)).trans_eq
        (by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]; norm_num)
    have h_const : ∫⁻ _ : X, (4 : ℝ≥0∞) ∂(ν : Measure X) = 4 := by
      rw [lintegral_const, measure_univ, mul_one]
    exact ((lintegral_mono_ae hae4).trans_eq h_const).trans_lt (by norm_num) |>.ne
  have hS_fin : ∀ η ∈ liftedSolutions 0 1 zero_le_one F μ,
      TauCeti.HasFiniteMoment 2 (η : Measure (PathSpace 0 1 1)) := fun η hη ↦
    h_fin_of_bd η ((hS_ae_K η hη).mono fun γ hγ ↦ hK_bd γ hγ)
  have hS_cpt : IsCompact {w : TauCeti.WassersteinSpace 2 (PathSpace 0 1 1) |
      (w : ProbabilityMeasure (PathSpace 0 1 1)) ∈ liftedSolutions 0 1 zero_le_one F μ} := by
    open TauCeti.WassersteinSpace in
    rw [isCompact_iff_isClosed_isTightMeasureSet_and_exists_setLIntegral_edist_rpow_le
      (by norm_num) 0]
    refine ⟨?_, ?_, ?_⟩
    · have hS_P_closed : IsClosed (liftedSolutions 0 1 zero_le_one F μ) := by
        refine IsSeqClosed.isClosed fun η_seq η h_mem h_lim ↦ ?_
        have h_ae_K : ∀ᵐ γ ∂(η : Measure (PathSpace 0 1 1)), γ ∈ K_path := by
          have h_lim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h_lim hK_cpt.isClosed
          have h1 : (fun n ↦ (η_seq n : Measure (PathSpace 0 1 1)) K_path) = fun _ ↦ 1 :=
            funext fun n ↦ by
              have hu : (η_seq n : Measure (PathSpace 0 1 1)) Set.univ = 1 := measure_univ
              rwa [← measure_add_measure_compl hK_cpt.isClosed.measurableSet,
                hS_K (η_seq n) (h_mem n), add_zero] at hu
          rw [h1, Filter.limsup_const] at h_lim
          rw [ae_iff]; change (η : Measure _) K_pathᶜ = 0
          rw [measure_compl hK_cpt.isClosed.measurableSet (measure_ne_top _ _),
            le_antisymm prob_le_one h_lim, measure_univ, tsub_self]
        rw [mem_liftedSolutions_iff_ae_of_isClosed hF_closed μ η
          (h_fin_of_bd η (h_ae_K.mono fun γ hγ ↦ hK_bd γ hγ))]
        have h_fin_t : ∀ t : Set.Icc (0 : ℝ) 1, TauCeti.HasFiniteMoment 2
            ((evalPushforward 0 1 t η : ProbabilityMeasure (Euc 1)) : Measure (Euc 1)) := fun t ↦ by
          refine h_fin_of_bd (evalPushforward 0 1 t η) ?_
          rw [evalPushforward_toMeasure, ae_map_iff (measurable_evalMap 0 1 1 t).aemeasurable
            (isClosed_le continuous_norm continuous_const).measurableSet]
          filter_upwards [h_ae_K] with γ hγ
          rw [evalMap_apply]
          exact (ContinuousMap.norm_coe_le_norm γ t).trans (hK_bd γ hγ)
        have h_init : evalPushforward 0 1 ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ η =
            (μ : ProbabilityMeasure (Euc 1)) := by
          have h_ep_lim : Tendsto
              (fun n ↦ evalPushforward 0 1 ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ (η_seq n)) atTop
              (𝓝 (evalPushforward 0 1 ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ η)) := by
            simp only [evalPushforward_def]
            exact ((ProbabilityMeasure.continuous_map (continuous_evalMap 0 1 1 _)).tendsto
              η).comp h_lim
          rw [show (fun n ↦ evalPushforward 0 1 ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ (η_seq n)) =
            fun _ ↦ (μ : ProbabilityMeasure (Euc 1)) from
              funext fun n ↦ evalPushforward_initial_of_mem_liftedSolutions (h_mem n)] at h_ep_lim
          exact tendsto_nhds_unique h_ep_lim tendsto_const_nhds
        exact ⟨h_fin_t, h_init, h_ae_K.mono fun γ hγ ↦
          trajectorySolution_of_lipschitzWith_one _ (by rcases hγ with h | h <;> exact h.1)⟩
      exact hS_P_closed.preimage TauCeti.WassersteinSpace.continuous_toProbabilityMeasure
    · rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
      intro ε _; refine ⟨K_path, hK_cpt, ?_⟩
      rintro _ ⟨w, hw, rfl⟩; rw [hS_K w hw]; exact zero_le
    · intro ε _; refine ⟨3, fun w hw ↦ ?_⟩
      have h_sub : {γ : PathSpace 0 1 1 | (3 : ℝ≥0) ≤ nndist 0 γ} ⊆ K_pathᶜ :=
        fun γ (hγ : (3 : ℝ≥0) ≤ nndist 0 γ) hγK ↦ by
          have h1 : (3 : ℝ) ≤ dist (0 : PathSpace 0 1 1) γ := by exact_mod_cast hγ
          rw [dist_zero_left] at h1; linarith [hK_bd γ hγK]
      rw [setLIntegral_measure_zero _ _
        (nonpos_iff_eq_zero.mp ((measure_mono h_sub).trans_eq (hS_K w hw)))]
      exact zero_le
  obtain ⟨η_opt, hη_opt⟩ := thm_existence_minimizers_of_growth 1 zero_lt_one F ψ ψ hψ hψ
    L hL G hG μ 1 zero_le_one h_growth hS_ne hS_fin hS_cpt
  exact ⟨F, ψ, ψ, L, G, μ, 1, η_opt, hψ, hψ, hL, hG, zero_le_one, h_growth, hS_ne, hS_fin,
    hS_cpt, hη_opt⟩

end Papers.arxiv_2503_09168

end
