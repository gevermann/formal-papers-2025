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

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Papers.arxiv_2503_09168.Defs
public import Papers.arxiv_2503_09168.Semicontinuity
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Normed.Module.WeakSpace.Approximation
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.MeasureTheory.Function.L1Space.WeakCompact
import TauCeti.MeasureTheory.Function.Lp.Exponent
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.Topology.Algebra.Module.WeakSpace
import TauCeti.Topology.Instances.ENNReal

/-!
# Section 3 (Part 2a): Ioffe–Buttazzo Lower Semicontinuity (Theorem 3.4(i))

This module formalizes Theorem 3.4(i) of Mauro Bonafini, Giulia Cavagnari,
and Antonio Marigonda, *"Optimal control for multiagent systems with simultaneous aggregation"*
(`arXiv:2503.09168`).

## Main declarations

- `Papers.arxiv_2503_09168.buttazzoFunctional`: the integral functional $K$ of Theorem 3.4(i).
- `Papers.arxiv_2503_09168.buttazzoCompositeIntegrand`: the composite integrand $h$ in the proof
  of Theorem 3.4.
- `Papers.arxiv_2503_09168.continuous_evalPushforward_time`, `measurable_multiplicity_joint`,
  `measurable_multiplicity_along_path`, `measurable_buttazzo_integrand_of_measurable`: continuity of
  $t \mapsto {\mathsf{e}_t}_\sharp \boldsymbol{\eta}$ and joint Borel measurability of multiplicity.
- `Papers.arxiv_2503_09168.thm_butlsc_i`: Theorem 3.4(i).
-/

public section

namespace Papers.arxiv_2503_09168

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set Bornology
open scoped ENNReal NNReal Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev PathProba (a b : ℝ) (d : ℕ) := ProbabilityMeasure (PathSpace a b d)
private noncomputable abbrev LpIcc (a b : ℝ) (d : ℕ) (q : ℝ≥0∞) :=
  Lp (EuclideanSpace ℝ (Fin d)) q (volume.restrict (Set.Icc a b))

/-! ## Theorem 3.4(i): The Functional $K$ and Composite Integrand $h$ -/

/-- The integral functional
$K : \Gamma_I \times L^q(I; \mathbb{R}^d) \times \mathscr{P}(\Gamma_I) \to [0, +\infty]$ of
Theorem 3.4(i). -/
noncomputable def buttazzoFunctional (a b : ℝ) {d : ℕ} {q : ℝ≥0∞}
    (f : Set.Icc a b → ProbabilityMeasure (PathSpace a b d) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ≥0∞)
    (u : PathSpace a b d) (v : Lp (EuclideanSpace ℝ (Fin d)) q (volume.restrict (Set.Icc a b)))
    (η : ProbabilityMeasure (PathSpace a b d)) : ℝ≥0∞ :=
  ∫⁻ t in Set.Icc a b, if ht : t ∈ Set.Icc a b then
    f ⟨t, ht⟩ η (u ⟨t, ht⟩) (v t) (multiplicity a b ⟨t, ht⟩ (u ⟨t, ht⟩) η) else 0

theorem buttazzoFunctional_def (a b : ℝ) {d : ℕ} {q : ℝ≥0∞}
    (f : Set.Icc a b → ProbabilityMeasure (PathSpace a b d) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ≥0∞)
    (u : PathSpace a b d) (v : Lp (EuclideanSpace ℝ (Fin d)) q (volume.restrict (Set.Icc a b)))
    (η : ProbabilityMeasure (PathSpace a b d)) :
    buttazzoFunctional a b f u v η = ∫⁻ t in Set.Icc a b, if ht : t ∈ Set.Icc a b then
      f ⟨t, ht⟩ η (u ⟨t, ht⟩) (v t) (multiplicity a b ⟨t, ht⟩ (u ⟨t, ht⟩) η) else 0 := by rfl

/-- The composite integrand
$h(t, \boldsymbol{\eta}, y, z) :=
  f(t, \boldsymbol{\eta}, y, z, ({\mathsf{e}_t}_\sharp \boldsymbol{\eta})(\{y\}))$
from the proof of Theorem 3.4 (`\label{thm:butlsc}`, line 293). -/
noncomputable def buttazzoCompositeIntegrand (a b : ℝ) {d : ℕ}
    (f : Set.Icc a b → ProbabilityMeasure (PathSpace a b d) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ≥0∞)
    (t : Set.Icc a b) (η : ProbabilityMeasure (PathSpace a b d))
    (y z : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ := f t η y z (multiplicity a b t y η)

theorem buttazzoCompositeIntegrand_def (a b : ℝ) {d : ℕ}
    (f : Set.Icc a b → ProbabilityMeasure (PathSpace a b d) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ≥0∞)
    (t : Set.Icc a b) (η : ProbabilityMeasure (PathSpace a b d))
    (y z : EuclideanSpace ℝ (Fin d)) :
    buttazzoCompositeIntegrand a b f t η y z = f t η y z (multiplicity a b t y η) := by rfl

@[simp] theorem buttazzoCompositeIntegrand_apply (a b : ℝ) {d : ℕ}
    (f : Set.Icc a b → ProbabilityMeasure (PathSpace a b d) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ≥0∞)
    (t : Set.Icc a b) (η : ProbabilityMeasure (PathSpace a b d))
    (y z : EuclideanSpace ℝ (Fin d)) :
    buttazzoCompositeIntegrand a b f t η y z = f t η y z (multiplicity a b t y η) := by rfl

/-- Convexity of $z \mapsto h(t, \boldsymbol{\eta}, y, z)$ in the proof of Theorem 3.4
(`\label{thm:butlsc}`, line 294). -/
theorem isConvexENNReal_buttazzoCompositeIntegrand (a b : ℝ) {d : ℕ}
    (f : Set.Icc a b → ProbabilityMeasure (PathSpace a b d) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ≥0∞)
    (t : Set.Icc a b) (η : ProbabilityMeasure (PathSpace a b d)) (y : EuclideanSpace ℝ (Fin d))
    (hf_conv : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsConvexENNReal (fun z ↦ f t η y z s)) :
    IsConvexENNReal (fun z ↦ buttazzoCompositeIntegrand a b f t η y z) :=
  hf_conv (multiplicity a b t y η) (multiplicity_mem_Icc a b t y η)

/-- Sequential lower semicontinuity of
$((y, z), \boldsymbol{\eta}) \mapsto h(t, \boldsymbol{\eta}, y, z)$ by Proposition 3.3. -/
theorem isSeqLowerSemicontinuous_buttazzoCompositeIntegrand (a b : ℝ) {d : ℕ}
    (f : Set.Icc a b → ProbabilityMeasure (PathSpace a b d) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ≥0∞) (t : Set.Icc a b)
    (hf_lsc : ∀ ⦃yz : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)⦄
      ⦃η : ProbabilityMeasure (PathSpace a b d)⦄ ⦃s : ℝ⦄, s ∈ Set.Icc (0 : ℝ) 1 →
      ∀ ⦃yz_seq : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)⦄
        ⦃η_seq : ℕ → ProbabilityMeasure (PathSpace a b d)⦄ ⦃s_seq : ℕ → ℝ⦄,
        (∀ n, s_seq n ∈ Set.Icc (0 : ℝ) 1) →
        Tendsto yz_seq atTop (𝓝 yz) → Tendsto η_seq atTop (𝓝 η) → Tendsto s_seq atTop (𝓝 s) →
        f t η yz.1 yz.2 s ≤
          liminf (fun n ↦ f t (η_seq n) (yz_seq n).1 (yz_seq n).2 (s_seq n)) atTop)
    (hf_anti : ∀ (y z : EuclideanSpace ℝ (Fin d)) (η : ProbabilityMeasure (PathSpace a b d)),
      AntitoneOn (fun s ↦ f t η y z s) (Set.Icc (0 : ℝ) 1)) :
    IsSeqLowerSemicontinuous (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        ProbabilityMeasure (PathSpace a b d) ↦
      buttazzoCompositeIntegrand a b f t p.2 p.1.1 p.1.2) :=
  isSeqLowerSemicontinuous_multiplicity_comp_fst a b t
    (fun q ↦ f t q.2.1 q.1.1 q.1.2 q.2.2) hf_lsc (fun yz η ↦ hf_anti yz.1 yz.2 η)

/-- Topological lower semicontinuity of $z \mapsto h(t, \boldsymbol{\eta}, y, z)$ on $\mathbb{R}^d$
whenever $((y, z), \boldsymbol{\eta}) \mapsto h(t, \boldsymbol{\eta}, y, z)$ is sequentially lower
semicontinuous. -/
theorem lowerSemicontinuous_buttazzoCompositeIntegrand_velocity (a b : ℝ) {d : ℕ}
    (f : Set.Icc a b → ProbabilityMeasure (PathSpace a b d) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ≥0∞)
    (t : Set.Icc a b) (η : ProbabilityMeasure (PathSpace a b d)) (y : EuclideanSpace ℝ (Fin d))
    (hh_lsc : IsSeqLowerSemicontinuous
      (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          ProbabilityMeasure (PathSpace a b d) ↦
        buttazzoCompositeIntegrand a b f t p.2 p.1.1 p.1.2)) :
    LowerSemicontinuous (fun z ↦ buttazzoCompositeIntegrand a b f t η y z) := by
  apply IsSeqLowerSemicontinuous.lowerSemicontinuous; rw [isSeqLowerSemicontinuous_iff]
  intro z z_seq hz; exact isSeqLowerSemicontinuous_iff.mp hh_lsc
    ((tendsto_const_nhds.prodMk_nhds hz).prodMk_nhds tendsto_const_nhds)

/-! ## Weak-$L^q$ Convergence and Uniform Integrability Helpers -/

private theorem euclideanSpace_norm_le_sum {d : ℕ} (x : Euc d) : ‖x‖ ≤ ∑ i : Fin d, ‖x i‖ := by
  rw [← Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ norm_nonneg (x i)), EuclideanSpace.norm_eq]
  exact Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg (x i))

private theorem tendsto_setIntegral_inner_of_tendsto_toWeakSpace (a b : ℝ) {d : ℕ}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {v_seq : ℕ → LpIcc a b d q} {v : LpIcc a b d q}
    (hv : Tendsto (fun n ↦ toWeakSpace ℝ (LpIcc a b d q) (v_seq n)) atTop
      (𝓝 (toWeakSpace ℝ (LpIcc a b d q) v))) (w : Euc d) (S : Set ℝ) :
    Tendsto (fun n ↦ ∫ t in S, inner ℝ w (v_seq n t) ∂volume.restrict (Set.Icc a b)) atTop
      (𝓝 (∫ t in S, inner ℝ w (v t) ∂volume.restrict (Set.Icc a b))) := by
  let μ_I : Measure ℝ := volume.restrict (Set.Icc a b)
  let φ : StrongDual ℝ (LpIcc a b d q) :=
    (innerSL ℝ w).comp (Set.setIntegralLp (𝕜 := ℝ) S (measure_lt_top μ_I S))
  have h_eq : ∀ V : LpIcc a b d q, φ V = ∫ t in S, inner ℝ w (V t) ∂μ_I := fun V ↦ by
    change inner ℝ w (Set.setIntegralLp (𝕜 := ℝ) S (measure_lt_top μ_I S) V) = _
    rw [Set.setIntegralLp_apply]
    exact ((innerSL ℝ w).integral_comp_comm ((Lp.memLp V).integrable Fact.out).integrableOn).symm
  simpa only [h_eq] using (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hv) φ

private theorem exists_integral_norm_bound_of_tendsto_toWeakSpace (a b : ℝ) {d : ℕ}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {v_seq : ℕ → LpIcc a b d q} {v : LpIcc a b d q}
    (hv : Tendsto (fun n ↦ toWeakSpace ℝ (LpIcc a b d q) (v_seq n)) atTop
      (𝓝 (toWeakSpace ℝ (LpIcc a b d q) v))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∫ t, ‖v_seq n t‖ ∂volume.restrict (Set.Icc a b) ≤ C := by
  let μ_I : Measure ℝ := volume.restrict (Set.Icc a b)
  let J := Lp.ofExponentLEL (ν := μ_I) ℝ (Euc d) (Fact.out : 1 ≤ q)
  obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (c := 0).mp
    (J.lipschitzWith.isBounded_image hv.isBounded_range_of_toWeakSpace)
  refine ⟨max C 0, le_max_right C 0, fun n ↦ ?_⟩
  have h_eq : ∫ t, ‖v_seq n t‖ ∂μ_I = ‖J (v_seq n)‖ := by
    rw [L1.norm_eq_integral_norm]; simp only [J, Lp.coeFn_ofExponentLEL]
  have hmem := hC (Set.mem_image_of_mem J (Set.mem_range_self n))
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  exact h_eq.trans_le (hmem.trans (le_max_left C 0))

private theorem unifIntegrable_coord_of_tendsto_toWeakSpace (a b : ℝ) {d : ℕ}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {v_seq : ℕ → LpIcc a b d q} {v : LpIcc a b d q}
    (hv : Tendsto (fun n ↦ toWeakSpace ℝ (LpIcc a b d q) (v_seq n)) atTop
      (𝓝 (toWeakSpace ℝ (LpIcc a b d q) v))) (i : Fin d) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ n, ∀ S, MeasurableSet S →
      (volume.restrict (Set.Icc a b)) S ≤ ENNReal.ofReal δ →
      ∫ t in S, ‖v_seq n t i‖ ∂volume.restrict (Set.Icc a b) ≤ ε := by
  let μ_I : Measure ℝ := volume.restrict (Set.Icc a b)
  let P : Euc d →L[ℝ] ℝ := EuclideanSpace.proj i
  let T : LpIcc a b d q →L[ℝ] Lp ℝ 1 μ_I :=
    (Lp.ofExponentLEL (ν := μ_I) ℝ ℝ (Fact.out : 1 ≤ q)).comp (P.compLpL q μ_I)
  let u : ℕ → Lp ℝ 1 μ_I := fun n ↦ T (v_seq n); let x : Lp ℝ 1 μ_I := T v
  have hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 1 μ_I) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ 1 μ_I) x)) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun φ ↦
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hv) (φ.comp T)
  let A : Set (Lp ℝ 1 μ_I) := insert x (Set.range u)
  have hA_cpt : IsCompact (toWeakSpace ℝ (Lp ℝ 1 μ_I) '' A) := by
    have : toWeakSpace ℝ (Lp ℝ 1 μ_I) '' A = insert (toWeakSpace ℝ (Lp ℝ 1 μ_I) x)
        (Set.range (fun n ↦ toWeakSpace ℝ (Lp ℝ 1 μ_I) (u n))) := by
      rw [Set.image_insert_eq, ← Set.range_comp]; rfl
    rw [this]; exact hu_weak.isCompact_insert_range
  have hA_cl : IsCompact (closure (toWeakSpace ℝ (Lp ℝ 1 μ_I) '' A)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_forall_exists_isCompact
      (fun r hr ↦ ⟨A, hA_cpt, fun y hy ↦ ⟨y, hy, by simp [hr.le]⟩⟩)
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    (MeasureTheory.Lp.isCompact_closure_toWeakSpace_iff_isBounded_and_forall_setIntegral_le.mp
      hA_cl).2 ε hε
  refine ⟨δ, hδ_pos, fun n S hS hμS ↦ ?_⟩
  have h_ae : ∀ᵐ t ∂μ_I, (u n : ℝ → ℝ) t = v_seq n t i := by
    simp only [u, T, ContinuousLinearMap.coe_comp, Function.comp_apply, Lp.coeFn_ofExponentLEL]
    exact P.coeFn_compLpL (p := q) (μ := μ_I) (v_seq n)
  have h_int_eq : ∫ t in S, ‖v_seq n t i‖ ∂μ_I = ∫ t in S, ‖(u n : ℝ → ℝ) t‖ ∂μ_I := by
    refine setIntegral_congr_ae hS ?_; filter_upwards [h_ae] with t ht _ using by rw [ht]
  rw [h_int_eq]; exact hδ (u n) (Set.mem_insert_of_mem x (Set.mem_range_self n)) S hS hμS

private theorem unifIntegrable_of_tendsto_toWeakSpace (a b : ℝ) {d : ℕ}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {v_seq : ℕ → LpIcc a b d q} {v : LpIcc a b d q}
    (hv : Tendsto (fun n ↦ toWeakSpace ℝ (LpIcc a b d q) (v_seq n)) atTop
      (𝓝 (toWeakSpace ℝ (LpIcc a b d q) v))) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ n, ∀ S, MeasurableSet S →
      (volume.restrict (Set.Icc a b)) S ≤ ENNReal.ofReal δ →
      ∫ t in S, ‖v_seq n t‖ ∂volume.restrict (Set.Icc a b) ≤ ε := by
  let μ_I : Measure ℝ := volume.restrict (Set.Icc a b)
  have hεd : 0 < ε / ((d : ℝ) + 1) := by positivity
  choose δ hδ_pos hδ using fun i : Fin d ↦ unifIntegrable_coord_of_tendsto_toWeakSpace a b hv i hεd
  let δ₀ := (Finset.univ : Finset (Option (Fin d))).inf' Finset.univ_nonempty (Option.elim' 1 δ)
  have h_fin_pos : 0 < δ₀ := by
    rw [Finset.lt_inf'_iff]; rintro (⟨⟩ | i) _
    · exact zero_lt_one
    · exact hδ_pos i
  refine ⟨δ₀, h_fin_pos, fun n S hS hμS ↦ ?_⟩
  have hint_v : Integrable (v_seq n) μ_I := (Lp.memLp (v_seq n)).integrable Fact.out
  have hint_coord : ∀ i : Fin d, IntegrableOn (fun t ↦ ‖v_seq n t i‖) S μ_I := fun i ↦
    (((EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).integrable_comp hint_v).norm).integrableOn
  have h_le_sum : ∫ t in S, ‖v_seq n t‖ ∂μ_I ≤ ∑ i : Fin d, ∫ t in S, ‖v_seq n t i‖ ∂μ_I := by
    rw [← integral_finsetSum Finset.univ (fun i _ ↦ hint_coord i)]
    exact integral_mono hint_v.norm.integrableOn (integrable_finsetSum _ fun i _ ↦ hint_coord i)
      fun t ↦ euclideanSpace_norm_le_sum (v_seq n t)
  refine h_le_sum.trans ((Finset.sum_le_sum fun i _ ↦ hδ i n S hS (hμS.trans
    (ENNReal.ofReal_le_ofReal (Finset.inf'_le (f := Option.elim' 1 δ)
      (Finset.mem_univ (some i)))))).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith

private theorem exists_tail_integral_le_of_tendsto_toWeakSpace (a b : ℝ) {d : ℕ}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {v_seq : ℕ → LpIcc a b d q} {v : LpIcc a b d q}
    (hv : Tendsto (fun n ↦ toWeakSpace ℝ (LpIcc a b d q) (v_seq n)) atTop
      (𝓝 (toWeakSpace ℝ (LpIcc a b d q) v))) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℕ, ∀ R ≥ R₀, ∀ n : ℕ, ∫ t in {t | (R : ℝ) < ‖v_seq n t‖},
      (‖v_seq n t‖ + 1) ∂volume.restrict (Set.Icc a b) ≤ ε := by
  let μ_I : Measure ℝ := volume.restrict (Set.Icc a b)
  obtain ⟨C, _, hC⟩ := exists_integral_norm_bound_of_tendsto_toWeakSpace a b hv
  obtain ⟨δ, hδ_pos, hδ⟩ := unifIntegrable_of_tendsto_toWeakSpace a b hv (half_pos hε)
  obtain ⟨R₁, hR₁⟩ := exists_nat_gt (C / δ); obtain ⟨R₂, hR₂⟩ := exists_nat_gt (C / (ε / 2))
  refine ⟨max 1 (max R₁ R₂), fun R hR n ↦ ?_⟩
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by have := (le_max_left 1 _).trans hR; omega)
  have hR₁_le : C / δ ≤ (R : ℝ) :=
    hR₁.le.trans (Nat.cast_le.mpr (((le_max_left R₁ R₂).trans (le_max_right 1 _)).trans hR))
  have hR₂_le : C / (ε / 2) ≤ (R : ℝ) :=
    hR₂.le.trans (Nat.cast_le.mpr (((le_max_right R₁ R₂).trans (le_max_right 1 _)).trans hR))
  let S : Set ℝ := {t | (R : ℝ) < ‖v_seq n t‖}
  have hS_meas : MeasurableSet S :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable (v_seq n)).norm.measurable
  have hint_norm : Integrable (fun t ↦ ‖v_seq n t‖) μ_I :=
    ((Lp.memLp (v_seq n)).integrable Fact.out).norm
  have h_markov : (R : ℝ) * (μ_I S).toReal ≤ C := by
    have h1 : (R : ℝ) * (μ_I S).toReal = ∫ _t in S, (R : ℝ) ∂μ_I := by
      rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
    have h2 : ∫ _t in S, (R : ℝ) ∂μ_I ≤ ∫ t in S, ‖v_seq n t‖ ∂μ_I :=
      setIntegral_mono_on (integrableOn_const (measure_ne_top μ_I S))
        hint_norm.integrableOn hS_meas fun t (ht : (R : ℝ) < ‖v_seq n t‖) ↦ ht.le
    exact (h1.trans_le (h2.trans (setIntegral_le_integral hint_norm
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)))).trans (hC n)
  have hμS_toReal : (μ_I S).toReal ≤ C / (R : ℝ) := by rwa [le_div_iff₀' hR_pos]
  have hCR_le_δ : C / (R : ℝ) ≤ δ :=
    (div_le_iff₀ hR_pos).mpr (((div_le_iff₀ hδ_pos).mp hR₁_le).trans (by rw [mul_comm]))
  have hCR_le_ε : C / (R : ℝ) ≤ ε / 2 :=
    (div_le_iff₀ hR_pos).mpr (((div_le_iff₀ (half_pos hε)).mp hR₂_le).trans (by rw [mul_comm]))
  have h_part1 : ∫ t in S, ‖v_seq n t‖ ∂μ_I ≤ ε / 2 := by
    refine hδ n S hS_meas ?_; rw [← ENNReal.ofReal_toReal (measure_ne_top μ_I S)]
    exact ENNReal.ofReal_le_ofReal (hμS_toReal.trans hCR_le_δ)
  have h_part2 : ∫ _t in S, (1 : ℝ) ∂μ_I ≤ ε / 2 := by
    rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_one]; exact hμS_toReal.trans hCR_le_ε
  rw [integral_add hint_norm.integrableOn (integrableOn_const (measure_ne_top μ_I S))]; linarith

/-! ## Countable Family of Affine Minorants and Compactness on Closed Balls -/

private theorem isConvexENNReal_convex_epigraph {E : Type*} [AddCommGroup E] [Module ℝ E]
    {g : E → ℝ≥0∞} (hg : IsConvexENNReal g) :
    Convex ℝ {p : E × ℝ | (g p.1 : EReal) ≤ (p.2 : EReal)} := by
  rintro ⟨z₁, r₁⟩ (h₁ : (g z₁ : EReal) ≤ (r₁ : EReal))
    ⟨z₂, r₂⟩ (h₂ : (g z₂ : EReal) ≤ (r₂ : EReal)) a b ha hb hab
  change (g (a • z₁ + b • z₂) : EReal) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal)
  have hr₁ : 0 ≤ r₁ := EReal.coe_le_coe_iff.mp ((EReal.coe_ennreal_nonneg (g z₁)).trans h₁)
  have hr₂ : 0 ≤ r₂ := EReal.coe_le_coe_iff.mp ((EReal.coe_ennreal_nonneg (g z₂)).trans h₂)
  have hg₁ : g z₁ ≤ ENNReal.ofReal r₁ := by
    rwa [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hr₁]
  have hg₂ : g z₂ ≤ ENNReal.ofReal r₂ := by
    rwa [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hr₂]
  have hconv : g (a • z₁ + b • z₂) ≤ ENNReal.ofReal (a * r₁ + b * r₂) :=
    (isConvexENNReal_iff.mp hg z₁ z₂ a b ha hb hab).trans
      ((add_le_add (mul_le_mul_right hg₁ _) (mul_le_mul_right hg₂ _)).trans_eq (by
        rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
          ← ENNReal.ofReal_add (mul_nonneg ha hr₁) (mul_nonneg hb hr₂)]))
  have h_er := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hconv
  rwa [EReal.coe_ennreal_ofReal, max_eq_left (add_nonneg (mul_nonneg ha hr₁) (mul_nonneg hb hr₂))]
    at h_er

private theorem lowerSemicontinuous_coe_ereal {X : Type*} [TopologicalSpace X]
    {g : X → ℝ≥0∞} (hg : LowerSemicontinuous g) : LowerSemicontinuous (fun x ↦ (g x : EReal)) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y
  induction y using EReal.rec with
  | bot => convert isClosed_empty; ext x; simp [EReal.coe_ennreal_ne_bot]
  | top => convert isClosed_univ; ext x; simp
  | coe r =>
    by_cases hr : 0 ≤ r
    · convert lowerSemicontinuous_iff_isClosed_preimage.mp hg (ENNReal.ofReal r) using 1
      ext x; simp only [Set.mem_preimage, Set.mem_Iic]
      rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hr]
    · push Not at hr; convert isClosed_empty
      ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
      exact fun hle ↦ hr.not_ge (EReal.coe_le_coe_iff.mp ((EReal.coe_ennreal_nonneg _).trans hle))

private noncomputable def affineMinorantCode (d : ℕ) : ℕ → Euc d × ℝ
  | 0 => (0, 0)
  | k + 1 => TopologicalSpace.denseSeq (Euc d × ℝ) k

private noncomputable def affineMinorantEval {d : ℕ} (k : ℕ) (z : Euc d) : ℝ :=
  inner ℝ (affineMinorantCode d k).1 z + (affineMinorantCode d k).2

private noncomputable def affineMinorantNorm {d : ℕ} (k : ℕ) : ℝ :=
  ‖(affineMinorantCode d k).1‖ + |(affineMinorantCode d k).2|

private theorem abs_affineMinorantEval_le {d : ℕ} (k : ℕ) (z : Euc d) :
    |affineMinorantEval k z| ≤ affineMinorantNorm (d := d) k * (‖z‖ + 1) := by
  dsimp [affineMinorantEval, affineMinorantNorm]
  have h1 := abs_add_le (inner ℝ (affineMinorantCode d k).1 z) (affineMinorantCode d k).2
  have h2 := abs_real_inner_le_norm (affineMinorantCode d k).1 z
  nlinarith [norm_nonneg (affineMinorantCode d k).1, abs_nonneg (affineMinorantCode d k).2,
    norm_nonneg z]

private theorem exists_affineMinorantCode_of_lt {d : ℕ} {g : Euc d → ℝ≥0∞}
    (hg_conv : IsConvexENNReal g) (hg_lsc : LowerSemicontinuous g)
    {z₀ : Euc d} {c₀ : ℝ} (hc₀ : ENNReal.ofReal c₀ < g z₀) :
    ∃ m : ℕ, ‖z₀‖ ≤ (m : ℝ) ∧ ∀ R ≥ m, ∃ (k : ℕ) (δ : ℝ), 0 < δ ∧
      affineMinorantNorm (d := d) k ≤ (m : ℝ) ∧ c₀ ≤ affineMinorantEval k z₀ ∧
      ∀ z ∈ Metric.closedBall (0 : Euc d) (R : ℝ),
        ENNReal.ofReal (affineMinorantEval k z + δ) ≤ g z := by
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_between hc₀; have hq_ne_top : q ≠ ⊤ := ne_top_of_lt hq_lt
  let c₁ : ℝ := q.toReal
  have hc₁_pos : 0 < c₁ := ENNReal.toReal_pos (pos_of_gt hq_gt).ne' hq_ne_top
  have hc₀_lt_c₁ : max c₀ 0 < c₁ := max_lt_iff.mpr
    ⟨(ENNReal.ofReal_lt_ofReal_iff hc₁_pos).mp (by rwa [ENNReal.ofReal_toReal hq_ne_top]), hc₁_pos⟩
  have hc₁_lt_g : ((c₁ : ℝ) : EReal) < (g z₀ : EReal) := by
    have h_er : (ENNReal.ofReal c₁ : EReal) < (g z₀ : EReal) :=
      EReal.coe_ennreal_lt_coe_ennreal_iff.mpr (by rwa [ENNReal.ofReal_toReal hq_ne_top])
    rwa [EReal.coe_ennreal_ofReal, max_eq_left hc₁_pos.le] at h_er
  obtain ⟨ℓ, c, hℓ_le, hℓ_eq⟩ := TauCeti.exists_affine_le_of_lt
    (isConvexENNReal_convex_epigraph hg_conv) (lowerSemicontinuous_coe_ereal hg_lsc)
    (fun x ↦ EReal.coe_ennreal_ne_bot (g x)) hc₁_lt_g
  let w : Euc d := (InnerProductSpace.toDual ℝ (Euc d)).symm ℓ
  have hw_apply : ∀ z : Euc d, ℓ z = inner ℝ w z := fun z ↦ by
    change ℓ z = InnerProductSpace.toDual ℝ (Euc d) w z; simp [w]
  let δ : ℝ := (c₁ - max c₀ 0) / 5; have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨m₁, hm₁⟩ := exists_nat_ge ‖z₀‖; obtain ⟨m₂, hm₂⟩ := exists_nat_ge (‖w‖ + |c| + 5 * δ)
  refine ⟨max m₁ m₂, hm₁.trans (Nat.cast_le.mpr (le_max_left m₁ m₂)), fun R hR ↦ ?_⟩
  have hz₀ : ‖z₀‖ ≤ (R : ℝ) := hm₁.trans (Nat.cast_le.mpr ((le_max_left m₁ m₂).trans hR))
  have hrad_pos : 0 < δ / ((R : ℝ) + 1) := by positivity
  obtain ⟨_, ⟨k₀, rfl⟩, hdist'⟩ := Metric.mem_closure_iff.mp
    (TopologicalSpace.denseRange_denseSeq (Euc d × ℝ) (w, c - 3 * δ))
    (δ / ((R : ℝ) + 1)) hrad_pos
  let p_k := TopologicalSpace.denseSeq (Euc d × ℝ) k₀
  have hdist : dist p_k (w, c - 3 * δ) < δ / ((R : ℝ) + 1) := by simpa [p_k, dist_comm] using hdist'
  have hdist_w : ‖p_k.1 - w‖ < δ / ((R : ℝ) + 1) := by
    rw [← dist_eq_norm]; exact (le_max_left _ _).trans_lt hdist
  have hdist_w_δ : ‖p_k.1 - w‖ < δ :=
    hdist_w.trans_le (div_le_self hδ_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) R]))
  have hdist_c : |p_k.2 - (c - 3 * δ)| < δ := by
    rw [← Real.dist_eq]; exact ((le_max_right _ _).trans_lt hdist).trans_le
      (div_le_self hδ_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) R]))
  have h_inner_diff : ∀ z : Euc d, ‖z‖ ≤ (R : ℝ) →
      |inner ℝ p_k.1 z - inner ℝ w z| ≤ δ := fun z hz ↦ by
    rw [← inner_sub_left]; refine (abs_real_inner_le_norm (p_k.1 - w) z).trans
      ((mul_le_mul hdist_w.le hz (norm_nonneg z) hrad_pos.le).trans ?_)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  refine ⟨k₀ + 1, δ, hδ_pos, ?_, ?_, ?_⟩
  · change ‖p_k.1‖ + |p_k.2| ≤ ((max m₁ m₂ : ℕ) : ℝ)
    have h_norm_w : ‖p_k.1‖ ≤ ‖w‖ + δ := by
      have := norm_add_le (p_k.1 - w) w; rw [sub_add_cancel] at this; linarith [hdist_w_δ.le]
    have h_abs_c : |p_k.2| ≤ |c| + 4 * δ := by
      have h1 : |p_k.2| = |(p_k.2 - (c - 3 * δ)) + (c - 3 * δ)| := by ring_nf
      have h2 := abs_add_le (p_k.2 - (c - 3 * δ)) (c - 3 * δ); have h3 := abs_sub c (3 * δ)
      have h4 : |3 * δ| = 3 * δ := abs_of_pos (by linarith); linarith [hdist_c.le]
    have hm₂_le : ‖w‖ + |c| + 5 * δ ≤ ((max m₁ m₂ : ℕ) : ℝ) :=
      hm₂.trans (Nat.cast_le.mpr (le_max_right m₁ m₂))
    linarith
  · change c₀ ≤ inner ℝ p_k.1 z₀ + p_k.2
    have h_in := (abs_sub_le_iff.mp (h_inner_diff z₀ hz₀)).2
    have h_c := (abs_sub_le_iff.mp hdist_c.le).2
    have h_z₀ : inner ℝ w z₀ + c = c₁ := by rwa [← hw_apply z₀]
    have h_max : c₀ ≤ max c₀ 0 := le_max_left c₀ 0; dsimp [δ] at h_in h_c ⊢; linarith
  · intro z hz; rw [Metric.mem_closedBall, dist_zero_right] at hz
    change ENNReal.ofReal (inner ℝ p_k.1 z + p_k.2 + δ) ≤ g z
    have h_in := (abs_sub_le_iff.mp (h_inner_diff z hz)).1
    have h_c := (abs_sub_le_iff.mp hdist_c.le).1
    have h_le : inner ℝ p_k.1 z + p_k.2 + δ ≤ ℓ z + c := by rw [hw_apply z]; linarith
    have h_of : ENNReal.ofReal (ℓ z + c) ≤ g z := by
      by_cases h_nonneg : 0 ≤ ℓ z + c
      · rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left h_nonneg]
        exact hℓ_le z
      · push Not at h_nonneg; rw [ENNReal.ofReal_of_nonpos h_nonneg.le]; exact zero_le
    exact (ENNReal.ofReal_le_ofReal h_le).trans h_of

private theorem continuous_affineMinorantEval {d : ℕ} (k : ℕ) :
    Continuous (affineMinorantEval (d := d) k) :=
  (continuous_const.inner continuous_id).add continuous_const

private theorem eventually_affineMinorantEval_le_of_ball {d : ℕ}
    {g_seq : ℕ → Euc d → ℝ≥0∞} {g_lim : Euc d → ℝ≥0∞} {k R : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (h_lsc : ∀ z ∈ Metric.closedBall (0 : Euc d) (R : ℝ), ∀ (idx : ℕ → ℕ),
      Tendsto idx atTop atTop → ∀ (z_seq : ℕ → Euc d), Tendsto z_seq atTop (𝓝 z) →
        g_lim z ≤ liminf (fun j ↦ g_seq (idx j) (z_seq j)) atTop)
    (h_le : ∀ z ∈ Metric.closedBall (0 : Euc d) (R : ℝ),
      ENNReal.ofReal (affineMinorantEval k z + δ) ≤ g_lim z) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ Metric.closedBall (0 : Euc d) (R : ℝ),
      ENNReal.ofReal (affineMinorantEval k z) ≤ g_seq n z := by
  by_contra! h_not; choose n_seq hn_ge z_seq hz_mem h_lt using h_not
  obtain ⟨z, hz_ball, σ, hσ_mono, hz_tendsto⟩ :=
    (isCompact_closedBall (0 : Euc d) (R : ℝ)).tendsto_subseq hz_mem
  let idx : ℕ → ℕ := fun j ↦ n_seq (σ j)
  have hidx : Tendsto idx atTop atTop :=
    tendsto_atTop_mono (fun j ↦ (hσ_mono.id_le j).trans (hn_ge (σ j))) tendsto_id
  have h_pos : ∀ j, 0 < affineMinorantEval k (z_seq (σ j)) := fun j ↦ by
    by_contra! h_nonpos; have := h_lt (σ j)
    rw [ENNReal.ofReal_of_nonpos h_nonpos] at this; exact not_lt_zero this
  have h_aff_tendsto :
      Tendsto (fun j ↦ affineMinorantEval k (z_seq (σ j))) atTop (𝓝 (affineMinorantEval k z)) :=
    (continuous_affineMinorantEval k).tendsto z |>.comp hz_tendsto
  have h_aff_nonneg : 0 ≤ affineMinorantEval k z :=
    ge_of_tendsto h_aff_tendsto (Filter.Eventually.of_forall fun j ↦ (h_pos j).le)
  have h_ofReal_tendsto : Tendsto (fun j ↦ ENNReal.ofReal (affineMinorantEval k (z_seq (σ j))))
      atTop (𝓝 (ENNReal.ofReal (affineMinorantEval k z))) :=
    ENNReal.continuous_ofReal.tendsto _ |>.comp h_aff_tendsto
  have h_liminf_le : liminf (fun j ↦ g_seq (idx j) (z_seq (σ j))) atTop ≤
      ENNReal.ofReal (affineMinorantEval k z) := by
    rw [← h_ofReal_tendsto.liminf_eq]
    exact Filter.liminf_le_liminf (Filter.Eventually.of_forall fun j ↦ (h_lt (σ j)).le)
  have h_chain :=
    (h_le z hz_ball).trans ((h_lsc z hz_ball idx hidx (z_seq ∘ σ) hz_tendsto).trans h_liminf_le)
  have := (ENNReal.ofReal_le_ofReal_iff h_aff_nonneg).mp h_chain; linarith

/-! ## Continuity of `evalPushforward` and Measurability of Multiplicity Along Paths -/

/-- For a fixed probability measure $\boldsymbol{\eta} \in \mathscr{P}(\Gamma_I)$, the evaluation
push-forward curve $t \mapsto {\mathsf{e}_t}_\sharp \boldsymbol{\eta}$ is continuous on
$I = [a, b]$. -/
theorem continuous_evalPushforward_time (a b : ℝ) {d : ℕ}
    (η : ProbabilityMeasure (PathSpace a b d)) :
    Continuous (fun t : Set.Icc a b ↦ evalPushforward a b t η) := by
  rw [continuous_iff_seqContinuous]; intro t_seq t ht
  rw [ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto]; intro φ
  have h_eq : ∀ s : Set.Icc a b, ∫⁻ x, (φ x : ℝ≥0∞) ∂((evalPushforward a b s η :
      ProbabilityMeasure (Euc d)) : Measure (Euc d)) =
      ∫⁻ γ, (φ (γ s) : ℝ≥0∞) ∂(η : Measure (PathSpace a b d)) := fun s ↦ by
    rw [evalPushforward_toMeasure, lintegral_map (f := fun x ↦ (φ x : ℝ≥0∞))
      (ENNReal.continuous_coe.comp φ.continuous).measurable (measurable_evalMap a b d s)]
    simp only [evalMap_apply]
  dsimp only [Function.comp_apply]; simp_rw [h_eq]; obtain ⟨C, hC⟩ := φ.isBounded_range.bddAbove
  refine tendsto_lintegral_of_dominated_convergence (μ := (η : Measure (PathSpace a b d)))
    (fun _ ↦ (C : ℝ≥0∞))
    (fun n ↦ (ENNReal.continuous_coe.comp
      (φ.continuous.comp (continuous_eval_const (t_seq n)))).measurable)
    (fun n ↦ Filter.Eventually.of_forall fun γ ↦
      ENNReal.coe_le_coe.mpr (hC (Set.mem_range_self (γ (t_seq n)))))
    (by simp) (Filter.Eventually.of_forall fun γ ↦
      (ENNReal.continuous_coe.comp φ.continuous).tendsto (γ t) |>.comp
        (γ.continuous.tendsto t |>.comp ht))

/-- For any probability measure $\boldsymbol{\eta} \in \mathscr{P}(\Gamma_I)$, the evaluation map
$(u, t) \mapsto \mathrm{Mul}_{\boldsymbol{\eta}}(t, u(t))$ is jointly Borel measurable on
$\Gamma_I \times I$. -/
theorem measurable_multiplicity_joint (a b : ℝ) {d : ℕ}
    (η : ProbabilityMeasure (PathSpace a b d)) :
    Measurable (fun p : PathSpace a b d × Set.Icc a b ↦ multiplicity a b p.2 (p.1 p.2) η) := by
  have h_usc : UpperSemicontinuous
      (fun p : PathSpace a b d × Set.Icc a b ↦ multiplicityENNReal a b p.2 (p.1 p.2) η) := by
    rw [upperSemicontinuous_iff_isClosed_preimage]; intro y; apply IsSeqClosed.isClosed
    intro p_seq p hp_mem hp_lim; change y ≤ multiplicityENNReal a b p.2 (p.1 p.2) η
    have h_port := limsup_map_measure_le_of_isUpperSemicontinuousSetValued
      (r := (id : Euc d → Euc d)) continuous_id
      (C := fun q : PathSpace a b d × Set.Icc a b ↦ ({q.1 q.2} : Set (Euc d)))
      (isUpperSemicontinuousSetValued_singleton continuous_eval)
      (fun _ ↦ isClosed_singleton) (fun q ↦ Set.singleton_nonempty (q.1 q.2)) hp_lim
      (((continuous_evalPushforward_time a b η).comp continuous_snd).tendsto p |>.comp hp_lim)
    have h_map_id : ∀ q : PathSpace a b d × Set.Icc a b,
        (((evalPushforward a b q.2 η).map id : ProbabilityMeasure (Euc d)) :
          Measure (Euc d)) {q.1 q.2} = multiplicityENNReal a b q.2 (q.1 q.2) η := fun q ↦ by
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_id, multiplicityENNReal_def]
    dsimp only [Function.comp_apply] at h_port; simp_rw [h_map_id] at h_port
    exact (Filter.le_limsup_of_frequently_le
      (Filter.Eventually.of_forall hp_mem).frequently).trans h_port
  have h_eq : (fun p : PathSpace a b d × Set.Icc a b ↦ multiplicity a b p.2 (p.1 p.2) η) =
      fun p ↦ (multiplicityENNReal a b p.2 (p.1 p.2) η).toReal :=
    funext fun p ↦ multiplicity_def a b p.2 (p.1 p.2) η
  rw [h_eq]; exact ENNReal.measurable_toReal.comp h_usc.measurable

/-- For any continuous path $u \in \Gamma_I$ and probability measure
$\boldsymbol{\eta} \in \mathscr{P}(\Gamma_I)$, the time map
$t \mapsto \mathrm{Mul}_{\boldsymbol{\eta}}(t, u(t))$ is Borel measurable on $I = [a, b]$. -/
theorem measurable_multiplicity_along_path (a b : ℝ) {d : ℕ}
    (u : PathSpace a b d) (η : ProbabilityMeasure (PathSpace a b d)) :
    Measurable (fun t : Set.Icc a b ↦ multiplicity a b t (u t) η) :=
  (measurable_multiplicity_joint a b η).comp (measurable_const.prodMk measurable_id)

/-- If $f(\cdot, \boldsymbol{\eta}, \cdot, \cdot, \cdot)$ is Borel measurable for every
$\boldsymbol{\eta} \in \mathscr{P}(\Gamma_I)$, then for every $a \le b$,
$\boldsymbol{\eta} \in \mathscr{P}(\Gamma_I)$, $u \in \Gamma_I$, and measurable
$w : \mathbb{R} \to \mathbb{R}^d$, the time integrand of $K$ is Borel measurable on $\mathbb{R}$. -/
theorem measurable_buttazzo_integrand_of_measurable (a b : ℝ) (hab : a ≤ b) {d : ℕ}
    (f : Set.Icc a b → ProbabilityMeasure (PathSpace a b d) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ≥0∞)
    (hf_meas : ∀ η : ProbabilityMeasure (PathSpace a b d),
      Measurable (fun p : Set.Icc a b × EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d) × ℝ ↦ f p.1 η p.2.1 p.2.2.1 p.2.2.2))
    (η : ProbabilityMeasure (PathSpace a b d)) (u : PathSpace a b d)
    (w : ℝ → EuclideanSpace ℝ (Fin d)) (hw : Measurable w) :
    Measurable (fun t : ℝ ↦ if ht : t ∈ Set.Icc a b then
      f ⟨t, ht⟩ η (u ⟨t, ht⟩) (w t) (multiplicity a b ⟨t, ht⟩ (u ⟨t, ht⟩) η) else 0) := by
  let g : ℝ → ℝ≥0∞ := fun t ↦
    let s : Set.Icc a b := Set.projIcc a b hab t; f s η (u s) (w t) (multiplicity a b s (u s) η)
  have hproj : Measurable (Set.projIcc a b hab) := continuous_projIcc.measurable
  have hg_meas : Measurable g := (hf_meas η).comp (hproj.prodMk
    ((u.continuous.measurable.comp hproj).prodMk
      (hw.prodMk ((measurable_multiplicity_along_path a b u η).comp hproj))))
  have h_eq : (fun t : ℝ ↦ if ht : t ∈ Set.Icc a b then
      f ⟨t, ht⟩ η (u ⟨t, ht⟩) (w t) (multiplicity a b ⟨t, ht⟩ (u ⟨t, ht⟩) η) else 0) =
      (Set.Icc a b).indicator g := funext fun t ↦ by
    by_cases ht : t ∈ Set.Icc a b
    · rw [Set.indicator_of_mem ht]; simp [ht, g, Set.projIcc_of_mem hab ht]
    · rw [Set.indicator_of_notMem ht]; simp [ht]
  rw [h_eq]; exact hg_meas.indicator measurableSet_Icc

/-! ## Finite-Selection Envelope and Theorem 3.4(i) -/

private def affineThresholdSet {d : ℕ} {q : ℝ≥0∞} {a b : ℝ}
    (v_seq : ℕ → LpIcc a b d q) (v : LpIcc a b d q) (g_seq : ℕ → ℝ → ℝ≥0∞) (k R N : ℕ) : Set ℝ :=
  {t : ℝ | ‖v t‖ ≤ (R : ℝ)} ∩ ⋂ (n : ℕ) (_ : N ≤ n), ({t : ℝ | (R : ℝ) < ‖v_seq n t‖} ∪
    {t : ℝ | ENNReal.ofReal (affineMinorantEval k (v_seq n t)) ≤ g_seq n t})

private theorem measurableSet_affineThresholdSet {d : ℕ} {q : ℝ≥0∞} {a b : ℝ}
    (v_seq : ℕ → LpIcc a b d q) (v : LpIcc a b d q)
    {g_seq : ℕ → ℝ → ℝ≥0∞} (hg_meas : ∀ n, Measurable (g_seq n)) (k R N : ℕ) :
    MeasurableSet (affineThresholdSet v_seq v g_seq k R N) :=
  (measurableSet_le (Lp.stronglyMeasurable v).norm.measurable measurable_const).inter
    (MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      (measurableSet_lt measurable_const (Lp.stronglyMeasurable (v_seq n)).norm.measurable).union
        (measurableSet_le (ENNReal.continuous_ofReal.measurable.comp
          ((continuous_affineMinorantEval k).measurable.comp
            (Lp.stronglyMeasurable (v_seq n)).measurable)) (hg_meas n)))

private theorem monotone_affineThresholdSet {d : ℕ} {q : ℝ≥0∞} {a b : ℝ}
    (v_seq : ℕ → LpIcc a b d q) (v : LpIcc a b d q) (g_seq : ℕ → ℝ → ℝ≥0∞) (k R : ℕ) :
    Monotone (affineThresholdSet v_seq v g_seq k R) := fun _ _ hN _ ht ↦
  ⟨ht.1, Set.mem_iInter₂.mpr fun n hn ↦ Set.mem_iInter₂.mp ht.2 n (hN.trans hn)⟩

private def affineUnionSet {d : ℕ} {q : ℝ≥0∞} {a b : ℝ}
    (v_seq : ℕ → LpIcc a b d q) (v : LpIcc a b d q) (g_seq : ℕ → ℝ → ℝ≥0∞) (k R : ℕ) : Set ℝ :=
  ⋃ N : ℕ, affineThresholdSet v_seq v g_seq k R N

private theorem measurableSet_affineUnionSet {d : ℕ} {q : ℝ≥0∞} {a b : ℝ}
    (v_seq : ℕ → LpIcc a b d q) (v : LpIcc a b d q)
    {g_seq : ℕ → ℝ → ℝ≥0∞} (hg_meas : ∀ n, Measurable (g_seq n)) (k R : ℕ) :
    MeasurableSet (affineUnionSet v_seq v g_seq k R) :=
  MeasurableSet.iUnion fun N ↦ measurableSet_affineThresholdSet v_seq v hg_meas k R N

private noncomputable def affineTruncEnvelope {d : ℕ} {q : ℝ≥0∞} {a b : ℝ}
    (v_seq : ℕ → LpIcc a b d q) (v : LpIcc a b d q) (g_seq : ℕ → ℝ → ℝ≥0∞) (m R M : ℕ) (t : ℝ) :
    ℝ≥0∞ :=
  ⨆ (k ∈ Finset.range (M + 1)) (_ : affineMinorantNorm (d := d) k ≤ (m : ℝ)),
    (affineUnionSet v_seq v g_seq k R).indicator
      (fun s ↦ ENNReal.ofReal (affineMinorantEval k (v s))) t

private theorem measurable_affineTruncEnvelope {d : ℕ} {q : ℝ≥0∞} {a b : ℝ}
    (v_seq : ℕ → LpIcc a b d q) (v : LpIcc a b d q)
    {g_seq : ℕ → ℝ → ℝ≥0∞} (hg_meas : ∀ n, Measurable (g_seq n)) (m R M : ℕ) :
    Measurable (affineTruncEnvelope v_seq v g_seq m R M) := by
  unfold affineTruncEnvelope
  refine Measurable.iSup fun k ↦ Measurable.iSup fun _ ↦ Measurable.iSup fun _ ↦ ?_
  exact (ENNReal.continuous_ofReal.measurable.comp
    ((continuous_affineMinorantEval k).measurable.comp
      (Lp.stronglyMeasurable v).measurable)).indicator
    (measurableSet_affineUnionSet v_seq v hg_meas k R)

private theorem monotone_affineTruncEnvelope_M {d : ℕ} {q : ℝ≥0∞} {a b : ℝ}
    (v_seq : ℕ → LpIcc a b d q) (v : LpIcc a b d q) (g_seq : ℕ → ℝ → ℝ≥0∞) (m R : ℕ) :
    Monotone (fun M ↦ affineTruncEnvelope v_seq v g_seq m R M) := fun _ _ hM _ ↦ by
  unfold affineTruncEnvelope; refine iSup_mono fun k ↦ iSup_mono' fun hk ↦
    ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le (Nat.add_le_add_right hM 1)), le_rfl⟩

private theorem lintegral_affineTruncEnvelope_le (a b : ℝ) {d : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {v_seq : ℕ → LpIcc a b d q} {v : LpIcc a b d q}
    (hv : Tendsto (fun n ↦ toWeakSpace ℝ (LpIcc a b d q) (v_seq n)) atTop
      (𝓝 (toWeakSpace ℝ (LpIcc a b d q) v)))
    {g_seq : ℕ → ℝ → ℝ≥0∞} (hg_meas : ∀ n, Measurable (g_seq n)) (m R M : ℕ) :
    ∫⁻ t, affineTruncEnvelope v_seq v g_seq m R M t ∂volume.restrict (Set.Icc a b) ≤
      liminf (fun n ↦ ∫⁻ t, g_seq n t ∂volume.restrict (Set.Icc a b)) atTop +
        ⨆ n : ℕ, ENNReal.ofReal ((m : ℝ) * ∫ t in {t | (R : ℝ) < ‖v_seq n t‖},
          (‖v_seq n t‖ + 1) ∂volume.restrict (Set.Icc a b)) := by
  classical
  let μ_I : Measure ℝ := volume.restrict (Set.Icc a b)
  let I_M : Finset ℕ :=
    (Finset.range (M + 1)).filter fun k ↦ affineMinorantNorm (d := d) k ≤ (m : ℝ)
  let A : ℕ → Set ℝ := fun k ↦ affineUnionSet v_seq v g_seq k R
  let B : ℕ → Set ℝ := fun k ↦ if k ∈ I_M then
    A k ∩ {t : ℝ | 0 ≤ affineMinorantEval k (v t)} ∩ ⋂ j ∈ I_M, ({t : ℝ | t ∉ A j} ∪
      {t : ℝ | affineMinorantEval j (v t) ≤ affineMinorantEval k (v t)}) else ∅
  let S : ℕ → Set ℝ := fun k ↦ B k \ ⋃ j ∈ Finset.range k, B j
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦
    measurableSet_affineUnionSet v_seq v hg_meas k R
  have haff_meas : ∀ k, Measurable (fun t : ℝ ↦ affineMinorantEval k (v t)) := fun k ↦
    (continuous_affineMinorantEval k).measurable.comp (Lp.stronglyMeasurable v).measurable
  have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦ by
    dsimp only [B]; split_ifs with hk
    · exact ((hA_meas k).inter (measurableSet_le measurable_const (haff_meas k))).inter
        (I_M.measurableSet_biInter fun j _ ↦
          (hA_meas j).compl.union (measurableSet_le (haff_meas j) (haff_meas k)))
    · exact MeasurableSet.empty
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦
    (hB_meas k).diff ((Finset.range k).measurableSet_biUnion fun j _ ↦ hB_meas j)
  have hS_disj : Set.PairwiseDisjoint (↑(Finset.range (M + 1)) : Set ℕ) S := by
    intro k₁ _ k₂ _ hne; rw [Function.onFun, Set.disjoint_iff_inter_eq_empty]
    ext t; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro ht₁ ht₂; rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ht₂.2 (Set.mem_biUnion (Finset.mem_range.mpr hlt) ht₁.1)
    · exact ht₁.2 (Set.mem_biUnion (Finset.mem_range.mpr hgt) ht₂.1)
  have hS_B : ∀ k, ∀ t ∈ S k, k ∈ I_M ∧ t ∈ A k ∧ 0 ≤ affineMinorantEval k (v t) := fun k t ht ↦ by
    have hBt : t ∈ B k := ht.1; dsimp only [B] at hBt; split_ifs at hBt with hk
    · exact ⟨hk, hBt.1.1, hBt.1.2⟩
    · exact False.elim hBt
  have hS_sub_A : ∀ k, S k ⊆ A k := fun k t ht ↦ (hS_B k t ht).2.1
  have hS_norm_le : ∀ k, ∀ t ∈ S k, affineMinorantNorm (d := d) k ≤ (m : ℝ) := fun k t ht ↦
    (Finset.mem_filter.mp (hS_B k t ht).1).2
  have hS_nonneg : ∀ k, ∀ t ∈ S k, 0 ≤ affineMinorantEval k (v t) := fun k t ht ↦ (hS_B k t ht).2.2
  have h_ptwise : ∀ t : ℝ, affineTruncEnvelope v_seq v g_seq m R M t ≤ ∑ k ∈ Finset.range (M + 1),
      (S k).indicator (fun s ↦ ENNReal.ofReal (affineMinorantEval k (v s))) t := by
    intro t; unfold affineTruncEnvelope
    refine iSup₂_le fun k₀ hk₀_range ↦ iSup_le fun hk₀_norm ↦ ?_
    have hk₀_IM : k₀ ∈ I_M := Finset.mem_filter.mpr ⟨hk₀_range, hk₀_norm⟩
    by_cases htA : t ∈ A k₀
    · rw [Set.indicator_of_mem htA]
      by_cases ht_pos : 0 ≤ affineMinorantEval k₀ (v t)
      · let J : Finset ℕ := I_M.filter fun j ↦ t ∈ A j
        have hk₀_J : k₀ ∈ J := Finset.mem_filter.mpr ⟨hk₀_IM, htA⟩
        obtain ⟨k₁, hk₁_J, hk₁_max⟩ :=
          J.exists_max_image (fun j ↦ affineMinorantEval j (v t)) ⟨k₀, hk₀_J⟩
        have hk₁_IM : k₁ ∈ I_M := (Finset.mem_filter.mp hk₁_J).1
        have hk₁_B : t ∈ B k₁ := by
          dsimp only [B]; rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk₁_IM))]
          refine ⟨⟨(Finset.mem_filter.mp hk₁_J).2, ht_pos.trans (hk₁_max k₀ hk₀_J)⟩,
            Set.mem_biInter fun j hj ↦ ?_⟩
          by_cases htj : t ∈ A j
          · exact Or.inr (hk₁_max j (Finset.mem_filter.mpr ⟨hj, htj⟩))
          · exact Or.inl htj
        let JB : Finset ℕ := I_M.filter fun j ↦ t ∈ B j
        have hk₁_JB : k₁ ∈ JB := Finset.mem_filter.mpr ⟨hk₁_IM, hk₁_B⟩
        let ks : ℕ := JB.min' ⟨k₁, hk₁_JB⟩; have hks_JB : ks ∈ JB := JB.min'_mem ⟨k₁, hk₁_JB⟩
        have hks_IM : ks ∈ I_M := (Finset.mem_filter.mp hks_JB).1
        have hks_B : t ∈ B ks := (Finset.mem_filter.mp hks_JB).2
        have hks_S : t ∈ S ks := by
          refine ⟨hks_B, ?_⟩; rw [Set.mem_iUnion₂]; rintro ⟨j, hj_lt, hj_B⟩
          have hj_IM : j ∈ I_M := by
            dsimp only [B] at hj_B; split_ifs at hj_B with hj
            · exact hj
            · exact False.elim hj_B
          exact (Finset.mem_range.mp hj_lt).not_ge
            (JB.min'_le j (Finset.mem_filter.mpr ⟨hj_IM, hj_B⟩))
        have h_le_ks : affineMinorantEval k₀ (v t) ≤ affineMinorantEval ks (v t) := by
          dsimp only [B] at hks_B; rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hks_IM))] at hks_B
          rcases Set.mem_iInter₂.mp hks_B.2 k₀ hk₀_IM with hnot | hle
          · exact False.elim (hnot htA)
          · exact hle
        refine (ENNReal.ofReal_le_ofReal h_le_ks).trans ?_
        rw [← Set.indicator_of_mem hks_S (fun s ↦ ENNReal.ofReal (affineMinorantEval ks (v s)))]
        exact Finset.single_le_sum
          (f := fun k ↦ (S k).indicator (fun s ↦ ENNReal.ofReal (affineMinorantEval k (v s))) t)
          (fun _ _ ↦ zero_le) (Finset.mem_filter.mp hks_IM).1
      · push Not at ht_pos; rw [ENNReal.ofReal_of_nonpos ht_pos.le]; exact zero_le
    · rw [Set.indicator_of_notMem htA]; exact zero_le
  have hint_v : Integrable v μ_I := (Lp.memLp v).integrable Fact.out
  have hint_aff_v : ∀ k, Integrable (fun t ↦ affineMinorantEval k (v t)) μ_I := fun k ↦
    ((innerSL ℝ (affineMinorantCode d k).1).integrable_comp hint_v).add
      (integrable_const (affineMinorantCode d k).2)
  have h_lhs_le : ∫⁻ t, affineTruncEnvelope v_seq v g_seq m R M t ∂μ_I ≤
      ENNReal.ofReal (∑ k ∈ Finset.range (M + 1), ∫ t in S k, affineMinorantEval k (v t) ∂μ_I) := by
    refine (lintegral_mono h_ptwise).trans ?_
    rw [lintegral_finsetSum (Finset.range (M + 1))
      (f := fun k t ↦ (S k).indicator (fun s ↦ ENNReal.ofReal (affineMinorantEval k (v s))) t)
      (fun k _ ↦ (ENNReal.continuous_ofReal.measurable.comp (haff_meas k)).indicator (hS_meas k))]
    have h_ind : ∀ k ∈ Finset.range (M + 1),
        ∫⁻ t, (S k).indicator (fun s ↦ ENNReal.ofReal (affineMinorantEval k (v s))) t ∂μ_I =
          ENNReal.ofReal (∫ t in S k, affineMinorantEval k (v t) ∂μ_I) := fun k _ ↦ by
      rw [lintegral_indicator (hS_meas k)]
      exact (ofReal_integral_eq_lintegral_ofReal (hint_aff_v k).integrableOn
        ((ae_restrict_iff' (hS_meas k)).mpr (Filter.Eventually.of_forall (hS_nonneg k)))).symm
    rw [Finset.sum_congr rfl h_ind,
      ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ setIntegral_nonneg (hS_meas k) (hS_nonneg k)]
  refine h_lhs_le.trans ?_
  have h_weak_sum : Tendsto (fun n ↦ ∑ k ∈ Finset.range (M + 1),
      ∫ t in S k, affineMinorantEval k (v_seq n t) ∂μ_I) atTop
      (𝓝 (∑ k ∈ Finset.range (M + 1), ∫ t in S k, affineMinorantEval k (v t) ∂μ_I)) := by
    refine tendsto_finsetSum _ fun k _ ↦ ?_
    have h_split : ∀ V : LpIcc a b d q, ∫ t in S k, affineMinorantEval k (V t) ∂μ_I =
        (∫ t in S k, inner ℝ (affineMinorantCode d k).1 (V t) ∂μ_I) +
          ∫ _t in S k, (affineMinorantCode d k).2 ∂μ_I := fun V ↦
      integral_add (((innerSL ℝ (affineMinorantCode d k).1).integrable_comp
        ((Lp.memLp V).integrable Fact.out)).integrableOn)
        (integrableOn_const (measure_ne_top μ_I (S k)))
    simp_rw [h_split]; exact (tendsto_setIntegral_inner_of_tendsto_toWeakSpace a b hv
      (affineMinorantCode d k).1 (S k)).add tendsto_const_nhds
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let ε_r : ℝ := (ε : ℝ) / ((m : ℝ) + 1) / ((M : ℝ) + 1) / 4
  have hε_r_pos : 0 < ε_r := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := unifIntegrable_of_tendsto_toWeakSpace a b hv hε_r_pos
  let δ₁ : ℝ := min δ ε_r; have hδ₁_pos : 0 < δ₁ := lt_min hδ_pos hε_r_pos
  have h_ex_N : ∀ k : ℕ, ∃ N_k : ℕ, ∀ N ≥ N_k,
      μ_I (A k \ affineThresholdSet v_seq v g_seq k R N) ≤ ENNReal.ofReal δ₁ := fun k ↦ by
    have h_inter : (⋂ N : ℕ, (A k \ affineThresholdSet v_seq v g_seq k R N)) = ∅ := by
      ext t
      simp only [Set.mem_iInter, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_forall]
      by_cases htA : t ∈ A k
      · rcases Set.mem_iUnion.mp htA with ⟨N, hN⟩; exact ⟨N, fun h ↦ h.2 hN⟩
      · exact ⟨0, fun h ↦ htA h.1⟩
    have h_lim := tendsto_measure_iInter_atTop (μ := μ_I)
      (s := fun N ↦ A k \ affineThresholdSet v_seq v g_seq k R N)
      (fun N ↦ ((hA_meas k).diff
        (measurableSet_affineThresholdSet v_seq v hg_meas k R N)).nullMeasurableSet)
      (fun _ _ hN ↦ Set.sdiff_subset_sdiff_right
        (monotone_affineThresholdSet v_seq v g_seq k R hN)) ⟨0, measure_ne_top μ_I _⟩
    rw [h_inter, measure_empty] at h_lim
    exact eventually_atTop.mp (h_lim.eventually (Iic_mem_nhds (ENNReal.ofReal_pos.mpr hδ₁_pos)))
  choose N_k hN_k using h_ex_N; let N : ℕ := (Finset.range (M + 1)).sup N_k
  have h_bad1_le : ∀ k ∈ Finset.range (M + 1), ∀ n : ℕ,
      ∫ t in S k \ affineThresholdSet v_seq v g_seq k R N,
        affineMinorantEval k (v_seq n t) ∂μ_I ≤ (m : ℝ) * (2 * ε_r) := fun k hk n ↦ by
    let D₁ : Set ℝ := S k \ affineThresholdSet v_seq v g_seq k R N
    have hD₁_meas : MeasurableSet D₁ :=
      (hS_meas k).diff (measurableSet_affineThresholdSet v_seq v hg_meas k R N)
    have hμ_D₁ : μ_I D₁ ≤ ENNReal.ofReal δ₁ :=
      (measure_mono (Set.sdiff_subset_sdiff_left (hS_sub_A k))).trans (hN_k k N (Finset.le_sup hk))
    have hint_vn : Integrable (v_seq n) μ_I := (Lp.memLp (v_seq n)).integrable Fact.out
    have h_le1 : ∫ t in D₁, affineMinorantEval k (v_seq n t) ∂μ_I ≤
        ∫ t in D₁, (m : ℝ) * (‖v_seq n t‖ + 1) ∂μ_I :=
      setIntegral_mono_on (((innerSL ℝ (affineMinorantCode d k).1).integrable_comp hint_vn).add
        (integrable_const (affineMinorantCode d k).2)).integrableOn
        (((hint_vn.norm.add (integrable_const 1)).const_mul (m : ℝ)).integrableOn)
        hD₁_meas fun t ht ↦
        (le_abs_self _).trans ((abs_affineMinorantEval_le k (v_seq n t)).trans
          (mul_le_mul_of_nonneg_right (hS_norm_le k t ht.1) (by positivity)))
    rw [integral_const_mul,
      integral_add hint_vn.norm.integrableOn (integrableOn_const (measure_ne_top μ_I D₁)),
      setIntegral_const, Measure.real_def, smul_eq_mul, mul_one] at h_le1
    have h_norm_D₁ := hδ n D₁ hD₁_meas (hμ_D₁.trans (ENNReal.ofReal_le_ofReal (min_le_left δ ε_r)))
    have h_meas_D₁ : (μ_I D₁).toReal ≤ ε_r :=
      (ENNReal.toReal_le_of_le_ofReal hδ₁_pos.le hμ_D₁).trans (min_le_right δ ε_r)
    exact h_le1.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m))
  have hε2_pos : (0 : ℝ) < (ε : ℝ) / 2 := half_pos (ENNReal.coe_pos.mp (by simpa using hε))
  have h_ev_weak : ∀ᶠ n in atTop,
      (∑ k ∈ Finset.range (M + 1), ∫ t in S k, affineMinorantEval k (v t) ∂μ_I) ≤
        (∑ k ∈ Finset.range (M + 1), ∫ t in S k, affineMinorantEval k (v_seq n t) ∂μ_I) +
          (ε : ℝ) / 2 := by
    filter_upwards [(Metric.tendsto_nhds.mp h_weak_sum) ((ε : ℝ) / 2) hε2_pos] with n hn
    rw [Real.dist_eq] at hn; linarith [(abs_sub_lt_iff.mp hn).2]
  have h_ev_bound : ∀ᶠ n in atTop,
      ENNReal.ofReal (∑ k ∈ Finset.range (M + 1), ∫ t in S k, affineMinorantEval k (v t) ∂μ_I) ≤
      (∫⁻ t, g_seq n t ∂μ_I) + ((⨆ j : ℕ, ENNReal.ofReal
        ((m : ℝ) * ∫ t in {t | (R : ℝ) < ‖v_seq j t‖}, (‖v_seq j t‖ + 1) ∂μ_I)) +
        (ε : ℝ≥0∞)) := by
    filter_upwards [Filter.eventually_ge_atTop N, h_ev_weak] with n hn h_wk
    let T_n : Set ℝ := {t : ℝ | ‖v_seq n t‖ ≤ (R : ℝ)}
    have hT_n_meas : MeasurableSet T_n :=
      measurableSet_le (Lp.stronglyMeasurable (v_seq n)).norm.measurable measurable_const
    let S₁ : ℕ → Set ℝ := fun k ↦ S k ∩ affineThresholdSet v_seq v g_seq k R N
    let D₁ : ℕ → Set ℝ := fun k ↦ S k \ affineThresholdSet v_seq v g_seq k R N
    let G : ℕ → Set ℝ := fun k ↦ S₁ k ∩ T_n; let D₂ : ℕ → Set ℝ := fun k ↦ S₁ k \ T_n
    have hS₁_meas : ∀ k, MeasurableSet (S₁ k) := fun k ↦
      (hS_meas k).inter (measurableSet_affineThresholdSet v_seq v hg_meas k R N)
    have hG_meas : ∀ k, MeasurableSet (G k) := fun k ↦ (hS₁_meas k).inter hT_n_meas
    have hD₂_meas : ∀ k, MeasurableSet (D₂ k) := fun k ↦ (hS₁_meas k).diff hT_n_meas
    have hint_vn : Integrable (v_seq n) μ_I := (Lp.memLp (v_seq n)).integrable Fact.out
    have hint_aff_vn : ∀ k, Integrable (fun t ↦ affineMinorantEval k (v_seq n t)) μ_I := fun k ↦
      ((innerSL ℝ (affineMinorantCode d k).1).integrable_comp hint_vn).add
        (integrable_const (affineMinorantCode d k).2)
    have h_decomp : ∀ k, ∫ t in S k, affineMinorantEval k (v_seq n t) ∂μ_I =
        (∫ t in G k, affineMinorantEval k (v_seq n t) ∂μ_I) +
          (∫ t in D₂ k, affineMinorantEval k (v_seq n t) ∂μ_I) +
          (∫ t in D₁ k, affineMinorantEval k (v_seq n t) ∂μ_I) := fun k ↦ by
      have h1 := integral_inter_add_sdiff (measurableSet_affineThresholdSet v_seq v hg_meas k R N)
        (hint_aff_vn k).integrableOn (s := S k)
      have h2 := integral_inter_add_sdiff hT_n_meas (hint_aff_vn k).integrableOn (s := S₁ k)
      linarith
    have h_G_le : ENNReal.ofReal (∑ k ∈ Finset.range (M + 1),
        ∫ t in G k, affineMinorantEval k (v_seq n t) ∂μ_I) ≤ ∫⁻ t, g_seq n t ∂μ_I := by
      have hG_disj : Set.PairwiseDisjoint (↑(Finset.range (M + 1)) : Set ℕ) G :=
        hS_disj.mono fun k ↦ Set.inter_subset_left.trans Set.inter_subset_left
      have hint_max : ∀ k,
          IntegrableOn (fun t ↦ max (affineMinorantEval k (v_seq n t)) 0) (G k) μ_I := fun k ↦
        ((hint_aff_vn k).pos_part).integrableOn
      have h_le_max :
          (∑ k ∈ Finset.range (M + 1), ∫ t in G k, affineMinorantEval k (v_seq n t) ∂μ_I) ≤
            ∑ k ∈ Finset.range (M + 1), ∫ t in G k, max (affineMinorantEval k (v_seq n t)) 0 ∂μ_I :=
        Finset.sum_le_sum fun k _ ↦ setIntegral_mono_on (hint_aff_vn k).integrableOn
          (hint_max k) (hG_meas k) fun _ _ ↦ le_max_left _ _
      calc
        ENNReal.ofReal
            (∑ k ∈ Finset.range (M + 1), ∫ t in G k, affineMinorantEval k (v_seq n t) ∂μ_I)
          ≤ ∑ k ∈ Finset.range (M + 1),
              ENNReal.ofReal (∫ t in G k, max (affineMinorantEval k (v_seq n t)) 0 ∂μ_I) := by
            rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦
              setIntegral_nonneg (hG_meas k) fun _ _ ↦ le_max_right _ _]
            exact ENNReal.ofReal_le_ofReal h_le_max
        _ = ∑ k ∈ Finset.range (M + 1),
              ∫⁻ t in G k, ENNReal.ofReal (affineMinorantEval k (v_seq n t)) ∂μ_I := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [ofReal_integral_eq_lintegral_ofReal (hint_max k)
              (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _)]
            refine setLIntegral_congr_fun (hG_meas k) fun t _ ↦ ?_
            by_cases hr : 0 ≤ affineMinorantEval k (v_seq n t)
            · rw [max_eq_left hr]
            · push Not at hr
              rw [max_eq_right hr.le, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hr.le]
        _ ≤ ∑ k ∈ Finset.range (M + 1), ∫⁻ t in G k, g_seq n t ∂μ_I :=
            Finset.sum_le_sum fun k _ ↦ setLIntegral_mono (hg_meas n) fun t ht ↦
              (Set.mem_iInter₂.mp ht.1.2.2 n hn).resolve_left
                (not_lt_of_ge (show ‖v_seq n t‖ ≤ (R : ℝ) from ht.2))
        _ ≤ ∫⁻ t, g_seq n t ∂μ_I := by
            rw [← lintegral_biUnion_finset hG_disj (fun k _ ↦ hG_meas k)]
            exact setLIntegral_le_lintegral _ _
    have h_D₂_le :
        (∑ k ∈ Finset.range (M + 1), ∫ t in D₂ k, affineMinorantEval k (v_seq n t) ∂μ_I) ≤
          (m : ℝ) * ∫ t in {t | (R : ℝ) < ‖v_seq n t‖}, (‖v_seq n t‖ + 1) ∂μ_I := by
      have hD₂_disj : Set.Pairwise (↑(Finset.range (M + 1))) (Function.onFun Disjoint D₂) :=
        hS_disj.mono fun k ↦ Set.sdiff_subset.trans Set.inter_subset_left
      have hint_w : Integrable (fun t ↦ (m : ℝ) * (‖v_seq n t‖ + 1)) μ_I :=
        (hint_vn.norm.add (integrable_const 1)).const_mul (m : ℝ)
      calc
        (∑ k ∈ Finset.range (M + 1), ∫ t in D₂ k, affineMinorantEval k (v_seq n t) ∂μ_I)
          ≤ ∑ k ∈ Finset.range (M + 1), ∫ t in D₂ k, (m : ℝ) * (‖v_seq n t‖ + 1) ∂μ_I :=
            Finset.sum_le_sum fun k _ ↦ setIntegral_mono_on (hint_aff_vn k).integrableOn
              hint_w.integrableOn (hD₂_meas k) fun t ht ↦
                (le_abs_self _).trans ((abs_affineMinorantEval_le k (v_seq n t)).trans
                  (mul_le_mul_of_nonneg_right (hS_norm_le k t ht.1.1) (by positivity)))
        _ ≤ ∫ t in {t | (R : ℝ) < ‖v_seq n t‖}, (m : ℝ) * (‖v_seq n t‖ + 1) ∂μ_I := by
            rw [← integral_biUnion_finset (Finset.range (M + 1))
              (fun k _ ↦ hD₂_meas k) hD₂_disj (fun _ _ ↦ hint_w.integrableOn)]
            have hsub : (⋃ k ∈ Finset.range (M + 1), D₂ k) ⊆ {t | (R : ℝ) < ‖v_seq n t‖} :=
              fun t ht ↦ by
                rcases Set.mem_iUnion₂.mp ht with ⟨k, _, htk⟩
                exact lt_of_not_ge (show ¬ ‖v_seq n t‖ ≤ (R : ℝ) from htk.2)
            exact setIntegral_mono_set hint_w.integrableOn
              (Filter.Eventually.of_forall fun _ ↦ by positivity) hsub.eventuallySubset
        _ = (m : ℝ) * ∫ t in {t | (R : ℝ) < ‖v_seq n t‖}, (‖v_seq n t‖ + 1) ∂μ_I :=
            integral_const_mul _ _
    have h_D₁_le :
        (∑ k ∈ Finset.range (M + 1), ∫ t in D₁ k, affineMinorantEval k (v_seq n t) ∂μ_I) ≤
          (ε : ℝ) / 2 := by
      refine (Finset.sum_le_sum fun k hk ↦ h_bad1_le k hk n).trans ?_
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      dsimp [ε_r]; have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      have h_eq : ((M : ℝ) + 1) * (((m : ℝ) + 1) * (2 * ((ε : ℝ) / ((m : ℝ) + 1) /
          ((M : ℝ) + 1) / 4))) = (ε : ℝ) / 2 := by field_simp; ring
      nlinarith [(ε : ℝ≥0).coe_nonneg]
    have h_real_chain : (∑ k ∈ Finset.range (M + 1), ∫ t in S k, affineMinorantEval k (v t) ∂μ_I) ≤
        (∑ k ∈ Finset.range (M + 1), ∫ t in G k, affineMinorantEval k (v_seq n t) ∂μ_I) +
          ((m : ℝ) * ∫ t in {t | (R : ℝ) < ‖v_seq n t‖}, (‖v_seq n t‖ + 1) ∂μ_I + (ε : ℝ)) := by
      have h_sum_decomp :
          (∑ k ∈ Finset.range (M + 1), ∫ t in S k, affineMinorantEval k (v_seq n t) ∂μ_I) =
            (∑ k ∈ Finset.range (M + 1), ∫ t in G k, affineMinorantEval k (v_seq n t) ∂μ_I) +
            (∑ k ∈ Finset.range (M + 1), ∫ t in D₂ k, affineMinorantEval k (v_seq n t) ∂μ_I) +
            (∑ k ∈ Finset.range (M + 1), ∫ t in D₁ k, affineMinorantEval k (v_seq n t) ∂μ_I) := by
        simp_rw [h_decomp, Finset.sum_add_distrib]
      linarith
    refine ((ENNReal.ofReal_le_ofReal h_real_chain).trans
      (ENNReal.ofReal_add_le.trans (add_le_add_right ENNReal.ofReal_add_le _))).trans ?_
    refine add_le_add h_G_le (add_le_add ?_ (by simp))
    exact le_iSup (fun j : ℕ ↦ ENNReal.ofReal
      ((m : ℝ) * ∫ t in {t | (R : ℝ) < ‖v_seq j t‖}, (‖v_seq j t‖ + 1) ∂μ_I)) n
  rw [add_assoc, ← tsub_le_iff_right]; refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [h_ev_bound] with n hn using tsub_le_iff_right.mpr hn

/-- **Theorem 3.4(i)**:
Sequential lower semicontinuity of $K(u, v, \boldsymbol{\eta})$ with respect to strong convergence
in $\Gamma_I$, weak convergence in $L^q(I; \mathbb{R}^d)$, and narrow convergence in
$\mathscr{P}(\Gamma_I)$. -/
theorem thm_butlsc_i (a b : ℝ) (hab : a ≤ b) {d : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (f : Set.Icc a b → ProbabilityMeasure (PathSpace a b d) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ≥0∞)
    (hf_meas : ∀ η : ProbabilityMeasure (PathSpace a b d),
      Measurable (fun p : Set.Icc a b × EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d) × ℝ ↦ f p.1 η p.2.1 p.2.2.1 p.2.2.2))
    (hf_lsc : ∀ᵐ t ∂volume.restrict (Set.Icc a b), ∀ ht : t ∈ Set.Icc a b,
      ∀ ⦃yz : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)⦄
        ⦃η : ProbabilityMeasure (PathSpace a b d)⦄ ⦃s : ℝ⦄, s ∈ Set.Icc (0 : ℝ) 1 →
        ∀ ⦃yz_seq : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)⦄
          ⦃η_seq : ℕ → ProbabilityMeasure (PathSpace a b d)⦄ ⦃s_seq : ℕ → ℝ⦄,
          (∀ n, s_seq n ∈ Set.Icc (0 : ℝ) 1) →
          Tendsto yz_seq atTop (𝓝 yz) → Tendsto η_seq atTop (𝓝 η) → Tendsto s_seq atTop (𝓝 s) →
          f ⟨t, ht⟩ η yz.1 yz.2 s ≤
            liminf (fun n ↦ f ⟨t, ht⟩ (η_seq n) (yz_seq n).1 (yz_seq n).2 (s_seq n)) atTop)
    (hf_conv : ∀ᵐ t ∂volume.restrict (Set.Icc a b), ∀ ht : t ∈ Set.Icc a b,
      ∀ (η : ProbabilityMeasure (PathSpace a b d)) (y : EuclideanSpace ℝ (Fin d)),
        ∀ s ∈ Set.Icc (0 : ℝ) 1, IsConvexENNReal (fun z ↦ f ⟨t, ht⟩ η y z s))
    (hf_anti : ∀ᵐ t ∂volume.restrict (Set.Icc a b), ∀ ht : t ∈ Set.Icc a b,
      ∀ (y z : EuclideanSpace ℝ (Fin d)) (η : ProbabilityMeasure (PathSpace a b d)),
        AntitoneOn (fun s ↦ f ⟨t, ht⟩ η y z s) (Set.Icc (0 : ℝ) 1))
    {u_seq : ℕ → PathSpace a b d} {u : PathSpace a b d} (hu : Tendsto u_seq atTop (𝓝 u))
    {v_seq : ℕ → Lp (EuclideanSpace ℝ (Fin d)) q (volume.restrict (Set.Icc a b))}
    {v : Lp (EuclideanSpace ℝ (Fin d)) q (volume.restrict (Set.Icc a b))}
    (hv : Tendsto (fun n ↦ toWeakSpace ℝ
      (Lp (EuclideanSpace ℝ (Fin d)) q (volume.restrict (Set.Icc a b))) (v_seq n)) atTop
      (𝓝 (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin d)) q (volume.restrict (Set.Icc a b))) v)))
    {η_seq : ℕ → ProbabilityMeasure (PathSpace a b d)}
    {η : ProbabilityMeasure (PathSpace a b d)} (hη : Tendsto η_seq atTop (𝓝 η)) :
    buttazzoFunctional a b f u v η ≤
      liminf (fun n ↦ buttazzoFunctional a b f (u_seq n) (v_seq n) (η_seq n)) atTop := by
  let μ_I : Measure ℝ := volume.restrict (Set.Icc a b)
  let g_seq : ℕ → ℝ → ℝ≥0∞ := fun n t ↦ if ht : t ∈ Set.Icc a b then
    f ⟨t, ht⟩ (η_seq n) (u_seq n ⟨t, ht⟩) (v_seq n t)
      (multiplicity a b ⟨t, ht⟩ (u_seq n ⟨t, ht⟩) (η_seq n)) else 0
  let g_lim : ℝ → ℝ≥0∞ := fun t ↦ if ht : t ∈ Set.Icc a b then
    f ⟨t, ht⟩ η (u ⟨t, ht⟩) (v t) (multiplicity a b ⟨t, ht⟩ (u ⟨t, ht⟩) η) else 0
  have hg_meas : ∀ n, Measurable (g_seq n) := fun n ↦
    measurable_buttazzo_integrand_of_measurable a b hab f hf_meas (η_seq n) (u_seq n)
      (v_seq n) (Lp.stronglyMeasurable (v_seq n)).measurable
  let Ψ_R : ℕ → ℕ → ℝ → ℝ≥0∞ := fun m R t ↦ ⨆ M : ℕ, affineTruncEnvelope v_seq v g_seq m R M t
  let Ψ : ℕ → ℝ → ℝ≥0∞ := fun m t ↦ ⨅ (R : ℕ) (_ : m ≤ R), Ψ_R m R t
  have hΨ_R_meas : ∀ m R, Measurable (Ψ_R m R) := fun m R ↦
    Measurable.iSup fun M ↦ measurable_affineTruncEnvelope v_seq v hg_meas m R M
  have hΨ_meas : ∀ m, Measurable (Ψ m) := fun m ↦
    Measurable.iInf fun R ↦ Measurable.iInf fun _ ↦ hΨ_R_meas m R
  have hΨ_mono : Monotone Ψ := fun m₁ m₂ hm t ↦
    le_iInf₂ fun R hR ↦ iInf₂_le_of_le R (hm.trans hR)
      (iSup_mono fun _ ↦ iSup₂_mono fun _ _ ↦ iSup_mono' fun hk ↦
        ⟨hk.trans (Nat.cast_le.mpr hm), le_rfl⟩)
  have hΨ_R_int : ∀ m R : ℕ, ∫⁻ t, Ψ_R m R t ∂μ_I ≤
      liminf (fun n ↦ ∫⁻ t, g_seq n t ∂μ_I) atTop + ⨆ n : ℕ, ENNReal.ofReal
        ((m : ℝ) * ∫ t in {t | (R : ℝ) < ‖v_seq n t‖}, (‖v_seq n t‖ + 1) ∂μ_I) := fun m R ↦ by
    dsimp only [Ψ_R]
    rw [lintegral_iSup (fun M ↦ measurable_affineTruncEnvelope v_seq v hg_meas m R M)
      (monotone_affineTruncEnvelope_M v_seq v g_seq m R)]
    exact iSup_le (lintegral_affineTruncEnvelope_le a b hv hg_meas m R)
  have hΨ_int : ∀ m : ℕ, ∫⁻ t, Ψ m t ∂μ_I ≤
      liminf (fun n ↦ ∫⁻ t, g_seq n t ∂μ_I) atTop := fun m ↦ by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hεm : (0 : ℝ) < (ε : ℝ) / ((m : ℝ) + 1) := by positivity
    obtain ⟨R₀, hR₀⟩ := exists_tail_integral_le_of_tendsto_toWeakSpace a b hv hεm
    let R : ℕ := max m R₀
    have h_le_R : ∫⁻ t, Ψ m t ∂μ_I ≤ ∫⁻ t, Ψ_R m R t ∂μ_I :=
      lintegral_mono fun t ↦ iInf₂_le R (le_max_left m R₀)
    refine (h_le_R.trans (hΨ_R_int m R)).trans (add_le_add_right (iSup_le fun n ↦ ?_) _)
    have h_tail :
        (m : ℝ) * ∫ t in {t | (R : ℝ) < ‖v_seq n t‖}, (‖v_seq n t‖ + 1) ∂μ_I ≤ (ε : ℝ) := by
      refine (mul_le_mul_of_nonneg_left (hR₀ R (le_max_right m R₀) n) (Nat.cast_nonneg m)).trans ?_
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith [(ε : ℝ≥0).coe_nonneg]
    simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal h_tail
  have h_ae_le : ∀ᵐ t ∂μ_I, g_lim t ≤ ⨆ m : ℕ, Ψ m t := by
    filter_upwards [hf_lsc, hf_conv, hf_anti, ae_restrict_mem measurableSet_Icc] with
      t ht_lsc ht_conv ht_anti ht_mem
    have hg_lim_eq : g_lim t =
        buttazzoCompositeIntegrand a b f ⟨t, ht_mem⟩ η (u ⟨t, ht_mem⟩) (v t) := by
      dsimp only [g_lim, buttazzoCompositeIntegrand]; simp [ht_mem]
    rw [hg_lim_eq]; refine le_of_forall_lt_imp_le_of_dense fun q hq ↦ ?_
    by_cases hq_pos : 0 < q
    · have hq_ne_top : q ≠ ⊤ := ne_top_of_lt hq; let c₀ : ℝ := q.toReal
      have hc₀_eq : ENNReal.ofReal c₀ = q := ENNReal.ofReal_toReal hq_ne_top
      have hc₀_lt : ENNReal.ofReal c₀ <
          buttazzoCompositeIntegrand a b f ⟨t, ht_mem⟩ η (u ⟨t, ht_mem⟩) (v t) := by rwa [hc₀_eq]
      have hh_seq_lsc := isSeqLowerSemicontinuous_buttazzoCompositeIntegrand a b f ⟨t, ht_mem⟩
        (ht_lsc ht_mem) (fun y z ν ↦ ht_anti ht_mem y z ν)
      have hh_conv := isConvexENNReal_buttazzoCompositeIntegrand a b f ⟨t, ht_mem⟩ η
        (u ⟨t, ht_mem⟩) (ht_conv ht_mem η (u ⟨t, ht_mem⟩))
      have hh_lsc_vel := lowerSemicontinuous_buttazzoCompositeIntegrand_velocity a b f ⟨t, ht_mem⟩
        η (u ⟨t, ht_mem⟩) hh_seq_lsc
      obtain ⟨m, hvt_m, hm_ball⟩ := exists_affineMinorantCode_of_lt hh_conv hh_lsc_vel hc₀_lt
      rw [← hc₀_eq]; refine le_iSup_of_le m (le_iInf₂ fun R hR ↦ ?_)
      obtain ⟨k, δ, hδ_pos, hk_norm, hc₀_le_k, hk_ball⟩ := hm_ball R hR
      let g_n_t : ℕ → Euc d → ℝ≥0∞ := fun n z ↦
        buttazzoCompositeIntegrand a b f ⟨t, ht_mem⟩ (η_seq n) (u_seq n ⟨t, ht_mem⟩) z
      have h_sub_lsc : ∀ z ∈ Metric.closedBall (0 : Euc d) (R : ℝ), ∀ (idx : ℕ → ℕ),
          Tendsto idx atTop atTop → ∀ (z_seq : ℕ → Euc d), Tendsto z_seq atTop (𝓝 z) →
            buttazzoCompositeIntegrand a b f ⟨t, ht_mem⟩ η (u ⟨t, ht_mem⟩) z ≤
              liminf (fun j ↦ g_n_t (idx j) (z_seq j)) atTop := by
        intro z _ idx hidx z_seq hz_seq
        have hu_t : Tendsto (fun j ↦ u_seq (idx j) ⟨t, ht_mem⟩) atTop (𝓝 (u ⟨t, ht_mem⟩)) := by
          simpa only [Function.comp_def, evalMap_apply] using
            ((continuous_evalMap a b d ⟨t, ht_mem⟩).tendsto u).comp (hu.comp hidx)
        exact isSeqLowerSemicontinuous_iff.mp hh_seq_lsc
          ((hu_t.prodMk_nhds hz_seq).prodMk_nhds (hη.comp hidx))
      obtain ⟨N, hN⟩ :=
        eventually_affineMinorantEval_le_of_ball (g_seq := g_n_t) hδ_pos h_sub_lsc hk_ball
      have ht_A : t ∈ affineUnionSet v_seq v g_seq k R := by
        refine Set.mem_iUnion.mpr ⟨N, hvt_m.trans (Nat.cast_le.mpr hR),
          Set.mem_iInter₂.mpr fun n hn ↦ ?_⟩
        by_cases hvn : (R : ℝ) < ‖v_seq n t‖
        · exact Or.inl hvn
        · push Not at hvn; refine Or.inr ?_
          have hg_eq : g_seq n t = g_n_t n (v_seq n t) := by
            dsimp only [g_seq, g_n_t, buttazzoCompositeIntegrand]; simp [ht_mem]
          change ENNReal.ofReal (affineMinorantEval k (v_seq n t)) ≤ g_seq n t
          rw [hg_eq]; exact hN n hn (v_seq n t) (by rwa [Metric.mem_closedBall, dist_zero_right])
      refine le_iSup_of_le k ?_; unfold affineTruncEnvelope
      refine le_iSup₂_of_le k (Finset.mem_range.mpr (Nat.lt_succ_self k))
        (le_iSup_of_le hk_norm ?_)
      rw [Set.indicator_of_mem ht_A]; exact ENNReal.ofReal_le_ofReal hc₀_le_k
    · rw [nonpos_iff_eq_zero.mp (le_of_not_gt hq_pos)]; exact zero_le
  calc
    buttazzoFunctional a b f u v η = ∫⁻ t, g_lim t ∂μ_I := rfl
    _ ≤ ∫⁻ t, (⨆ m : ℕ, Ψ m t) ∂μ_I := lintegral_mono_ae h_ae_le
    _ = ⨆ m : ℕ, ∫⁻ t, Ψ m t ∂μ_I := lintegral_iSup hΨ_meas hΨ_mono
    _ ≤ liminf (fun n ↦ ∫⁻ t, g_seq n t ∂μ_I) atTop := iSup_le hΨ_int
    _ = liminf (fun n ↦ buttazzoFunctional a b f (u_seq n) (v_seq n) (η_seq n)) atTop := rfl

end Papers.arxiv_2503_09168

end
