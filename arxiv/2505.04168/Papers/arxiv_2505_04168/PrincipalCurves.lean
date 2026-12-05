module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Warren, Anton Afanassiev, Forest
   Kobayashi, Young-Heon Kim, Geoffrey Schiebinger, "Principal Curves In Metric Spaces And The
   Space Of Probability Measures", arXiv:2505.04168, https://arxiv.org/abs/2505.04168v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2505_04168.CurvePreliminaries
public import TauCeti.Probability.Process.EmpiricalMeasure
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Probability.Exchangeability.ConditionallyIID.Const
import TauCeti.Probability.Exchangeability.ConditionallyIID.WeakConvergence

/-! # Principal Curves in Compact Metric Spaces
Section 2 & Appendix C.1 (`arXiv:2505.04168`, `main.tex:580-677`, `2443-2479`, `2534-2620`,
`2658-2735`): unpenalized fit continuity, existence of minimizers, stability under weak*
convergence, and Varadarajan empirical stability under standard Lean axioms. -/

public section
namespace Papers.arxiv_2505_04168
open MeasureTheory ProbabilityTheory Set Filter Function TauCeti TauCeti.Probability
open scoped NNReal ENNReal unitInterval Topology

private lemma tendsto_eval {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : ℕ → C(X, Y)} {f₀ : C(X, Y)} (h : Tendsto f atTop (𝓝 f₀)) (x : X) :
    Tendsto (fun n ↦ f n x) atTop (𝓝 (f₀ x)) :=
  (continuous_eval_const x).tendsto f₀ |>.comp h

section UnpenalizedFit

/-- Expected squared distance from `Λ` to a target subset `S`. -/
noncomputable def ppcFitSet {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (S : Set X) : ℝ :=
  ∫ x, (Metric.infDist x S) ^ 2 ∂(Λ : Measure X)

theorem ppcFitSet_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] :
    (ppcFitSet (X := X)) = fun (Λ : ProbabilityMeasure X) (S : Set X) ↦
      ∫ x, (Metric.infDist x S) ^ 2 ∂(Λ : Measure X) := by rfl

@[simp] theorem ppcFitSet_apply {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (S : Set X) :
    ppcFitSet Λ S = ∫ x, (Metric.infDist x S) ^ 2 ∂(Λ : Measure X) := by rfl

theorem ppcFitSet_nonneg {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (S : Set X) : 0 ≤ ppcFitSet Λ S := by
  rw [ppcFitSet_apply]
  exact integral_nonneg fun _ ↦ sq_nonneg _

theorem integrable_infDist_sq {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (Λ : ProbabilityMeasure X) (S : Set X) :
    Integrable (fun x ↦ (Metric.infDist x S) ^ 2) (Λ : Measure X) :=
  ((Metric.continuous_infDist_pt (s := S)).pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem ppcFitSet_le_diam_sq {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] (Λ : ProbabilityMeasure X) (S : Set X) :
    ppcFitSet Λ S ≤ (Metric.diam (Set.univ : Set X)) ^ 2 := by
  rw [ppcFitSet_apply]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (integrable_const ((Metric.diam (Set.univ : Set X)) ^ 2))
    (Eventually.of_forall fun x ↦ ?_)).trans_eq ?_
  · rcases S.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · simp [sq_nonneg]
    · have hle : Metric.infDist x S ≤ Metric.diam (Set.univ : Set X) :=
        (Metric.infDist_le_dist_of_mem hy).trans
          (Metric.dist_le_diam_of_mem (IsCompact.isBounded isCompact_univ) (mem_univ x)
            (mem_univ y))
      exact pow_le_pow_left₀ Metric.infDist_nonneg hle 2
  · rw [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]

theorem ppcFitSet_mono_of_integrable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) {S T : Set X} (hS : S.Nonempty) (hST : S ⊆ T)
    (hInt : Integrable (fun x ↦ (Metric.infDist x S) ^ 2) (Λ : Measure X)) :
    ppcFitSet Λ T ≤ ppcFitSet Λ S := by
  rw [ppcFitSet_apply, ppcFitSet_apply]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) hInt
    (Eventually.of_forall fun x ↦ ?_)
  exact pow_le_pow_left₀ Metric.infDist_nonneg (Metric.infDist_le_infDist_of_subset hST hS) 2

theorem ppcFitSet_mono {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (Λ : ProbabilityMeasure X) {S T : Set X} (hS : S.Nonempty)
    (hST : S ⊆ T) : ppcFitSet Λ T ≤ ppcFitSet Λ S :=
  ppcFitSet_mono_of_integrable Λ hS hST (integrable_infDist_sq Λ S)

/-- Expected squared distance from `Λ` to the range of an arbitrary map `γ : I → X`. -/
noncomputable def ppcFitFun {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (γ : I → X) : ℝ :=
  ppcFitSet Λ (Set.range γ)

theorem ppcFitFun_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] :
    (ppcFitFun (X := X)) = fun (Λ : ProbabilityMeasure X) (γ : I → X) ↦
      ppcFitSet Λ (Set.range γ) := by rfl

@[simp] theorem ppcFitFun_apply {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (γ : I → X) :
    ppcFitFun Λ γ = ∫ x, (Metric.infDist x (Set.range γ)) ^ 2 ∂(Λ : Measure X) := by rfl

theorem ppcFitFun_eq_ppcFitSet {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (γ : I → X) : ppcFitFun Λ γ = ppcFitSet Λ (Set.range γ) := by
  rfl

theorem ppcFitFun_nonneg {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (γ : I → X) : 0 ≤ ppcFitFun Λ γ :=
  ppcFitSet_nonneg Λ (Set.range γ)

theorem ppcFitFun_le_diam_sq {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] (Λ : ProbabilityMeasure X) (γ : I → X) :
    ppcFitFun Λ γ ≤ (Metric.diam (Set.univ : Set X)) ^ 2 :=
  ppcFitSet_le_diam_sq Λ (Set.range γ)

theorem ppcFit_eq_ppcFitFun {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (γ : C(I, X)) : ppcFit Λ γ = ppcFitFun Λ γ := by
  rw [ppcFit_def, ppcFitFun_apply]

theorem ppcFit_nonneg {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (γ : C(I, X)) : 0 ≤ ppcFit Λ γ := by
  rw [ppcFit_eq_ppcFitFun]; exact ppcFitFun_nonneg Λ γ

theorem ppcFit_le_diam_sq {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (γ : C(I, X)) :
    ppcFit Λ γ ≤ (Metric.diam (Set.univ : Set X)) ^ 2 := by
  rw [ppcFit_eq_ppcFitFun]; exact ppcFitFun_le_diam_sq Λ γ

theorem ppc_nonneg {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) {β : ℝ} (hβ : 0 ≤ β) (γ : C(I, X)) : 0 ≤ ppc Λ β γ := by
  rw [ppc_def]
  exact add_nonneg (ppcFit_nonneg Λ γ) (mul_nonneg hβ (curveLen_nonneg γ))

end UnpenalizedFit

section ContinuityUnpenalized

/-- Uniform perturbation bound on squared point-to-curve distance
(`lem:continuity-unpenalized-objective`). -/
theorem abs_infDist_sq_sub_le {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (γ η : I → X) {ε : ℝ} (h : ∀ t : I, dist (γ t) (η t) ≤ ε) (x : X) :
    |Metric.infDist x (Set.range γ) ^ 2 - Metric.infDist x (Set.range η) ^ 2| ≤
      2 * Metric.diam (Set.univ : Set X) * ε + ε ^ 2 := by
  set a := Metric.infDist x (Set.range γ)
  set b := Metric.infDist x (Set.range η)
  have hab : a ≤ b + ε := sub_le_iff_le_add.mp <|
    (Metric.le_infDist (Set.range_nonempty η)).mpr fun _ ⟨t, ht⟩ ↦
      sub_le_iff_le_add.mpr <| (Metric.infDist_le_dist_of_mem (Set.mem_range_self t)).trans <|
        (dist_triangle x (η t) (γ t)).trans (add_le_add (ht ▸ le_rfl)
          (dist_comm (η t) (γ t) ▸ h t))
  have hba : b ≤ a + ε := sub_le_iff_le_add.mp <|
    (Metric.le_infDist (Set.range_nonempty γ)).mpr fun _ ⟨t, ht⟩ ↦
      sub_le_iff_le_add.mpr <| (Metric.infDist_le_dist_of_mem (Set.mem_range_self t)).trans <|
        (dist_triangle x (γ t) (η t)).trans (add_le_add (ht ▸ le_rfl) (h t))
  have hdiff : |a - b| ≤ ε := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hbd : Bornology.IsBounded (Set.univ : Set X) := IsCompact.isBounded isCompact_univ
  have haD : a ≤ Metric.diam (Set.univ : Set X) :=
    (Metric.infDist_le_dist_of_mem (Set.mem_range_self (0 : I))).trans
      (Metric.dist_le_diam_of_mem hbd (mem_univ x) (mem_univ _))
  have hbD : b ≤ Metric.diam (Set.univ : Set X) :=
    (Metric.infDist_le_dist_of_mem (Set.mem_range_self (0 : I))).trans
      (Metric.dist_le_diam_of_mem hbd (mem_univ x) (mem_univ _))
  have hsum : a + b ≤ 2 * Metric.diam (Set.univ : Set X) := by linarith
  calc |a ^ 2 - b ^ 2|
      = (a + b) * |a - b| := by
        rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg Metric.infDist_nonneg
          Metric.infDist_nonneg)]
    _ ≤ (2 * Metric.diam (Set.univ : Set X)) * ε :=
        mul_le_mul hsum hdiff (abs_nonneg _) (mul_nonneg two_pos.le Metric.diam_nonneg)
    _ ≤ 2 * Metric.diam (Set.univ : Set X) * ε + ε ^ 2 := le_add_of_nonneg_right (sq_nonneg ε)

/-- Joint continuity of the unpenalized fit under weak* convergence of measures and uniform
convergence of maps (`lem:continuity-unpenalized-objective`). -/
theorem ppcFitFun_tendsto_prod {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {Λ : ℕ → ProbabilityMeasure X}
    {Λ₀ : ProbabilityMeasure X} (hΛ : Tendsto Λ atTop (𝓝 Λ₀))
    {γ : ℕ → I → X} {γ₀ : I → X}
    (hγ : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t : I, dist (γ n t) (γ₀ t) < ε) :
    Tendsto (fun p : ℕ × ℕ ↦ ppcFitFun (Λ p.1) (γ p.2)) (atTop ×ˢ atTop)
      (𝓝 (ppcFitFun Λ₀ γ₀)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let D := Metric.diam (Set.univ : Set X)
  have hD : 0 ≤ D := Metric.diam_nonneg
  let ε : ℝ := min 1 (δ / (4 * D + 4))
  have hε_pos : 0 < ε := lt_min one_pos (div_pos hδ (by linarith))
  have hε_bound : 2 * D * ε + ε ^ 2 < δ / 2 := by
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hε2 : ε ≤ δ / (4 * D + 4) := min_le_right _ _
    have hsq : ε ^ 2 ≤ ε := by nlinarith
    have h1 : 2 * D * ε + ε ^ 2 ≤ (2 * D + 1) * ε := by linarith
    have h2 : (2 * D + 1) * ε ≤ (2 * D + 1) * (δ / (4 * D + 4)) :=
      mul_le_mul_of_nonneg_left hε2 (by linarith)
    have h3 : (2 * D + 1) * (δ / (4 * D + 4)) < δ / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by linarith) two_pos]
      nlinarith
    linarith
  obtain ⟨N₀, hN₀⟩ := hγ ε hε_pos
  let f₀ : C(X, ℝ) := ⟨fun x ↦ (Metric.infDist x (Set.range γ₀)) ^ 2,
    (Metric.continuous_infDist_pt (s := Set.range γ₀)).pow 2⟩
  have hweak : Tendsto (fun m ↦ ppcFitFun (Λ m) γ₀) atTop (𝓝 (ppcFitFun Λ₀ γ₀)) := by
    simp only [ppcFitFun_apply]
    change Tendsto (fun m ↦ ∫ x, f₀ x ∂(Λ m : Measure X)) atTop
      (𝓝 (∫ x, f₀ x ∂(Λ₀ : Measure X)))
    exact (ProbabilityMeasure.continuous_integral_continuousMap f₀).tendsto Λ₀ |>.comp hΛ
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hweak (δ / 2) (half_pos hδ))
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨Ici M₀ ×ˢ Ici N₀, prod_mem_prod (Ici_mem_atTop M₀) (Ici_mem_atTop N₀), fun p hp ↦ ?_⟩
  have hm : M₀ ≤ p.1 := hp.1
  have hn : N₀ ≤ p.2 := hp.2
  have hterm1 : |ppcFitFun (Λ p.1) (γ p.2) - ppcFitFun (Λ p.1) γ₀| < δ / 2 := by
    rw [ppcFitFun_apply, ppcFitFun_apply,
      ← integral_sub (integrable_infDist_sq (Λ p.1) _) (integrable_infDist_sq (Λ p.1) _),
      ← Real.norm_eq_abs]
    have hle : ∫ x, ‖Metric.infDist x (Set.range (γ p.2)) ^ 2 -
        Metric.infDist x (Set.range γ₀) ^ 2‖ ∂(Λ p.1 : Measure X) ≤
        ∫ _ : X, (2 * D * ε + ε ^ 2) ∂(Λ p.1 : Measure X) :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const (2 * D * ε + ε ^ 2)) (Eventually.of_forall fun x ↦ by
          dsimp only
          rw [Real.norm_eq_abs]
          exact abs_infDist_sq_sub_le (γ p.2) γ₀ (fun t ↦ (hN₀ p.2 hn t).le) x)
    refine (norm_integral_le_integral_norm _).trans_lt (hle.trans_lt ?_)
    rw [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]
    exact hε_bound
  have hterm2 : |ppcFitFun (Λ p.1) γ₀ - ppcFitFun Λ₀ γ₀| < δ / 2 := by
    simpa [Real.dist_eq] using hM₀ p.1 hm
  calc dist (ppcFitFun (Λ p.1) (γ p.2)) (ppcFitFun Λ₀ γ₀)
      = |ppcFitFun (Λ p.1) (γ p.2) - ppcFitFun Λ₀ γ₀| := Real.dist_eq _ _
    _ ≤ |ppcFitFun (Λ p.1) (γ p.2) - ppcFitFun (Λ p.1) γ₀| +
          |ppcFitFun (Λ p.1) γ₀ - ppcFitFun Λ₀ γ₀| := abs_sub_le _ _ _
    _ < δ / 2 + δ / 2 := add_lt_add hterm1 hterm2
    _ = δ := add_halves δ

theorem ppcFitFun_tendsto_of_tendsto {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {Λ : ℕ → ProbabilityMeasure X}
    {Λ₀ : ProbabilityMeasure X} (hΛ : Tendsto Λ atTop (𝓝 Λ₀))
    {γ : ℕ → I → X} {γ₀ : I → X}
    (hγ : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t : I, dist (γ n t) (γ₀ t) < ε) :
    Tendsto (fun n ↦ ppcFitFun (Λ n) (γ n)) atTop (𝓝 (ppcFitFun Λ₀ γ₀)) :=
  (ppcFitFun_tendsto_prod hΛ hγ).comp (tendsto_id.prodMk tendsto_id)

theorem ppcFit_tendsto_prod {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {Λ : ℕ → ProbabilityMeasure X}
    {Λ₀ : ProbabilityMeasure X} (hΛ : Tendsto Λ atTop (𝓝 Λ₀))
    {γ : ℕ → C(I, X)} {γ₀ : C(I, X)} (hγ : Tendsto γ atTop (𝓝 γ₀)) :
    Tendsto (fun p : ℕ × ℕ ↦ ppcFit (Λ p.1) (γ p.2)) (atTop ×ˢ atTop)
      (𝓝 (ppcFit Λ₀ γ₀)) := by
  simp_rw [ppcFit_eq_ppcFitFun]
  refine ppcFitFun_tendsto_prod hΛ (γ := fun n ↦ (γ n : I → X)) (γ₀ := γ₀) fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hγ ε hε)
  exact ⟨N, fun n hn t ↦ (ContinuousMap.dist_lt_iff hε).mp (hN n hn) t⟩

theorem ppcFit_tendsto {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {Λ : ℕ → ProbabilityMeasure X}
    {Λ₀ : ProbabilityMeasure X} (hΛ : Tendsto Λ atTop (𝓝 Λ₀))
    {γ : ℕ → C(I, X)} {γ₀ : C(I, X)} (hγ : Tendsto γ atTop (𝓝 γ₀)) :
    Tendsto (fun n ↦ ppcFit (Λ n) (γ n)) atTop (𝓝 (ppcFit Λ₀ γ₀)) :=
  (ppcFit_tendsto_prod hΛ hγ).comp (tendsto_id.prodMk tendsto_id)

end ContinuityUnpenalized

section Existence

/-- Existence of constant-speed principal curve minimizers (`prop:mins-exist`). -/
theorem exists_isPPCMinimizer {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (Λ : ProbabilityMeasure X) {β : ℝ} (hβ : 0 < β) :
    ∃ γ : C(I, X), HasConstSpeed γ ∧ IsPPCMinimizer Λ β γ := by
  let S : Set ℝ := {r | ∃ η : C(I, X), IsACCurve η ∧ ppc Λ β η = r}
  obtain ⟨x₀⟩ := Λ.nonempty
  have hS_ne : S.Nonempty := ⟨ppc Λ β (.const I x₀), .const I x₀, isACCurve_const x₀, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ⟨η, _, hη⟩ ↦ hη ▸ ppc_nonneg Λ hβ.le η⟩
  let M := sInf S
  have happrox : ∀ n : ℕ, ∃ η : C(I, X), IsACCurve η ∧ ppc Λ β η < M + 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨r, ⟨η, hη, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hS_ne
      (lt_add_of_pos_right M (by positivity : 0 < 1 / ((n : ℝ) + 1)))
    exact ⟨η, hη, hlt⟩
  choose η hη_ac hη_lt using happrox
  let γ : ℕ → C(I, X) := fun n ↦ constSpeedReparam (η n)
  have hγ_cs : ∀ n, HasConstSpeed (γ n) := fun n ↦ constSpeedReparam_hasConstSpeed (hη_ac n)
  have hγ_ppc : ∀ n, ppc Λ β (γ n) = ppc Λ β (η n) := fun n ↦ ppc_constSpeedReparam Λ β (hη_ac n)
  have hγ_ge : ∀ n, M ≤ ppc Λ β (γ n) :=
    fun n ↦ csInf_le hS_bdd ⟨γ n, (hγ_cs n).isACCurve, rfl⟩
  have hγ_lt : ∀ n, ppc Λ β (γ n) < M + 1 / ((n : ℝ) + 1) :=
    fun n ↦ (hγ_ppc n).symm ▸ hη_lt n
  have hbdd_len : BddAbove (Set.range (curveLen ∘ γ)) := by
    refine ⟨(M + 1) / β, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have h2 : β * curveLen (γ n) ≤ ppc Λ β (γ n) := by
      rw [ppc_def]
      exact le_add_of_nonneg_left (ppcFit_nonneg Λ (γ n))
    exact (le_div_iff₀' hβ).mpr (show β * curveLen (γ n) ≤ M + 1 by linarith [h2, hγ_lt n, h1])
  obtain ⟨φ, γ_star, hφ, hac_star, hlim, _⟩ :=
    curveLen_compact_of_constSpeed_bdd γ hγ_cs hbdd_len
  have hppc_lim : Tendsto (fun k ↦ ppc Λ β (γ (φ k))) atTop (𝓝 M) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun k ↦ hγ_ge (φ k)) (fun k ↦ (hγ_lt (φ k)).le)
    simpa using (tendsto_const_nhds (x := M)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  have hfit_lim : Tendsto (fun k ↦ ppcFit Λ (γ (φ k))) atTop (𝓝 (ppcFit Λ γ_star)) :=
    ppcFit_tendsto tendsto_const_nhds hlim
  let L := (M - ppcFit Λ γ_star) / β
  have hlen_lim : Tendsto (fun k ↦ curveLen (γ (φ k))) atTop (𝓝 L) := by
    have hmul : Tendsto (fun k ↦ β * curveLen (γ (φ k))) atTop (𝓝 (M - ppcFit Λ γ_star)) := by
      have hsub := hppc_lim.sub hfit_lim
      refine hsub.congr fun k ↦ ?_
      rw [ppc_def, add_sub_cancel_left]
    simpa [L, mul_comm, div_eq_mul_inv, hβ.ne'] using hmul.div_const β
  have hlen_le : curveLen γ_star ≤ L := by
    have hlsc := curveLen_lsc (γ ∘ φ) γ_star (fun k ↦ (hγ_cs (φ k)).isACCurve) hac_star hlim
      hlen_lim.isCoboundedUnder_ge
    simpa [hlen_lim.liminf_eq] using hlsc
  have hM_le : M ≤ ppc Λ β γ_star := csInf_le hS_bdd ⟨γ_star, hac_star, rfl⟩
  have hlen_ge : L ≤ curveLen γ_star := by
    rw [ppc_def] at hM_le
    exact (div_le_iff₀' hβ).mpr (by linarith)
  have hlen_eq : curveLen γ_star = L := le_antisymm hlen_le hlen_ge
  have hmin : IsPPCMinimizer Λ β γ_star := by
    rw [isPPCMinimizer_iff]
    refine ⟨hac_star, fun η hη ↦ ?_⟩
    have hppc_eq : ppc Λ β γ_star = M := by
      rw [ppc_def, hlen_eq]
      dsimp [L]
      field_simp [hβ.ne']
      ring
    exact hppc_eq ▸ csInf_le hS_bdd ⟨η, hη, rfl⟩
  have hcs_star : HasConstSpeed γ_star :=
    hasConstSpeed_of_tendsto_of_tendsto_curveLen (γ ∘ φ) γ_star (fun k ↦ hγ_cs (φ k))
      (tendsto_eval hlim) (hlen_eq ▸ hlen_lim)
  exact ⟨γ_star, hcs_star, hmin⟩

end Existence

section Stability

/-- Lower semicontinuity of `ppc` along jointly converging measures and curves
(`prop:gamma-m-gamma` Step 1). -/
theorem ppc_liminf_le {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {Λ : ℕ → ProbabilityMeasure X} {Λ₀ : ProbabilityMeasure X}
    (hΛ : Tendsto Λ atTop (𝓝 Λ₀)) {β : ℝ} (hβ : 0 < β) {γ : ℕ → C(I, X)} {γ₀ : C(I, X)}
    (hac : ∀ n, IsACCurve (γ n)) (hac₀ : IsACCurve γ₀) (hγ : Tendsto γ atTop (𝓝 γ₀))
    (hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ppc (Λ n) β (γ n))) :
    ppc Λ₀ β γ₀ ≤ liminf (fun n ↦ ppc (Λ n) β (γ n)) atTop := by
  have hfit : Tendsto (fun n ↦ ppcFit (Λ n) (γ n)) atTop (𝓝 (ppcFit Λ₀ γ₀)) :=
    ppcFit_tendsto hΛ hγ
  have hcobdd_len : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ curveLen (γ n)) := by
    obtain ⟨C, hC⟩ := hcobdd
    refine ⟨C / β, fun a ha ↦ ?_⟩
    change a ≤ C / β
    rw [le_div_iff₀' hβ]
    refine hC (β * a) ?_
    rw [eventually_map] at ha ⊢
    refine ha.mono fun n hn ↦ ?_
    rw [ppc_def]
    have hmul : β * a ≤ β * curveLen (γ n) := mul_le_mul_of_nonneg_left hn hβ.le
    linarith [ppcFit_nonneg (Λ n) (γ n)]
  have hcobdd_mul : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ β * curveLen (γ n)) := by
    obtain ⟨C, hC⟩ := hcobdd_len
    refine ⟨β * C, fun a ha ↦ ?_⟩
    change a ≤ β * C
    rw [← div_le_iff₀' hβ]
    refine hC (a / β) ?_
    rw [eventually_map] at ha ⊢
    exact ha.mono fun n hn ↦ (div_le_iff₀' hβ).mpr hn
  have hbdd_len : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ curveLen (γ n)) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun n ↦ curveLen_nonneg (γ n))⟩
  have hbdd_mul : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ β * curveLen (γ n)) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun n ↦
      mul_nonneg hβ.le (curveLen_nonneg (γ n)))⟩
  have hlsc : curveLen γ₀ ≤ liminf (fun n ↦ curveLen (γ n)) atTop :=
    curveLen_lsc γ γ₀ hac hac₀ hγ hcobdd_len
  have hmul_liminf : β * curveLen γ₀ ≤ liminf (fun n ↦ β * curveLen (γ n)) atTop := by
    rw [le_liminf_iff hcobdd_mul hbdd_mul]
    intro a ha
    have halt : a / β < liminf (fun n ↦ curveLen (γ n)) atTop :=
      ((div_lt_iff₀' hβ).mpr ha).trans_le hlsc
    exact (eventually_lt_of_lt_liminf halt hbdd_len).mono fun n hn ↦
      (div_lt_iff₀' hβ).mp hn
  have hsum : ppcFit Λ₀ γ₀ + β * curveLen γ₀ ≤
      liminf (fun n ↦ ppcFit (Λ n) (γ n)) atTop +
        liminf (fun n ↦ β * curveLen (γ n)) atTop := by
    rw [hfit.liminf_eq]
    exact add_le_add le_rfl hmul_liminf
  have hadd := le_liminf_add hfit.isBoundedUnder_ge hfit.isBoundedUnder_le hbdd_mul hcobdd_mul
  simp only [Pi.add_def] at hadd
  simp only [ppc_def]
  exact hsum.trans hadd

/-- Any uniformly convergent AC limit of minimizers along weakly converging measures is a
minimizer, and curve lengths converge (`prop:gamma-m-gamma` Part 2). -/
theorem isPPCMinimizer_of_subseq_tendsto {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {Λ : ℕ → ProbabilityMeasure X}
    {Λ₀ : ProbabilityMeasure X} (hΛ : Tendsto Λ atTop (𝓝 Λ₀)) {β : ℝ} (hβ : 0 < β)
    {γ_star : ℕ → C(I, X)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hmin : ∀ n, IsPPCMinimizer (Λ n) β (γ_star n)) {γ₀ : C(I, X)}
    (hlim : Tendsto (γ_star ∘ φ) atTop (𝓝 γ₀)) (hac₀ : IsACCurve γ₀) :
    IsPPCMinimizer Λ₀ β γ₀ ∧
      Tendsto (fun k ↦ curveLen (γ_star (φ k))) atTop (𝓝 (curveLen γ₀)) := by
  have hΛφ : Tendsto (Λ ∘ φ) atTop (𝓝 Λ₀) := hΛ.comp hφ.tendsto_atTop
  have hac_φ : ∀ k, IsACCurve (γ_star (φ k)) := fun k ↦
    ((isPPCMinimizer_iff (Λ (φ k)) β (γ_star (φ k))).mp (hmin (φ k))).1
  have hle_const (η : C(I, X)) (hη : IsACCurve η) (k : ℕ) :
      ppc (Λ (φ k)) β (γ_star (φ k)) ≤ ppc (Λ (φ k)) β η :=
    ((isPPCMinimizer_iff (Λ (φ k)) β (γ_star (φ k))).mp (hmin (φ k))).2 η hη
  have htend_const (η : C(I, X)) :
      Tendsto (fun k ↦ ppc (Λ (φ k)) β η) atTop (𝓝 (ppc Λ₀ β η)) := by
    simp_rw [ppc_def]
    exact (ppcFit_tendsto hΛφ (tendsto_const_nhds (x := η))).add tendsto_const_nhds
  have hbdd_up : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ppc (Λ (φ k)) β (γ_star (φ k))) := by
    obtain ⟨C, hC⟩ := (htend_const γ₀).isBoundedUnder_le
    exact ⟨C, eventually_map.mpr ((eventually_map.mp hC).mono fun k hk ↦
      (hle_const γ₀ hac₀ k).trans hk)⟩
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ppc (Λ (φ k)) β (γ_star (φ k))) :=
    hbdd_up.isCoboundedUnder_ge
  have hlsc : ppc Λ₀ β γ₀ ≤ liminf (fun k ↦ ppc (Λ (φ k)) β (γ_star (φ k))) atTop :=
    ppc_liminf_le hΛφ hβ hac_φ hac₀ hlim hcobdd
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ ppc (Λ (φ k)) β (γ_star (φ k))) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun k ↦
      ppc_nonneg (Λ (φ k)) hβ.le (γ_star (φ k)))⟩
  have hmin₀ : IsPPCMinimizer Λ₀ β γ₀ := by
    rw [isPPCMinimizer_iff]
    refine ⟨hac₀, fun η hη ↦ ?_⟩
    have hle_lim : liminf (fun k ↦ ppc (Λ (φ k)) β (γ_star (φ k))) atTop ≤
        liminf (fun k ↦ ppc (Λ (φ k)) β η) atTop :=
      liminf_le_liminf (Eventually.of_forall (hle_const η hη)) hbdd_ge
        (htend_const η).isCoboundedUnder_ge
    exact hlsc.trans (hle_lim.trans_eq (htend_const η).liminf_eq)
  have hsup : limsup (fun k ↦ ppc (Λ (φ k)) β (γ_star (φ k))) atTop ≤ ppc Λ₀ β γ₀ := by
    have hle_sup : limsup (fun k ↦ ppc (Λ (φ k)) β (γ_star (φ k))) atTop ≤
        limsup (fun k ↦ ppc (Λ (φ k)) β γ₀) atTop :=
      limsup_le_limsup (Eventually.of_forall (hle_const γ₀ hac₀)) hbdd_ge.isCoboundedUnder_le
        (htend_const γ₀).isBoundedUnder_le
    exact hle_sup.trans_eq (htend_const γ₀).limsup_eq
  have hppc_tend : Tendsto (fun k ↦ ppc (Λ (φ k)) β (γ_star (φ k))) atTop (𝓝 (ppc Λ₀ β γ₀)) :=
    tendsto_of_le_liminf_of_limsup_le hlsc hsup hbdd_up
  have hfit_tend : Tendsto (fun k ↦ ppcFit (Λ (φ k)) (γ_star (φ k))) atTop (𝓝 (ppcFit Λ₀ γ₀)) :=
    ppcFit_tendsto hΛφ hlim
  have hlen_tend : Tendsto (fun k ↦ curveLen (γ_star (φ k))) atTop (𝓝 (curveLen γ₀)) := by
    have hmul : Tendsto (fun k ↦ β * curveLen (γ_star (φ k))) atTop (𝓝 (β * curveLen γ₀)) := by
      have hlim_eq : ppc Λ₀ β γ₀ - ppcFit Λ₀ γ₀ = β * curveLen γ₀ := by
        rw [ppc_def, add_sub_cancel_left]
      rw [← hlim_eq]
      refine (hppc_tend.sub hfit_tend).congr fun k ↦ ?_
      rw [ppc_def, add_sub_cancel_left]
    simpa [mul_comm, hβ.ne'] using hmul.div_const β
  exact ⟨hmin₀, hlen_tend⟩

/-- Compactness and stability of constant-speed minimizers (`prop:gamma-m-gamma` Part 1). -/
theorem exists_subseq_tendsto_isPPCMinimizer {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {Λ : ℕ → ProbabilityMeasure X}
    {Λ₀ : ProbabilityMeasure X} (hΛ : Tendsto Λ atTop (𝓝 Λ₀)) {β : ℝ} (hβ : 0 < β)
    {γ_star : ℕ → C(I, X)} (hmin : ∀ n, IsPPCMinimizer (Λ n) β (γ_star n))
    (hcs : ∀ n, HasConstSpeed (γ_star n)) :
    ∃ (φ : ℕ → ℕ) (γ₀ : C(I, X)),
      StrictMono φ ∧ HasConstSpeed γ₀ ∧
      Tendsto (γ_star ∘ φ) atTop (𝓝 γ₀) ∧
      IsPPCMinimizer Λ₀ β γ₀ ∧
      Tendsto (fun k ↦ curveLen (γ_star (φ k))) atTop (𝓝 (curveLen γ₀)) := by
  obtain ⟨x₀⟩ := Λ₀.nonempty
  have hbdd : BddAbove (Set.range (curveLen ∘ γ_star)) := by
    refine ⟨(Metric.diam (Set.univ : Set X)) ^ 2 / β, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hle := ((isPPCMinimizer_iff (Λ n) β (γ_star n)).mp (hmin n)).2
      (.const I x₀) (isACCurve_const x₀)
    rw [ppc_def, ppc_def, curveLen_const, mul_zero, add_zero] at hle
    have h1 : β * curveLen (γ_star n) ≤ ppcFit (Λ n) (γ_star n) + β * curveLen (γ_star n) :=
      le_add_of_nonneg_left (ppcFit_nonneg (Λ n) (γ_star n))
    exact (le_div_iff₀' hβ).mpr ((h1.trans hle).trans (ppcFit_le_diam_sq (Λ n) (.const I x₀)))
  obtain ⟨φ, γ₀, hφ, hac₀, hlim, _⟩ := curveLen_compact_of_constSpeed_bdd γ_star hcs hbdd
  obtain ⟨hmin₀, hlen₀⟩ := isPPCMinimizer_of_subseq_tendsto hΛ hβ hφ hmin hlim hac₀
  have hcs₀ : HasConstSpeed γ₀ :=
    hasConstSpeed_of_tendsto_of_tendsto_curveLen (γ_star ∘ φ) γ₀ (fun k ↦ hcs (φ k))
      (tendsto_eval hlim) hlen₀
  exact ⟨φ, γ₀, hφ, hcs₀, hlim, hmin₀, hlen₀⟩

/-- Almost-sure stability of empirical principal curves via Varadarajan's theorem
(`sec:basics` Corollary after `prop:gamma-m-gamma`). -/
theorem ppc_empirical_stability_ae {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (Λ : ProbabilityMeasure X) {β : ℝ} (hβ : 0 < β)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → X} (hZ_meas : ∀ i, AEMeasurable (Z i) P) (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ i, P.map (Z i) = (Λ : Measure X)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ empiricalMeasure (fun i ↦ Z i ω) n) atTop (𝓝 Λ) ∧
      (∀ γ_star : ℕ → C(I, X),
        (∀ n, IsPPCMinimizer (empiricalMeasure (fun i ↦ Z i ω) n) β (γ_star n)) →
        (∀ n, HasConstSpeed (γ_star n)) →
        ∃ (φ : ℕ → ℕ) (γ₀ : C(I, X)),
          StrictMono φ ∧ HasConstSpeed γ₀ ∧
          Tendsto (γ_star ∘ φ) atTop (𝓝 γ₀) ∧
          IsPPCMinimizer Λ β γ₀ ∧
          Tendsto (fun k ↦ curveLen (γ_star (φ k))) atTop (𝓝 (curveLen γ₀))) ∧
      (∀ (γ_star : ℕ → C(I, X)) (φ : ℕ → ℕ) (γ₀ : C(I, X)),
        StrictMono φ →
        (∀ n, IsPPCMinimizer (empiricalMeasure (fun i ↦ Z i ω) n) β (γ_star n)) →
        Tendsto (γ_star ∘ φ) atTop (𝓝 γ₀) →
        IsACCurve γ₀ →
        IsPPCMinimizer Λ β γ₀ ∧
          Tendsto (fun k ↦ curveLen (γ_star (φ k))) atTop (𝓝 (curveLen γ₀))) := by
  have hciid : ConditionallyIIDWith P Z (fun _ ↦ Λ) :=
    conditionallyIIDWith_const_iff_iIndepFun_and_map_eq.mpr ⟨hZ_meas, hZ_indep, hZ_law⟩
  filter_upwards [hciid.tendsto_empiricalMeasure_ae] with ω hω
  exact ⟨hω,
    fun γ_star hmin hcs ↦ exists_subseq_tendsto_isPPCMinimizer hω hβ hmin hcs,
    fun γ_star φ γ₀ hφ hmin hlim hac₀ ↦
      isPPCMinimizer_of_subseq_tendsto hω hβ hφ hmin hlim hac₀⟩

end Stability

end Papers.arxiv_2505_04168
