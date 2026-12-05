module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael T. Goodrich, Songyu Liu, Ioannis
   Panageas, "Exact Learning of Weighted Graphs Using Composite Queries", arXiv:2511.14882,
   https://arxiv.org/abs/2511.14882, DOI: https://doi.org/10.1007/978-3-031-98740-3_8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Pareto
public import Papers.arxiv_2511_14882.Percolation
public import Papers.arxiv_2511_14882.QueryComplexity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pareto Edge-Weight Model, Early Termination, and `LBL-R` Query Complexity

Formalization of the Pareto random edge-weight analysis in Section 3.3 of Michael T. Goodrich,
Songyu Liu, and Ioannis Panageas, *"Exact Learning of Weighted Graphs Using Composite Queries"*
(arXiv:2511.14882):

- **Pareto product measure & percolation bridge**: `paretoEdgeMeasure`,
  `weightedGraphOfEdgeWeights`, exact Pareto tail/CDF identities (`paretoMeasure_Ici`,
  `paretoMeasure_Iio`, `paretoMeasure_Iic`), and pushforward equality with Bernoulli edge
  percolation (`map_threshold_paretoEdgeMeasure`).
- **Lemma `lem:wmax` (`main.tex:769-789`)**: For `w* = D ^ (1 / α) > 1`, `m / D → ∞`, and any
  constant `c > 1`, `Pr(W_max > c w*) → 1` (`pareto_maxWeight_aas`).
- **Lemma `lem:largest` on Pareto layers (`main.tex:800-822`)**: When
  `D * W_thr ^ (-α) ≤ c ∈ (0, 1)`, a.a.s. every component of `G[w ≥ W_thr]` has `O(log n)`
  vertices (`pareto_layer_largest_component_O_log_aas`).
- **Lemma `lem:break` (`main.tex:828-855`)**: Under `m / D → ∞` and i.i.d. Pareto(`1, α`) weights,
  for every `i : ℕ`, a.a.s. the early-termination condition of `LBL-R` triggers at least `i`
  iterations before `⌊log₂ W_max⌋₊` (`lblr_early_termination_aas`).
- **Theorem `thm:complexity` (`main.tex:857-864`)**: Under i.i.d. Pareto(`1, α`) edge weights,
  a.a.s. `LBL-R` exactly reconstructs the weighted graph with expected query complexity
  `Õ((1 + (1 / α) log₂ D) D³ n^{3/2})` (`lblr_query_complexity`).
- **Non-degenerate witnesses**: Explicit connected bounded-degree graph family inhabiting all
  hypotheses of the main theorems (`witnessGraph`, `witness_joint_nonvacuous`).
-/

public section

namespace Papers.arxiv_2511_14882

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal unitInterval Topology

/-! ### Pareto Edge-Weight Measure and Exact Tail / CDF Formulas -/

/-- Product probability measure assigning independent Pareto`(1, α)` edge weights to every edge
of a finite simple graph `G` (`main.tex:125-136, 765-768`). -/
public noncomputable def paretoEdgeMeasure {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) : Measure (G.edgeFinset → ℝ) :=
  Measure.pi (fun _ : G.edgeFinset => ProbabilityTheory.paretoMeasure 1 α)

/-- `paretoEdgeMeasure G α` is a probability measure whenever `0 < α`. -/
public theorem isProbabilityMeasure_paretoEdgeMeasure {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ} (hα : 0 < α) :
    IsProbabilityMeasure (paretoEdgeMeasure G α) := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure 1 α) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure zero_lt_one hα
  unfold paretoEdgeMeasure
  infer_instance

/-- Weighted simple graph constructed from a base graph `G` and an edge-weight configuration
`ω : G.edgeFinset → ℝ` (clamped at `1` below `1`, agreeing verbatim with `ω` on the full-measure
Pareto support `{ω | ∀ e, 1 ≤ ω e}`). -/
@[expose]
public def weightedGraphOfEdgeWeights {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ω : G.edgeFinset → ℝ) : WeightedSimpleGraph V where
  graph := G
  weight := fun e => if h : e ∈ G.edgeFinset then max 1 (ω ⟨e, h⟩) else 0
  weight_ge_one := fun u v huv => by
    have hmem : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr huv
    simp [hmem]
  weight_zero_of_not_adj := fun u v huv => by
    have hnot : s(u, v) ∉ G.edgeFinset := by
      rw [G.mem_edgeFinset]
      exact huv
    simp [hnot]

/-- Decidable adjacency for `weightedGraphOfEdgeWeights G ω`, inherited from `G`. -/
public instance instDecidableRelWeightedGraphOfEdgeWeightsAdj {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (ω : G.edgeFinset → ℝ) :
    DecidableRel (weightedGraphOfEdgeWeights G ω).graph.Adj :=
  inferInstanceAs (DecidableRel G.Adj)

/-- Weight of an edge in `weightedGraphOfEdgeWeights G ω`. -/
public theorem weightedGraphOfEdgeWeights_weight_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ω : G.edgeFinset → ℝ)
    {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    (weightedGraphOfEdgeWeights G ω).weight e = max 1 (ω ⟨e, he⟩) := by
  simp [weightedGraphOfEdgeWeights, G.mem_edgeFinset.mp he]

private theorem measurable_decide_le (W_thr : ℝ) :
    Measurable (fun x : ℝ => decide (W_thr ≤ x)) := by
  have hEq : (fun x : ℝ => decide (W_thr ≤ x)) = fun x => if W_thr ≤ x then true else false := by
    funext x
    by_cases h : W_thr ≤ x <;> simp [h]
  rw [hEq]
  exact Measurable.ite measurableSet_Ici measurable_const measurable_const

/-- Exact Pareto upper-tail formula: for `0 < α` and `1 ≤ w`,
`paretoMeasure 1 α [w, ∞) = w ^ (-α)`. -/
public theorem paretoMeasure_Ici {α w : ℝ} (hα : 0 < α) (hw : 1 ≤ w) :
    ProbabilityTheory.paretoMeasure 1 α (Set.Ici w) = ENNReal.ofReal (w ^ (-α)) := by
  have hw0 : 0 < w := lt_of_lt_of_le zero_lt_one hw
  have hexp : -(α + 1) < -1 := by linarith
  rw [ProbabilityTheory.paretoMeasure, MeasureTheory.withDensity_apply _ measurableSet_Ici]
  have hcongr : ∫⁻ x in Set.Ici w, ProbabilityTheory.paretoPDF 1 α x =
      ∫⁻ x in Set.Ici w, ENNReal.ofReal (α * (1 : ℝ) ^ α * x ^ (-(α + 1))) :=
    setLIntegral_congr_fun measurableSet_Ici fun x (hx : w ≤ x) =>
      ProbabilityTheory.paretoPDF_of_le (hw.trans hx)
  rw [hcongr, setLIntegral_congr Ioi_ae_eq_Ici.symm]
  have hint_Ioi : IntegrableOn (fun x : ℝ => α * (1 : ℝ) ^ α * x ^ (-(α + 1)))
      (Set.Ioi w) volume :=
    (integrableOn_Ioi_rpow_of_lt hexp hw0).const_mul _
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi w)]
      fun x : ℝ => α * (1 : ℝ) ^ α * x ^ (-(α + 1)) := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    refine ae_of_all _ fun x (hx : w < x) => ?_
    have hx0 : 0 < x := lt_trans hw0 hx
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioi hnn]
  congr 1
  rw [integral_const_mul, integral_Ioi_rpow_of_lt hexp hw0]
  have h1pow : (1 : ℝ) ^ α = 1 := Real.one_rpow α
  have hsum : -(α + 1) + 1 = -α := by ring
  rw [h1pow, mul_one, hsum]
  field_simp

/-- Exact Pareto strict lower-tail formula: for `0 < α` and `1 ≤ w`,
`paretoMeasure 1 α (-∞, w) = 1 - w ^ (-α)`. -/
public theorem paretoMeasure_Iio {α w : ℝ} (hα : 0 < α) (hw : 1 ≤ w) :
    ProbabilityTheory.paretoMeasure 1 α (Set.Iio w) = ENNReal.ofReal (1 - w ^ (-α)) := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure 1 α) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure zero_lt_one hα
  have hcompl : Set.Iio w = (Set.Ici w)ᶜ := Set.compl_Ici.symm
  rw [hcompl, measure_compl measurableSet_Ici (measure_ne_top _ _), measure_univ,
    paretoMeasure_Ici hα hw]
  have hnn : 0 ≤ w ^ (-α) := Real.rpow_nonneg (by linarith) _
  rw [ENNReal.ofReal_sub 1 hnn, ENNReal.ofReal_one]

/-- Exact Pareto CDF formula: for `0 < α` and `1 ≤ w`,
`paretoMeasure 1 α (-∞, w] = 1 - w ^ (-α)` (`main.tex:129, 834`). -/
public theorem paretoMeasure_Iic {α w : ℝ} (hα : 0 < α) (hw : 1 ≤ w) :
    ProbabilityTheory.paretoMeasure 1 α (Set.Iic w) = ENNReal.ofReal (1 - w ^ (-α)) := by
  have hunion : Set.Iic w = Set.Iio w ∪ {w} := Set.Iio_union_right.symm
  have hdisj : Disjoint (Set.Iio w) {w} := by
    rw [Set.disjoint_singleton_right]
    simp
  have hsing : ProbabilityTheory.paretoMeasure 1 α {w} = 0 := by
    rw [ProbabilityTheory.paretoMeasure,
      MeasureTheory.withDensity_apply _ (measurableSet_singleton w)]
    exact setLIntegral_measure_zero {w} _ (Real.volume_singleton)
  rw [hunion, measure_union hdisj (measurableSet_singleton w), hsing, add_zero]
  exact paretoMeasure_Iio hα hw

/-- Exact Pareto strict upper-tail formula: for `0 < α` and `1 ≤ w`,
`paretoMeasure 1 α (w, ∞) = w ^ (-α)`. -/
public theorem paretoMeasure_Ioi {α w : ℝ} (hα : 0 < α) (hw : 1 ≤ w) :
    ProbabilityTheory.paretoMeasure 1 α (Set.Ioi w) = ENNReal.ofReal (w ^ (-α)) := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure 1 α) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure zero_lt_one hα
  have hcompl : Set.Ioi w = (Set.Iic w)ᶜ := Set.compl_Iic.symm
  rw [hcompl, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ,
    paretoMeasure_Iic hα hw]
  have hle1 : w ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hw (by linarith)
  have hnn : 0 ≤ w ^ (-α) := Real.rpow_nonneg (by linarith) _
  rw [ENNReal.ofReal_sub 1 hnn, ENNReal.ofReal_one]
  exact ENNReal.sub_sub_cancel ENNReal.one_ne_top (ENNReal.ofReal_le_one.mpr hle1)

/-! ### Pushforward Bridge from Pareto Weights to Bernoulli Edge Percolation -/

/-- Retention probability `p = W_thr ^ (-α) ∈ [0, 1]` for a Pareto`(1, α)` edge exceeding
threshold `W_thr ≥ 1`. -/
public noncomputable def paretoRetentionProb {α W_thr : ℝ} (hα : 0 < α) (hW : 1 ≤ W_thr) : I :=
  ⟨W_thr ^ (-α), Real.rpow_nonneg (by linarith) _,
    Real.rpow_le_one_of_one_le_of_nonpos hW (by linarith)⟩

/-- Thresholding independent Pareto`(1, α)` edge weights at `W_thr ≥ 1` pushes forward to the
Bernoulli edge-percolation law with retention probability `W_thr ^ (-α)`. -/
public theorem map_threshold_paretoEdgeMeasure {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α W_thr : ℝ} (hα : 0 < α) (hW : 1 ≤ W_thr) :
    (paretoEdgeMeasure G α).map (fun ω (e : G.edgeFinset) => decide (W_thr ≤ ω e)) =
      (edgePercolationPMF G (paretoRetentionProb hα hW)).toMeasure := by
  let p : I := paretoRetentionProb hα hW
  let f : ℝ → Bool := fun x => decide (W_thr ≤ x)
  have hf_meas : Measurable f := measurable_decide_le W_thr
  have h1d : (ProbabilityTheory.paretoMeasure 1 α).map f = (bernPMF p).toMeasure := by
    apply Measure.ext_of_singleton
    intro b
    rw [Measure.map_apply hf_meas (measurableSet_singleton b),
      PMF.toMeasure_apply_singleton _ b (measurableSet_singleton b)]
    cases b
    · have hpre : f ⁻¹' {false} = Set.Iio W_thr := by ext x; simp [f]
      rw [hpre, paretoMeasure_Iio hα hW, bernPMF_false]
      rfl
    · have hpre : f ⁻¹' {true} = Set.Ici W_thr := by ext x; simp [f]
      rw [hpre, paretoMeasure_Ici hα hW, bernPMF_true]
      rfl
  have _ : ∀ _ : G.edgeFinset,
      SigmaFinite ((ProbabilityTheory.paretoMeasure 1 α).map f) := fun _ => by
    rw [h1d]; infer_instance
  let _ : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure 1 α) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure zero_lt_one hα
  unfold paretoEdgeMeasure
  rw [Measure.pi_map_pi (fun _ => hf_meas.aemeasurable)]
  simp_rw [h1d]
  exact (toMeasure_edgePercolationPMF G p).symm

/-- For strictly supercritical threshold `W_thr > 1`, the threshold layer
`(weightedGraphOfEdgeWeights G ω).layer W_thr` coincides identically with
`retainedGraph G (fun e => decide (W_thr ≤ ω e))`. -/
public theorem layer_weightedGraphOfEdgeWeights_eq_retainedGraph {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (ω : G.edgeFinset → ℝ)
    {W_thr : ℝ} (hW : 1 < W_thr) :
    (weightedGraphOfEdgeWeights G ω).layer W_thr =
      retainedGraph G (fun e => decide (W_thr ≤ ω e)) := by
  ext u v
  rw [WeightedSimpleGraph.layer_adj_iff, retainedGraph_adj]
  constructor
  · rintro ⟨huv, hle⟩
    have hmem : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr huv
    refine ⟨hmem, ?_⟩
    rw [weightedGraphOfEdgeWeights_weight_of_mem G ω hmem] at hle
    have hge : W_thr ≤ ω ⟨s(u, v), hmem⟩ := by
      rcases le_max_iff.mp hle with h1 | h2
      · linarith
      · exact h2
    simp [hge]
  · rintro ⟨hmem, ht⟩
    have huv : G.Adj u v := G.mem_edgeFinset.mp hmem
    have hge : W_thr ≤ ω ⟨s(u, v), hmem⟩ := by simpa using ht
    refine ⟨huv, ?_⟩
    rw [weightedGraphOfEdgeWeights_weight_of_mem G ω hmem]
    exact le_max_of_le_right hge

/-! ### Lemma `lem:wmax` (`main.tex:769-789`): Maximum Pareto Edge Weight -/

/-- Non-asymptotic lower bound for `Pr(W_max > c * D^(1/α))` on any nonempty-edge graph under
i.i.d. Pareto`(1, α)` weights. -/
public theorem pareto_maxWeight_prob_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ} (hD : 1 < D)
    {α c : ℝ} (hα : 0 < α) (hc : 1 < c) (hne : G.edgeFinset.Nonempty) :
    1 - ENNReal.ofReal
        (Real.exp (-(c ^ (-α) * ((G.edgeFinset.card : ℝ) / (D : ℝ))))) ≤
      paretoEdgeMeasure G α
        {ω | c * ((D : ℝ) ^ (1 / α)) < (weightedGraphOfEdgeWeights G ω).maxWeight} := by
  let _ : IsProbabilityMeasure (paretoEdgeMeasure G α) :=
    isProbabilityMeasure_paretoEdgeMeasure G hα
  let _ : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure 1 α) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure zero_lt_one hα
  set wStar : ℝ := (D : ℝ) ^ (1 / α)
  have hD_gt1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
  have hwStar_gt1 : 1 < wStar := Real.one_lt_rpow hD_gt1 (by positivity)
  have hcw_gt1 : 1 < c * wStar := by nlinarith
  have hcw_ge1 : 1 ≤ c * wStar := hcw_gt1.le
  set Bad : Set (G.edgeFinset → ℝ) :=
    Set.univ.pi (fun _ : G.edgeFinset => Set.Iic (c * wStar))
  have hBad_meas : MeasurableSet Bad := MeasurableSet.univ_pi fun _ => measurableSet_Iic
  have hGood_eq :
      {ω : G.edgeFinset → ℝ | c * wStar < (weightedGraphOfEdgeWeights G ω).maxWeight} =
        Badᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Bad, Set.mem_univ_pi, Set.mem_Iic,
      not_forall, not_le]
    constructor
    · intro hlt
      by_contra hall
      push Not at hall
      have hle : (weightedGraphOfEdgeWeights G ω).maxWeight ≤ c * wStar := by
        refine (weightedGraphOfEdgeWeights G ω).maxWeight_le_of_forall_le hcw_ge1 fun u v huv => ?_
        have hmem : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr huv
        rw [weightedGraphOfEdgeWeights_weight_of_mem G ω hmem]
        exact max_le hcw_ge1 (hall ⟨s(u, v), hmem⟩)
      linarith
    · rintro ⟨⟨e, he⟩, hlt⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := G.mem_edgeFinset.mp he
        have hw_le := (weightedGraphOfEdgeWeights G ω).weight_le_maxWeight huv
        rw [weightedGraphOfEdgeWeights_weight_of_mem G ω he] at hw_le
        have hmax_le : ω ⟨s(u, v), he⟩ ≤ max 1 (ω ⟨s(u, v), he⟩) := le_max_right _ _
        linarith
  rw [hGood_eq, measure_compl hBad_meas (measure_ne_top _ _), measure_univ]
  have hBad_val : paretoEdgeMeasure G α Bad =
      ENNReal.ofReal ((1 - c ^ (-α) / (D : ℝ)) ^ G.edgeFinset.card) := by
    unfold paretoEdgeMeasure
    rw [Measure.pi_pi]
    simp_rw [paretoMeasure_Iic hα hcw_ge1, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    have hpow_eq : (c * wStar) ^ (-α) = c ^ (-α) / (D : ℝ) := by
      rw [Real.mul_rpow (by linarith) (by linarith)]
      have hw_pow : wStar ^ (-α) = ((D : ℝ))⁻¹ := by
        dsimp only [wStar]
        rw [← Real.rpow_mul hD_pos.le]
        have hmul : (1 / α) * (-α) = -1 := by field_simp
        rw [hmul, Real.rpow_neg_one]
      rw [hw_pow, div_eq_mul_inv]
    rw [hpow_eq]
    have h1sub_nn : 0 ≤ 1 - c ^ (-α) / (D : ℝ) := by
      have hc_le1 : c ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc.le (by linarith)
      have hdiv_le1 : c ^ (-α) / (D : ℝ) ≤ 1 := (div_le_one hD_pos).mpr (by linarith)
      linarith
    rw [← ENNReal.ofReal_pow h1sub_nn]
  have hpow_le_exp : (1 - c ^ (-α) / (D : ℝ)) ^ G.edgeFinset.card ≤
      Real.exp (-(c ^ (-α) * ((G.edgeFinset.card : ℝ) / (D : ℝ)))) := by
    have h1sub_nn : 0 ≤ 1 - c ^ (-α) / (D : ℝ) := by
      have hc_le1 : c ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc.le (by linarith)
      have hdiv_le1 : c ^ (-α) / (D : ℝ) ≤ 1 := (div_le_one hD_pos).mpr (by linarith)
      linarith
    have h1le : 1 - c ^ (-α) / (D : ℝ) ≤ Real.exp (-(c ^ (-α) / (D : ℝ))) := by
      linarith [Real.add_one_le_exp (-(c ^ (-α) / (D : ℝ)))]
    calc (1 - c ^ (-α) / (D : ℝ)) ^ G.edgeFinset.card
        ≤ (Real.exp (-(c ^ (-α) / (D : ℝ)))) ^ G.edgeFinset.card :=
          pow_le_pow_left₀ h1sub_nn h1le _
      _ = Real.exp ((G.edgeFinset.card : ℝ) * (-(c ^ (-α) / (D : ℝ)))) :=
          (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-(c ^ (-α) * ((G.edgeFinset.card : ℝ) / (D : ℝ)))) := by
          congr 1; ring
  have _ := hne
  rw [hBad_val]
  exact tsub_le_tsub_left (ENNReal.ofReal_le_ofReal hpow_le_exp) 1

/-- **Lemma `lem:wmax` (`main.tex:769-789`)**: Let `w* = D ^ (1 / α) > 1` (with `D > 1` and
`α > 0`). If `m / D → ∞` under i.i.d. Pareto`(1, α)` edge weights, then for every constant `c > 1`,
`Pr(W_max > c * w*) → 1`. -/
public theorem pareto_maxWeight_aas
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (G : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (G n).Adj]
    (D : ℕ → ℕ) (hD : ∀ n, 1 < D n)
    {α : ℝ} (hα : 0 < α)
    (hmD : Tendsto (fun n => ((G n).edgeFinset.card : ℝ) / (D n : ℝ)) atTop atTop)
    {c : ℝ} (hc : 1 < c) :
    Tendsto
      (fun n => paretoEdgeMeasure (G n) α
        {ω | c * ((D n : ℝ) ^ (1 / α)) < (weightedGraphOfEdgeWeights (G n) ω).maxWeight})
      atTop (𝓝 1) := by
  have hc_pos : 0 < c ^ (-α) := Real.rpow_pos_of_pos (by linarith) _
  have hlow_lim : Tendsto
      (fun n => (1 : ℝ≥0∞) - ENNReal.ofReal
        (Real.exp (-(c ^ (-α) * (((G n).edgeFinset.card : ℝ) / (D n : ℝ))))))
      atTop (𝓝 1) := by
    have hmul : Tendsto (fun n => c ^ (-α) * (((G n).edgeFinset.card : ℝ) / (D n : ℝ)))
        atTop atTop :=
      Tendsto.const_mul_atTop hc_pos hmD
    have hneg : Tendsto (fun n => -(c ^ (-α) * (((G n).edgeFinset.card : ℝ) / (D n : ℝ))))
        atTop atBot :=
      tendsto_neg_atTop_atBot.comp hmul
    have hexp : Tendsto
        (fun n => Real.exp (-(c ^ (-α) * (((G n).edgeFinset.card : ℝ) / (D n : ℝ)))))
        atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg
    have hofReal : Tendsto
        (fun n => ENNReal.ofReal
          (Real.exp (-(c ^ (-α) * (((G n).edgeFinset.card : ℝ) / (D n : ℝ))))))
        atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hexp
    have hsub := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) hofReal
      (Or.inl ENNReal.one_ne_top)
    simpa using hsub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [hmD.eventually_gt_atTop 0] with n hpos
    have hD_pos : (0 : ℝ) < (D n : ℝ) := by exact_mod_cast (by have := hD n; omega : 0 < D n)
    have hm_pos : (0 : ℝ) < ((G n).edgeFinset.card : ℝ) :=
      (div_pos_iff_of_pos_right hD_pos).mp hpos
    have hne : (G n).edgeFinset.Nonempty :=
      Finset.card_pos.mp (by exact_mod_cast hm_pos)
    exact pareto_maxWeight_prob_ge (G n) (hD n) hα hc hne
  · exact Eventually.of_forall fun n => by
      let _ : IsProbabilityMeasure (paretoEdgeMeasure (G n) α) :=
        isProbabilityMeasure_paretoEdgeMeasure (G n) hα
      exact prob_le_one

/-! ### Lemma `lem:largest` on Pareto Threshold Layers -/

/-- Non-asymptotic largest-component bound directly on the Pareto threshold layer `G[w ≥ W_thr]`. -/
public theorem pareto_layer_largest_component_prob_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ} (hD : ∀ v, G.degree v ≤ D)
    {α W_thr c : ℝ} (hα : 0 < α) (hW : 1 < W_thr) (hc0 : 0 < c) (hc1 : c < 1)
    (hDp : (D : ℝ) * W_thr ^ (-α) ≤ c) (hN : 3 ≤ Fintype.card V) :
    1 - ENNReal.ofReal (1 / (Fintype.card V : ℝ)) ≤
      paretoEdgeMeasure G α
        {ω | ∀ v : V,
          (componentCard ((weightedGraphOfEdgeWeights G ω).layer W_thr) v : ℝ) ≤
            (16 / (1 - c) ^ 2) * Real.log (Fintype.card V : ℝ)} := by
  let p : I := paretoRetentionProb hα hW.le
  let f : (G.edgeFinset → ℝ) → (G.edgeFinset → Bool) := fun ω e => decide (W_thr ≤ ω e)
  have hf_meas : Measurable f :=
    Measurable.of_eval fun e => (measurable_decide_le W_thr).comp (measurable_pi_apply e)
  set S : Set (G.edgeFinset → Bool) :=
    {τ | ∀ v : V, (componentCard (retainedGraph G τ) v : ℝ) ≤
      (16 / (1 - c) ^ 2) * Real.log (Fintype.card V : ℝ)}
  have hpre :
      {ω : G.edgeFinset → ℝ | ∀ v : V,
        (componentCard ((weightedGraphOfEdgeWeights G ω).layer W_thr) v : ℝ) ≤
          (16 / (1 - c) ^ 2) * Real.log (Fintype.card V : ℝ)} =
        f ⁻¹' S := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, f,
      layer_weightedGraphOfEdgeWeights_eq_retainedGraph G ω hW]
  rw [hpre]
  have hS_meas : MeasurableSet S := (Set.to_countable S).measurableSet
  rw [← Measure.map_apply hf_meas hS_meas, map_threshold_paretoEdgeMeasure G hα hW.le,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hS_meas]
  exact percolation_largest_component_prob_ge G hD p hc0 hc1 hDp hN

/-- **Lemma `lem:largest` on Pareto layers (`main.tex:800-822`)**: Under i.i.d. Pareto`(1, α)`
weights on graphs of max degree `≤ D n`, if `W_thr n > 1` satisfies
`D n * (W_thr n) ^ (-α) ≤ c ∈ (0, 1)`, then a.a.s. every connected component of `G[w ≥ W_thr n]`
has `O(log |V n|)` vertices. -/
public theorem pareto_layer_largest_component_O_log_aas
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (G : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (G n).Adj]
    (D : ℕ → ℕ) (hD : ∀ n v, (G n).degree v ≤ D n)
    {α : ℝ} (hα : 0 < α) (W_thr : ℕ → ℝ) (hW : ∀ n, 1 < W_thr n)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hDp : ∀ n, (D n : ℝ) * (W_thr n) ^ (-α) ≤ c)
    (hN_top : Tendsto (fun n => Fintype.card (V n)) atTop atTop) :
    ∃ C : ℝ, 0 < C ∧ Tendsto
      (fun n => paretoEdgeMeasure (G n) α
        {ω | ∀ v : V n,
          (componentCard ((weightedGraphOfEdgeWeights (G n) ω).layer (W_thr n)) v : ℝ) ≤
            C * Real.log (Fintype.card (V n) : ℝ)})
      atTop (𝓝 1) := by
  refine ⟨16 / (1 - c) ^ 2, by positivity, ?_⟩
  have hlow_lim : Tendsto
      (fun n => (1 : ℝ≥0∞) - ENNReal.ofReal (1 / (Fintype.card (V n) : ℝ)))
      atTop (𝓝 1) := by
    have hinv : Tendsto (fun n => (1 : ℝ) / (Fintype.card (V n) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN_top)
    have hofReal : Tendsto (fun n => ENNReal.ofReal (1 / (Fintype.card (V n) : ℝ)))
        atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hinv
    have hsub := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) hofReal
      (Or.inl ENNReal.one_ne_top)
    simpa using hsub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [hN_top.eventually_ge_atTop 3] with n hN3
    exact pareto_layer_largest_component_prob_ge (G n) (hD n) hα (hW n) hc0 hc1 (hDp n) hN3
  · exact Eventually.of_forall fun n => by
      let _ : IsProbabilityMeasure (paretoEdgeMeasure (G n) α) :=
        isProbabilityMeasure_paretoEdgeMeasure (G n) hα
      exact prob_le_one

/-! ### Lemma `lem:break` (`main.tex:828-855`): Early Termination of `LBL-R` -/

/-- Explicit critical outer iteration `j₀(D, α) = ⌊log₂ (D ^ (1 / α))⌋₊ + 2` at which the
percolation parameter `D * (2 ^ j₀)^(-α)` is uniformly bounded by the constant `2 ^ (-α) < 1`. -/
public noncomputable def lblrCriticalIter (D : ℕ) (α : ℝ) : ℕ :=
  ⌊Real.logb 2 ((D : ℝ) ^ (1 / α))⌋₊ + 2

private theorem lblrCriticalIter_subcritical {D : ℕ} (hD : 1 < D) {α : ℝ} (hα : 0 < α) :
    (D : ℝ) * ((2 : ℝ) ^ (lblrCriticalIter D α)) ^ (-α) ≤ (2 : ℝ) ^ (-α) := by
  have hD_gt1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
  set wStar : ℝ := (D : ℝ) ^ (1 / α)
  have hwStar_gt1 : 1 < wStar := Real.one_lt_rpow hD_gt1 (by positivity)
  have hwStar_pos : 0 < wStar := by linarith
  have hlog_lt : Real.logb 2 wStar + 1 < (lblrCriticalIter D α : ℝ) := by
    unfold lblrCriticalIter
    push_cast
    linarith [Nat.lt_floor_add_one (Real.logb 2 wStar)]
  have hpow_gt : 2 * wStar < (2 : ℝ) ^ (lblrCriticalIter D α) := by
    have h1 : (2 : ℝ) ^ (Real.logb 2 wStar + 1) = 2 * wStar := by
      rw [Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num) hwStar_pos, Real.rpow_one]
      ring
    rw [← h1, ← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlog_lt
  have hneg_le : ((2 : ℝ) ^ (lblrCriticalIter D α)) ^ (-α) ≤ (2 * wStar) ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hpow_gt.le (by linarith)
  have hrhs : (D : ℝ) * (2 * wStar) ^ (-α) = (2 : ℝ) ^ (-α) := by
    rw [Real.mul_rpow (by norm_num) hwStar_pos.le]
    have hw_pow : wStar ^ (-α) = ((D : ℝ))⁻¹ := by
      dsimp only [wStar]
      rw [← Real.rpow_mul hD_pos.le]
      have hmul : (1 / α) * (-α) = -1 := by field_simp
      rw [hmul, Real.rpow_neg_one]
    rw [hw_pow]
    field_simp
  calc (D : ℝ) * ((2 : ℝ) ^ (lblrCriticalIter D α)) ^ (-α)
      ≤ (D : ℝ) * (2 * wStar) ^ (-α) := mul_le_mul_of_nonneg_left hneg_le hD_pos.le
    _ = (2 : ℝ) ^ (-α) := hrhs

private theorem lblrCriticalIter_small_components_aas
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (G : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (G n).Adj]
    (D : ℕ → ℕ) (hD1 : ∀ n, 1 < D n) (hD : ∀ n v, (G n).degree v ≤ D n)
    {α : ℝ} (hα : 0 < α)
    (hN_top : Tendsto (fun n => Fintype.card (V n)) atTop atTop) :
    Tendsto
      (fun n => paretoEdgeMeasure (G n) α
        {ω | ∀ v : V n,
          (componentCard
            ((weightedGraphOfEdgeWeights (G n) ω).layer ((2 : ℝ) ^ (lblrCriticalIter (D n) α)))
            v : ℝ) ≤ (Fintype.card (V n) : ℝ) ^ (1 / 4 : ℝ)})
      atTop (𝓝 1) := by
  set c0 : ℝ := (2 : ℝ) ^ (-α)
  have hc0_pos : 0 < c0 := Real.rpow_pos_of_pos two_pos _
  have hc0_lt1 : c0 < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hW_gt1 : ∀ n, (1 : ℝ) < (2 : ℝ) ^ (lblrCriticalIter (D n) α) := fun n => by
    unfold lblrCriticalIter
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (⌊Real.logb 2 ((D n : ℝ) ^ (1 / α))⌋₊ + 2) := by
      have : (2 : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (⌊Real.logb 2 ((D n : ℝ) ^ (1 / α))⌋₊ + 2) :=
        pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (by omega)
      linarith [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
    linarith
  obtain ⟨C, hC_pos, hlog_lim⟩ := pareto_layer_largest_component_O_log_aas G D hD hα
    (fun n => (2 : ℝ) ^ (lblrCriticalIter (D n) α)) hW_gt1 hc0_pos hc0_lt1
    (fun n => lblrCriticalIter_subcritical (hD1 n) hα) hN_top
  have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).bound
    (show 0 < C⁻¹ by positivity)
  have hreal_top : Tendsto (fun n => (Fintype.card (V n) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN_top
  have hev_dom : ∀ᶠ n in atTop,
      C * Real.log (Fintype.card (V n) : ℝ) ≤ (Fintype.card (V n) : ℝ) ^ (1 / 4 : ℝ) := by
    filter_upwards [hreal_top.eventually hlo, hreal_top.eventually_ge_atTop 1] with n hbd h1
    have hlog_nn : 0 ≤ Real.log (Fintype.card (V n) : ℝ) := Real.log_nonneg h1
    have hrpow_nn : 0 ≤ (Fintype.card (V n) : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hrpow_nn] at hbd
    have hmul := mul_le_mul_of_nonneg_left hbd hC_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hC_pos.ne', one_mul] at hmul
    exact hmul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlog_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [hev_dom] with n hdom
    refine measure_mono fun ω hω v => (hω v).trans hdom
  · exact Eventually.of_forall fun n => by
      let _ : IsProbabilityMeasure (paretoEdgeMeasure (G n) α) :=
        isProbabilityMeasure_paretoEdgeMeasure (G n) hα
      exact prob_le_one

private theorem tendsto_measure_inter_one {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (A B : ∀ n, Set (Ω n)) (hAm : ∀ n, MeasurableSet (A n)) (hBm : ∀ n, MeasurableSet (B n))
    (hA : Tendsto (fun n => μ n (A n)) atTop (𝓝 1))
    (hB : Tendsto (fun n => μ n (B n)) atTop (𝓝 1)) :
    Tendsto (fun n => μ n (A n ∩ B n)) atTop (𝓝 1) := by
  have hAc : Tendsto (fun n => μ n (A n)ᶜ) atTop (𝓝 0) := by
    have hsub := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) hA
      (Or.inl ENNReal.one_ne_top)
    simp only [tsub_self] at hsub
    refine hsub.congr fun n => ?_
    rw [measure_compl (hAm n) (measure_ne_top _ _), measure_univ]
  have hBc : Tendsto (fun n => μ n (B n)ᶜ) atTop (𝓝 0) := by
    have hsub := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) hB
      (Or.inl ENNReal.one_ne_top)
    simp only [tsub_self] at hsub
    refine hsub.congr fun n => ?_
    rw [measure_compl (hBm n) (measure_ne_top _ _), measure_univ]
  have hlow : Tendsto (fun n => (1 : ℝ≥0∞) - (μ n (A n)ᶜ + μ n (B n)ᶜ)) atTop (𝓝 1) := by
    have hsum : Tendsto (fun n => μ n (A n)ᶜ + μ n (B n)ᶜ) atTop (𝓝 0) := by
      simpa using hAc.add hBc
    have hsub := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) hsum
      (Or.inl ENNReal.one_ne_top)
    simpa using hsub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · refine Eventually.of_forall fun n => ?_
    rw [tsub_le_iff_right]
    have hcompl_eq : (A n ∩ B n)ᶜ = (A n)ᶜ ∪ (B n)ᶜ := Set.compl_inter (A n) (B n)
    have hsum1 : μ n (A n ∩ B n) + μ n (A n ∩ B n)ᶜ = 1 := by
      rw [← measure_union disjoint_compl_right ((hAm n).inter (hBm n)).compl,
        Set.union_compl_self, measure_univ]
    have hunion_le : μ n (A n ∩ B n)ᶜ ≤ μ n (A n)ᶜ + μ n (B n)ᶜ := by
      rw [hcompl_eq]
      exact measure_union_le _ _
    calc (1 : ℝ≥0∞) = μ n (A n ∩ B n) + μ n (A n ∩ B n)ᶜ := hsum1.symm
      _ ≤ μ n (A n ∩ B n) + (μ n (A n)ᶜ + μ n (B n)ᶜ) := add_le_add_right hunion_le _
  · exact Eventually.of_forall fun _ => prob_le_one

/-- **Lemma `lem:break` (`main.tex:828-855`)**: Under `m / D → ∞`, `|V| → ∞`, and i.i.d.
Pareto`(1, α)` edge weights (`α > 0`, `1 < D`), for EVERY natural number `i : ℕ`, asymptotically
almost surely there is an outer-loop iteration `j` at least `i` iterations before `⌊log₂ W_max⌋₊`
at which every connected component of `G[w ≥ 2^j]` has size at most `|V| ^ (1 / 4)` (triggering
the early-termination `break` of `LBL-R`). -/
public theorem lblr_early_termination_aas
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (G : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (G n).Adj]
    (D : ℕ → ℕ) (hD1 : ∀ n, 1 < D n) (hD : ∀ n v, (G n).degree v ≤ D n)
    {α : ℝ} (hα : 0 < α)
    (hmD : Tendsto (fun n => ((G n).edgeFinset.card : ℝ) / (D n : ℝ)) atTop atTop)
    (hN_top : Tendsto (fun n => Fintype.card (V n)) atTop atTop)
    (i : ℕ) :
    Tendsto
      (fun n => paretoEdgeMeasure (G n) α
        {ω | ∃ j : ℕ,
          j + i ≤ ⌊Real.logb 2 (weightedGraphOfEdgeWeights (G n) ω).maxWeight⌋₊ ∧
          ∀ v : V n,
            (componentCard
              ((weightedGraphOfEdgeWeights (G n) ω).layer ((2 : ℝ) ^ j)) v : ℝ) ≤
              (Fintype.card (V n) : ℝ) ^ (1 / 4 : ℝ)})
      atTop (𝓝 1) := by
  let _ : ∀ n, IsProbabilityMeasure (paretoEdgeMeasure (G n) α) :=
    fun n => isProbabilityMeasure_paretoEdgeMeasure (G n) hα
  let A (n : ℕ) : Set ((G n).edgeFinset → ℝ) :=
    {ω | ∀ v : V n,
      (componentCard
        ((weightedGraphOfEdgeWeights (G n) ω).layer ((2 : ℝ) ^ (lblrCriticalIter (D n) α)))
        v : ℝ) ≤ (Fintype.card (V n) : ℝ) ^ (1 / 4 : ℝ)}
  let c : ℝ := (2 : ℝ) ^ (i + 3)
  have hc : 1 < c := by
    dsimp only [c]
    have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ (i + 3) := by
      have := pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (show 3 ≤ i + 3 by omega)
      linarith [show (2 : ℝ) ^ (3 : ℕ) = 8 by norm_num]
    linarith
  let B (n : ℕ) : Set ((G n).edgeFinset → ℝ) :=
    {ω | c * ((D n : ℝ) ^ (1 / α)) < (weightedGraphOfEdgeWeights (G n) ω).maxWeight}
  have hAm : ∀ n, MeasurableSet (A n) := fun n => by
    have hW : (1 : ℝ) < (2 : ℝ) ^ (lblrCriticalIter (D n) α) := by
      unfold lblrCriticalIter
      have := pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2)
        (show 2 ≤ ⌊Real.logb 2 ((D n : ℝ) ^ (1 / α))⌋₊ + 2 by omega)
      linarith [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
    let f : ((G n).edgeFinset → ℝ) → ((G n).edgeFinset → Bool) :=
      fun ω e => decide ((2 : ℝ) ^ (lblrCriticalIter (D n) α) ≤ ω e)
    have hf_meas : Measurable f :=
      Measurable.of_eval fun e =>
        (measurable_decide_le ((2 : ℝ) ^ (lblrCriticalIter (D n) α))).comp (measurable_pi_apply e)
    let S : Set ((G n).edgeFinset → Bool) :=
      {τ | ∀ v : V n, (componentCard (retainedGraph (G n) τ) v : ℝ) ≤
        (Fintype.card (V n) : ℝ) ^ (1 / 4 : ℝ)}
    have hpre : A n = f ⁻¹' S := by
      ext ω
      simp only [A, Set.mem_ofPred_eq, Set.mem_preimage, S, f,
        layer_weightedGraphOfEdgeWeights_eq_retainedGraph (G n) ω hW]
    rw [hpre]
    exact hf_meas ((Set.to_countable S).measurableSet)
  have hBm : ∀ n, MeasurableSet (B n) := fun n => by
    by_cases hne : (G n).edgeFinset.Nonempty
    · have hD_gt1 : (1 : ℝ) < (D n : ℝ) := by exact_mod_cast hD1 n
      have hcw_gt1 : 1 < c * ((D n : ℝ) ^ (1 / α)) := by
        have := Real.one_lt_rpow hD_gt1 (by positivity : 0 < 1 / α)
        nlinarith
      have hEq : B n = (Set.univ.pi
          (fun _ : (G n).edgeFinset => Set.Iic (c * ((D n : ℝ) ^ (1 / α)))))ᶜ := by
        ext ω
        simp only [B, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_univ_pi, Set.mem_Iic,
          not_forall, not_le]
        constructor
        · intro hlt
          by_contra hall
          push Not at hall
          have hle : (weightedGraphOfEdgeWeights (G n) ω).maxWeight ≤
              c * ((D n : ℝ) ^ (1 / α)) := by
            refine (weightedGraphOfEdgeWeights (G n) ω).maxWeight_le_of_forall_le hcw_gt1.le
              fun u v huv => ?_
            have hmem : s(u, v) ∈ (G n).edgeFinset := (G n).mem_edgeFinset.mpr huv
            rw [weightedGraphOfEdgeWeights_weight_of_mem (G n) ω hmem]
            exact max_le hcw_gt1.le (hall ⟨s(u, v), hmem⟩)
          linarith
        · rintro ⟨⟨e, he⟩, hlt⟩
          induction e using Sym2.ind with
          | _ u v =>
            have huv : (G n).Adj u v := (G n).mem_edgeFinset.mp he
            have hw_le := (weightedGraphOfEdgeWeights (G n) ω).weight_le_maxWeight huv
            rw [weightedGraphOfEdgeWeights_weight_of_mem (G n) ω he] at hw_le
            linarith [le_max_right (1 : ℝ) (ω ⟨s(u, v), he⟩)]
      rw [hEq]
      exact (MeasurableSet.univ_pi fun _ => measurableSet_Iic).compl
    · have hemp : B n = ∅ := by
        ext ω
        simp only [B, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        have hD_gt1 : (1 : ℝ) < (D n : ℝ) := by exact_mod_cast hD1 n
        have hcw_ge1 : 1 ≤ c * ((D n : ℝ) ^ (1 / α)) := by
          have := Real.one_lt_rpow hD_gt1 (by positivity : 0 < 1 / α)
          nlinarith
        have hmax1 : (weightedGraphOfEdgeWeights (G n) ω).maxWeight = 1 :=
          (weightedGraphOfEdgeWeights (G n) ω).maxWeight_eq_one_of_not_nonempty hne
        linarith
      rw [hemp]
      exact MeasurableSet.empty
  have hA_lim := lblrCriticalIter_small_components_aas G D hD1 hD hα hN_top
  have hB_lim := pareto_maxWeight_aas G D hD1 hα hmD hc
  have hinter_lim := tendsto_measure_inter_one (fun n => paretoEdgeMeasure (G n) α)
    A B hAm hBm hA_lim hB_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinter_lim tendsto_const_nhds ?_ ?_
  · refine Eventually.of_forall fun n => measure_mono fun ω ⟨hAω, hBω⟩ => ?_
    refine ⟨lblrCriticalIter (D n) α, ?_, hAω⟩
    have hD_gt1 : (1 : ℝ) < (D n : ℝ) := by exact_mod_cast hD1 n
    set wStar : ℝ := (D n : ℝ) ^ (1 / α)
    have hwStar_gt1 : 1 < wStar := Real.one_lt_rpow hD_gt1 (by positivity)
    have hwStar_pos : 0 < wStar := by linarith
    have hlog_w_nn : 0 ≤ Real.logb 2 wStar := Real.logb_nonneg one_lt_two hwStar_gt1.le
    have hj0_le : (lblrCriticalIter (D n) α : ℝ) ≤ Real.logb 2 wStar + 2 := by
      unfold lblrCriticalIter
      push_cast
      linarith [Nat.floor_le hlog_w_nn]
    have hlog_lt : (lblrCriticalIter (D n) α + i : ℝ) + 1 <
        Real.logb 2 (weightedGraphOfEdgeWeights (G n) ω).maxWeight := by
      have hcw_pos : 0 < c * wStar := by positivity
      have hlog_mono : Real.logb 2 (c * wStar) <
          Real.logb 2 (weightedGraphOfEdgeWeights (G n) ω).maxWeight :=
        Real.logb_lt_logb one_lt_two hcw_pos hBω
      have hlog_cw : Real.logb 2 (c * wStar) = (i : ℝ) + 3 + Real.logb 2 wStar := by
        dsimp only [c]
        rw [Real.logb_mul (by positivity) hwStar_pos.ne', Real.logb_pow,
          Real.logb_self_eq_one one_lt_two]
        push_cast
        ring
      linarith
    have hle_fl : ((lblrCriticalIter (D n) α + i : ℕ) : ℝ) ≤
        Real.logb 2 (weightedGraphOfEdgeWeights (G n) ω).maxWeight := by
      push_cast; linarith
    exact Nat.le_floor hle_fl
  · exact Eventually.of_forall fun _ => prob_le_one

/-! ### Theorem `thm:complexity` (`main.tex:857-864`): Expected Query Complexity of `LBL-R` -/

/-- Deterministic-weight query-complexity bound for `lblrLoop`: if every connected component of
`G.layer (2 ^ j₀)` has size at most `|V| ^ (1 / 4)`, then starting from any `jStart ≤ j₀` the
expected query count of `lblrLoop` is at most `(j₀ - jStart + 1)` times the single-iteration
bound from `lblrIteration_expected_queries`. -/
public theorem lblrLoop_expected_queries_of_break {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedSimpleGraph V) [DecidableRel G.graph.Adj]
    {D : ℕ} (hD1 : 1 ≤ D) (hD : ∀ v, G.graph.degree v ≤ D) (hN : 16 ≤ Fintype.card V)
    {j₀ : ℕ}
    (hbreak : ∀ v : V,
      (componentCard (G.layer ((2 : ℝ) ^ j₀)) v : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 / 4 : ℝ)) :
    ∀ (remaining jStart : ℕ) (_ : jStart ≤ j₀)
      (hsucc : ∀ j, jStart ≤ j → j < jStart + remaining →
        ∀ c (hc : c ∈ (findConnectedComponents (V := V) ((2 : ℝ) ^ j)).eval G.compositeOracle),
          ¬ isSmallComponent (Fintype.card V) c.card →
          ∃ E q, (some E, q) ∈
            ((reconstructAttempt c ((findConnectedComponents_correct G ((2 : ℝ) ^ j)).1 c hc)
              D ((2 : ℝ) ^ j) 36 (reconstructBudget D c.card)).eval G.compositeOracle).support),
      pmfExpectedQueries (lblrLoop G D 36 (reconstructBudget D) jStart remaining hsucc) ≤
        ((j₀ - jStart + 1 : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal (lblrIterConst * ((D : ℝ) ^ 3) *
            ((Fintype.card V : ℝ) ^ (3 / 2 : ℝ)) *
            (Real.log (Fintype.card V : ℝ)) ^ 2 *
            Real.log (Real.log (Fintype.card V : ℝ))) := by
  classical
  set iterB : ℝ≥0∞ := ENNReal.ofReal (lblrIterConst * ((D : ℝ) ^ 3) *
    ((Fintype.card V : ℝ) ^ (3 / 2 : ℝ)) *
    (Real.log (Fintype.card V : ℝ)) ^ 2 *
    Real.log (Real.log (Fintype.card V : ℝ)))
  intro remaining
  induction remaining with
  | zero =>
    intro jStart _ hsucc
    rw [lblrLoop_zero, pmfExpectedQueries_pure]
    simp
  | succ r ih =>
    intro jStart hj hsucc
    rw [lblrLoop_succ, lblrIteration_eq, PMF.bind_map]
    set cs := (findConnectedComponents (V := V) ((2 : ℝ) ^ jStart)).eval G.compositeOracle
    set qComp := (findConnectedComponents (V := V) ((2 : ℝ) ^ jStart)).countQueries
      G.compositeOracle
    set inner := lblrInnerLoop G D ((2 : ℝ) ^ jStart) 36 (reconstructBudget D) cs
      (findConnectedComponents_correct G ((2 : ℝ) ^ jStart)).1
      (hsucc jStart le_rfl (by omega))
    have hiter : (qComp : ℝ≥0∞) + pmfExpectedQueries inner ≤ iterB :=
      lblrIteration_expected_queries G hD1 hD hN jStart (hsucc jStart le_rfl (by omega))
    have hmap_eq : pmfExpectedQueries (inner.map fun x => (x.1, qComp + x.2)) =
        (qComp : ℝ≥0∞) + pmfExpectedQueries inner :=
      pmfExpectedQueries_map_add inner (fun e => e) qComp
    by_cases hflag : ∀ c ∈ cs, isSmallComponent (Fintype.card V) c.card
    · have hsimp :
          inner.bind
            ((fun x : (Sym2 V → ℝ) × Bool × ℕ =>
                if x.2.1 = true then PMF.pure (x.1, x.2.2)
                else
                  (lblrLoop G D 36 (reconstructBudget D) (jStart + 1) r
                    (fun j hj1 hj2 => hsucc j (by omega) (by omega))).map fun y =>
                      (mergeEdgeMap x.1 y.1, x.2.2 + y.2)) ∘
              fun x : (Sym2 V → ℝ) × ℕ =>
                (x.1,
                  by
                    classical
                    exact decide (∀ c ∈ cs, isSmallComponent (Fintype.card V) c.card),
                  qComp + x.2)) =
          inner.map fun x => (x.1, qComp + x.2) := by
        have hdec : (by classical exact decide (∀ c ∈ cs, isSmallComponent (Fintype.card V) c.card))
            = true := decide_eq_true hflag
        simp only [Function.comp_def, hdec, ite_true]
        rfl
      rw [hsimp, hmap_eq]
      have h1le : (1 : ℝ≥0∞) ≤ ((j₀ - jStart + 1 : ℕ) : ℝ≥0∞) := by
        exact_mod_cast (by omega : 1 ≤ j₀ - jStart + 1)
      calc (qComp : ℝ≥0∞) + pmfExpectedQueries inner
          ≤ iterB := hiter
        _ = 1 * iterB := (one_mul iterB).symm
        _ ≤ ((j₀ - jStart + 1 : ℕ) : ℝ≥0∞) * iterB := mul_le_mul_left h1le iterB
    · have hne : jStart ≠ j₀ := by
        rintro rfl
        apply hflag
        intro c hc
        have ⟨hne_c, _, _, hcomp⟩ := findConnectedComponents_correct G ((2 : ℝ) ^ jStart)
        obtain ⟨v, hv⟩ := hne_c c hc
        have hcard_eq : c.card = componentCard (G.layer ((2 : ℝ) ^ jStart)) v := by
          rw [componentCard_eq_card_filter]
          congr 1
          ext u
          rw [Finset.mem_filter]
          exact ⟨fun hu => ⟨Finset.mem_univ u, (hcomp c hc v hv u).mp hu⟩,
            fun ⟨_, hreach⟩ => (hcomp c hc v hv u).mpr hreach⟩
        rw [isSmallComponent_iff, hcard_eq]
        exact hbreak v
      have hlt : jStart + 1 ≤ j₀ := by omega
      have hsimp :
          inner.bind
            ((fun x : (Sym2 V → ℝ) × Bool × ℕ =>
                if x.2.1 = true then PMF.pure (x.1, x.2.2)
                else
                  (lblrLoop G D 36 (reconstructBudget D) (jStart + 1) r
                    (fun j hj1 hj2 => hsucc j (by omega) (by omega))).map fun y =>
                      (mergeEdgeMap x.1 y.1, x.2.2 + y.2)) ∘
              fun x : (Sym2 V → ℝ) × ℕ =>
                (x.1,
                  by
                    classical
                    exact decide (∀ c ∈ cs, isSmallComponent (Fintype.card V) c.card),
                  qComp + x.2)) =
          (inner.map fun x => (x.1, qComp + x.2)).bind fun x =>
            (lblrLoop G D 36 (reconstructBudget D) (jStart + 1) r
              (fun j hj1 hj2 => hsucc j (by omega) (by omega))).map fun y =>
                (mergeEdgeMap x.1 y.1, x.2 + y.2) := by
        have hdec : (by classical exact decide (∀ c ∈ cs, isSmallComponent (Fintype.card V) c.card))
            = false := decide_eq_false hflag
        simp only [Function.comp_def, hdec, Bool.false_eq_true, ite_false, PMF.bind_map]
      rw [hsimp, pmfExpectedQueries_bind_map_add, hmap_eq]
      have hih := ih (jStart + 1) hlt (fun j hj1 hj2 => hsucc j (by omega) (by omega))
      have hnat : 1 + (j₀ - (jStart + 1) + 1) = j₀ - jStart + 1 := by omega
      calc (qComp : ℝ≥0∞) + pmfExpectedQueries inner +
            pmfExpectedQueries (lblrLoop G D 36 (reconstructBudget D) (jStart + 1) r _)
          ≤ iterB + ((j₀ - (jStart + 1) + 1 : ℕ) : ℝ≥0∞) * iterB := add_le_add hiter hih
        _ = (1 + ((j₀ - (jStart + 1) + 1 : ℕ) : ℝ≥0∞)) * iterB := by rw [add_mul, one_mul]
        _ = ((j₀ - jStart + 1 : ℕ) : ℝ≥0∞) * iterB := by
            rw [← Nat.cast_one, ← Nat.cast_add, hnat]

/-- **Theorem `thm:complexity` (`main.tex:857-864`)**: Under i.i.d. Pareto`(1, α)` edge weights
(`α > 0`) on any graph sequence of size `|V n| → ∞` and maximum degree `≤ D n` (`3 ≤ D n`),
asymptotically almost surely the randomized algorithm `LBL-R` both:
1. exactly reconstructs the weighted graph `G_ω` (`∀ (E, q) ∈ support, E = G_ω.weight`), and
2. achieves expected query complexity (with respect to the algorithm's internal randomness)
   bounded by `(3 + (1 / α) log₂ D n) * lblrIterConst * D^3 * |V|^{3/2} * log^2 |V| * log log |V|`,
   matching `Õ((1 + (1 / α) log D) D³ n^{3/2})`. -/
public theorem lblr_query_complexity
    {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, LinearOrder (V n)]
    (G : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (G n).Adj]
    (D : ℕ → ℕ) (hD3 : ∀ n, 3 ≤ D n) (hD : ∀ n v, (G n).degree v ≤ D n)
    {α : ℝ} (hα : 0 < α)
    (hN_top : Tendsto (fun n => Fintype.card (V n)) atTop atTop) :
    Tendsto
      (fun n => paretoEdgeMeasure (G n) α
        {ω |
          let Gω := weightedGraphOfEdgeWeights (G n) ω
          let hsucc := fun j _ =>
            lblr_hsucc_of_degree_le Gω (by have := hD3 n; omega) (hD n) ((2 : ℝ) ^ j)
          (∀ E q, (E, q) ∈ (lblr Gω (D n) 36 (reconstructBudget (D n)) hsucc).support →
            E = Gω.weight) ∧
          pmfExpectedQueries (lblr Gω (D n) 36 (reconstructBudget (D n)) hsucc) ≤
            ENNReal.ofReal ((3 + (1 / α) * Real.logb 2 (D n : ℝ)) *
              lblrIterConst * ((D n : ℝ) ^ 3) * ((Fintype.card (V n) : ℝ) ^ (3 / 2 : ℝ)) *
              (Real.log (Fintype.card (V n) : ℝ)) ^ 2 *
              Real.log (Real.log (Fintype.card (V n) : ℝ)))})
      atTop (𝓝 1) := by
  have hD1 : ∀ n, 1 < D n := fun n => by have := hD3 n; omega
  have hbreak_lim := lblrCriticalIter_small_components_aas G D hD1 hD hα hN_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbreak_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [hN_top.eventually_ge_atTop 16] with n hN16
    refine measure_mono fun ω hω => ?_
    dsimp only [Set.mem_ofPred_eq] at hω ⊢
    set Gω := weightedGraphOfEdgeWeights (G n) ω
    have hD_ge1 : 1 ≤ D n := by have := hD3 n; omega
    set hsucc := fun j (_ : j ≤ ⌊Real.logb 2 Gω.maxWeight⌋₊) =>
      lblr_hsucc_of_degree_le Gω hD_ge1 (hD n) ((2 : ℝ) ^ j)
    refine ⟨?_, ?_⟩
    · intro E q hmem
      exact lblr_correct Gω (hD3 n) 36 (reconstructBudget (D n)) hsucc hmem
    · rw [lblr_eq_loop]
      have hloop := lblrLoop_expected_queries_of_break Gω hD_ge1 (hD n) hN16 hω
        (⌊Real.logb 2 Gω.maxWeight⌋₊ + 1) 0 (Nat.zero_le _)
        (fun j _ hj2 => hsucc j (by omega))
      simp only [Nat.sub_zero] at hloop
      have hj0_le : ((lblrCriticalIter (D n) α + 1 : ℕ) : ℝ) ≤
          3 + (1 / α) * Real.logb 2 (D n : ℝ) := by
        unfold lblrCriticalIter
        push_cast
        have hD_gt1 : (1 : ℝ) < (D n : ℝ) := by exact_mod_cast hD1 n
        have hD_pos : (0 : ℝ) < (D n : ℝ) := by linarith
        have hlog_eq : Real.logb 2 ((D n : ℝ) ^ (1 / α)) = (1 / α) * Real.logb 2 (D n : ℝ) :=
          Real.logb_rpow_eq_mul_logb_of_pos hD_pos
        have hlog_nn : 0 ≤ Real.logb 2 ((D n : ℝ) ^ (1 / α)) :=
          Real.logb_nonneg one_lt_two (Real.one_le_rpow hD_gt1.le (by positivity))
        linarith [Nat.floor_le hlog_nn]
      have hlog_nn : 0 ≤ Real.log (Real.log (Fintype.card (V n) : ℝ)) := by
        linarith [one_lt_log_log_of_ge_sixteen hN16]
      have hC_nn : 0 ≤ lblrIterConst := lblrIterConst_pos.le
      have hiter_nn : 0 ≤ lblrIterConst * ((D n : ℝ) ^ 3) *
          ((Fintype.card (V n) : ℝ) ^ (3 / 2 : ℝ)) *
          (Real.log (Fintype.card (V n) : ℝ)) ^ 2 *
          Real.log (Real.log (Fintype.card (V n) : ℝ)) := by positivity
      calc pmfExpectedQueries _
          ≤ ((lblrCriticalIter (D n) α + 1 : ℕ) : ℝ≥0∞) *
              ENNReal.ofReal (lblrIterConst * ((D n : ℝ) ^ 3) *
                ((Fintype.card (V n) : ℝ) ^ (3 / 2 : ℝ)) *
                (Real.log (Fintype.card (V n) : ℝ)) ^ 2 *
                Real.log (Real.log (Fintype.card (V n) : ℝ))) := hloop
        _ = ENNReal.ofReal (((lblrCriticalIter (D n) α + 1 : ℕ) : ℝ) *
              (lblrIterConst * ((D n : ℝ) ^ 3) *
                ((Fintype.card (V n) : ℝ) ^ (3 / 2 : ℝ)) *
                (Real.log (Fintype.card (V n) : ℝ)) ^ 2 *
                Real.log (Real.log (Fintype.card (V n) : ℝ)))) := by
              rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal ((3 + (1 / α) * Real.logb 2 (D n : ℝ)) *
              lblrIterConst * ((D n : ℝ) ^ 3) * ((Fintype.card (V n) : ℝ) ^ (3 / 2 : ℝ)) *
              (Real.log (Fintype.card (V n) : ℝ)) ^ 2 *
              Real.log (Real.log (Fintype.card (V n) : ℝ))) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hmul := mul_le_mul_of_nonneg_right hj0_le hiter_nn
              linarith
  · exact Eventually.of_forall fun n => by
      let _ : IsProbabilityMeasure (paretoEdgeMeasure (G n) α) :=
        isProbabilityMeasure_paretoEdgeMeasure (G n) hα
      exact prob_le_one

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Connected band graph on `Fin m` connecting distinct vertices at index distance `≤ 3`
(maximum degree `≤ 6`, `≥ m - 1` edges). -/
@[expose]
public def witnessGraph (m : ℕ) : SimpleGraph (Fin m) where
  Adj u v := u.1 ≠ v.1 ∧ u.1 ≤ v.1 + 3 ∧ v.1 ≤ u.1 + 3
  symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Decidable adjacency for `witnessGraph m`. -/
public instance instDecidableRelWitnessGraphAdj (m : ℕ) :
    DecidableRel (witnessGraph m).Adj := fun u v =>
  inferInstanceAs (Decidable (u.1 ≠ v.1 ∧ u.1 ≤ v.1 + 3 ∧ v.1 ≤ u.1 + 3))

/-- Every vertex of `witnessGraph m` has degree at most `6`. -/
public theorem witnessGraph_degree_le (m : ℕ) (u : Fin m) :
    (witnessGraph m).degree u ≤ 6 := by
  classical
  let target : Finset ℕ := {u.1 + 1, u.1 + 2, u.1 + 3, u.1 - 1, u.1 - 2, u.1 - 3}
  have hinj : ((witnessGraph m).neighborFinset u).card ≤ target.card := by
    refine Finset.card_le_card_of_injOn (fun v => v.1) ?_ ?_
    · intro v hv
      have hadj : (witnessGraph m).Adj u v := (SimpleGraph.mem_neighborFinset ..).mp hv
      rcases hadj with ⟨hne, h1, h2⟩
      simp only [Finset.mem_coe, target, Finset.mem_insert, Finset.mem_singleton]
      omega
    · intro v₁ _ v₂ _ heq
      exact Fin.ext heq
  have ht : target.card ≤ 6 := by
    dsimp only [target]
    exact (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
      (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
      (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
      (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
      (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ (by simp)
  exact (SimpleGraph.card_neighborFinset_eq_degree (G := witnessGraph m) (v := u)).symm.le.trans
    (hinj.trans ht)

/-- `witnessGraph (n + 16)` is connected for every `n : ℕ`. -/
public theorem witnessGraph_connected (n : ℕ) : (witnessGraph (n + 16)).Connected := by
  refine ⟨fun u v => ?_⟩
  have hreach0 : ∀ (k : ℕ) (hk : k < n + 16),
      (witnessGraph (n + 16)).Reachable ⟨0, by omega⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have hadj : (witnessGraph (n + 16)).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
        refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> omega
      exact (ih (by omega)).trans hadj.reachable
  exact (hreach0 u.1 u.2).symm.trans (hreach0 v.1 v.2)

/-- `witnessGraph (n + 16)` has at least `n + 15` edges. -/
public theorem witnessGraph_edgeFinset_card_ge (n : ℕ) :
    n + 15 ≤ (witnessGraph (n + 16)).edgeFinset.card := by
  classical
  have hcard : (Finset.univ : Finset (Fin (n + 15))).card ≤
      (witnessGraph (n + 16)).edgeFinset.card := by
    refine Finset.card_le_card_of_injOn
      (fun i : Fin (n + 15) => s((⟨i.1, by omega⟩ : Fin (n + 16)), ⟨i.1 + 1, by omega⟩)) ?_ ?_
    · intro i _
      simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset]
      refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> omega
    · intro i _ j _ heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.ext (by simpa using congrArg Fin.val h1)
      · have hv1 : i.1 = j.1 + 1 := by simpa using congrArg Fin.val h1
        have hv2 : i.1 + 1 = j.1 := by simpa using congrArg Fin.val h2
        omega
  simpa using hcard

/-- Unconditional non-degenerate joint-hypothesis witness: the family `witnessGraph (n + 16)`
with degree bound `D = 6`, Pareto shape `α = 2`, and edge weights `2` simultaneously satisfies
every hypothesis of `lblr_correct`, `ntr_correct`, `ntr_query_complexity`, `pareto_maxWeight_aas`,
`lblr_early_termination_aas`, and `lblr_query_complexity`. -/
public theorem witness_joint_nonvacuous :
    (∀ _ : ℕ, 3 ≤ (6 : ℕ)) ∧
    (∀ n v, (witnessGraph (n + 16)).degree v ≤ 6) ∧
    (∀ n, (witnessGraph (n + 16)).Connected) ∧
    (Tendsto (fun n => Fintype.card (Fin (n + 16))) atTop atTop) ∧
    (Tendsto (fun n => ((witnessGraph (n + 16)).edgeFinset.card : ℝ) / (6 : ℝ)) atTop atTop) ∧
    (let G0 : WeightedSimpleGraph (Fin 16) :=
        weightedGraphOfEdgeWeights (witnessGraph 16) (fun _ => 2);
      (∀ u v, G0.graph.Adj u v → G0.weight s(u, v) ≤ 2) ∧
      (∀ E q, (E, q) ∈ (lblr G0 6 36 (reconstructBudget 6)
        (fun j _ => lblr_hsucc_of_degree_le G0 (by omega)
          (fun v => witnessGraph_degree_le 16 v) ((2 : ℝ) ^ j))).support → E = G0.weight) ∧
      (∃ hsucc : ∃ E q, (some E, q) ∈
          ((ntrAttempt (V := Fin 16) 6 2 36 (ntrBudget 6 2 16)).eval
            G0.noThresholdOracle).support,
        (∀ E q, (E, q) ∈ (ntr G0 6 2 36 (ntrBudget 6 2 16) hsucc).support → E = G0.weight) ∧
        pmfExpectedQueries (ntr G0 6 2 36 (ntrBudget 6 2 16) hsucc) ≤
          ENNReal.ofReal (12684 * ((16 : ℝ) ^ (3 / 2 : ℝ)) * ((6 : ℝ) ^ (3 * (2 : ℝ))) *
            (Real.log (16 : ℝ)) ^ 2 * Real.log (Real.log (16 : ℝ))))) := by
  refine ⟨fun _ => by omega, fun n v => witnessGraph_degree_le (n + 16) v,
    witnessGraph_connected, ?_, ?_, ?_⟩
  · have h : (fun n : ℕ => Fintype.card (Fin (n + 16))) = fun n => n + 16 := by
      funext n; exact Fintype.card_fin (n + 16)
    rw [h]
    exact tendsto_atTop_mono (fun n => Nat.le_add_right n 16) tendsto_id
  · refine tendsto_atTop_mono (fun n => ?_)
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 6))
    have hge : (n : ℝ) ≤ ((witnessGraph (n + 16)).edgeFinset.card : ℝ) := by
      exact_mod_cast (Nat.le_add_right n 15).trans (witnessGraph_edgeFinset_card_ge n)
    exact div_le_div_of_nonneg_right hge (by norm_num)
  · dsimp only
    let G0 : WeightedSimpleGraph (Fin 16) :=
      weightedGraphOfEdgeWeights (witnessGraph 16) (fun _ => 2)
    have hdeg : ∀ v, G0.graph.degree v ≤ 6 := fun v => witnessGraph_degree_le 16 v
    have hw2 : ∀ u v, G0.graph.Adj u v → G0.weight s(u, v) ≤ 2 := by
      intro u v huv
      have hmem : s(u, v) ∈ (witnessGraph 16).edgeFinset :=
        (witnessGraph 16).mem_edgeFinset.mpr huv
      rw [weightedGraphOfEdgeWeights_weight_of_mem (witnessGraph 16) (fun _ => 2) hmem]
      norm_num
    refine ⟨hw2, ?_, ?_⟩
    · intro E q hmem
      exact lblr_correct G0 (by omega) 36 (reconstructBudget 6) _ hmem
    · simpa [Fintype.card_fin] using
        ntr_query_complexity G0 (witnessGraph_connected 0) (by omega : 2 ≤ 6) hdeg
          (by norm_num : (1 : ℝ) ≤ 2) hw2 (by simp)

end Papers.arxiv_2511_14882
