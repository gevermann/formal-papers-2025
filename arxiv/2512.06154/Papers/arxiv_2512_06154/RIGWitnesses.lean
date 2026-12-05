module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barproda Halder, Pasan Dissanayake,
   Sanghamitra Dutta, "Learning Invariant Graph Representations Through Redundant Information",
   arXiv:2512.06154 (v1), https://arxiv.org/abs/2512.06154v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06154.RIGFramework
public import Papers.arxiv_2512_06154.RIGLosses

/-!
# RIG Separation, `Fin 3` Optimality, and Appendix C Witnesses

Concrete finite discrete separation, joint non-vacuity, and Appendix C counterexample witnesses for
Halder, Dissanayake, and Dutta (`arXiv:2512.06154v1`) under standard Lean axioms:

- **Section 1 (`exists_bool_rigObjective_lt_cigaV2Objective`)**:
  a `Bool × Bool × Bool` probability distribution $P$ on which spurious unique information
  strictly exceeds causal unique information, yielding
  $\mathcal{J}_{\mathrm{RIG}}(P) = 0 < \log 2 = \mathcal{J}_{\mathrm{CIGAv2}}(P)$ and violating
  `cigaV2DominanceConstraint P` (Section 3, lines 281–302).
- **Section 2 (`graphOfBoolPair` and `exists_fin3_optimality_witness`)**:
  two-switch graph builder on `SimpleGraph (Fin 3)` and a joint non-vacuity witness on
  `SimpleGraph (Fin 3)` and `Bool × Bool × Bool` over $H = \{h, h_{\mathrm{spu}}, h_\bot\}$ and
  $F = \{f_c, \mathrm{const}\ \mathrm{false}\}$ where $(h, f_c)$ simultaneously satisfies
  `IsInvariantGNNOptimal` (Eq. 5), `IsCigaV1Optimal 1` (Eq. 6), `IsCigaV2Optimal` (Eq. 7), and
  `IsRIGOptimal` (Eq. 10), while $h_{\mathrm{spu}}$ violates `IsEnvironmentInvariant` and
  `cigaV2FeasibleSet`, $h_\bot$ violates `cigaV2FeasibleSet`, and $h$ strictly outperforms both
  $h_{\mathrm{spu}}$ and $h_\bot$ under `rigObjectiveRV`.
- **Section 3 (`exists_bool_appendixC_diffLabel_negatives_counterexample` and
  `exists_bool_appendixC_mismatchedAnchor_counterexample`)**:
  concrete `Bool` counterexamples showing that either drawing InfoNCE negatives from different
  labels ($\mathcal{Y} \neq Y$) or using a mismatched denominator anchor ($\hat{G}_c \neq G^p$)
  violates the conditional mutual-information lower bound $\log(M + 1) + \mathbb{E}[\ell] \le
  I(G^p; G^n \mid Y)$.

## Main declarations

- **Section 1**: `exists_bool_rigObjective_lt_cigaV2Objective`.
- **Section 2**: `graphOfBoolPair`, `exists_fin3_optimality_witness`.
- **Section 3**: `expectedDiffLabelContrastiveLogRatio`,
  `expectedMismatchedAnchorContrastiveLogRatio`,
  `exists_bool_appendixC_diffLabel_negatives_counterexample`,
  `exists_bool_appendixC_mismatchedAnchor_counterexample`.

## Source correspondence

In `main.tex`:
- Section 3 (lines 281–302): `exists_bool_rigObjective_lt_cigaV2Objective`.
- Eq. (5)–(7) and Eq. (10) (`\label{eq:objective}`, lines 222–250, 295–302): `graphOfBoolPair`,
  `exists_fin3_optimality_witness`.
- Appendix C (`\label{app:objective}`, lines 592–599):
  `expectedDiffLabelContrastiveLogRatio`, `expectedMismatchedAnchorContrastiveLogRatio`,
  `exists_bool_appendixC_diffLabel_negatives_counterexample`,
  `exists_bool_appendixC_mismatchedAnchor_counterexample`.

## Formalization notes

In Appendix C (`\label{app:objective}`, `main.tex:592-599`), the displayed conditional InfoNCE
formula writes different-label negatives $\{\hat{G}_c^i\}_{i=1}^M \sim \mathcal{P}_h(G \mid
\mathcal{Y} \neq Y)$ (`main.tex:592`) and a mismatched denominator anchor $\Phi(f_{\hat{G}_c},
f_{\hat{G}_c^i})$ (`main.tex:596`) instead of $f_{\hat{G}_c^p}$. Both literal variants violate
$\log(M + 1) + \mathbb{E}[\ell] \le I(G^p; G^n \mid Y)$ on `Bool`
(`exists_bool_appendixC_diffLabel_negatives_counterexample`,
`exists_bool_appendixC_mismatchedAnchor_counterexample`), whereas within-class negatives
($\mathcal{Y} = Y$) and matched anchors satisfy `conditionalInfoNCE_le_condMutualInfoRVReal`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory SimpleGraph

namespace Papers.arxiv_2512_06154

/-! ### Section 1: Bool Separation Witness between RIG and CIGAv2 -/

section BoolSeparationWitness

/-- Concrete `Bool` witness where CIGAv2 strictly over-rewards spurious unique information and
violates the CIGAv2 dominance constraint:
$\mathcal{J}_{\mathrm{RIG}}(P) = 0 < \log 2 = \mathcal{J}_{\mathrm{CIGAv2}}(P)$
(Section 3, lines 281–302). -/
theorem exists_bool_rigObjective_lt_cigaV2Objective :
    ∃ (P : Measure (Bool × Bool × Bool)) (_ : IsProbabilityMeasure P),
      rigObjective P = 0 ∧ cigaV2Objective P = Real.log 2 ∧
        rigObjective P < cigaV2Objective P ∧ ¬ cigaV2DominanceConstraint P := by
  obtain ⟨P₀, hP₀, huniA₀, _, huniB₀, hred₀, _⟩ := exists_bool_pure_unique_witness
  have _ : IsProbabilityMeasure P₀ := hP₀
  have _ := measurable_swapAB.aemeasurable (μ := P₀)
  let P : Measure (Bool × Bool × Bool) := P₀.map swapAB
  have _ : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  have hswap : P.map swapAB = P₀ := by
    dsimp only [P]
    rw [Measure.map_map measurable_swapAB measurable_swapAB, swapAB_comp_swapAB, Measure.map_id]
  have huniB : brojaUniqueInfoSecond P = Real.log 2 := by
    rw [brojaUniqueInfoSecond_def, hswap, huniA₀]
  have huniA : brojaUniqueInfo P = 0 := by
    dsimp only [P]
    rw [← brojaUniqueInfoSecond_def P₀, huniB₀]
  have hred : brojaRedundantInfo P = 0 := by
    dsimp only [P]
    rw [brojaRedundantInfo_map_swapAB P₀ (mutualInfoRV_ne_top_of_fintype coordY coordA P₀)
      (mutualInfoRV_ne_top_of_fintype coordY coordB P₀), hred₀]
  have hrig : rigObjective P = 0 := by
    rw [rigObjective_eq_two_mul_redundant_add_unique, huniA, hred]; ring
  have hciga : cigaV2Objective P = Real.log 2 := by
    rw [cigaV2Objective_eq_rigObjective_add_unique, hrig, huniB, zero_add]
  have hlt : rigObjective P < cigaV2Objective P := by
    rw [hrig, hciga]; exact Real.log_pos one_lt_two
  have hnotDom : ¬ cigaV2DominanceConstraint P := by
    rw [not_cigaV2DominanceConstraint_iff_unique_lt, huniA, huniB]
    exact Real.log_pos one_lt_two
  exact ⟨P, inferInstance, hrig, hciga, hlt, hnotDom⟩

end BoolSeparationWitness

/-! ### Section 2: `Fin 3` Two-Switch Graphs and Joint Optimality Witness -/

section Fin3OptimalityWitness

/-- Two-switch subgraph builder on `Fin 3`: edge `{0, 1}` is present iff `b₁ = true`
(`causalEdgeFin3`) and edge `{1, 2}` is present iff `b₂ = true` (`spuriousEdgeFin3`). -/
def graphOfBoolPair (b₁ b₂ : Bool) : SimpleGraph (Fin 3) where
  Adj u v :=
    (b₁ = true ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))) ∨
    (b₂ = true ∧ ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hb, h01 | h10⟩ | ⟨hb, h12 | h21⟩
    · exact Or.inl ⟨hb, Or.inr ⟨h01.2, h01.1⟩⟩
    · exact Or.inl ⟨hb, Or.inl ⟨h10.2, h10.1⟩⟩
    · exact Or.inr ⟨hb, Or.inr ⟨h12.2, h12.1⟩⟩
    · exact Or.inr ⟨hb, Or.inl ⟨h21.2, h21.1⟩⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> omega⟩

/-- Adjacency characterization for `graphOfBoolPair`. -/
@[simp, grind =] lemma graphOfBoolPair_adj (b₁ b₂ : Bool) (u v : Fin 3) :
    (graphOfBoolPair b₁ b₂).Adj u v ↔
      (b₁ = true ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))) ∨
      (b₂ = true ∧ ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1))) := by rfl

/-- Decidable adjacency for `graphOfBoolPair`. -/
instance instDecidableRelGraphOfBoolPairAdj (b₁ b₂ : Bool) :
    DecidableRel (graphOfBoolPair b₁ b₂).Adj :=
  fun u v ↦ decidable_of_iff
    ((b₁ = true ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))) ∨
      (b₂ = true ∧ ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1))))
    (graphOfBoolPair_adj b₁ b₂ u v).symm

/-- Edge `{0, 1}` is present in `graphOfBoolPair b₁ b₂` iff `b₁ = true`. -/
theorem graphOfBoolPair_adj_01 (b₁ b₂ : Bool) :
    (graphOfBoolPair b₁ b₂).Adj 0 1 ↔ b₁ = true := by
  simp [graphOfBoolPair_adj]

/-- Edge `{1, 2}` is present in `graphOfBoolPair b₁ b₂` iff `b₂ = true`. -/
theorem graphOfBoolPair_adj_12 (b₁ b₂ : Bool) :
    (graphOfBoolPair b₁ b₂).Adj 1 2 ↔ b₂ = true := by
  simp [graphOfBoolPair_adj]

/-- Injectivity of `graphOfBoolPair` in its two Boolean edge switches. -/
theorem graphOfBoolPair_inj {b₁ b₂ c₁ c₂ : Bool}
    (h : graphOfBoolPair b₁ b₂ = graphOfBoolPair c₁ c₂) : b₁ = c₁ ∧ b₂ = c₂ := by
  have h01 : (graphOfBoolPair b₁ b₂).Adj 0 1 ↔ (graphOfBoolPair c₁ c₂).Adj 0 1 := by rw [h]
  have h12 : (graphOfBoolPair b₁ b₂).Adj 1 2 ↔ (graphOfBoolPair c₁ c₂).Adj 1 2 := by rw [h]
  rw [graphOfBoolPair_adj_01, graphOfBoolPair_adj_01] at h01
  rw [graphOfBoolPair_adj_12, graphOfBoolPair_adj_12] at h12
  exact ⟨Bool.eq_iff_iff.2 h01, Bool.eq_iff_iff.2 h12⟩

/-- Intersecting `graphOfBoolPair b₁ b₂` with `causalEdgeFin3` extracts the causal switch `b₁`. -/
theorem graphOfBoolPair_inf_causalEdgeFin3 (b₁ b₂ : Bool) :
    graphOfBoolPair b₁ b₂ ⊓ causalEdgeFin3 = if b₁ then causalEdgeFin3 else ⊥ := by
  ext u v
  cases b₁
  · simp only [Bool.false_eq_true, false_and, false_or, ↓reduceIte, SimpleGraph.bot_adj,
      iff_false, SimpleGraph.inf_adj, graphOfBoolPair_adj, causalEdgeFin3_adj]
    rintro ⟨⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ <;> omega
  · simp only [↓reduceIte, SimpleGraph.inf_adj, graphOfBoolPair_adj, causalEdgeFin3_adj, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Or.inl h, h⟩⟩

/-- Removing `graphOfBoolPair b₁ b₂ ⊓ causalEdgeFin3` leaves only the spurious edge `b₂`. -/
theorem graphOfBoolPair_sdiff_causalEdgeFin3 (b₁ b₂ : Bool) :
    graphOfBoolPair b₁ b₂ \ (graphOfBoolPair b₁ b₂ ⊓ causalEdgeFin3) =
      graphOfBoolPair false b₂ := by
  rw [graphOfBoolPair_inf_causalEdgeFin3]
  ext u v
  cases b₁
  · simp [graphOfBoolPair_adj]
  · simp only [↓reduceIte, SimpleGraph.sdiff_adj, graphOfBoolPair_adj, causalEdgeFin3_adj,
      Bool.false_eq_true, false_and, false_or, true_and]
    constructor
    · rintro ⟨h1 | h2, hn⟩
      · exact absurd h1 hn
      · exact h2
    · rintro ⟨hb2, h12⟩
      refine ⟨Or.inr ⟨hb2, h12⟩, ?_⟩
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rcases h12 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega

/-- Intersecting `graphOfBoolPair b₁ b₂` with `spuriousEdgeFin3` extracts the spurious switch
`b₂`. -/
theorem graphOfBoolPair_inf_spuriousEdgeFin3 (b₁ b₂ : Bool) :
    graphOfBoolPair b₁ b₂ ⊓ spuriousEdgeFin3 = if b₂ then spuriousEdgeFin3 else ⊥ := by
  ext u v
  cases b₂
  · simp only [Bool.false_eq_true, false_and, or_false, ↓reduceIte, SimpleGraph.bot_adj,
      iff_false, SimpleGraph.inf_adj, graphOfBoolPair_adj, spuriousEdgeFin3_adj]
    rintro ⟨⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ <;> omega
  · simp only [↓reduceIte, SimpleGraph.inf_adj, graphOfBoolPair_adj, spuriousEdgeFin3_adj,
      true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Or.inr h, h⟩⟩

/-- Removing `graphOfBoolPair b₁ b₂ ⊓ spuriousEdgeFin3` leaves only the causal edge `b₁`. -/
theorem graphOfBoolPair_sdiff_spuriousEdgeFin3 (b₁ b₂ : Bool) :
    graphOfBoolPair b₁ b₂ \ (graphOfBoolPair b₁ b₂ ⊓ spuriousEdgeFin3) =
      graphOfBoolPair b₁ false := by
  rw [graphOfBoolPair_inf_spuriousEdgeFin3]
  ext u v
  cases b₂
  · simp [graphOfBoolPair_adj]
  · simp only [↓reduceIte, SimpleGraph.sdiff_adj, graphOfBoolPair_adj, spuriousEdgeFin3_adj,
      Bool.false_eq_true, false_and, or_false, true_and]
    constructor
    · rintro ⟨h1 | h2, hn⟩
      · exact h1
      · exact absurd h2 hn
    · rintro ⟨hb1, h01⟩
      refine ⟨Or.inl ⟨hb1, h01⟩, ?_⟩
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rcases h01 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega

private def prodUniformBool3 : Measure (Bool × Bool × Bool) :=
  uniformBoolMeasure.prod (uniformBoolMeasure.prod uniformBoolMeasure)

private instance isProbabilityMeasure_prodUniformBool3 :
    IsProbabilityMeasure prodUniformBool3 := by
  dsimp only [prodUniformBool3]; infer_instance

private lemma prodUniformBool3_singleton (ω : Bool × Bool × Bool) :
    prodUniformBool3 {ω} = (8 : ℝ≥0∞)⁻¹ := by
  rcases ω with ⟨b₁, b₂, b₃⟩
  have hs : ({(b₁, b₂, b₃)} : Set (Bool × Bool × Bool)) = {b₁} ×ˢ ({b₂} ×ˢ {b₃}) := by
    ext ⟨x₁, x₂, x₃⟩; simp [Prod.ext_iff]
  dsimp only [prodUniformBool3]
  rw [hs, Measure.prod_prod, Measure.prod_prod, uniformBoolMeasure_singleton,
    uniformBoolMeasure_singleton, uniformBoolMeasure_singleton,
    ← ENNReal.mul_inv (by simp) (by simp), ← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

private lemma prodUniformBool3_set (S : Set (Bool × Bool × Bool)) :
    prodUniformBool3 S = ∑ ω : Bool × Bool × Bool, S.indicator (fun _ ↦ (8 : ℝ≥0∞)⁻¹) ω := by
  rw [measure_eq_sum_singleton]
  exact Finset.sum_congr rfl fun ω _ ↦ by
    by_cases hω : ω ∈ S <;> simp [hω, prodUniformBool3_singleton]

private lemma prodUniformBool3_setOf_toReal (p : Bool × Bool × Bool → Prop) [DecidablePred p] :
    (prodUniformBool3 {ω | p ω}).toReal =
      ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, if p (b₁, b₂, b₃) then (8 : ℝ)⁻¹ else 0 := by
  rw [prodUniformBool3_set,
    ENNReal.toReal_sum fun _ _ ↦ by rw [Set.indicator_apply]; split_ifs <;> simp]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦
    Finset.sum_congr rfl fun b₃ _ ↦ ?_
  by_cases h : p (b₁, b₂, b₃) <;> simp [h]

private lemma prodUniformBool3_fst_eq (b : Bool) :
    prodUniformBool3 {ω : Bool × Bool × Bool | ω.1 = b} = (2 : ℝ≥0∞)⁻¹ := by
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by simp)).1 ?_
  rw [prodUniformBool3_setOf_toReal]
  cases b <;> simp <;> norm_num

private lemma prodUniformBool3_snd1_eq (b : Bool) :
    prodUniformBool3 {ω : Bool × Bool × Bool | ω.2.1 = b} = (2 : ℝ≥0∞)⁻¹ := by
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by simp)).1 ?_
  rw [prodUniformBool3_setOf_toReal]
  cases b <;> simp <;> norm_num

private lemma prodUniformBool3_fst_snd1_eq (b₁ b₂ : Bool) :
    prodUniformBool3 {ω : Bool × Bool × Bool | ω.1 = b₁ ∧ ω.2.1 = b₂} = (4 : ℝ≥0∞)⁻¹ := by
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by simp)).1 ?_
  rw [prodUniformBool3_setOf_toReal]
  cases b₁ <;> cases b₂ <;> simp <;> norm_num

private lemma prodUniformBool3_eq_cond_eq :
    prodUniformBool3 {ω : Bool × Bool × Bool | ω.2.1 = ω.1} = (2 : ℝ≥0∞)⁻¹ := by
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by simp)).1 ?_
  rw [prodUniformBool3_setOf_toReal]
  simp; norm_num

private lemma prodUniformBool3_eq_cond_ne :
    prodUniformBool3 {ω : Bool × Bool × Bool | ω.2.1 ≠ ω.1} = (2 : ℝ≥0∞)⁻¹ := by
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by simp)).1 ?_
  rw [prodUniformBool3_setOf_toReal]
  simp; norm_num

private lemma prodUniformBool3_map_fst_snd1 :
    prodUniformBool3.map (fun ω ↦ (ω.1, ω.2.1)) =
      uniformBoolMeasure.prod uniformBoolMeasure := by
  change prodUniformBool3.map (Prod.map id Prod.fst) = _
  dsimp only [prodUniformBool3]
  rw [← Measure.map_prod_map uniformBoolMeasure (uniformBoolMeasure.prod uniformBoolMeasure)
    measurable_id measurable_fst, Measure.map_id, Measure.map_fst_prod, measure_univ, one_smul]

private lemma prodUniformBool3_map_fst_snd2 :
    prodUniformBool3.map (fun ω ↦ (ω.1, ω.2.2)) =
      uniformBoolMeasure.prod uniformBoolMeasure := by
  change prodUniformBool3.map (Prod.map id Prod.snd) = _
  dsimp only [prodUniformBool3]
  rw [← Measure.map_prod_map uniformBoolMeasure (uniformBoolMeasure.prod uniformBoolMeasure)
    measurable_id measurable_snd, Measure.map_id, Measure.map_snd_prod, measure_univ, one_smul]

private lemma prodUniformBool3_indep_fst_snd1 :
    (fun ω : Bool × Bool × Bool ↦ ω.1) ⟂ᵢ[prodUniformBool3] (fun ω ↦ ω.2.1) := by
  have hfst : AEMeasurable (fun ω : Bool × Bool × Bool ↦ ω.1) prodUniformBool3 :=
    measurable_fst.aemeasurable
  have hsnd1 : AEMeasurable (fun ω : Bool × Bool × Bool ↦ ω.2.1) prodUniformBool3 :=
    (measurable_fst.comp measurable_snd).aemeasurable
  rw [indepFun_iff_map_prod_eq_prod_map_map hfst hsnd1, prodUniformBool3_map_fst_snd1]
  have hf : prodUniformBool3.map (fun ω : Bool × Bool × Bool ↦ ω.1) = uniformBoolMeasure := by
    dsimp only [prodUniformBool3]; rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hs : prodUniformBool3.map (fun ω : Bool × Bool × Bool ↦ ω.2.1) = uniformBoolMeasure := by
    change prodUniformBool3.map (Prod.fst ∘ Prod.snd) = _
    dsimp only [prodUniformBool3]
    rw [← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod, measure_univ,
      one_smul, Measure.map_fst_prod, measure_univ, one_smul]
  rw [hf, hs]

private lemma prodUniformBool3_indep_snd1_snd2_fst :
    (fun ω : Bool × Bool × Bool ↦ ω.2.1) ⟂ᵢ[prodUniformBool3] (fun ω ↦ (ω.2.2, ω.1)) := by
  have hsnd1 : AEMeasurable (fun ω : Bool × Bool × Bool ↦ ω.2.1) prodUniformBool3 :=
    (measurable_fst.comp measurable_snd).aemeasurable
  have hsnd2fst : AEMeasurable (fun ω : Bool × Bool × Bool ↦ (ω.2.2, ω.1)) prodUniformBool3 :=
    ((measurable_snd.comp measurable_snd).prodMk measurable_fst).aemeasurable
  rw [indepFun_iff_map_prod_eq_prod_map_map hsnd1 hsnd2fst]
  refine measure_ext_of_singleton fun ⟨b₂, b₃, b₁⟩ ↦ ?_
  have hL : (fun ω : Bool × Bool × Bool ↦ (ω.2.1, (ω.2.2, ω.1))) ⁻¹' {(b₂, (b₃, b₁))} =
      {(b₁, b₂, b₃)} := by
    ext ⟨x₁, x₂, x₃⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff]
    tauto
  have hR1 : (fun ω : Bool × Bool × Bool ↦ ω.2.1) ⁻¹' {b₂} = {ω | ω.2.1 = b₂} := rfl
  have hR2 : (fun ω : Bool × Bool × Bool ↦ (ω.2.2, ω.1)) ⁻¹' {(b₃, b₁)} =
      {ω | ω.2.2 = b₃ ∧ ω.1 = b₁} := by
    ext ⟨x₁, x₂, x₃⟩; simp [Prod.ext_iff]
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), hL]
  conv_rhs => rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton b₂),
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton (b₃, b₁)),
    hR1, hR2, prodUniformBool3_singleton, prodUniformBool3_snd1_eq]
  have h2 : prodUniformBool3 {ω : Bool × Bool × Bool | ω.2.2 = b₃ ∧ ω.1 = b₁} =
      (4 : ℝ≥0∞)⁻¹ := by
    refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by simp)).1 ?_
    rw [prodUniformBool3_setOf_toReal]
    cases b₁ <;> cases b₃ <;> simp <;> norm_num
  rw [h2, ← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

private lemma condMutualInfoRV_comp_right_eq_zero {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ]
    {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) {f : γ → α} (hf : Measurable f) :
    condMutualInfoRV (f ∘ Z) Y Z P = 0 := by
  have hle : condMutualInfoRV (fun ω ↦ (f ∘ Prod.snd) ((), Z ω)) Y Z P ≤
      condMutualInfoRV (fun _ : Ω ↦ ()) Y Z P :=
    condMutualInfoRV_comp_left_le measurable_const.aemeasurable hY hZ (hf.comp measurable_snd)
  have h0 : condMutualInfoRV (fun _ : Ω ↦ ()) Y Z P = 0 :=
    condMutualInfoRV_eq_zero_of_indepFun measurable_const.aemeasurable hY hZ
      (indepFun_const_left _ _)
  exact le_antisymm (hle.trans_eq h0) bot_le

private lemma rigObjectiveRV_eq_zero_of_mutualInfoRV_eq_zero {Ω Y GC GS : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace GC] [StandardBorelSpace GC] [Nonempty GC]
    [MeasurableSpace GS] [StandardBorelSpace GS] [Nonempty GS]
    {y : Ω → Y} {gC : Ω → GC} {gS : Ω → GS} {P : Measure Ω} [IsProbabilityMeasure P]
    (hy : AEMeasurable y P) (hgC : AEMeasurable gC P) (hgS : AEMeasurable gS P)
    (h0 : mutualInfoRV y gC P = 0) : rigObjectiveRV y gC gS P = 0 := by
  have _ : IsProbabilityMeasure (jointLaw y gC gS P) := by
    have _ := hy.prodMk (hgC.prodMk hgS); rw [jointLaw_def]; infer_instance
  have hmiA : mutualInfoRV coordY coordA (jointLaw y gC gS P) = 0 := by
    rw [mutualInfoRV_def, jointLaw_def,
      AEMeasurable.map_map_of_aemeasurable (measurable_coordY.prodMk measurable_coordA).aemeasurable
        (hy.prodMk (hgC.prodMk hgS)),
      ← mutualInfoRV_def]
    exact h0
  have hsum := toReal_mutualInfoRV_coordY_coordA_eq (jointLaw y gC gS P)
  have huni := brojaUniqueInfo_nonneg (jointLaw y gC gS P)
  have hred := brojaRedundantInfo_nonneg (jointLaw y gC gS P) (by rw [hmiA]; simp)
  rw [hmiA, ENNReal.toReal_zero] at hsum
  rw [rigObjectiveRV_def, rigObjective_def, hmiA, ENNReal.toReal_zero]
  linarith

/-- Joint non-vacuity witness on `SimpleGraph (Fin 3)` and `Bool × Bool × Bool`: with
uniform independent bits `(ω.1, ω.2.1, ω.2.2)`, label `y ω = ω.1`, environment `env ω = ω.2.1`,
pairwise distinct graph processes `g, g', gPos, gNeg`, assistant classifier
`A G = decide (G.Adj 1 2)`, causal selector `h G = G ⊓ causalEdgeFin3`, spurious selector
`hSpu G = G ⊓ spuriousEdgeFin3`, degenerate zero selector `hBot _ = ⊥`, and classifier
`fC G = decide (G.Adj 0 1)`, `(h, fC)` simultaneously satisfies `SameConditionalLawGiven`,
`IsGalaSampled`, `IsEnvironmentInvariant`, `IsInvariantGNNOptimal`, `IsCigaV1Optimal 1`,
`IsCigaV2Optimal`, and `IsRIGOptimal` over `H = {h, hSpu, hBot}` and `F = {fC, fun _ ↦ false}`
with `0 < (mutualInfoRV (fC ∘ h ∘ g) y P).toReal` and strict `rigObjectiveRV` separation over
both `hSpu` and `hBot`, whereas `hSpu` fails `IsEnvironmentInvariant` and both `hSpu` and `hBot`
fail `cigaV2FeasibleSet`. -/
theorem exists_fin3_optimality_witness :
    ∃ (_mG : MeasurableSpace (SimpleGraph (Fin 3)))
      (_ : StandardBorelSpace (SimpleGraph (Fin 3)))
      (P : Measure (Bool × Bool × Bool)) (_ : IsProbabilityMeasure P)
      (g g' gPos gNeg : Bool × Bool × Bool → SimpleGraph (Fin 3))
      (y env : Bool × Bool × Bool → Bool) (A : SimpleGraph (Fin 3) → Bool)
      (H : Set (SimpleGraph (Fin 3) → SimpleGraph (Fin 3)))
      (F : Set (SimpleGraph (Fin 3) → Bool))
      (h hSpu hBot : SimpleGraph (Fin 3) → SimpleGraph (Fin 3))
      (fC : SimpleGraph (Fin 3) → Bool),
      g ≠ g' ∧ g ≠ gPos ∧ g ≠ gNeg ∧ g' ≠ gPos ∧ g' ≠ gNeg ∧ gPos ≠ gNeg ∧
      h ≠ hSpu ∧ h ≠ hBot ∧ hSpu ≠ hBot ∧
      SameConditionalLawGiven g' g y P ∧
      IsGalaSampled A g gPos gNeg y P ∧
      IsEnvironmentInvariant (h ∘ g) env P ∧
      ¬ IsEnvironmentInvariant (hSpu ∘ g) env P ∧
      IsInvariantGNNOptimal g y env P H F h fC ∧
      IsCigaV1Optimal 1 g g' y P H F h fC ∧
      IsCigaV2Optimal g g' y P H F h fC ∧
      IsRIGOptimal A g gPos gNeg y P H F h fC ∧
      hSpu ∈ H ∧ hBot ∈ H ∧
      hSpu ∉ cigaV2FeasibleSet g g' y P H ∧
      hBot ∉ cigaV2FeasibleSet g g' y P H ∧
      0 < (mutualInfoRV (fC ∘ h ∘ g) y P).toReal ∧
      rigObjectiveRV y (hSpu ∘ g) (fun ω ↦ g ω \ hSpu (g ω)) P <
        rigObjectiveRV y (h ∘ g) (fun ω ↦ g ω \ h (g ω)) P ∧
      rigObjectiveRV y (hBot ∘ g) (fun ω ↦ g ω \ hBot (g ω)) P <
        rigObjectiveRV y (h ∘ g) (fun ω ↦ g ω \ h (g ω)) P := by
  classical
  let mG : MeasurableSpace (SimpleGraph (Fin 3)) := ⊤
  have _ : DiscreteMeasurableSpace (SimpleGraph (Fin 3)) := ⟨fun _ ↦ trivial⟩
  let sbG : StandardBorelSpace (SimpleGraph (Fin 3)) := inferInstance
  let P : Measure (Bool × Bool × Bool) := prodUniformBool3
  let g : Bool × Bool × Bool → SimpleGraph (Fin 3) := fun ω ↦ graphOfBoolPair ω.1 ω.2.1
  let g' : Bool × Bool × Bool → SimpleGraph (Fin 3) := fun ω ↦ graphOfBoolPair ω.1 ω.2.2
  let gPos : Bool × Bool × Bool → SimpleGraph (Fin 3) := fun ω ↦ graphOfBoolPair ω.1 ω.1
  let gNeg : Bool × Bool × Bool → SimpleGraph (Fin 3) := fun ω ↦ graphOfBoolPair ω.1 (!ω.1)
  let y : Bool × Bool × Bool → Bool := Prod.fst
  let env : Bool × Bool × Bool → Bool := fun ω ↦ ω.2.1
  let A : SimpleGraph (Fin 3) → Bool := fun G ↦ decide (G.Adj 1 2)
  let h : SimpleGraph (Fin 3) → SimpleGraph (Fin 3) := fun G ↦ G ⊓ causalEdgeFin3
  let hSpu : SimpleGraph (Fin 3) → SimpleGraph (Fin 3) := fun G ↦ G ⊓ spuriousEdgeFin3
  let hBot : SimpleGraph (Fin 3) → SimpleGraph (Fin 3) := fun _ ↦ ⊥
  let H : Set (SimpleGraph (Fin 3) → SimpleGraph (Fin 3)) := {h, hSpu, hBot}
  let fC : SimpleGraph (Fin 3) → Bool := fun G ↦ decide (G.Adj 0 1)
  let fFalse : SimpleGraph (Fin 3) → Bool := fun _ ↦ false
  let F : Set (SimpleGraph (Fin 3) → Bool) := {fC, fFalse}
  have hf_meas : ∀ f : SimpleGraph (Fin 3) → SimpleGraph (Fin 3), Measurable f :=
    fun _ ↦ Measurable.of_discrete
  have hfB_meas : ∀ f : SimpleGraph (Fin 3) → Bool, Measurable f :=
    fun _ ↦ Measurable.of_discrete
  have hy_meas : AEMeasurable y P := measurable_fst.aemeasurable
  have hg_meas : AEMeasurable g P := Measurable.of_discrete.aemeasurable
  have hg'_meas : AEMeasurable g' P := Measurable.of_discrete.aemeasurable
  have hgPos_meas : AEMeasurable gPos P := Measurable.of_discrete.aemeasurable
  have hgNeg_meas : AEMeasurable gNeg P := Measurable.of_discrete.aemeasurable
  have hbot_meas : AEMeasurable (hBot ∘ g) P := measurable_const.aemeasurable
  have hhg_meas : AEMeasurable (h ∘ g) P := Measurable.of_discrete.aemeasurable
  have hhspu_meas : AEMeasurable (hSpu ∘ g) P := Measurable.of_discrete.aemeasurable
  have hs_meas : AEMeasurable (fun ω ↦ g ω \ h (g ω)) P := Measurable.of_discrete.aemeasurable
  have hsSpu_meas : AEMeasurable (fun ω ↦ g ω \ hSpu (g ω)) P :=
    Measurable.of_discrete.aemeasurable
  have hsBot_meas : AEMeasurable (fun ω ↦ g ω \ hBot (g ω)) P :=
    Measurable.of_discrete.aemeasurable
  have hne_gg' : g ≠ g' := fun heq ↦
    Bool.noConfusion (graphOfBoolPair_inj (congrFun heq (false, true, false))).2
  have hne_ggPos : g ≠ gPos := fun heq ↦
    Bool.noConfusion (graphOfBoolPair_inj (congrFun heq (false, true, false))).2
  have hne_ggNeg : g ≠ gNeg := fun heq ↦
    Bool.noConfusion (graphOfBoolPair_inj (congrFun heq (false, false, false))).2
  have hne_g'gPos : g' ≠ gPos := fun heq ↦
    Bool.noConfusion (graphOfBoolPair_inj (congrFun heq (false, false, true))).2
  have hne_g'gNeg : g' ≠ gNeg := fun heq ↦
    Bool.noConfusion (graphOfBoolPair_inj (congrFun heq (false, false, false))).2
  have hne_gPosgNeg : gPos ≠ gNeg := fun heq ↦
    Bool.noConfusion (graphOfBoolPair_inj (congrFun heq (false, false, false))).2
  have hne_hhSpu : h ≠ hSpu := fun heq ↦ by
    have hadj : (h pathGraphFin3).Adj 0 1 := by simp [h]
    have hadj' : (hSpu pathGraphFin3).Adj 0 1 := heq ▸ hadj
    simp [hSpu] at hadj'
  have hne_hhBot : h ≠ hBot := fun heq ↦ by
    have hadj : (h pathGraphFin3).Adj 0 1 := by simp [h]
    have hadj' : (hBot pathGraphFin3).Adj 0 1 := heq ▸ hadj
    exact hadj'
  have hne_hSpuhBot : hSpu ≠ hBot := fun heq ↦ by
    have hadj : (hSpu pathGraphFin3).Adj 1 2 := by simp [hSpu]
    have hadj' : (hBot pathGraphFin3).Adj 1 2 := heq ▸ hadj
    exact hadj'
  have hsame : SameConditionalLawGiven g' g y P := by
    rw [sameConditionalLawGiven_iff]
    let φ : Bool × Bool → SimpleGraph (Fin 3) × Bool := fun p ↦ (graphOfBoolPair p.1 p.2, p.1)
    have h1 : P.map (fun ω ↦ (g' ω, y ω)) = (P.map (fun ω ↦ (ω.1, ω.2.2))).map φ := by
      rw [Measure.map_map Measurable.of_discrete (measurable_fst.prodMk measurable_snd.snd)]; rfl
    have h2 : P.map (fun ω ↦ (g ω, y ω)) = (P.map (fun ω ↦ (ω.1, ω.2.1))).map φ := by
      rw [Measure.map_map Measurable.of_discrete (measurable_fst.prodMk measurable_snd.fst)]; rfl
    rw [h1, h2, prodUniformBool3_map_fst_snd2, prodUniformBool3_map_fst_snd1]
  have hAg : ∀ ω, A (g ω) = ω.2.1 := fun ω ↦ by
    dsimp only [A, g]; cases ω.2.1 <;> simp [graphOfBoolPair_adj]
  have hpos_set : galaPositiveSet A g y = {ω : Bool × Bool × Bool | ω.2.1 = ω.1} := by
    ext ω; simp [galaPositiveSet_def, hAg, y]
  have hneg_set : galaNegativeSet A g y = {ω : Bool × Bool × Bool | ω.2.1 ≠ ω.1} := by
    ext ω; simp [galaNegativeSet_def, hAg, y]
  have hP_pos : P (galaPositiveSet A g y) = (2 : ℝ≥0∞)⁻¹ := by
    rw [hpos_set]; exact prodUniformBool3_eq_cond_eq
  have hP_neg : P (galaNegativeSet A g y) = (2 : ℝ≥0∞)⁻¹ := by
    rw [hneg_set]; exact prodUniformBool3_eq_cond_ne
  have hgala : IsGalaSampled A g gPos gNeg y P := by
    rw [isGalaSampled_iff]
    refine ⟨hfB_meas A, ?_, ?_, ?_, ?_⟩
    · rw [hP_pos]; simp
    · rw [hP_neg]; simp
    · refine measure_ext_of_singleton fun ⟨G, b⟩ ↦ ?_
      rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
        Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
        ProbabilityTheory.cond_apply MeasurableSet.of_discrete, hP_pos]
      by_cases hG : G = graphOfBoolPair b b
      · subst hG
        have hS1 : (fun ω ↦ (gPos ω, y ω)) ⁻¹' {(graphOfBoolPair b b, b)} =
            {ω : Bool × Bool × Bool | ω.1 = b} := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff, Set.mem_ofPred_eq]
          exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨by simp [gPos, hy], hy⟩⟩
        have hS2 : galaPositiveSet A g y ∩
            ((fun ω ↦ (g ω, y ω)) ⁻¹' {(graphOfBoolPair b b, b)}) =
            {ω : Bool × Bool × Bool | ω.1 = b ∧ ω.2.1 = b} := by
          ext ω; rw [hpos_set]
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
            Prod.ext_iff]
          constructor
          · rintro ⟨h21, _, h1⟩; exact ⟨h1, h1 ▸ h21⟩
          · rintro ⟨h1, h21⟩; exact ⟨h21.trans h1.symm, by simp [g, h1, h21], h1⟩
        rw [hS1, hS2, prodUniformBool3_fst_eq, prodUniformBool3_fst_snd1_eq]
        refine (ENNReal.toReal_eq_toReal_iff' (by simp)
          (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by simp)) (by simp))).1 ?_
        simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
        norm_num
      · have hS1 : (fun ω ↦ (gPos ω, y ω)) ⁻¹' {(G, b)} = ∅ := by
          ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨hgP, rfl⟩; exact hG hgP.symm
        have hS2 : galaPositiveSet A g y ∩ ((fun ω ↦ (g ω, y ω)) ⁻¹' {(G, b)}) = ∅ := by
          ext ω; rw [hpos_set]
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
            Prod.ext_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨h21, hgω, rfl⟩; exact hG (by simpa [g, h21] using hgω.symm)
        rw [hS1, hS2, measure_empty, mul_zero]
    · refine measure_ext_of_singleton fun ⟨G, b⟩ ↦ ?_
      rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
        Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
        ProbabilityTheory.cond_apply MeasurableSet.of_discrete, hP_neg]
      by_cases hG : G = graphOfBoolPair b (!b)
      · subst hG
        have hS1 : (fun ω ↦ (gNeg ω, y ω)) ⁻¹' {(graphOfBoolPair b (!b), b)} =
            {ω : Bool × Bool × Bool | ω.1 = b} := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff, Set.mem_ofPred_eq]
          exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨by simp [gNeg, hy], hy⟩⟩
        have hS2 : galaNegativeSet A g y ∩
            ((fun ω ↦ (g ω, y ω)) ⁻¹' {(graphOfBoolPair b (!b), b)}) =
            {ω : Bool × Bool × Bool | ω.1 = b ∧ ω.2.1 = !b} := by
          ext ω; rw [hneg_set]
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
            Prod.ext_iff]
          constructor
          · rintro ⟨h21, hgω, h1⟩
            dsimp only [g, y] at hgω h1
            obtain ⟨_, hb2⟩ := graphOfBoolPair_inj hgω
            exact ⟨h1, hb2⟩
          · rintro ⟨h1, h21⟩
            refine ⟨?_, by simp [g, h1, h21], h1⟩
            cases b <;> simp [h1, h21]
        rw [hS1, hS2, prodUniformBool3_fst_eq, prodUniformBool3_fst_snd1_eq]
        refine (ENNReal.toReal_eq_toReal_iff' (by simp)
          (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by simp)) (by simp))).1 ?_
        simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
        norm_num
      · have hS1 : (fun ω ↦ (gNeg ω, y ω)) ⁻¹' {(G, b)} = ∅ := by
          ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨hgN, rfl⟩; exact hG hgN.symm
        have hS2 : galaNegativeSet A g y ∩ ((fun ω ↦ (g ω, y ω)) ⁻¹' {(G, b)}) = ∅ := by
          ext ω; rw [hneg_set]
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
            Prod.ext_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨h21, hgω, rfl⟩
          have h21' : ω.2.1 = !ω.1 := by cases h1 : ω.1 <;> cases h2 : ω.2.1 <;> simp_all
          exact hG (by simpa [g, h21'] using hgω.symm)
        rw [hS1, hS2, measure_empty, mul_zero]
  have hcomp_hg : h ∘ g = (fun b : Bool ↦ if b then causalEdgeFin3 else ⊥) ∘ y := by
    funext ω; exact graphOfBoolPair_inf_causalEdgeFin3 ω.1 ω.2.1
  have hcomp_hspu : hSpu ∘ g = (fun b : Bool ↦ if b then spuriousEdgeFin3 else ⊥) ∘ env := by
    funext ω; exact graphOfBoolPair_inf_spuriousEdgeFin3 ω.1 ω.2.1
  have hinv : IsEnvironmentInvariant (h ∘ g) env P := by
    rw [isEnvironmentInvariant_iff, hcomp_hg]
    exact prodUniformBool3_indep_fst_snd1.comp Measurable.of_discrete measurable_id
  have hnotInvSpu : ¬ IsEnvironmentInvariant (hSpu ∘ g) env P := by
    have henv_meas : AEMeasurable env P := (measurable_fst.comp measurable_snd).aemeasurable
    rw [isEnvironmentInvariant_iff, indepFun_iff_map_prod_eq_prod_map_map hhspu_meas henv_meas]
    intro hprod
    have hval := congrArg (fun m : Measure (SimpleGraph (Fin 3) × Bool) ↦
      m {(spuriousEdgeFin3, false)}) hprod
    have hspu_ne : spuriousEdgeFin3 ≠ ⊥ := by
      intro hbot; have hadj : spuriousEdgeFin3.Adj 1 2 := by simp
      rw [hbot] at hadj; exact hadj
    have hL : (P.map fun ω ↦ ((hSpu ∘ g) ω, env ω)) {(spuriousEdgeFin3, false)} = 0 := by
      rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
      have hem : (fun ω ↦ ((hSpu ∘ g) ω, env ω)) ⁻¹' {(spuriousEdgeFin3, false)} = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2⟩
        have h1' := h1
        rw [hcomp_hspu, Function.comp_apply, h2] at h1'
        exact hspu_ne.symm h1'
      rw [hem, measure_empty]
    have hR1 : (P.map (hSpu ∘ g)) {spuriousEdgeFin3} = (2 : ℝ≥0∞)⁻¹ := by
      rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
      have hpre : (hSpu ∘ g) ⁻¹' {spuriousEdgeFin3} = {ω : Bool × Bool × Bool | ω.2.1 = true} := by
        ext ω
        rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, hcomp_hspu,
          Function.comp_apply]
        cases h21 : ω.2.1 <;> simp [env, h21, hspu_ne.symm]
      rw [hpre]; exact prodUniformBool3_snd1_eq true
    have hR2 : (P.map env) {false} = (2 : ℝ≥0∞)⁻¹ := by
      rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
      exact prodUniformBool3_snd1_eq false
    rw [hL, ← Set.singleton_prod_singleton, Measure.prod_prod, hR1, hR2] at hval
    have hvalR := congrArg ENNReal.toReal hval
    simp only [ENNReal.toReal_zero, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat] at hvalR
    norm_num at hvalR
  have hfC_comp : fC ∘ h ∘ g = y := by
    funext ω
    rw [Function.comp_apply, Function.comp_apply, show h (g ω) = (h ∘ g) ω from rfl, hcomp_hg]
    cases h1 : ω.1 <;> simp [y, fC, h1]
  have hy_diag : mutualInfoRV y y P = mutualInfo diagonalBoolMeasure := by
    have hy_map : P.map y = uniformBoolMeasure := by
      dsimp only [P, prodUniformBool3, y]; rw [Measure.map_fst_prod, measure_univ, one_smul]
    have hmap : P.map (fun ω ↦ (y ω, y ω)) = diagonalBoolMeasure := by
      rw [diagonalBoolMeasure_def, ← hy_map]
      exact (Measure.map_map (measurable_id.prodMk measurable_id)
        (measurable_fst : Measurable Prod.fst)).symm
    rw [mutualInfoRV_def, hmap]
  have hmi_fc_pos : 0 < (mutualInfoRV (fC ∘ h ∘ g) y P).toReal := by
    rw [hfC_comp, hy_diag, mutualInfo_diagonalBoolMeasure,
      ENNReal.toReal_ofReal (Real.log_nonneg one_le_two)]
    exact Real.log_pos one_lt_two
  have hmi_pos : 0 < (mutualInfoRV (h ∘ g) y P).toReal := by
    have hle := mutualInfoRV_classifier_le hg_meas hy_meas (hf_meas h) (hfB_meas fC)
    have hpos := ENNReal.toReal_strict_mono (mutualInfoRV_ne_top_of_fintype _ _ _)
      (lt_of_lt_of_le (by
        rw [hfC_comp, hy_diag, mutualInfo_diagonalBoolMeasure, ENNReal.ofReal_pos]
        exact Real.log_pos one_lt_two) hle)
    simpa only [ENNReal.toReal_zero] using hpos
  have hmiBot : mutualInfoRV (hBot ∘ g) y P = 0 :=
    (mutualInfoRV_eq_zero_iff_indepFun hbot_meas hy_meas).2
      (indepFun_const_left (⊥ : SimpleGraph (Fin 3)) y)
  have hmiSpu : mutualInfoRV (hSpu ∘ g) y P = 0 := by
    rw [hcomp_hspu]
    exact (mutualInfoRV_eq_zero_iff_indepFun
      (Measurable.of_discrete.comp (measurable_fst.comp measurable_snd)).aemeasurable
      hy_meas).2 (prodUniformBool3_indep_fst_snd1.symm.comp Measurable.of_discrete measurable_id)
  have hmi_fc_const : ∀ (h' : SimpleGraph (Fin 3) → SimpleGraph (Fin 3))
      (fC' : SimpleGraph (Fin 3) → Bool),
      (h' = hBot ∨ fC' = fFalse) → mutualInfoRV (fC' ∘ h' ∘ g) y P = 0 := by
    intro h' fC' hcase
    rcases hcase with rfl | rfl
    · have hconst : fC' ∘ hBot ∘ g = fun _ ↦ fC' ⊥ := rfl
      rw [hconst]
      exact (mutualInfoRV_eq_zero_iff_indepFun measurable_const.aemeasurable hy_meas).2
        (indepFun_const_left _ y)
    · have hconst : fFalse ∘ h' ∘ g = fun _ ↦ false := rfl
      rw [hconst]
      exact (mutualInfoRV_eq_zero_iff_indepFun measurable_const.aemeasurable hy_meas).2
        (indepFun_const_left _ y)
  have hcmiBot : ∀ (a b : Bool × Bool × Bool → SimpleGraph (Fin 3)),
      condMutualInfoRV (hBot ∘ a) (hBot ∘ b) y P = 0 := fun a b ↦
    condMutualInfoRV_eq_zero_of_indepFun measurable_const.aemeasurable measurable_const.aemeasurable
      hy_meas (indepFun_const_left (⊥ : SimpleGraph (Fin 3)) _)
  have hcmi_spu : condMutualInfoRV (hSpu ∘ g) (hSpu ∘ g') y P = 0 := by
    let φSpu : Bool → SimpleGraph (Fin 3) := fun b ↦ if b then spuriousEdgeFin3 else ⊥
    have hcomp_spu' : hSpu ∘ g' = φSpu ∘ (fun ω ↦ ω.2.2) := by
      funext ω; exact graphOfBoolPair_inf_spuriousEdgeFin3 ω.1 ω.2.2
    have hind_spu : (φSpu ∘ fun ω : Bool × Bool × Bool ↦ ω.2.1) ⟂ᵢ[P]
        ((fun p : Bool × Bool ↦ (φSpu p.1, p.2)) ∘ fun ω : Bool × Bool × Bool ↦ (ω.2.2, ω.1)) :=
      prodUniformBool3_indep_snd1_snd2_fst.comp Measurable.of_discrete Measurable.of_discrete
    rw [hcomp_hspu, hcomp_spu']
    exact condMutualInfoRV_eq_zero_of_indepFun
      (Measurable.of_discrete.comp (measurable_fst.comp measurable_snd)).aemeasurable
      (Measurable.of_discrete.comp (measurable_snd.comp measurable_snd)).aemeasurable
      hy_meas hind_spu
  have hcmi_spu_gala : condMutualInfoRV (hSpu ∘ gPos) (hSpu ∘ gNeg) y P = 0 := by
    have hcomp_spuPos : hSpu ∘ gPos =
        (fun b : Bool ↦ if b then spuriousEdgeFin3 else ⊥) ∘ y := by
      funext ω; exact graphOfBoolPair_inf_spuriousEdgeFin3 ω.1 ω.1
    rw [hcomp_spuPos]
    exact condMutualInfoRV_comp_right_eq_zero
      (Measurable.of_discrete.comp_aemeasurable hgNeg_meas) hy_meas Measurable.of_discrete
  have hs_zero : mutualInfoRV y (fun ω ↦ g ω \ h (g ω)) P = 0 := by
    have hcompS : (fun ω ↦ g ω \ h (g ω)) = (fun b ↦ graphOfBoolPair false b) ∘ env := by
      funext ω; exact graphOfBoolPair_sdiff_causalEdgeFin3 ω.1 ω.2.1
    rw [hcompS]
    exact (mutualInfoRV_eq_zero_iff_indepFun hy_meas Measurable.of_discrete.aemeasurable).2
      (prodUniformBool3_indep_fst_snd1.comp measurable_id Measurable.of_discrete)
  have hdom : cigaV2DominanceConstraintRV y (h ∘ g) (fun ω ↦ g ω \ h (g ω)) P := by
    rw [cigaV2DominanceConstraintRV_iff_le _ _ _ _ hy_meas hhg_meas hs_meas, hs_zero]
    exact bot_le
  have hnotFeasSpu : hSpu ∉ cigaV2FeasibleSet g g' y P H := by
    intro hmem
    have hdomSpu := (mem_cigaV2FeasibleSet_iff g g' y P H hSpu).1 hmem |>.2.2.2.2.2.2
    rw [cigaV2DominanceConstraintRV_iff_le _ _ _ _ hy_meas hhspu_meas hsSpu_meas,
      mutualInfoRV_comm hy_meas hhspu_meas, hmiSpu] at hdomSpu
    have hy_comp_sSpu : y = fC ∘ (fun ω ↦ g ω \ hSpu (g ω)) := by
      funext ω
      dsimp only [Function.comp_apply, fC, g, hSpu, y]
      rw [graphOfBoolPair_sdiff_spuriousEdgeFin3]
      cases ω.1 <;> simp [graphOfBoolPair_adj]
    have hle : mutualInfoRV (fC ∘ fun ω ↦ g ω \ hSpu (g ω)) (id ∘ y) P ≤
        mutualInfoRV (fun ω ↦ g ω \ hSpu (g ω)) y P :=
      mutualInfoRV_comp_le hsSpu_meas hy_meas (hfB_meas fC) measurable_id
    rw [← hy_comp_sSpu, Function.id_comp, mutualInfoRV_comm hsSpu_meas hy_meas] at hle
    have hpos : 0 < mutualInfoRV y y P := by
      rw [hy_diag, mutualInfo_diagonalBoolMeasure, ENNReal.ofReal_pos]
      exact Real.log_pos one_lt_two
    exact not_lt_of_ge hdomSpu (lt_of_lt_of_le hpos hle)
  have hnotFeasBot : hBot ∉ cigaV2FeasibleSet g g' y P H := by
    intro hmem
    have hdomBot := (mem_cigaV2FeasibleSet_iff g g' y P H hBot).1 hmem |>.2.2.2.2.2.2
    rw [cigaV2DominanceConstraintRV_iff_le _ _ _ _ hy_meas hbot_meas hsBot_meas,
      mutualInfoRV_comm hy_meas hbot_meas, hmiBot] at hdomBot
    have hmap_sBot : (fun ω ↦ g ω \ hBot (g ω)) = g := by funext ω; simp [hBot]
    rw [hmap_sBot] at hdomBot
    have hy_comp_g : y = fC ∘ g := by
      funext ω; dsimp only [Function.comp_apply, fC, g, y]
      cases ω.1 <;> simp [graphOfBoolPair_adj]
    have hle : mutualInfoRV (fC ∘ g) (id ∘ y) P ≤ mutualInfoRV g y P :=
      mutualInfoRV_comp_le hg_meas hy_meas (hfB_meas fC) measurable_id
    rw [← hy_comp_g, Function.id_comp, mutualInfoRV_comm hg_meas hy_meas] at hle
    have hpos : 0 < mutualInfoRV y y P := by
      rw [hy_diag, mutualInfo_diagonalBoolMeasure, ENNReal.ofReal_pos]
      exact Real.log_pos one_lt_two
    exact not_lt_of_ge hdomBot (lt_of_lt_of_le hpos hle)
  have hrigSpu : rigObjectiveRV y (hSpu ∘ g) (fun ω ↦ g ω \ hSpu (g ω)) P = 0 :=
    rigObjectiveRV_eq_zero_of_mutualInfoRV_eq_zero hy_meas hhspu_meas hsSpu_meas
      (by rw [mutualInfoRV_comm hy_meas hhspu_meas, hmiSpu])
  have hrigBot : rigObjectiveRV y (hBot ∘ g) (fun ω ↦ g ω \ hBot (g ω)) P = 0 :=
    rigObjectiveRV_eq_zero_of_mutualInfoRV_eq_zero hy_meas hbot_meas hsBot_meas
      (by rw [mutualInfoRV_comm hy_meas hbot_meas, hmiBot])
  have hrig_pos : 0 < rigObjectiveRV y (h ∘ g) (fun ω ↦ g ω \ h (g ω)) P := by
    rw [rigObjectiveRV_eq_add hy_meas hhg_meas hs_meas]
    have hmi_yh_pos : 0 < (mutualInfoRV y (h ∘ g) P).toReal := by
      rwa [mutualInfoRV_comm hy_meas hhg_meas]
    have hred_nonneg : 0 ≤ brojaRedundantInfoRV y (h ∘ g) (fun ω ↦ g ω \ h (g ω)) P := by
      rw [brojaRedundantInfoRV_def]
      have _ : IsProbabilityMeasure (jointLaw y (h ∘ g) (fun ω ↦ g ω \ h (g ω)) P) := by
        have _ := hy_meas.prodMk (hhg_meas.prodMk hs_meas); rw [jointLaw_def]; infer_instance
      refine brojaRedundantInfo_nonneg _ ?_
      rw [mutualInfoRV_def, jointLaw_def,
        AEMeasurable.map_map_of_aemeasurable
          (measurable_coordY.prodMk measurable_coordA).aemeasurable
          (hy_meas.prodMk (hhg_meas.prodMk hs_meas)),
        ← mutualInfoRV_def]
      exact mutualInfoRV_ne_top_of_fintype _ _ _
    linarith
  have hrigSpu_lt : rigObjectiveRV y (hSpu ∘ g) (fun ω ↦ g ω \ hSpu (g ω)) P <
      rigObjectiveRV y (h ∘ g) (fun ω ↦ g ω \ h (g ω)) P := hrigSpu.trans_lt hrig_pos
  have hrigBot_lt : rigObjectiveRV y (hBot ∘ g) (fun ω ↦ g ω \ hBot (g ω)) P <
      rigObjectiveRV y (h ∘ g) (fun ω ↦ g ω \ h (g ω)) P := hrigBot.trans_lt hrig_pos
  refine ⟨mG, sbG, P, inferInstance, g, g', gPos, gNeg, y, env, A, H, F, h, hSpu, hBot, fC,
    hne_gg', hne_ggPos, hne_ggNeg, hne_g'gPos, hne_g'gNeg, hne_gPosgNeg,
    hne_hhSpu, hne_hhBot, hne_hSpuhBot, hsame, hgala, hinv, hnotInvSpu,
    ?_, ?_, ?_, ?_, by simp [H], by simp [H], hnotFeasSpu, hnotFeasBot,
    hmi_fc_pos, hrigSpu_lt, hrigBot_lt⟩
  · rw [isInvariantGNNOptimal_iff]
    refine ⟨?_, fun p' hp' ↦ ?_, fun fC' hfC' _ ↦ ?_⟩
    · rw [mem_invariantGNNFeasibleSet_iff]
      exact ⟨by simp [H], by simp [F], hf_meas _, hfB_meas _,
        (isEnvironmentInvariant_iff _ _ _).1 hinv⟩
    · rcases (mem_invariantGNNFeasibleSet_iff g env P H F p').1 hp' with
        ⟨hp1, _, _, _, hp_inv⟩
      rcases hp1 with hp_eq | hp_eq | hp_eq
      · rw [hp_eq]
      · rw [hp_eq] at hp_inv
        exact absurd ((isEnvironmentInvariant_iff _ _ _).2 hp_inv) hnotInvSpu
      · rw [hp_eq, hmiBot]; exact bot_le
    · rcases hfC' with rfl | rfl
      · exact le_rfl
      · rw [hmi_fc_const h fFalse (Or.inr rfl)]; exact bot_le
  · have hc1 : cigaV1SizeConstraint 1 h g := cigaV1SizeConstraint_inf_causalEdgeFin3 g
    rw [isCigaV1Optimal_iff]
    refine ⟨?_, by simp [F], hfB_meas _, fun h' hh' ↦ ?_, fun fC' hfC' _ ↦ ?_⟩
    · rw [mem_cigaV1InnerArgmaxSet_iff]
      refine ⟨by simp [H], hf_meas _, hc1, hsame, fun h' hh' _ _ ↦ ?_⟩
      rcases hh' with rfl | rfl | rfl
      · exact le_rfl
      · rw [hcmi_spu]; exact bot_le
      · rw [hcmiBot g g']; exact bot_le
    · rcases (mem_cigaV1InnerArgmaxSet_iff 1 g g' y P H h').1 hh' |>.1 with rfl | rfl | rfl
      · exact le_rfl
      · rw [hmiSpu]; exact bot_le
      · rw [hmiBot]; exact bot_le
    · rcases hfC' with rfl | rfl
      · exact le_rfl
      · rw [hmi_fc_const h fFalse (Or.inr rfl)]; exact bot_le
  · have hc2in : h ∈ cigaV2InnerArgmaxSet g g' y P H := by
      rw [mem_cigaV2InnerArgmaxSet_iff]
      refine ⟨by simp [H], hf_meas _, fun _ ↦ inf_le_left, hsame, fun h' hh' _ _ ↦ ?_⟩
      rcases hh' with rfl | rfl | rfl
      · exact le_rfl
      · rw [hcmi_spu]; exact bot_le
      · rw [hcmiBot g g']; exact bot_le
    have hc2feas : h ∈ cigaV2FeasibleSet g g' y P H := by
      rw [mem_cigaV2FeasibleSet_iff]
      exact ⟨hc2in, hy_meas, hg_meas, hs_meas, mutualInfoRV_ne_top_of_fintype _ _ _,
        mutualInfoRV_ne_top_of_fintype _ _ _, hdom⟩
    rw [isCigaV2Optimal_iff]
    refine ⟨hc2feas, by simp [F], hfB_meas _, fun fC' hfC' _ ↦ ?_, fun h' hh' ↦ ?_⟩
    · rcases hfC' with rfl | rfl
      · exact le_rfl
      · rw [hmi_fc_const h fFalse (Or.inr rfl)]; exact bot_le
    · rcases (mem_cigaV2InnerArgmaxSet_iff g g' y P H h').1
          ((mem_cigaV2FeasibleSet_iff g g' y P H h').1 hh').1 |>.1 with rfl | rfl | rfl
      · exact le_rfl
      · exact absurd hh' hnotFeasSpu
      · exact absurd hh' hnotFeasBot
  · have hgalain : h ∈ galaInnerArgmaxSet A g gPos gNeg y P H := by
      rw [mem_galaInnerArgmaxSet_iff]
      refine ⟨by simp [H], hf_meas _, fun _ ↦ inf_le_left, hgala, fun h' hh' _ _ ↦ ?_⟩
      rcases hh' with rfl | rfl | rfl
      · exact le_rfl
      · rw [hcmi_spu_gala]; exact bot_le
      · rw [hcmiBot gPos gNeg]; exact bot_le
    have hrigin : h ∈ rigFeasibleSet A g gPos gNeg y P H := by
      rw [mem_rigFeasibleSet_iff]
      exact ⟨hgalain, hy_meas, hg_meas, hs_meas, mutualInfoRV_ne_top_of_fintype _ _ _,
        mutualInfoRV_ne_top_of_fintype _ _ _⟩
    rw [isRIGOptimal_iff]
    refine ⟨hrigin, by simp [F], hfB_meas _, fun fC' hfC' _ ↦ ?_, fun h' hh' ↦ ?_⟩
    · rcases hfC' with rfl | rfl
      · exact le_rfl
      · rw [hmi_fc_const h fFalse (Or.inr rfl)]; exact bot_le
    · rcases (mem_galaInnerArgmaxSet_iff A g gPos gNeg y P H h').1
          ((mem_rigFeasibleSet_iff A g gPos gNeg y P H h').1 hh').1 |>.1 with rfl | rfl | rfl
      · exact le_rfl
      · exact hrigSpu_lt.le
      · exact hrigBot_lt.le

end Fin3OptimalityWitness

/-! ### Section 3: Appendix C Literal-Formula InfoNCE Counterexamples -/

section AppendixCInfoNCECounterexamples

variable {Y Z R : Type*}

/-- **Different-label negative conditional InfoNCE log-ratio (Appendix C `\label{app:objective}`,
`main.tex:592`)**: averages `conditionalContrastiveLogRatio` over $Y \sim p_Y$,
$(G^p, G^n) \sim p_{\mathrm{cond}}(Y)$, and $M$ i.i.d. negatives from the different-label
conditional marginal `((pCond (negLabel y₀)).map Prod.snd)`. -/
def expectedDiffLabelContrastiveLogRatio [Fintype Y] [Fintype Z]
    (pY : PMF Y) (pCond : Y → PMF (Z × Z)) (phi : R → R → ℝ) (rep : Z → R)
    (negLabel : Y → Y) (M : ℕ) : ℝ :=
  ∑ y₀ : Y, (pY y₀).toReal * ∑ gp : Z × Z, (pCond y₀ gp).toReal *
    ∑ gNegs : Fin M → Z, (∏ i : Fin M, ((pCond (negLabel y₀)).map Prod.snd (gNegs i)).toReal) *
      conditionalContrastiveLogRatio phi rep gp.1 gp.2 gNegs

/-- Definitional unfolding of `expectedDiffLabelContrastiveLogRatio`. -/
lemma expectedDiffLabelContrastiveLogRatio_def [Fintype Y] [Fintype Z]
    (pY : PMF Y) (pCond : Y → PMF (Z × Z)) (phi : R → R → ℝ) (rep : Z → R)
    (negLabel : Y → Y) (M : ℕ) :
    expectedDiffLabelContrastiveLogRatio pY pCond phi rep negLabel M =
      ∑ y₀ : Y, (pY y₀).toReal * ∑ gp : Z × Z, (pCond y₀ gp).toReal *
        ∑ gNegs : Fin M → Z,
          (∏ i : Fin M, ((pCond (negLabel y₀)).map Prod.snd (gNegs i)).toReal) *
            conditionalContrastiveLogRatio phi rep gp.1 gp.2 gNegs := by rfl

/-- **Mismatched-anchor conditional InfoNCE log-ratio (Appendix C `\label{app:objective}`,
`main.tex:596`)**: averages `contrastiveLogRatio` with denominator anchor `anchor gp.1` instead of
`gp.1` ($\Phi(f_{\hat{G}_c}, f_{\hat{G}_c^i})$ with $\hat{G}_c \neq G^p$), using i.i.d.
within-class negatives from `((pCond y₀).map Prod.snd)`. -/
def expectedMismatchedAnchorContrastiveLogRatio [Fintype Y] [Fintype Z]
    (pY : PMF Y) (pCond : Y → PMF (Z × Z)) (phi : R → R → ℝ) (rep : Z → R)
    (anchor : Z → Z) (M : ℕ) : ℝ :=
  ∑ y₀ : Y, (pY y₀).toReal * ∑ gp : Z × Z, (pCond y₀ gp).toReal *
    ∑ gNegs : Fin M → Z, (∏ i : Fin M, ((pCond y₀).map Prod.snd (gNegs i)).toReal) *
      contrastiveLogRatio (phi (rep gp.1) (rep gp.2))
        (fun i ↦ phi (rep (anchor gp.1)) (rep (gNegs i)))

/-- Definitional unfolding of `expectedMismatchedAnchorContrastiveLogRatio`. -/
lemma expectedMismatchedAnchorContrastiveLogRatio_def [Fintype Y] [Fintype Z]
    (pY : PMF Y) (pCond : Y → PMF (Z × Z)) (phi : R → R → ℝ) (rep : Z → R)
    (anchor : Z → Z) (M : ℕ) :
    expectedMismatchedAnchorContrastiveLogRatio pY pCond phi rep anchor M =
      ∑ y₀ : Y, (pY y₀).toReal * ∑ gp : Z × Z, (pCond y₀ gp).toReal *
        ∑ gNegs : Fin M → Z, (∏ i : Fin M, ((pCond y₀).map Prod.snd (gNegs i)).toReal) *
          contrastiveLogRatio (phi (rep gp.1) (rep gp.2))
            (fun i ↦ phi (rep (anchor gp.1)) (rep (gNegs i))) := by rfl

private lemma condMutualInfoRVReal_conditionalJointPMF_pure_diag (pY : PMF Bool) :
    condMutualInfoRVReal coordA coordB coordY
      (conditionalJointPMF pY fun y₀ ↦ PMF.pure (y₀, y₀)).toMeasure = 0 := by
  let pCond : Bool → PMF (Bool × Bool) := fun y₀ ↦ PMF.pure (y₀, y₀)
  let μ : Measure (Bool × Bool × Bool) := (conditionalJointPMF pY pCond).toMeasure
  have hAe : ∀ᵐ z ∂μ, coordA z = coordY z ∧ coordB z = coordY z := by
    rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete, Set.disjoint_left]
    rintro ⟨y₀, a, b⟩ hz hnot
    simp only [PMF.mem_support_iff, conditionalJointPMF_apply] at hz
    have hne : (a, b) ≠ (y₀, y₀) := fun h ↦ hnot ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    exact hz (by simp [pCond, hne])
  have hA : condEntropyRVReal coordA coordY μ = 0 := by
    have hmap : μ.map (fun z ↦ (coordA z, coordY z)) =
        μ.map (fun z ↦ ((id ∘ coordY) z, coordY z)) :=
      Measure.map_congr (hAe.mono fun z hz ↦ Prod.ext hz.1 rfl)
    rw [condEntropyRVReal_def, hmap, ← condEntropyRVReal_def]
    exact condEntropyRVReal_comp_self measurable_id measurable_coordY.aemeasurable
  have hB : condEntropyRVReal coordB coordY μ = 0 := by
    have hmap : μ.map (fun z ↦ (coordB z, coordY z)) =
        μ.map (fun z ↦ ((id ∘ coordY) z, coordY z)) :=
      Measure.map_congr (hAe.mono fun z hz ↦ Prod.ext hz.2 rfl)
    rw [condEntropyRVReal_def, hmap, ← condEntropyRVReal_def]
    exact condEntropyRVReal_comp_self measurable_id measurable_coordY.aemeasurable
  have hAB : condEntropyRVReal (fun z ↦ (coordA z, coordB z)) coordY μ = 0 := by
    let diag : Bool → Bool × Bool := fun y ↦ (y, y)
    have hmap : μ.map (fun z ↦ ((coordA z, coordB z), coordY z)) =
        μ.map (fun z ↦ ((diag ∘ coordY) z, coordY z)) :=
      Measure.map_congr (hAe.mono fun z hz ↦ Prod.ext (Prod.ext hz.1 hz.2) rfl)
    rw [condEntropyRVReal_def, hmap, ← condEntropyRVReal_def]
    exact condEntropyRVReal_comp_self (Measurable.of_discrete : Measurable diag)
      measurable_coordY.aemeasurable
  exact (by rw [condMutualInfoRVReal_def, hA, hB, hAB]; ring :
    condMutualInfoRVReal coordA coordB coordY μ = 0)

private lemma sum_pure_fin1_eq (y₀ c : Bool) (f : Bool × Bool → (Fin 1 → Bool) → ℝ) :
    ∑ gp : Bool × Bool, (PMF.pure (y₀, y₀) gp).toReal *
      ∑ gNegs : Fin 1 → Bool, (∏ i : Fin 1, (PMF.pure c (gNegs i)).toReal) * f gp gNegs =
        f (y₀, y₀) (fun _ ↦ c) := by
  rw [Finset.sum_eq_single (y₀, y₀)]
  · simp only [PMF.pure_apply, ite_true, ENNReal.toReal_one, one_mul, Fin.prod_univ_one]
    rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ c)]
    · simp
    · intro g _ hg
      have hg0 : g 0 ≠ c := fun h ↦ hg (funext fun i ↦ by fin_cases i; exact h)
      simp [hg0]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro gp _ hgp; simp [hgp]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma log_two_add_log_exp_div_pos :
    0 < Real.log ((1 : ℕ) + 1 : ℝ) + Real.log (Real.exp 1 / (Real.exp 1 + 1)) := by
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 zero_lt_one
  rw [Nat.cast_one, show Real.log (1 + 1 : ℝ) + Real.log (Real.exp 1 / (Real.exp 1 + 1)) =
      Real.log (2 * Real.exp 1 / (Real.exp 1 + 1)) by
    rw [show (1 + 1 : ℝ) = 2 by norm_num,
      Real.log_div (mul_pos two_pos (Real.exp_pos 1)).ne' (by positivity),
      Real.log_mul two_pos.ne' (Real.exp_pos 1).ne',
      Real.log_div (Real.exp_pos 1).ne' (by positivity)]; ring]
  exact Real.log_pos (by rw [one_lt_div (by positivity)]; linarith)

/-- **Appendix C literal different-label negatives counterexample (`\label{app:objective}`,
`main.tex:592`)**: drawing InfoNCE negatives from $\mathcal{P}_h(G \mid \mathcal{Y} \neq Y)$
violates the conditional mutual-information lower bound $\log(M + 1) + \mathbb{E}[\ell] \le
I(G^p; G^n \mid Y)$ even when $I(G^p; G^n \mid Y) = 0$. -/
theorem exists_bool_appendixC_diffLabel_negatives_counterexample :
    ∃ (pY : PMF Bool) (pCond : Bool → PMF (Bool × Bool)) (phi : Bool → Bool → ℝ),
      (∀ y₀, Bool.not y₀ ≠ y₀) ∧
      condMutualInfoRVReal coordA coordB coordY (conditionalJointPMF pY pCond).toMeasure = 0 ∧
      condMutualInfoRVReal coordA coordB coordY (conditionalJointPMF pY pCond).toMeasure <
        Real.log ((1 : ℕ) + 1 : ℝ) +
          expectedDiffLabelContrastiveLogRatio pY pCond phi id Bool.not 1 := by
  let pY : PMF Bool := PMF.uniformFintype Bool
  let pCond : Bool → PMF (Bool × Bool) := fun y₀ ↦ PMF.pure (y₀, y₀)
  let phi : Bool → Bool → ℝ := fun a b ↦ if a = b then 1 else 0
  have hcm : condMutualInfoRVReal coordA coordB coordY
      (conditionalJointPMF pY pCond).toMeasure = 0 :=
    condMutualInfoRVReal_conditionalJointPMF_pure_diag pY
  have hexp : expectedDiffLabelContrastiveLogRatio pY pCond phi id Bool.not 1 =
      Real.log (Real.exp 1 / (Real.exp 1 + 1)) := by
    rw [expectedDiffLabelContrastiveLogRatio_def]
    have hinner (y₀ : Bool) : ∑ gp : Bool × Bool, (pCond y₀ gp).toReal *
          ∑ gNegs : Fin 1 → Bool,
            (∏ i : Fin 1, ((pCond (Bool.not y₀)).map Prod.snd (gNegs i)).toReal) *
              conditionalContrastiveLogRatio phi id gp.1 gp.2 gNegs =
        Real.log (Real.exp 1 / (Real.exp 1 + 1)) := by
      simp_rw [pCond, PMF.pure_map]
      rw [sum_pure_fin1_eq y₀ (Bool.not y₀) (fun gp gNegs ↦
        conditionalContrastiveLogRatio phi id gp.1 gp.2 gNegs)]
      cases y₀ <;> simp [conditionalContrastiveLogRatio_def, contrastiveLogRatio_def, phi]
    have hpY : ∑ y₀ : Bool, (pY y₀).toReal = 1 := by simp [pY, PMF.uniformFintype_apply]
    simp_rw [hinner, ← Finset.sum_mul, hpY, one_mul]
  refine ⟨pY, pCond, phi, fun y₀ ↦ Bool.not_ne_self y₀, hcm, ?_⟩
  rw [hcm, hexp]; exact log_two_add_log_exp_div_pos

/-- **Appendix C literal mismatched-anchor counterexample (`\label{app:objective}`,
`main.tex:596`)**: using a mismatched denominator anchor $\Phi(f_{\hat{G}_c}, f_{\hat{G}_c^i})$
with $\hat{G}_c \neq G^p$ violates the conditional mutual-information lower bound $\log(M + 1) +
\mathbb{E}[\ell] \le I(G^p; G^n \mid Y)$ even when negatives are drawn within-class
($\mathcal{Y} = Y$) and $I(G^p; G^n \mid Y) = 0$. -/
theorem exists_bool_appendixC_mismatchedAnchor_counterexample :
    ∃ (pY : PMF Bool) (pCond : Bool → PMF (Bool × Bool)) (phi : Bool → Bool → ℝ),
      condMutualInfoRVReal coordA coordB coordY (conditionalJointPMF pY pCond).toMeasure = 0 ∧
      condMutualInfoRVReal coordA coordB coordY (conditionalJointPMF pY pCond).toMeasure <
        Real.log ((1 : ℕ) + 1 : ℝ) +
          expectedMismatchedAnchorContrastiveLogRatio pY pCond phi id Bool.not 1 := by
  let pY : PMF Bool := PMF.uniformFintype Bool
  let pCond : Bool → PMF (Bool × Bool) := fun y₀ ↦ PMF.pure (y₀, y₀)
  let phi : Bool → Bool → ℝ := fun a b ↦ if a = b then 1 else 0
  have hcm : condMutualInfoRVReal coordA coordB coordY
      (conditionalJointPMF pY pCond).toMeasure = 0 :=
    condMutualInfoRVReal_conditionalJointPMF_pure_diag pY
  have hexp : expectedMismatchedAnchorContrastiveLogRatio pY pCond phi id Bool.not 1 =
      Real.log (Real.exp 1 / (Real.exp 1 + 1)) := by
    rw [expectedMismatchedAnchorContrastiveLogRatio_def]
    have hinner (y₀ : Bool) : ∑ gp : Bool × Bool, (pCond y₀ gp).toReal *
          ∑ gNegs : Fin 1 → Bool,
            (∏ i : Fin 1, ((pCond y₀).map Prod.snd (gNegs i)).toReal) *
              contrastiveLogRatio (phi (id gp.1) (id gp.2))
                (fun i ↦ phi (id (Bool.not gp.1)) (id (gNegs i))) =
        Real.log (Real.exp 1 / (Real.exp 1 + 1)) := by
      simp_rw [pCond, PMF.pure_map]
      rw [sum_pure_fin1_eq y₀ y₀ (fun gp gNegs ↦
        contrastiveLogRatio (phi (id gp.1) (id gp.2))
          (fun i ↦ phi (id (Bool.not gp.1)) (id (gNegs i))))]
      cases y₀ <;> simp [contrastiveLogRatio_def, phi]
    have hpY : ∑ y₀ : Bool, (pY y₀).toReal = 1 := by simp [pY, PMF.uniformFintype_apply]
    simp_rw [hinner, ← Finset.sum_mul, hpY, one_mul]
  refine ⟨pY, pCond, phi, hcm, ?_⟩
  rw [hcm, hexp]; exact log_two_add_log_exp_div_pos

end AppendixCInfoNCECounterexamples

end Papers.arxiv_2512_06154

end
