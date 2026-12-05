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

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2512_06154.IntersectionInfo

/-!
# RIG Rationale Decomposition and Information-Theoretic Optimization Objectives

Formalization of Sections 2 and 3 (through Proposed Optimization 1) of Halder, Dissanayake, and
Dutta (`arXiv:2512.06154v1`) under standard Lean axioms:

- **Section 1 (Graph Rationale Decomposition and Assistant Partition)**: estimated causal and
  spurious subgraphs $\hat{G}_c = h(G)$ and $\hat{G}_s = G \setminus h(G)$ on `SimpleGraph V`,
  edge-cardinality conservation, `Fin 3` path/causal/spurious subgraph builders, environment
  invariance $\hat{G}_c \perp E$, conditional-law sampling predicates `SameConditionalLawGiven` and
  `IsGalaSampled`, and the GALA / Step 2 sample partitions.
- **Section 2 (Constrained Objectives, Proposed Optimization 1, and PID Comparison)**:
  feasible sets and optimality predicates for Eq. (5) (`\label{eq:objective}`, invariant GNN
  objective), Eq. (6) (CIGAv1 `\label{eq:cigav1}`), Eq. (7) (CIGAv2 `\label{eq:cigav2}`), Eq. (8)
  (GALA inner argmax), and Eq. (10) (RIG Proposed Optimization 1 `\label{propopt2}`), together
  with the BROJA PID comparisons on both general standard Borel
  spaces and finite discrete spaces, and feasible-set relaxation when dropping the CIGAv2
  dominance constraint.

## Main declarations

- **Graph rationale decomposition and assistant partition**: `estCausalSubgraph`,
  `estSpuriousSubgraph`, `estCausalSubgraph_sup_estSpuriousSubgraph`, `pathGraphFin3`,
  `causalEdgeFin3`, `spuriousEdgeFin3`, `IsEnvironmentInvariant`, `SameConditionalLawGiven`,
  `galaPositiveSet`, `galaNegativeSet`, `IsGalaSampled`, `IsStep2PositivePair`,
  `IsStep2NegativePair`.
- **Constrained objectives and PID comparison**: `invariantGNNFeasibleSet`,
  `IsInvariantGNNOptimal`, `mutualInfoRV_classifier_eq_of_isInvariantGNNOptimal_injective`,
  `cigaV1SizeConstraint`, `cigaV1InnerArgmaxSet`, `IsCigaV1Optimal`, `cigaV2Objective`,
  `cigaV2DominanceConstraint`, `cigaV2FeasibleSet`, `IsCigaV2Optimal`, `galaInnerArgmaxSet`,
  `IsGalaInnerOptimal`, `rigObjective`, `rigObjectiveRV`, `rigFeasibleSet`, `IsRIGOptimal`,
  `cigaV2Objective_eq_rigObjective_add_unique_of_ne_top`,
  `cigaV2DominanceConstraint_iff_unique_le_of_ne_top`,
  `cigaV2FeasibleSet_subset_rigFeasibleSet_of_inner`,
  `rigObjectiveRV_le_of_mem_cigaV2FeasibleSet_of_isRIGOptimal`.

## Source correspondence

In `main.tex`:
- Eq. (5) (`\label{eq:objective}`, lines 222–224): `estCausalSubgraph`, `IsEnvironmentInvariant`,
  `invariantGNNFeasibleSet`, `IsInvariantGNNOptimal`, `mutualInfoRV_classifier_le`,
  `mutualInfoRV_classifier_eq_of_injective`,
  `mutualInfoRV_classifier_eq_of_isInvariantGNNOptimal_injective`.
- Eq. (6) (`\label{eq:cigav1}`, lines 228–233): `cigaV1SizeConstraint`, `SameConditionalLawGiven`,
  `cigaV1InnerArgmaxSet`, `IsCigaV1Optimal`, `cigaV1SizeConstraint_inf_causalEdgeFin3`.
- Eq. (7) (`\label{eq:cigav2}`, lines 234–239): `cigaV2Objective`, `cigaV2ObjectiveRV`,
  `cigaV2DominanceConstraint`, `cigaV2DominanceConstraintRV`, `cigaV2InnerArgmaxSet`,
  `cigaV2FeasibleSet`, `IsCigaV2Optimal`.
- Eq. (8) (GALA, lines 242–250) and `\label{algo:rig}` (lines 354–355): `galaPositiveSet`,
  `galaNegativeSet`, `IsGalaSampled`, `galaInnerArgmaxSet`, `IsGalaInnerOptimal`,
  `IsStep2PositivePair`, `IsStep2NegativePair`.
- Eq. (10) (Proposed Optimization 1 `\label{propopt2}` and `\label{eq:rgala}`, lines 295–302):
  `rigObjective`, `rigObjectiveRV`, `rigFeasibleSet`, `IsRIGOptimal`,
  `cigaV2Objective_eq_rigObjective_add_unique_of_ne_top`,
  `cigaV2Objective_eq_rigObjective_add_unique`,
  `cigaV2DominanceConstraint_iff_unique_le_of_ne_top`,
  `cigaV2DominanceConstraint_iff_unique_le`, `cigaV2FeasibleSet_subset_rigFeasibleSet_of_inner`,
  `rigObjectiveRV_le_of_mem_cigaV2FeasibleSet_of_isRIGOptimal`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory SimpleGraph

namespace Papers.arxiv_2512_06154

/-! ### Section 1: Graph Rationale Decomposition and Environment Assistant Partition -/

section GraphRationaleAndAssistant

variable {V Ω G Y E GC : Type*}
/-- Estimated causal subgraph $\hat{G}_c = h(G)$ extracted by a rationale generator
$h : \mathrm{SimpleGraph}\ V \to \mathrm{SimpleGraph}\ V$. -/
def estCausalSubgraph (h : SimpleGraph V → SimpleGraph V) (G : SimpleGraph V) : SimpleGraph V :=
  h G
/-- Definitional unfolding of `estCausalSubgraph`. -/
lemma estCausalSubgraph_def (h : SimpleGraph V → SimpleGraph V) (G : SimpleGraph V) :
    estCausalSubgraph h G = h G := by rfl
/-- Evaluation of `estCausalSubgraph`. -/
@[simp, grind =] lemma estCausalSubgraph_apply (h : SimpleGraph V → SimpleGraph V)
    (G : SimpleGraph V) : estCausalSubgraph h G = h G := by rfl
/-- Adjacency in `estCausalSubgraph h G`. -/
@[grind =] lemma estCausalSubgraph_adj (h : SimpleGraph V → SimpleGraph V)
    (G : SimpleGraph V) (u v : V) : (estCausalSubgraph h G).Adj u v ↔ (h G).Adj u v := by rfl
/-- Decidable adjacency on `estCausalSubgraph h G` inherited from `h G`. -/
instance instDecidableRelEstCausalSubgraphAdj (h : SimpleGraph V → SimpleGraph V)
    (G : SimpleGraph V) [DecidableRel (h G).Adj] : DecidableRel (estCausalSubgraph h G).Adj :=
  fun u v ↦ decidable_of_iff ((h G).Adj u v) (estCausalSubgraph_adj h G u v).symm
/-- Estimated spurious subgraph $\hat{G}_s = G \setminus h(G)$ obtained by removing the
rationale generator's causal subgraph from $G$. -/
def estSpuriousSubgraph (h : SimpleGraph V → SimpleGraph V) (G : SimpleGraph V) : SimpleGraph V :=
  G \ h G
/-- Definitional unfolding of `estSpuriousSubgraph`. -/
lemma estSpuriousSubgraph_def (h : SimpleGraph V → SimpleGraph V) (G : SimpleGraph V) :
    estSpuriousSubgraph h G = G \ h G := by rfl
/-- Adjacency in `estSpuriousSubgraph h G` holds iff the edge is in $G$ and not in $h(G)$. -/
@[simp, grind =] lemma estSpuriousSubgraph_adj (h : SimpleGraph V → SimpleGraph V)
    (G : SimpleGraph V) (u v : V) :
    (estSpuriousSubgraph h G).Adj u v ↔ G.Adj u v ∧ ¬ (h G).Adj u v := by
  rw [estSpuriousSubgraph_def]; exact sdiff_adj G (h G) u v
/-- Decidable adjacency on `estSpuriousSubgraph h G` inherited from `G` and `h G`. -/
instance instDecidableRelEstSpuriousSubgraphAdj (h : SimpleGraph V → SimpleGraph V)
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel (h G).Adj] :
    DecidableRel (estSpuriousSubgraph h G).Adj :=
  fun u v ↦ decidable_of_iff (G.Adj u v ∧ ¬ (h G).Adj u v) (estSpuriousSubgraph_adj h G u v).symm
/-- The estimated spurious subgraph $\hat{G}_s = G \setminus h(G)$ is always a subgraph of $G$. -/
theorem estSpuriousSubgraph_le (h : SimpleGraph V → SimpleGraph V) (G : SimpleGraph V) :
    estSpuriousSubgraph h G ≤ G := by rw [estSpuriousSubgraph_def]; exact sdiff_le
/-- The estimated causal and spurious subgraphs $\hat{G}_c$ and $\hat{G}_s$ are edge-disjoint. -/
theorem disjoint_estCausalSubgraph_estSpuriousSubgraph
    (h : SimpleGraph V → SimpleGraph V) (G : SimpleGraph V) :
    Disjoint (estCausalSubgraph h G) (estSpuriousSubgraph h G) := by
  rw [estCausalSubgraph_def, estSpuriousSubgraph_def]; exact disjoint_sdiff_self_right
/-- The intersection of $\hat{G}_c$ and $\hat{G}_s$ is the empty graph $\bot$. -/
theorem estCausalSubgraph_inf_estSpuriousSubgraph
    (h : SimpleGraph V → SimpleGraph V) (G : SimpleGraph V) :
    estCausalSubgraph h G ⊓ estSpuriousSubgraph h G = ⊥ := by
  rw [estCausalSubgraph_def, estSpuriousSubgraph_def]; exact inf_sdiff_self_right
/-- Whenever the rationale generator outputs a subgraph $h(G) \le G$, the causal and spurious
subgraphs reconstruct the full input graph: $\hat{G}_c \sqcup \hat{G}_s = G$. -/
theorem estCausalSubgraph_sup_estSpuriousSubgraph
    {h : SimpleGraph V → SimpleGraph V} {G : SimpleGraph V} (hle : h G ≤ G) :
    estCausalSubgraph h G ⊔ estSpuriousSubgraph h G = G := by
  rw [estCausalSubgraph_def, estSpuriousSubgraph_def]; exact sup_sdiff_cancel_right hle
/-- Whenever $h(G) \le G$ on a finite vertex set, the causal and spurious edge counts sum to
$|E(G)|$, and $|\hat{G}_c| \le |G|$. -/
theorem card_estCausalSubgraph_edgeFinset_add_estSpuriousSubgraph_edgeFinset
    [Fintype V] {h : SimpleGraph V → SimpleGraph V} {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel (h G).Adj] (hle : h G ≤ G) :
    (estCausalSubgraph h G).edgeFinset.card + (estSpuriousSubgraph h G).edgeFinset.card =
      G.edgeFinset.card ∧ (estCausalSubgraph h G).edgeFinset.card ≤ G.edgeFinset.card := by
  classical
  have hc : (estCausalSubgraph h G).edgeFinset = (h G).edgeFinset := by
    ext e; induction e using Sym2.ind with | _ u v => simp [mem_edgeFinset, mem_edgeSet]
  have hs : (estSpuriousSubgraph h G).edgeFinset = G.edgeFinset \ (h G).edgeFinset := by
    ext e; induction e using Sym2.ind with
    | _ u v => simp [mem_edgeFinset, mem_edgeSet, estSpuriousSubgraph_adj]
  have hsub : (h G).edgeFinset ⊆ G.edgeFinset := edgeFinset_mono hle
  refine ⟨?_, ?_⟩
  · rw [hc, hs, add_comm, Finset.card_sdiff_add_card_eq_card hsub]
  · rw [hc]; exact Finset.card_le_card hsub
/-- Two-edge path graph on `Fin 3` with edges $\{0, 1\}$ and $\{1, 2\}$. -/
def pathGraphFin3 : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩
/-- Adjacency characterization for `pathGraphFin3`. -/
@[simp, grind =] lemma pathGraphFin3_adj (u v : Fin 3) :
    pathGraphFin3.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by rfl
/-- Decidable adjacency for `pathGraphFin3`. -/
instance instDecidableRelPathGraphFin3Adj : DecidableRel pathGraphFin3.Adj :=
  fun u v ↦ decidable_of_iff
    ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1))
    (pathGraphFin3_adj u v).symm
/-- Causal single-edge subgraph on `Fin 3` with unique edge $\{0, 1\}$. -/
def causalEdgeFin3 : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩
/-- Adjacency characterization for `causalEdgeFin3`. -/
@[simp, grind =] lemma causalEdgeFin3_adj (u v : Fin 3) :
    causalEdgeFin3.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by rfl
/-- Decidable adjacency for `causalEdgeFin3`. -/
instance instDecidableRelCausalEdgeFin3Adj : DecidableRel causalEdgeFin3.Adj :=
  fun u v ↦ decidable_of_iff ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) (causalEdgeFin3_adj u v).symm
/-- The causal single-edge graph `causalEdgeFin3` is a subgraph of `pathGraphFin3`. -/
theorem causalEdgeFin3_le_pathGraphFin3 : causalEdgeFin3 ≤ pathGraphFin3 := by
  intro u v h; rw [causalEdgeFin3_adj] at h; rw [pathGraphFin3_adj]
  rcases h with h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h)]
/-- Spurious single-edge subgraph on `Fin 3` with unique edge $\{1, 2\}$. -/
def spuriousEdgeFin3 : SimpleGraph (Fin 3) where
  Adj u v := (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩
/-- Adjacency characterization for `spuriousEdgeFin3`. -/
@[simp, grind =] lemma spuriousEdgeFin3_adj (u v : Fin 3) :
    spuriousEdgeFin3.Adj u v ↔ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by rfl
/-- Decidable adjacency for `spuriousEdgeFin3`. -/
instance instDecidableRelSpuriousEdgeFin3Adj : DecidableRel spuriousEdgeFin3.Adj :=
  fun u v ↦ decidable_of_iff ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)) (spuriousEdgeFin3_adj u v).symm
/-- The spurious single-edge graph `spuriousEdgeFin3` is a subgraph of `pathGraphFin3`. -/
theorem spuriousEdgeFin3_le_pathGraphFin3 : spuriousEdgeFin3 ≤ pathGraphFin3 := by
  intro u v h; rw [spuriousEdgeFin3_adj] at h; rw [pathGraphFin3_adj]
  exact Or.inr (Or.inr h)
/-- Concrete non-degenerate graph decomposition witness on `Fin 3`: splitting `pathGraphFin3`
into causal edge $\{0, 1\}$ and spurious edge $\{1, 2\}$ yields non-empty disjoint causal and
spurious subgraphs whose join is `pathGraphFin3`. -/
theorem exists_fin3_nontrivial_subgraph_split :
    ∃ (h : SimpleGraph (Fin 3) → SimpleGraph (Fin 3)) (G : SimpleGraph (Fin 3)),
      h G ≤ G ∧ estCausalSubgraph h G ≠ ⊥ ∧ estSpuriousSubgraph h G ≠ ⊥ ∧
        estCausalSubgraph h G ⊔ estSpuriousSubgraph h G = G ∧
        Disjoint (estCausalSubgraph h G) (estSpuriousSubgraph h G) := by
  let h : SimpleGraph (Fin 3) → SimpleGraph (Fin 3) := fun G ↦ G ⊓ causalEdgeFin3
  refine ⟨h, pathGraphFin3, inf_le_left, ?_, ?_,
    estCausalSubgraph_sup_estSpuriousSubgraph inf_le_left,
    disjoint_estCausalSubgraph_estSpuriousSubgraph h pathGraphFin3⟩
  · intro hbot
    have hadj : (estCausalSubgraph h pathGraphFin3).Adj 0 1 := by simp [h]
    rw [hbot] at hadj; exact hadj
  · intro hbot
    have hadj : (estSpuriousSubgraph h pathGraphFin3).Adj 1 2 := by simp [h]
    rw [hbot] at hadj; exact hadj
/-- **Environment invariance condition**: the learned causal subgraph
representation $\hat{G}_c$ is statistically independent of the environment variable $E$ under $P$
($\hat{G}_c \perp_P E$). -/
def IsEnvironmentInvariant [MeasurableSpace Ω] [MeasurableSpace GC] [MeasurableSpace E]
    (gHatC : Ω → GC) (env : Ω → E) (P : Measure Ω) : Prop := gHatC ⟂ᵢ[P] env
/-- Definitional unfolding of `IsEnvironmentInvariant`. -/
lemma isEnvironmentInvariant_def [MeasurableSpace Ω] [MeasurableSpace GC] [MeasurableSpace E]
    (gHatC : Ω → GC) (env : Ω → E) (P : Measure Ω) :
    IsEnvironmentInvariant gHatC env P = (gHatC ⟂ᵢ[P] env) := by rfl
/-- Characterization of `IsEnvironmentInvariant` as `IndepFun`. -/
@[simp, grind =] theorem isEnvironmentInvariant_iff [MeasurableSpace Ω] [MeasurableSpace GC]
    [MeasurableSpace E] (gHatC : Ω → GC) (env : Ω → E) (P : Measure Ω) :
    IsEnvironmentInvariant gHatC env P ↔ gHatC ⟂ᵢ[P] env := by rfl
/-- On a probability space, environment invariance $\hat{G}_c \perp_P E$ holds if and only if
the mutual information $I_P(\hat{G}_c; E)$ vanishes. -/
theorem isEnvironmentInvariant_iff_mutualInfoRV_eq_zero
    [MeasurableSpace Ω] [MeasurableSpace GC] [MeasurableSpace E]
    {gHatC : Ω → GC} {env : Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hC : AEMeasurable gHatC P) (hE : AEMeasurable env P) :
    IsEnvironmentInvariant gHatC env P ↔ mutualInfoRV gHatC env P = 0 := by
  rw [isEnvironmentInvariant_iff]; exact (mutualInfoRV_eq_zero_iff_indepFun hC hE).symm
/-- On finite discrete spaces, environment invariance $\hat{G}_c \perp_P E$ holds if and only if
the real-valued mutual information $(I_P(\hat{G}_c; E))_{\mathbb{R}}$ vanishes. -/
theorem isEnvironmentInvariant_iff_toReal_mutualInfoRV_eq_zero
    [MeasurableSpace Ω] [Finite GC] [Finite E]
    [MeasurableSpace GC] [MeasurableSingletonClass GC]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    {gHatC : Ω → GC} {env : Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hC : AEMeasurable gHatC P) (hE : AEMeasurable env P) :
    IsEnvironmentInvariant gHatC env P ↔ (mutualInfoRV gHatC env P).toReal = 0 := by
  rw [isEnvironmentInvariant_iff_mutualInfoRV_eq_zero hC hE, ENNReal.toReal_eq_zero_iff,
    or_iff_left (mutualInfoRV_ne_top_of_fintype gHatC env P)]
/-- Post-composing an environment-invariant subgraph $\hat{G}_c$ with a measurable classifier
$f_c : \mathrm{GC} \to Y$ preserves environment invariance ($\hat{Y}_c = f_c(\hat{G}_c) \perp_P E$).
-/
theorem IsEnvironmentInvariant.comp_left
    [MeasurableSpace Ω] [MeasurableSpace GC] [MeasurableSpace Y] [MeasurableSpace E]
    {gHatC : Ω → GC} {env : Ω → E} {P : Measure Ω} {fC : GC → Y}
    (hInv : IsEnvironmentInvariant gHatC env P) (hfC : Measurable fC) :
    IsEnvironmentInvariant (fC ∘ gHatC) env P := by
  rw [isEnvironmentInvariant_iff] at hInv ⊢; exact hInv.comp hfC measurable_id
/-- **GALA assistant-model positive sample subset**
$\{ \omega \in \Omega : A(g(\omega)) = y(\omega) \}$ (`main.tex` lines 248 and 485). -/
def galaPositiveSet (A : G → Y) (g : Ω → G) (y : Ω → Y) : Set Ω := {ω | A (g ω) = y ω}
/-- Definitional unfolding of `galaPositiveSet`. -/
lemma galaPositiveSet_def (A : G → Y) (g : Ω → G) (y : Ω → Y) :
    galaPositiveSet A g y = {ω | A (g ω) = y ω} := by rfl
/-- Membership characterization for `galaPositiveSet`. -/
@[simp, grind =] lemma mem_galaPositiveSet_iff (A : G → Y) (g : Ω → G) (y : Ω → Y) (ω : Ω) :
    ω ∈ galaPositiveSet A g y ↔ A (g ω) = y ω := by rfl
/-- **GALA assistant-model negative sample subset**
$\{ \omega \in \Omega : A(g(\omega)) \neq y(\omega) \}$ (`main.tex` lines 249 and 485). -/
def galaNegativeSet (A : G → Y) (g : Ω → G) (y : Ω → Y) : Set Ω := {ω | A (g ω) ≠ y ω}
/-- Definitional unfolding of `galaNegativeSet`. -/
lemma galaNegativeSet_def (A : G → Y) (g : Ω → G) (y : Ω → Y) :
    galaNegativeSet A g y = {ω | A (g ω) ≠ y ω} := by rfl
/-- Membership characterization for `galaNegativeSet`. -/
@[simp, grind =] lemma mem_galaNegativeSet_iff (A : G → Y) (g : Ω → G) (y : Ω → Y) (ω : Ω) :
    ω ∈ galaNegativeSet A g y ↔ A (g ω) ≠ y ω := by rfl
/-- The negative sample subset is the complement of the positive sample subset. -/
theorem galaNegativeSet_eq_compl (A : G → Y) (g : Ω → G) (y : Ω → Y) :
    galaNegativeSet A g y = (galaPositiveSet A g y)ᶜ := by
  rw [galaNegativeSet_def, galaPositiveSet_def]; rfl
/-- The GALA positive and negative sample subsets are disjoint. -/
theorem disjoint_galaPositiveSet_galaNegativeSet (A : G → Y) (g : Ω → G) (y : Ω → Y) :
    Disjoint (galaPositiveSet A g y) (galaNegativeSet A g y) := by
  rw [galaNegativeSet_eq_compl]; exact disjoint_compl_right
/-- The GALA positive and negative sample subsets have empty intersection. -/
theorem galaPositiveSet_inter_galaNegativeSet (A : G → Y) (g : Ω → G) (y : Ω → Y) :
    galaPositiveSet A g y ∩ galaNegativeSet A g y = ∅ := by
  rw [galaNegativeSet_eq_compl]; exact Set.inter_compl_self _
/-- The GALA positive and negative sample subsets partition the sample space $\Omega$. -/
theorem galaPositiveSet_union_galaNegativeSet (A : G → Y) (g : Ω → G) (y : Ω → Y) :
    galaPositiveSet A g y ∪ galaNegativeSet A g y = Set.univ := by
  rw [galaNegativeSet_eq_compl]; exact Set.union_compl_self _
/-- Algorithm 1 Step 2 positive contrastive pair relation (`\label{algo:rig}`, line 354):
samples $\omega, \omega'$ share the same true label $Y$ but have different assistant cluster
predictions $\hat{y}_e$. -/
def IsStep2PositivePair (y : Ω → Y) (yHatE : Ω → E) (ω ω' : Ω) : Prop :=
  y ω' = y ω ∧ yHatE ω' ≠ yHatE ω
/-- Definitional unfolding of `IsStep2PositivePair`. -/
lemma isStep2PositivePair_def (y : Ω → Y) (yHatE : Ω → E) (ω ω' : Ω) :
    IsStep2PositivePair y yHatE ω ω' = (y ω' = y ω ∧ yHatE ω' ≠ yHatE ω) := by rfl
/-- Algorithm 1 Step 2 negative contrastive pair relation (`\label{algo:rig}`, line 355):
samples $\omega, \omega'$ have different true labels $Y$ but share the same assistant cluster
prediction $\hat{y}_e$. -/
def IsStep2NegativePair (y : Ω → Y) (yHatE : Ω → E) (ω ω' : Ω) : Prop :=
  y ω' ≠ y ω ∧ yHatE ω' = yHatE ω
/-- Definitional unfolding of `IsStep2NegativePair`. -/
lemma isStep2NegativePair_def (y : Ω → Y) (yHatE : Ω → E) (ω ω' : Ω) :
    IsStep2NegativePair y yHatE ω ω' = (y ω' ≠ y ω ∧ yHatE ω' = yHatE ω) := by rfl
/-- No pair of samples can simultaneously be a Step 2 positive pair and a Step 2 negative pair. -/
theorem not_isStep2PositivePair_and_isStep2NegativePair
    (y : Ω → Y) (yHatE : Ω → E) (ω ω' : Ω) :
    ¬ (IsStep2PositivePair y yHatE ω ω' ∧ IsStep2NegativePair y yHatE ω ω') := by
  rw [isStep2PositivePair_def, isStep2NegativePair_def]
  exact fun ⟨hpos, hneg⟩ ↦ hneg.1 hpos.1

/-- **CIGA conditional distribution alignment**:
random graph $G'$ has the same joint distribution with $Y$ as $G$ under $P$, so $G'$ is
distributed according to $P(G \mid Y)$ with the same $Y$-marginal. -/
def SameConditionalLawGiven [MeasurableSpace Ω] [MeasurableSpace G] [MeasurableSpace Y]
    (g' g : Ω → G) (y : Ω → Y) (P : Measure Ω) : Prop :=
  P.map (fun ω ↦ (g' ω, y ω)) = P.map (fun ω ↦ (g ω, y ω))
/-- Definitional unfolding of `SameConditionalLawGiven`. -/
lemma sameConditionalLawGiven_def [MeasurableSpace Ω] [MeasurableSpace G] [MeasurableSpace Y]
    (g' g : Ω → G) (y : Ω → Y) (P : Measure Ω) :
    SameConditionalLawGiven g' g y P =
      (P.map (fun ω ↦ (g' ω, y ω)) = P.map (fun ω ↦ (g ω, y ω))) := by rfl
/-- Characterization of `SameConditionalLawGiven`. -/
@[simp, grind =] theorem sameConditionalLawGiven_iff [MeasurableSpace Ω] [MeasurableSpace G]
    [MeasurableSpace Y] (g' g : Ω → G) (y : Ω → Y) (P : Measure Ω) :
    SameConditionalLawGiven g' g y P ↔
      P.map (fun ω ↦ (g' ω, y ω)) = P.map (fun ω ↦ (g ω, y ω)) := by rfl
/-- Reflexivity of `SameConditionalLawGiven`. -/
theorem sameConditionalLawGiven_refl [MeasurableSpace Ω] [MeasurableSpace G]
    [MeasurableSpace Y] (g : Ω → G) (y : Ω → Y) (P : Measure Ω) :
    SameConditionalLawGiven g g y P := by
  rw [sameConditionalLawGiven_iff]

/-- **GALA assistant sampling condition (Eq. 8, lines 242–250)**: assistant classifier
$A : G \to Y$ is measurable, both `{ω | A (g ω) = y ω}` and `{ω | A (g ω) ≠ y ω}` have
positive probability under $P$, $(G^p, Y)$ follows the conditional distribution of $(G, Y)$
given `galaPositiveSet A g y`, and $(G^n, Y)$ follows the conditional distribution of $(G, Y)$
given `galaNegativeSet A g y`. -/
def IsGalaSampled [MeasurableSpace Ω] [MeasurableSpace G] [MeasurableSpace Y]
    (A : G → Y) (g gPos gNeg : Ω → G) (y : Ω → Y) (P : Measure Ω) : Prop :=
  Measurable A ∧
    0 < P (galaPositiveSet A g y) ∧
    0 < P (galaNegativeSet A g y) ∧
    P.map (fun ω ↦ (gPos ω, y ω)) = (P[|galaPositiveSet A g y]).map (fun ω ↦ (g ω, y ω)) ∧
    P.map (fun ω ↦ (gNeg ω, y ω)) = (P[|galaNegativeSet A g y]).map (fun ω ↦ (g ω, y ω))
/-- Definitional unfolding of `IsGalaSampled`. -/
lemma isGalaSampled_def [MeasurableSpace Ω] [MeasurableSpace G] [MeasurableSpace Y]
    (A : G → Y) (g gPos gNeg : Ω → G) (y : Ω → Y) (P : Measure Ω) :
    IsGalaSampled A g gPos gNeg y P =
      (Measurable A ∧
        0 < P (galaPositiveSet A g y) ∧
        0 < P (galaNegativeSet A g y) ∧
        P.map (fun ω ↦ (gPos ω, y ω)) = (P[|galaPositiveSet A g y]).map (fun ω ↦ (g ω, y ω)) ∧
        P.map (fun ω ↦ (gNeg ω, y ω)) = (P[|galaNegativeSet A g y]).map (fun ω ↦ (g ω, y ω))) := by
  rfl
/-- Characterization of `IsGalaSampled`. -/
@[simp, grind =] theorem isGalaSampled_iff [MeasurableSpace Ω] [MeasurableSpace G]
    [MeasurableSpace Y] (A : G → Y) (g gPos gNeg : Ω → G) (y : Ω → Y) (P : Measure Ω) :
    IsGalaSampled A g gPos gNeg y P ↔
      Measurable A ∧
        0 < P (galaPositiveSet A g y) ∧
        0 < P (galaNegativeSet A g y) ∧
        P.map (fun ω ↦ (gPos ω, y ω)) = (P[|galaPositiveSet A g y]).map (fun ω ↦ (g ω, y ω)) ∧
        P.map (fun ω ↦ (gNeg ω, y ω)) = (P[|galaNegativeSet A g y]).map (fun ω ↦ (g ω, y ω)) := by
  rfl

end GraphRationaleAndAssistant

/-! ### Section 2: Constrained Optimization Objectives and PID Comparison (Eqs. 5–8, 10) -/

section ObjectivesAndPIDComparison

section InvariantGNNFormulations

variable {Ω G GC Y E V : Type*}

/-- **Data-processing inequality for the GNN classifier $f_c$ (Eq. (5))**:
post-composing the learned invariant subgraph $h(G)$ with a measurable classifier
$f_c : \mathrm{GC} \to Y$ cannot increase mutual information with the target label $Y$:
$I_P(f_c(h(G)); Y) \le I_P(h(G); Y)$. -/
theorem mutualInfoRV_classifier_le [MeasurableSpace Ω] [MeasurableSpace G] [MeasurableSpace GC]
    [MeasurableSpace Y] {g : Ω → G} {y : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hg : AEMeasurable g P) (hy : AEMeasurable y P)
    {h : G → GC} {fC : GC → Y} (hh : Measurable h) (hfC : Measurable fC) :
    mutualInfoRV (fC ∘ h ∘ g) y P ≤ mutualInfoRV (h ∘ g) y P := by
  simpa only [Function.comp_assoc, Function.id_comp] using
    mutualInfoRV_comp_le (hh.comp_aemeasurable hg) hy hfC measurable_id

/-- **Mutual-information preservation for an injective measurable classifier**:
when $\mathrm{GC}$ is a nonempty standard Borel space and $Y$ is countably separated, any
measurable injective classifier $f_c : \mathrm{GC} \to Y$ preserves full mutual information:
$I_P(f_c(h(G)); Y) = I_P(h(G); Y)$. -/
theorem mutualInfoRV_classifier_eq_of_injective [MeasurableSpace Ω] [MeasurableSpace G]
    [MeasurableSpace GC] [StandardBorelSpace GC] [Nonempty GC]
    [MeasurableSpace Y] [MeasurableSpace.CountablySeparated Y]
    {g : Ω → G} {y : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hg : AEMeasurable g P) (hy : AEMeasurable y P)
    {h : G → GC} {fC : GC → Y} (hh : Measurable h) (hfC : Measurable fC)
    (hfC_inj : Function.Injective fC) :
    mutualInfoRV (fC ∘ h ∘ g) y P = mutualInfoRV (h ∘ g) y P := by
  refine le_antisymm (mutualInfoRV_classifier_le hg hy hh hfC) ?_
  have hEmb : MeasurableEmbedding fC := hfC.measurableEmbedding hfC_inj
  obtain ⟨fInv, hfInv_meas, hfInv_left⟩ :=
    hEmb.exists_measurable_extend measurable_id (fun _ ↦ inferInstance)
  have hcomp : h ∘ g = fInv ∘ (fC ∘ h ∘ g) := by
    ext ω
    exact (congrFun hfInv_left (h (g ω))).symm
  have hfc_hg : AEMeasurable (fC ∘ h ∘ g) P := (hfC.comp hh).comp_aemeasurable hg
  calc mutualInfoRV (h ∘ g) y P
      = mutualInfoRV (fInv ∘ (fC ∘ h ∘ g)) (id ∘ y) P := by rw [← hcomp]; rfl
    _ ≤ mutualInfoRV (fC ∘ h ∘ g) y P :=
        mutualInfoRV_comp_le hfc_hg hy hfInv_meas measurable_id

/-- **Eq. (5) feasible set (`\label{eq:objective}`, lines 222–224)**: pairs `(h, fC)` of
measurable rationale generators $h \in H$ and measurable classifiers $f_c \in F$ producing an
environment-invariant representation $h(G) \perp_P E$. -/
def invariantGNNFeasibleSet [MeasurableSpace Ω] [MeasurableSpace G] [MeasurableSpace GC]
    [MeasurableSpace Y] [MeasurableSpace E] (g : Ω → G) (env : Ω → E) (P : Measure Ω)
    (H : Set (G → GC)) (F : Set (GC → Y)) : Set ((G → GC) × (GC → Y)) :=
  {p ∈ H ×ˢ F | Measurable p.1 ∧ Measurable p.2 ∧ IsEnvironmentInvariant (p.1 ∘ g) env P}
/-- Definitional unfolding of `invariantGNNFeasibleSet`. -/
lemma invariantGNNFeasibleSet_def [MeasurableSpace Ω] [MeasurableSpace G] [MeasurableSpace GC]
    [MeasurableSpace Y] [MeasurableSpace E] (g : Ω → G) (env : Ω → E) (P : Measure Ω)
    (H : Set (G → GC)) (F : Set (GC → Y)) :
    invariantGNNFeasibleSet g env P H F =
      {p ∈ H ×ˢ F | Measurable p.1 ∧ Measurable p.2 ∧
        IsEnvironmentInvariant (p.1 ∘ g) env P} := by rfl
/-- Membership characterization for `invariantGNNFeasibleSet`. -/
@[simp, grind =] lemma mem_invariantGNNFeasibleSet_iff [MeasurableSpace Ω] [MeasurableSpace G]
    [MeasurableSpace GC] [MeasurableSpace Y] [MeasurableSpace E]
    (g : Ω → G) (env : Ω → E) (P : Measure Ω) (H : Set (G → GC)) (F : Set (GC → Y))
    (p : (G → GC) × (GC → Y)) :
    p ∈ invariantGNNFeasibleSet g env P H F ↔
      p.1 ∈ H ∧ p.2 ∈ F ∧ Measurable p.1 ∧ Measurable p.2 ∧ (p.1 ∘ g) ⟂ᵢ[P] env := by
  rw [invariantGNNFeasibleSet_def, Set.mem_sep_iff, Set.mem_prod, isEnvironmentInvariant_iff]
  tauto
/-- **Eq. (5) optimality predicate (`\label{eq:objective}`, lines 222–224)**: `(h, fC)` lies in
`invariantGNNFeasibleSet`, `h` maximizes $I_P(h(G); Y)$ over `invariantGNNFeasibleSet`, and
`fC` maximizes $I_P(f_c(h(G)); Y)$ over measurable classifiers $f_c' \in F$. -/
def IsInvariantGNNOptimal [MeasurableSpace Ω] [MeasurableSpace G] [MeasurableSpace GC]
    [MeasurableSpace Y] [MeasurableSpace E]
    (g : Ω → G) (y : Ω → Y) (env : Ω → E) (P : Measure Ω)
    (H : Set (G → GC)) (F : Set (GC → Y)) (h : G → GC) (fC : GC → Y) : Prop :=
  (h, fC) ∈ invariantGNNFeasibleSet g env P H F ∧
    (∀ p' ∈ invariantGNNFeasibleSet g env P H F,
      mutualInfoRV (p'.1 ∘ g) y P ≤ mutualInfoRV (h ∘ g) y P) ∧
    ∀ fC' ∈ F, Measurable fC' →
      mutualInfoRV (fC' ∘ h ∘ g) y P ≤ mutualInfoRV (fC ∘ h ∘ g) y P
/-- Definitional unfolding of `IsInvariantGNNOptimal`. -/
lemma isInvariantGNNOptimal_def [MeasurableSpace Ω] [MeasurableSpace G] [MeasurableSpace GC]
    [MeasurableSpace Y] [MeasurableSpace E]
    (g : Ω → G) (y : Ω → Y) (env : Ω → E) (P : Measure Ω)
    (H : Set (G → GC)) (F : Set (GC → Y)) (h : G → GC) (fC : GC → Y) :
    IsInvariantGNNOptimal g y env P H F h fC =
      ((h, fC) ∈ invariantGNNFeasibleSet g env P H F ∧
        (∀ p' ∈ invariantGNNFeasibleSet g env P H F,
          mutualInfoRV (p'.1 ∘ g) y P ≤ mutualInfoRV (h ∘ g) y P) ∧
        ∀ fC' ∈ F, Measurable fC' →
          mutualInfoRV (fC' ∘ h ∘ g) y P ≤ mutualInfoRV (fC ∘ h ∘ g) y P) := by rfl
/-- Characterization of `IsInvariantGNNOptimal`. -/
theorem isInvariantGNNOptimal_iff [MeasurableSpace Ω] [MeasurableSpace G] [MeasurableSpace GC]
    [MeasurableSpace Y] [MeasurableSpace E]
    (g : Ω → G) (y : Ω → Y) (env : Ω → E) (P : Measure Ω)
    (H : Set (G → GC)) (F : Set (GC → Y)) (h : G → GC) (fC : GC → Y) :
    IsInvariantGNNOptimal g y env P H F h fC ↔
      (h, fC) ∈ invariantGNNFeasibleSet g env P H F ∧
        (∀ p' ∈ invariantGNNFeasibleSet g env P H F,
          mutualInfoRV (p'.1 ∘ g) y P ≤ mutualInfoRV (h ∘ g) y P) ∧
        ∀ fC' ∈ F, Measurable fC' →
          mutualInfoRV (fC' ∘ h ∘ g) y P ≤ mutualInfoRV (fC ∘ h ∘ g) y P := by rfl
/-- When `IsInvariantGNNOptimal` holds with an injective classifier $f_c$ and $\mathrm{GC}$ is
nonempty standard Borel with $Y$ countably separated, the predicted label mutual information
$I_P(f_c(h(G)); Y)$ coincides with the subgraph mutual information $I_P(h(G); Y)$, connecting the
subgraph-level and classifier-level Eq. (5) formulations. -/
theorem mutualInfoRV_classifier_eq_of_isInvariantGNNOptimal_injective
    [MeasurableSpace Ω] [MeasurableSpace G]
    [MeasurableSpace GC] [StandardBorelSpace GC] [Nonempty GC]
    [MeasurableSpace Y] [MeasurableSpace.CountablySeparated Y] [MeasurableSpace E]
    {g : Ω → G} {y : Ω → Y} {env : Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hg : AEMeasurable g P) (hy : AEMeasurable y P)
    {H : Set (G → GC)} {F : Set (GC → Y)} {h : G → GC} {fC : GC → Y}
    (hOpt : IsInvariantGNNOptimal g y env P H F h fC) (hfC_inj : Function.Injective fC) :
    mutualInfoRV (fC ∘ h ∘ g) y P = mutualInfoRV (h ∘ g) y P := by
  have hfeas := (mem_invariantGNNFeasibleSet_iff g env P H F (h, fC)).1 hOpt.1
  exact mutualInfoRV_classifier_eq_of_injective hg hy hfeas.2.2.1 hfeas.2.2.2.1 hfC_inj
/-- **CIGAv1 subgraph size constraint (Eq. (6), lines 228–233)**:
$h(G) \le G$ and $|\hat{G}_c| = |E(h(G))| \le p_c$ everywhere on $\Omega$. -/
def cigaV1SizeConstraint [Fintype V] (pC : ℕ)
    (h : SimpleGraph V → SimpleGraph V) (g : Ω → SimpleGraph V) : Prop :=
  ∀ ω, h (g ω) ≤ g ω ∧
    let _ := Classical.decRel (h (g ω)).Adj
    (h (g ω)).edgeFinset.card ≤ pC
/-- Definitional unfolding of `cigaV1SizeConstraint`. -/
lemma cigaV1SizeConstraint_def [Fintype V] (pC : ℕ)
    (h : SimpleGraph V → SimpleGraph V) (g : Ω → SimpleGraph V) :
    cigaV1SizeConstraint pC h g =
      (∀ ω, h (g ω) ≤ g ω ∧
        let _ := Classical.decRel (h (g ω)).Adj
        (h (g ω)).edgeFinset.card ≤ pC) := by rfl
/-- Equivalence characterization of `cigaV1SizeConstraint` under arbitrary `Fintype` edge sets. -/
theorem cigaV1SizeConstraint_iff [Fintype V] (pC : ℕ)
    (h : SimpleGraph V → SimpleGraph V) (g : Ω → SimpleGraph V)
    [∀ ω, Fintype (h (g ω)).edgeSet] :
    cigaV1SizeConstraint pC h g ↔ ∀ ω, h (g ω) ≤ g ω ∧ (h (g ω)).edgeFinset.card ≤ pC := by
  rw [cigaV1SizeConstraint_def]
  refine forall_congr' fun ω ↦ and_congr_right fun _ ↦ ?_
  dsimp only
  have heq : @SimpleGraph.edgeFinset V (h (g ω))
      (@SimpleGraph.fintypeEdgeSet V (h (g ω)) _ (Classical.decRel _)) =
      (h (g ω)).edgeFinset := by
    ext e; simp [mem_edgeFinset]
  rw [heq]
/-- Concrete `Fin 3` witness for `cigaV1SizeConstraint`: extracting `G ⊓ causalEdgeFin3` always
satisfies the unit edge-count constraint `cigaV1SizeConstraint 1`. -/
theorem cigaV1SizeConstraint_inf_causalEdgeFin3 (g : Ω → SimpleGraph (Fin 3)) :
    cigaV1SizeConstraint 1 (fun G ↦ G ⊓ causalEdgeFin3) g := by
  intro ω
  refine ⟨inf_le_left, ?_⟩
  let _ := Classical.decRel (g ω ⊓ causalEdgeFin3).Adj
  have hsub : (g ω ⊓ causalEdgeFin3).edgeFinset ⊆ ({s(0, 1)} : Finset (Sym2 (Fin 3))) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet] at he
      have hadj : causalEdgeFin3.Adj u v := he.2
      rw [causalEdgeFin3_adj] at hadj
      rw [Finset.mem_singleton]
      rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
/-- **CIGAv1 inner argmax constraint set (Eq. (6), lines 228–233)**:
rationale generators $h \in H$ satisfying `cigaV1SizeConstraint pC h g` with
`SameConditionalLawGiven g' g y P` and maximizing $I_P(h(G); h(G') \mid Y)$. -/
def cigaV1InnerArgmaxSet [MeasurableSpace Ω] [MeasurableSpace Y] [Fintype V]
    (pC : ℕ) (g g' : Ω → SimpleGraph V) (y : Ω → Y) (P : Measure Ω) [IsProbabilityMeasure P]
    [MeasurableSpace (SimpleGraph V)] [StandardBorelSpace (SimpleGraph V)]
    (H : Set (SimpleGraph V → SimpleGraph V)) : Set (SimpleGraph V → SimpleGraph V) :=
  {h ∈ H | Measurable h ∧ cigaV1SizeConstraint pC h g ∧ SameConditionalLawGiven g' g y P ∧
    ∀ h' ∈ H, Measurable h' → cigaV1SizeConstraint pC h' g →
      condMutualInfoRV (h' ∘ g) (h' ∘ g') y P ≤ condMutualInfoRV (h ∘ g) (h ∘ g') y P}
/-- Definitional unfolding of `cigaV1InnerArgmaxSet`. -/
lemma cigaV1InnerArgmaxSet_def [MeasurableSpace Ω] [MeasurableSpace Y] [Fintype V]
    (pC : ℕ) (g g' : Ω → SimpleGraph V) (y : Ω → Y) (P : Measure Ω) [IsProbabilityMeasure P]
    [MeasurableSpace (SimpleGraph V)] [StandardBorelSpace (SimpleGraph V)]
    (H : Set (SimpleGraph V → SimpleGraph V)) :
    cigaV1InnerArgmaxSet pC g g' y P H =
      {h ∈ H | Measurable h ∧ cigaV1SizeConstraint pC h g ∧ SameConditionalLawGiven g' g y P ∧
        ∀ h' ∈ H, Measurable h' → cigaV1SizeConstraint pC h' g →
          condMutualInfoRV (h' ∘ g) (h' ∘ g') y P ≤ condMutualInfoRV (h ∘ g) (h ∘ g') y P} := by
  rfl
/-- Membership characterization for `cigaV1InnerArgmaxSet`. -/
@[simp, grind =] lemma mem_cigaV1InnerArgmaxSet_iff [MeasurableSpace Ω] [MeasurableSpace Y]
    [Fintype V] (pC : ℕ) (g g' : Ω → SimpleGraph V) (y : Ω → Y) (P : Measure Ω)
    [IsProbabilityMeasure P] [MeasurableSpace (SimpleGraph V)] [StandardBorelSpace (SimpleGraph V)]
    (H : Set (SimpleGraph V → SimpleGraph V)) (h : SimpleGraph V → SimpleGraph V) :
    h ∈ cigaV1InnerArgmaxSet pC g g' y P H ↔
      h ∈ H ∧ Measurable h ∧ cigaV1SizeConstraint pC h g ∧ SameConditionalLawGiven g' g y P ∧
        ∀ h' ∈ H, Measurable h' → cigaV1SizeConstraint pC h' g →
          condMutualInfoRV (h' ∘ g) (h' ∘ g') y P ≤ condMutualInfoRV (h ∘ g) (h ∘ g') y P := by
  rw [cigaV1InnerArgmaxSet_def]; rfl
/-- **CIGAv1 optimality predicate (Eq. (6), lines 228–233)**: $h$ lies in
`cigaV1InnerArgmaxSet`, $f_c \in F$ is measurable, $h$ maximizes $I_P(h(G); Y)$ over
`cigaV1InnerArgmaxSet`, and $f_c$ maximizes $I_P(f_c(h(G)); Y)$ over measurable classifiers
$f_c' \in F$. -/
def IsCigaV1Optimal [MeasurableSpace Ω] [MeasurableSpace Y] [Fintype V]
    (pC : ℕ) (g g' : Ω → SimpleGraph V) (y : Ω → Y) (P : Measure Ω) [IsProbabilityMeasure P]
    [MeasurableSpace (SimpleGraph V)] [StandardBorelSpace (SimpleGraph V)]
    (H : Set (SimpleGraph V → SimpleGraph V)) (F : Set (SimpleGraph V → Y))
    (h : SimpleGraph V → SimpleGraph V) (fC : SimpleGraph V → Y) : Prop :=
  h ∈ cigaV1InnerArgmaxSet pC g g' y P H ∧ fC ∈ F ∧ Measurable fC ∧
    (∀ h' ∈ cigaV1InnerArgmaxSet pC g g' y P H,
      mutualInfoRV (h' ∘ g) y P ≤ mutualInfoRV (h ∘ g) y P) ∧
    ∀ fC' ∈ F, Measurable fC' →
      mutualInfoRV (fC' ∘ h ∘ g) y P ≤ mutualInfoRV (fC ∘ h ∘ g) y P
/-- Definitional unfolding of `IsCigaV1Optimal`. -/
lemma isCigaV1Optimal_def [MeasurableSpace Ω] [MeasurableSpace Y] [Fintype V]
    (pC : ℕ) (g g' : Ω → SimpleGraph V) (y : Ω → Y) (P : Measure Ω) [IsProbabilityMeasure P]
    [MeasurableSpace (SimpleGraph V)] [StandardBorelSpace (SimpleGraph V)]
    (H : Set (SimpleGraph V → SimpleGraph V)) (F : Set (SimpleGraph V → Y))
    (h : SimpleGraph V → SimpleGraph V) (fC : SimpleGraph V → Y) :
    IsCigaV1Optimal pC g g' y P H F h fC =
      (h ∈ cigaV1InnerArgmaxSet pC g g' y P H ∧ fC ∈ F ∧ Measurable fC ∧
        (∀ h' ∈ cigaV1InnerArgmaxSet pC g g' y P H,
          mutualInfoRV (h' ∘ g) y P ≤ mutualInfoRV (h ∘ g) y P) ∧
        ∀ fC' ∈ F, Measurable fC' →
          mutualInfoRV (fC' ∘ h ∘ g) y P ≤ mutualInfoRV (fC ∘ h ∘ g) y P) := by rfl
/-- Characterization of `IsCigaV1Optimal`. -/
theorem isCigaV1Optimal_iff [MeasurableSpace Ω] [MeasurableSpace Y] [Fintype V]
    (pC : ℕ) (g g' : Ω → SimpleGraph V) (y : Ω → Y) (P : Measure Ω) [IsProbabilityMeasure P]
    [MeasurableSpace (SimpleGraph V)] [StandardBorelSpace (SimpleGraph V)]
    (H : Set (SimpleGraph V → SimpleGraph V)) (F : Set (SimpleGraph V → Y))
    (h : SimpleGraph V → SimpleGraph V) (fC : SimpleGraph V → Y) :
    IsCigaV1Optimal pC g g' y P H F h fC ↔
      h ∈ cigaV1InnerArgmaxSet pC g g' y P H ∧ fC ∈ F ∧ Measurable fC ∧
        (∀ h' ∈ cigaV1InnerArgmaxSet pC g g' y P H,
          mutualInfoRV (h' ∘ g) y P ≤ mutualInfoRV (h ∘ g) y P) ∧
        ∀ fC' ∈ F, Measurable fC' →
          mutualInfoRV (fC' ∘ h ∘ g) y P ≤ mutualInfoRV (fC ∘ h ∘ g) y P := by rfl

end InvariantGNNFormulations

section JointLawMIHelpers

private lemma mutualInfoRV_coordY_coordA_jointLaw
    {Ω Y GC GS : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace GC]
    [MeasurableSpace GS] {y : Ω → Y} {gHatC : Ω → GC} {gHatS : Ω → GS} {P : Measure Ω}
    (hy : AEMeasurable y P) (hC : AEMeasurable gHatC P) (hS : AEMeasurable gHatS P) :
    mutualInfoRV coordY coordA (jointLaw y gHatC gHatS P) = mutualInfoRV y gHatC P := by
  rw [mutualInfoRV_def, mutualInfoRV_def, jointLaw_def,
    AEMeasurable.map_map_of_aemeasurable
      (measurable_coordY.prodMk measurable_coordA).aemeasurable (hy.prodMk (hC.prodMk hS))]
  rfl

private lemma mutualInfoRV_coordY_coordB_jointLaw
    {Ω Y GC GS : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace GC]
    [MeasurableSpace GS] {y : Ω → Y} {gHatC : Ω → GC} {gHatS : Ω → GS} {P : Measure Ω}
    (hy : AEMeasurable y P) (hC : AEMeasurable gHatC P) (hS : AEMeasurable gHatS P) :
    mutualInfoRV coordY coordB (jointLaw y gHatC gHatS P) = mutualInfoRV y gHatS P := by
  rw [mutualInfoRV_def, mutualInfoRV_def, jointLaw_def,
    AEMeasurable.map_map_of_aemeasurable
      (measurable_coordY.prodMk measurable_coordB).aemeasurable (hy.prodMk (hC.prodMk hS))]
  rfl

end JointLawMIHelpers

section CigaV2AndGalaDefs

variable {Ω G GC GS Y : Type*} [MeasurableSpace Ω]
  [MeasurableSpace Y] [MeasurableSpace GC] [MeasurableSpace GS]
/-- **CIGAv2 mutual-information objective (Eq. (7))**:
$\mathcal{J}_{\mathrm{CIGAv2}}(P) = I_P(Y; \hat{G}_c) + I_P(Y; \hat{G}_s)$. -/
def cigaV2Objective (P : Measure (Y × GC × GS)) : ℝ :=
  (mutualInfoRV coordY coordA P).toReal + (mutualInfoRV coordY coordB P).toReal
/-- Definitional unfolding of `cigaV2Objective`. -/
lemma cigaV2Objective_def (P : Measure (Y × GC × GS)) :
    cigaV2Objective P =
      (mutualInfoRV coordY coordA P).toReal + (mutualInfoRV coordY coordB P).toReal := by rfl
/-- Random-variable interface for the CIGAv2 objective
$I_P(y; \hat{g}_c) + I_P(y; \hat{g}_s)$ (Eq. (7)). -/
def cigaV2ObjectiveRV (y : Ω → Y) (gHatC : Ω → GC) (gHatS : Ω → GS) (P : Measure Ω) : ℝ :=
  cigaV2Objective (jointLaw y gHatC gHatS P)
/-- Definitional unfolding of `cigaV2ObjectiveRV`. -/
lemma cigaV2ObjectiveRV_def (y : Ω → Y) (gHatC : Ω → GC) (gHatS : Ω → GS) (P : Measure Ω) :
    cigaV2ObjectiveRV y gHatC gHatS P = cigaV2Objective (jointLaw y gHatC gHatS P) := by rfl
/-- Expansion of `cigaV2ObjectiveRV` into random-variable mutual informations. -/
theorem cigaV2ObjectiveRV_eq_add {y : Ω → Y} {gHatC : Ω → GC} {gHatS : Ω → GS} {P : Measure Ω}
    (hy : AEMeasurable y P) (hC : AEMeasurable gHatC P) (hS : AEMeasurable gHatS P) :
    cigaV2ObjectiveRV y gHatC gHatS P =
      (mutualInfoRV y gHatC P).toReal + (mutualInfoRV y gHatS P).toReal := by
  rw [cigaV2ObjectiveRV_def, cigaV2Objective_def,
    mutualInfoRV_coordY_coordA_jointLaw hy hC hS, mutualInfoRV_coordY_coordB_jointLaw hy hC hS]
/-- The CIGAv2 objective is always nonnegative. -/
theorem cigaV2Objective_nonneg (P : Measure (Y × GC × GS)) :
    0 ≤ cigaV2Objective P := by
  rw [cigaV2Objective_def]; exact add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
/-- Random-variable nonnegativity of the CIGAv2 objective. -/
theorem cigaV2ObjectiveRV_nonneg (y : Ω → Y) (gHatC : Ω → GC) (gHatS : Ω → GS) (P : Measure Ω) :
    0 ≤ cigaV2ObjectiveRV y gHatC gHatS P :=
  cigaV2Objective_nonneg (jointLaw y gHatC gHatS P)
/-- **CIGAv2 information dominance constraint (Eq. (7))**:
$I_P(Y; \hat{G}_s) \le I_P(Y; \hat{G}_c)$ in `ℝ≥0∞`. -/
def cigaV2DominanceConstraint (P : Measure (Y × GC × GS)) : Prop :=
  mutualInfoRV coordY coordB P ≤ mutualInfoRV coordY coordA P
/-- Definitional unfolding of `cigaV2DominanceConstraint`. -/
lemma cigaV2DominanceConstraint_def (P : Measure (Y × GC × GS)) :
    cigaV2DominanceConstraint P =
      (mutualInfoRV coordY coordB P ≤ mutualInfoRV coordY coordA P) := by rfl
/-- When both marginal mutual informations are finite, `cigaV2DominanceConstraint P` is
equivalent to the real-valued inequality
$(I_P(Y; \hat{G}_s))_{\mathbb{R}} \le (I_P(Y; \hat{G}_c))_{\mathbb{R}}$. -/
theorem cigaV2DominanceConstraint_iff_toReal_le (P : Measure (Y × GC × GS))
    (hA_fin : mutualInfoRV coordY coordA P ≠ ∞)
    (hB_fin : mutualInfoRV coordY coordB P ≠ ∞) :
    cigaV2DominanceConstraint P ↔
      (mutualInfoRV coordY coordB P).toReal ≤ (mutualInfoRV coordY coordA P).toReal := by
  rw [cigaV2DominanceConstraint_def, ENNReal.toReal_le_toReal hB_fin hA_fin]
/-- Random-variable interface for the CIGAv2 dominance constraint
$I_P(y; \hat{g}_s) \le I_P(y; \hat{g}_c)$ (Eq. (7)). -/
def cigaV2DominanceConstraintRV (y : Ω → Y) (gHatC : Ω → GC) (gHatS : Ω → GS)
    (P : Measure Ω) : Prop :=
  cigaV2DominanceConstraint (jointLaw y gHatC gHatS P)
/-- Definitional unfolding of `cigaV2DominanceConstraintRV`. -/
lemma cigaV2DominanceConstraintRV_def (y : Ω → Y) (gHatC : Ω → GC) (gHatS : Ω → GS)
    (P : Measure Ω) :
    cigaV2DominanceConstraintRV y gHatC gHatS P =
      cigaV2DominanceConstraint (jointLaw y gHatC gHatS P) := by rfl
/-- Characterization of `cigaV2DominanceConstraintRV` directly as a mutual information inequality
in `ℝ≥0∞`. -/
theorem cigaV2DominanceConstraintRV_iff_le
    (y : Ω → Y) (gHatC : Ω → GC) (gHatS : Ω → GS) (P : Measure Ω)
    (hy : AEMeasurable y P) (hC : AEMeasurable gHatC P)
    (hS : AEMeasurable gHatS P) :
    cigaV2DominanceConstraintRV y gHatC gHatS P ↔
      mutualInfoRV y gHatS P ≤ mutualInfoRV y gHatC P := by
  rw [cigaV2DominanceConstraintRV_def, cigaV2DominanceConstraint_def,
    mutualInfoRV_coordY_coordA_jointLaw hy hC hS, mutualInfoRV_coordY_coordB_jointLaw hy hC hS]
/-- **CIGAv2 inner argmax constraint set (Eq. (7), lines 234–239)**:
measurable subgraph selectors $h \in H$ with $h(G) \le G$, conditional-law alignment
`SameConditionalLawGiven g' g y P`, and maximizing $I_P(h(G); h(G') \mid Y)$. -/
def cigaV2InnerArgmaxSet [MeasurableSpace G] [StandardBorelSpace G] [Nonempty G] [PartialOrder G]
    (g g' : Ω → G) (y : Ω → Y) (P : Measure Ω) [IsProbabilityMeasure P]
    (H : Set (G → G)) : Set (G → G) :=
  {h ∈ H | Measurable h ∧ (∀ ω, h (g ω) ≤ g ω) ∧ SameConditionalLawGiven g' g y P ∧
    ∀ h' ∈ H, Measurable h' → (∀ ω, h' (g ω) ≤ g ω) →
      condMutualInfoRV (h' ∘ g) (h' ∘ g') y P ≤ condMutualInfoRV (h ∘ g) (h ∘ g') y P}
/-- Definitional unfolding of `cigaV2InnerArgmaxSet`. -/
lemma cigaV2InnerArgmaxSet_def [MeasurableSpace G] [StandardBorelSpace G] [Nonempty G]
    [PartialOrder G] (g g' : Ω → G) (y : Ω → Y) (P : Measure Ω) [IsProbabilityMeasure P]
    (H : Set (G → G)) :
    cigaV2InnerArgmaxSet g g' y P H =
      {h ∈ H | Measurable h ∧ (∀ ω, h (g ω) ≤ g ω) ∧ SameConditionalLawGiven g' g y P ∧
        ∀ h' ∈ H, Measurable h' → (∀ ω, h' (g ω) ≤ g ω) →
          condMutualInfoRV (h' ∘ g) (h' ∘ g') y P ≤ condMutualInfoRV (h ∘ g) (h ∘ g') y P} := by
  rfl
/-- Membership characterization for `cigaV2InnerArgmaxSet`. -/
@[simp, grind =] lemma mem_cigaV2InnerArgmaxSet_iff [MeasurableSpace G] [StandardBorelSpace G]
    [Nonempty G] [PartialOrder G] (g g' : Ω → G) (y : Ω → Y) (P : Measure Ω)
    [IsProbabilityMeasure P] (H : Set (G → G)) (h : G → G) :
    h ∈ cigaV2InnerArgmaxSet g g' y P H ↔
      h ∈ H ∧ Measurable h ∧ (∀ ω, h (g ω) ≤ g ω) ∧ SameConditionalLawGiven g' g y P ∧
        ∀ h' ∈ H, Measurable h' → (∀ ω, h' (g ω) ≤ g ω) →
          condMutualInfoRV (h' ∘ g) (h' ∘ g') y P ≤ condMutualInfoRV (h ∘ g) (h ∘ g') y P := by
  rw [cigaV2InnerArgmaxSet_def]; rfl
/-- **CIGAv2 feasible set (Eq. (7), lines 234–239)**: rationale selectors
$h : G \to G$ in `cigaV2InnerArgmaxSet` with finite marginal mutual informations satisfying
the dominance constraint $I_P(Y; G \setminus h(G)) \le I_P(Y; h(G))$. -/
def cigaV2FeasibleSet [MeasurableSpace G] [StandardBorelSpace G] [Nonempty G] [PartialOrder G]
    [SDiff G] (g g' : Ω → G) (y : Ω → Y) (P : Measure Ω) [IsProbabilityMeasure P]
    (H : Set (G → G)) : Set (G → G) :=
  {h ∈ cigaV2InnerArgmaxSet g g' y P H |
    AEMeasurable y P ∧ AEMeasurable g P ∧ AEMeasurable (fun ω ↦ g ω \ h (g ω)) P ∧
      mutualInfoRV y (h ∘ g) P ≠ ∞ ∧ mutualInfoRV y (fun ω ↦ g ω \ h (g ω)) P ≠ ∞ ∧
      cigaV2DominanceConstraintRV y (h ∘ g) (fun ω ↦ g ω \ h (g ω)) P}
/-- Definitional unfolding of `cigaV2FeasibleSet`. -/
lemma cigaV2FeasibleSet_def [MeasurableSpace G] [StandardBorelSpace G] [Nonempty G]
    [PartialOrder G] [SDiff G] (g g' : Ω → G) (y : Ω → Y) (P : Measure Ω)
    [IsProbabilityMeasure P] (H : Set (G → G)) :
    cigaV2FeasibleSet g g' y P H =
      {h ∈ cigaV2InnerArgmaxSet g g' y P H |
        AEMeasurable y P ∧ AEMeasurable g P ∧ AEMeasurable (fun ω ↦ g ω \ h (g ω)) P ∧
          mutualInfoRV y (h ∘ g) P ≠ ∞ ∧ mutualInfoRV y (fun ω ↦ g ω \ h (g ω)) P ≠ ∞ ∧
          cigaV2DominanceConstraintRV y (h ∘ g) (fun ω ↦ g ω \ h (g ω)) P} := by rfl
/-- Membership characterization for `cigaV2FeasibleSet`. -/
@[simp, grind =] lemma mem_cigaV2FeasibleSet_iff [MeasurableSpace G] [StandardBorelSpace G]
    [Nonempty G] [PartialOrder G] [SDiff G] (g g' : Ω → G) (y : Ω → Y) (P : Measure Ω)
    [IsProbabilityMeasure P] (H : Set (G → G)) (h : G → G) :
    h ∈ cigaV2FeasibleSet g g' y P H ↔
      h ∈ cigaV2InnerArgmaxSet g g' y P H ∧
        AEMeasurable y P ∧ AEMeasurable g P ∧ AEMeasurable (fun ω ↦ g ω \ h (g ω)) P ∧
        mutualInfoRV y (h ∘ g) P ≠ ∞ ∧ mutualInfoRV y (fun ω ↦ g ω \ h (g ω)) P ≠ ∞ ∧
        cigaV2DominanceConstraintRV y (h ∘ g) (fun ω ↦ g ω \ h (g ω)) P := by
  rw [cigaV2FeasibleSet_def]; rfl
/-- **CIGAv2 optimality predicate (Eq. (7), lines 234–239)**: $h$ lies in
`cigaV2FeasibleSet` and maximizes $I_P(Y; \hat{G}_c) + I_P(Y; \hat{G}_s)$, while $f_c \in F$ is
a measurable optimal classifier given $h$. -/
def IsCigaV2Optimal [MeasurableSpace G] [StandardBorelSpace G] [Nonempty G] [PartialOrder G]
    [SDiff G] (g g' : Ω → G) (y : Ω → Y) (P : Measure Ω) [IsProbabilityMeasure P]
    (H : Set (G → G)) (F : Set (G → Y)) (h : G → G) (fC : G → Y) : Prop :=
  h ∈ cigaV2FeasibleSet g g' y P H ∧ fC ∈ F ∧ Measurable fC ∧
    (∀ fC' ∈ F, Measurable fC' →
      mutualInfoRV (fC' ∘ h ∘ g) y P ≤ mutualInfoRV (fC ∘ h ∘ g) y P) ∧
    ∀ h' ∈ cigaV2FeasibleSet g g' y P H,
      cigaV2ObjectiveRV y (h' ∘ g) (fun ω ↦ g ω \ h' (g ω)) P ≤
        cigaV2ObjectiveRV y (h ∘ g) (fun ω ↦ g ω \ h (g ω)) P
/-- Definitional unfolding of `IsCigaV2Optimal`. -/
lemma isCigaV2Optimal_def [MeasurableSpace G] [StandardBorelSpace G] [Nonempty G]
    [PartialOrder G] [SDiff G] (g g' : Ω → G) (y : Ω → Y) (P : Measure Ω)
    [IsProbabilityMeasure P] (H : Set (G → G)) (F : Set (G → Y))
    (h : G → G) (fC : G → Y) :
    IsCigaV2Optimal g g' y P H F h fC =
      (h ∈ cigaV2FeasibleSet g g' y P H ∧ fC ∈ F ∧ Measurable fC ∧
        (∀ fC' ∈ F, Measurable fC' →
          mutualInfoRV (fC' ∘ h ∘ g) y P ≤ mutualInfoRV (fC ∘ h ∘ g) y P) ∧
        ∀ h' ∈ cigaV2FeasibleSet g g' y P H,
          cigaV2ObjectiveRV y (h' ∘ g) (fun ω ↦ g ω \ h' (g ω)) P ≤
            cigaV2ObjectiveRV y (h ∘ g) (fun ω ↦ g ω \ h (g ω)) P) := by rfl
/-- Characterization of `IsCigaV2Optimal`. -/
theorem isCigaV2Optimal_iff [MeasurableSpace G] [StandardBorelSpace G] [Nonempty G]
    [PartialOrder G] [SDiff G] (g g' : Ω → G) (y : Ω → Y) (P : Measure Ω)
    [IsProbabilityMeasure P] (H : Set (G → G)) (F : Set (G → Y))
    (h : G → G) (fC : G → Y) :
    IsCigaV2Optimal g g' y P H F h fC ↔
      h ∈ cigaV2FeasibleSet g g' y P H ∧ fC ∈ F ∧ Measurable fC ∧
        (∀ fC' ∈ F, Measurable fC' →
          mutualInfoRV (fC' ∘ h ∘ g) y P ≤ mutualInfoRV (fC ∘ h ∘ g) y P) ∧
        ∀ h' ∈ cigaV2FeasibleSet g g' y P H,
          cigaV2ObjectiveRV y (h' ∘ g) (fun ω ↦ g ω \ h' (g ω)) P ≤
            cigaV2ObjectiveRV y (h ∘ g) (fun ω ↦ g ω \ h (g ω)) P := by rfl
/-- **GALA inner argmax constraint set (Eq. 8, lines 242–250)**: measurable subgraph selectors
$h \in H$ with $h(G) \le G$, assistant sampling condition `IsGalaSampled A g gPos gNeg y P`, and
maximizing $I_P(h(G^p); h(G^n) \mid Y)$. -/
def galaInnerArgmaxSet [MeasurableSpace G] [StandardBorelSpace G] [Nonempty G] [PartialOrder G]
    (A : G → Y) (g gPos gNeg : Ω → G) (y : Ω → Y) (P : Measure Ω) [IsProbabilityMeasure P]
    (H : Set (G → G)) : Set (G → G) :=
  {h ∈ H | Measurable h ∧ (∀ ω, h (g ω) ≤ g ω) ∧ IsGalaSampled A g gPos gNeg y P ∧
    ∀ h' ∈ H, Measurable h' → (∀ ω, h' (g ω) ≤ g ω) →
      condMutualInfoRV (h' ∘ gPos) (h' ∘ gNeg) y P ≤ condMutualInfoRV (h ∘ gPos) (h ∘ gNeg) y P}
/-- Definitional unfolding of `galaInnerArgmaxSet`. -/
lemma galaInnerArgmaxSet_def [MeasurableSpace G] [StandardBorelSpace G] [Nonempty G]
    [PartialOrder G] (A : G → Y) (g gPos gNeg : Ω → G) (y : Ω → Y) (P : Measure Ω)
    [IsProbabilityMeasure P] (H : Set (G → G)) :
    galaInnerArgmaxSet A g gPos gNeg y P H =
      {h ∈ H | Measurable h ∧ (∀ ω, h (g ω) ≤ g ω) ∧ IsGalaSampled A g gPos gNeg y P ∧
        ∀ h' ∈ H, Measurable h' → (∀ ω, h' (g ω) ≤ g ω) →
          condMutualInfoRV (h' ∘ gPos) (h' ∘ gNeg) y P ≤
            condMutualInfoRV (h ∘ gPos) (h ∘ gNeg) y P} := by rfl
/-- Membership characterization for `galaInnerArgmaxSet`. -/
@[simp, grind =] lemma mem_galaInnerArgmaxSet_iff [MeasurableSpace G] [StandardBorelSpace G]
    [Nonempty G] [PartialOrder G] (A : G → Y) (g gPos gNeg : Ω → G) (y : Ω → Y) (P : Measure Ω)
    [IsProbabilityMeasure P] (H : Set (G → G)) (h : G → G) :
    h ∈ galaInnerArgmaxSet A g gPos gNeg y P H ↔
      h ∈ H ∧ Measurable h ∧ (∀ ω, h (g ω) ≤ g ω) ∧ IsGalaSampled A g gPos gNeg y P ∧
        ∀ h' ∈ H, Measurable h' → (∀ ω, h' (g ω) ≤ g ω) →
          condMutualInfoRV (h' ∘ gPos) (h' ∘ gNeg) y P ≤
            condMutualInfoRV (h ∘ gPos) (h ∘ gNeg) y P := by
  rw [galaInnerArgmaxSet_def]; rfl
/-- **GALA inner optimality predicate (Eq. 8, lines 242–250)**:
$h \in \arg\max I_P(\hat{G}_c^p; \hat{G}_c^n \mid Y)$. -/
def IsGalaInnerOptimal [MeasurableSpace G] [StandardBorelSpace G] [Nonempty G] [PartialOrder G]
    (A : G → Y) (g gPos gNeg : Ω → G) (y : Ω → Y) (P : Measure Ω) [IsProbabilityMeasure P]
    (H : Set (G → G)) (h : G → G) : Prop :=
  h ∈ galaInnerArgmaxSet A g gPos gNeg y P H
/-- Definitional unfolding of `IsGalaInnerOptimal`. -/
lemma isGalaInnerOptimal_def [MeasurableSpace G] [StandardBorelSpace G] [Nonempty G]
    [PartialOrder G] (A : G → Y) (g gPos gNeg : Ω → G) (y : Ω → Y) (P : Measure Ω)
    [IsProbabilityMeasure P] (H : Set (G → G)) (h : G → G) :
    IsGalaInnerOptimal A g gPos gNeg y P H h =
      (h ∈ galaInnerArgmaxSet A g gPos gNeg y P H) := by rfl
/-- Characterization of `IsGalaInnerOptimal`. -/
@[simp, grind =] theorem isGalaInnerOptimal_iff [MeasurableSpace G] [StandardBorelSpace G]
    [Nonempty G] [PartialOrder G] (A : G → Y) (g gPos gNeg : Ω → G) (y : Ω → Y) (P : Measure Ω)
    [IsProbabilityMeasure P] (H : Set (G → G)) (h : G → G) :
    IsGalaInnerOptimal A g gPos gNeg y P H h ↔
      h ∈ galaInnerArgmaxSet A g gPos gNeg y P H := by
  rw [isGalaInnerOptimal_def]

end CigaV2AndGalaDefs

section RigDefsAndComparison

section GeneralRIGComparison

variable {Ω Y GC GS : Type*} [MeasurableSpace Ω]
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
  [MeasurableSpace GC] [StandardBorelSpace GC] [Nonempty GC]
  [MeasurableSpace GS]
/-- **Proposed Optimization 1 (`\label{propopt2}`, Eq. (10) `\label{eq:rgala}`, RIG objective)**:
$\mathcal{J}_{\mathrm{RIG}}(P) = I_P(Y; \hat{G}_c) + \mathrm{Red}_P(Y : \hat{G}_c, \hat{G}_s)$. -/
def rigObjective (P : Measure (Y × GC × GS)) : ℝ :=
  (mutualInfoRV coordY coordA P).toReal + brojaRedundantInfo P
/-- Definitional unfolding of `rigObjective`. -/
lemma rigObjective_def (P : Measure (Y × GC × GS)) :
    rigObjective P = (mutualInfoRV coordY coordA P).toReal + brojaRedundantInfo P := by rfl
/-- Random-variable interface for the RIG objective
$I_P(y; \hat{g}_c) + \mathrm{Red}_P(y : \hat{g}_c, \hat{g}_s)$
(Proposed Optimization 1 `\label{propopt2}`, Eq. (10) `\label{eq:rgala}`). -/
def rigObjectiveRV (y : Ω → Y) (gHatC : Ω → GC) (gHatS : Ω → GS) (P : Measure Ω) : ℝ :=
  rigObjective (jointLaw y gHatC gHatS P)
/-- Definitional unfolding of `rigObjectiveRV`. -/
lemma rigObjectiveRV_def (y : Ω → Y) (gHatC : Ω → GC) (gHatS : Ω → GS) (P : Measure Ω) :
    rigObjectiveRV y gHatC gHatS P = rigObjective (jointLaw y gHatC gHatS P) := by rfl
/-- Expansion of `rigObjectiveRV` in terms of `mutualInfoRV` and `brojaRedundantInfoRV`. -/
theorem rigObjectiveRV_eq_add {y : Ω → Y} {gHatC : Ω → GC} {gHatS : Ω → GS} {P : Measure Ω}
    (hy : AEMeasurable y P) (hC : AEMeasurable gHatC P) (hS : AEMeasurable gHatS P) :
    rigObjectiveRV y gHatC gHatS P =
      (mutualInfoRV y gHatC P).toReal + brojaRedundantInfoRV y gHatC gHatS P := by
  rw [rigObjectiveRV_def, rigObjective_def, brojaRedundantInfoRV_def,
    mutualInfoRV_coordY_coordA_jointLaw hy hC hS]
/-- **PID decomposition of the RIG objective (`\label{propopt2}`, Eq. (10))**:
$I_P(Y; \hat{G}_c) + \mathrm{Red}_P(Y : \hat{G}_c, \hat{G}_s) =
\mathrm{Uni}_P(Y : \hat{G}_c \mid \hat{G}_s) + 2\,\mathrm{Red}_P(Y : \hat{G}_c, \hat{G}_s)$. -/
theorem rigObjective_eq_two_mul_redundant_add_unique (P : Measure (Y × GC × GS)) :
    rigObjective P = brojaUniqueInfo P + 2 * brojaRedundantInfo P := by
  rw [rigObjective_def, toReal_mutualInfoRV_coordY_coordA_eq]; ring

section WithStandardBorelGS

variable [StandardBorelSpace GS] [Nonempty GS]
/-- Standard-Borel nonnegativity of the RIG objective when $I_P(Y; \hat{G}_c) < \infty$. -/
theorem rigObjective_nonneg_of_ne_top (P : Measure (Y × GC × GS)) [IsProbabilityMeasure P]
    (hA_fin : mutualInfoRV coordY coordA P ≠ ∞) : 0 ≤ rigObjective P := by
  rw [rigObjective_def]
  exact add_nonneg ENNReal.toReal_nonneg (brojaRedundantInfo_nonneg P hA_fin)
/-- Random-variable standard-Borel nonnegativity of the RIG objective when
$I_P(y; \hat{g}_c) < \infty$. -/
theorem rigObjectiveRV_nonneg_of_ne_top {y : Ω → Y} {gHatC : Ω → GC} {gHatS : Ω → GS}
    {P : Measure Ω} [IsProbabilityMeasure P] (hy : AEMeasurable y P) (hC : AEMeasurable gHatC P)
    (hS : AEMeasurable gHatS P) (hA_fin : mutualInfoRV y gHatC P ≠ ∞) :
    0 ≤ rigObjectiveRV y gHatC gHatS P := by
  rw [rigObjectiveRV_def]
  exact rigObjective_nonneg_of_ne_top (jointLaw y gHatC gHatS P)
    ((mutualInfoRV_coordY_coordA_jointLaw hy hC hS).symm ▸ hA_fin)
/-- **Standard-Borel exact PID relationship between CIGAv2 and RIG (Section 3 lines 281–302)**:
whenever $I_P(Y; \hat{G}_c) < \infty$ and $I_P(Y; \hat{G}_s) < \infty$,
$\mathcal{J}_{\mathrm{CIGAv2}}(P) = \mathcal{J}_{\mathrm{RIG}}(P) +
\mathrm{Uni}_P(Y : \hat{G}_s \mid \hat{G}_c)$. -/
theorem cigaV2Objective_eq_rigObjective_add_unique_of_ne_top
    (P : Measure (Y × GC × GS)) [IsProbabilityMeasure P]
    (hA_fin : mutualInfoRV coordY coordA P ≠ ∞)
    (hB_fin : mutualInfoRV coordY coordB P ≠ ∞) :
    cigaV2Objective P = rigObjective P + brojaUniqueInfoSecond P := by
  rw [cigaV2Objective_def, rigObjective_def,
    toReal_mutualInfoRV_coordY_coordB_eq P hA_fin hB_fin]
  ring
/-- Random-variable standard-Borel form of
`cigaV2Objective_eq_rigObjective_add_unique_of_ne_top`. -/
theorem cigaV2ObjectiveRV_eq_rigObjectiveRV_add_unique_of_ne_top
    {y : Ω → Y} {gHatC : Ω → GC} {gHatS : Ω → GS} {P : Measure Ω} [IsProbabilityMeasure P]
    (hy : AEMeasurable y P) (hC : AEMeasurable gHatC P) (hS : AEMeasurable gHatS P)
    (hA_fin : mutualInfoRV y gHatC P ≠ ∞) (hB_fin : mutualInfoRV y gHatS P ≠ ∞) :
    cigaV2ObjectiveRV y gHatC gHatS P =
      rigObjectiveRV y gHatC gHatS P + brojaUniqueInfoSecondRV y gHatC gHatS P := by
  rw [cigaV2ObjectiveRV_def, rigObjectiveRV_def,
    brojaUniqueInfoSecondRV_eq_brojaUniqueInfoSecond_jointLaw hy hC hS]
  exact cigaV2Objective_eq_rigObjective_add_unique_of_ne_top (jointLaw y gHatC gHatS P)
    ((mutualInfoRV_coordY_coordA_jointLaw hy hC hS).symm ▸ hA_fin)
    ((mutualInfoRV_coordY_coordB_jointLaw hy hC hS).symm ▸ hB_fin)
/-- **Standard-Borel full PID expansion of the CIGAv2 objective**:
$\mathcal{J}_{\mathrm{CIGAv2}}(P) = \mathrm{Uni}_P(Y : \hat{G}_c \mid \hat{G}_s) +
\mathrm{Uni}_P(Y : \hat{G}_s \mid \hat{G}_c) + 2\,\mathrm{Red}_P(Y : \hat{G}_c, \hat{G}_s)$. -/
theorem cigaV2Objective_eq_unique_add_unique_add_two_mul_redundant_of_ne_top
    (P : Measure (Y × GC × GS)) [IsProbabilityMeasure P]
    (hA_fin : mutualInfoRV coordY coordA P ≠ ∞)
    (hB_fin : mutualInfoRV coordY coordB P ≠ ∞) :
    cigaV2Objective P =
      brojaUniqueInfo P + brojaUniqueInfoSecond P + 2 * brojaRedundantInfo P := by
  rw [cigaV2Objective_eq_rigObjective_add_unique_of_ne_top P hA_fin hB_fin,
    rigObjective_eq_two_mul_redundant_add_unique]
  ring
/-- Standard-Borel upper bound `rigObjective P ≤ cigaV2Objective P` when marginals are finite. -/
theorem rigObjective_le_cigaV2Objective_of_ne_top (P : Measure (Y × GC × GS))
    [IsProbabilityMeasure P] (hA_fin : mutualInfoRV coordY coordA P ≠ ∞)
    (hB_fin : mutualInfoRV coordY coordB P ≠ ∞) :
    rigObjective P ≤ cigaV2Objective P := by
  rw [cigaV2Objective_eq_rigObjective_add_unique_of_ne_top P hA_fin hB_fin]
  linarith [brojaUniqueInfoSecond_nonneg P]
/-- Standard-Borel characterization of `rigObjective P = cigaV2Objective P`. -/
theorem rigObjective_eq_cigaV2Objective_iff_of_ne_top (P : Measure (Y × GC × GS))
    [IsProbabilityMeasure P] (hA_fin : mutualInfoRV coordY coordA P ≠ ∞)
    (hB_fin : mutualInfoRV coordY coordB P ≠ ∞) :
    rigObjective P = cigaV2Objective P ↔ brojaUniqueInfoSecond P = 0 := by
  rw [cigaV2Objective_eq_rigObjective_add_unique_of_ne_top P hA_fin hB_fin]
  constructor <;> intro h <;> linarith
/-- Standard-Borel characterization of `rigObjective P < cigaV2Objective P`
(Section 3 lines 281–282). -/
theorem rigObjective_lt_cigaV2Objective_iff_of_ne_top (P : Measure (Y × GC × GS))
    [IsProbabilityMeasure P] (hA_fin : mutualInfoRV coordY coordA P ≠ ∞)
    (hB_fin : mutualInfoRV coordY coordB P ≠ ∞) :
    rigObjective P < cigaV2Objective P ↔ 0 < brojaUniqueInfoSecond P := by
  rw [cigaV2Objective_eq_rigObjective_add_unique_of_ne_top P hA_fin hB_fin]
  constructor <;> intro h <;> linarith
/-- **Standard-Borel PID characterization of the CIGAv2 dominance constraint (Section 3 lines
289–293)**: $I_P(Y; \hat{G}_s) \le I_P(Y; \hat{G}_c) \iff
\mathrm{Uni}_P(Y : \hat{G}_s \mid \hat{G}_c) \le \mathrm{Uni}_P(Y : \hat{G}_c \mid \hat{G}_s)$. -/
theorem cigaV2DominanceConstraint_iff_unique_le_of_ne_top (P : Measure (Y × GC × GS))
    [IsProbabilityMeasure P] (hA_fin : mutualInfoRV coordY coordA P ≠ ∞)
    (hB_fin : mutualInfoRV coordY coordB P ≠ ∞) :
    cigaV2DominanceConstraint P ↔ brojaUniqueInfoSecond P ≤ brojaUniqueInfo P := by
  rw [cigaV2DominanceConstraint_iff_toReal_le P hA_fin hB_fin,
    toReal_mutualInfoRV_coordY_coordA_eq,
    toReal_mutualInfoRV_coordY_coordB_eq P hA_fin hB_fin]
  constructor <;> intro h <;> linarith
/-- Standard-Borel characterization of CIGAv2 dominance constraint violation
(Section 3 lines 289–293). -/
theorem not_cigaV2DominanceConstraint_iff_unique_lt_of_ne_top (P : Measure (Y × GC × GS))
    [IsProbabilityMeasure P] (hA_fin : mutualInfoRV coordY coordA P ≠ ∞)
    (hB_fin : mutualInfoRV coordY coordB P ≠ ∞) :
    ¬ cigaV2DominanceConstraint P ↔ brojaUniqueInfo P < brojaUniqueInfoSecond P := by
  rw [cigaV2DominanceConstraint_iff_unique_le_of_ne_top P hA_fin hB_fin, not_le]
/-- Random-variable standard-Borel PID characterization of `cigaV2DominanceConstraintRV`. -/
theorem cigaV2DominanceConstraintRV_iff_unique_le_of_ne_top
    {y : Ω → Y} {gHatC : Ω → GC} {gHatS : Ω → GS} {P : Measure Ω} [IsProbabilityMeasure P]
    (hy : AEMeasurable y P) (hC : AEMeasurable gHatC P) (hS : AEMeasurable gHatS P)
    (hA_fin : mutualInfoRV y gHatC P ≠ ∞) (hB_fin : mutualInfoRV y gHatS P ≠ ∞) :
    cigaV2DominanceConstraintRV y gHatC gHatS P ↔
      brojaUniqueInfoSecondRV y gHatC gHatS P ≤ brojaUniqueInfoRV y gHatC gHatS P := by
  rw [cigaV2DominanceConstraintRV_def, brojaUniqueInfoRV_def,
    brojaUniqueInfoSecondRV_eq_brojaUniqueInfoSecond_jointLaw hy hC hS]
  exact cigaV2DominanceConstraint_iff_unique_le_of_ne_top (jointLaw y gHatC gHatS P)
    ((mutualInfoRV_coordY_coordA_jointLaw hy hC hS).symm ▸ hA_fin)
    ((mutualInfoRV_coordY_coordB_jointLaw hy hC hS).symm ▸ hB_fin)

end WithStandardBorelGS
end GeneralRIGComparison

section FiniteRIGComparison

variable {Ω Y GC GS : Type*} [MeasurableSpace Ω]
  [Finite Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [Finite GC] [Nonempty GC] [MeasurableSpace GC] [MeasurableSingletonClass GC]
  [Finite GS] [Nonempty GS] [MeasurableSpace GS] [MeasurableSingletonClass GS]
/-- On finite discrete spaces, the RIG objective
$I_P(Y; \hat{G}_c) + \mathrm{Red}_P(Y : \hat{G}_c, \hat{G}_s)$
is nonnegative. -/
theorem rigObjective_nonneg (P : Measure (Y × GC × GS)) [IsProbabilityMeasure P] :
    0 ≤ rigObjective P := by
  let _ := Fintype.ofFinite Y; let _ := Fintype.ofFinite GC
  exact rigObjective_nonneg_of_ne_top P (mutualInfoRV_ne_top_of_fintype coordY coordA P)
/-- On finite discrete spaces, random-variable nonnegativity of the RIG objective. -/
theorem rigObjectiveRV_nonneg (y : Ω → Y) (gHatC : Ω → GC) (gHatS : Ω → GS) (P : Measure Ω)
    [IsProbabilityMeasure P] : 0 ≤ rigObjectiveRV y gHatC gHatS P :=
  rigObjective_nonneg (jointLaw y gHatC gHatS P)
/-- **Finite discrete exact PID relationship between CIGAv2 and RIG (Section 3 lines 281–302)**:
$\mathcal{J}_{\mathrm{CIGAv2}}(P) = \mathcal{J}_{\mathrm{RIG}}(P) +
\mathrm{Uni}_P(Y : \hat{G}_s \mid \hat{G}_c)$. -/
theorem cigaV2Objective_eq_rigObjective_add_unique
    (P : Measure (Y × GC × GS)) [IsProbabilityMeasure P] :
    cigaV2Objective P = rigObjective P + brojaUniqueInfoSecond P := by
  let _ := Fintype.ofFinite Y; let _ := Fintype.ofFinite GC; let _ := Fintype.ofFinite GS
  exact cigaV2Objective_eq_rigObjective_add_unique_of_ne_top P
    (mutualInfoRV_ne_top_of_fintype coordY coordA P)
    (mutualInfoRV_ne_top_of_fintype coordY coordB P)
/-- Random-variable finite-space form of `cigaV2Objective_eq_rigObjective_add_unique`. -/
theorem cigaV2ObjectiveRV_eq_rigObjectiveRV_add_unique
    {y : Ω → Y} {gHatC : Ω → GC} {gHatS : Ω → GS} {P : Measure Ω} [IsProbabilityMeasure P]
    (hy : AEMeasurable y P) (hC : AEMeasurable gHatC P) (hS : AEMeasurable gHatS P) :
    cigaV2ObjectiveRV y gHatC gHatS P =
      rigObjectiveRV y gHatC gHatS P + brojaUniqueInfoSecondRV y gHatC gHatS P := by
  let _ := Fintype.ofFinite Y; let _ := Fintype.ofFinite GC; let _ := Fintype.ofFinite GS
  exact cigaV2ObjectiveRV_eq_rigObjectiveRV_add_unique_of_ne_top hy hC hS
    (mutualInfoRV_ne_top_of_fintype y gHatC P) (mutualInfoRV_ne_top_of_fintype y gHatS P)
/-- **Full finite-space PID expansion of the CIGAv2 objective**:
$\mathcal{J}_{\mathrm{CIGAv2}}(P) = \mathrm{Uni}_P(Y : \hat{G}_c \mid \hat{G}_s) +
\mathrm{Uni}_P(Y : \hat{G}_s \mid \hat{G}_c) + 2\,\mathrm{Red}_P(Y : \hat{G}_c, \hat{G}_s)$. -/
theorem cigaV2Objective_eq_unique_add_unique_add_two_mul_redundant
    (P : Measure (Y × GC × GS)) [IsProbabilityMeasure P] :
    cigaV2Objective P =
      brojaUniqueInfo P + brojaUniqueInfoSecond P + 2 * brojaRedundantInfo P := by
  rw [cigaV2Objective_eq_rigObjective_add_unique, rigObjective_eq_two_mul_redundant_add_unique]
  ring
/-- On finite discrete spaces, the RIG objective never exceeds the CIGAv2 objective:
$\mathcal{J}_{\mathrm{RIG}}(P) \le \mathcal{J}_{\mathrm{CIGAv2}}(P)$. -/
theorem rigObjective_le_cigaV2Objective (P : Measure (Y × GC × GS)) [IsProbabilityMeasure P] :
    rigObjective P ≤ cigaV2Objective P := by
  rw [cigaV2Objective_eq_rigObjective_add_unique]; linarith [brojaUniqueInfoSecond_nonneg P]
/-- On finite discrete spaces, the RIG and CIGAv2 objectives coincide iff
$\mathrm{Uni}_P(Y : \hat{G}_s \mid \hat{G}_c) = 0$. -/
theorem rigObjective_eq_cigaV2Objective_iff (P : Measure (Y × GC × GS))
    [IsProbabilityMeasure P] :
    rigObjective P = cigaV2Objective P ↔ brojaUniqueInfoSecond P = 0 := by
  rw [cigaV2Objective_eq_rigObjective_add_unique]; constructor <;> intro h <;> linarith
/-- On finite discrete spaces, the CIGAv2 objective strictly exceeds the RIG objective iff
$0 < \mathrm{Uni}_P(Y : \hat{G}_s \mid \hat{G}_c)$ (Section 3 lines 281–282). -/
theorem rigObjective_lt_cigaV2Objective_iff (P : Measure (Y × GC × GS))
    [IsProbabilityMeasure P] :
    rigObjective P < cigaV2Objective P ↔ 0 < brojaUniqueInfoSecond P := by
  rw [cigaV2Objective_eq_rigObjective_add_unique]; constructor <;> intro h <;> linarith
/-- **Finite discrete PID characterization of the CIGAv2 dominance constraint (Section 3 lines
289–293)**: $I_P(Y; \hat{G}_s) \le I_P(Y; \hat{G}_c) \iff
\mathrm{Uni}_P(Y : \hat{G}_s \mid \hat{G}_c) \le \mathrm{Uni}_P(Y : \hat{G}_c \mid \hat{G}_s)$. -/
theorem cigaV2DominanceConstraint_iff_unique_le
    (P : Measure (Y × GC × GS)) [IsProbabilityMeasure P] :
    cigaV2DominanceConstraint P ↔ brojaUniqueInfoSecond P ≤ brojaUniqueInfo P := by
  let _ := Fintype.ofFinite Y; let _ := Fintype.ofFinite GC; let _ := Fintype.ofFinite GS
  exact cigaV2DominanceConstraint_iff_unique_le_of_ne_top P
    (mutualInfoRV_ne_top_of_fintype coordY coordA P)
    (mutualInfoRV_ne_top_of_fintype coordY coordB P)
/-- On finite discrete spaces, the CIGAv2 dominance constraint is violated iff
$\mathrm{Uni}_P(Y : \hat{G}_c \mid \hat{G}_s) < \mathrm{Uni}_P(Y : \hat{G}_s \mid \hat{G}_c)$
(Section 3 lines 289–293). -/
theorem not_cigaV2DominanceConstraint_iff_unique_lt
    (P : Measure (Y × GC × GS)) [IsProbabilityMeasure P] :
    ¬ cigaV2DominanceConstraint P ↔ brojaUniqueInfo P < brojaUniqueInfoSecond P := by
  rw [cigaV2DominanceConstraint_iff_unique_le, not_le]
/-- Random-variable finite-space form of `cigaV2DominanceConstraint_iff_unique_le`. -/
theorem cigaV2DominanceConstraintRV_iff_unique_le
    {y : Ω → Y} {gHatC : Ω → GC} {gHatS : Ω → GS} {P : Measure Ω} [IsProbabilityMeasure P]
    (hy : AEMeasurable y P) (hC : AEMeasurable gHatC P) (hS : AEMeasurable gHatS P) :
    cigaV2DominanceConstraintRV y gHatC gHatS P ↔
      brojaUniqueInfoSecondRV y gHatC gHatS P ≤ brojaUniqueInfoRV y gHatC gHatS P := by
  let _ := Fintype.ofFinite Y; let _ := Fintype.ofFinite GC; let _ := Fintype.ofFinite GS
  exact cigaV2DominanceConstraintRV_iff_unique_le_of_ne_top hy hC hS
    (mutualInfoRV_ne_top_of_fintype y gHatC P) (mutualInfoRV_ne_top_of_fintype y gHatS P)

end FiniteRIGComparison

end RigDefsAndComparison

section RIGFeasibleAndOptimal

variable {Ω G Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
/-- **RIG feasible set (Proposed Optimization 1 `\label{propopt2}`, Eq. (10) `\label{eq:rgala}`)**:
subgraph selectors in `galaInnerArgmaxSet` with finite marginal mutual informations, dropping the
CIGAv2 dominance constraint. -/
def rigFeasibleSet [MeasurableSpace G] [StandardBorelSpace G] [Nonempty G] [PartialOrder G]
    [SDiff G] (A : G → Y) (g gPos gNeg : Ω → G) (y : Ω → Y) (P : Measure Ω)
    [IsProbabilityMeasure P] (H : Set (G → G)) : Set (G → G) :=
  {h ∈ galaInnerArgmaxSet A g gPos gNeg y P H |
    AEMeasurable y P ∧ AEMeasurable g P ∧ AEMeasurable (fun ω ↦ g ω \ h (g ω)) P ∧
      mutualInfoRV y (h ∘ g) P ≠ ∞ ∧ mutualInfoRV y (fun ω ↦ g ω \ h (g ω)) P ≠ ∞}
/-- Definitional unfolding of `rigFeasibleSet`. -/
lemma rigFeasibleSet_def [MeasurableSpace G] [StandardBorelSpace G] [Nonempty G] [PartialOrder G]
    [SDiff G] (A : G → Y) (g gPos gNeg : Ω → G) (y : Ω → Y) (P : Measure Ω)
    [IsProbabilityMeasure P] (H : Set (G → G)) :
    rigFeasibleSet A g gPos gNeg y P H =
      {h ∈ galaInnerArgmaxSet A g gPos gNeg y P H |
        AEMeasurable y P ∧ AEMeasurable g P ∧ AEMeasurable (fun ω ↦ g ω \ h (g ω)) P ∧
          mutualInfoRV y (h ∘ g) P ≠ ∞ ∧ mutualInfoRV y (fun ω ↦ g ω \ h (g ω)) P ≠ ∞} := by
  rfl
/-- Membership characterization for `rigFeasibleSet`. -/
@[simp, grind =] lemma mem_rigFeasibleSet_iff [MeasurableSpace G] [StandardBorelSpace G]
    [Nonempty G] [PartialOrder G] [SDiff G] (A : G → Y) (g gPos gNeg : Ω → G) (y : Ω → Y)
    (P : Measure Ω) [IsProbabilityMeasure P] (H : Set (G → G)) (h : G → G) :
    h ∈ rigFeasibleSet A g gPos gNeg y P H ↔
      h ∈ galaInnerArgmaxSet A g gPos gNeg y P H ∧
        AEMeasurable y P ∧ AEMeasurable g P ∧ AEMeasurable (fun ω ↦ g ω \ h (g ω)) P ∧
        mutualInfoRV y (h ∘ g) P ≠ ∞ ∧ mutualInfoRV y (fun ω ↦ g ω \ h (g ω)) P ≠ ∞ := by
  rw [rigFeasibleSet_def]; rfl
/-- **RIG optimality predicate (Proposed Optimization 1 `\label{propopt2}`, Eq. (10)
`\label{eq:rgala}`)**: $h$ lies in `rigFeasibleSet` and maximizes `rigObjectiveRV`, while
$f_c \in F$ is a measurable optimal classifier given $h$. -/
def IsRIGOptimal [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace G]
    [StandardBorelSpace G] [Nonempty G] [PartialOrder G] [SDiff G]
    (A : G → Y) (g gPos gNeg : Ω → G) (y : Ω → Y) (P : Measure Ω) [IsProbabilityMeasure P]
    (H : Set (G → G)) (F : Set (G → Y)) (h : G → G) (fC : G → Y) : Prop :=
  h ∈ rigFeasibleSet A g gPos gNeg y P H ∧ fC ∈ F ∧ Measurable fC ∧
    (∀ fC' ∈ F, Measurable fC' →
      mutualInfoRV (fC' ∘ h ∘ g) y P ≤ mutualInfoRV (fC ∘ h ∘ g) y P) ∧
    ∀ h' ∈ rigFeasibleSet A g gPos gNeg y P H,
      rigObjectiveRV y (h' ∘ g) (fun ω ↦ g ω \ h' (g ω)) P ≤
        rigObjectiveRV y (h ∘ g) (fun ω ↦ g ω \ h (g ω)) P
/-- Definitional unfolding of `IsRIGOptimal`. -/
lemma isRIGOptimal_def [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace G]
    [StandardBorelSpace G] [Nonempty G] [PartialOrder G] [SDiff G]
    (A : G → Y) (g gPos gNeg : Ω → G) (y : Ω → Y) (P : Measure Ω) [IsProbabilityMeasure P]
    (H : Set (G → G)) (F : Set (G → Y)) (h : G → G) (fC : G → Y) :
    IsRIGOptimal A g gPos gNeg y P H F h fC =
      (h ∈ rigFeasibleSet A g gPos gNeg y P H ∧ fC ∈ F ∧ Measurable fC ∧
        (∀ fC' ∈ F, Measurable fC' →
          mutualInfoRV (fC' ∘ h ∘ g) y P ≤ mutualInfoRV (fC ∘ h ∘ g) y P) ∧
        ∀ h' ∈ rigFeasibleSet A g gPos gNeg y P H,
          rigObjectiveRV y (h' ∘ g) (fun ω ↦ g ω \ h' (g ω)) P ≤
            rigObjectiveRV y (h ∘ g) (fun ω ↦ g ω \ h (g ω)) P) := by rfl
/-- Characterization of `IsRIGOptimal`. -/
theorem isRIGOptimal_iff [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace G]
    [StandardBorelSpace G] [Nonempty G] [PartialOrder G] [SDiff G]
    (A : G → Y) (g gPos gNeg : Ω → G) (y : Ω → Y) (P : Measure Ω) [IsProbabilityMeasure P]
    (H : Set (G → G)) (F : Set (G → Y)) (h : G → G) (fC : G → Y) :
    IsRIGOptimal A g gPos gNeg y P H F h fC ↔
      h ∈ rigFeasibleSet A g gPos gNeg y P H ∧ fC ∈ F ∧ Measurable fC ∧
        (∀ fC' ∈ F, Measurable fC' →
          mutualInfoRV (fC' ∘ h ∘ g) y P ≤ mutualInfoRV (fC ∘ h ∘ g) y P) ∧
        ∀ h' ∈ rigFeasibleSet A g gPos gNeg y P H,
          rigObjectiveRV y (h' ∘ g) (fun ω ↦ g ω \ h' (g ω)) P ≤
            rigObjectiveRV y (h ∘ g) (fun ω ↦ g ω \ h (g ω)) P := by rfl
/-- Whenever the CIGAv2 inner argmax set is contained in the GALA inner argmax set, dropping the
CIGAv2 dominance constraint relaxes the feasible set:
`cigaV2FeasibleSet ⊆ rigFeasibleSet`. -/
theorem cigaV2FeasibleSet_subset_rigFeasibleSet_of_inner
    [MeasurableSpace G] [StandardBorelSpace G] [Nonempty G] [PartialOrder G] [SDiff G]
    {A : G → Y} {g g' gPos gNeg : Ω → G} {y : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    {H : Set (G → G)}
    (hInner : cigaV2InnerArgmaxSet g g' y P H ⊆ galaInnerArgmaxSet A g gPos gNeg y P H) :
    cigaV2FeasibleSet g g' y P H ⊆ rigFeasibleSet A g gPos gNeg y P H := by
  intro h hmem
  rw [mem_cigaV2FeasibleSet_iff] at hmem
  rw [mem_rigFeasibleSet_iff]
  exact ⟨hInner hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1, hmem.2.2.2.2.1, hmem.2.2.2.2.2.1⟩
/-- Any RIG-optimal generator over `rigFeasibleSet` achieves at least the RIG objective of every
CIGAv2-feasible generator whenever the CIGAv2 inner argmax set is contained in the GALA inner
argmax set. -/
theorem rigObjectiveRV_le_of_mem_cigaV2FeasibleSet_of_isRIGOptimal
    [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace G] [StandardBorelSpace G] [Nonempty G] [PartialOrder G] [SDiff G]
    {A : G → Y} {g g' gPos gNeg : Ω → G} {y : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    {H : Set (G → G)} {F : Set (G → Y)} {h hOpt : G → G} {fC : G → Y}
    (hInner : cigaV2InnerArgmaxSet g g' y P H ⊆ galaInnerArgmaxSet A g gPos gNeg y P H)
    (hh : h ∈ cigaV2FeasibleSet g g' y P H)
    (hOpt_is : IsRIGOptimal A g gPos gNeg y P H F hOpt fC) :
    rigObjectiveRV y (h ∘ g) (fun ω ↦ g ω \ h (g ω)) P ≤
      rigObjectiveRV y (hOpt ∘ g) (fun ω ↦ g ω \ hOpt (g ω)) P := by
  rw [isRIGOptimal_iff] at hOpt_is
  exact hOpt_is.2.2.2.2 h (cigaV2FeasibleSet_subset_rigFeasibleSet_of_inner hInner hh)

end RIGFeasibleAndOptimal

end ObjectivesAndPIDComparison

end Papers.arxiv_2512_06154

end
