module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaiyuan Rao, Calvin Hawkins, Alexander
   Benvenuti, Matthew Hale, "Generating Differentially Private Networks with a Modified
   Erdős-Rényi Model", arXiv:2509.25431, https://arxiv.org/abs/2509.25431v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Papers.arxiv_2509_25431.Foundations

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Modified Erdős–Rényi Network Generation, Edgewise Product Construction, and Limiting Regimes

This module formalizes under standard Lean axioms the modified Erdős–Rényi graph privacy
mechanism on undirected simple graphs, its edge-by-edge product construction, upper-triangular
sampling procedure, combinatorial edge deletion/addition decomposition, and limiting regimes:

1. **Edge retention and flip probabilities**: `edgeKeepProb A ε = 1 / (1 + exp(-ε / A))` and its
   complement `1 - edgeKeepProb A ε = exp(-ε / A) / (1 + exp(-ε / A))`, strict `(0, 1)` bounds,
   unit-interval bundling `edgeKeepProbUnit`, dominance `1 - p ≤ 1 / 2 ≤ p` for `0 ≤ ε` (and strict
   dominance for `0 < A` and `0 < ε`), evaluation `edgeKeepProb A 0 = 1 / 2`, and convergence
   `edgeKeepProb A ε → 1` as `ε → ∞` for `0 < A`.
2. **Genuine edge-by-edge product construction**: the carrier `OffDiagPair V` of unordered distinct
   vertex pairs of cardinality $\binom{|V|}{2}$, the canonical equivalence `graphEquivEdgeProfile V`
   between `SimpleGraph V` and `OffDiagPair V → Bool`, single-edge Bernoulli distributions
   `edgeTrialDist` and `edgeTrialPMF`, the general parametric two-probability modified Erdős–Rényi
   law `paramModifiedErdosRenyiPMF` built via `ProbabilityTheory.prodPMF`, and the privacy mechanism
   `modifiedErdosRenyiPMF`, `modifiedErdosRenyiMeasure`, and `modifiedErdosRenyiKernel`.
3. **Edge marginals, mutual independence, and singleton closed form**: exact single-edge marginal
   probabilities via `ProbabilityTheory.map_eval_prodPMF`, mutual independence
   `iIndepFun_edgeIndicator_modifiedErdosRenyi` of all $\binom{|V|}{2}$ edge indicators, and the
   singleton mass identities `paramModifiedErdosRenyiPMF_toReal_apply`,
   `modifiedErdosRenyiKernel_eq_pow`, and `modifiedErdosRenyiKernel_eq_exp_div`.
4. **Upper-triangular sampling procedure and Chu–Vandermonde decomposition**: the $\binom{n}{2}$
   strictly upper-triangular index pairs `upperTriangularPairs n` on `Fin n`, strict complexity
   domination `card_upperTriangularPairs_lt_card_graphSpace` ($\binom{n}{2} < 2^{\binom{n}{2}}$),
   the computable bijection `upperTriangularEquivOffDiag n`, distributional equivalence
   `algModifiedErdosRenyiPMF_eq_modifiedErdosRenyiPMF`, exact enumeration and mass of the
   $(\ell, m)$-deletion/addition slice `deletionAdditionSlice G ℓ m`, and the Chu–Vandermonde
   identity for the total probability at edge distance $k$.
5. **Limiting regimes at $\varepsilon = 0$, $p = 1$, and $\varepsilon \to \infty$**: uniform graph
   sampling at $\varepsilon = 0$, measure equality `paramModifiedErdosRenyiMeasure_half` and
   `modifiedErdosRenyiMeasure_zero_eps` with Mathlib's `SimpleGraph.binomialRandom V (1 / 2)`,
   exact no-modification deterministic recovery `paramModifiedErdosRenyiPMF_one` and
   `paramModifiedErdosRenyiMeasure_one` at $p = 1$ ($\varepsilon = \infty$), and pointwise
   convergence of `modifiedErdosRenyiKernel A ε G H` as $\varepsilon \to \infty$ to $1$ when
   $H = G$ and $0$ when $H \ne G$ (for $0 < A$).

## Main declarations

- `Papers.arxiv_2509_25431.edgeKeepProb`, `Papers.arxiv_2509_25431.edgeKeepProbUnit`,
  `Papers.arxiv_2509_25431.one_sub_edgeKeepProb`,
  `Papers.arxiv_2509_25431.one_sub_edgeKeepProb_le_edgeKeepProb`,
  `Papers.arxiv_2509_25431.tendsto_edgeKeepProb_atTop`: edge retention probability and analytic
  properties.
- `Papers.arxiv_2509_25431.OffDiagPair`, `Papers.arxiv_2509_25431.graphEquivEdgeProfile`,
  `Papers.arxiv_2509_25431.edgeTrialDist`, `Papers.arxiv_2509_25431.edgeTrialPMF`,
  `Papers.arxiv_2509_25431.paramModifiedErdosRenyiPMF`: edge-by-edge product construction of the
  two-probability modified Erdős–Rényi model.
- `Papers.arxiv_2509_25431.modifiedErdosRenyiPMF`,
  `Papers.arxiv_2509_25431.modifiedErdosRenyiMeasure`,
  `Papers.arxiv_2509_25431.modifiedErdosRenyiKernel`: modified Erdős–Rényi graph privacy
  mechanism.
- `Papers.arxiv_2509_25431.paramModifiedErdosRenyi_edge_marginal`,
  `Papers.arxiv_2509_25431.modifiedErdosRenyiMeasure_edge_marginal`,
  `Papers.arxiv_2509_25431.modifiedErdosRenyiMeasure_adj_marginal`,
  `Papers.arxiv_2509_25431.iIndepFun_edgeIndicator_modifiedErdosRenyi`,
  `Papers.arxiv_2509_25431.modifiedErdosRenyiKernel_eq_pow`,
  `Papers.arxiv_2509_25431.modifiedErdosRenyiKernel_eq_exp_div`: single-edge marginals, mutual
  independence of edges, and closed-form singleton probabilities.
- `Papers.arxiv_2509_25431.upperTriangularPairs`,
  `Papers.arxiv_2509_25431.card_upperTriangularPairs`,
  `Papers.arxiv_2509_25431.card_upperTriangularPairs_lt_card_graphSpace`,
  `Papers.arxiv_2509_25431.upperTriangularEquivOffDiag`,
  `Papers.arxiv_2509_25431.algModifiedErdosRenyiPMF`,
  `Papers.arxiv_2509_25431.algModifiedErdosRenyiPMF_eq_modifiedErdosRenyiPMF`: upper-triangular
  $\binom{n}{2}$-step sampling procedure, strict step-count domination over $|\mathcal{G}_n|$, and
  distributional equivalence.
- `Papers.arxiv_2509_25431.deletionAdditionSlice`,
  `Papers.arxiv_2509_25431.card_deletionAdditionSlice`,
  `Papers.arxiv_2509_25431.paramModifiedErdosRenyi_prob_deletionAdditionSlice`,
  `Papers.arxiv_2509_25431.sum_choose_edgeFinsetOf_mul_pow`,
  `Papers.arxiv_2509_25431.paramModifiedErdosRenyi_prob_graphEdgeDist_eq`: edge deletion/addition
  slices and Chu–Vandermonde summation.
- `Papers.arxiv_2509_25431.modifiedErdosRenyiKernel_zero_eps`,
  `Papers.arxiv_2509_25431.paramModifiedErdosRenyiMeasure_half`,
  `Papers.arxiv_2509_25431.modifiedErdosRenyiMeasure_zero_eps`,
  `Papers.arxiv_2509_25431.paramModifiedErdosRenyiPMF_one`,
  `Papers.arxiv_2509_25431.paramModifiedErdosRenyiMeasure_one`,
  `Papers.arxiv_2509_25431.tendsto_modifiedErdosRenyiKernel_self_atTop`,
  `Papers.arxiv_2509_25431.tendsto_modifiedErdosRenyiKernel_of_ne_atTop`: uniform Erdős–Rényi
  limit at $\varepsilon = 0$, exact no-modification recovery at $p = 1$, and asymptotic
  deterministic input recovery as $\varepsilon \to \infty$.

## Source correspondence

From `root.tex` (arXiv:2509.25431v1), Section `\label{sec:eff_mech}`:

- Equation `\label{eq:P_eH1}` and dominance discussion (lines 636–647): `OffDiagPair`,
  `graphEquivEdgeProfile`, `edgeTrialDist`, `edgeTrialPMF`, `paramModifiedErdosRenyiPMF`,
  `paramModifiedErdosRenyi_edge_marginal`, `half_le_edgeKeepProb`, `one_sub_edgeKeepProb_le_half`,
  `one_sub_edgeKeepProb_le_edgeKeepProb`, `half_lt_edgeKeepProb`,
  `one_sub_edgeKeepProb_lt_edgeKeepProb`.
- Mechanism `\label{mech:2}` and Equation `\label{eq:P_eH2}` (lines 649–662): `edgeKeepProb`,
  `one_sub_edgeKeepProb`, `edgeKeepProbUnit`, `modifiedErdosRenyiPMF`, `modifiedErdosRenyiMeasure`,
  `modifiedErdosRenyiKernel`, `modifiedErdosRenyiMeasure_edge_marginal`,
  `modifiedErdosRenyiMeasure_adj_marginal`, `iIndepFun_edgeIndicator_modifiedErdosRenyi`,
  `modifiedErdosRenyiKernel_eq_pow`, `modifiedErdosRenyiKernel_eq_exp_div`.
- Algorithm `\label{alg:mech2}` and $\binom{n}{2}$-step complexity analysis (lines 665–687 and
  786–794): `upperTriangularPairs`, `card_upperTriangularPairs`,
  `card_upperTriangularPairs_lt_card_graphSpace`, `upperTriangularEquivOffDiag`,
  `algEdgeStepDist`, `algEdgeStepPMF`, `graphFromUpperTriangular`, `algModifiedErdosRenyiPMF`,
  `algModifiedErdosRenyiPMF_eq_modifiedErdosRenyiPMF`.
- Proof of Theorem `\label{thm:equiv}`, Equations `\label{eq:mech2_initP}` and `\label{eq:P_k2}`,
  and Chu–Vandermonde edge deletion/addition calculation (lines 703–706 and 720–747):
  `graphEdgeDist_eq_card_sdiff_add`, `deletionAdditionSlice`, `card_deletionAdditionSlice`,
  `paramModifiedErdosRenyi_prob_deletionAdditionSlice`,
  `paramModifiedErdosRenyi_prob_deletionAdditionSlice_factored`, `sum_choose_edgeFinsetOf_mul_pow`,
  `paramModifiedErdosRenyi_prob_graphEdgeDist_eq`,
  `modifiedErdosRenyiMeasure_prob_graphUtility_eq_neg`.
- Limiting privacy regimes $\varepsilon \to \infty$ ($p = 1$) and $\varepsilon = 0$ (lines 775–785):
  `edgeKeepProb_zero_right`, `tendsto_edgeKeepProb_atTop`, `modifiedErdosRenyiKernel_zero_eps`,
  `paramModifiedErdosRenyiMeasure_bot`, `paramModifiedErdosRenyiMeasure_half`,
  `modifiedErdosRenyiMeasure_zero_eps`, `paramModifiedErdosRenyiPMF_one`,
  `paramModifiedErdosRenyiMeasure_one`, `tendsto_modifiedErdosRenyiKernel_self_atTop`,
  `tendsto_modifiedErdosRenyiKernel_of_ne_atTop`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_25431

open Finset Filter MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators ENNReal Sym2 Topology

/-! ### 1. Edge retention and flip probabilities -/

section EdgeKeepProb

/-- Edge retention probability $p = \frac{1}{1 + \exp(-\varepsilon / A)}$ of the modified
Erdős–Rényi mechanism with adjacency parameter $A \in \mathbb{N}$ and privacy parameter
$\varepsilon \in \mathbb{R}$. -/
noncomputable def edgeKeepProb (A : ℕ) (ε : ℝ) : ℝ :=
  1 / (1 + Real.exp (-ε / (A : ℝ)))

/-- Unfolding formula for `edgeKeepProb`. -/
lemma edgeKeepProb_def (A : ℕ) (ε : ℝ) :
    edgeKeepProb A ε = 1 / (1 + Real.exp (-ε / (A : ℝ))) := by
  rfl

/-- Closed form for the complementary edge-flip probability
$1 - p = \frac{\exp(-\varepsilon / A)}{1 + \exp(-\varepsilon / A)}$. -/
lemma one_sub_edgeKeepProb (A : ℕ) (ε : ℝ) :
    1 - edgeKeepProb A ε = Real.exp (-ε / (A : ℝ)) / (1 + Real.exp (-ε / (A : ℝ))) := by
  have hpos : 0 < 1 + Real.exp (-ε / (A : ℝ)) := by positivity
  rw [edgeKeepProb_def]
  field_simp [hpos.ne']
  ring

/-- The edge retention probability `edgeKeepProb A ε` is strictly positive for all $A$ and
$\varepsilon$. -/
lemma edgeKeepProb_pos (A : ℕ) (ε : ℝ) : 0 < edgeKeepProb A ε := by
  rw [edgeKeepProb_def]
  positivity

/-- The edge retention probability `edgeKeepProb A ε` is strictly less than $1$ for all $A$ and
$\varepsilon$. -/
lemma edgeKeepProb_lt_one (A : ℕ) (ε : ℝ) : edgeKeepProb A ε < 1 := by
  rw [edgeKeepProb_def, div_lt_one (by positivity)]
  linarith [Real.exp_pos (-ε / (A : ℝ))]

/-- The complementary edge-flip probability $1 - \mathrm{edgeKeepProb}(A, \varepsilon)$ is strictly
positive for all $A$ and $\varepsilon$. -/
lemma one_sub_edgeKeepProb_pos (A : ℕ) (ε : ℝ) : 0 < 1 - edgeKeepProb A ε :=
  sub_pos.mpr (edgeKeepProb_lt_one A ε)

/-- The complementary edge-flip probability $1 - \mathrm{edgeKeepProb}(A, \varepsilon)$ is strictly
less than $1$ for all $A$ and $\varepsilon$. -/
lemma one_sub_edgeKeepProb_lt_one (A : ℕ) (ε : ℝ) : 1 - edgeKeepProb A ε < 1 :=
  sub_lt_self 1 (edgeKeepProb_pos A ε)

/-- The edge retention probability `edgeKeepProb A ε` belongs to the closed unit interval
$[0, 1]$. -/
lemma edgeKeepProb_mem_Icc (A : ℕ) (ε : ℝ) : edgeKeepProb A ε ∈ Set.Icc 0 1 :=
  ⟨(edgeKeepProb_pos A ε).le, (edgeKeepProb_lt_one A ε).le⟩

/-- The edge retention probability bundled as an element of `unitInterval` ($[0, 1]$). -/
noncomputable def edgeKeepProbUnit (A : ℕ) (ε : ℝ) : unitInterval :=
  ⟨edgeKeepProb A ε, edgeKeepProb_mem_Icc A ε⟩

/-- Coercing `edgeKeepProbUnit A ε` to $\mathbb{R}$ recovers `edgeKeepProb A ε`. -/
@[simp, grind =]
lemma coe_edgeKeepProbUnit (A : ℕ) (ε : ℝ) :
    (edgeKeepProbUnit A ε : ℝ) = edgeKeepProb A ε := by
  rfl

/-- Applying `unitInterval.symm` to `edgeKeepProbUnit A ε` coerces to
`1 - edgeKeepProb A ε`. -/
lemma coe_symm_edgeKeepProbUnit (A : ℕ) (ε : ℝ) :
    (σ (edgeKeepProbUnit A ε) : ℝ) = 1 - edgeKeepProb A ε := by
  rfl

/-- Whenever $\varepsilon \ge 0$, the edge retention probability is at least $1 / 2$. -/
theorem half_le_edgeKeepProb (A : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    1 / 2 ≤ edgeKeepProb A ε := by
  have hexp : Real.exp (-ε / (A : ℝ)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_div, Right.neg_nonpos_iff]
    exact div_nonneg hε (Nat.cast_nonneg A)
  rw [edgeKeepProb_def]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- Whenever $\varepsilon \ge 0$, the edge-flip probability
$1 - \mathrm{edgeKeepProb}(A, \varepsilon)$ is at most $1 / 2$. -/
theorem one_sub_edgeKeepProb_le_half (A : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    1 - edgeKeepProb A ε ≤ 1 / 2 := by
  linarith [half_le_edgeKeepProb A hε]

/-- Whenever $\varepsilon \ge 0$, edges present in the sensitive graph are retained with at least as
high probability as absent edges are added:
$1 - \mathrm{edgeKeepProb}(A, \varepsilon) \le \mathrm{edgeKeepProb}(A, \varepsilon)$. -/
theorem one_sub_edgeKeepProb_le_edgeKeepProb (A : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    1 - edgeKeepProb A ε ≤ edgeKeepProb A ε := by
  linarith [half_le_edgeKeepProb A hε]

/-- For $A > 0$ and $\varepsilon > 0$, the edge retention probability strictly exceeds $1 / 2$. -/
theorem half_lt_edgeKeepProb {A : ℕ} {ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    1 / 2 < edgeKeepProb A ε := by
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA
  have hexp : Real.exp (-ε / (A : ℝ)) < 1 := by
    rw [Real.exp_lt_one_iff, neg_div, neg_lt_zero]
    exact div_pos hε hA_pos
  have hden_pos : 0 < 1 + Real.exp (-ε / (A : ℝ)) := by positivity
  rw [edgeKeepProb_def]
  exact one_div_lt_one_div_of_lt hden_pos (by linarith)

/-- For $A > 0$ and $\varepsilon > 0$, edges present in the sensitive graph appear strictly more
often than absent edges:
$1 - \mathrm{edgeKeepProb}(A, \varepsilon) < \mathrm{edgeKeepProb}(A, \varepsilon)$. -/
theorem one_sub_edgeKeepProb_lt_edgeKeepProb {A : ℕ} {ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    1 - edgeKeepProb A ε < edgeKeepProb A ε := by
  linarith [half_lt_edgeKeepProb hA hε]

/-- At $\varepsilon = 0$, the edge retention probability equals $1 / 2$ for every
$A \in \mathbb{N}$. -/
@[simp]
lemma edgeKeepProb_zero_right (A : ℕ) : edgeKeepProb A 0 = 1 / 2 := by
  simp only [edgeKeepProb_def, neg_zero, zero_div, Real.exp_zero]
  norm_num

/-- At $A = 0$, division by zero in $\mathbb{R}$ evaluates `edgeKeepProb 0 ε` to $1 / 2$. -/
@[simp]
lemma edgeKeepProb_zero_left (ε : ℝ) : edgeKeepProb 0 ε = 1 / 2 := by
  simp only [edgeKeepProb_def, Nat.cast_zero, div_zero, Real.exp_zero]
  norm_num

/-- At $\varepsilon = 0$, `edgeKeepProbUnit A 0` equals $1 / 2 \in [0, 1]$. -/
@[simp]
lemma edgeKeepProbUnit_zero_right (A : ℕ) :
    edgeKeepProbUnit A 0 = ⟨1 / 2, by constructor <;> norm_num⟩ :=
  Subtype.ext (edgeKeepProb_zero_right A)

/-- For any positive adjacency parameter $A > 0$, `edgeKeepProb A ε` converges to $1$ as
$\varepsilon \to \infty$. -/
theorem tendsto_edgeKeepProb_atTop {A : ℕ} (hA : 0 < A) :
    Tendsto (edgeKeepProb A) atTop (𝓝 1) := by
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA
  have hlin : Tendsto (fun ε : ℝ ↦ -ε / (A : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.atBot_div_const hA_pos
  have hexp : Tendsto (fun ε : ℝ ↦ Real.exp (-ε / (A : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hden : Tendsto (fun ε : ℝ ↦ 1 + Real.exp (-ε / (A : ℝ))) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hexp
  rw [add_zero] at hden
  have hdiv : Tendsto (fun ε : ℝ ↦ 1 / (1 + Real.exp (-ε / (A : ℝ)))) atTop (𝓝 (1 / 1)) :=
    tendsto_const_nhds.div hden one_ne_zero
  change Tendsto (fun ε : ℝ ↦ 1 / (1 + Real.exp (-ε / (A : ℝ)))) atTop (𝓝 1)
  simpa only [div_one] using hdiv

end EdgeKeepProb

/-! ### 2. Edge-by-edge construction of the modified Erdős–Rényi model -/

section EdgewiseConstruction

/-- The type of unordered distinct vertex pairs $\{u, v\}$ ($u \ne v$) on $V$, represented as the
subtype of non-diagonal elements of $\mathrm{Sym}^2(V)$. -/
abbrev OffDiagPair (V : Type*) : Type _ :=
  {e : Sym2 V // ¬ e.IsDiag}

/-- Equivalence between `offDiagPairs V` and `OffDiagPair V` on a finite decidable vertex type. -/
def offDiagPairsEquiv (V : Type*) [Fintype V] [DecidableEq V] :
    offDiagPairs V ≃ OffDiagPair V :=
  Equiv.subtypeEquivRight fun _ ↦ mem_offDiagPairs

/-- The number of unordered distinct vertex pairs `OffDiagPair V` on a finite decidable vertex type
$V$ equals $\binom{|V|}{2}$. -/
lemma card_offDiagPair (V : Type*) [Fintype V] [DecidableEq V] :
    Fintype.card (OffDiagPair V) = (Fintype.card V).choose 2 := by
  rw [← Fintype.card_congr (offDiagPairsEquiv V), Fintype.card_coe, card_offDiagPairs]

/-- Canonical equivalence between simple graphs on $V$ and Boolean edge-indicator profiles on
`OffDiagPair V`. -/
noncomputable def graphEquivEdgeProfile (V : Type*) :
    SimpleGraph V ≃ (OffDiagPair V → Bool) where
  toFun G e := by classical exact decide (e.1 ∈ G.edgeSet)
  invFun b := SimpleGraph.fromEdgeSet {e : Sym2 V | ∃ h : ¬ e.IsDiag, b ⟨e, h⟩ = true}
  left_inv G := by
    classical
    apply SimpleGraph.edgeSet_inj.mp
    ext e
    rw [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨⟨_, hb⟩, _⟩ ↦ decide_eq_true_eq.mp hb, fun he ↦ ?_⟩
    have hnd : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet he
    exact ⟨⟨hnd, decide_eq_true he⟩, hnd⟩
  right_inv b := by
    classical
    funext ⟨e, he⟩
    dsimp only
    rw [Bool.eq_iff_iff, @decide_eq_true_eq, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨_, hb⟩, _⟩ ↦ hb, fun hb ↦ ⟨⟨he, hb⟩, he⟩⟩

/-- Evaluating `graphEquivEdgeProfile V G` at `e` returns `true` if and only if
`e.1 ∈ G.edgeSet`. -/
@[simp, grind =]
lemma graphEquivEdgeProfile_apply_eq_true {V : Type*} (G : SimpleGraph V) (e : OffDiagPair V) :
    graphEquivEdgeProfile V G e = true ↔ e.1 ∈ G.edgeSet := by
  classical
  simp [graphEquivEdgeProfile]

/-- Evaluating `graphEquivEdgeProfile V G` at `e` returns `false` if and only if
`e.1 ∉ G.edgeSet`. -/
@[simp]
lemma graphEquivEdgeProfile_apply_eq_false {V : Type*} (G : SimpleGraph V) (e : OffDiagPair V) :
    graphEquivEdgeProfile V G e = false ↔ e.1 ∉ G.edgeSet := by
  rw [← Bool.not_eq_true, graphEquivEdgeProfile_apply_eq_true]

/-- An off-diagonal pair `e` belongs to the edge set of `(graphEquivEdgeProfile V).symm b` if and
only if `b e = true`. -/
@[simp, grind =]
lemma mem_edgeSet_graphEquivEdgeProfile_symm {V : Type*} (b : OffDiagPair V → Bool)
    (e : OffDiagPair V) :
    e.1 ∈ ((graphEquivEdgeProfile V).symm b).edgeSet ↔ b e = true := by
  rcases e with ⟨e, he⟩
  rw [← graphEquivEdgeProfile_apply_eq_true ((graphEquivEdgeProfile V).symm b) ⟨e, he⟩,
    Equiv.apply_symm_apply]

/-- Distinct vertices $u \ne v$ are adjacent in `(graphEquivEdgeProfile V).symm b` if and only if
the Boolean indicator at $\{u, v\}$ equals `true`. -/
lemma adj_graphEquivEdgeProfile_symm {V : Type*} (b : OffDiagPair V → Bool) {u v : V}
    (huv : u ≠ v) :
    ((graphEquivEdgeProfile V).symm b).Adj u v ↔
      b ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩ = true := by
  rw [← SimpleGraph.mem_edgeSet]
  exact mem_edgeSet_graphEquivEdgeProfile_symm b ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩

/-- Single-edge real Bernoulli distribution on `Bool` for the two-probability modified Erdős–Rényi
model: edges in $E(G)$ are kept (`true`) with probability $p$ and deleted (`false`) with
probability $1 - p$, while non-edges of $G$ are added (`true`) with probability $1 - p$ and kept
absent (`false`) with probability $p$. -/
noncomputable def edgeTrialDist {V : Type*} (p : ℝ) (G : SimpleGraph V) (e : OffDiagPair V)
    (b : Bool) : ℝ := by
  classical
  exact if e.1 ∈ G.edgeSet then (if b then p else 1 - p) else (if b then 1 - p else p)

/-- Unfolding formula for `edgeTrialDist`. -/
lemma edgeTrialDist_def {V : Type*} (p : ℝ) (G : SimpleGraph V) (e : OffDiagPair V) (b : Bool) :
    edgeTrialDist p G e b =
      (by classical
          exact if e.1 ∈ G.edgeSet then (if b then p else 1 - p)
            else (if b then 1 - p else p)) := by
  rfl

/-- Evaluation of `edgeTrialDist` on an existing edge $e \in E(G)$. -/
lemma edgeTrialDist_of_mem {V : Type*} (p : ℝ) {G : SimpleGraph V} {e : OffDiagPair V}
    (he : e.1 ∈ G.edgeSet) (b : Bool) :
    edgeTrialDist p G e b = if b then p else 1 - p := by
  classical
  simp [edgeTrialDist, he]

/-- Evaluation of `edgeTrialDist` on a missing edge $e \notin E(G)$. -/
lemma edgeTrialDist_of_notMem {V : Type*} (p : ℝ) {G : SimpleGraph V} {e : OffDiagPair V}
    (he : e.1 ∉ G.edgeSet) (b : Bool) :
    edgeTrialDist p G e b = if b then 1 - p else p := by
  classical
  simp [edgeTrialDist, he]

/-- At `b = true`, `edgeTrialDist p G e true` equals $p$ if $e \in E(G)$ and $1 - p$ otherwise. -/
lemma edgeTrialDist_true {V : Type*} (p : ℝ) (G : SimpleGraph V) (e : OffDiagPair V)
    [Decidable (e.1 ∈ G.edgeSet)] :
    edgeTrialDist p G e true = if e.1 ∈ G.edgeSet then p else 1 - p := by
  by_cases he : e.1 ∈ G.edgeSet
  · simp [edgeTrialDist_of_mem p he, he]
  · simp [edgeTrialDist_of_notMem p he, he]

/-- At `b = false`, `edgeTrialDist p G e false` equals $1 - p$ if $e \in E(G)$ and $p$ otherwise. -/
lemma edgeTrialDist_false {V : Type*} (p : ℝ) (G : SimpleGraph V) (e : OffDiagPair V)
    [Decidable (e.1 ∈ G.edgeSet)] :
    edgeTrialDist p G e false = if e.1 ∈ G.edgeSet then 1 - p else p := by
  by_cases he : e.1 ∈ G.edgeSet
  · simp [edgeTrialDist_of_mem p he, he]
  · simp [edgeTrialDist_of_notMem p he, he]

/-- Regardless of whether $e \in E(G)$ or $e \notin E(G)$, the single-edge factor at
`graphEquivEdgeProfile V H e` equals $p$ when $G$ and $H$ agree on $e$, and $1 - p$ when they
disagree on $e$. -/
theorem edgeTrialDist_graphEquivEdgeProfile {V : Type*} (p : ℝ) (G H : SimpleGraph V)
    (e : OffDiagPair V) :
    edgeTrialDist p G e (graphEquivEdgeProfile V H e) =
      (by classical exact if (e.1 ∈ G.edgeSet ↔ e.1 ∈ H.edgeSet) then p else 1 - p) := by
  classical
  by_cases hG : e.1 ∈ G.edgeSet <;> by_cases hH : e.1 ∈ H.edgeSet
  · simp [edgeTrialDist_of_mem p hG, hG, hH]
  · simp [edgeTrialDist_of_mem p hG, hG, hH]
  · simp [edgeTrialDist_of_notMem p hG, hG, hH]
  · simp [edgeTrialDist_of_notMem p hG, hG, hH]

/-- Symmetric-difference form of `edgeTrialDist_graphEquivEdgeProfile`: on finite decidable $V$,
the single-edge factor equals $1 - p$ if $e$ lies in $E(G) \triangle E(H)$ and $p$ otherwise. -/
lemma edgeTrialDist_graphEquivEdgeProfile_symmDiff {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℝ) (G H : SimpleGraph V) (e : OffDiagPair V) :
    edgeTrialDist p G e (graphEquivEdgeProfile V H e) =
      if e.1 ∈ symmDiff (edgeFinsetOf G) (edgeFinsetOf H) then 1 - p else p := by
  rw [edgeTrialDist_graphEquivEdgeProfile]
  have hmem : e.1 ∈ symmDiff (edgeFinsetOf G) (edgeFinsetOf H) ↔
      ¬ (e.1 ∈ G.edgeSet ↔ e.1 ∈ H.edgeSet) := by
    rw [Finset.mem_symmDiff, mem_edgeFinsetOf, mem_edgeFinsetOf]
    tauto
  classical
  by_cases h : (e.1 ∈ G.edgeSet ↔ e.1 ∈ H.edgeSet)
  · have hnot : e.1 ∉ symmDiff (edgeFinsetOf G) (edgeFinsetOf H) := by simp [hmem, h]
    simp [h, hnot]
  · have hin : e.1 ∈ symmDiff (edgeFinsetOf G) (edgeFinsetOf H) := by simp [hmem, h]
    simp [h, hin]

/-- The single-edge weights `edgeTrialDist p G e` sum to $1$ over `Bool` for every
$p \in \mathbb{R}$. -/
lemma sum_edgeTrialDist {V : Type*} (p : ℝ) (G : SimpleGraph V) (e : OffDiagPair V) :
    ∑ b : Bool, edgeTrialDist p G e b = 1 := by
  classical
  by_cases he : e.1 ∈ G.edgeSet <;> simp [edgeTrialDist, he]

/-- For $p \in [0, 1]$, `edgeTrialDist p G e` is nonnegative on `Bool`. -/
lemma edgeTrialDist_nonneg {V : Type*} {p : ℝ} (hp : p ∈ Set.Icc 0 1) (G : SimpleGraph V)
    (e : OffDiagPair V) (b : Bool) :
    0 ≤ edgeTrialDist p G e b := by
  rcases hp with ⟨hp0, hp1⟩
  classical
  by_cases he : e.1 ∈ G.edgeSet <;> cases b <;> simp [edgeTrialDist, he] <;> linarith

/-- For $p \in [0, 1]$, `edgeTrialDist p G e` is a finite probability distribution on `Bool`. -/
lemma isProbDist_edgeTrialDist {V : Type*} {p : ℝ} (hp : p ∈ Set.Icc 0 1) (G : SimpleGraph V)
    (e : OffDiagPair V) :
    ProbabilityTheory.IsProbDist (edgeTrialDist p G e) :=
  ProbabilityTheory.isProbDist_iff.mpr ⟨edgeTrialDist_nonneg hp G e, sum_edgeTrialDist p G e⟩

/-- Single-edge Bernoulli `PMF Bool` for the parametric modified Erdős–Rényi model with retention
parameter $p \in [0, 1]$. -/
noncomputable def edgeTrialPMF {V : Type*} (p : unitInterval) (G : SimpleGraph V)
    (e : OffDiagPair V) : PMF Bool :=
  (isProbDist_edgeTrialDist p.2 G e).toPMF

/-- Unfolding formula for `edgeTrialPMF`. -/
lemma edgeTrialPMF_def {V : Type*} (p : unitInterval) (G : SimpleGraph V) (e : OffDiagPair V) :
    edgeTrialPMF p G e = (isProbDist_edgeTrialDist p.2 G e).toPMF := by
  rfl

/-- Pointwise evaluation of `edgeTrialPMF`. -/
@[simp, grind =]
lemma edgeTrialPMF_apply {V : Type*} (p : unitInterval) (G : SimpleGraph V) (e : OffDiagPair V)
    (b : Bool) :
    edgeTrialPMF p G e b = ENNReal.ofReal (edgeTrialDist (p : ℝ) G e b) := by
  rfl

/-- Real point-mass evaluation of `edgeTrialPMF`. -/
@[grind =]
lemma toReal_edgeTrialPMF_apply {V : Type*} (p : unitInterval) (G : SimpleGraph V)
    (e : OffDiagPair V) (b : Bool) :
    (edgeTrialPMF p G e b).toReal = edgeTrialDist (p : ℝ) G e b :=
  (isProbDist_edgeTrialDist p.2 G e).toReal_toPMF_apply b

/-- General parametric two-probability modified Erdős–Rényi graph distribution on a finite vertex
type $V$, constructed genuinely edge-by-edge as the pushforward of the independent product
`ProbabilityTheory.prodPMF` of single-edge Bernoulli trials over `OffDiagPair V`. -/
noncomputable def paramModifiedErdosRenyiPMF {V : Type*} [Fintype V] (p : unitInterval)
    (G : SimpleGraph V) : PMF (SimpleGraph V) := by
  classical
  exact (ProbabilityTheory.prodPMF fun e : OffDiagPair V ↦ edgeTrialPMF p G e).map
    (graphEquivEdgeProfile V).symm

/-- Unfolding formula for `paramModifiedErdosRenyiPMF` on a finite decidable vertex type. -/
lemma paramModifiedErdosRenyiPMF_eq_map_prodPMF {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) (G : SimpleGraph V) :
    paramModifiedErdosRenyiPMF p G =
      (ProbabilityTheory.prodPMF fun e : OffDiagPair V ↦ edgeTrialPMF p G e).map
        (graphEquivEdgeProfile V).symm := by
  unfold paramModifiedErdosRenyiPMF
  congr!

/-- Probability mass function of the modified Erdős–Rényi privacy mechanism with adjacency
parameter $A \in \mathbb{N}$ and privacy budget $\varepsilon \in \mathbb{R}$, obtained by
specializing `paramModifiedErdosRenyiPMF` to `edgeKeepProbUnit A ε`. -/
noncomputable def modifiedErdosRenyiPMF {V : Type*} [Fintype V] (A : ℕ) (ε : ℝ)
    (G : SimpleGraph V) : PMF (SimpleGraph V) :=
  paramModifiedErdosRenyiPMF (edgeKeepProbUnit A ε) G

/-- Unfolding formula for `modifiedErdosRenyiPMF`. -/
lemma modifiedErdosRenyiPMF_def {V : Type*} [Fintype V] (A : ℕ) (ε : ℝ) (G : SimpleGraph V) :
    modifiedErdosRenyiPMF A ε G = paramModifiedErdosRenyiPMF (edgeKeepProbUnit A ε) G := by
  rfl

/-- Output probability measure on `SimpleGraph V` generated by the modified Erdős–Rényi privacy
mechanism on input graph $G$. -/
noncomputable def modifiedErdosRenyiMeasure {V : Type*} [Fintype V] (A : ℕ) (ε : ℝ)
    (G : SimpleGraph V) : Measure (SimpleGraph V) :=
  (modifiedErdosRenyiPMF A ε G).toMeasure

/-- Unfolding formula for `modifiedErdosRenyiMeasure`. -/
lemma modifiedErdosRenyiMeasure_def {V : Type*} [Fintype V] (A : ℕ) (ε : ℝ)
    (G : SimpleGraph V) :
    modifiedErdosRenyiMeasure A ε G = (modifiedErdosRenyiPMF A ε G).toMeasure := by
  rfl

/-- `modifiedErdosRenyiMeasure A ε G` is a probability measure on `SimpleGraph V`. -/
scoped instance isProbabilityMeasure_modifiedErdosRenyiMeasure {V : Type*} [Fintype V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) :
    IsProbabilityMeasure (modifiedErdosRenyiMeasure A ε G) := by
  rw [modifiedErdosRenyiMeasure_def]
  infer_instance

/-- Real transition probability kernel $\mathbb{P}[\mathcal{M}_E(G) = H]$ of the modified
Erdős–Rényi privacy mechanism. -/
noncomputable def modifiedErdosRenyiKernel {V : Type*} [Fintype V] (A : ℕ) (ε : ℝ)
    (G H : SimpleGraph V) : ℝ :=
  (modifiedErdosRenyiPMF A ε G H).toReal

/-- Unfolding formula for `modifiedErdosRenyiKernel`. -/
lemma modifiedErdosRenyiKernel_def {V : Type*} [Fintype V] (A : ℕ) (ε : ℝ)
    (G H : SimpleGraph V) :
    modifiedErdosRenyiKernel A ε G H = (modifiedErdosRenyiPMF A ε G H).toReal := by
  rfl

/-- The real measure assigned by `modifiedErdosRenyiMeasure A ε G` to a singleton `{H}` equals
`modifiedErdosRenyiKernel A ε G H`. -/
@[simp]
lemma modifiedErdosRenyiMeasure_real_singleton {V : Type*} [Fintype V] (A : ℕ) (ε : ℝ)
    (G H : SimpleGraph V) :
    (modifiedErdosRenyiMeasure A ε G).real {H} = modifiedErdosRenyiKernel A ε G H := by
  rw [modifiedErdosRenyiMeasure_def, measureReal_def,
    PMF.toMeasure_apply_singleton _ H (measurableSet_singleton H), modifiedErdosRenyiKernel_def]

end EdgewiseConstruction

/-! ### 3. Edge marginals, mutual independence of edges, and singleton closed form -/

section MarginalsIndependenceAndSingleton

private lemma pmf_map_symm_apply {α β : Type*} (Q : PMF β) (e : α ≃ β) (x : α) :
    (Q.map e.symm) x = Q (e x) := by
  rw [PMF.map_apply, tsum_eq_single (e x)]
  · simp
  · intro b hb
    split_ifs with h
    · exact absurd (by simpa using (congr_arg e h).symm) hb
    · rfl

private lemma toMeasure_prodPMF_eq_pi {ι : Type*} [Fintype ι] {Θ : ι → Type*}
    [∀ i, Fintype (Θ i)] [∀ i, MeasurableSpace (Θ i)] [∀ i, MeasurableSingletonClass (Θ i)]
    (P : ∀ i, PMF (Θ i)) :
    (ProbabilityTheory.prodPMF P).toMeasure = Measure.pi fun i ↦ (P i).toMeasure := by
  classical
  refine Measure.ext_of_singleton fun θ ↦ ?_
  have hsing : ({θ} : Set (∀ i, Θ i)) = Set.univ.pi fun i ↦ {θ i} := by
    ext θ'
    simp [funext_iff]
  have hmeas : MeasurableSet ({θ} : Set (∀ i, Θ i)) := by
    rw [hsing]
    exact MeasurableSet.univ_pi fun i ↦ measurableSet_singleton (θ i)
  rw [PMF.toMeasure_apply_singleton _ θ hmeas, hsing, Measure.pi_pi,
    ProbabilityTheory.prodPMF_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ (θ i) (measurableSet_singleton (θ i))]

/-- Projecting `paramModifiedErdosRenyiPMF p G` onto the Boolean indicator of an off-diagonal pair
$e$ recovers the single-edge Bernoulli law `edgeTrialPMF p G e`. -/
@[simp]
theorem map_edgeIndicator_paramModifiedErdosRenyiPMF {V : Type*} [Fintype V]
    (p : unitInterval) (G : SimpleGraph V) (e : OffDiagPair V) :
    (paramModifiedErdosRenyiPMF p G).map (fun H ↦ graphEquivEdgeProfile V H e) =
      edgeTrialPMF p G e := by
  classical
  rw [paramModifiedErdosRenyiPMF_eq_map_prodPMF, PMF.map_comp]
  have hcomp :
      ((fun H ↦ graphEquivEdgeProfile V H e) ∘ (graphEquivEdgeProfile V).symm) =
        fun b : OffDiagPair V → Bool ↦ b e := by
    funext b
    simp
  rw [hcomp, ProbabilityTheory.map_eval_prodPMF]

/-- Single-edge marginal probability of `paramModifiedErdosRenyiPMF p G`: an off-diagonal pair $e$
appears in $E(H)$ with probability $p$ if $e \in E(G)$ and $1 - p$ if $e \notin E(G)$. -/
theorem paramModifiedErdosRenyi_edge_marginal {V : Type*} [Fintype V]
    (p : unitInterval) (G : SimpleGraph V) (e : OffDiagPair V)
    [Decidable (e.1 ∈ G.edgeSet)] :
    ((paramModifiedErdosRenyiPMF p G).toMeasure).real {H : SimpleGraph V | e.1 ∈ H.edgeSet} =
      if e.1 ∈ G.edgeSet then (p : ℝ) else 1 - (p : ℝ) := by
  have hpre :
      {H : SimpleGraph V | e.1 ∈ H.edgeSet} =
        (fun H : SimpleGraph V ↦ graphEquivEdgeProfile V H e) ⁻¹' {true} := by
    ext H
    simp
  have hmeas : Measurable (fun H : SimpleGraph V ↦ graphEquivEdgeProfile V H e) :=
    Measurable.of_discrete
  rw [hpre, measureReal_def,
    ← PMF.toMeasure_map_apply _ _ _ hmeas (measurableSet_singleton true),
    map_edgeIndicator_paramModifiedErdosRenyiPMF,
    PMF.toMeasure_apply_singleton _ true (measurableSet_singleton true),
    toReal_edgeTrialPMF_apply, edgeTrialDist_true]

/-- Single-edge marginal probability of `modifiedErdosRenyiMeasure A ε G`: an off-diagonal pair $e$
appears in $E(H)$ with probability $\frac{1}{1 + \exp(-\varepsilon / A)}$ when $e \in E(G)$ and
$\frac{\exp(-\varepsilon / A)}{1 + \exp(-\varepsilon / A)}$ when $e \notin E(G)$. -/
theorem modifiedErdosRenyiMeasure_edge_marginal {V : Type*} [Fintype V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) (e : OffDiagPair V)
    [Decidable (e.1 ∈ G.edgeSet)] :
    (modifiedErdosRenyiMeasure A ε G).real {H : SimpleGraph V | e.1 ∈ H.edgeSet} =
      if e.1 ∈ G.edgeSet then 1 / (1 + Real.exp (-ε / (A : ℝ)))
      else Real.exp (-ε / (A : ℝ)) / (1 + Real.exp (-ε / (A : ℝ))) := by
  rw [modifiedErdosRenyiMeasure_def, modifiedErdosRenyiPMF_def,
    paramModifiedErdosRenyi_edge_marginal, coe_edgeKeepProbUnit, one_sub_edgeKeepProb,
    edgeKeepProb_def]

/-- Adjacency form of the single-edge marginal probability under `modifiedErdosRenyiMeasure A ε G`
for any distinct vertices $u \ne v$. -/
theorem modifiedErdosRenyiMeasure_adj_marginal {V : Type*} [Fintype V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) {u v : V} (huv : u ≠ v)
    [Decidable (G.Adj u v)] :
    (modifiedErdosRenyiMeasure A ε G).real {H : SimpleGraph V | H.Adj u v} =
      if G.Adj u v then 1 / (1 + Real.exp (-ε / (A : ℝ)))
      else Real.exp (-ε / (A : ℝ)) / (1 + Real.exp (-ε / (A : ℝ))) := by
  classical
  let e : OffDiagPair V := ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩
  have hset : {H : SimpleGraph V | H.Adj u v} = {H : SimpleGraph V | e.1 ∈ H.edgeSet} := by
    ext H
    simp [e]
  rw [hset, modifiedErdosRenyiMeasure_edge_marginal]
  by_cases hadj : G.Adj u v <;> simp [e, hadj]

/-- Under `(paramModifiedErdosRenyiPMF p G).toMeasure`, the $\binom{|V|}{2}$ Boolean edge
indicators `fun H ↦ graphEquivEdgeProfile V H e` indexed by `e : OffDiagPair V` are mutually
independent. -/
theorem iIndepFun_edgeIndicator_paramModifiedErdosRenyi {V : Type*} [Fintype V]
    (p : unitInterval) (G : SimpleGraph V) :
    ProbabilityTheory.iIndepFun
      (fun (e : OffDiagPair V) (H : SimpleGraph V) ↦ graphEquivEdgeProfile V H e)
      (paramModifiedErdosRenyiPMF p G).toMeasure := by
  classical
  let μ := (paramModifiedErdosRenyiPMF p G).toMeasure
  have hm : ∀ e : OffDiagPair V,
      AEMeasurable (fun H : SimpleGraph V ↦ graphEquivEdgeProfile V H e) μ :=
    fun _ ↦ Measurable.of_discrete.aemeasurable
  rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map hm]
  have hLHS :
      μ.map (fun H (e : OffDiagPair V) ↦ graphEquivEdgeProfile V H e) =
        Measure.pi fun e : OffDiagPair V ↦ (edgeTrialPMF p G e).toMeasure := by
    change (paramModifiedErdosRenyiPMF p G).toMeasure.map (graphEquivEdgeProfile V) = _
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete, paramModifiedErdosRenyiPMF_eq_map_prodPMF,
      PMF.map_comp, Equiv.self_comp_symm, PMF.map_id, toMeasure_prodPMF_eq_pi]
  have hRHS :
      (fun e : OffDiagPair V ↦ μ.map (fun H : SimpleGraph V ↦ graphEquivEdgeProfile V H e)) =
        fun e : OffDiagPair V ↦ (edgeTrialPMF p G e).toMeasure := by
    funext e
    change (paramModifiedErdosRenyiPMF p G).toMeasure.map
        (fun H : SimpleGraph V ↦ graphEquivEdgeProfile V H e) = _
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete, map_edgeIndicator_paramModifiedErdosRenyiPMF]
  rw [hLHS, hRHS]

/-- Under `modifiedErdosRenyiMeasure A ε G`, the $\binom{|V|}{2}$ Boolean edge indicators
`fun H ↦ graphEquivEdgeProfile V H e` indexed by `e : OffDiagPair V` are mutually independent. -/
theorem iIndepFun_edgeIndicator_modifiedErdosRenyi {V : Type*} [Fintype V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) :
    ProbabilityTheory.iIndepFun
      (fun (e : OffDiagPair V) (H : SimpleGraph V) ↦ graphEquivEdgeProfile V H e)
      (modifiedErdosRenyiMeasure A ε G) :=
  iIndepFun_edgeIndicator_paramModifiedErdosRenyi (edgeKeepProbUnit A ε) G

/-- Pointwise evaluation of `paramModifiedErdosRenyiPMF p G` at $H$ as the product of single-edge
factors over `OffDiagPair V`. -/
lemma paramModifiedErdosRenyiPMF_apply_eq_prod {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) (G H : SimpleGraph V) :
    paramModifiedErdosRenyiPMF p G H =
      ∏ e : OffDiagPair V, edgeTrialPMF p G e (graphEquivEdgeProfile V H e) := by
  rw [paramModifiedErdosRenyiPMF_eq_map_prodPMF, pmf_map_symm_apply,
    ProbabilityTheory.prodPMF_apply]

/-- Closed-form singleton probability of `paramModifiedErdosRenyiPMF p G` at any candidate graph
$H$: $(P(H)).\mathrm{toReal} = p^{\binom{|V|}{2} - d_\Delta(E(G), E(H))}
(1 - p)^{d_\Delta(E(G), E(H))}$. -/
theorem paramModifiedErdosRenyiPMF_toReal_apply {V : Type*} [Fintype V]
    (p : unitInterval) (G H : SimpleGraph V) :
    (paramModifiedErdosRenyiPMF p G H).toReal =
      (p : ℝ) ^ ((Fintype.card V).choose 2 - graphEdgeDist G H) *
        (1 - (p : ℝ)) ^ graphEdgeDist G H := by
  classical
  rw [paramModifiedErdosRenyiPMF_eq_map_prodPMF, pmf_map_symm_apply,
    ProbabilityTheory.toReal_prodPMF_apply]
  simp_rw [toReal_edgeTrialPMF_apply, edgeTrialDist_graphEquivEdgeProfile_symmDiff]
  rw [← Equiv.prod_comp (offDiagPairsEquiv V)]
  change (∏ e : offDiagPairs V,
      if e.1 ∈ symmDiff (edgeFinsetOf G) (edgeFinsetOf H) then 1 - (p : ℝ) else (p : ℝ)) = _
  rw [Finset.prod_coe_sort (offDiagPairs V)
    (fun e ↦ if e ∈ symmDiff (edgeFinsetOf G) (edgeFinsetOf H) then 1 - (p : ℝ) else (p : ℝ)),
    Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  let D := symmDiff (edgeFinsetOf G) (edgeFinsetOf H)
  have hD_sub : D ⊆ offDiagPairs V := by
    intro e he
    rw [Finset.mem_symmDiff] at he
    rcases he with ⟨heG, _⟩ | ⟨heH, _⟩
    · exact edgeFinsetOf_subset_offDiagPairs G heG
    · exact edgeFinsetOf_subset_offDiagPairs H heH
  have hfilter_mem : (offDiagPairs V).filter (fun e ↦ e ∈ D) = D := by
    ext e
    exact ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr ⟨hD_sub h, h⟩⟩
  have hfilter_notMem : (offDiagPairs V).filter (fun e ↦ e ∉ D) = offDiagPairs V \ D := by
    ext e
    simp [Finset.mem_sdiff]
  rw [hfilter_mem, hfilter_notMem, Finset.card_sdiff_of_subset hD_sub, card_offDiagPairs,
    ← graphEdgeDist_eq_card_symmDiff, mul_comm]

/-- Singleton transition probability of `modifiedErdosRenyiKernel` in Bernoulli power form:
$\mathbb{P}[\mathcal{M}_E(G) = H] = p^{\binom{|V|}{2} - d_\Delta(E(G), E(H))}
(1 - p)^{d_\Delta(E(G), E(H))}$ where $p = \mathrm{edgeKeepProb}(A, \varepsilon)$. -/
theorem modifiedErdosRenyiKernel_eq_pow {V : Type*} [Fintype V]
    (A : ℕ) (ε : ℝ) (G H : SimpleGraph V) :
    modifiedErdosRenyiKernel A ε G H =
      edgeKeepProb A ε ^ ((Fintype.card V).choose 2 - graphEdgeDist G H) *
        (1 - edgeKeepProb A ε) ^ graphEdgeDist G H := by
  rw [modifiedErdosRenyiKernel_def, modifiedErdosRenyiPMF_def,
    paramModifiedErdosRenyiPMF_toReal_apply, coe_edgeKeepProbUnit]

/-- Exponential-utility closed form of `modifiedErdosRenyiKernel`:
$\mathbb{P}[\mathcal{M}_E(G) = H] =
\frac{\exp(\varepsilon u(G, H) / A)}{(1 + \exp(-\varepsilon / A))^{\binom{|V|}{2}}}$. -/
theorem modifiedErdosRenyiKernel_eq_exp_div {V : Type*} [Fintype V]
    (A : ℕ) (ε : ℝ) (G H : SimpleGraph V) :
    modifiedErdosRenyiKernel A ε G H =
      Real.exp (ε * (graphUtility G H : ℝ) / (A : ℝ)) /
        (1 + Real.exp (-ε / (A : ℝ))) ^ (Fintype.card V).choose 2 := by
  have hk_le : graphEdgeDist G H ≤ (Fintype.card V).choose 2 :=
    graphEdgeDist_le_choose_two G H
  have hk_add : (Fintype.card V).choose 2 - graphEdgeDist G H + graphEdgeDist G H =
      (Fintype.card V).choose 2 :=
    Nat.sub_add_cancel hk_le
  rw [modifiedErdosRenyiKernel_eq_pow, one_sub_edgeKeepProb, edgeKeepProb_def,
    div_pow, div_pow, one_pow, div_mul_div_comm, one_mul, ← pow_add, hk_add,
    ← Real.exp_nat_mul]
  congr 2
  rw [graphUtility_eq_neg_graphEdgeDist, Int.cast_neg, Int.cast_natCast]
  ring

end MarginalsIndependenceAndSingleton

/-! ### 4. Upper-triangular sampling procedure and Chu–Vandermonde decomposition -/

section AlgorithmAndVandermonde

/-- The finite set of strictly upper-triangular ordered vertex pairs $(i, j) \in \mathrm{Fin}\,n
\times \mathrm{Fin}\,n$ with $i < j$, indexing the nested edge loop over $1 \le i < j \le n$. -/
def upperTriangularPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun ij ↦ ij.1 < ij.2

/-- Unfolding formula for `upperTriangularPairs`. -/
lemma upperTriangularPairs_def (n : ℕ) :
    upperTriangularPairs n = Finset.univ.filter fun ij ↦ ij.1 < ij.2 := by
  rfl

/-- Membership characterization for `upperTriangularPairs n`. -/
@[simp, grind =]
lemma mem_upperTriangularPairs {n : ℕ} {ij : Fin n × Fin n} :
    ij ∈ upperTriangularPairs n ↔ ij.1 < ij.2 := by
  simp [upperTriangularPairs]

/-- Computable bijection between the strictly upper-triangular index pairs `upperTriangularPairs n`
and unordered off-diagonal vertex pairs `OffDiagPair (Fin n)`. -/
def upperTriangularEquivOffDiag (n : ℕ) :
    upperTriangularPairs n ≃ OffDiagPair (Fin n) where
  toFun ij :=
    ⟨s(ij.1.1, ij.1.2),
      Sym2.mk_isDiag_iff.not.mpr (ne_of_lt (mem_upperTriangularPairs.mp ij.2))⟩
  invFun e :=
    ⟨Sym2.lift ⟨fun i j : Fin n ↦ (min i j, max i j),
        fun i j ↦ Prod.ext (min_comm i j) (max_comm i j)⟩ e.1, by
      rcases e with ⟨e, he⟩
      refine Sym2.ind (fun i j hij ↦ ?_) e he
      rw [mem_upperTriangularPairs]
      exact min_lt_max.mpr (Sym2.mk_isDiag_iff.not.mp hij)⟩
  left_inv := by
    rintro ⟨⟨i, j⟩, hij⟩
    have hlt : i < j := mem_upperTriangularPairs.mp hij
    apply Subtype.ext
    exact Prod.ext (min_eq_left hlt.le) (max_eq_right hlt.le)
  right_inv := by
    rintro ⟨e, _⟩
    apply Subtype.ext
    change (let p := Sym2.lift ⟨fun i j : Fin n ↦ (min i j, max i j),
        fun i j ↦ Prod.ext (min_comm i j) (max_comm i j)⟩ e; s(p.1, p.2)) = e
    refine Sym2.ind (fun i j ↦ ?_) e
    change s(min i j, max i j) = s(i, j)
    rcases le_total i j with hij | hji
    · rw [min_eq_left hij, max_eq_right hij]
    · rw [min_eq_right hji, max_eq_left hji, Sym2.eq_swap]

/-- The nested loop over $1 \le i < j \le n$ visits exactly $\binom{n}{2}$ vertex pairs. -/
@[simp]
theorem card_upperTriangularPairs (n : ℕ) :
    #(upperTriangularPairs n) = n.choose 2 := by
  rw [← Fintype.card_coe, Fintype.card_congr (upperTriangularEquivOffDiag n),
    card_offDiagPair, Fintype.card_fin]

/-- The $\binom{n}{2}$ steps executed by the upper-triangular sampling procedure are strictly fewer
than the cardinality $2^{\binom{n}{2}}$ of the graph space `GraphSpace n`. -/
theorem card_upperTriangularPairs_lt_card_graphSpace (n : ℕ) :
    #(upperTriangularPairs n) < Fintype.card (GraphSpace n) := by
  rw [card_upperTriangularPairs, card_graphSpace]
  exact Nat.lt_two_pow_self

/-- Single-step Bernoulli weight for pair $(i, j) \in \mathrm{upperTriangularPairs}(n)$: adds edge
$(i, j)$ with probability $p$ if $G.\mathrm{Adj}\,i\,j$ and with probability $1 - p$ otherwise. -/
noncomputable def algEdgeStepDist {n : ℕ} (p : ℝ) (G : SimpleGraph (Fin n))
    (ij : upperTriangularPairs n) (b : Bool) : ℝ := by
  classical
  exact if G.Adj ij.1.1 ij.1.2 then (if b then p else 1 - p) else (if b then 1 - p else p)

/-- Agreement between `algEdgeStepDist` and `edgeTrialDist` along
`upperTriangularEquivOffDiag n`. -/
lemma algEdgeStepDist_eq_edgeTrialDist {n : ℕ} (p : ℝ) (G : SimpleGraph (Fin n))
    (ij : upperTriangularPairs n) (b : Bool) :
    algEdgeStepDist p G ij b = edgeTrialDist p G (upperTriangularEquivOffDiag n ij) b := by
  classical
  have hadj : ((upperTriangularEquivOffDiag n ij).1 ∈ G.edgeSet) ↔ G.Adj ij.1.1 ij.1.2 :=
    SimpleGraph.mem_edgeSet G
  by_cases h : G.Adj ij.1.1 ij.1.2
  · simp [algEdgeStepDist, edgeTrialDist, h, hadj.mpr h]
  · have hnot : (upperTriangularEquivOffDiag n ij).1 ∉ G.edgeSet := fun hm ↦ h (hadj.mp hm)
    simp [algEdgeStepDist, edgeTrialDist, h, hnot]

/-- For $p \in [0, 1]$, `algEdgeStepDist p G ij` is a finite probability distribution on `Bool`. -/
lemma isProbDist_algEdgeStepDist {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (G : SimpleGraph (Fin n)) (ij : upperTriangularPairs n) :
    ProbabilityTheory.IsProbDist (algEdgeStepDist p G ij) := by
  have hEq : algEdgeStepDist p G ij = edgeTrialDist p G (upperTriangularEquivOffDiag n ij) :=
    funext (algEdgeStepDist_eq_edgeTrialDist p G ij)
  rw [hEq]
  exact isProbDist_edgeTrialDist hp G (upperTriangularEquivOffDiag n ij)

/-- Single-step Bernoulli `PMF Bool` for an upper-triangular pair $(i, j)$ with parameter
$p \in [0, 1]$. -/
noncomputable def algEdgeStepPMF {n : ℕ} (p : unitInterval) (G : SimpleGraph (Fin n))
    (ij : upperTriangularPairs n) : PMF Bool :=
  (isProbDist_algEdgeStepDist p.2 G ij).toPMF

/-- `algEdgeStepPMF` agrees with `edgeTrialPMF` composed with `upperTriangularEquivOffDiag n`. -/
@[simp]
lemma algEdgeStepPMF_eq_edgeTrialPMF {n : ℕ} (p : unitInterval) (G : SimpleGraph (Fin n))
    (ij : upperTriangularPairs n) :
    algEdgeStepPMF p G ij = edgeTrialPMF p G (upperTriangularEquivOffDiag n ij) := by
  ext b
  simp [algEdgeStepPMF, algEdgeStepDist_eq_edgeTrialDist]

/-- Graph on `Fin n` assembled from upper-triangular Boolean edge decisions by starting from the
empty edge set and adding $\{i, j\}$ whenever the decision at $(i, j)$ is `true`. -/
def graphFromUpperTriangular {n : ℕ} (c : upperTriangularPairs n → Bool) :
    SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet
    {e : Sym2 (Fin n) | ∃ ij : upperTriangularPairs n, c ij = true ∧ e = s(ij.1.1, ij.1.2)}

/-- `graphFromUpperTriangular` factors through `(graphEquivEdgeProfile (Fin n)).symm` via
`upperTriangularEquivOffDiag n`. -/
lemma graphFromUpperTriangular_eq_symm {n : ℕ} (c : upperTriangularPairs n → Bool) :
    graphFromUpperTriangular c =
      (graphEquivEdgeProfile (Fin n)).symm
        (c ∘ (upperTriangularEquivOffDiag n).symm) := by
  apply SimpleGraph.edgeSet_inj.mp
  ext e
  rw [graphFromUpperTriangular, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨⟨ij, hcij, heq⟩, _⟩ ↦ ?_, fun he ↦ ?_⟩
  · subst heq
    have hm : (upperTriangularEquivOffDiag n ij).1 ∈
        ((graphEquivEdgeProfile (Fin n)).symm
          (c ∘ (upperTriangularEquivOffDiag n).symm)).edgeSet := by
      rw [mem_edgeSet_graphEquivEdgeProfile_symm]
      simp [hcij]
    exact hm
  · have hnd : ¬ e.IsDiag :=
      SimpleGraph.not_isDiag_of_mem_edgeSet _ he
    have hb : (c ∘ (upperTriangularEquivOffDiag n).symm) ⟨e, hnd⟩ = true :=
      (mem_edgeSet_graphEquivEdgeProfile_symm _ ⟨e, hnd⟩).mp he
    refine ⟨⟨(upperTriangularEquivOffDiag n).symm ⟨e, hnd⟩, hb, ?_⟩, hnd⟩
    have happly := (upperTriangularEquivOffDiag n).apply_symm_apply ⟨e, hnd⟩
    exact (congr_arg Subtype.val happly).symm

/-- Algorithmic modified Erdős–Rényi `PMF` on `SimpleGraph (Fin n)` obtained by executing
independent Bernoulli coin flips over `upperTriangularPairs n` and assembling the output graph via
`graphFromUpperTriangular`. -/
noncomputable def algModifiedErdosRenyiPMF (n : ℕ) (A : ℕ) (ε : ℝ)
    (G : SimpleGraph (Fin n)) : PMF (SimpleGraph (Fin n)) :=
  (ProbabilityTheory.prodPMF fun ij : upperTriangularPairs n ↦
    algEdgeStepPMF (edgeKeepProbUnit A ε) G ij).map graphFromUpperTriangular

/-- Unfolding formula for `algModifiedErdosRenyiPMF`. -/
lemma algModifiedErdosRenyiPMF_def (n : ℕ) (A : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) :
    algModifiedErdosRenyiPMF n A ε G =
      (ProbabilityTheory.prodPMF fun ij : upperTriangularPairs n ↦
        algEdgeStepPMF (edgeKeepProbUnit A ε) G ij).map graphFromUpperTriangular := by
  rfl

/-- The upper-triangular $\binom{n}{2}$-step sampling procedure `algModifiedErdosRenyiPMF` defines
the exact same probability distribution on `SimpleGraph (Fin n)` as `modifiedErdosRenyiPMF`. -/
theorem algModifiedErdosRenyiPMF_eq_modifiedErdosRenyiPMF (n : ℕ) (A : ℕ) (ε : ℝ)
    (G : SimpleGraph (Fin n)) :
    algModifiedErdosRenyiPMF n A ε G = modifiedErdosRenyiPMF A ε G := by
  let e := upperTriangularEquivOffDiag n
  let φ : (OffDiagPair (Fin n) → Bool) ≃ (upperTriangularPairs n → Bool) :=
    Equiv.arrowCongr e.symm (Equiv.refl Bool)
  have hfun : graphFromUpperTriangular (n := n) =
      (graphEquivEdgeProfile (Fin n)).symm ∘ φ.symm := by
    funext c
    exact graphFromUpperTriangular_eq_symm c
  rw [algModifiedErdosRenyiPMF_def, hfun, ← PMF.map_comp, modifiedErdosRenyiPMF_def,
    paramModifiedErdosRenyiPMF_eq_map_prodPMF]
  congr 1
  ext b
  rw [pmf_map_symm_apply, ProbabilityTheory.prodPMF_apply, ProbabilityTheory.prodPMF_apply]
  simp_rw [algEdgeStepPMF_eq_edgeTrialPMF]
  change (∏ ij : upperTriangularPairs n,
      edgeTrialPMF (edgeKeepProbUnit A ε) G (e ij) (b (e ij))) =
    ∏ d : OffDiagPair (Fin n), edgeTrialPMF (edgeKeepProbUnit A ε) G d (b d)
  exact Equiv.prod_comp e fun d ↦ edgeTrialPMF (edgeKeepProbUnit A ε) G d (b d)

/-- Edge symmetric-difference distance decomposes additively into deleted edges
$|E(G) \setminus E(H)|$ plus added edges $|E(H) \setminus E(G)|$. -/
theorem graphEdgeDist_eq_card_sdiff_add {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) :
    graphEdgeDist G H =
      #(edgeFinsetOf G \ edgeFinsetOf H) + #(edgeFinsetOf H \ edgeFinsetOf G) := by
  rw [graphEdgeDist_eq_card_symmDiff, Finset.symmDiff_def,
    Finset.card_union_of_disjoint disjoint_sdiff_sdiff]

/-- The finite slice of candidate graphs $H$ on $V$ obtained from $G$ by deleting exactly $\ell$
edges of $G$ and adding exactly $m$ edges not in $G$. -/
noncomputable def deletionAdditionSlice {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (ℓ m : ℕ) : Finset (SimpleGraph V) := by
  classical
  exact Finset.univ.filter fun H ↦
    #(edgeFinsetOf G \ edgeFinsetOf H) = ℓ ∧ #(edgeFinsetOf H \ edgeFinsetOf G) = m

/-- Membership characterization for `deletionAdditionSlice G ℓ m`. -/
@[simp, grind =]
lemma mem_deletionAdditionSlice {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} {ℓ m : ℕ} :
    H ∈ deletionAdditionSlice G ℓ m ↔
      #(edgeFinsetOf G \ edgeFinsetOf H) = ℓ ∧ #(edgeFinsetOf H \ edgeFinsetOf G) = m := by
  classical
  simp [deletionAdditionSlice]

/-- Every candidate graph $H \in \mathrm{deletionAdditionSlice}(G, \ell, m)$ has edge distance
$d_\Delta(E(G), E(H)) = \ell + m$. -/
lemma graphEdgeDist_of_mem_deletionAdditionSlice {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} {ℓ m : ℕ} (hH : H ∈ deletionAdditionSlice G ℓ m) :
    graphEdgeDist G H = ℓ + m := by
  obtain ⟨hℓ, hm⟩ := mem_deletionAdditionSlice.mp hH
  rw [graphEdgeDist_eq_card_sdiff_add, hℓ, hm]

/-- The number of candidate graphs missing $\ell$ edges of $G$ and containing $m$ edges outside $G$
equals $\binom{|E(G)|}{\ell} \binom{|E(G^{\mathrm{c}})|}{m}$. -/
@[simp]
theorem card_deletionAdditionSlice {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (ℓ m : ℕ) :
    #(deletionAdditionSlice G ℓ m) =
      (#(edgeFinsetOf G)).choose ℓ * (#(edgeFinsetOf Gᶜ)).choose m := by
  rw [← Finset.card_powersetCard ℓ (edgeFinsetOf G),
    ← Finset.card_powersetCard m (edgeFinsetOf Gᶜ), ← Finset.card_product]
  refine Finset.card_bij
    (fun H _ ↦ (edgeFinsetOf G \ edgeFinsetOf H, edgeFinsetOf H \ edgeFinsetOf G))
    (fun H hH ↦ ?_) (fun H₁ hH₁ H₂ hH₂ hEq ↦ ?_) (fun DA hDA ↦ ?_)
  · obtain ⟨hℓ, hm⟩ := mem_deletionAdditionSlice.mp hH
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
    refine ⟨⟨Finset.sdiff_subset, hℓ⟩, ⟨?_, hm⟩⟩
    rw [edgeFinsetOf_compl]
    intro e he
    rw [Finset.mem_sdiff] at he ⊢
    exact ⟨edgeFinsetOf_subset_offDiagPairs H he.1, he.2⟩
  · have hpair := Prod.mk.inj hEq
    have hrec : ∀ K : SimpleGraph V,
        (edgeFinsetOf G \ (edgeFinsetOf G \ edgeFinsetOf K)) ∪
          (edgeFinsetOf K \ edgeFinsetOf G) = edgeFinsetOf K := by
      intro K
      ext e
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
    apply edgeFinsetOf_inj.mp
    rw [← hrec H₁, ← hrec H₂, hpair.1, hpair.2]
  · rcases DA with ⟨D, A⟩
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hDA
    rcases hDA with ⟨⟨hD_sub, hD_card⟩, ⟨hA_sub, hA_card⟩⟩
    have hA_off : A ⊆ offDiagPairs V := hA_sub.trans (edgeFinsetOf_subset_offDiagPairs Gᶜ)
    have hA_disj : ∀ e ∈ A, e ∉ edgeFinsetOf G := by
      intro e he
      have hm := hA_sub he
      rw [edgeFinsetOf_compl, Finset.mem_sdiff] at hm
      exact hm.2
    let E : Finset (Sym2 V) := (edgeFinsetOf G \ D) ∪ A
    have hE_sub : E ⊆ offDiagPairs V :=
      Finset.union_subset (Finset.sdiff_subset.trans (edgeFinsetOf_subset_offDiagPairs G)) hA_off
    let H : SimpleGraph V := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
    have hEH : edgeFinsetOf H = E := edgeFinsetOf_fromEdgeSet hE_sub
    have hdel : edgeFinsetOf G \ edgeFinsetOf H = D := by
      rw [hEH]
      ext e
      simp only [E, Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨heG, hnot⟩ ↦ by
          by_contra heD
          exact hnot (Or.inl ⟨heG, heD⟩),
        fun heD ↦ ⟨hD_sub heD, fun h ↦
          h.elim (fun ⟨_, hne⟩ ↦ hne heD) (fun heA ↦ hA_disj e heA (hD_sub heD))⟩⟩
    have hadd : edgeFinsetOf H \ edgeFinsetOf G = A := by
      rw [hEH]
      ext e
      simp only [E, Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨h, heG⟩ ↦ h.elim (fun ⟨hG, _⟩ ↦ absurd hG heG) id,
        fun heA ↦ ⟨Or.inr heA, hA_disj e heA⟩⟩
    refine ⟨H, mem_deletionAdditionSlice.mpr ⟨by rw [hdel, hD_card], by rw [hadd, hA_card]⟩, ?_⟩
    exact Prod.ext hdel hadd

private lemma toMeasure_real_finset {V : Type*} [Finite V] (Q : PMF (SimpleGraph V))
    (S : Finset (SimpleGraph V)) :
    (Q.toMeasure).real (S : Set (SimpleGraph V)) = ∑ H ∈ S, (Q H).toReal := by
  rw [measureReal_def, PMF.toMeasure_apply_finset,
    ENNReal.toReal_sum fun H _ ↦ Q.apply_ne_top H]

/-- Total probability under `paramModifiedErdosRenyiPMF p G` that the output graph misses $\ell$
edges of $G$ and contains $m$ edges outside $G$. -/
theorem paramModifiedErdosRenyi_prob_deletionAdditionSlice {V : Type*}
    [Fintype V] [DecidableEq V] (p : unitInterval) (G : SimpleGraph V) (ℓ m : ℕ) :
    ((paramModifiedErdosRenyiPMF p G).toMeasure).real
        (deletionAdditionSlice G ℓ m : Set (SimpleGraph V)) =
      ((#(edgeFinsetOf G)).choose ℓ : ℝ) * ((#(edgeFinsetOf Gᶜ)).choose m : ℝ) *
        (p : ℝ) ^ ((Fintype.card V).choose 2 - (ℓ + m)) * (1 - (p : ℝ)) ^ (ℓ + m) := by
  rw [toMeasure_real_finset]
  have hcongr : ∀ H ∈ deletionAdditionSlice G ℓ m,
      (paramModifiedErdosRenyiPMF p G H).toReal =
        (p : ℝ) ^ ((Fintype.card V).choose 2 - (ℓ + m)) * (1 - (p : ℝ)) ^ (ℓ + m) := by
    intro H hH
    rw [paramModifiedErdosRenyiPMF_toReal_apply, graphEdgeDist_of_mem_deletionAdditionSlice hH]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_deletionAdditionSlice, nsmul_eq_mul,
    Nat.cast_mul]
  ring

/-- Factored binomial product form for the probability of $\ell$ edge deletions from $E(G)$ and $m$
edge additions from $E(G^{\mathrm{c}})$ under `paramModifiedErdosRenyiPMF p G`. -/
theorem paramModifiedErdosRenyi_prob_deletionAdditionSlice_factored {V : Type*}
    [Fintype V] [DecidableEq V] (p : unitInterval) (G : SimpleGraph V) (ℓ m : ℕ) :
    ((paramModifiedErdosRenyiPMF p G).toMeasure).real
        (deletionAdditionSlice G ℓ m : Set (SimpleGraph V)) =
      (((#(edgeFinsetOf G)).choose ℓ : ℝ) *
          (p : ℝ) ^ (#(edgeFinsetOf G) - ℓ) * (1 - (p : ℝ)) ^ ℓ) *
        (((#(edgeFinsetOf Gᶜ)).choose m : ℝ) *
          (p : ℝ) ^ (#(edgeFinsetOf Gᶜ) - m) * (1 - (p : ℝ)) ^ m) := by
  rw [paramModifiedErdosRenyi_prob_deletionAdditionSlice]
  rcases le_or_gt ℓ #(edgeFinsetOf G) with hℓ | hℓ
  · rcases le_or_gt m #(edgeFinsetOf Gᶜ) with hm | hm
    · have hsub :
          (#(edgeFinsetOf G) - ℓ) + (#(edgeFinsetOf Gᶜ) - m) =
            (Fintype.card V).choose 2 - (ℓ + m) := by
        have htot := card_edgeFinsetOf_add_compl G
        omega
      calc
        ((#(edgeFinsetOf G)).choose ℓ : ℝ) * ((#(edgeFinsetOf Gᶜ)).choose m : ℝ) *
            (p : ℝ) ^ ((Fintype.card V).choose 2 - (ℓ + m)) * (1 - (p : ℝ)) ^ (ℓ + m) =
          ((#(edgeFinsetOf G)).choose ℓ : ℝ) * ((#(edgeFinsetOf Gᶜ)).choose m : ℝ) *
            ((p : ℝ) ^ (#(edgeFinsetOf G) - ℓ) * (p : ℝ) ^ (#(edgeFinsetOf Gᶜ) - m)) *
            ((1 - (p : ℝ)) ^ ℓ * (1 - (p : ℝ)) ^ m) := by
          rw [← pow_add, ← pow_add, hsub]
        _ = _ := by ring
    · rw [Nat.choose_eq_zero_of_lt hm]
      simp
  · rw [Nat.choose_eq_zero_of_lt hℓ]
    simp

/-- Chu–Vandermonde summation over all $\ell + m = k$ decompositions of $k$ edge modifications
between $E(G)$ and $E(G^{\mathrm{c}})$. -/
theorem sum_choose_edgeFinsetOf_mul_pow {V : Type*} [Fintype V]
    (p : unitInterval) (G : SimpleGraph V) (k : ℕ) :
    (∑ ℓ ∈ Finset.range (k + 1),
        ((#(edgeFinsetOf G)).choose ℓ : ℝ) *
          ((#(edgeFinsetOf Gᶜ)).choose (k - ℓ) : ℝ) *
          (p : ℝ) ^ ((Fintype.card V).choose 2 - k) * (1 - (p : ℝ)) ^ k) =
      (((Fintype.card V).choose 2).choose k : ℝ) *
        (p : ℝ) ^ ((Fintype.card V).choose 2 - k) * (1 - (p : ℝ)) ^ k := by
  have hvan :
      ∑ ℓ ∈ Finset.range (k + 1),
          (#(edgeFinsetOf G)).choose ℓ * (#(edgeFinsetOf Gᶜ)).choose (k - ℓ) =
        ((Fintype.card V).choose 2).choose k := by
    rw [← card_edgeFinsetOf_add_compl G, Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hvanR :
      (∑ ℓ ∈ Finset.range (k + 1),
          ((#(edgeFinsetOf G)).choose ℓ : ℝ) * ((#(edgeFinsetOf Gᶜ)).choose (k - ℓ) : ℝ)) =
        (((Fintype.card V).choose 2).choose k : ℝ) := by
    exact_mod_cast hvan
  calc
    (∑ ℓ ∈ Finset.range (k + 1),
        ((#(edgeFinsetOf G)).choose ℓ : ℝ) *
          ((#(edgeFinsetOf Gᶜ)).choose (k - ℓ) : ℝ) *
          (p : ℝ) ^ ((Fintype.card V).choose 2 - k) * (1 - (p : ℝ)) ^ k) =
      (∑ ℓ ∈ Finset.range (k + 1),
          ((#(edgeFinsetOf G)).choose ℓ : ℝ) * ((#(edgeFinsetOf Gᶜ)).choose (k - ℓ) : ℝ)) *
        ((p : ℝ) ^ ((Fintype.card V).choose 2 - k) * (1 - (p : ℝ)) ^ k) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      ring
    _ = _ := by
      rw [hvanR]
      ring

/-- Total probability under `paramModifiedErdosRenyiPMF p G` that the output graph $H$ lies at edge
distance $k$ from $G$, derived by partitioning over $(\ell, k - \ell)$ edge deletions and additions
and applying Chu–Vandermonde. -/
theorem paramModifiedErdosRenyi_prob_graphEdgeDist_eq {V : Type*} [Fintype V]
    (p : unitInterval) (G : SimpleGraph V) (k : ℕ) :
    ((paramModifiedErdosRenyiPMF p G).toMeasure).real
        {H : SimpleGraph V | graphEdgeDist G H = k} =
      (((Fintype.card V).choose 2).choose k : ℝ) *
        (p : ℝ) ^ ((Fintype.card V).choose 2 - k) * (1 - (p : ℝ)) ^ k := by
  classical
  let S : Finset (SimpleGraph V) := Finset.univ.filter fun H ↦ graphEdgeDist G H = k
  have hS_coe : (S : Set (SimpleGraph V)) = {H : SimpleGraph V | graphEdgeDist G H = k} := by
    ext H
    simp [S]
  have hpart : S = (Finset.range (k + 1)).biUnion fun ℓ ↦ deletionAdditionSlice G ℓ (k - ℓ) := by
    ext H
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, mem_deletionAdditionSlice]
    refine ⟨fun hk ↦ ?_, fun ⟨ℓ, _, hd, ha⟩ ↦ ?_⟩
    · refine ⟨#(edgeFinsetOf G \ edgeFinsetOf H), ?_, rfl, ?_⟩
      · have hdist := graphEdgeDist_eq_card_sdiff_add G H
        omega
      · have hdist := graphEdgeDist_eq_card_sdiff_add G H
        omega
    · rw [graphEdgeDist_eq_card_sdiff_add, hd, ha]
      omega
  have hdisj :
      ((Finset.range (k + 1) : Set ℕ)).PairwiseDisjoint
        (fun ℓ ↦ deletionAdditionSlice G ℓ (k - ℓ)) := by
    intro ℓ₁ _ ℓ₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro H h₁ h₂
    exact hne ((mem_deletionAdditionSlice.mp h₁).1.symm.trans (mem_deletionAdditionSlice.mp h₂).1)
  rw [← hS_coe, toMeasure_real_finset, hpart, Finset.sum_biUnion hdisj]
  have hterm : ∀ ℓ ∈ Finset.range (k + 1),
      (∑ H ∈ deletionAdditionSlice G ℓ (k - ℓ), (paramModifiedErdosRenyiPMF p G H).toReal) =
        ((#(edgeFinsetOf G)).choose ℓ : ℝ) *
          ((#(edgeFinsetOf Gᶜ)).choose (k - ℓ) : ℝ) *
          (p : ℝ) ^ ((Fintype.card V).choose 2 - k) * (1 - (p : ℝ)) ^ k := by
    intro ℓ hℓ
    have hkℓ : ℓ + (k - ℓ) = k := Nat.add_sub_of_le (Finset.mem_range_succ_iff.mp hℓ)
    rw [← toMeasure_real_finset, paramModifiedErdosRenyi_prob_deletionAdditionSlice, hkℓ]
  rw [Finset.sum_congr rfl hterm, sum_choose_edgeFinsetOf_mul_pow]

/-- Probability under `modifiedErdosRenyiMeasure A ε G` that the output graph has utility $-k$:
$\mathbb{P}[u(G, \mathcal{M}_E(G)) = -k] = \binom{\binom{|V|}{2}}{k}
\frac{\exp(-\varepsilon k / A)}{(1 + \exp(-\varepsilon / A))^{\binom{|V|}{2}}}$. -/
theorem modifiedErdosRenyiMeasure_prob_graphUtility_eq_neg {V : Type*} [Fintype V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) (k : ℕ) :
    (modifiedErdosRenyiMeasure A ε G).real
        {H : SimpleGraph V | graphUtility G H = -(k : ℤ)} =
      (((Fintype.card V).choose 2).choose k : ℝ) *
        Real.exp (-(ε * (k : ℝ)) / (A : ℝ)) /
          (1 + Real.exp (-ε / (A : ℝ))) ^ (Fintype.card V).choose 2 := by
  have hset :
      {H : SimpleGraph V | graphUtility G H = -(k : ℤ)} =
        {H : SimpleGraph V | graphEdgeDist G H = k} := by
    ext H
    simp [graphUtility_eq_neg_graphEdgeDist]
  rw [hset, modifiedErdosRenyiMeasure_def, modifiedErdosRenyiPMF_def,
    paramModifiedErdosRenyi_prob_graphEdgeDist_eq, coe_edgeKeepProbUnit]
  rcases le_or_gt k ((Fintype.card V).choose 2) with hk | hk
  · have hk_add : (Fintype.card V).choose 2 - k + k = (Fintype.card V).choose 2 :=
      Nat.sub_add_cancel hk
    rw [one_sub_edgeKeepProb, edgeKeepProb_def, div_pow, div_pow, one_pow, mul_assoc,
      div_mul_div_comm, one_mul, ← pow_add, hk_add, ← Real.exp_nat_mul, ← mul_div_assoc]
    congr 3
    ring
  · rw [Nat.choose_eq_zero_of_lt hk]
    simp

end AlgorithmAndVandermonde

/-! ### 5. Limiting behavior at $\varepsilon = 0$ and as $\varepsilon \to \infty$ -/

section LimitingBehavior

/-- At $\varepsilon = 0$, `modifiedErdosRenyiKernel A 0 G H` assigns the uniform probability
$(1 / 2)^{\binom{|V|}{2}}$ to every candidate graph $H$, independent of the sensitive input $G$. -/
theorem modifiedErdosRenyiKernel_zero_eps {V : Type*} [Fintype V]
    (A : ℕ) (G H : SimpleGraph V) :
    modifiedErdosRenyiKernel A 0 G H = (1 / 2 : ℝ) ^ (Fintype.card V).choose 2 := by
  have hk : graphEdgeDist G H ≤ (Fintype.card V).choose 2 := graphEdgeDist_le_choose_two G H
  rw [modifiedErdosRenyiKernel_eq_pow, edgeKeepProb_zero_right]
  have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hsub, ← pow_add, Nat.sub_add_cancel hk]

/-- On the empty input graph $\bot$, `paramModifiedErdosRenyiPMF p ⊥` induces Mathlib's binomial
random graph law `SimpleGraph.binomialRandom V (σ p)` with edge probability $1 - p$. -/
theorem paramModifiedErdosRenyiMeasure_bot {V : Type*} [Fintype V] (p : unitInterval) :
    (paramModifiedErdosRenyiPMF p (⊥ : SimpleGraph V)).toMeasure =
      SimpleGraph.binomialRandom V (σ p) := by
  refine Measure.ext_of_measureReal_singleton fun H ↦ ?_
  have hcard : H.edgeSet.ncard = #(edgeFinsetOf H) := by
    rw [← coe_edgeFinsetOf, Set.ncard_coe_finset]
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ H (measurableSet_singleton H),
    paramModifiedErdosRenyiPMF_toReal_apply, graphEdgeDist_bot_left,
    measureReal_def, SimpleGraph.binomialRandom_singleton, Nat.card_eq_fintype_card, hcard,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.coe_toReal,
    ENNReal.coe_toReal, coe_toNNReal, coe_toNNReal, symm_symm, coe_symm_eq, mul_comm]

/-- At $p = 1 / 2$, `paramModifiedErdosRenyiPMF` coincides with Mathlib's conventional Erdős–Rényi
binomial random graph `SimpleGraph.binomialRandom V (1 / 2)` for every sensitive input graph $G$. -/
theorem paramModifiedErdosRenyiMeasure_half {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (paramModifiedErdosRenyiPMF ⟨1 / 2, by constructor <;> norm_num⟩ G).toMeasure =
      SimpleGraph.binomialRandom V ⟨1 / 2, by constructor <;> norm_num⟩ := by
  let half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  change (paramModifiedErdosRenyiPMF half G).toMeasure = SimpleGraph.binomialRandom V half
  refine Measure.ext_of_measureReal_singleton fun H ↦ ?_
  have hcard : H.edgeSet.ncard = #(edgeFinsetOf H) := by
    rw [← coe_edgeFinsetOf, Set.ncard_coe_finset]
  have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hk₁ : graphEdgeDist G H ≤ (Fintype.card V).choose 2 := graphEdgeDist_le_choose_two G H
  have hk₂ : #(edgeFinsetOf H) ≤ (Fintype.card V).choose 2 := card_edgeFinsetOf_le_choose_two H
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ H (measurableSet_singleton H),
    paramModifiedErdosRenyiPMF_toReal_apply, measureReal_def,
    SimpleGraph.binomialRandom_singleton, Nat.card_eq_fintype_card, hcard,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.coe_toReal,
    ENNReal.coe_toReal, coe_toNNReal, coe_toNNReal, coe_symm_eq]
  change (1 / 2 : ℝ) ^ ((Fintype.card V).choose 2 - graphEdgeDist G H) *
      (1 - 1 / 2 : ℝ) ^ graphEdgeDist G H =
    (1 / 2 : ℝ) ^ #(edgeFinsetOf H) *
      (1 - 1 / 2 : ℝ) ^ ((Fintype.card V).choose 2 - #(edgeFinsetOf H))
  rw [hsub, ← pow_add, ← pow_add, Nat.sub_add_cancel hk₁, Nat.add_sub_of_le hk₂]

/-- At $\varepsilon = 0$, the modified Erdős–Rényi privacy mechanism ignores the sensitive input
graph $G$ and coincides with Mathlib's uniform binomial random graph
`SimpleGraph.binomialRandom V (1 / 2)`. -/
theorem modifiedErdosRenyiMeasure_zero_eps {V : Type*} [Fintype V]
    (A : ℕ) (G : SimpleGraph V) :
    modifiedErdosRenyiMeasure A 0 G =
      SimpleGraph.binomialRandom V ⟨1 / 2, by constructor <;> norm_num⟩ := by
  rw [modifiedErdosRenyiMeasure_def, modifiedErdosRenyiPMF_def, edgeKeepProbUnit_zero_right,
    paramModifiedErdosRenyiMeasure_half]

/-- As $\varepsilon \to \infty$ (with $A > 0$), the probability that the modified Erdős–Rényi
mechanism outputs its unmodified sensitive input graph $G$ converges to $1$. -/
theorem tendsto_modifiedErdosRenyiKernel_self_atTop {V : Type*} [Fintype V] {A : ℕ}
    (hA : 0 < A) (G : SimpleGraph V) :
    Tendsto (fun ε ↦ modifiedErdosRenyiKernel A ε G G) atTop (𝓝 1) := by
  have hEq :
      (fun ε ↦ modifiedErdosRenyiKernel A ε G G) =
        fun ε ↦ edgeKeepProb A ε ^ (Fintype.card V).choose 2 := by
    funext ε
    rw [modifiedErdosRenyiKernel_eq_pow, graphEdgeDist_self, Nat.sub_zero, pow_zero, mul_one]
  rw [hEq]
  simpa only [one_pow] using (tendsto_edgeKeepProb_atTop hA).pow ((Fintype.card V).choose 2)

/-- As $\varepsilon \to \infty$ (with $A > 0$), the probability that the modified Erdős–Rényi
mechanism outputs any graph $H \ne G$ converges to $0$. -/
theorem tendsto_modifiedErdosRenyiKernel_of_ne_atTop {V : Type*} [Fintype V] {A : ℕ}
    (hA : 0 < A) {G H : SimpleGraph V} (hGH : H ≠ G) :
    Tendsto (fun ε ↦ modifiedErdosRenyiKernel A ε G H) atTop (𝓝 0) := by
  have hk_ne : graphEdgeDist G H ≠ 0 :=
    fun h0 ↦ hGH (graphEdgeDist_eq_zero_iff.mp h0).symm
  have hkeep :
      Tendsto (fun ε ↦ edgeKeepProb A ε ^ ((Fintype.card V).choose 2 - graphEdgeDist G H))
        atTop (𝓝 1) := by
    simpa only [one_pow] using
      (tendsto_edgeKeepProb_atTop hA).pow ((Fintype.card V).choose 2 - graphEdgeDist G H)
  have hflip :
      Tendsto (fun ε ↦ (1 - edgeKeepProb A ε) ^ graphEdgeDist G H) atTop (𝓝 0) := by
    have hsub : Tendsto (fun ε ↦ 1 - edgeKeepProb A ε) atTop (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub (tendsto_edgeKeepProb_atTop hA)
    rw [sub_self] at hsub
    simpa only [zero_pow hk_ne] using hsub.pow (graphEdgeDist G H)
  have hprod := hkeep.mul hflip
  rw [mul_zero] at hprod
  simpa only [← modifiedErdosRenyiKernel_eq_pow] using hprod

/-- At $p = 1$ (corresponding to $\varepsilon = \infty$, where privacy is absent),
`paramModifiedErdosRenyiPMF 1 G` equals the point mass `PMF.pure G`, outputting the sensitive
input graph $G$ with no modifications. -/
theorem paramModifiedErdosRenyiPMF_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    paramModifiedErdosRenyiPMF 1 G = PMF.pure G := by
  ext H
  rw [← ENNReal.ofReal_toReal ((paramModifiedErdosRenyiPMF 1 G).apply_ne_top H),
    paramModifiedErdosRenyiPMF_toReal_apply, Set.Icc.coe_one, sub_self, one_pow, one_mul,
    PMF.pure_apply]
  by_cases hHG : H = G
  · subst hHG
    simp
  · have hne : graphEdgeDist G H ≠ 0 :=
      fun h0 ↦ hHG (graphEdgeDist_eq_zero_iff.mp h0).symm
    simp [zero_pow hne, hHG]

/-- Measure form of `paramModifiedErdosRenyiPMF_one`: at $p = 1$, the output distribution is the
Dirac measure `Measure.dirac G` concentrated on the unmodified sensitive input graph $G$. -/
theorem paramModifiedErdosRenyiMeasure_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (paramModifiedErdosRenyiPMF 1 G).toMeasure = Measure.dirac G := by
  rw [paramModifiedErdosRenyiPMF_one, PMF.toMeasure_pure]

end LimitingBehavior

end Papers.arxiv_2509_25431
