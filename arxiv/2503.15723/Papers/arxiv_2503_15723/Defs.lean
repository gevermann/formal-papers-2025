module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lee, Francisco Pernice, Amit
   Rajaraman, Ilias Zadik, "The Fundamental Limits of Recovering Planted Subgraphs",
   arXiv:2503.15723v1, https://arxiv.org/abs/2503.15723v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.ExpectationThreshold
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import PaperLib.Statistics.Bayesian.MeanSquareError
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Sym.Card

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Core Definitions (`arxiv-2503.15723`)

Core definitions and basic API lemmas for Daniel Lee, Francisco Pernice, Amit Rajaraman, and Ilias
Zadik, *"The Fundamental Limits of Recovering Planted Subgraphs"* (`arXiv:2503.15723`): weakly
dense graph sequences, graph-cuts and cut densities, modified subgraph expectation thresholds
$\varphi_q$ and $\tilde{\varphi}_q$, modified fractional expectation thresholds $\psi_q$, weak
recovery thresholds, and the planted subset and planted subgraph models.

## Main declarations

- `Papers.«arxiv-2503.15723».IsWeaklyDense`
- `Papers.«arxiv-2503.15723».GraphCut`, `rhoCut`, `edgeThresh`, `rhoThresh`, `rhoTildeThresh`,
  `phiThresh`, `phiTildeThresh`
- `Papers.«arxiv-2503.15723».IsQFracCover`, `fracCoverEnergy`, `fracCoverHalfThresh`, `psiThresh`
- `Papers.«arxiv-2503.15723».bernoulliFinsetMeasure`, `indicatorVec`, `plantedSubsetJoint`,
  `plantedSubsetMMSE`, `minimaxRate`
- `Papers.«arxiv-2503.15723».isoCopies`, `graphEdgeFinset`, `graphEdgeEquiv`,
  `graphIndicatorVec`, `plantedSubgraphJoint`, `plantedSubgraphMMSE`
- `Papers.«arxiv-2503.15723».epsRecoveryThresh`, `IsWeakRecoveryThresholdAt`,
  `HasWeakRecoveryThreshold`, `weakRecoveryThresh`

## Source correspondence

- `intro3_iz.tex:20-31`, `76-80`, `177-183`; `non-sparse_iz.tex:15-41`, `364-404`;
  `appendix_iz.tex:68-73`, `212`.
-/

@[expose] public section

namespace Papers.arxiv_2503_15723

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory

/-! ### 1. Weakly Dense Graphs, Graph-Cuts, and $\varphi_q / \tilde{\varphi}_q$ Thresholds -/

/-- A sequence of graphs `H n` on `Fin n` is *weakly dense* (`dfn:weak_dense`) if
`|H_n| / (v(H_n) log v(H_n)) → +∞` as `n → ∞`, where `v(H_n)` is the support vertex count. -/
def IsWeaklyDense (H : (n : ℕ) → SimpleGraph (Fin n)) : Prop :=
  Filter.Tendsto
    (fun n ↦ ((H n).edgeSet.ncard : ℝ) /
      (((H n).support.ncard : ℝ) * Real.log ((H n).support.ncard : ℝ)))
    Filter.atTop Filter.atTop

lemma isWeaklyDense_def (H : (n : ℕ) → SimpleGraph (Fin n)) :
    IsWeaklyDense H ↔
      Filter.Tendsto
        (fun n ↦ ((H n).edgeSet.ncard : ℝ) /
          (((H n).support.ncard : ℝ) * Real.log ((H n).support.ncard : ℝ)))
        Filter.atTop Filter.atTop := Iff.rfl

lemma IsWeaklyDense.eventually_two_le_support {H : (n : ℕ) → SimpleGraph (Fin n)}
    (hH : IsWeaklyDense H) : ∀ᶠ n in Filter.atTop, 2 ≤ (H n).support.ncard := by
  filter_upwards [hH.eventually_gt_atTop 0] with n hn
  by_contra hlt
  have hle : (H n).support.ncard ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with hv | hv <;> simp [hv] at hn

lemma IsWeaklyDense.eventually_mul_log_le {H : (n : ℕ) → SimpleGraph (Fin n)}
    (hH : IsWeaklyDense H) (C : ℝ) :
    ∀ᶠ n in Filter.atTop,
      C * ((H n).support.ncard : ℝ) * Real.log ((H n).support.ncard : ℝ) ≤
        ((H n).edgeSet.ncard : ℝ) := by
  filter_upwards [hH.eventually_two_le_support, hH.eventually_ge_atTop C] with n hv hC
  have hvpos : (0 : ℝ) < (H n).support.ncard := by exact_mod_cast (by omega : 0 < _)
  have hlogpos : 0 < Real.log ((H n).support.ncard : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < _))
  have hden : 0 < ((H n).support.ncard : ℝ) * Real.log ((H n).support.ncard : ℝ) :=
    mul_pos hvpos hlogpos
  rw [le_div_iff₀ hden] at hC
  linarith

/-- A graph-cut `J = (V, S, E)` on vertex type `V'` (`dfn:graph_cut`): `S ⊆ V`, and every edge of
`E` lies in `K_V \ K_S`. -/
@[ext]
structure GraphCut (V' : Type*) where
  /-- Ambient vertex set `V`. -/
  vertices : Finset V'
  /-- Base vertex subset `S ⊆ V` modulo which edges are cut. -/
  base : Finset V'
  /-- Cut edge graph `E` having at most one endpoint in `S`. -/
  edges : SimpleGraph V'
  /-- Inclusion of the base vertex set `S` in `V`. -/
  base_subset : base ⊆ vertices
  /-- Every edge of `E` lies inside `V` and does not have both endpoints in `S`. -/
  adj_mem : ∀ u v, edges.Adj u v → u ∈ vertices ∧ v ∈ vertices ∧ ¬ (u ∈ base ∧ v ∈ base)

/-- Number of edges in a graph-cut `J`. -/
noncomputable def GraphCut.edgeCount {V' : Type*} (J : GraphCut V') : ℕ :=
  J.edges.edgeSet.ncard

lemma GraphCut.edgeCount_def {V' : Type*} (J : GraphCut V') :
    J.edgeCount = J.edges.edgeSet.ncard := rfl

/-- Number of non-base vertices `|V \ S|` in a graph-cut `J`. -/
def GraphCut.vertexCount {V' : Type*} [DecidableEq V'] (J : GraphCut V') : ℕ :=
  (J.vertices \ J.base).card

lemma GraphCut.vertexCount_def {V' : Type*} [DecidableEq V'] (J : GraphCut V') :
    J.vertexCount = (J.vertices \ J.base).card := rfl

/-- Cut density `ρ(J) = |E| / |V \ S|` in `ℝ≥0∞`, with `0 / 0 = 0` and `(>0) / 0 = ⊤`
(`def:rho`). -/
noncomputable def GraphCut.rho {V' : Type*} [DecidableEq V'] (J : GraphCut V') : ℝ≥0∞ :=
  (J.edgeCount : ℝ≥0∞) / (J.vertexCount : ℝ≥0∞)

lemma GraphCut.rho_def {V' : Type*} [DecidableEq V'] (J : GraphCut V') :
    J.rho = (J.edgeCount : ℝ≥0∞) / (J.vertexCount : ℝ≥0∞) := rfl

/-- The relative cut density `ρ(K | T) = |K \ T| / |V(K) \ V(T)|` in `ℝ≥0∞` (`def:rho_2`), where
`V(G) = G.support` is the non-isolated vertex set. -/
noncomputable def rhoCut {V' : Type*} (K T : SimpleGraph V') : ℝ≥0∞ :=
  ((K \ T).edgeSet.ncard : ℝ≥0∞) / ((K.support \ T.support).ncard : ℝ≥0∞)

lemma rhoCut_def {V' : Type*} (K T : SimpleGraph V') :
    rhoCut K T = ((K \ T).edgeSet.ncard : ℝ≥0∞) / ((K.support \ T.support).ncard : ℝ≥0∞) := rfl

/-- Graph-cut realization of `K | T` when `T ≤ K` and every edge of `K \ T` has an endpoint
outside `V(T)`. -/
noncomputable def graphCutOf {V' : Type*} [Fintype V'] (K T : SimpleGraph V')
    (hTK : T.support ⊆ K.support)
    (hcut : ∀ u v, (K \ T).Adj u v → ¬ (u ∈ T.support ∧ v ∈ T.support)) :
    GraphCut V' :=
  by classical
    exact
      { vertices := K.support.toFinset
        base := T.support.toFinset
        edges := K \ T
        base_subset := fun x hx ↦ Set.mem_toFinset.mpr (hTK (Set.mem_toFinset.mp hx))
        adj_mem := fun u v huv ↦
          ⟨Set.mem_toFinset.mpr ⟨v, huv.1⟩, Set.mem_toFinset.mpr ⟨u, huv.1.symm⟩,
            fun ⟨h1, h2⟩ ↦ hcut u v huv ⟨Set.mem_toFinset.mp h1, Set.mem_toFinset.mp h2⟩⟩ }

lemma graphCutOf_rho {V' : Type*} [Fintype V'] [DecidableEq V'] (K T : SimpleGraph V')
    (hTK : T.support ⊆ K.support)
    (hcut : ∀ u v, (K \ T).Adj u v → ¬ (u ∈ T.support ∧ v ∈ T.support)) :
    (graphCutOf K T hTK hcut).rho = rhoCut K T := by
  classical
  simp only [GraphCut.rho, GraphCut.edgeCount, GraphCut.vertexCount, graphCutOf, rhoCut]
  congr 2
  rw [← Set.ncard_coe_finset, Finset.coe_sdiff]
  simp

/-- Threshold conversion `n ^ (-1 / r)` on `ℝ≥0∞`, mapping `0 ↦ 0`, `⊤ ↦ 1`, and finite
`r > 0` to `(n : ℝ) ^ (- (r.toReal)⁻¹)`. -/
noncomputable def edgeThresh (n : ℕ) (r : ℝ≥0∞) : ℝ :=
  if r = 0 then 0 else (n : ℝ) ^ (- ((r⁻¹).toReal))

lemma edgeThresh_def (n : ℕ) (r : ℝ≥0∞) :
    edgeThresh n r = if r = 0 then 0 else (n : ℝ) ^ (- ((r⁻¹).toReal)) := rfl

@[simp]
lemma edgeThresh_zero (n : ℕ) : edgeThresh n 0 = 0 := by simp [edgeThresh]

@[simp]
lemma edgeThresh_top (n : ℕ) : edgeThresh n ⊤ = 1 := by simp [edgeThresh]

lemma edgeThresh_nonneg (n : ℕ) (r : ℝ≥0∞) : 0 ≤ edgeThresh n r := by
  rw [edgeThresh_def]
  split_ifs
  · exact le_rfl
  · positivity

lemma edgeThresh_le_one {n : ℕ} (hn : 1 ≤ n) (r : ℝ≥0∞) : edgeThresh n r ≤ 1 := by
  rw [edgeThresh_def]
  split_ifs with hr
  · exact zero_le_one
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn)
      (neg_nonpos.mpr ENNReal.toReal_nonneg)

lemma edgeThresh_mono {n : ℕ} (hn : 1 ≤ n) : Monotone (edgeThresh n) := by
  intro r₁ r₂ hr
  by_cases h1 : r₁ = 0
  · subst h1; simpa using edgeThresh_nonneg n r₂
  · have h2 : r₂ ≠ 0 := ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr h1) hr)
    simp only [edgeThresh_def, h1, h2, ↓reduceIte]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) <|
      neg_le_neg (ENNReal.toReal_mono (by simp [h1]) (ENNReal.inv_le_inv.mpr hr))

lemma edgeThresh_strictMono {n : ℕ} (hn : 2 ≤ n) : StrictMono (edgeThresh n) := by
  intro r₁ r₂ hr
  by_cases h1 : r₁ = 0
  · subst h1
    simp only [edgeThresh_def, hr.ne', ↓reduceIte]
    exact Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _
  · have h2 : r₂ ≠ 0 := ((pos_iff_ne_zero.mpr h1).trans hr).ne'
    simp only [edgeThresh_def, h1, h2, ↓reduceIte]
    refine Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < n)) ?_
    rw [neg_lt_neg_iff]
    refine ENNReal.toReal_strict_mono ?_ (ENNReal.inv_strictAnti hr)
    simp [h1]

/-- The minimax cut-density threshold `ρ_q` (`eq:rho_q`, `appendix_iz.tex:69`), defined for
`q ∈ [0, 1]`. -/
noncomputable def rhoThresh {V' : Type*} (H : SimpleGraph V') (q : ℝ) : ℝ≥0∞ :=
  ⨅ (S : SimpleGraph V') (_ : S ≤ H) (_ : (S.edgeSet.ncard : ℝ) ≤ q * (H.edgeSet.ncard : ℝ)),
    ⨆ (J : SimpleGraph V') (_ : S < J) (_ : J ≤ H), rhoCut J S

lemma rhoThresh_def {V' : Type*} (H : SimpleGraph V') (q : ℝ) :
    rhoThresh H q =
      ⨅ (S : SimpleGraph V') (_ : S ≤ H) (_ : (S.edgeSet.ncard : ℝ) ≤ q * (H.edgeSet.ncard : ℝ)),
        ⨆ (J : SimpleGraph V') (_ : S < J) (_ : J ≤ H), rhoCut J S := rfl

/-- The max-min cut-density threshold `ρ̃_q` (`th:min-max-duality`, `appendix_iz.tex:530`). -/
noncomputable def rhoTildeThresh {V' : Type*} (H : SimpleGraph V') (q : ℝ) : ℝ≥0∞ :=
  ⨆ (J : SimpleGraph V') (_ : J ≤ H),
    ⨅ (S : SimpleGraph V') (_ : S ≤ J) (_ : (S.edgeSet.ncard : ℝ) ≤ q * (H.edgeSet.ncard : ℝ)),
      rhoCut J S

lemma rhoTildeThresh_def {V' : Type*} (H : SimpleGraph V') (q : ℝ) :
    rhoTildeThresh H q =
      ⨆ (J : SimpleGraph V') (_ : J ≤ H),
        ⨅ (S : SimpleGraph V') (_ : S ≤ J) (_ : (S.edgeSet.ncard : ℝ) ≤ q * (H.edgeSet.ncard : ℝ)),
          rhoCut J S := rfl

/-- The `q`-modified subgraph expectation threshold `φ_q` (`intro3_iz.tex:78`). -/
noncomputable def phiThresh (n : ℕ) (H : SimpleGraph (Fin n)) (q : ℝ) : ℝ :=
  if 1 ≤ q then 0 else edgeThresh n (rhoThresh H q)

lemma phiThresh_def (n : ℕ) (H : SimpleGraph (Fin n)) (q : ℝ) :
    phiThresh n H q = if 1 ≤ q then 0 else edgeThresh n (rhoThresh H q) := rfl

@[simp]
lemma phiThresh_one (n : ℕ) (H : SimpleGraph (Fin n)) : phiThresh n H 1 = 0 := by
  simp [phiThresh]

lemma phiThresh_of_lt_one {n : ℕ} (H : SimpleGraph (Fin n)) {q : ℝ} (hq : q < 1) :
    phiThresh n H q = edgeThresh n (rhoThresh H q) := by
  simp [phiThresh, hq.not_ge]

/-- The swapped max-min threshold `φ̃_q` (`lem:ease`, `appendix_iz.tex:212`). -/
noncomputable def phiTildeThresh (n : ℕ) (H : SimpleGraph (Fin n)) (q : ℝ) : ℝ :=
  if 1 ≤ q then 0 else edgeThresh n (rhoTildeThresh H q)

lemma phiTildeThresh_def (n : ℕ) (H : SimpleGraph (Fin n)) (q : ℝ) :
    phiTildeThresh n H q = if 1 ≤ q then 0 else edgeThresh n (rhoTildeThresh H q) := rfl

lemma phiTildeThresh_of_lt_one {n : ℕ} (H : SimpleGraph (Fin n)) {q : ℝ} (hq : q < 1) :
    phiTildeThresh n H q = edgeThresh n (rhoTildeThresh H q) := by
  simp [phiTildeThresh, hq.not_ge]

lemma phiThresh_nonneg (n : ℕ) (H : SimpleGraph (Fin n)) (q : ℝ) : 0 ≤ phiThresh n H q := by
  rw [phiThresh_def]
  split_ifs
  · exact le_rfl
  · exact edgeThresh_nonneg n _

lemma phiThresh_le_one {n : ℕ} (hn : 1 ≤ n) (H : SimpleGraph (Fin n)) (q : ℝ) :
    phiThresh n H q ≤ 1 := by
  rw [phiThresh_def]
  split_ifs
  · exact zero_le_one
  · exact edgeThresh_le_one hn _

lemma phiThresh_anti {n : ℕ} (hn : 1 ≤ n) (H : SimpleGraph (Fin n)) {q₁ q₂ : ℝ}
    (hq : q₁ ≤ q₂) : phiThresh n H q₂ ≤ phiThresh n H q₁ := by
  by_cases h2 : 1 ≤ q₂
  · simp only [phiThresh_def, h2, ↓reduceIte]
    by_cases h1 : 1 ≤ q₁
    · simp [h1]
    · simp only [h1, ↓reduceIte]; exact edgeThresh_nonneg n _
  · have h1 : ¬ 1 ≤ q₁ := fun h ↦ h2 (h.trans hq)
    simp only [phiThresh_def, h2, h1, ↓reduceIte]
    refine edgeThresh_mono hn ?_
    refine iInf₂_mono fun S _ ↦ iInf_mono' fun hS ↦ ⟨hS.trans (mul_le_mul_of_nonneg_right hq
      (Nat.cast_nonneg _)), le_rfl⟩

/-! ### 2. Monotone Properties, Fractional Covers, and $\psi_q$ Thresholds -/

/-- The `q`-modified fractional cover class `W_S` (`non-sparse_iz.tex:397-402`): functions
`w : Finset X → ℝ` with values in `[0, 1]`, supported on `S ⊆ T` and `q * k ≤ |T|`, and summing
to at least `1` over subsets of each `A ∈ 𝒜` containing `S`. -/
def IsQFracCover {X : Type*} (k : ℕ) (𝒜 : Set (Finset X)) (q : ℝ) (S : Finset X)
    (w : Finset X → ℝ) : Prop :=
  (∀ T, w T ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ T, w T ≠ 0 → S ⊆ T ∧ q * (k : ℝ) ≤ (T.card : ℝ)) ∧
  (∀ A ∈ 𝒜, S ⊆ A → 1 ≤ ∑ T ∈ A.powerset, w T)

lemma isQFracCover_def {X : Type*} (k : ℕ) (𝒜 : Set (Finset X)) (q : ℝ) (S : Finset X)
    (w : Finset X → ℝ) :
    IsQFracCover k 𝒜 q S w ↔
      (∀ T, w T ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ T, w T ≠ 0 → S ⊆ T ∧ q * (k : ℝ) ≤ (T.card : ℝ)) ∧
      (∀ A ∈ 𝒜, S ⊆ A → 1 ≤ ∑ T ∈ A.powerset, w T) := Iff.rfl

/-- Expectation cost `ℰ_w(p) = ∑_T w(T) p^{|T \ S|}` (`non-sparse_iz.tex:396`). -/
noncomputable def fracCoverEnergy {X : Type*} [Fintype X] [DecidableEq X] (S : Finset X)
    (w : Finset X → ℝ) (p : ℝ) : ℝ :=
  ∑ T : Finset X, w T * p ^ (T \ S).card

lemma fracCoverEnergy_def {X : Type*} [Fintype X] [DecidableEq X] (S : Finset X)
    (w : Finset X → ℝ) (p : ℝ) :
    fracCoverEnergy S w p = ∑ T : Finset X, w T * p ^ (T \ S).card := rfl

/-- Generalized inverse `ℰ_w^{-1}(1/2)` defined as `sSup {p ∈ [0, 1] | ℰ_w(p) ≤ 1/2}`. -/
noncomputable def fracCoverHalfThresh {X : Type*} [Fintype X] [DecidableEq X] (S : Finset X)
    (w : Finset X → ℝ) : ℝ :=
  sSup {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ fracCoverEnergy S w p ≤ 1 / 2}

lemma fracCoverHalfThresh_def {X : Type*} [Fintype X] [DecidableEq X] (S : Finset X)
    (w : Finset X → ℝ) :
    fracCoverHalfThresh S w =
      sSup {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ fracCoverEnergy S w p ≤ 1 / 2} := rfl

/-- The `q`-modified fractional expectation threshold `ψ_q` (`non-sparse_iz.tex:391-404`). -/
noncomputable def psiThresh {X : Type*} [Fintype X] [DecidableEq X] (k : ℕ)
    (𝒜 : Set (Finset X)) (q : ℝ) : ℝ :=
  if 1 ≤ q then 0 else
    sInf ((fun S : Finset X ↦ sSup ((fracCoverHalfThresh S) ''
      {w : Finset X → ℝ | IsQFracCover k 𝒜 q S w})) ''
      {S : Finset X | (S.card : ℝ) ≤ q * (k : ℝ)})

lemma psiThresh_def {X : Type*} [Fintype X] [DecidableEq X] (k : ℕ) (𝒜 : Set (Finset X))
    (q : ℝ) :
    psiThresh k 𝒜 q =
      if 1 ≤ q then 0 else
        sInf ((fun S : Finset X ↦ sSup ((fracCoverHalfThresh S) ''
          {w : Finset X → ℝ | IsQFracCover k 𝒜 q S w})) ''
          {S : Finset X | (S.card : ℝ) ≤ q * (k : ℝ)}) := rfl

@[simp]
lemma psiThresh_one {X : Type*} [Fintype X] [DecidableEq X] (k : ℕ) (𝒜 : Set (Finset X)) :
    psiThresh k 𝒜 1 = 0 := by
  simp [psiThresh]

lemma psiThresh_of_lt_one {X : Type*} [Fintype X] [DecidableEq X] (k : ℕ) (𝒜 : Set (Finset X))
    {q : ℝ} (hq : q < 1) :
    psiThresh k 𝒜 q =
      sInf ((fun S : Finset X ↦ sSup ((fracCoverHalfThresh S) ''
        {w : Finset X → ℝ | IsQFracCover k 𝒜 q S w})) ''
        {S : Finset X | (S.card : ℝ) ≤ q * (k : ℝ)}) := by
  simp [psiThresh, hq.not_ge]

/-! ### 3. Planted Subset Model, Planted Subgraph Model, and Nishimori Identities -/

lemma measurableSet_singleton_finset {X : Type*} [Finite X] (A : Finset X) :
    MeasurableSet ({A} : Set (Finset X)) := by
  classical
  have _ : Fintype X := Fintype.ofFinite X
  rw [show ({A} : Set (Finset X)) =
      (⋂ x ∈ A, {s : Finset X | x ∈ s}) ∩ (⋂ x ∈ Aᶜ, {s : Finset X | x ∉ s}) by
    ext s
    simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_compl,
      Set.mem_ofPred_eq, Finset.ext_iff]
    exact ⟨fun h ↦ ⟨fun x hx ↦ (h x).mpr hx, fun x hx hs ↦ hx ((h x).mp hs)⟩,
      fun ⟨h1, h2⟩ x ↦ ⟨fun hs ↦ by_contra fun hx ↦ h2 x hx hs, fun hx ↦ h1 x hx⟩⟩]
  exact (A.measurableSet_biInter fun x _ ↦ measurableSet_mem_finset x).inter
    (Aᶜ.measurableSet_biInter fun x _ ↦ measurableSet_notMem_finset x)

lemma measurableSet_of_finite_finset {X : Type*} [Finite X] (S : Set (Finset X)) :
    MeasurableSet S := by
  rw [← (Set.toFinite S).coe_toFinset]
  simpa [Set.biUnion_of_singleton] using
    (Set.toFinite S).toFinset.measurableSet_biUnion fun A _ ↦ measurableSet_singleton_finset A

lemma measurable_of_finite_finset {X α : Type*} [Finite X] [MeasurableSpace α]
    (f : Finset X → α) : Measurable f :=
  fun s _ ↦ measurableSet_of_finite_finset (f ⁻¹' s)

lemma measurable_of_finite_finset_prod {X Y α : Type*} [Finite X] [Finite Y] [MeasurableSpace α]
    (f : Finset X × Finset Y → α) : Measurable f := by
  intro s _
  have hfin : (f ⁻¹' s).Finite := Set.toFinite _
  rw [← hfin.coe_toFinset, show ((hfin.toFinset : Set (Finset X × Finset Y))) =
      ⋃ p ∈ hfin.toFinset, ({p.1} : Set (Finset X)) ×ˢ ({p.2} : Set (Finset Y)) by
    ext ⟨a, b⟩; simp]
  exact hfin.toFinset.measurableSet_biUnion fun p _ ↦
    (measurableSet_singleton_finset p.1).prod (measurableSet_singleton_finset p.2)

private lemma measure_finset_sum_apply {α β : Type*} [MeasurableSpace α]
    (s : Finset β) (f : β → Measure α) (t : Set α) :
    (∑ b ∈ s, f b) t = ∑ b ∈ s, f b t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => simp [Finset.sum_insert hb, ih]

/-- The `p`-biased Bernoulli product measure on `Finset X`, defined directly from
`BooleanFunction.pBiasedWeight`. -/
noncomputable def bernoulliFinsetMeasure (X : Type*) [Fintype X] (p : unitInterval) :
    Measure (Finset X) :=
  by classical exact
    ∑ A : Finset X, ENNReal.ofReal (BooleanFunction.pBiasedWeight (p : ℝ) A) • Measure.dirac A

lemma bernoulliFinsetMeasure_def (X : Type*) [Fintype X] (p : unitInterval) :
    bernoulliFinsetMeasure X p =
      ∑ A : Finset X,
        ENNReal.ofReal (BooleanFunction.pBiasedWeight (p : ℝ) A) • Measure.dirac A := by
  unfold bernoulliFinsetMeasure
  exact Finset.sum_congr (by ext A; simp) fun _ _ ↦ rfl

@[simp]
lemma bernoulliFinsetMeasure_singleton (X : Type*) [Fintype X] (p : unitInterval)
    (A : Finset X) :
    bernoulliFinsetMeasure X p {A} = ENNReal.ofReal (BooleanFunction.pBiasedWeight (p : ℝ) A) := by
  classical
  rw [bernoulliFinsetMeasure_def, measure_finset_sum_apply Finset.univ _ {A}]
  have hterm : ∀ B : Finset X,
      (ENNReal.ofReal (BooleanFunction.pBiasedWeight (p : ℝ) B) • Measure.dirac B) {A} =
        if B = A then ENNReal.ofReal (BooleanFunction.pBiasedWeight (p : ℝ) A) else 0 := fun B ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton_finset A)]
    by_cases hBA : B = A
    · subst hBA; simp
    · simp [hBA]
  simp_rw [hterm]
  simp

@[simp]
lemma bernoulliFinsetMeasure_real_singleton (X : Type*) [Fintype X] (p : unitInterval)
    (A : Finset X) :
    (bernoulliFinsetMeasure X p).real {A} = BooleanFunction.pBiasedWeight (p : ℝ) A := by
  rw [measureReal_def, bernoulliFinsetMeasure_singleton,
    ENNReal.toReal_ofReal (BooleanFunction.pBiasedWeight_nonneg p.2 A)]

instance instIsProbabilityMeasureBernoulliFinsetMeasure (X : Type*) [Fintype X]
    (p : unitInterval) : IsProbabilityMeasure (bernoulliFinsetMeasure X p) := by
  refine ⟨?_⟩
  rw [bernoulliFinsetMeasure_def, measure_finset_sum_apply Finset.univ _ Set.univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun A _ ↦ BooleanFunction.pBiasedWeight_nonneg p.2 A),
    BooleanFunction.sum_pBiasedWeight_eq_one, ENNReal.ofReal_one]

lemma integral_bernoulliFinsetMeasure {X E : Type*} [Fintype X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (p : unitInterval) (f : Finset X → E) :
    ∫ A, f A ∂(bernoulliFinsetMeasure X p) =
      ∑ A : Finset X, BooleanFunction.pBiasedWeight (p : ℝ) A • f A := by
  let _ : MeasurableSingletonClass (Finset X) := ⟨measurableSet_singleton_finset⟩
  have hint : Integrable f (bernoulliFinsetMeasure X p) := Integrable.of_finite
  rw [integral_fintype hint]
  exact Finset.sum_congr rfl fun A _ ↦ by rw [bernoulliFinsetMeasure_real_singleton]

/-- Indicator vector `1_A ∈ EuclideanSpace ℝ (Fin d)` of `A : Finset X` under `e : X ≃ Fin d`. -/
noncomputable def finsetIndicatorVec {X : Type*} {d : ℕ} (e : X ≃ Fin d) (A : Finset X) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ by classical exact if e.symm i ∈ A then (1 : ℝ) else 0)

lemma finsetIndicatorVec_def {X : Type*} {d : ℕ} (e : X ≃ Fin d) (A : Finset X) (i : Fin d)
    [Decidable (e.symm i ∈ A)] :
    finsetIndicatorVec e A i = if e.symm i ∈ A then (1 : ℝ) else 0 := by
  simp only [finsetIndicatorVec, PiLp.toLp_apply]
  by_cases h : e.symm i ∈ A <;> simp [h]

lemma inner_finsetIndicatorVec {X : Type*} {d : ℕ} [DecidableEq X] (e : X ≃ Fin d)
    (A B : Finset X) :
    inner ℝ (finsetIndicatorVec e A) (finsetIndicatorVec e B) = ((A ∩ B).card : ℝ) := by
  classical
  let _ : Fintype X := Fintype.ofEquiv (Fin d) e.symm
  rw [PiLp.inner_apply, Fintype.sum_equiv e.symm _ (fun x ↦
    if x ∈ A ∧ x ∈ B then (1 : ℝ) else 0) fun i ↦ ?_]
  · simp only [← Finset.mem_inter, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  · change inner ℝ (finsetIndicatorVec e A i) (finsetIndicatorVec e B i) = _
    simp only [finsetIndicatorVec_def, RCLike.inner_apply, conj_trivial]
    by_cases hA : e.symm i ∈ A <;> by_cases hB : e.symm i ∈ B <;> simp [hA, hB]

lemma norm_sq_finsetIndicatorVec {X : Type*} {d : ℕ} (e : X ≃ Fin d) (A : Finset X) :
    ‖finsetIndicatorVec e A‖ ^ 2 = (A.card : ℝ) := by
  classical
  rw [← real_inner_self_eq_norm_sq, inner_finsetIndicatorVec, Finset.inter_self]

/-- Canonical indicator vector of `A : Finset X` in `EuclideanSpace ℝ (Fin (Fintype.card X))`. -/
noncomputable def indicatorVec (X : Type*) [Fintype X] (A : Finset X) :
    EuclideanSpace ℝ (Fin (Fintype.card X)) :=
  finsetIndicatorVec (Fintype.equivFin X) A

lemma indicatorVec_def (X : Type*) [Fintype X] (A : Finset X) :
    indicatorVec X A = finsetIndicatorVec (Fintype.equivFin X) A := rfl

lemma inner_indicatorVec {X : Type*} [Fintype X] [DecidableEq X] (A B : Finset X) :
    inner ℝ (indicatorVec X A) (indicatorVec X B) = ((A ∩ B).card : ℝ) :=
  inner_finsetIndicatorVec _ A B

lemma norm_sq_indicatorVec {X : Type*} [Fintype X] (A : Finset X) :
    ‖indicatorVec X A‖ ^ 2 = (A.card : ℝ) :=
  norm_sq_finsetIndicatorVec _ A

/-- Joint distribution `(A, A ∪ X_p)` of the planted subset model (`non-sparse_iz.tex:364`). -/
noncomputable def plantedSubsetJoint (X : Type*) [Fintype X]
    (π : Measure (Finset X)) (p : unitInterval) : Measure (Finset X × Finset X) :=
  by classical exact (π.prod (bernoulliFinsetMeasure X p)).map (fun ω ↦ (ω.1, ω.1 ∪ ω.2))

lemma plantedSubsetJoint_def (X : Type*) [Fintype X] [DecidableEq X]
    (π : Measure (Finset X)) (p : unitInterval) :
    plantedSubsetJoint X π p =
      (π.prod (bernoulliFinsetMeasure X p)).map (fun ω ↦ (ω.1, ω.1 ∪ ω.2)) := by
  unfold plantedSubsetJoint
  congr 2
  funext ω
  congr 1
  ext x
  simp

instance instIsProbabilityMeasurePlantedSubsetJoint (X : Type*) [Fintype X]
    (π : Measure (Finset X)) [IsProbabilityMeasure π] (p : unitInterval) :
    IsProbabilityMeasure (plantedSubsetJoint X π p) := by
  classical
  rw [plantedSubsetJoint_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_of_finite_finset_prod _).aemeasurable).mpr inferInstance

/-- Normalized MMSE `MMSE_N(p, π)` of the planted subset model (`non-sparse_iz.tex:376`). -/
noncomputable def plantedSubsetMMSE (X : Type*) [Fintype X] (k : ℕ)
    (π : Measure (Finset X)) (p : unitInterval) : ℝ :=
  (1 / (k : ℝ)) * ∫ ω, ‖indicatorVec X ω.1 -
    (plantedSubsetJoint X π p)[fun ω' ↦ indicatorVec X ω'.1 |
      MeasurableSpace.comap Prod.snd inferInstance] ω‖ ^ 2 ∂(plantedSubsetJoint X π p)

lemma plantedSubsetMMSE_def (X : Type*) [Fintype X] (k : ℕ)
    (π : Measure (Finset X)) (p : unitInterval) :
    plantedSubsetMMSE X k π p =
      (1 / (k : ℝ)) * ∫ ω, ‖indicatorVec X ω.1 -
        (plantedSubsetJoint X π p)[fun ω' ↦ indicatorVec X ω'.1 |
          MeasurableSpace.comap Prod.snd inferInstance] ω‖ ^ 2 ∂(plantedSubsetJoint X π p) := rfl

lemma plantedSubsetMMSE_eq_mmseGiven {X : Type*} [Fintype X] (hk : 0 < Fintype.card X)
    (k : ℕ) (π : Measure (Finset X)) (p : unitInterval) :
    plantedSubsetMMSE X k π p =
      ((Fintype.card X : ℝ) / (k : ℝ)) *
        mmseGiven (plantedSubsetJoint X π p) (fun ω ↦ indicatorVec X ω.1) Prod.snd := by
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [plantedSubsetMMSE_def, mmseGiven_def, mmse_def]
  ring_nf
  simp [hcard]

lemma plantedSubsetMMSE_nonneg (X : Type*) [Fintype X] (k : ℕ)
    (π : Measure (Finset X)) (p : unitInterval) :
    0 ≤ plantedSubsetMMSE X k π p :=
  mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Minimax rate `MinMax(𝒜, p) = sup_π MMSE_N(p, π)` over priors supported on `𝒜`
(`non-sparse_iz.tex:380`). -/
noncomputable def minimaxRate {X : Type*} [Fintype X] (k : ℕ)
    (𝒜 : Set (Finset X)) (p : unitInterval) : ℝ :=
  sSup {plantedSubsetMMSE X k π p | (π : Measure (Finset X))
    (_ : IsProbabilityMeasure π) (_ : ∀ᵐ A ∂π, A ∈ 𝒜)}

lemma minimaxRate_def {X : Type*} [Fintype X] (k : ℕ) (𝒜 : Set (Finset X)) (p : unitInterval) :
    minimaxRate k 𝒜 p = sSup {plantedSubsetMMSE X k π p | (π : Measure (Finset X))
      (_ : IsProbabilityMeasure π) (_ : ∀ᵐ A ∂π, A ∈ 𝒜)} := rfl

/-- Set of isomorphic copies of `H` on vertex type `V`. -/
def isoCopies {V : Type*} (H : SimpleGraph V) : Set (SimpleGraph V) :=
  {H' : SimpleGraph V | Nonempty (H ≃g H')}

lemma isoCopies_def {V : Type*} (H : SimpleGraph V) :
    isoCopies H = {H' : SimpleGraph V | Nonempty (H ≃g H')} := rfl

@[simp]
lemma mem_isoCopies_iff {V : Type*} {H H' : SimpleGraph V} :
    H' ∈ isoCopies H ↔ Nonempty (H ≃g H') := Iff.rfl

lemma self_mem_isoCopies {V : Type*} (H : SimpleGraph V) : H ∈ isoCopies H :=
  ⟨SimpleGraph.Iso.refl⟩

lemma isoCopies_nonempty {V : Type*} (H : SimpleGraph V) : (isoCopies H).Nonempty :=
  ⟨H, self_mem_isoCopies H⟩

lemma isProbabilityMeasure_uniformOn_isoCopies {V : Type*} [Finite V] (H : SimpleGraph V) :
    IsProbabilityMeasure (uniformOn (isoCopies H)) :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _) (isoCopies_nonempty H)

/-- Graph isomorphisms preserve the number of edges. -/
lemma iso_edgeSet_ncard_eq {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : G.edgeSet.ncard = H.edgeSet.ncard := by
  refine Set.ncard_congr (fun x _ ↦ Sym2.map e x) (fun x hx ↦ ?_) (fun a _ b _ h ↦ ?_)
    (fun y hy ↦ ?_)
  · induction x using Sym2.ind with | _ u v =>
    simpa using e.map_rel_iff.mpr hx
  · exact Sym2.map.injective e.injective h
  · refine ⟨Sym2.map e.symm y, ?_, by simp [Sym2.map_map]⟩
    induction y using Sym2.ind with | _ u v =>
    simpa using e.symm.map_rel_iff.mpr hy

/-- Canonical `Finset (GraphEdge V)` edge-set of a graph `G : SimpleGraph V`. -/
noncomputable def graphEdgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Finset (BooleanFunction.GraphEdge V) :=
  by classical exact Finset.univ.filter (fun e ↦ e.1 ∈ G.edgeSet)

lemma graphEdgeFinset_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidablePred (· ∈ G.edgeSet)] :
    graphEdgeFinset G =
      Finset.univ.filter (fun e : BooleanFunction.GraphEdge V ↦ e.1 ∈ G.edgeSet) := by
  classical
  unfold graphEdgeFinset
  congr 1
  ext e; simp

@[simp]
lemma mem_graphEdgeFinset_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (e : BooleanFunction.GraphEdge V) :
    e ∈ graphEdgeFinset G ↔ e.1 ∈ G.edgeSet := by
  classical
  simp [graphEdgeFinset_def]

@[simp]
lemma card_graphEdgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (graphEdgeFinset G).card = G.edgeSet.ncard := by
  classical
  have hfin : G.edgeSet.Finite := Set.toFinite _
  rw [← Set.ncard_coe_finset, ← hfin.coe_toFinset]
  refine Set.ncard_congr (fun e _ ↦ e.1) (fun e he ↦ ?_)
    (fun a b _ _ h ↦ Subtype.ext h) (fun x hx ↦ ?_)
  · simpa using (mem_graphEdgeFinset_iff G e).mp he
  · refine ⟨⟨x, G.not_isDiag_of_mem_edgeSet (by simpa using hx)⟩, ?_, rfl⟩
    simpa [mem_graphEdgeFinset_iff] using hx

@[simp]
lemma graphEdgeFinset_le_iff {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V} :
    graphEdgeFinset G₁ ⊆ graphEdgeFinset G₂ ↔ G₁ ≤ G₂ := by
  simp only [Finset.subset_iff, mem_graphEdgeFinset_iff, SimpleGraph.le_iff_adj]
  constructor
  · intro h u v huv
    exact @h ⟨s(u, v), by simp [huv.ne]⟩ huv
  · intro h e he
    rcases e with ⟨e', he'⟩
    induction e' using Sym2.ind with | _ u v =>
    exact @h u v (by simpa using he)

@[simp]
lemma graphEdgeFinset_sup {V : Type*} [Fintype V] [DecidableEq V] (G₁ G₂ : SimpleGraph V) :
    graphEdgeFinset (G₁ ⊔ G₂) = graphEdgeFinset G₁ ∪ graphEdgeFinset G₂ := by
  ext e
  simp only [mem_graphEdgeFinset_iff, Finset.mem_union, SimpleGraph.edgeSet_sup, Set.mem_union]

@[simp]
lemma graphEdgeFinset_inf {V : Type*} [Fintype V] [DecidableEq V] (G₁ G₂ : SimpleGraph V) :
    graphEdgeFinset (G₁ ⊓ G₂) = graphEdgeFinset G₁ ∩ graphEdgeFinset G₂ := by
  ext e
  simp only [mem_graphEdgeFinset_iff, Finset.mem_inter, SimpleGraph.edgeSet_inf,
    Set.mem_inter_iff]

/-- Equivalence between `SimpleGraph V` and `Finset (BooleanFunction.GraphEdge V)`. -/
noncomputable def graphEdgeEquiv (V : Type*) [Fintype V] :
    SimpleGraph V ≃ Finset (BooleanFunction.GraphEdge V) where
  toFun := graphEdgeFinset
  invFun E := SimpleGraph.fromEdgeSet (Subtype.val '' (E : Set (BooleanFunction.GraphEdge V)))
  left_inv G := by
    ext u v
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_image, Finset.mem_coe,
      mem_graphEdgeFinset_iff, ne_eq]
    constructor
    · rintro ⟨⟨e, h1, h2⟩, _⟩; rw [h2] at h1; exact h1
    · intro huv; exact ⟨⟨⟨s(u, v), by simp [huv.ne]⟩, huv, rfl⟩, huv.ne⟩
  right_inv E := by
    ext e
    simp only [mem_graphEdgeFinset_iff, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
      Set.mem_image, Finset.mem_coe, Sym2.mem_diagSet]
    exact ⟨fun ⟨⟨e', he', hval⟩, _⟩ ↦ Subtype.ext hval ▸ he', fun he ↦ ⟨⟨e, he, rfl⟩, e.2⟩⟩

lemma graphEdgeEquiv_apply {V : Type*} [Fintype V] (G : SimpleGraph V) :
    graphEdgeEquiv V G = graphEdgeFinset G := rfl

/-- Indicator vector `1_G` of a graph `G : SimpleGraph (Fin n)` on `GraphEdge (Fin n)`. -/
noncomputable def graphIndicatorVec (n : ℕ) (G : SimpleGraph (Fin n)) :
    EuclideanSpace ℝ (Fin (Fintype.card (BooleanFunction.GraphEdge (Fin n)))) :=
  indicatorVec (BooleanFunction.GraphEdge (Fin n)) (graphEdgeFinset G)

lemma graphIndicatorVec_def (n : ℕ) (G : SimpleGraph (Fin n)) :
    graphIndicatorVec n G =
      indicatorVec (BooleanFunction.GraphEdge (Fin n)) (graphEdgeFinset G) := rfl

lemma inner_graphIndicatorVec (n : ℕ) (G₁ G₂ : SimpleGraph (Fin n)) :
    inner ℝ (graphIndicatorVec n G₁) (graphIndicatorVec n G₂) =
      ((G₁ ⊓ G₂).edgeSet.ncard : ℝ) := by
  classical
  rw [graphIndicatorVec_def, graphIndicatorVec_def, inner_indicatorVec,
    ← graphEdgeFinset_inf, card_graphEdgeFinset]

lemma norm_sq_graphIndicatorVec (n : ℕ) (G : SimpleGraph (Fin n)) :
    ‖graphIndicatorVec n G‖ ^ 2 = (G.edgeSet.ncard : ℝ) := by
  rw [graphIndicatorVec_def, norm_sq_indicatorVec, card_graphEdgeFinset]

/-- Joint distribution `(H*, G) = (H*, H* ⊔ G₀)` of the planted subgraph model
(`intro3_iz.tex:20-25`). -/
noncomputable def plantedSubgraphJoint (n : ℕ) (H : SimpleGraph (Fin n)) (p : unitInterval) :
    Measure (SimpleGraph (Fin n) × SimpleGraph (Fin n)) :=
  ((uniformOn (isoCopies H)).prod G(Fin n, p)).map (fun ω ↦ (ω.1, ω.1 ⊔ ω.2))

lemma plantedSubgraphJoint_def (n : ℕ) (H : SimpleGraph (Fin n)) (p : unitInterval) :
    plantedSubgraphJoint n H p =
      ((uniformOn (isoCopies H)).prod G(Fin n, p)).map (fun ω ↦ (ω.1, ω.1 ⊔ ω.2)) := rfl

instance instIsProbabilityMeasurePlantedSubgraphJoint (n : ℕ) (H : SimpleGraph (Fin n))
    (p : unitInterval) : IsProbabilityMeasure (plantedSubgraphJoint n H p) := by
  let _ := isProbabilityMeasure_uniformOn_isoCopies H
  rw [plantedSubgraphJoint_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_of_countable _).aemeasurable).mpr inferInstance

/-- Normalized MMSE `MMSE_n(p)` of the planted subgraph model (`eq:def-mmse`, `intro3_iz.tex:29`).
-/
noncomputable def plantedSubgraphMMSE (n : ℕ) (H : SimpleGraph (Fin n)) (p : unitInterval) : ℝ :=
  (1 / (H.edgeSet.ncard : ℝ)) * ∫ ω,
    ‖graphIndicatorVec n ω.1 - (plantedSubgraphJoint n H p)[fun ω' ↦
      graphIndicatorVec n ω'.1 | MeasurableSpace.comap Prod.snd inferInstance] ω‖ ^ 2
    ∂(plantedSubgraphJoint n H p)

lemma plantedSubgraphMMSE_def (n : ℕ) (H : SimpleGraph (Fin n)) (p : unitInterval) :
    plantedSubgraphMMSE n H p =
      (1 / (H.edgeSet.ncard : ℝ)) * ∫ ω,
        ‖graphIndicatorVec n ω.1 - (plantedSubgraphJoint n H p)[fun ω' ↦
          graphIndicatorVec n ω'.1 | MeasurableSpace.comap Prod.snd inferInstance] ω‖ ^ 2
        ∂(plantedSubgraphJoint n H p) := rfl

lemma plantedSubgraphMMSE_nonneg (n : ℕ) (H : SimpleGraph (Fin n)) (p : unitInterval) :
    0 ≤ plantedSubgraphMMSE n H p :=
  mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- The `ε`-recovery threshold `p_ε(H_n)` (`intro3_iz.tex:179`). -/
noncomputable def epsRecoveryThresh (n : ℕ) (H : SimpleGraph (Fin n)) (ε : ℝ) : ℝ :=
  sSup {p : ℝ | ∃ hp : p ∈ Set.Icc (0 : ℝ) 1, plantedSubgraphMMSE n H ⟨p, hp⟩ ≤ 1 - ε}

lemma epsRecoveryThresh_def (n : ℕ) (H : SimpleGraph (Fin n)) (ε : ℝ) :
    epsRecoveryThresh n H ε =
      sSup {p : ℝ | ∃ hp : p ∈ Set.Icc (0 : ℝ) 1, plantedSubgraphMMSE n H ⟨p, hp⟩ ≤ 1 - ε} := rfl

/-- `H_n` has a sharp weak recovery threshold at `ε₀ ∈ (0, 1)` (`intro3_iz.tex:180-182`). -/
def IsWeakRecoveryThresholdAt (H : (n : ℕ) → SimpleGraph (Fin n)) (ε₀ : ℝ) : Prop :=
  ε₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      Filter.Tendsto (fun n ↦ epsRecoveryThresh n (H n) ε / epsRecoveryThresh n (H n) ε₀)
        Filter.atTop (nhds 1)

lemma isWeakRecoveryThresholdAt_def (H : (n : ℕ) → SimpleGraph (Fin n)) (ε₀ : ℝ) :
    IsWeakRecoveryThresholdAt H ε₀ ↔
      ε₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
          Filter.Tendsto (fun n ↦ epsRecoveryThresh n (H n) ε / epsRecoveryThresh n (H n) ε₀)
            Filter.atTop (nhds 1) := Iff.rfl

/-- `H_n` has a sharp weak recovery threshold (`intro3_iz.tex:180-182`). -/
def HasWeakRecoveryThreshold (H : (n : ℕ) → SimpleGraph (Fin n)) : Prop :=
  ∃ ε₀ : ℝ, IsWeakRecoveryThresholdAt H ε₀

lemma hasWeakRecoveryThreshold_def (H : (n : ℕ) → SimpleGraph (Fin n)) :
    HasWeakRecoveryThreshold H ↔ ∃ ε₀ : ℝ, IsWeakRecoveryThresholdAt H ε₀ := Iff.rfl

/-- Chosen sharp weak recovery threshold `p_WR(H)` (`intro3_iz.tex:182`). -/
noncomputable def weakRecoveryThresh (H : (n : ℕ) → SimpleGraph (Fin n)) (n : ℕ) : ℝ :=
  by classical exact
    if h : HasWeakRecoveryThreshold H then epsRecoveryThresh n (H n) h.choose else 0

lemma weakRecoveryThresh_def (H : (n : ℕ) → SimpleGraph (Fin n)) (n : ℕ) :
    weakRecoveryThresh H n =
      by classical exact
        if h : HasWeakRecoveryThreshold H then epsRecoveryThresh n (H n) h.choose else 0 := rfl

end Papers.arxiv_2503_15723
