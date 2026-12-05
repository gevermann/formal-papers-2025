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

public import Papers.arxiv_2503_15723.Onion
public import PaperLib.Optimization.LinearProgramming.StandardForm

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Find

/-!
# Charikar Graph-Cut LP Relaxation and Greedy Merging (`arxiv-2503.15723`)

Formalizes Section `\label{sec:charikar}` (`appendix_iz.tex:141-181`, supporting
`\label{lem:onion-universality}`(c), proved under standard Lean axioms):

1. **Charikar graph-cut LP (`appendix_iz.tex:144-167`)**: defines `IsSubGraphCut`,
   `IsCharikarCutLPFeasible`, `charikarCutLPObj`, and `charikarCutLPVal` on `GraphCut V'`, bridges
   to standard-form LP matrices (`charikarLPMatrix`, `exists_isPrimalOptimal_charikarLP`), and
   proves `charikarCutLP_ge_rho`, `charikarCutLP_ge_rhoCut`, `charikarCutLP_rounding` (via
   `clampLPWeights` and `thresholdGraphCut`), `charikarCutLPVal_eq_max_rho`, and
   `charikarCutLPVal_graphCutOf_eq_max_rhoCut`.
2. **Greedy merging of maximal-density steps (`appendix_iz.tex:168-181`)**: given any chain
   `Jtilde 0 = ⊥, ..., Jtilde ℓ = H` of `IsRhoMaximizer` steps, defines `greedyRunEnd`,
   `greedyMergeIdx`, and `greedyMergeLen` and proves `greedyMerge_isMaximalRhoMaximizer`,
   `greedyMerge_length_eq_onionLength`, and `greedyMerge_eq_onionLayer`.
-/

@[expose] public section

namespace Papers.arxiv_2503_15723

open SimpleGraph
open scoped ENNReal Finset Matrix

/-! ### 1. Charikar Graph-Cut Linear Program and Threshold Rounding -/

section CharikarLP

/-- Sub-cut relation on `GraphCut V'`: `Kcut` shares the same base `S`, has `Kcut.vertices ⊆
Jcut.vertices`, and `Kcut.edges ≤ Jcut.edges`. -/
def IsSubGraphCut {V' : Type*} (Kcut Jcut : GraphCut V') : Prop :=
  Kcut.base = Jcut.base ∧ Kcut.vertices ⊆ Jcut.vertices ∧ Kcut.edges ≤ Jcut.edges
lemma isSubGraphCut_def {V' : Type*} (Kcut Jcut : GraphCut V') :
    IsSubGraphCut Kcut Jcut ↔
      Kcut.base = Jcut.base ∧ Kcut.vertices ⊆ Jcut.vertices ∧ Kcut.edges ≤ Jcut.edges := Iff.rfl
@[simp]
lemma isSubGraphCut_iff {V' : Type*} (Kcut Jcut : GraphCut V') :
    IsSubGraphCut Kcut Jcut ↔
      Kcut.base = Jcut.base ∧ Kcut.vertices ⊆ Jcut.vertices ∧ Kcut.edges ≤ Jcut.edges := Iff.rfl
lemma isSubGraphCut_refl {V' : Type*} (Jcut : GraphCut V') : IsSubGraphCut Jcut Jcut :=
  ⟨rfl, Finset.Subset.rfl, le_rfl⟩

/-- Feasibility of `(x, y)` for Charikar's LP relaxation on a graph-cut `Jcut = (V, S, E)`
(`appendix_iz.tex:145-153`). -/
def IsCharikarCutLPFeasible {V' : Type*} [DecidableEq V'] (Jcut : GraphCut V')
    (x : Sym2 V' → ℝ) (y : V' → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ (∀ v, 0 ≤ y v) ∧
  (∀ u v, Jcut.edges.Adj u v →
    (u ∉ Jcut.base → x s(u, v) ≤ y u) ∧ (v ∉ Jcut.base → x s(u, v) ≤ y v)) ∧
  (∑ v ∈ Jcut.vertices \ Jcut.base, y v ≤ 1)
lemma isCharikarCutLPFeasible_def {V' : Type*} [DecidableEq V'] (Jcut : GraphCut V')
    (x : Sym2 V' → ℝ) (y : V' → ℝ) :
    IsCharikarCutLPFeasible Jcut x y ↔
      (∀ e, 0 ≤ x e) ∧ (∀ v, 0 ≤ y v) ∧
      (∀ u v, Jcut.edges.Adj u v →
        (u ∉ Jcut.base → x s(u, v) ≤ y u) ∧ (v ∉ Jcut.base → x s(u, v) ≤ y v)) ∧
      (∑ v ∈ Jcut.vertices \ Jcut.base, y v ≤ 1) := Iff.rfl
@[simp]
lemma isCharikarCutLPFeasible_iff {V' : Type*} [DecidableEq V'] (Jcut : GraphCut V')
    (x : Sym2 V' → ℝ) (y : V' → ℝ) :
    IsCharikarCutLPFeasible Jcut x y ↔
      (∀ e, 0 ≤ x e) ∧ (∀ v, 0 ≤ y v) ∧
      (∀ u v, Jcut.edges.Adj u v →
        (u ∉ Jcut.base → x s(u, v) ≤ y u) ∧ (v ∉ Jcut.base → x s(u, v) ≤ y v)) ∧
      (∑ v ∈ Jcut.vertices \ Jcut.base, y v ≤ 1) := Iff.rfl

/-- Objective value `∑_{e ∈ E} x_e` of Charikar's graph-cut LP. -/
noncomputable def charikarCutLPObj {V' : Type*} [Fintype V'] (Jcut : GraphCut V')
    (x : Sym2 V' → ℝ) : ℝ := ∑ e ∈ graphEdgeFinset Jcut.edges, x e.1
lemma charikarCutLPObj_def {V' : Type*} [Fintype V'] (Jcut : GraphCut V') (x : Sym2 V' → ℝ) :
    charikarCutLPObj Jcut x = ∑ e ∈ graphEdgeFinset Jcut.edges, x e.1 := rfl

/-- Optimal value of Charikar's LP relaxation on `Jcut`. -/
noncomputable def charikarCutLPVal {V' : Type*} [Fintype V'] [DecidableEq V']
    (Jcut : GraphCut V') : ℝ :=
  sSup {obj : ℝ | ∃ x y, IsCharikarCutLPFeasible Jcut x y ∧ obj = charikarCutLPObj Jcut x}
lemma charikarCutLPVal_def {V' : Type*} [Fintype V'] [DecidableEq V'] (Jcut : GraphCut V') :
    charikarCutLPVal Jcut =
      sSup {obj : ℝ | ∃ x y, IsCharikarCutLPFeasible Jcut x y ∧ obj = charikarCutLPObj Jcut x} :=
  rfl

/-- Every graph-cut with at least one edge has at least one non-base vertex. -/
lemma graphCut_vertexCount_pos_of_edgeCount_pos {V' : Type*} [DecidableEq V']
    (Kcut : GraphCut V') (hpos : 0 < Kcut.edgeCount) : 0 < Kcut.vertexCount := by
  obtain ⟨e, he⟩ :=
    Set.nonempty_of_ncard_ne_zero (s := Kcut.edges.edgeSet)
      (by rw [← GraphCut.edgeCount_def]; exact hpos.ne')
  induction e using Sym2.ind with | _ u v =>
  rw [SimpleGraph.mem_edgeSet] at he
  obtain ⟨hu, hv, hnot⟩ := Kcut.adj_mem u v he
  rw [GraphCut.vertexCount_def, Finset.card_pos]
  by_cases huB : u ∈ Kcut.base
  · exact ⟨v, Finset.mem_sdiff.mpr ⟨hv, fun hvB ↦ hnot ⟨huB, hvB⟩⟩⟩
  · exact ⟨u, Finset.mem_sdiff.mpr ⟨hu, huB⟩⟩

/-- Every `GraphCut V'` has finite density `Kcut.rho < ⊤`. -/
lemma graphCut_rho_lt_top {V' : Type*} [DecidableEq V'] (Kcut : GraphCut V') : Kcut.rho < ⊤ := by
  rw [GraphCut.rho_def]
  rcases Nat.eq_zero_or_pos Kcut.edgeCount with he0 | hepos
  · simp [he0]
  · exact ENNReal.div_lt_top (ENNReal.natCast_ne_top _)
      (by exact_mod_cast (graphCut_vertexCount_pos_of_edgeCount_pos Kcut hepos).ne')

/-- Real-valued expression `(Kcut.rho).toReal = Kcut.edgeCount / Kcut.vertexCount`. -/
lemma graphCut_rho_toReal_eq {V' : Type*} [DecidableEq V'] (Kcut : GraphCut V') :
    Kcut.rho.toReal = (Kcut.edgeCount : ℝ) / (Kcut.vertexCount : ℝ) := by
  rw [GraphCut.rho_def, ENNReal.toReal_div]; simp

lemma isCharikarCutLPFeasible_zero {V' : Type*} [DecidableEq V'] (Jcut : GraphCut V') :
    IsCharikarCutLPFeasible Jcut 0 0 :=
  ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ _ _ ↦ ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩, by simp⟩

lemma charikarCutLPObj_nonneg {V' : Type*} [Fintype V'] {Jcut : GraphCut V'}
    {x : Sym2 V' → ℝ} (hx : ∀ e, 0 ≤ x e) : 0 ≤ charikarCutLPObj Jcut x :=
  Finset.sum_nonneg fun e _ ↦ hx e.1

lemma charikarCutLPObj_le_edgeCount {V' : Type*} [Fintype V'] [DecidableEq V']
    {Jcut : GraphCut V'} {x : Sym2 V' → ℝ} {y : V' → ℝ}
    (hfeas : IsCharikarCutLPFeasible Jcut x y) :
    charikarCutLPObj Jcut x ≤ (Jcut.edgeCount : ℝ) := by
  rw [charikarCutLPObj_def, GraphCut.edgeCount_def, ← card_graphEdgeFinset]
  have hle1 : ∀ e ∈ graphEdgeFinset Jcut.edges, x e.1 ≤ 1 := by
    intro e he; rw [mem_graphEdgeFinset_iff] at he
    rcases e with ⟨e', he'⟩; induction e' using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeSet] at he
    obtain ⟨huV, hvV, hnot⟩ := Jcut.adj_mem u v he
    have hy_le : ∀ w ∈ Jcut.vertices \ Jcut.base, y w ≤ 1 := fun w hw ↦
      (Finset.single_le_sum (fun z _ ↦ hfeas.2.1 z) hw).trans hfeas.2.2.2
    by_cases huB : u ∈ Jcut.base
    · have hvB : v ∉ Jcut.base := fun hvB ↦ hnot ⟨huB, hvB⟩
      exact ((hfeas.2.2.1 u v he).2 hvB).trans (hy_le v (Finset.mem_sdiff.mpr ⟨hvV, hvB⟩))
    · exact ((hfeas.2.2.1 u v he).1 huB).trans (hy_le u (Finset.mem_sdiff.mpr ⟨huV, huB⟩))
  exact (Finset.sum_le_sum hle1).trans (by simp)

lemma charikarCutLPVal_bddAbove {V' : Type*} [Fintype V'] [DecidableEq V'] (Jcut : GraphCut V') :
    BddAbove {obj : ℝ | ∃ x y, IsCharikarCutLPFeasible Jcut x y ∧ obj = charikarCutLPObj Jcut x} :=
  ⟨Jcut.edgeCount, by rintro _ ⟨x, y, hfeas, rfl⟩; exact charikarCutLPObj_le_edgeCount hfeas⟩

/-- Any LP-feasible pair `(x, y)` lower-bounds `charikarCutLPVal Jcut`. -/
lemma le_charikarCutLPVal {V' : Type*} [Fintype V'] [DecidableEq V'] {Jcut : GraphCut V'}
    {x : Sym2 V' → ℝ} {y : V' → ℝ} (hfeas : IsCharikarCutLPFeasible Jcut x y) :
    charikarCutLPObj Jcut x ≤ charikarCutLPVal Jcut :=
  le_csSup (charikarCutLPVal_bddAbove Jcut) ⟨x, y, hfeas, rfl⟩

/-- Nonnegativity of `charikarCutLPVal Jcut`. -/
lemma charikarCutLPVal_nonneg {V' : Type*} [Fintype V'] [DecidableEq V'] (Jcut : GraphCut V') :
    0 ≤ charikarCutLPVal Jcut := by
  simpa [charikarCutLPObj_def] using le_charikarCutLPVal (isCharikarCutLPFeasible_zero Jcut)

/-- Explicit LP-feasible construction from any sub-cut `Kcut` of `Jcut` with `0 < Kcut.vertexCount`,
setting `y = 1/v(Kcut)` on `Kcut.vertices \ Kcut.base` and `x = 1/v(Kcut)` on `Kcut.edges`
(`appendix_iz.tex:154-155`). -/
theorem subGraphCut_lp_feasible {V' : Type*} [Fintype V'] [DecidableEq V']
    {Kcut Jcut : GraphCut V'} (hsub : IsSubGraphCut Kcut Jcut) (hv : 0 < Kcut.vertexCount) :
    let c : ℝ := (Kcut.vertexCount : ℝ)⁻¹
    let x : Sym2 V' → ℝ := by classical exact fun e ↦ if e ∈ Kcut.edges.edgeSet then c else 0
    let y : V' → ℝ := fun v ↦ if v ∈ Kcut.vertices \ Kcut.base then c else 0
    IsCharikarCutLPFeasible Jcut x y ∧ charikarCutLPObj Jcut x = Kcut.rho.toReal := by
  classical
  intro c x y
  have hc0 : 0 ≤ c := by positivity
  have hsubB : Kcut.vertices \ Kcut.base ⊆ Jcut.vertices \ Jcut.base := fun v hvM ↦ by
    rw [Finset.mem_sdiff] at hvM ⊢; exact ⟨hsub.2.1 hvM.1, hsub.1 ▸ hvM.2⟩
  have hbound : ∀ {u v w : V'}, w ∈ s(u, v) → w ∉ Jcut.base → x s(u, v) ≤ y w :=
    fun {u v w} hwm hwB ↦ by
      dsimp only [x, y]; split_ifs with he hwK
      · exact le_rfl
      · rw [SimpleGraph.mem_edgeSet] at he
        have hwV : w ∈ Kcut.vertices := (Sym2.mem_iff.mp hwm).elim
          (fun h ↦ h ▸ (Kcut.adj_mem u v he).1) (fun h ↦ h ▸ (Kcut.adj_mem u v he).2.1)
        exact (hwK (Finset.mem_sdiff.mpr ⟨hwV, hsub.1 ▸ hwB⟩)).elim
      · exact hc0
      · exact le_rfl
  refine ⟨⟨fun e ↦ by dsimp only [x]; split_ifs <;> linarith,
      fun v ↦ by dsimp only [y]; split_ifs <;> linarith,
      fun u v _ ↦ ⟨fun huB ↦ hbound (Sym2.mem_mk_left u v) huB,
        fun hvB ↦ hbound (Sym2.mem_mk_right u v) hvB⟩, le_of_eq ?_⟩, ?_⟩
  · rw [← Finset.sum_filter, show (Jcut.vertices \ Jcut.base).filter
        (· ∈ Kcut.vertices \ Kcut.base) = Kcut.vertices \ Kcut.base from by
      ext v; exact Finset.mem_filter.trans (and_iff_right_iff_imp.mpr fun h ↦ hsubB h)]
    rw [Finset.sum_const, nsmul_eq_mul, ← GraphCut.vertexCount_def]
    exact mul_inv_cancel₀ (by exact_mod_cast hv.ne')
  · rw [charikarCutLPObj_def, graphCut_rho_toReal_eq, GraphCut.edgeCount_def,
      ← card_graphEdgeFinset]
    have hEsub := graphEdgeFinset_le_iff.mpr hsub.2.2
    rw [Finset.sum_congr rfl fun e _ ↦ show x e.1 = if e ∈ graphEdgeFinset Kcut.edges then c
        else 0 by dsimp only [x]; simp [mem_graphEdgeFinset_iff], ← Finset.sum_filter,
      show (graphEdgeFinset Jcut.edges).filter (· ∈ graphEdgeFinset Kcut.edges) =
        graphEdgeFinset Kcut.edges from by
        ext e; exact Finset.mem_filter.trans (and_iff_right_iff_imp.mpr fun h ↦ hEsub h)]
    simp [c, div_eq_mul_inv]

/-- Lower bound `Kcut.rho.toReal ≤ charikarCutLPVal Jcut` for every sub-cut `Kcut` of `Jcut`
(`appendix_iz.tex:154-155`). -/
theorem charikarCutLP_ge_rho {V' : Type*} [Fintype V'] [DecidableEq V']
    {Kcut Jcut : GraphCut V'} (hsub : IsSubGraphCut Kcut Jcut) :
    Kcut.rho.toReal ≤ charikarCutLPVal Jcut := by
  rcases Nat.eq_zero_or_pos Kcut.vertexCount with hv0 | hvpos
  · have he0 : Kcut.edgeCount = 0 := by
      by_contra hne
      have := graphCut_vertexCount_pos_of_edgeCount_pos Kcut (Nat.pos_of_ne_zero hne); omega
    rw [graphCut_rho_toReal_eq, he0, hv0]; simpa using charikarCutLPVal_nonneg Jcut
  · exact (subGraphCut_lp_feasible hsub hvpos).2 ▸
      le_charikarCutLPVal (subGraphCut_lp_feasible hsub hvpos).1

private lemma mem_graphCutOf_vertices {V' : Type*} [Fintype V'] {K T : SimpleGraph V'}
    (hTK : T.support ⊆ K.support)
    (hcut : ∀ u v, (K \ T).Adj u v → ¬ (u ∈ T.support ∧ v ∈ T.support)) (v : V') :
    v ∈ (graphCutOf K T hTK hcut).vertices ↔ v ∈ K.support := by
  classical
  exact Set.mem_toFinset

private lemma mem_graphCutOf_base {V' : Type*} [Fintype V'] {K T : SimpleGraph V'}
    (hTK : T.support ⊆ K.support)
    (hcut : ∀ u v, (K \ T).Adj u v → ¬ (u ∈ T.support ∧ v ∈ T.support)) (v : V') :
    v ∈ (graphCutOf K T hTK hcut).base ↔ v ∈ T.support := by
  classical
  exact Set.mem_toFinset

private lemma graphCutOf_edges_eq {V' : Type*} [Fintype V'] {K T : SimpleGraph V'}
    (hTK : T.support ⊆ K.support)
    (hcut : ∀ u v, (K \ T).Adj u v → ¬ (u ∈ T.support ∧ v ∈ T.support)) :
    (graphCutOf K T hTK hcut).edges = K \ T := rfl

/-- Graph-level lower bound: for any `S ≤ K ≤ G` where `G \ S` is a valid graph-cut,
`(rhoCut K S).toReal ≤ charikarCutLPVal (graphCutOf G S hSG hcut)`. -/
theorem charikarCutLP_ge_rhoCut {V' : Type*} [Fintype V'] [DecidableEq V']
    {G S K : SimpleGraph V'} (hSK : S ≤ K) (hKG : K ≤ G) (hSG : S.support ⊆ G.support)
    (hcut : ∀ u v, (G \ S).Adj u v → ¬ (u ∈ S.support ∧ v ∈ S.support)) :
    (rhoCut K S).toReal ≤ charikarCutLPVal (graphCutOf G S hSG hcut) := by
  have hcutK : ∀ u v, (K \ S).Adj u v → ¬ (u ∈ S.support ∧ v ∈ S.support) := fun u v huv ↦
    hcut u v ⟨hKG huv.1, huv.2⟩
  have hsub : IsSubGraphCut (graphCutOf K S (SimpleGraph.support_mono hSK) hcutK)
      (graphCutOf G S hSG hcut) := by
    rw [isSubGraphCut_iff]
    refine ⟨?_, fun v hv ↦ ?_, ?_⟩
    · ext v; simp [mem_graphCutOf_base]
    · rw [mem_graphCutOf_vertices] at hv ⊢; exact SimpleGraph.support_mono hKG hv
    · rw [graphCutOf_edges_eq, graphCutOf_edges_eq]; exact sdiff_le_sdiff_right hKG
  simpa [graphCutOf_rho] using charikarCutLP_ge_rho hsub

/-- Clamped edge weights `x'_{uv} = min(y_u, y_v)` (with base endpoints omitted) from
`appendix_iz.tex:156-157`. -/
noncomputable def clampLPWeights {V' : Type*} [DecidableEq V'] (Jcut : GraphCut V')
    (y : V' → ℝ) : Sym2 V' → ℝ :=
  Sym2.lift ⟨fun u v ↦
    if u ∈ Jcut.base then (if v ∈ Jcut.base then 0 else y v)
    else (if v ∈ Jcut.base then y u else min (y u) (y v)),
    fun u v ↦ by
      by_cases hu : u ∈ Jcut.base <;> by_cases hv : v ∈ Jcut.base <;> simp [hu, hv, min_comm]⟩

lemma clampLPWeights_mk {V' : Type*} [DecidableEq V'] (Jcut : GraphCut V') (y : V' → ℝ)
    (u v : V') :
    clampLPWeights Jcut y s(u, v) =
      if u ∈ Jcut.base then (if v ∈ Jcut.base then 0 else y v)
      else (if v ∈ Jcut.base then y u else min (y u) (y v)) := rfl

/-- Threshold subgraph `E(r) = {e ∈ Jcut.edges | r ≤ x e}` (`appendix_iz.tex:157`). -/
def thresholdEdgeGraph {V' : Type*} (Jcut : GraphCut V') (x : Sym2 V' → ℝ) (r : ℝ) :
    SimpleGraph V' where
  Adj u v := Jcut.edges.Adj u v ∧ r ≤ x s(u, v)
  symm := ⟨fun _ _ ⟨h, hr⟩ ↦ ⟨h.symm, by simpa [Sym2.eq_swap] using hr⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ Jcut.edges.loopless.irrefl _ h⟩

lemma thresholdEdgeGraph_adj_iff {V' : Type*} (Jcut : GraphCut V') (x : Sym2 V' → ℝ)
    (r : ℝ) (u v : V') :
    (thresholdEdgeGraph Jcut x r).Adj u v ↔ Jcut.edges.Adj u v ∧ r ≤ x s(u, v) := Iff.rfl

/-- Threshold graph-cut `(S ∪ V(E(r)), S, E(r))` at threshold `r`. -/
noncomputable def thresholdGraphCut {V' : Type*} [Fintype V'] [DecidableEq V'] (Jcut : GraphCut V')
    (x : Sym2 V' → ℝ) (r : ℝ) : GraphCut V' := by
  classical
  exact
    { vertices := Jcut.base ∪ (thresholdEdgeGraph Jcut x r).support.toFinset
      base := Jcut.base, edges := thresholdEdgeGraph Jcut x r
      base_subset := Finset.subset_union_left
      adj_mem := fun u v huv ↦ ⟨Finset.mem_union_right _ (Set.mem_toFinset.mpr ⟨v, huv⟩),
        Finset.mem_union_right _ (Set.mem_toFinset.mpr ⟨u, huv.symm⟩),
        (Jcut.adj_mem u v huv.1).2.2⟩ }

lemma thresholdGraphCut_edges_eq {V' : Type*} [Fintype V'] [DecidableEq V']
    (Jcut : GraphCut V') (x : Sym2 V' → ℝ) (r : ℝ) :
    (thresholdGraphCut Jcut x r).edges = thresholdEdgeGraph Jcut x r := rfl
lemma thresholdGraphCut_base_eq {V' : Type*} [Fintype V'] [DecidableEq V']
    (Jcut : GraphCut V') (x : Sym2 V' → ℝ) (r : ℝ) :
    (thresholdGraphCut Jcut x r).base = Jcut.base := rfl
lemma mem_thresholdGraphCut_vertices {V' : Type*} [Fintype V'] [DecidableEq V']
    (Jcut : GraphCut V') (x : Sym2 V' → ℝ) (r : ℝ) (v : V') :
    v ∈ (thresholdGraphCut Jcut x r).vertices ↔
      v ∈ Jcut.base ∨ v ∈ (thresholdEdgeGraph Jcut x r).support := by
  classical
  change v ∈ Jcut.base ∪ (thresholdEdgeGraph Jcut x r).support.toFinset ↔ _; simp

lemma thresholdGraphCut_isSubGraphCut {V' : Type*} [Fintype V'] [DecidableEq V']
    (Jcut : GraphCut V') (x : Sym2 V' → ℝ) (r : ℝ) :
    IsSubGraphCut (thresholdGraphCut Jcut x r) Jcut := by
  rw [isSubGraphCut_iff]; refine ⟨rfl, fun v hv ↦ ?_, fun u v huv ↦ huv.1⟩
  rw [mem_thresholdGraphCut_vertices, SimpleGraph.mem_support] at hv
  exact hv.elim (fun h ↦ Jcut.base_subset h) fun ⟨w, hw⟩ ↦ (Jcut.adj_mem v w hw.1).1

/-- Vertex-level support inclusion `\label{eq:inclusion}` (`appendix_iz.tex:157-158`): for any
threshold `r`, `V(E(r)) \ S ⊆ {v ∈ V \ S | r ≤ y v}` under clamped weights. -/
theorem thresholdGraphCut_nonbase_subset {V' : Type*} [Fintype V'] [DecidableEq V']
    (Jcut : GraphCut V') (y : V' → ℝ) (r : ℝ) :
    (thresholdGraphCut Jcut (clampLPWeights Jcut y) r).vertices \ Jcut.base ⊆
      (Jcut.vertices \ Jcut.base).filter (fun v ↦ r ≤ y v) := by
  intro v hv
  rw [Finset.mem_sdiff, mem_thresholdGraphCut_vertices, SimpleGraph.mem_support] at hv
  rcases hv with ⟨hvB | ⟨w, hw⟩, hvNot⟩
  · exact absurd hvB hvNot
  · rw [thresholdEdgeGraph_adj_iff, clampLPWeights_mk] at hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Jcut.adj_mem v w hw.1).1, hvNot⟩, ?_⟩
    have hle := hw.2; simp only [hvNot, ↓reduceIte] at hle
    split_ifs at hle
    · exact hle
    · exact hle.trans (min_le_left _ _)

private def consecPairs : List ℝ → List (ℝ × ℝ)
  | [] => [] | [_] => [] | a :: b :: rest => (a, b) :: consecPairs (b :: rest)

private lemma consecPairs_mem {a : ℝ} {L : List ℝ} (hsort : (a :: L).Pairwise (· < ·))
    {p q : ℝ} (hpq : (p, q) ∈ consecPairs (a :: L)) : p < q ∧ q ∈ L := by
  induction L generalizing a with
  | nil => simp [consecPairs] at hpq
  | cons b rest ih =>
    simp only [consecPairs, List.mem_cons] at hpq; have hpair := List.pairwise_cons.mp hsort
    rcases hpq with h | h
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨hpair.1 _ (by simp), by simp⟩
    · obtain ⟨hlt, hmem⟩ := ih hpair.2 h; exact ⟨hlt, List.mem_cons_of_mem b hmem⟩

private lemma consecPairs_single_sum {a : ℝ} {L : List ℝ} (hsort : (a :: L).Pairwise (· < ·))
    {x : ℝ} (hx : x ∈ a :: L) :
    a + ((consecPairs (a :: L)).map fun pq ↦ if pq.2 ≤ x then pq.2 - pq.1 else 0).sum = x := by
  induction L generalizing a with
  | nil => simp only [List.mem_singleton] at hx; subst hx; simp [consecPairs]
  | cons b rest ih =>
    have hpair := List.pairwise_cons.mp hsort; simp only [consecPairs, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx_tail
    · have hzero : ((consecPairs (b :: rest)).map
          fun pq ↦ if pq.2 ≤ x then pq.2 - pq.1 else 0).sum = 0 := List.sum_eq_zero fun r hr ↦ by
        obtain ⟨pq, hpq, rfl⟩ := List.mem_map.mp hr; split_ifs with hle
        · obtain ⟨_, hmem⟩ := consecPairs_mem hpair.2 hpq
          linarith [hpair.1 pq.2 (List.mem_cons_of_mem b hmem)]
        · rfl
      rw [ite_eq_right_iff.mpr (fun h ↦ by linarith [hpair.1 b (by simp)]), hzero]; ring
    · have hbx : b ≤ x := (List.mem_cons.mp hx_tail).elim (fun h ↦ h ▸ le_rfl)
        fun h ↦ ((List.pairwise_cons.mp hpair.2).1 x h).le
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hbx h)]; linarith [ih hpair.2 hx_tail]

private lemma finset_sum_consecPairs {α : Type*} (s : Finset α) (w : α → ℝ) (P : List (ℝ × ℝ)) :
    ∑ i ∈ s, (P.map fun pq ↦ if pq.2 ≤ w i then pq.2 - pq.1 else 0).sum =
      (P.map fun pq ↦ (pq.2 - pq.1) * ((s.filter (fun i ↦ pq.2 ≤ w i)).card : ℝ)).sum := by
  induction P with
  | nil => simp
  | cons pq rest ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
    congr 1; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring

private lemma exists_le_of_list_sum_le {P : List (ℝ × ℝ)} (f g : ℝ × ℝ → ℝ)
    (hsum : (P.map f).sum ≤ (P.map g).sum) (hnon : P ≠ []) : ∃ pq ∈ P, f pq ≤ g pq := by
  induction P with
  | nil => contradiction
  | cons pq rest ih =>
    rcases rest with _ | ⟨pq', rest'⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
      exact ⟨pq, by simp, hsum⟩
    · simp only [List.map_cons, List.sum_cons] at hsum
      by_cases hhead : f pq ≤ g pq
      · exact ⟨pq, by simp, hhead⟩
      · have hrest : (List.map f (pq' :: rest')).sum ≤ (List.map g (pq' :: rest')).sum := by
          simp only [List.map_cons, List.sum_cons]; linarith
        obtain ⟨x, hx, hfx⟩ := ih hrest (by simp); exact ⟨x, List.mem_cons_of_mem pq hx, hfx⟩

/-- Charikar LP rounding (`appendix_iz.tex:156-167`): any feasible `(x, y)` with positive
objective `obj ≤ charikarCutLPObj Jcut x` yields a positive threshold `r > 0` whose threshold cut
`thresholdGraphCut Jcut (clampLPWeights Jcut y) r` has density `≥ obj`. -/
theorem charikarCutLP_rounding {V' : Type*} [Fintype V'] [DecidableEq V']
    {Jcut : GraphCut V'} {x : Sym2 V' → ℝ} {y : V' → ℝ}
    (hfeas : IsCharikarCutLPFeasible Jcut x y) {obj : ℝ} (hobj_pos : 0 < obj)
    (hobj_le : obj ≤ charikarCutLPObj Jcut x) :
    ∃ r > 0, obj ≤ (thresholdGraphCut Jcut (clampLPWeights Jcut y) r).rho.toReal := by
  let x' := clampLPWeights Jcut y; let B := Jcut.vertices \ Jcut.base
  let E := graphEdgeFinset Jcut.edges
  have hx_le : ∀ e ∈ E, x e.1 ≤ x' e.1 := by
    intro e he; rw [mem_graphEdgeFinset_iff] at he
    rcases e with ⟨e', he'⟩; induction e' using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeSet] at he; dsimp only [x']; rw [clampLPWeights_mk]
    by_cases hu : u ∈ Jcut.base <;> by_cases hv : v ∈ Jcut.base
    · exact False.elim ((Jcut.adj_mem u v he).2.2 ⟨hu, hv⟩)
    · simpa [hu, hv] using (hfeas.2.2.1 u v he).2 hv
    · simpa [hu, hv] using (hfeas.2.2.1 u v he).1 hu
    · simp only [hu, hv, ↓reduceIte]
      exact le_min ((hfeas.2.2.1 u v he).1 hu) ((hfeas.2.2.1 u v he).2 hv)
  have hx'_mem : ∀ e ∈ E, x' e.1 = 0 ∨ ∃ v ∈ B, x' e.1 = y v := by
    intro e he; rw [mem_graphEdgeFinset_iff] at he
    rcases e with ⟨e', he'⟩; induction e' using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeSet] at he
    obtain ⟨huV, hvV, hnot⟩ := Jcut.adj_mem u v he; dsimp only [x']; rw [clampLPWeights_mk]
    by_cases hu : u ∈ Jcut.base <;> by_cases hv : v ∈ Jcut.base
    · exact False.elim (hnot ⟨hu, hv⟩)
    · exact Or.inr ⟨v, Finset.mem_sdiff.mpr ⟨hvV, hv⟩, by simp [hu, hv]⟩
    · exact Or.inr ⟨u, Finset.mem_sdiff.mpr ⟨huV, hu⟩, by simp [hu, hv]⟩
    · rcases le_total (y u) (y v) with hle | hle
      · exact Or.inr ⟨u, Finset.mem_sdiff.mpr ⟨huV, hu⟩, by simp [hu, hv, min_eq_left hle]⟩
      · exact Or.inr ⟨v, Finset.mem_sdiff.mpr ⟨hvV, hv⟩, by simp [hu, hv, min_eq_right hle]⟩
  have hobj_x' : obj ≤ charikarCutLPObj Jcut x' := hobj_le.trans (Finset.sum_le_sum hx_le)
  let R : Finset ℝ := (B.image y).filter (0 < ·); let L : List ℝ := R.sort (· ≤ ·)
  have hL_pos : ∀ r ∈ L, 0 < r := fun r hr ↦ (Finset.mem_filter.mp ((Finset.mem_sort _).mp hr)).2
  have hsort : (0 :: L).Pairwise (· < ·) :=
    (List.pairwise_cons).mpr ⟨hL_pos, R.sortedLT_sort.pairwise⟩
  have hy_in : ∀ v ∈ B, y v ∈ 0 :: L := fun v hv ↦ by
    by_cases hy0 : 0 < y v
    · exact List.mem_cons_of_mem 0
        ((Finset.mem_sort _).mpr (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem y hv, hy0⟩))
    · simp [le_antisymm (not_lt.mp hy0) (hfeas.2.1 v)]
  have hx'_in : ∀ e ∈ E, x' e.1 ∈ 0 :: L := fun e he ↦
    (hx'_mem e he).elim (fun h0 ↦ by simp [h0]) (fun ⟨v, hv, hEq⟩ ↦ hEq ▸ hy_in v hv)
  let P := consecPairs (0 :: L)
  have hE_sum : charikarCutLPObj Jcut x' =
      (P.map fun pq ↦ (pq.2 - pq.1) * ((E.filter (fun e ↦ pq.2 ≤ x' e.1)).card : ℝ)).sum := by
    rw [charikarCutLPObj_def, ← finset_sum_consecPairs E (fun e ↦ x' e.1) P]
    exact Finset.sum_congr rfl fun e he ↦ by
      simpa using (consecPairs_single_sum hsort (hx'_in e he)).symm
  have hB_sum : ∑ v ∈ B, y v =
      (P.map fun pq ↦ (pq.2 - pq.1) * ((B.filter (fun v ↦ pq.2 ≤ y v)).card : ℝ)).sum := by
    rw [← finset_sum_consecPairs B y P]
    exact Finset.sum_congr rfl fun v hv ↦ by
      simpa using (consecPairs_single_sum hsort (hy_in v hv)).symm
  have hP_ne : P ≠ [] := fun hP ↦ by rw [hP, List.map_nil, List.sum_nil] at hE_sum; linarith
  have hsum_cmp :
      (P.map fun pq ↦ (pq.2 - pq.1) * (obj * ((B.filter (fun v ↦ pq.2 ≤ y v)).card : ℝ))).sum ≤
      (P.map fun pq ↦ (pq.2 - pq.1) * ((E.filter (fun e ↦ pq.2 ≤ x' e.1)).card : ℝ)).sum := by
    have hmul_sum :
        (P.map fun pq ↦ (pq.2 - pq.1) * (obj * ((B.filter (fun v ↦ pq.2 ≤ y v)).card : ℝ))).sum =
          obj * (P.map fun pq ↦
            (pq.2 - pq.1) * ((B.filter (fun v ↦ pq.2 ≤ y v)).card : ℝ)).sum := by
      clear hE_sum hB_sum hP_ne
      induction P with
      | nil => simp
      | cons pq rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [hmul_sum, ← hB_sum, ← hE_sum]; have hB_le : ∑ v ∈ B, y v ≤ 1 := hfeas.2.2.2; nlinarith
  obtain ⟨⟨p, q⟩, hpq_mem, hpq_le⟩ := exists_le_of_list_sum_le _ _ hsum_cmp hP_ne
  obtain ⟨hpq_lt, hq_mem⟩ := consecPairs_mem hsort hpq_mem
  have hcard_ineq : obj * ((B.filter (fun v ↦ q ≤ y v)).card : ℝ) ≤
      ((E.filter (fun e ↦ q ≤ x' e.1)).card : ℝ) :=
    le_of_mul_le_mul_left (by dsimp only at hpq_le; exact hpq_le) (sub_pos.mpr hpq_lt)
  have hB_pos : 0 < (B.filter (fun v ↦ q ≤ y v)).card := by
    rw [Finset.card_pos]; rw [Finset.mem_sort, Finset.mem_filter, Finset.mem_image] at hq_mem
    obtain ⟨⟨v, hvB, hyv⟩, _⟩ := hq_mem; exact ⟨v, Finset.mem_filter.mpr ⟨hvB, hyv.ge⟩⟩
  let Kcut := thresholdGraphCut Jcut x' q
  have hE_eq : (E.filter (fun e ↦ q ≤ x' e.1)).card = Kcut.edgeCount := by
    rw [GraphCut.edgeCount_def, ← card_graphEdgeFinset]; congr 1; ext e; dsimp only [E, Kcut]
    simp only [Finset.mem_filter, mem_graphEdgeFinset_iff, thresholdGraphCut_edges_eq]
    rcases e with ⟨e', he'⟩; induction e' using Sym2.ind with | _ u v =>
    simp [thresholdEdgeGraph_adj_iff]
  have hV_le : Kcut.vertexCount ≤ (B.filter (fun v ↦ q ≤ y v)).card := by
    rw [GraphCut.vertexCount_def, thresholdGraphCut_base_eq]
    exact Finset.card_le_card (thresholdGraphCut_nonbase_subset Jcut y q)
  have hK_pos : 0 < Kcut.edgeCount := by
    have : (0 : ℝ) < (Kcut.edgeCount : ℝ) :=
      hE_eq ▸ lt_of_lt_of_le (mul_pos hobj_pos (by exact_mod_cast hB_pos)) hcard_ineq
    exact_mod_cast this
  refine ⟨q, hL_pos q hq_mem, ?_⟩
  rw [graphCut_rho_toReal_eq,
    le_div_iff₀ (by exact_mod_cast graphCut_vertexCount_pos_of_edgeCount_pos Kcut hK_pos)]
  calc obj * (Kcut.vertexCount : ℝ)
      ≤ obj * ((B.filter (fun v ↦ q ≤ y v)).card : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hV_le) hobj_pos.le
    _ ≤ (Kcut.edgeCount : ℝ) := hE_eq ▸ hcard_ineq

/-- Exact minimax characterization of Charikar's LP value (`appendix_iz.tex:142-167`):
`charikarCutLPVal Jcut` is attained by a sub-cut `Kcut` of `Jcut`, equals the maximum sub-cut
density, and is attained by an LP-feasible pair `(x, y)`. -/
theorem charikarCutLPVal_eq_max_rho {V' : Type*} [Fintype V'] [DecidableEq V']
    (Jcut : GraphCut V') :
    (∃ Kcut : GraphCut V', IsSubGraphCut Kcut Jcut ∧ charikarCutLPVal Jcut = Kcut.rho.toReal) ∧
    (∀ Kcut : GraphCut V', IsSubGraphCut Kcut Jcut → Kcut.rho.toReal ≤ charikarCutLPVal Jcut) ∧
    (∃ x y, IsCharikarCutLPFeasible Jcut x y ∧
      charikarCutLPObj Jcut x = charikarCutLPVal Jcut) := by
  classical
  let mkCut : SimpleGraph V' → GraphCut V' := fun E' ↦
    let E := E' ⊓ Jcut.edges
    { vertices := Jcut.base ∪ E.support.toFinset, base := Jcut.base, edges := E
      base_subset := Finset.subset_union_left
      adj_mem := fun u v huv ↦ ⟨Finset.mem_union_right _ (Set.mem_toFinset.mpr ⟨v, huv⟩),
        Finset.mem_union_right _ (Set.mem_toFinset.mpr ⟨u, huv.symm⟩),
        (Jcut.adj_mem u v huv.2).2.2⟩ }
  have hmk_sub : ∀ E', IsSubGraphCut (mkCut E') Jcut := fun E' ↦ by
    rw [isSubGraphCut_iff]; refine ⟨rfl, fun v hv ↦ ?_, inf_le_right⟩
    simp only [mkCut, Finset.mem_union, Set.mem_toFinset] at hv
    exact hv.elim (fun h ↦ Jcut.base_subset h) fun ⟨w, hw⟩ ↦ (Jcut.adj_mem v w hw.2).1
  obtain ⟨Eopt, _, hEopt_max⟩ := (Finset.univ : Finset (SimpleGraph V')).exists_max_image
    (fun E' ↦ (mkCut E').rho.toReal) ⟨⊥, Finset.mem_univ _⟩
  let Kopt := mkCut Eopt
  have hLP_le : charikarCutLPVal Jcut ≤ Kopt.rho.toReal := by
    rw [charikarCutLPVal_def]; refine Real.sSup_le ?_ ENNReal.toReal_nonneg
    rintro obj ⟨x, y, hfeas, rfl⟩
    rcases le_or_gt (charikarCutLPObj Jcut x) 0 with hle0 | hpos
    · exact hle0.trans ENNReal.toReal_nonneg
    · obtain ⟨r, _, hr_le⟩ := charikarCutLP_rounding hfeas hpos le_rfl
      let E_r := thresholdEdgeGraph Jcut (clampLPWeights Jcut y) r
      have hEr_le : E_r ⊓ Jcut.edges = E_r := inf_eq_left.mpr fun _ _ huv ↦ huv.1
      have hKcut_eq : thresholdGraphCut Jcut (clampLPWeights Jcut y) r = mkCut E_r :=
        GraphCut.ext (by ext v; simp [mem_thresholdGraphCut_vertices, mkCut, hEr_le, E_r]) rfl
          (SimpleGraph.ext (funext fun u ↦ funext fun v ↦
            propext (by simp [mkCut, thresholdGraphCut_edges_eq, hEr_le, E_r])))
      exact (hKcut_eq ▸ hr_le).trans (hEopt_max E_r (Finset.mem_univ _))
  have heq : charikarCutLPVal Jcut = Kopt.rho.toReal :=
    le_antisymm hLP_le (charikarCutLP_ge_rho (hmk_sub Eopt))
  have hAttain : ∃ x y, IsCharikarCutLPFeasible Jcut x y ∧
      charikarCutLPObj Jcut x = charikarCutLPVal Jcut := by
    rcases Nat.eq_zero_or_pos Kopt.vertexCount with hv0 | hvpos
    · have he0 : Kopt.edgeCount = 0 := by
        by_contra hne0
        have := graphCut_vertexCount_pos_of_edgeCount_pos Kopt (Nat.pos_of_ne_zero hne0); omega
      have hval0 : charikarCutLPVal Jcut = 0 := by rw [heq, graphCut_rho_toReal_eq, he0, hv0]; simp
      exact ⟨0, 0, isCharikarCutLPFeasible_zero Jcut, by simp [charikarCutLPObj_def, hval0]⟩
    · obtain ⟨hfeas, hobj⟩ := subGraphCut_lp_feasible (hmk_sub Eopt) hvpos
      exact ⟨_, _, hfeas, hobj.trans heq.symm⟩
  exact ⟨⟨Kopt, hmk_sub Eopt, heq⟩, fun Kcut hsub ↦ charikarCutLP_ge_rho hsub, hAttain⟩

private lemma support_sdiff_nonempty_of_cut {V' : Type*} [Finite V'] {G S J : SimpleGraph V'}
    (hSJ : S < J) (hJG : J ≤ G)
    (hcut : ∀ u v, (G \ S).Adj u v → ¬ (u ∈ S.support ∧ v ∈ S.support)) :
    (J.support \ S.support).Nonempty := by
  obtain ⟨e, he⟩ := (Set.ncard_pos (Set.toFinite _)).mp (edgeSet_sdiff_pos_of_lt hSJ)
  induction e using Sym2.ind with | _ u v =>
  rw [SimpleGraph.mem_edgeSet] at he; have hnot := hcut u v ⟨hJG he.1, he.2⟩
  by_cases hu : u ∈ S.support
  · exact ⟨v, SimpleGraph.support_mono sdiff_le ⟨u, he.symm⟩, fun hv ↦ hnot ⟨hu, hv⟩⟩
  · exact ⟨u, SimpleGraph.support_mono sdiff_le ⟨v, he⟩, hu⟩

private lemma rhoCut_lt_top_of_cut {V' : Type*} [Finite V'] {G S J : SimpleGraph V'}
    (hSJ : S < J) (hJG : J ≤ G)
    (hcut : ∀ u v, (G \ S).Adj u v → ¬ (u ∈ S.support ∧ v ∈ S.support)) : rhoCut J S < ⊤ := by
  rw [rhoCut_def]
  exact ENNReal.div_lt_top (ENNReal.natCast_ne_top _) (by exact_mod_cast
    ((Set.ncard_pos (Set.toFinite _)).mpr (support_sdiff_nonempty_of_cut hSJ hJG hcut)).ne')

/-- On `Jcut = graphCutOf G S hSG hcut` with `S < G`, Charikar's LP optimum equals the maximum
relative density `ρ(K | S)` and is attained by a maximizer `IsRhoMaximizer G S K`. -/
theorem charikarCutLPVal_graphCutOf_eq_max_rhoCut {V' : Type*} [Fintype V'] [DecidableEq V']
    {G S : SimpleGraph V'} (hSG_lt : S < G) (hSG : S.support ⊆ G.support)
    (hcut : ∀ u v, (G \ S).Adj u v → ¬ (u ∈ S.support ∧ v ∈ S.support)) :
    ∃ K : SimpleGraph V', IsRhoMaximizer G S K ∧
      charikarCutLPVal (graphCutOf G S hSG hcut) = (rhoCut K S).toReal := by
  let Jcut := graphCutOf G S hSG hcut
  obtain ⟨⟨Kcut, hsub, heq⟩, _, _⟩ := charikarCutLPVal_eq_max_rho Jcut
  let K := S ⊔ Kcut.edges; have hSK : S ≤ K := le_sup_left
  have hKG : K ≤ G := sup_le hSG_lt.le (hsub.2.2.trans sdiff_le)
  have hKsdiff : K \ S = Kcut.edges := by
    ext u v; simp only [K, SimpleGraph.sdiff_adj, SimpleGraph.sup_adj]
    exact ⟨fun ⟨h, hns⟩ ↦ h.elim (fun hs ↦ absurd hs hns) id,
      fun huv ↦ ⟨Or.inr huv, (hsub.2.2 huv).2⟩⟩
  have hKsupp : K.support \ S.support = Kcut.edges.support \ Jcut.base := by
    ext v; simp only [K, support_sup_eq, Set.mem_sdiff, Set.mem_union, Finset.mem_coe, Jcut,
      mem_graphCutOf_base]; tauto
  have hK_le : Kcut.rho.toReal ≤ (rhoCut K S).toReal := by
    rcases Nat.eq_zero_or_pos Kcut.edgeCount with he0 | hepos
    · rw [graphCut_rho_toReal_eq, he0]; simp [ENNReal.toReal_nonneg]
    · have hS_lt_K' : S < K := lt_of_le_of_ne hSK fun hEq ↦ by
        have h0 : (K \ S).edgeSet.ncard = 0 := by rw [← hEq]; simp
        rw [hKsdiff, ← GraphCut.edgeCount_def] at h0; omega
      have hV_le : (K.support \ S.support).ncard ≤ Kcut.vertexCount := by
        rw [hKsupp, GraphCut.vertexCount_def, ← Set.ncard_coe_finset, Finset.coe_sdiff]
        exact Set.ncard_le_ncard (Set.sdiff_subset_sdiff
          (fun v ⟨w, hw⟩ ↦ (Kcut.adj_mem v w hw).1) (hsub.1 ▸ Set.Subset.rfl)) (Set.toFinite _)
      have hV_pos : 0 < (K.support \ S.support).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr (support_sdiff_nonempty_of_cut hS_lt_K' hKG hcut)
      rw [graphCut_rho_toReal_eq, rhoCut_def, ENNReal.toReal_div, hKsdiff]
      simp only [ENNReal.toReal_natCast, GraphCut.edgeCount_def]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
        (by exact_mod_cast hV_pos) (by exact_mod_cast hV_le)
  have hK_eq : charikarCutLPVal Jcut = (rhoCut K S).toReal :=
    le_antisymm (heq ▸ hK_le) (charikarCutLP_ge_rhoCut hSK hKG hSG hcut)
  have hS_lt_K : S < K := lt_of_le_of_ne hSK fun hEq ↦ by
    have hK0 : rhoCut K S = 0 := by rw [← hEq, rhoCut_self]
    have hG_ge := charikarCutLP_ge_rhoCut hSG_lt.le le_rfl hSG hcut
    have hvG := (Set.ncard_pos (Set.toFinite _)).mpr
      (support_sdiff_nonempty_of_cut hSG_lt le_rfl hcut)
    have hG_pos : 0 < (rhoCut G S).toReal := by
      rw [rhoCut_def, ENNReal.toReal_div]; simp only [ENNReal.toReal_natCast]
      exact div_pos (by exact_mod_cast edgeSet_sdiff_pos_of_lt hSG_lt) (by exact_mod_cast hvG)
    rw [hK_eq, hK0, ENNReal.toReal_zero] at hG_ge; linarith
  refine ⟨K, ⟨hS_lt_K, hKG, fun J' hSJ' hJG ↦ ?_⟩, hK_eq⟩
  exact (ENNReal.toReal_le_toReal (rhoCut_lt_top_of_cut hSJ' hJG hcut).ne
    (rhoCut_lt_top_of_cut hS_lt_K hKG hcut).ne).mp
    (hK_eq ▸ charikarCutLP_ge_rhoCut hSJ'.le hJG hSG hcut)

end CharikarLP

/-! ### 2. Standard-Form Linear Programming Matrix Bridge -/

section StandardFormBridge

/-- Incidence pairs `(e, v)` between `e ∈ graphEdgeFinset Jcut.edges` and non-base endpoint
`v ∈ Jcut.vertices \ Jcut.base`. -/
abbrev CharikarInc {V' : Type*} [Fintype V'] [DecidableEq V'] (Jcut : GraphCut V') : Type _ :=
  { p : ↥(graphEdgeFinset Jcut.edges) × ↥(Jcut.vertices \ Jcut.base) // p.2.1 ∈ p.1.1.1 }

/-- Constraint index type for the standard-form LP representation of Charikar's LP. -/
abbrev CharikarRow {V' : Type*} [Fintype V'] [DecidableEq V'] (Jcut : GraphCut V') : Type _ :=
  CharikarInc Jcut ⊕ Unit

/-- Variable index type (edge weights, vertex weights, and slack variables) for Charikar's LP. -/
abbrev CharikarCol {V' : Type*} [Fintype V'] [DecidableEq V'] (Jcut : GraphCut V') : Type _ :=
  ↥(graphEdgeFinset Jcut.edges) ⊕ ↥(Jcut.vertices \ Jcut.base) ⊕ CharikarInc Jcut ⊕ Unit

/-- Standard-form LP constraint matrix for `Jcut` (`A z = b, z ≥ 0`). -/
def charikarLPMatrix {V' : Type*} [Fintype V'] [DecidableEq V'] (Jcut : GraphCut V') :
    Matrix (CharikarRow Jcut) (CharikarCol Jcut) ℝ
  | .inl p, .inl e => if p.1.1 = e then 1 else 0
  | .inl p, .inr (.inl v) => if p.1.2 = v then -1 else 0
  | .inl p, .inr (.inr (.inl s)) => if p = s then 1 else 0
  | .inl _, .inr (.inr (.inr ())) => 0
  | .inr (), .inl _ => 0
  | .inr (), .inr (.inl _) => 1
  | .inr (), .inr (.inr (.inl _)) => 0
  | .inr (), .inr (.inr (.inr ())) => 1

/-- Standard-form LP right-hand side vector (`0` for edge-vertex bounds, `1` for vertex sum). -/
def charikarLPVector {V' : Type*} [Fintype V'] [DecidableEq V'] (Jcut : GraphCut V') :
    CharikarRow Jcut → ℝ
  | .inl _ => 0
  | .inr () => 1

/-- Standard-form LP minimization cost (`-∑ x_e`). -/
def charikarLPCost {V' : Type*} [Fintype V'] [DecidableEq V'] (Jcut : GraphCut V') :
    CharikarCol Jcut → ℝ
  | .inl _ => -1
  | .inr _ => 0

/-- Edge weights extracted from a standard-form LP vector `z`. -/
noncomputable def charikarEdgeWeights {V' : Type*} [Fintype V'] [DecidableEq V']
    (Jcut : GraphCut V') (z : CharikarCol Jcut → ℝ) (e : Sym2 V') : ℝ := by
  classical
  exact if h : ¬ e.IsDiag then
    if hm : (⟨e, h⟩ : BooleanFunction.GraphEdge V') ∈ graphEdgeFinset Jcut.edges
    then z (.inl ⟨⟨e, h⟩, hm⟩) else 0 else 0

/-- Vertex weights extracted from a standard-form LP vector `z`. -/
def charikarVertexWeights {V' : Type*} [Fintype V'] [DecidableEq V'] (Jcut : GraphCut V')
    (z : CharikarCol Jcut → ℝ) (v : V') : ℝ :=
  if hv : v ∈ Jcut.vertices \ Jcut.base then z (.inr (.inl ⟨v, hv⟩)) else 0

/-- Standard-form LP vector constructed from `(x, y)`. -/
def toCharikarColVec {V' : Type*} [Fintype V'] [DecidableEq V'] (Jcut : GraphCut V')
    (x : Sym2 V' → ℝ) (y : V' → ℝ) : CharikarCol Jcut → ℝ
  | .inl e => x e.1.1
  | .inr (.inl v) => y v.1
  | .inr (.inr (.inl p)) => y p.1.2.1 - x p.1.1.1.1
  | .inr (.inr (.inr ())) => 1 - ∑ v ∈ Jcut.vertices \ Jcut.base, y v

private lemma charikarEdgeWeights_apply {V' : Type*} [Fintype V'] [DecidableEq V']
    (Jcut : GraphCut V') (z : CharikarCol Jcut → ℝ) (e : ↥(graphEdgeFinset Jcut.edges)) :
    charikarEdgeWeights Jcut z e.1.1 = z (.inl e) := by
  classical
  dsimp only [charikarEdgeWeights]
  rw [dite_eq_left_of_eq_true (eq_true e.1.2), dite_eq_left_of_eq_true (eq_true e.2)]

private lemma charikarVertexWeights_apply {V' : Type*} [Fintype V'] [DecidableEq V']
    (Jcut : GraphCut V') (z : CharikarCol Jcut → ℝ) (v : ↥(Jcut.vertices \ Jcut.base)) :
    charikarVertexWeights Jcut z v.1 = z (.inr (.inl v)) := by
  dsimp only [charikarVertexWeights]; rw [dite_eq_left_of_eq_true (eq_true v.2)]

private lemma charikarLPMatrix_mulVec_inl {V' : Type*} [Fintype V'] [DecidableEq V']
    (Jcut : GraphCut V') (z : CharikarCol Jcut → ℝ) (p : CharikarInc Jcut) :
    (charikarLPMatrix Jcut *ᵥ z) (.inl p) =
      z (.inl p.1.1) - z (.inr (.inl p.1.2)) + z (.inr (.inr (.inl p))) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [charikarLPMatrix]; ring

private lemma charikarLPMatrix_mulVec_inr {V' : Type*} [Fintype V'] [DecidableEq V']
    (Jcut : GraphCut V') (z : CharikarCol Jcut → ℝ) :
    (charikarLPMatrix Jcut *ᵥ z) (.inr ()) =
      (∑ v : ↥(Jcut.vertices \ Jcut.base), z (.inr (.inl v))) + z (.inr (.inr (.inr ()))) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [charikarLPMatrix]

/-- Standard-form LP feasibility is equivalent to feasibility of the extracted `(x, y)` together
with exact slack identities. -/
theorem isPrimalFeasible_charikarLP_iff {V' : Type*} [Fintype V'] [DecidableEq V']
    (Jcut : GraphCut V') (z : CharikarCol Jcut → ℝ) :
    LinearProgramming.IsPrimalFeasible (charikarLPMatrix Jcut) (charikarLPVector Jcut) z ↔
      IsCharikarCutLPFeasible Jcut (charikarEdgeWeights Jcut z) (charikarVertexWeights Jcut z) ∧
      (∀ p : CharikarInc Jcut, z (.inr (.inr (.inl p))) = z (.inr (.inl p.1.2)) - z (.inl p.1.1)) ∧
      z (.inr (.inr (.inr ()))) = 1 - ∑ v : ↥(Jcut.vertices \ Jcut.base), z (.inr (.inl v)) := by
  classical
  rw [LinearProgramming.isPrimalFeasible_iff, isCharikarCutLPFeasible_iff]
  have hsum_v : ∑ v ∈ Jcut.vertices \ Jcut.base, charikarVertexWeights Jcut z v =
      ∑ v : ↥(Jcut.vertices \ Jcut.base), z (.inr (.inl v)) :=
    (Finset.sum_coe_sort (Jcut.vertices \ Jcut.base) (charikarVertexWeights Jcut z)).symm.trans
      (Finset.sum_congr rfl fun v _ ↦ charikarVertexWeights_apply _ _ _)
  constructor
  · rintro ⟨hmul, hz⟩
    have hmul_inl : ∀ p : CharikarInc Jcut,
        z (.inr (.inr (.inl p))) = z (.inr (.inl p.1.2)) - z (.inl p.1.1) := fun p ↦ by
      have hp := congrFun hmul (.inl p); rw [charikarLPMatrix_mulVec_inl] at hp
      change z (.inl p.1.1) - z (.inr (.inl p.1.2)) + z (.inr (.inr (.inl p))) = 0 at hp; linarith
    have hmul_inr : z (.inr (.inr (.inr ()))) =
        1 - ∑ v : ↥(Jcut.vertices \ Jcut.base), z (.inr (.inl v)) := by
      have hi := congrFun hmul (.inr ()); rw [charikarLPMatrix_mulVec_inr] at hi
      change _ + z (.inr (.inr (.inr ()))) = 1 at hi; linarith
    have hbound : ∀ {u v w : V'}, Jcut.edges.Adj u v → w ∈ Jcut.vertices → w ∉ Jcut.base →
        w ∈ s(u, v) → charikarEdgeWeights Jcut z s(u, v) ≤ charikarVertexWeights Jcut z w := by
      intro u v w huv hwV hwB hwm
      let e : ↥(graphEdgeFinset Jcut.edges) :=
        ⟨⟨s(u, v), by simp [huv.ne]⟩, (mem_graphEdgeFinset_iff _ _).mpr huv⟩
      let wb : ↥(Jcut.vertices \ Jcut.base) := ⟨w, Finset.mem_sdiff.mpr ⟨hwV, hwB⟩⟩
      rw [show s(u, v) = e.1.1 from rfl, charikarEdgeWeights_apply,
        show w = wb.1 from rfl, charikarVertexWeights_apply]
      linarith [hmul_inl ⟨(e, wb), hwm⟩, hz (.inr (.inr (.inl ⟨(e, wb), hwm⟩)))]
    refine ⟨⟨fun e ↦ by
        dsimp only [charikarEdgeWeights]; split_ifs <;> first | exact le_rfl | exact hz _,
        fun v ↦ by
          dsimp only [charikarVertexWeights]; split_ifs <;> first | exact le_rfl | exact hz _,
        fun u v huv ↦ ⟨fun huB ↦ hbound huv (Jcut.adj_mem u v huv).1 huB (Sym2.mem_mk_left u v),
          fun hvB ↦ hbound huv (Jcut.adj_mem u v huv).2.1 hvB (Sym2.mem_mk_right u v)⟩,
        by rw [hsum_v]; have hzn := hz (.inr (.inr (.inr ()))); linarith⟩, hmul_inl, hmul_inr⟩
  · rintro ⟨⟨hx0, hy0, hxy, hsum⟩, hp, hnorm⟩
    refine ⟨funext fun r ↦ ?_, fun j ↦ ?_⟩
    · rcases r with p | u
      · rw [charikarLPMatrix_mulVec_inl, hp p]; change _ = 0; ring
      · cases u; rw [charikarLPMatrix_mulVec_inr, hnorm]; change _ = 1; ring
    · rcases j with e | v | ⟨⟨⟨⟨e', he'⟩, he_fin⟩, v⟩, hmem⟩ | u
      · rw [← charikarEdgeWeights_apply Jcut z e]; exact hx0 _
      · rw [← charikarVertexWeights_apply Jcut z v]; exact hy0 _
      · rw [hp ⟨(⟨⟨e', he'⟩, he_fin⟩, v), hmem⟩]
        have he_mem := (mem_graphEdgeFinset_iff _ _).mp he_fin
        have hv_mem := Finset.mem_sdiff.mp v.2
        induction e' using Sym2.ind with | _ a b =>
        rw [SimpleGraph.mem_edgeSet] at he_mem; simp only [Sym2.mem_iff] at hmem
        change 0 ≤ z (.inr (.inl v)) - z (.inl ⟨⟨s(a, b), he'⟩, he_fin⟩)
        rw [← charikarEdgeWeights_apply Jcut z ⟨⟨s(a, b), he'⟩, he_fin⟩,
          ← charikarVertexWeights_apply Jcut z v]
        rcases hmem with rfl | rfl
        · linarith [(hxy v.1 b he_mem).1 hv_mem.2]
        · linarith [(hxy a v.1 he_mem).2 hv_mem.2]
      · cases u; rw [hnorm, ← hsum_v]; linarith

lemma toCharikarColVec_isPrimalFeasible {V' : Type*} [Fintype V'] [DecidableEq V']
    {Jcut : GraphCut V'} {x : Sym2 V' → ℝ} {y : V' → ℝ}
    (hfeas : IsCharikarCutLPFeasible Jcut x y) :
    LinearProgramming.IsPrimalFeasible (charikarLPMatrix Jcut) (charikarLPVector Jcut)
      (toCharikarColVec Jcut x y) := by
  rw [LinearProgramming.isPrimalFeasible_iff]
  refine ⟨funext fun r ↦ ?_, fun j ↦ ?_⟩
  · rcases r with p | u
    · rw [charikarLPMatrix_mulVec_inl]; simp [toCharikarColVec, charikarLPVector]
    · cases u; rw [charikarLPMatrix_mulVec_inr]
      simp only [toCharikarColVec, charikarLPVector]
      rw [Finset.sum_coe_sort (Jcut.vertices \ Jcut.base) y]; ring
  · rcases j with e | v | ⟨⟨⟨⟨e', _⟩, he⟩, v⟩, hmem⟩ | u
    · exact hfeas.1 _
    · exact hfeas.2.1 _
    · rw [mem_graphEdgeFinset_iff] at he
      induction e' using Sym2.ind with | _ a b =>
      rw [SimpleGraph.mem_edgeSet] at he; simp only [Sym2.mem_iff] at hmem
      simp only [toCharikarColVec, sub_nonneg]
      rcases hmem with rfl | rfl
      · exact (hfeas.2.2.1 v.1 b he).1 (Finset.mem_sdiff.mp v.2).2
      · exact (hfeas.2.2.1 a v.1 he).2 (Finset.mem_sdiff.mp v.2).2
    · cases u; simp only [toCharikarColVec, sub_nonneg]; exact hfeas.2.2.2

lemma charikarLPCost_dotProduct_eq {V' : Type*} [Fintype V'] [DecidableEq V']
    (Jcut : GraphCut V') (z : CharikarCol Jcut → ℝ) :
    charikarLPCost Jcut ⬝ᵥ z = - charikarCutLPObj Jcut (charikarEdgeWeights Jcut z) := by
  rw [dotProduct, Fintype.sum_sum_type, charikarCutLPObj_def,
    ← Finset.sum_coe_sort (graphEdgeFinset Jcut.edges)]
  simp only [charikarLPCost, zero_mul, Finset.sum_const_zero, add_zero, neg_one_mul,
    Finset.sum_neg_distrib, neg_inj]
  exact Finset.sum_congr rfl fun e _ ↦ (charikarEdgeWeights_apply Jcut z e).symm

lemma charikarLPCost_dotProduct_toCharikarColVec {V' : Type*} [Fintype V'] [DecidableEq V']
    (Jcut : GraphCut V') (x : Sym2 V' → ℝ) (y : V' → ℝ) :
    charikarLPCost Jcut ⬝ᵥ toCharikarColVec Jcut x y = - charikarCutLPObj Jcut x := by
  rw [dotProduct, Fintype.sum_sum_type, charikarCutLPObj_def,
    ← Finset.sum_coe_sort (graphEdgeFinset Jcut.edges)]
  simp [charikarLPCost, toCharikarColVec, Finset.sum_neg_distrib]

/-- Existence of a standard-form primal-optimal vector `zStar` for `charikarLPMatrix Jcut` whose
objective equals `- charikarCutLPVal Jcut`. -/
theorem exists_isPrimalOptimal_charikarLP {V' : Type*} [Fintype V'] [DecidableEq V']
    (Jcut : GraphCut V') :
    ∃ zStar : CharikarCol Jcut → ℝ,
      LinearProgramming.IsPrimalOptimal (charikarLPMatrix Jcut) (charikarLPVector Jcut)
        (charikarLPCost Jcut) zStar ∧
      charikarLPCost Jcut ⬝ᵥ zStar = - charikarCutLPVal Jcut := by
  obtain ⟨_, _, x, y, hfeas, hobj⟩ := charikarCutLPVal_eq_max_rho Jcut
  refine ⟨toCharikarColVec Jcut x y, ?_, ?_⟩
  · rw [LinearProgramming.isPrimalOptimal_iff]
    refine ⟨toCharikarColVec_isPrimalFeasible hfeas, fun z' hz' ↦ ?_⟩
    rw [charikarLPCost_dotProduct_toCharikarColVec, charikarLPCost_dotProduct_eq, hobj]
    exact neg_le_neg (le_charikarCutLPVal ((isPrimalFeasible_charikarLP_iff Jcut z').mp hz').1)
  · rw [charikarLPCost_dotProduct_toCharikarColVec, hobj]

end StandardFormBridge

/-! ### 3. Greedy Merging of Arbitrary Maximal-Density Steps (`appendix_iz.tex:168-181`) -/

section GreedyMerging

/-- First index `s' > s` with `s' ≤ ℓ` at which either `s' = ℓ` or the step density drops
(`rhoCut (Jtilde (s' + 1)) (Jtilde s') ≠ rhoCut (Jtilde (s + 1)) (Jtilde s)`). -/
noncomputable def greedyRunEnd {V' : Type*} (Jtilde : ℕ → SimpleGraph V') (ℓ s : ℕ) : ℕ := by
  classical
  exact if hs : s < ℓ then
    Nat.find (⟨ℓ, hs, le_rfl, Or.inl rfl⟩ : ∃ s', s < s' ∧ s' ≤ ℓ ∧
      (s' = ℓ ∨ rhoCut (Jtilde (s' + 1)) (Jtilde s') ≠ rhoCut (Jtilde (s + 1)) (Jtilde s)))
  else ℓ

lemma greedyRunEnd_of_lt {V' : Type*} (Jtilde : ℕ → SimpleGraph V') {ℓ s : ℕ} (hs : s < ℓ) :
    s < greedyRunEnd Jtilde ℓ s ∧ greedyRunEnd Jtilde ℓ s ≤ ℓ ∧
    (greedyRunEnd Jtilde ℓ s = ℓ ∨
      rhoCut (Jtilde (greedyRunEnd Jtilde ℓ s + 1)) (Jtilde (greedyRunEnd Jtilde ℓ s)) ≠
        rhoCut (Jtilde (s + 1)) (Jtilde s)) ∧
    ∀ k, s ≤ k → k < greedyRunEnd Jtilde ℓ s →
      rhoCut (Jtilde (k + 1)) (Jtilde k) = rhoCut (Jtilde (s + 1)) (Jtilde s) := by
  classical
  have hdef : greedyRunEnd Jtilde ℓ s = Nat.find (⟨ℓ, hs, le_rfl, Or.inl rfl⟩ :
      ∃ s', s < s' ∧ s' ≤ ℓ ∧
        (s' = ℓ ∨ rhoCut (Jtilde (s' + 1)) (Jtilde s') ≠ rhoCut (Jtilde (s + 1)) (Jtilde s))) := by
    dsimp only [greedyRunEnd]; exact dite_eq_left_of_eq_true (eq_true hs)
  rw [hdef]
  have hspec := Nat.find_spec (⟨ℓ, hs, le_rfl, Or.inl rfl⟩ : ∃ s', s < s' ∧ s' ≤ ℓ ∧
    (s' = ℓ ∨ rhoCut (Jtilde (s' + 1)) (Jtilde s') ≠ rhoCut (Jtilde (s + 1)) (Jtilde s)))
  refine ⟨hspec.1, hspec.2.1, hspec.2.2, fun k hsk hks' ↦ ?_⟩
  rcases hsk.eq_or_lt with rfl | hlt; · rfl
  · by_contra hne; exact Nat.find_min _ hks' ⟨hlt, (hks'.trans_le hspec.2.1).le, Or.inr hne⟩

/-- Greedy merged partition indices `s_0 = 0 < s_1 < ... < s_m = ℓ` (`appendix_iz.tex:173-176`). -/
noncomputable def greedyMergeIdx {V' : Type*} (Jtilde : ℕ → SimpleGraph V') (ℓ : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => greedyRunEnd Jtilde ℓ (greedyMergeIdx Jtilde ℓ t)
@[simp]
lemma greedyMergeIdx_zero {V' : Type*} (Jtilde : ℕ → SimpleGraph V') (ℓ : ℕ) :
    greedyMergeIdx Jtilde ℓ 0 = 0 := rfl
lemma greedyMergeIdx_succ {V' : Type*} (Jtilde : ℕ → SimpleGraph V') (ℓ t : ℕ) :
    greedyMergeIdx Jtilde ℓ (t + 1) = greedyRunEnd Jtilde ℓ (greedyMergeIdx Jtilde ℓ t) := rfl

lemma greedyMergeIdx_le {V' : Type*} (Jtilde : ℕ → SimpleGraph V') (ℓ t : ℕ) :
    greedyMergeIdx Jtilde ℓ t ≤ ℓ := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t _ =>
    rw [greedyMergeIdx_succ]
    by_cases h : greedyMergeIdx Jtilde ℓ t < ℓ
    · exact (greedyRunEnd_of_lt Jtilde h).2.1
    · dsimp only [greedyRunEnd]; rw [dite_eq_right_of_eq_false (eq_false h)]

lemma exists_greedyMergeIdx_eq {V' : Type*} (Jtilde : ℕ → SimpleGraph V') (ℓ : ℕ) :
    ∃ m : ℕ, greedyMergeIdx Jtilde ℓ m = ℓ := by
  by_contra hnone; push Not at hnone
  have hlt : ∀ t, greedyMergeIdx Jtilde ℓ t < ℓ := fun t ↦
    lt_of_le_of_ne (greedyMergeIdx_le Jtilde ℓ t) (hnone t)
  have hinc : ∀ t, t ≤ greedyMergeIdx Jtilde ℓ t := fun t ↦ by
    induction t with
    | zero => exact le_rfl
    | succ t _ => rw [greedyMergeIdx_succ]; have := (greedyRunEnd_of_lt Jtilde (hlt t)).1; omega
  have := hinc ℓ; have := hlt ℓ; omega

/-- Number of merged onion layers `m` produced by greedy merging of `Jtilde`. -/
noncomputable def greedyMergeLen {V' : Type*} (Jtilde : ℕ → SimpleGraph V') (ℓ : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_greedyMergeIdx_eq Jtilde ℓ)

lemma greedyMergeIdx_greedyMergeLen {V' : Type*} (Jtilde : ℕ → SimpleGraph V') (ℓ : ℕ) :
    greedyMergeIdx Jtilde ℓ (greedyMergeLen Jtilde ℓ) = ℓ := by
  classical
  dsimp only [greedyMergeLen]; exact Nat.find_spec (exists_greedyMergeIdx_eq Jtilde ℓ)

lemma greedyMergeIdx_lt_of_lt_len {V' : Type*} (Jtilde : ℕ → SimpleGraph V') {ℓ t : ℕ}
    (ht : t < greedyMergeLen Jtilde ℓ) : greedyMergeIdx Jtilde ℓ t < ℓ := by
  classical
  dsimp only [greedyMergeLen] at ht
  exact lt_of_le_of_ne (greedyMergeIdx_le Jtilde ℓ t)
    (Nat.find_min (exists_greedyMergeIdx_eq Jtilde ℓ) ht)

private lemma ennreal_nat_div_eq_iff {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d) :
    (a : ℝ≥0∞) / (b : ℝ≥0∞) = (c : ℝ≥0∞) / (d : ℝ≥0∞) ↔ a * d = c * b := by
  have hb' : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb.ne'
  have hd' : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd.ne'
  rw [ENNReal.div_eq_div_iff hd' (ENNReal.natCast_ne_top _) hb' (ENNReal.natCast_ne_top _)]
  norm_cast; constructor <;> intro h <;> linarith

private lemma support_sdiff_ncard_pos_of_rhoCut_lt_top {V' : Type*} [Finite V']
    {A B : SimpleGraph V'} (hAB : A < B) (hfin : rhoCut B A < ⊤) :
    0 < (B.support \ A.support).ncard := by
  by_contra hv0; have hv0' : (B.support \ A.support).ncard = 0 := by omega
  rw [rhoCut_def, hv0', Nat.cast_zero,
    ENNReal.div_zero (by exact_mod_cast (edgeSet_sdiff_pos_of_lt hAB).ne')] at hfin
  exact lt_irrefl _ hfin

private lemma support_sdiff_nonempty_of_induced {V' : Type*} [Finite V'] {H A B : SimpleGraph V'}
    (hAB : A < B) (hBH : B ≤ H)
    (hind : ∀ u v, H.Adj u v → u ∈ A.support → v ∈ A.support → A.Adj u v) :
    (B.support \ A.support).Nonempty := by
  obtain ⟨e, he⟩ := (Set.ncard_pos (Set.toFinite _)).mp (edgeSet_sdiff_pos_of_lt hAB)
  induction e using Sym2.ind with | _ a b =>
  rw [edgeSet_sdiff_eq, Set.mem_sdiff, SimpleGraph.mem_edgeSet] at he
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hsub : B.support ⊆ A.support := Set.sdiff_eq_empty.mp hemp
  exact he.2 (hind a b (hBH he.1) (hsub ⟨b, he.1⟩) (hsub ⟨a, he.1.symm⟩))

private lemma isInduced_of_rhoMaximizerChain {V' : Type*} [Finite V'] {H : SimpleGraph V'}
    {Jtilde : ℕ → SimpleGraph V'} {ℓ : ℕ} (hJ0 : Jtilde 0 = ⊥)
    (hstep : ∀ s < ℓ, IsRhoMaximizer H (Jtilde s) (Jtilde (s + 1))) :
    (∀ s ≤ ℓ, ∀ u v : V', H.Adj u v → u ∈ (Jtilde s).support → v ∈ (Jtilde s).support →
      (Jtilde s).Adj u v) ∧
    (∀ s < ℓ, ((Jtilde (s + 1)).support \ (Jtilde s).support).Nonempty ∧
      0 < rhoCut (Jtilde (s + 1)) (Jtilde s) ∧ rhoCut (Jtilde (s + 1)) (Jtilde s) < ⊤) := by
  have hind : ∀ s ≤ ℓ, ∀ u v : V', H.Adj u v → u ∈ (Jtilde s).support →
      v ∈ (Jtilde s).support → (Jtilde s).Adj u v := by
    intro s hs; induction s with
    | zero => intro u _ _ hu; rw [hJ0] at hu; simp at hu
    | succ s ih =>
      have hmax := hstep s (by omega); intro u v huv hu hv; by_contra hnot
      set J := Jtilde (s + 1); set Jprev := Jtilde s
      set J' := J ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
      have hJ'lt : J < J' := lt_of_le_of_ne le_sup_left fun heq ↦
        hnot (heq ▸ (Or.inr ⟨rfl, huv.ne⟩ : J'.Adj u v))
      have hJ'H : J' ≤ H := sup_le hmax.2.1 fun a b hab ↦ by
        simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hab
        exact hab.1.elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ huv) fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ huv.symm
      have hsupp : J'.support = J.support := Set.Subset.antisymm (fun x hx ↦ by
        rw [support_sup_eq] at hx
        rcases hx with hx | ⟨y, hy⟩; · exact hx
        · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hy
          rcases hy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        (SimpleGraph.support_mono le_sup_left)
      have he_lt : (J \ Jprev).edgeSet.ncard < (J' \ Jprev).edgeSet.ncard := by
        rw [edgeSet_sdiff_ncard_add hmax.1.le hJ'lt.le]
        have := edgeSet_sdiff_pos_of_lt hJ'lt; omega
      have hv_pos : 0 < (J.support \ Jprev.support).ncard := (Set.ncard_pos (Set.toFinite _)).mpr
        (support_sdiff_nonempty_of_induced hmax.1 hmax.2.1 (ih (by omega)))
      have hle_max := hmax.2.2 J' (lt_trans hmax.1 hJ'lt) hJ'H
      rw [rhoCut_def, rhoCut_def, hsupp, ENNReal.div_le_iff_le_mul
          (Or.inl (by exact_mod_cast hv_pos.ne')) (Or.inl (ENNReal.natCast_ne_top _)),
        ENNReal.div_mul_cancel (by exact_mod_cast hv_pos.ne') (ENNReal.natCast_ne_top _)] at hle_max
      have : (J' \ Jprev).edgeSet.ncard ≤ (J \ Jprev).edgeSet.ncard := by exact_mod_cast hle_max
      omega
  refine ⟨hind, fun s hs ↦ ?_⟩
  have hmax := hstep s hs
  have hne := support_sdiff_nonempty_of_induced hmax.1 hmax.2.1 (hind s hs.le)
  exact ⟨hne, rhoCut_pos_of_lt hmax.1, ENNReal.div_lt_top (ENNReal.natCast_ne_top _)
    (by exact_mod_cast ((Set.ncard_pos (Set.toFinite _)).mpr hne).ne')⟩

private lemma rhoCut_chain_eq_of_const {V' : Type*} [Finite V'] {H : SimpleGraph V'}
    {Jtilde : ℕ → SimpleGraph V'} {ℓ : ℕ}
    (hstep : ∀ s < ℓ, IsRhoMaximizer H (Jtilde s) (Jtilde (s + 1)))
    (hfin : ∀ s < ℓ, ((Jtilde (s + 1)).support \ (Jtilde s).support).Nonempty ∧
      0 < rhoCut (Jtilde (s + 1)) (Jtilde s) ∧ rhoCut (Jtilde (s + 1)) (Jtilde s) < ⊤)
    {a b : ℕ} (hab : a < b) (hb : b ≤ ℓ)
    (hconst : ∀ k, a ≤ k → k < b →
      rhoCut (Jtilde (k + 1)) (Jtilde k) = rhoCut (Jtilde (a + 1)) (Jtilde a)) :
    Jtilde a < Jtilde b ∧ rhoCut (Jtilde b) (Jtilde a) = rhoCut (Jtilde (a + 1)) (Jtilde a) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
  induction d with
  | zero => exact ⟨(hstep a (by omega)).1, rfl⟩
  | succ d ih =>
    obtain ⟨hlt_prev, hrho_prev⟩ :=
      ih (by omega) (by omega) fun k hk1 hk2 ↦ hconst k hk1 (by omega)
    have had_lt : a + (d + 1) < ℓ := by omega
    have hlast := (hstep (a + (d + 1)) had_lt).1
    set e₁ := (Jtilde (a + (d + 1)) \ Jtilde a).edgeSet.ncard
    set v₁ := ((Jtilde (a + (d + 1))).support \ (Jtilde a).support).ncard
    set e₂ := (Jtilde (a + (d + 1) + 1) \ Jtilde (a + (d + 1))).edgeSet.ncard
    set v₂ := ((Jtilde (a + (d + 1) + 1))).support \ (Jtilde (a + (d + 1))).support |>.ncard
    have hv₂_pos : 0 < v₂ := (Set.ncard_pos (Set.toFinite _)).mpr (hfin _ had_lt).1
    have hv₁_pos : 0 < v₁ := support_sdiff_ncard_pos_of_rhoCut_lt_top hlt_prev
      (hrho_prev.symm ▸ (hfin a (by omega)).2.2)
    have hmul : e₁ * v₂ = e₂ * v₁ := (ennreal_nat_div_eq_iff hv₁_pos hv₂_pos).mp (by
      rw [← rhoCut_def, ← rhoCut_def, hrho_prev, hconst (a + (d + 1)) (by omega) (by omega)])
    refine ⟨lt_trans hlt_prev hlast, ?_⟩
    rw [show a + (d + 1 + 1) = a + (d + 1) + 1 from by omega, ← hrho_prev, rhoCut_def, rhoCut_def,
      edgeSet_sdiff_ncard_add hlt_prev.le hlast.le, support_sdiff_ncard_add hlt_prev.le hlast.le,
      ennreal_nat_div_eq_iff (by omega : 0 < v₁ + v₂) hv₁_pos]
    change (e₁ + e₂) * v₁ = e₁ * (v₁ + v₂); linarith

/-- Every merged segment `[s_t, s_{t+1}]` in the greedy density-run partition yields the maximal
density maximizer `IsMaximalRhoMaximizer H (Jtilde (s_t)) (Jtilde (s_{t+1}))`
(`appendix_iz.tex:173-180`). -/
theorem greedyMerge_isMaximalRhoMaximizer {V' : Type*} [Finite V'] {H : SimpleGraph V'}
    {Jtilde : ℕ → SimpleGraph V'} {ℓ : ℕ} (hJ0 : Jtilde 0 = ⊥) (hJℓ : Jtilde ℓ = H)
    (hstep : ∀ s < ℓ, IsRhoMaximizer H (Jtilde s) (Jtilde (s + 1)))
    {t : ℕ} (ht : t < greedyMergeLen Jtilde ℓ) :
    IsMaximalRhoMaximizer H (Jtilde (greedyMergeIdx Jtilde ℓ t))
      (Jtilde (greedyMergeIdx Jtilde ℓ (t + 1))) := by
  have ⟨hind, hfin⟩ := isInduced_of_rhoMaximizerChain hJ0 hstep
  have hmono_le : ∀ a b, a ≤ b → b ≤ ℓ → Jtilde a ≤ Jtilde b := fun a b hab hb ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact (ih (by omega) (by omega)).trans (hstep (a + d) (by omega)).1.le
  set s₀ := greedyMergeIdx Jtilde ℓ t; set s₁ := greedyMergeIdx Jtilde ℓ (t + 1)
  have hs₀_lt : s₀ < ℓ := greedyMergeIdx_lt_of_lt_len Jtilde ht
  obtain ⟨hs_lt, hs_le, hs_end, hs_const⟩ := greedyRunEnd_of_lt Jtilde hs₀_lt
  change s₀ < s₁ at hs_lt; change s₁ ≤ ℓ at hs_le
  obtain ⟨hAB_lt, hAB_rho⟩ := rhoCut_chain_eq_of_const hstep hfin hs_lt hs_le hs_const
  have hB_le_H : Jtilde s₁ ≤ H := hJℓ ▸ hmono_le s₁ ℓ hs_le le_rfl
  have hA_max : IsRhoMaximizer H (Jtilde s₀) (Jtilde s₁) :=
    ⟨hAB_lt, hB_le_H, fun J' hAJ' hJH ↦ hAB_rho ▸ (hstep s₀ hs₀_lt).2.2 J' hAJ' hJH⟩
  refine ⟨hA_max, fun J' hJ' ↦ ?_⟩
  by_cases hs₁_eq : s₁ = ℓ
  · rw [hs₁_eq, hJℓ]; exact hJ'.2.1
  · have hs₁_lt : s₁ < ℓ := lt_of_le_of_ne hs_le hs₁_eq
    have hdrop_lt : rhoCut (Jtilde (s₁ + 1)) (Jtilde s₁) < rhoCut (Jtilde s₁) (Jtilde s₀) :=
      lt_of_le_of_ne (rhoCut_le_of_isRhoMaximizer hAB_lt (hstep s₁ hs₁_lt).1.le
        fun K hAK hKH ↦ hA_max.2.2 K hAK (hKH.trans (hstep s₁ hs₁_lt).2.1))
        (hAB_rho ▸ hs_end.resolve_left hs₁_eq)
    by_contra hnot_le
    set A := Jtilde s₀; set B := Jtilde s₁; set U := B ⊔ J'
    have hBU : B < U :=
      lt_of_le_of_ne le_sup_left fun hEq ↦ hnot_le (le_sup_right.trans hEq.symm.le)
    have hUH : U ≤ H := sup_le hB_le_H hJ'.2.1
    have heq_BA_J' : rhoCut B A = rhoCut J' A :=
      le_antisymm (hJ'.2.2 B hAB_lt hB_le_H) (hA_max.2.2 J' hJ'.1 hJ'.2.1)
    have hU_eq : rhoCut U A = rhoCut B A := le_antisymm
      (hA_max.2.2 U (lt_of_lt_of_le hAB_lt le_sup_left) hUH)
      (by simpa [← heq_BA_J'] using
        rhoCut_sup_ge_min hAB_lt.le hJ'.1.le (Or.inl hA_max.isBalancedGraphCut))
    set e₁ := (B \ A).edgeSet.ncard; set v₁ := (B.support \ A.support).ncard
    set e₂ := (U \ B).edgeSet.ncard; set v₂ := (U.support \ B.support).ncard
    have hv₁_pos : 0 < v₁ := support_sdiff_ncard_pos_of_rhoCut_lt_top hAB_lt
      (hAB_rho.symm ▸ (hfin s₀ hs₀_lt).2.2)
    have hv₂_pos : 0 < v₂ := (Set.ncard_pos (Set.toFinite _)).mpr
      (support_sdiff_nonempty_of_induced hBU hUH (hind s₁ hs_le))
    have hmul : (e₁ + e₂) * v₁ = e₁ * (v₁ + v₂) :=
      (ennreal_nat_div_eq_iff (by omega : 0 < v₁ + v₂) hv₁_pos).mp (by
        rw [← edgeSet_sdiff_ncard_add hAB_lt.le hBU.le,
          ← support_sdiff_ncard_add hAB_lt.le hBU.le, ← rhoCut_def, ← rhoCut_def, hU_eq])
    have hUB_eq : rhoCut U B = rhoCut B A := by
      rw [rhoCut_def, rhoCut_def, ennreal_nat_div_eq_iff hv₂_pos hv₁_pos]
      change e₂ * v₁ = e₁ * v₂; linarith
    have hU_le_next := (hstep s₁ hs₁_lt).2.2 U hBU hUH
    rw [hUB_eq] at hU_le_next; exact lt_irrefl _ (lt_of_le_of_lt hU_le_next hdrop_lt)

/-- The number of greedily merged steps equals `onionLength H` (`appendix_iz.tex:173-180`). -/
theorem greedyMerge_length_eq_onionLength {V' : Type*} [Finite V'] {H : SimpleGraph V'}
    {Jtilde : ℕ → SimpleGraph V'} {ℓ : ℕ} (hJ0 : Jtilde 0 = ⊥) (hJℓ : Jtilde ℓ = H)
    (hstep : ∀ s < ℓ, IsRhoMaximizer H (Jtilde s) (Jtilde (s + 1))) :
    greedyMergeLen Jtilde ℓ = onionLength H :=
  (onionLayer_unique (J := fun t ↦ Jtilde (greedyMergeIdx Jtilde ℓ t))
    (M := greedyMergeLen Jtilde ℓ) (by simp [hJ0]) (by rw [greedyMergeIdx_greedyMergeLen, hJℓ])
    fun t ht ↦ greedyMerge_isMaximalRhoMaximizer hJ0 hJℓ hstep ht).1

/-- Every greedily merged layer `Jtilde (greedyMergeIdx Jtilde ℓ t)` coincides with the canonical
onion decomposition layer `onionLayer H t` (`appendix_iz.tex:173-180`). -/
theorem greedyMerge_eq_onionLayer {V' : Type*} [Finite V'] {H : SimpleGraph V'}
    {Jtilde : ℕ → SimpleGraph V'} {ℓ : ℕ} (hJ0 : Jtilde 0 = ⊥) (hJℓ : Jtilde ℓ = H)
    (hstep : ∀ s < ℓ, IsRhoMaximizer H (Jtilde s) (Jtilde (s + 1)))
    {t : ℕ} (ht : t ≤ greedyMergeLen Jtilde ℓ) :
    Jtilde (greedyMergeIdx Jtilde ℓ t) = onionLayer H t :=
  (onionLayer_unique (J := fun t ↦ Jtilde (greedyMergeIdx Jtilde ℓ t))
    (M := greedyMergeLen Jtilde ℓ) (by simp [hJ0])
    (by rw [greedyMergeIdx_greedyMergeLen, hJℓ])
    fun k hk ↦ greedyMerge_isMaximalRhoMaximizer hJ0 hJℓ hstep hk).2 t ht

end GreedyMerging

end Papers.arxiv_2503_15723
