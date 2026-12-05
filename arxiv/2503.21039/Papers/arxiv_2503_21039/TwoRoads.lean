module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Héctor A. Chang-Lara and Sergio D. Zapeta-Tzul, "A dynamic model of congestion",
arXiv:2503.21039, https://arxiv.org/abs/2503.21039v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2503_21039.Appendix
public import Papers.arxiv_2503_21039.Basic
public import Papers.arxiv_2503_21039.DynamicKKT
public import Papers.arxiv_2503_21039.GeodesicWardrop
public import Papers.arxiv_2503_21039.Smirnov
public import Papers.arxiv_2503_21039.TimeExtended
public import Papers.arxiv_2503_21039.TwoRoadsLocal

import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_21039.Beckmann
import Papers.arxiv_2503_21039.Poincare

/-!
# Dynamic Congestion at the Intersection of Two Roads

Formalization of Section 5.2 ("The intersection of two roads") of Héctor A. Chang-Lara and
Sergio D. Zapeta-Tzul, "A dynamic model of congestion" (`arXiv:2503.21039v1`), proved under
standard Lean axioms.

## Source correspondence & errata

Anchored to `main.tex` (`arXiv:2503.21039v1`, Section 5.2):
- Lines 2568–2595: `twoRoadDigraph`, `twoRoadMu`, `twoRoadNu`,
  `divFlow_twoRoad_iff`, `twoRoad_beckmann_iff_seq_opt`.
- Lines 2596–2624: `twoRoadL`, `twoRoadGradAlpha`,
  `twoRoad_lagrangian_ibp`, `twoRoad_kkt_necessity`, `twoRoad_kkt_sufficiency_of_convex`.
- Lines 2631–2668:
  `twoRoadQuadPot`, `twoRoadQuadInteraction_eq_sq`, `twoRoadQuadPot_convexOn_iff`,
  `twoRoadQuadPot_strictConvexOn_iff_false`, `twoRoadQuadInteraction_strictConvexOn_iff`,
  `twoRoadQuadFunctional_strictConvexOn_iff`, `twoRoadQuad_eq_2roads2_literal_counterexample`
  (see `TwoRoadsBridge.lean` for `twoRoadQuad_kkt_iff`, `twoRoadQuad_existsUnique_minimizer`,
  `twoRoadQuad_coord_minimizer`, `twoRoadQuad_wardrop_equilibrium`, and Algorithm
  `\label{alg:2roads}`).

Source discrepancies:
- In `\label{eq:eq_2roads2}` (lines 2651–2652), $\varepsilon j_k$ in $L$ is differentiated with
  respect to $j_k$ as $\varepsilon j_k$ instead of $\varepsilon$
  (`twoRoadQuad_eq_2roads2_literal_counterexample`); the repaired equation
  $(-\Delta) j_k + \gamma (-\Delta) j_{1-k} + \varepsilon = D\alpha_k$ holds
  (`twoRoadQuad_kkt_iff`).
- Line 2664 claims strict convexity iff $\gamma \in (0, 1)$; it also holds at $\gamma = 0$ on the
  interior variables (`twoRoadQuadFunctional_strictConvexOn_iff`), while `twoRoadQuadPot` is affine
  in the waiting variables $i_{a_k a_k}$ (`twoRoadQuadPot_strictConvexOn_iff_false`).
-/

@[expose] public section

namespace Papers.arxiv_2503_21039

open Filter Finset Function Set TauCeti
open scoped ContDiff ENNReal Topology Papers.arxiv_2503_21039

/-! ### 1. Two-Road Digraph, Marginals, and Flow-Sequence Parameterization -/

/-- Two-road intersection digraph $G = (N_1 \cup N_2, E_1 \cup E_2)$ on `Fin 2 × Fin 2`, where
$(k, 0) = a_k$ and $(k, 1) = b_k$ with edges $(a_k, a_k)$ and $(a_k, b_k)$ for $k \in \{0, 1\}$. -/
def twoRoadDigraph : Digraph (Fin 2 × Fin 2) where
  Adj p₁ p₂ := p₁.1 = p₂.1 ∧ p₁.2 = 0

lemma twoRoadDigraph_def : twoRoadDigraph.Adj = fun p₁ p₂ ↦ p₁.1 = p₂.1 ∧ p₁.2 = 0 := rfl
@[simp, grind =] lemma twoRoadDigraph_adj (p₁ p₂ : Fin 2 × Fin 2) :
    twoRoadDigraph.Adj p₁ p₂ ↔ p₁.1 = p₂.1 ∧ p₁.2 = 0 := Iff.rfl

/-- Waiting self-loop edge $(a_k, a_k)$ on road $k \in \{0, 1\}$. -/
def twoRoadAA (k : Fin 2) : Edge twoRoadDigraph :=
  Edge.mk' (G := twoRoadDigraph) (x := (k, 0)) (y := (k, 0)) ⟨rfl, rfl⟩
/-- Crossing edge $(a_k, b_k)$ on road $k \in \{0, 1\}$. -/
def twoRoadAB (k : Fin 2) : Edge twoRoadDigraph :=
  Edge.mk' (G := twoRoadDigraph) (x := (k, 0)) (y := (k, 1)) ⟨rfl, rfl⟩
@[simp, grind =] lemma twoRoadAA_src (k : Fin 2) : (twoRoadAA k).src = (k, 0) := rfl
@[simp, grind =] lemma twoRoadAA_dst (k : Fin 2) : (twoRoadAA k).dst = (k, 0) := rfl
@[simp, grind =] lemma twoRoadAB_src (k : Fin 2) : (twoRoadAB k).src = (k, 0) := rfl
@[simp, grind =] lemma twoRoadAB_dst (k : Fin 2) : (twoRoadAB k).dst = (k, 1) := rfl
lemma twoRoadAA_injective : Function.Injective twoRoadAA := fun _ _ h ↦
  congrArg Prod.fst (congrArg Edge.src h)
lemma twoRoadAB_injective : Function.Injective twoRoadAB := fun _ _ h ↦
  congrArg Prod.fst (congrArg Edge.src h)
lemma twoRoadAA_ne_twoRoadAB (k₁ k₂ : Fin 2) : twoRoadAA k₁ ≠ twoRoadAB k₂ := fun h ↦ by
  have := congrArg (fun e : Edge twoRoadDigraph ↦ e.dst.2) h; simp at this

/-- Every edge of `twoRoadDigraph` is one of `twoRoadAA 0`, `twoRoadAA 1`, `twoRoadAB 0`, or
`twoRoadAB 1`. -/
theorem twoRoad_edge_cases (e : Edge twoRoadDigraph) :
    e = twoRoadAA 0 ∨ e = twoRoadAA 1 ∨ e = twoRoadAB 0 ∨ e = twoRoadAB 1 := by
  rcases e with ⟨⟨⟨k₁, s₁⟩, ⟨k₂, s₂⟩⟩, hk, hs₁⟩; dsimp at hk hs₁; subst hk hs₁
  fin_cases k₁ <;> fin_cases s₂ <;> first
    | exact Or.inl (Edge.ext rfl rfl)
    | exact Or.inr (Or.inl (Edge.ext rfl rfl))
    | exact Or.inr (Or.inr (Or.inl (Edge.ext rfl rfl)))
    | exact Or.inr (Or.inr (Or.inr (Edge.ext rfl rfl)))

/-- Explicit four-term expansion of a sum over `Edge twoRoadDigraph`. -/
theorem sum_edge_twoRoad {M : Type*} [AddCommMonoid M] (f : Edge twoRoadDigraph → M) :
    (∑ e : Edge twoRoadDigraph, f e) =
      f (twoRoadAA 0) + f (twoRoadAA 1) + f (twoRoadAB 0) + f (twoRoadAB 1) := by
  classical
  have huniv : (Finset.univ : Finset (Edge twoRoadDigraph)) =
      {twoRoadAA 0, twoRoadAA 1, twoRoadAB 0, twoRoadAB 1} := by ext e; simp [twoRoad_edge_cases e]
  rw [huniv, Finset.sum_insert (by simp [twoRoadAA_injective.ne, twoRoadAA_ne_twoRoadAB]),
    Finset.sum_insert (by simp [twoRoadAA_ne_twoRoadAB]),
    Finset.sum_pair (twoRoadAB_injective.ne (by decide))]; simp only [add_assoc]

/-- Road mass assignment $m_0 = m_1$, $m_1 = 1 - m_1$ indexed by `Fin 2`. -/
def twoRoadMass (m₁ : ℝ) (k : Fin 2) : ℝ := if k = 0 then m₁ else 1 - m₁
lemma twoRoadMass_def (m₁ : ℝ) :
    twoRoadMass m₁ = fun k ↦ if k = 0 then m₁ else 1 - m₁ := rfl
@[simp, grind =] lemma twoRoadMass_zero (m₁ : ℝ) : twoRoadMass m₁ 0 = m₁ := rfl
@[simp, grind =] lemma twoRoadMass_one (m₁ : ℝ) : twoRoadMass m₁ 1 = 1 - m₁ := rfl

/-- Initial marginal $\mu(a_k) = m_k$, $\mu(b_k) = 0$ on `Fin 2 × Fin 2`. -/
def twoRoadMu (m₁ : ℝ) (p : Fin 2 × Fin 2) : ℝ := if p.2 = 0 then twoRoadMass m₁ p.1 else 0
lemma twoRoadMu_def (m₁ : ℝ) :
    twoRoadMu m₁ = fun p ↦ if p.2 = 0 then twoRoadMass m₁ p.1 else 0 := rfl
@[simp, grind =] lemma twoRoadMu_apply (m₁ : ℝ) (p : Fin 2 × Fin 2) :
    twoRoadMu m₁ p = if p.2 = 0 then twoRoadMass m₁ p.1 else 0 := rfl

/-- Target marginal $\nu(b_k) = m_k$, $\nu(a_k) = 0$ on `Fin 2 × Fin 2`. -/
def twoRoadNu (m₁ : ℝ) (p : Fin 2 × Fin 2) : ℝ := if p.2 = 1 then twoRoadMass m₁ p.1 else 0
lemma twoRoadNu_def (m₁ : ℝ) :
    twoRoadNu m₁ = fun p ↦ if p.2 = 1 then twoRoadMass m₁ p.1 else 0 := rfl
@[simp, grind =] lemma twoRoadNu_apply (m₁ : ℝ) (p : Fin 2 × Fin 2) :
    twoRoadNu m₁ p = if p.2 = 1 then twoRoadMass m₁ p.1 else 0 := rfl

/-- Canonical road-preserving transport plan on `twoRoadDigraph`. -/
def twoRoadCoupling (m₁ : ℝ) (q : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) : ℝ :=
  if q.1.1 = q.2.1 ∧ q.1.2 = 0 ∧ q.2.2 = 1 then twoRoadMass m₁ q.1.1 else 0
lemma twoRoadCoupling_def (m₁ : ℝ) : twoRoadCoupling m₁ = fun q ↦
    if q.1.1 = q.2.1 ∧ q.1.2 = 0 ∧ q.2.2 = 1 then twoRoadMass m₁ q.1.1 else 0 := rfl
@[simp, grind =] lemma twoRoadCoupling_apply (m₁ : ℝ) (q : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
    twoRoadCoupling m₁ q =
      if q.1.1 = q.2.1 ∧ q.1.2 = 0 ∧ q.2.2 = 1 then twoRoadMass m₁ q.1.1 else 0 := rfl

/-- For $m_1 \in [0, 1]$, `twoRoadMu m₁` is a probability distribution on `Fin 2 × Fin 2`. -/
theorem twoRoadMu_mem_probDistSet {m₁ : ℝ} (hm : m₁ ∈ Set.Icc (0 : ℝ) 1) :
    twoRoadMu m₁ ∈ ProbDistSet (Fin 2 × Fin 2) := by
  rw [mem_probDistSet_iff_sum]; refine ⟨fun ⟨k, s⟩ ↦ ?_, by simp [Fintype.sum_prod_type]⟩
  fin_cases k <;> fin_cases s <;> simp <;> linarith [hm.1, hm.2]

/-- For $m_1 \in [0, 1]$, `twoRoadNu m₁` is a probability distribution on `Fin 2 × Fin 2`. -/
theorem twoRoadNu_mem_probDistSet {m₁ : ℝ} (hm : m₁ ∈ Set.Icc (0 : ℝ) 1) :
    twoRoadNu m₁ ∈ ProbDistSet (Fin 2 × Fin 2) := by
  rw [mem_probDistSet_iff_sum]; refine ⟨fun ⟨k, s⟩ ↦ ?_, by simp [Fintype.sum_prod_type]⟩
  fin_cases k <;> fin_cases s <;> simp <;> linarith [hm.1, hm.2]

/-- For $m_1 \in [0, 1]$, `twoRoadCoupling m₁` belongs to
`PiCouplings (twoRoadMu m₁) (twoRoadNu m₁)`. -/
theorem twoRoadCoupling_mem_piCouplings {m₁ : ℝ} (hm : m₁ ∈ Set.Icc (0 : ℝ) 1) :
    twoRoadCoupling m₁ ∈ PiCouplings (twoRoadMu m₁) (twoRoadNu m₁) := by
  rw [mem_piCouplings_iff, mem_probDistSet_iff_sum]
  refine ⟨⟨fun ⟨⟨k₁, s₁⟩, ⟨k₂, s₂⟩⟩ ↦ ?_, by simp [Fintype.sum_prod_type]⟩, ?_, ?_⟩
  · fin_cases k₁ <;> fin_cases s₁ <;> fin_cases k₂ <;> fin_cases s₂ <;>
      simp <;> linarith [hm.1, hm.2]
  · ext ⟨k, s⟩; rw [margSrc_def, Fintype.sum_prod_type]; fin_cases k <;> fin_cases s <;> simp
  · ext ⟨k, s⟩; rw [margDst_def, Fintype.sum_prod_type]; fin_cases k <;> fin_cases s <;> simp

/-- Every walk in `depositDigraph twoRoadDigraph T` stays within the same road component
$k \in \{0, 1\}$. -/
theorem depositDigraph_twoRoad_walk_road_eq {T : ℕ}
    (w : Walk (depositDigraph twoRoadDigraph T)) : w.src.1.1 = w.dst.1.1 := by
  induction w using Walk.induction with
  | nil _ => rfl
  | cons w e h ih =>
    rw [Walk.src_cons, Walk.dst_cons, ih, h]
    rcases (depositEdgeEquiv twoRoadDigraph T).symm.surjective e with ⟨e' | ⟨x, t⟩, rfl⟩
    · rcases (timeEdgeEquiv twoRoadDigraph T).symm.surjective e' with ⟨⟨e₀, _⟩, rfl⟩; exact e₀.adj.1
    · rfl

/-- Waiting-mass sequence $j_k(t)$ extracted from a deposit edge flow $i$ on
`depositDigraph twoRoadDigraph T` ($j_k(0) = m_k$, $j_k(t + 1) = i(a_k, a_k, t + 1)$). -/
def twoRoadSeqOfFlow (T : ℕ) (m₁ : ℝ)
    (i : Edge (depositDigraph twoRoadDigraph T) → ℝ) (k : Fin 2) : ℕ → ℝ
  | 0 => twoRoadMass m₁ k
  | t + 1 => if h : t < T then i (timeEdge (twoRoadAA k) ⟨t, h⟩).toDeposit else 0
lemma twoRoadSeqOfFlow_zero (T : ℕ) (m₁ : ℝ)
    (i : Edge (depositDigraph twoRoadDigraph T) → ℝ) (k : Fin 2) :
    twoRoadSeqOfFlow T m₁ i k 0 = twoRoadMass m₁ k := rfl
lemma twoRoadSeqOfFlow_succ (T : ℕ) (m₁ : ℝ)
    (i : Edge (depositDigraph twoRoadDigraph T) → ℝ) (k : Fin 2) {t : ℕ} (ht : t < T) :
    twoRoadSeqOfFlow T m₁ i k (t + 1) = i (timeEdge (twoRoadAA k) ⟨t, ht⟩).toDeposit := by
  simp [twoRoadSeqOfFlow, ht]
lemma twoRoadSeqOfFlow_of_gt {T : ℕ} (m₁ : ℝ)
    (i : Edge (depositDigraph twoRoadDigraph T) → ℝ) (k : Fin 2) {t : ℕ} (ht : T < t) :
    twoRoadSeqOfFlow T m₁ i k t = 0 := by
  cases t with
  | zero => omega
  | succ s => simp [twoRoadSeqOfFlow, show ¬(s < T) by omega]

/-- Deposit edge flow reconstructed from a road-indexed sequence $j : \mathrm{Fin}\,2 \to
\mathbb{N} \to \mathbb{R}$. -/
def twoRoadFlowOfSeq (T : ℕ) (j : Fin 2 → ℕ → ℝ)
    (e : Edge (depositDigraph twoRoadDigraph T)) : ℝ :=
  match depositEdgeEquiv twoRoadDigraph T e with
  | Sum.inl e' =>
    let p := timeEdgeEquiv twoRoadDigraph T e'
    if p.1.dst.2 = 0 then j p.1.src.1 (p.2.val + 1) else -diffBack (j p.1.src.1) (p.2.val + 1)
  | Sum.inr (x, t) => if x.2 = 1 then -diffBack (j x.1) (t.val + 1) else 0
lemma twoRoadFlowOfSeq_def (T : ℕ) (j : Fin 2 → ℕ → ℝ) : twoRoadFlowOfSeq T j = fun e ↦
    match depositEdgeEquiv twoRoadDigraph T e with
    | Sum.inl e' =>
      let p := timeEdgeEquiv twoRoadDigraph T e'
      if p.1.dst.2 = 0 then j p.1.src.1 (p.2.val + 1) else -diffBack (j p.1.src.1) (p.2.val + 1)
    | Sum.inr (x, t) => if x.2 = 1 then -diffBack (j x.1) (t.val + 1) else 0 := rfl
@[simp, grind =] lemma twoRoadFlowOfSeq_AA (T : ℕ) (j : Fin 2 → ℕ → ℝ) (k : Fin 2) (t : Fin T) :
    twoRoadFlowOfSeq T j (timeEdge (twoRoadAA k) t).toDeposit = j k (t.val + 1) := by
  simp [twoRoadFlowOfSeq]
@[simp, grind =] lemma twoRoadFlowOfSeq_AB (T : ℕ) (j : Fin 2 → ℕ → ℝ) (k : Fin 2) (t : Fin T) :
    twoRoadFlowOfSeq T j (timeEdge (twoRoadAB k) t).toDeposit = -diffBack (j k) (t.val + 1) := by
  simp [twoRoadFlowOfSeq]
@[simp, grind =] lemma twoRoadFlowOfSeq_deposit_A (T : ℕ) (j : Fin 2 → ℕ → ℝ) (k : Fin 2)
    (t : Fin T) : twoRoadFlowOfSeq T j (depositEdge twoRoadDigraph T (k, 0) t) = 0 := by
  simp [twoRoadFlowOfSeq]
@[simp, grind =] lemma twoRoadFlowOfSeq_deposit_B (T : ℕ) (j : Fin 2 → ℕ → ℝ) (k : Fin 2)
    (t : Fin T) :
    twoRoadFlowOfSeq T j (depositEdge twoRoadDigraph T (k, 1) t) = -diffBack (j k) (t.val + 1) := by
  simp [twoRoadFlowOfSeq]

private lemma sum_edge_deposit_twoRoad {T : ℕ}
    (F : Edge (depositDigraph twoRoadDigraph T) → ℝ) :
    (∑ e : Edge (depositDigraph twoRoadDigraph T), F e) =
      (∑ k : Fin 2, ∑ t : Fin T,
        (F (timeEdge (twoRoadAA k) t).toDeposit + F (timeEdge (twoRoadAB k) t).toDeposit)) +
      (∑ k : Fin 2, ∑ t : Fin T,
        (F (depositEdge twoRoadDigraph T (k, 0) t) +
          F (depositEdge twoRoadDigraph T (k, 1) t))) := by
  rw [← (depositEdgeEquiv twoRoadDigraph T).symm.sum_comp, Fintype.sum_sum_type]; congr 1
  · simp only [depositEdgeEquiv_symm_inl]
    rw [← ((timeEdgeEquiv twoRoadDigraph T).symm.sum_comp (fun e' ↦ F e'.toDeposit)),
      Fintype.sum_prod_type]
    simp_rw [timeEdgeEquiv_symm_apply, sum_edge_twoRoad, Fin.sum_univ_two, Finset.sum_add_distrib]
    ring
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Fin.sum_univ_two, ← Finset.sum_add_distrib]; rfl

private lemma divFlow_deposit_twoRoad {T : ℕ}
    (i : Edge (depositDigraph twoRoadDigraph T) → ℝ) :
    (∀ k : Fin 2, ∀ t : Fin (T + 1), divFlow i ((k, 0), Sum.inl t) =
      (if ht : t.val < T then i (timeEdge (twoRoadAA k) ⟨t.val, ht⟩).toDeposit +
          i (timeEdge (twoRoadAB k) ⟨t.val, ht⟩).toDeposit else 0) +
      (if ht0 : 1 ≤ t.val then
        i (depositEdge twoRoadDigraph T (k, 0) ⟨t.val - 1, by have := t.isLt; omega⟩) -
          i (timeEdge (twoRoadAA k) ⟨t.val - 1, by have := t.isLt; omega⟩).toDeposit else 0)) ∧
    (∀ k : Fin 2, ∀ t : Fin (T + 1), divFlow i ((k, 1), Sum.inl t) =
      if ht0 : 1 ≤ t.val then
        i (depositEdge twoRoadDigraph T (k, 1) ⟨t.val - 1, by have := t.isLt; omega⟩) -
          i (timeEdge (twoRoadAB k) ⟨t.val - 1, by have := t.isLt; omega⟩).toDeposit else 0) ∧
    (∀ k : Fin 2,
      divFlow i ((k, 0), Sum.inr ()) = -∑ t : Fin T, i (depositEdge twoRoadDigraph T (k, 0) t)) ∧
    (∀ k : Fin 2, divFlow i ((k, 1), Sum.inr ()) =
      -∑ t : Fin T, i (depositEdge twoRoadDigraph T (k, 1) t)) := by
  classical
  have hcast (t : Fin (T + 1)) (F : Fin T → ℝ) :
      (∑ s : Fin T, if s.castSucc = t then F s else 0) =
        if ht : t.val < T then F ⟨t.val, ht⟩ else 0 := by
    split_ifs with ht
    · simp [show ∀ s : Fin T, (s.castSucc = t) ↔ s = ⟨t.val, ht⟩ from fun s ↦ by simp [Fin.ext_iff]]
    · exact Finset.sum_eq_zero fun s _ ↦ ite_eq_right fun h ↦
        ht (by have := congrArg Fin.val h; simp at this; omega)
  have hsucc (t : Fin (T + 1)) (F : Fin T → ℝ) :
      (∑ s : Fin T, if s.succ = t then F s else 0) =
        if ht0 : 1 ≤ t.val then F ⟨t.val - 1, by have := t.isLt; omega⟩ else 0 := by
    split_ifs with ht0
    · simp [show ∀ s : Fin T, (s.succ = t) ↔ s = ⟨t.val - 1, by have := t.isLt; omega⟩ from
        fun s ↦ by simp [Fin.ext_iff]; omega]
    · exact Finset.sum_eq_zero fun s _ ↦ ite_eq_right fun h ↦
        ht0 (by have := congrArg Fin.val h; simp at this; omega)
  refine ⟨fun k t ↦ ?_, fun k t ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩ <;>
    (rw [divFlow_def, sum_edge_deposit_twoRoad, sum_edge_deposit_twoRoad]
     simp only [Finset.sum_add_distrib, Edge.toDeposit_src, Edge.toDeposit_dst, timeEdge_src,
       timeEdge_dst, depositEdge_src, depositEdge_dst, twoRoadAA_src, twoRoadAA_dst, twoRoadAB_src,
       twoRoadAB_dst, Prod.mk.injEq, Sum.inl.injEq, reduceCtorEq, and_false, ↓reduceIte,
       Finset.sum_const_zero, add_zero, zero_add, zero_sub, and_true])
  · rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; fin_cases k <;>
      simp [hcast, hsucc] <;> split_ifs <;> ring
  · rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; fin_cases k <;>
      simp [hsucc] <;> split_ifs <;> ring
  · rw [Fin.sum_univ_two]; fin_cases k <;> simp
  · rw [Fin.sum_univ_two]; fin_cases k <;> simp

private lemma divFlow_twoRoad_iff_fwd {T : ℕ} (hT : 1 ≤ T) (m₁ : ℝ)
    {i : Edge (depositDigraph twoRoadDigraph T) → ℝ}
    (hi : i ∈ orthant (Edge (depositDigraph twoRoadDigraph T)))
    (hdiv : divFlow i = depositInitInc T (twoRoadMu m₁) - depositEndInc T (twoRoadNu m₁)) :
    let j := twoRoadSeqOfFlow T m₁ i
    (∀ k : Fin 2, j k T = 0) ∧
    (∀ k : Fin 2, ∀ t : Fin T,
      i (timeEdge (twoRoadAB k) t).toDeposit = -diffBack (j k) (t.val + 1)) ∧
    (∀ k : Fin 2, ∀ t : Fin T,
      i (depositEdge twoRoadDigraph T (k, 1) t) = -diffBack (j k) (t.val + 1)) ∧
    (∀ k : Fin 2, ∀ t : Fin T, i (depositEdge twoRoadDigraph T (k, 0) t) = 0) := by
  obtain ⟨hdA, hdB, hdwA, _⟩ := divFlow_deposit_twoRoad i
  set j := twoRoadSeqOfFlow T m₁ i
  have hj_pred (k : Fin 2) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
      j k t = i (timeEdge (twoRoadAA k) ⟨t - 1, by omega⟩).toDeposit := by
    have h := twoRoadSeqOfFlow_succ T m₁ i k (show t - 1 < T by omega)
    rwa [Nat.sub_add_cancel ht1] at h
  have hdepA0 (k : Fin 2) (t : Fin T) : i (depositEdge twoRoadDigraph T (k, 0) t) = 0 := by
    have hw := congrFun hdiv ((k, 0), Sum.inr ())
    rw [hdwA k, Pi.sub_apply, depositInitInc_inr, depositEndInc_inr, twoRoadNu_apply] at hw
    simp only [Fin.zero_ne_one, ↓reduceIte, sub_zero] at hw
    exact (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ hi _).1 (by linarith) t (Finset.mem_univ t)
  have hjT (k : Fin 2) : j k T = 0 := by
    have hkT := congrFun hdiv ((k, 0), Sum.inl ⟨T, by omega⟩)
    rw [hdA k ⟨T, by omega⟩, Pi.sub_apply, depositInitInc_inl, depositEndInc_inl, sub_zero,
      ite_eq_right (Fin.ext_iff.not.2 (by simp; omega)), dite_eq_right (by simp), zero_add,
      dite_eq_left (by simp; omega), hdepA0 k ⟨T - 1, by omega⟩] at hkT
    rw [hj_pred k hT le_rfl]; dsimp at hkT; linarith
  have hAB (k : Fin 2) : ∀ t : Fin T,
      i (timeEdge (twoRoadAB k) t).toDeposit = -diffBack (j k) (t.val + 1) := fun ⟨t, ht⟩ ↦ by
    have hkt := congrFun hdiv ((k, 0), Sum.inl ⟨t, by omega⟩)
    rw [hdA k ⟨t, by omega⟩, Pi.sub_apply, depositInitInc_inl, depositEndInc_inl, sub_zero,
      dite_eq_left (by simp [ht])] at hkt
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · simp only [Fin.mk_zero, zero_lt_one, not_le_of_gt, ↓reduceDIte, add_zero, ↓reduceIte,
        twoRoadMu_apply] at hkt
      rw [diffBack_apply, Nat.add_sub_cancel, hj_pred k le_rfl hT]
      linarith [show j k 0 = twoRoadMass m₁ k from rfl]
    · rw [ite_eq_right (Fin.ext_iff.not.2 (by simp; omega)), dite_eq_left (by dsimp; omega),
        hdepA0 k ⟨t - 1, by omega⟩] at hkt
      rw [diffBack_apply, Nat.add_sub_cancel, hj_pred k ht_pos (by omega),
        hj_pred k (by omega) (by omega)]; dsimp at hkt ⊢; linarith
  refine ⟨hjT, hAB, fun k t ↦ ?_, hdepA0⟩
  have hkB := congrFun hdiv ((k, 1), Sum.inl t.succ)
  rw [hdB k t.succ, Pi.sub_apply, depositInitInc_inl, depositEndInc_inl, sub_zero,
    ite_eq_right (Fin.succ_ne_zero t), dite_eq_left (by simp [Fin.val_succ])] at hkB
  simp only [Fin.val_succ, Nat.add_sub_cancel, Fin.eta] at hkB; linarith [hAB k t]

/-- Divergence-constraint equivalence on `depositDigraph twoRoadDigraph T` (Section 5.2, lines
2580–2587). -/
theorem divFlow_twoRoad_iff {T : ℕ} (hT : 1 ≤ T) (m₁ : ℝ)
    {i : Edge (depositDigraph twoRoadDigraph T) → ℝ}
    (hi : i ∈ orthant (Edge (depositDigraph twoRoadDigraph T))) :
    divFlow i = depositInitInc T (twoRoadMu m₁) - depositEndInc T (twoRoadNu m₁) ↔
      let j := twoRoadSeqOfFlow T m₁ i
      (∀ k : Fin 2, j k T = 0) ∧
      (∀ k : Fin 2, ∀ t : Fin T,
        i (timeEdge (twoRoadAB k) t).toDeposit = -diffBack (j k) (t.val + 1)) ∧
      (∀ k : Fin 2, ∀ t : Fin T,
        i (depositEdge twoRoadDigraph T (k, 1) t) = -diffBack (j k) (t.val + 1)) ∧
      (∀ k : Fin 2, ∀ t : Fin T,
        i (depositEdge twoRoadDigraph T (k, 0) t) = 0) := by
  refine ⟨divFlow_twoRoad_iff_fwd hT m₁ hi, ?_⟩
  obtain ⟨hdA, hdB, hdwA, hdwB⟩ := divFlow_deposit_twoRoad i
  set j := twoRoadSeqOfFlow T m₁ i
  have hj_pred (k : Fin 2) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
      j k t = i (timeEdge (twoRoadAA k) ⟨t - 1, by omega⟩).toDeposit := by
    have h := twoRoadSeqOfFlow_succ T m₁ i k (show t - 1 < T by omega)
    rwa [Nat.sub_add_cancel ht1] at h
  rintro ⟨hjT, hAB, hdepB, hdepA0⟩; ext ⟨⟨k, s⟩, a⟩; rcases a with t | ⟨⟩ <;>
    fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.sub_apply]
  · rw [hdA k t, depositInitInc_inl, depositEndInc_inl, sub_zero]
    by_cases ht0 : t = 0
    · subst ht0; simp [show 0 < T by omega, hAB k ⟨0, hT⟩,
        hj_pred k le_rfl hT, diffBack_apply, show j k 0 = twoRoadMass m₁ k from rfl]
    · have ht_pos : 1 ≤ t.val := Nat.one_le_iff_ne_zero.2 (Fin.val_ne_of_ne ht0)
      rw [ite_eq_right ht0, dite_eq_left ht_pos, hdepA0 k ⟨t.val - 1, by have := t.isLt; omega⟩]
      by_cases ht_lt : t.val < T
      · have hc := hj_pred k (t := t.val + 1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at hc
        rw [dite_eq_left ht_lt, hAB k ⟨t.val, ht_lt⟩, ← hc, ← hj_pred k ht_pos (by omega),
          diffBack_apply, Nat.add_sub_cancel]; ring
      · have ht_eq : t.val = T := by have := t.isLt; omega
        have hp : j k T = i (timeEdge (twoRoadAA k) ⟨t.val - 1, by omega⟩).toDeposit := by
          have hfin : (⟨t.val - 1, by omega⟩ : Fin T) = ⟨T - 1, by omega⟩ :=
            Fin.ext (by simp [ht_eq])
          rw [hfin, ← hj_pred k hT le_rfl]
        rw [dite_eq_right ht_lt, ← hp, hjT k]; ring
  · rw [hdB k t, depositInitInc_inl, depositEndInc_inl, sub_zero]
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [twoRoadMu_apply]
    · have ht_pos : 1 ≤ t.val := Nat.one_le_iff_ne_zero.2 (Fin.val_ne_of_ne ht0)
      rw [ite_eq_right ht0, dite_eq_left ht_pos, hdepB k ⟨t.val - 1, by have := t.isLt; omega⟩,
        hAB k ⟨t.val - 1, by have := t.isLt; omega⟩, sub_self]
  · rw [hdwA k, depositInitInc_inr, depositEndInc_inr, twoRoadNu_apply]; simp [hdepA0 k]
  · rw [hdwB k, depositInitInc_inr, depositEndInc_inr, twoRoadNu_apply]
    simp only [↓reduceIte, zero_sub, neg_inj, hdepB k]
    have hsum_eq : (∑ t : Fin T, -diffBack (j k) (t.val + 1)) = -(j k T - j k 0) := by
      simp_rw [diffBack_succ, Finset.sum_neg_distrib]
      rw [Fin.sum_univ_eq_sum_range (fun t ↦ diffFwd (j k) t) T, sum_diffFwd_eq]
    rw [hsum_eq, hjT k, show j k 0 = twoRoadMass m₁ k from rfl]; ring

/-- Edge vector on `twoRoadDigraph` with components $(j_0, j_1, d_0, d_1)$. -/
def twoRoadEdgeVec (j₀ j₁ d₀ d₁ : ℝ) (e : Edge twoRoadDigraph) : ℝ :=
  if e.dst.2 = 0 then (if e.src.1 = 0 then j₀ else j₁) else (if e.src.1 = 0 then d₀ else d₁)
lemma twoRoadEdgeVec_def (j₀ j₁ d₀ d₁ : ℝ) : twoRoadEdgeVec j₀ j₁ d₀ d₁ = fun e ↦
    if e.dst.2 = 0 then (if e.src.1 = 0 then j₀ else j₁)
    else (if e.src.1 = 0 then d₀ else d₁) := rfl
@[simp, grind =] lemma twoRoadEdgeVec_AA_zero (j₀ j₁ d₀ d₁ : ℝ) :
    twoRoadEdgeVec j₀ j₁ d₀ d₁ (twoRoadAA 0) = j₀ := rfl
@[simp, grind =] lemma twoRoadEdgeVec_AA_one (j₀ j₁ d₀ d₁ : ℝ) :
    twoRoadEdgeVec j₀ j₁ d₀ d₁ (twoRoadAA 1) = j₁ := rfl
@[simp, grind =] lemma twoRoadEdgeVec_AB_zero (j₀ j₁ d₀ d₁ : ℝ) :
    twoRoadEdgeVec j₀ j₁ d₀ d₁ (twoRoadAB 0) = d₀ := rfl
@[simp, grind =] lemma twoRoadEdgeVec_AB_one (j₀ j₁ d₀ d₁ : ℝ) :
    twoRoadEdgeVec j₀ j₁ d₀ d₁ (twoRoadAB 1) = d₁ := rfl

/-- Time-step edge state $(j_0(t), j_1(t), -D^- j_0(t), -D^- j_1(t))$ on `twoRoadDigraph`. -/
def twoRoadStateVec (j : Fin 2 → ℕ → ℝ) (t : ℕ) : Edge twoRoadDigraph → ℝ :=
  twoRoadEdgeVec (j 0 t) (j 1 t) (-diffBack (j 0) t) (-diffBack (j 1) t)
lemma twoRoadStateVec_def (j : Fin 2 → ℕ → ℝ) (t : ℕ) : twoRoadStateVec j t =
    twoRoadEdgeVec (j 0 t) (j 1 t) (-diffBack (j 0) t) (-diffBack (j 1) t) := rfl
@[simp, grind =] lemma twoRoadStateVec_apply (j : Fin 2 → ℕ → ℝ) (t : ℕ)
    (e : Edge twoRoadDigraph) :
    twoRoadStateVec j t e =
      twoRoadEdgeVec (j 0 t) (j 1 t) (-diffBack (j 0) t) (-diffBack (j 1) t) e := rfl

@[simp] lemma depositTimeSlice_twoRoadFlowOfSeq (T : ℕ) (j : Fin 2 → ℕ → ℝ) (t : Fin T) :
    depositTimeSlice (twoRoadFlowOfSeq T j) t = twoRoadStateVec j (t.val + 1) := by
  ext e; rcases twoRoad_edge_cases e with rfl | rfl | rfl | rfl <;> simp [twoRoadStateVec]

/-- Reduced two-road objective functional `eq:opt_2roads` (line 2592). -/
def twoRoadFunctional (H : (Edge twoRoadDigraph → ℝ) → ℝ) (T : ℕ) (j : Fin 2 → ℕ → ℝ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T, H (twoRoadStateVec j t)
lemma twoRoadFunctional_def (H : (Edge twoRoadDigraph → ℝ) → ℝ) (T : ℕ) :
    twoRoadFunctional H T = fun j ↦ ∑ t ∈ Finset.Icc 1 T, H (twoRoadStateVec j t) := rfl
@[simp, grind =] lemma twoRoadFunctional_apply (H : (Edge twoRoadDigraph → ℝ) → ℝ) (T : ℕ)
    (j : Fin 2 → ℕ → ℝ) :
    twoRoadFunctional H T j = ∑ t ∈ Finset.Icc 1 T, H (twoRoadStateVec j t) := rfl

lemma depositTimeSumPotential_twoRoadFlowOfSeq (H : (Edge twoRoadDigraph → ℝ) → ℝ) (T : ℕ)
    (j : Fin 2 → ℕ → ℝ) :
    depositTimeSumPotential T (fun x _ ↦ H x) (twoRoadFlowOfSeq T j) = twoRoadFunctional H T j := by
  rw [depositTimeSumPotential_apply, twoRoadFunctional_apply]
  refine Finset.sum_bij (fun (t : Fin T) _ ↦ t.val + 1)
    (fun t _ ↦ Finset.mem_Icc.2 ⟨by omega, by omega⟩) (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun b hb ↦ ⟨⟨b - 1, by
      have := (Finset.mem_Icc.1 hb).1; have := (Finset.mem_Icc.1 hb).2; omega⟩, Finset.mem_univ _,
      by dsimp; exact Nat.sub_add_cancel (Finset.mem_Icc.1 hb).1⟩)
    (fun t _ ↦ by rw [depositTimeSlice_twoRoadFlowOfSeq])

/-- Admissible sequence set for `eq:opt_2roads` (line 2592). -/
def twoRoadAdmissibleSeq (T : ℕ) (m : Fin 2 → ℝ) : Set (Fin 2 → ℕ → ℝ) :=
  {j | (∀ k : Fin 2, j k 0 = m k) ∧ (∀ k : Fin 2, j k T = 0) ∧
    (∀ k : Fin 2, ∀ t ∈ Finset.Icc 1 T, diffBack (j k) t ≤ 0)}
lemma twoRoadAdmissibleSeq_def (T : ℕ) (m : Fin 2 → ℝ) : twoRoadAdmissibleSeq T m =
    {j | (∀ k : Fin 2, j k 0 = m k) ∧ (∀ k : Fin 2, j k T = 0) ∧
      (∀ k : Fin 2, ∀ t ∈ Finset.Icc 1 T, diffBack (j k) t ≤ 0)} := rfl
@[simp, grind =] lemma mem_twoRoadAdmissibleSeq_iff {T : ℕ} {m : Fin 2 → ℝ} {j : Fin 2 → ℕ → ℝ} :
    j ∈ twoRoadAdmissibleSeq T m ↔ (∀ k : Fin 2, j k 0 = m k) ∧ (∀ k : Fin 2, j k T = 0) ∧
      (∀ k : Fin 2, ∀ t ∈ Finset.Icc 1 T, diffBack (j k) t ≤ 0) := Iff.rfl

/-- Nonnegativity on `{0, ..., T}` and orthant membership of `twoRoadFlowOfSeq T j` (line 2594). -/
theorem twoRoadFlowOfSeq_mem_orthant_of_admissible {T : ℕ} {m : Fin 2 → ℝ} {j : Fin 2 → ℕ → ℝ}
    (hj : j ∈ twoRoadAdmissibleSeq T m) :
    (∀ k : Fin 2, ∀ t ≤ T, 0 ≤ j k t) ∧
      twoRoadFlowOfSeq T j ∈ orthant (Edge (depositDigraph twoRoadDigraph T)) := by
  have hnn : ∀ k : Fin 2, ∀ t ≤ T, 0 ≤ j k t := fun k t ht ↦ nonneg_of_diffBack_nonpos
    (fun s hs1 hsT ↦ hj.2.2 k s (Finset.mem_Icc.2 ⟨hs1, hsT⟩)) (by rw [hj.2.1 k]) ht
  refine ⟨hnn, fun e ↦ ?_⟩
  rcases (depositEdgeEquiv twoRoadDigraph T).symm.surjective e with ⟨e' | ⟨⟨k, s⟩, t⟩, rfl⟩
  · rcases (timeEdgeEquiv twoRoadDigraph T).symm.surjective e' with ⟨⟨e₀, t⟩, rfl⟩
    have hmem : t.val + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.2 ⟨by omega, t.isLt⟩
    have h0 := hj.2.2 0 (t.val + 1) hmem
    have h1 := hj.2.2 1 (t.val + 1) hmem
    rw [diffBack_apply, Nat.add_sub_cancel] at h0 h1
    rcases twoRoad_edge_cases e₀ with rfl | rfl | rfl | rfl <;>
      simp only [Fin.isValue, timeEdgeEquiv_symm_apply, depositEdgeEquiv_symm_inl]
    · rw [twoRoadFlowOfSeq_AA]; exact hnn 0 (t.val + 1) t.isLt
    · rw [twoRoadFlowOfSeq_AA]; exact hnn 1 (t.val + 1) t.isLt
    · rw [twoRoadFlowOfSeq_AB, diffBack_apply, Nat.add_sub_cancel]; linarith
    · rw [twoRoadFlowOfSeq_AB, diffBack_apply, Nat.add_sub_cancel]; linarith
  · fin_cases s <;>
      [simp; simpa [neg_nonneg] using hj.2.2 k (t.val + 1) (Finset.mem_Icc.2 ⟨by omega, t.isLt⟩)]

lemma twoRoadStateVec_mem_orthant_of_admissible {T : ℕ} {m : Fin 2 → ℝ} {j : Fin 2 → ℕ → ℝ}
    (hj : j ∈ twoRoadAdmissibleSeq T m) {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    twoRoadStateVec j t ∈ orthant (Edge twoRoadDigraph) := by
  have hnn := (twoRoadFlowOfSeq_mem_orthant_of_admissible hj).1
  intro e; rcases twoRoad_edge_cases e with rfl | rfl | rfl | rfl
  · exact hnn 0 t (Finset.mem_Icc.1 ht).2
  · exact hnn 1 t (Finset.mem_Icc.1 ht).2
  · simp only [twoRoadStateVec, twoRoadEdgeVec_AB_zero]; linarith [hj.2.2 0 t ht]
  · simp only [twoRoadStateVec, twoRoadEdgeVec_AB_one]; linarith [hj.2.2 1 t ht]

/-- Reconstruct a nonnegative two-road deposit edge flow with prescribed divergence from its
waiting-mass sequence. -/
theorem eq_twoRoadFlowOfSeq_of_divFlow {T : ℕ} (hT : 1 ≤ T) (m₁ : ℝ)
    {i : Edge (depositDigraph twoRoadDigraph T) → ℝ}
    (hi : i ∈ orthant (Edge (depositDigraph twoRoadDigraph T)))
    (hdiv : divFlow i = depositInitInc T (twoRoadMu m₁) - depositEndInc T (twoRoadNu m₁)) :
    twoRoadSeqOfFlow T m₁ i ∈ twoRoadAdmissibleSeq T (twoRoadMass m₁) ∧
      i = twoRoadFlowOfSeq T (twoRoadSeqOfFlow T m₁ i) := by
  obtain ⟨hjT, hAB, hdepB, hdepA0⟩ := (divFlow_twoRoad_iff hT m₁ hi).1 hdiv
  refine ⟨⟨fun _ ↦ rfl, hjT, fun k t ht ↦ ?_⟩, ?_⟩
  · obtain ⟨ht1, htT⟩ := Finset.mem_Icc.1 ht
    have hab := hi (timeEdge (twoRoadAB k) ⟨t - 1, by omega⟩).toDeposit
    rw [hAB k ⟨t - 1, by omega⟩, show (⟨t - 1, by omega⟩ : Fin T).val + 1 = t from
      Nat.sub_add_cancel ht1] at hab; linarith
  · ext e; rcases (depositEdgeEquiv twoRoadDigraph T).symm.surjective e with ⟨e' | ⟨⟨k, s⟩, t⟩, rfl⟩
    · rcases (timeEdgeEquiv twoRoadDigraph T).symm.surjective e' with ⟨⟨e₀, t⟩, rfl⟩
      rcases twoRoad_edge_cases e₀ with rfl | rfl | rfl | rfl <;>
        simp [twoRoadSeqOfFlow_succ T m₁ i _ t.isLt, hAB]
    · fin_cases s <;> simp [hdepA0 k t, hdepB k t]

private lemma twoRoadSeqOfFlow_twoRoadFlowOfSeq {T : ℕ} {m₁ : ℝ} {j : Fin 2 → ℕ → ℝ}
    (hj0 : ∀ k, j k 0 = twoRoadMass m₁ k) (k : Fin 2) {t : ℕ} (ht : t ≤ T) :
    twoRoadSeqOfFlow T m₁ (twoRoadFlowOfSeq T j) k t = j k t := match t with
  | 0 => (hj0 k).symm
  | s + 1 =>
    (twoRoadSeqOfFlow_succ T m₁ _ k (by omega)).trans (twoRoadFlowOfSeq_AA T j k ⟨s, by omega⟩)

private lemma twoRoadFlowOfSeq_divFlow {T : ℕ} (hT : 1 ≤ T) (m₁ : ℝ) {j : Fin 2 → ℕ → ℝ}
    (hj : j ∈ twoRoadAdmissibleSeq T (twoRoadMass m₁)) :
    divFlow (twoRoadFlowOfSeq T j) =
      depositInitInc T (twoRoadMu m₁) - depositEndInc T (twoRoadNu m₁) := by
  rw [divFlow_twoRoad_iff hT m₁ (twoRoadFlowOfSeq_mem_orthant_of_admissible hj).2]
  have hs : ∀ k {t}, t ≤ T → twoRoadSeqOfFlow T m₁ (twoRoadFlowOfSeq T j) k t = j k t :=
    fun k {_} ht ↦ twoRoadSeqOfFlow_twoRoadFlowOfSeq hj.1 k ht
  refine ⟨fun k ↦ (hs k le_rfl).trans (hj.2.1 k), fun k t ↦ ?_, fun k t ↦ ?_,
    fun k t ↦ twoRoadFlowOfSeq_deposit_A T j k t⟩ <;>
    simp [diffBack_apply, hs k (by omega : t.val + 1 ≤ T), hs k (by omega : t.val ≤ T)]

private lemma twoRoadFunctional_eq_of_eq_on {H : (Edge twoRoadDigraph → ℝ) → ℝ} {T : ℕ}
    {j₁ j₂ : Fin 2 → ℕ → ℝ} (heq : ∀ k, ∀ t ≤ T, j₁ k t = j₂ k t) :
    twoRoadFunctional H T j₁ = twoRoadFunctional H T j₂ :=
  Finset.sum_congr rfl fun t ht ↦ congrArg H <| by
    have htT := (Finset.mem_Icc.1 ht).2
    simp only [twoRoadStateVec, diffBack_apply, heq 0 t htT, heq 1 t htT,
      heq 0 (t - 1) (by omega), heq 1 (t - 1) (by omega)]

/-- Equivalence between the deposit Beckmann problem on `depositDigraph twoRoadDigraph T` and the
sequence optimization problem `eq:opt_2roads` (lines 2589–2595). -/
theorem twoRoad_beckmann_iff_seq_opt {T : ℕ} (hT : 1 ≤ T) (m₁ : ℝ)
    (H : (Edge twoRoadDigraph → ℝ) → ℝ) :
    (∀ i : Edge (depositDigraph twoRoadDigraph T) → ℝ,
      i ∈ BeckmannMinimizers (depositDigraph twoRoadDigraph T)
        {depositInitInc T (twoRoadMu m₁) - depositEndInc T (twoRoadNu m₁)}
        (depositTimeSumPotential T (fun x _ ↦ H x)) ↔
      twoRoadSeqOfFlow T m₁ i ∈ twoRoadAdmissibleSeq T (twoRoadMass m₁) ∧
        i = twoRoadFlowOfSeq T (twoRoadSeqOfFlow T m₁ i) ∧
        IsMinOn (twoRoadFunctional H T) (twoRoadAdmissibleSeq T (twoRoadMass m₁))
          (twoRoadSeqOfFlow T m₁ i)) ∧
    (∀ j : Fin 2 → ℕ → ℝ,
      j ∈ twoRoadAdmissibleSeq T (twoRoadMass m₁) ∧
        IsMinOn (twoRoadFunctional H T) (twoRoadAdmissibleSeq T (twoRoadMass m₁)) j ↔
      (∀ k : Fin 2, j k 0 = twoRoadMass m₁ k) ∧ (∀ k : Fin 2, j k T = 0) ∧
        twoRoadFlowOfSeq T j ∈ BeckmannMinimizers (depositDigraph twoRoadDigraph T)
          {depositInitInc T (twoRoadMu m₁) - depositEndInc T (twoRoadNu m₁)}
          (depositTimeSumPotential T (fun x _ ↦ H x))) := by
  have hpart1 : ∀ i, i ∈ BeckmannMinimizers (depositDigraph twoRoadDigraph T)
        {depositInitInc T (twoRoadMu m₁) - depositEndInc T (twoRoadNu m₁)}
        (depositTimeSumPotential T (fun x _ ↦ H x)) ↔
      twoRoadSeqOfFlow T m₁ i ∈ twoRoadAdmissibleSeq T (twoRoadMass m₁) ∧
        i = twoRoadFlowOfSeq T (twoRoadSeqOfFlow T m₁ i) ∧
        IsMinOn (twoRoadFunctional H T) (twoRoadAdmissibleSeq T (twoRoadMass m₁))
          (twoRoadSeqOfFlow T m₁ i) := fun i ↦ by
    rw [mem_beckmannMinimizers_iff, Set.mem_singleton_iff]; constructor
    · rintro ⟨hi_o, hi_d, hi_m⟩
      obtain ⟨hj_a, hi_eq⟩ := eq_twoRoadFlowOfSeq_of_divFlow hT m₁ hi_o hi_d
      refine ⟨hj_a, hi_eq, isMinOn_iff.2 fun j' hj' ↦ ?_⟩
      have hle := isMinOn_iff.1 hi_m _ ⟨(twoRoadFlowOfSeq_mem_orthant_of_admissible hj').2,
        Set.mem_singleton_iff.2 (twoRoadFlowOfSeq_divFlow hT m₁ hj')⟩
      rwa [hi_eq, depositTimeSumPotential_twoRoadFlowOfSeq,
        depositTimeSumPotential_twoRoadFlowOfSeq] at hle
    · rintro ⟨hj_a, hi_eq, hj_m⟩
      refine ⟨hi_eq ▸ (twoRoadFlowOfSeq_mem_orthant_of_admissible hj_a).2,
        hi_eq ▸ twoRoadFlowOfSeq_divFlow hT m₁ hj_a, isMinOn_iff.2 fun i' ⟨hi'_o, hi'_d⟩ ↦ ?_⟩
      obtain ⟨hj'_a, hi'_eq⟩ := eq_twoRoadFlowOfSeq_of_divFlow hT m₁ hi'_o
        (Set.mem_singleton_iff.1 hi'_d)
      have hle := isMinOn_iff.1 hj_m _ hj'_a
      rwa [hi_eq, hi'_eq, depositTimeSumPotential_twoRoadFlowOfSeq,
        depositTimeSumPotential_twoRoadFlowOfSeq]
  refine ⟨hpart1, fun j ↦ ?_⟩; rw [hpart1 (twoRoadFlowOfSeq T j)]
  have hflow_eq {j' : Fin 2 → ℕ → ℝ} (hj0 : ∀ k, j' k 0 = twoRoadMass m₁ k) :
      twoRoadFlowOfSeq T (twoRoadSeqOfFlow T m₁ (twoRoadFlowOfSeq T j')) =
        twoRoadFlowOfSeq T j' := by
    have hs (k : Fin 2) {t : ℕ} (ht : t ≤ T) := twoRoadSeqOfFlow_twoRoadFlowOfSeq (T := T) hj0 k ht
    ext e; rcases (depositEdgeEquiv twoRoadDigraph T).symm.surjective e with ⟨e' | ⟨⟨k, s⟩, t⟩, rfl⟩
    · rcases (timeEdgeEquiv twoRoadDigraph T).symm.surjective e' with ⟨⟨e₀, t⟩, rfl⟩
      rcases twoRoad_edge_cases e₀ with rfl | rfl | rfl | rfl <;>
        simp [diffBack_apply, hs _ (by omega : t.val + 1 ≤ T), hs _ (by omega : t.val ≤ T)]
    · fin_cases s <;>
        simp [diffBack_apply, hs k (by omega : t.val + 1 ≤ T), hs k (by omega : t.val ≤ T)]
  have hadm_iff {j' : Fin 2 → ℕ → ℝ} (hj0 : ∀ k, j' k 0 = twoRoadMass m₁ k)
      (hjT : ∀ k, j' k T = 0) :
      twoRoadSeqOfFlow T m₁ (twoRoadFlowOfSeq T j') ∈ twoRoadAdmissibleSeq T (twoRoadMass m₁) ↔
        j' ∈ twoRoadAdmissibleSeq T (twoRoadMass m₁) := by
    have hs (k : Fin 2) {t : ℕ} (ht : t ≤ T) := twoRoadSeqOfFlow_twoRoadFlowOfSeq (T := T) hj0 k ht
    simp only [mem_twoRoadAdmissibleSeq_iff]
    refine ⟨fun ⟨_, _, hdb⟩ ↦ ⟨hj0, hjT, fun k t ht ↦ ?_⟩, fun ⟨_, _, hdb⟩ ↦
      ⟨fun _ ↦ rfl, fun k ↦ (hs k le_rfl).trans (hjT k), fun k t ht ↦ ?_⟩⟩ <;>
      have htT := (Finset.mem_Icc.1 ht).2
    · have hd := hdb k t ht; rwa [diffBack_apply, hs k htT, hs k (by omega), ← diffBack_apply] at hd
    · rw [diffBack_apply, hs k htT, hs k (by omega), ← diffBack_apply]; exact hdb k t ht
  constructor
  · rintro ⟨hj_a, hj_m⟩
    have hs (k : Fin 2) {t : ℕ} (ht : t ≤ T) :=
      twoRoadSeqOfFlow_twoRoadFlowOfSeq (T := T) hj_a.1 k ht
    exact ⟨hj_a.1, hj_a.2.1, (hadm_iff hj_a.1 hj_a.2.1).2 hj_a, (hflow_eq hj_a.1).symm,
      fun j' hj' ↦ (twoRoadFunctional_eq_of_eq_on hs) ▸ hj_m hj'⟩
  · rintro ⟨hj0, hjT, hj_sa, _, hj_sm⟩
    have hs (k : Fin 2) {t : ℕ} (ht : t ≤ T) := twoRoadSeqOfFlow_twoRoadFlowOfSeq (T := T) hj0 k ht
    exact ⟨(hadm_iff hj0 hjT).1 hj_sa, fun j' hj' ↦ (twoRoadFunctional_eq_of_eq_on hs) ▸ hj_sm hj'⟩

/-! ### 2. Variational Equations with Half-Integer Multipliers (`eq:eq_2roads`) -/

/-- Step Lagrangian $L(j_1, j_2, \dot{j}_1, \dot{j}_2) := H(j_1, j_2, -\dot{j}_1, -\dot{j}_2)$
(line 2598). -/
def twoRoadL (H : (Edge twoRoadDigraph → ℝ) → ℝ) (j₀ j₁ dj₀ dj₁ : ℝ) : ℝ :=
  H (twoRoadEdgeVec j₀ j₁ (-dj₀) (-dj₁))
lemma twoRoadL_def (H : (Edge twoRoadDigraph → ℝ) → ℝ) :
    twoRoadL H = fun j₀ j₁ dj₀ dj₁ ↦ H (twoRoadEdgeVec j₀ j₁ (-dj₀) (-dj₁)) := rfl
@[simp, grind =] lemma twoRoadL_apply (H : (Edge twoRoadDigraph → ℝ) → ℝ) (j₀ j₁ dj₀ dj₁ : ℝ) :
    twoRoadL H j₀ j₁ dj₀ dj₁ = H (twoRoadEdgeVec j₀ j₁ (-dj₀) (-dj₁)) := rfl

/-- Partial derivative $\partial_{j_k} L(j_1(t), j_2(t), D^- j_1(t), D^- j_2(t)) =
\partial_{i_{a_k a_k}} H$ evaluated along `twoRoadStateVec j t`. -/
noncomputable def twoRoadDlj (H : (Edge twoRoadDigraph → ℝ) → ℝ) (j : Fin 2 → ℕ → ℝ)
    (k : Fin 2) (t : ℕ) : ℝ := gradWithin H (twoRoadStateVec j t) (twoRoadAA k)
lemma twoRoadDlj_def (H : (Edge twoRoadDigraph → ℝ) → ℝ) (j : Fin 2 → ℕ → ℝ) (k : Fin 2) :
    twoRoadDlj H j k = fun t ↦ gradWithin H (twoRoadStateVec j t) (twoRoadAA k) := rfl
@[simp, grind =] lemma twoRoadDlj_apply (H : (Edge twoRoadDigraph → ℝ) → ℝ) (j : Fin 2 → ℕ → ℝ)
    (k : Fin 2) (t : ℕ) :
    twoRoadDlj H j k t = gradWithin H (twoRoadStateVec j t) (twoRoadAA k) := rfl

/-- Velocity partial derivative $\partial_{\dot{j}_k} L(j_1(t), j_2(t), D^- j_1(t), D^- j_2(t)) =
-\partial_{i_{a_k b_k}} H$ evaluated along `twoRoadStateVec j t`. -/
noncomputable def twoRoadDldj (H : (Edge twoRoadDigraph → ℝ) → ℝ) (j : Fin 2 → ℕ → ℝ)
    (k : Fin 2) (t : ℕ) : ℝ := -gradWithin H (twoRoadStateVec j t) (twoRoadAB k)
lemma twoRoadDldj_def (H : (Edge twoRoadDigraph → ℝ) → ℝ) (j : Fin 2 → ℕ → ℝ) (k : Fin 2) :
    twoRoadDldj H j k = fun t ↦ -gradWithin H (twoRoadStateVec j t) (twoRoadAB k) := rfl
@[simp, grind =] lemma twoRoadDldj_apply (H : (Edge twoRoadDigraph → ℝ) → ℝ) (j : Fin 2 → ℕ → ℝ)
    (k : Fin 2) (t : ℕ) :
    twoRoadDldj H j k t = -gradWithin H (twoRoadStateVec j t) (twoRoadAB k) := rfl

/-- Half-integer multiplier gradient $D\alpha_k(t) = \alpha_k(t + 1/2) - \alpha_k(t - 1/2)$
(line 2602), where `α k s` represents $\alpha_k(s + 1/2)$ for $s \in \mathrm{Fin}\,T$ and
$t \in \{1, \ldots, T - 1\}$. -/
def twoRoadGradAlpha {T : ℕ} (α : Fin 2 → Fin T → ℝ) (k : Fin 2) (t : ℕ)
    (ht : t ∈ Finset.Icc 1 (T - 1)) : ℝ :=
  α k ⟨t, by have := (Finset.mem_Icc.1 ht).1; have := (Finset.mem_Icc.1 ht).2; omega⟩ -
    α k ⟨t - 1, by have := (Finset.mem_Icc.1 ht).1; have := (Finset.mem_Icc.1 ht).2; omega⟩
@[simp, grind =] lemma twoRoadGradAlpha_apply {T : ℕ} (α : Fin 2 → Fin T → ℝ) (k : Fin 2)
    (t : ℕ) (ht : t ∈ Finset.Icc 1 (T - 1)) : twoRoadGradAlpha α k t ht =
    α k ⟨t, by have := (Finset.mem_Icc.1 ht).1; have := (Finset.mem_Icc.1 ht).2; omega⟩ -
      α k ⟨t - 1, by have := (Finset.mem_Icc.1 ht).1; have := (Finset.mem_Icc.1 ht).2; omega⟩ :=
  rfl

/-- Discrete integration by parts for the half-integer multiplier pairing $\alpha_k \cdot D j_k$
(line 2621): $\sum_{s \in \mathrm{Fin}\,T} \alpha_k(s + 1/2) D^+ j_k(s) =
-\sum_{t=1}^{T-1} D\alpha_k(t)\,j_k(t) + \alpha_k(T - 1/2)\,j_k(T) - \alpha_k(1/2)\,j_k(0)$. -/
theorem twoRoad_lagrangian_ibp {T : ℕ} (hT : 1 ≤ T) (α : Fin 2 → Fin T → ℝ)
    (j : Fin 2 → ℕ → ℝ) (k : Fin 2) :
    (∑ s : Fin T, α k s * diffFwd (j k) s.val) =
      -(∑ t ∈ (Finset.Icc 1 (T - 1)).attach, twoRoadGradAlpha α k t.1 t.2 * j k t.1) +
        α k ⟨T - 1, by omega⟩ * j k T - α k ⟨0, hT⟩ * j k 0 := by
  let a : ℕ → ℝ := fun s ↦ if hs : s < T then α k ⟨s, hs⟩ else 0
  have hL : (∑ s : Fin T, α k s * diffFwd (j k) s.val) =
      ∑ s ∈ Finset.range T, a s * diffFwd (j k) s := by
    rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun s _ ↦ by simp [a, s.isLt]
  rw [hL, sum_mul_diffFwd_eq a (j k) hT]
  have hsum : (∑ t ∈ Finset.Icc 1 (T - 1), diffBack a t * j k t) =
      ∑ t ∈ (Finset.Icc 1 (T - 1)).attach, twoRoadGradAlpha α k t.1 t.2 * j k t.1 := by
    rw [← Finset.sum_attach (Finset.Icc 1 (T - 1))]
    refine Finset.sum_congr rfl fun ⟨t, ht⟩ _ ↦ ?_
    have ht2 := (Finset.mem_Icc.1 ht).2
    simp only [diffBack_apply, a, dite_eq_left (show t < T by omega),
      dite_eq_left (show t - 1 < T by omega), twoRoadGradAlpha_apply]
  rw [show a (T - 1) = α k ⟨T - 1, by omega⟩ by simp [a, show T - 1 < T by omega],
    show a 0 = α k ⟨0, hT⟩ by simp [a, Nat.lt_of_lt_of_le zero_lt_one hT], hsum]; ring

/-- Interior extension of $(j_1(t), j_2(t))_{t=1}^{T-1}$ with boundary values
$j_k(0) = m_k$ and $j_k(T) = 0$. -/
def twoRoadIntExtend {T : ℕ} (m : Fin 2 → ℝ)
    (x : Fin 2 × {t : ℕ // t ∈ Finset.Icc 1 (T - 1)} → ℝ) (k : Fin 2) (t : ℕ) : ℝ :=
  if t = 0 then m k else if ht : t ∈ Finset.Icc 1 (T - 1) then x (k, ⟨t, ht⟩) else 0
lemma twoRoadIntExtend_zero {T : ℕ} (m : Fin 2 → ℝ)
    (x : Fin 2 × {t : ℕ // t ∈ Finset.Icc 1 (T - 1)} → ℝ) (k : Fin 2) :
    twoRoadIntExtend m x k 0 = m k := by simp [twoRoadIntExtend]
lemma twoRoadIntExtend_top {T : ℕ} (hT : 1 ≤ T) (m : Fin 2 → ℝ)
    (x : Fin 2 × {t : ℕ // t ∈ Finset.Icc 1 (T - 1)} → ℝ) (k : Fin 2) :
    twoRoadIntExtend m x k T = 0 := by
  simp [twoRoadIntExtend, show T ≠ 0 by omega, show T ∉ Finset.Icc 1 (T - 1) by simp; omega]
lemma twoRoadIntExtend_interior {T : ℕ} (m : Fin 2 → ℝ)
    (x : Fin 2 × {t : ℕ // t ∈ Finset.Icc 1 (T - 1)} → ℝ) (k : Fin 2)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 (T - 1)) : twoRoadIntExtend m x k t = x (k, ⟨t, ht⟩) := by
  simp [twoRoadIntExtend, show t ≠ 0 by have := (Finset.mem_Icc.1 ht).1; omega, ht]
lemma twoRoadIntExtend_of_gt {T : ℕ} (m : Fin 2 → ℝ)
    (x : Fin 2 × {t : ℕ // t ∈ Finset.Icc 1 (T - 1)} → ℝ) (k : Fin 2)
    {t : ℕ} (ht : T < t) : twoRoadIntExtend m x k t = 0 := by
  simp [twoRoadIntExtend, show t ≠ 0 by omega,
    show t ∉ Finset.Icc 1 (T - 1) by simp; omega]
private lemma twoRoadIntExtend_eq_on_le {T : ℕ} (hT : 1 ≤ T) {m : Fin 2 → ℝ}
    {j : Fin 2 → ℕ → ℝ} (hj0 : ∀ k, j k 0 = m k) (hjT : ∀ k, j k T = 0)
    (k : Fin 2) {t : ℕ} (ht : t ≤ T) :
    twoRoadIntExtend (T := T) m
      (fun p : Fin 2 × {s : ℕ // s ∈ Finset.Icc 1 (T - 1)} ↦ j p.1 p.2.1) k t = j k t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · rw [twoRoadIntExtend_zero, hj0 k]
  · rcases eq_or_lt_of_le ht with htT | ht_lt
    · rw [htT, twoRoadIntExtend_top hT, hjT k]
    · exact twoRoadIntExtend_interior m _ k (Finset.mem_Icc.2 ⟨ht_pos, by omega⟩)

private noncomputable def twoRoadStateCLM (T : ℕ) (t : ℕ) :
    (Fin 2 × {s : ℕ // s ∈ Finset.Icc 1 (T - 1)} → ℝ) →L[ℝ] (Edge twoRoadDigraph → ℝ) :=
  let evalAt (k : Fin 2) (s : ℕ) : (Fin 2 × {r : ℕ // r ∈ Finset.Icc 1 (T - 1)} → ℝ) →L[ℝ] ℝ :=
    if hs : s ∈ Finset.Icc 1 (T - 1) then ContinuousLinearMap.proj (k, ⟨s, hs⟩) else 0
  ContinuousLinearMap.pi fun e ↦
    if e.dst.2 = 0 then (if e.src.1 = 0 then evalAt 0 t else evalAt 1 t)
    else (if e.src.1 = 0 then evalAt 0 (t - 1) - evalAt 0 t else evalAt 1 (t - 1) - evalAt 1 t)

private noncomputable def twoRoadStateConst (m : Fin 2 → ℝ) (t : ℕ) : Edge twoRoadDigraph → ℝ :=
  let bAt (k : Fin 2) (s : ℕ) : ℝ := if s = 0 then m k else 0
  twoRoadEdgeVec (bAt 0 t) (bAt 1 t) (bAt 0 (t - 1) - bAt 0 t) (bAt 1 (t - 1) - bAt 1 t)

private lemma twoRoadStateVec_intExtend_eq {T : ℕ} (m : Fin 2 → ℝ)
    (x : Fin 2 × {s : ℕ // s ∈ Finset.Icc 1 (T - 1)} → ℝ) (t : ℕ) :
    twoRoadStateVec (twoRoadIntExtend m x) t = twoRoadStateCLM T t x + twoRoadStateConst m t := by
  have hval (k : Fin 2) (s : ℕ) : twoRoadIntExtend m x k s =
      (if hs : s ∈ Finset.Icc 1 (T - 1) then x (k, ⟨s, hs⟩) else 0) +
        (if s = 0 then m k else 0) := by
    by_cases hs0 : s = 0 <;> by_cases hs : s ∈ Finset.Icc 1 (T - 1) <;>
      simp [twoRoadIntExtend, hs0, hs]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  ext e; rcases twoRoad_edge_cases e with rfl | rfl | rfl | rfl <;>
    simp [twoRoadStateVec, twoRoadStateCLM, twoRoadStateConst, h10, diffBack_apply, hval] <;>
    split_ifs <;> simp <;> ring

private lemma twoRoadIntExtend_add_smul {T : ℕ} (m : Fin 2 → ℝ)
    (x y : Fin 2 × {t : ℕ // t ∈ Finset.Icc 1 (T - 1)} → ℝ) {a b : ℝ} (hab : a + b = 1)
    (k : Fin 2) (s : ℕ) :
    twoRoadIntExtend m (a • x + b • y) k s =
      a * twoRoadIntExtend m x k s + b * twoRoadIntExtend m y k s := by
  by_cases hs0 : s = 0
  · subst hs0; simp only [twoRoadIntExtend_zero]; rw [← add_mul, hab, one_mul]
  · by_cases hs : s ∈ Finset.Icc 1 (T - 1) <;> simp [twoRoadIntExtend, hs0, hs]

private lemma twoRoadIntExtend_mem_admissible {T : ℕ} (hT : 1 ≤ T) {m : Fin 2 → ℝ}
    {j : Fin 2 → ℕ → ℝ} (hj : j ∈ twoRoadAdmissibleSeq T m) :
    twoRoadIntExtend m (fun p : Fin 2 × {t : ℕ // t ∈ Finset.Icc 1 (T - 1)} ↦ j p.1 p.2.1) ∈
      twoRoadAdmissibleSeq T m := by
  refine ⟨twoRoadIntExtend_zero m _, twoRoadIntExtend_top hT m _, fun k s hs ↦ ?_⟩
  rw [diffBack_apply, twoRoadIntExtend_eq_on_le hT hj.1 hj.2.1 k (Finset.mem_Icc.1 hs).2,
    twoRoadIntExtend_eq_on_le hT hj.1 hj.2.1 k (by have := (Finset.mem_Icc.1 hs).2; omega)]
  exact hj.2.2 k s hs

private lemma twoRoadStateVec_intExtend_mem_of_mem {T : ℕ} (hT : 1 ≤ T) {m : Fin 2 → ℝ}
    {j : Fin 2 → ℕ → ℝ} (hj : j ∈ twoRoadAdmissibleSeq T m) {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    twoRoadStateVec (twoRoadIntExtend m
      (fun p : Fin 2 × {s : ℕ // s ∈ Finset.Icc 1 (T - 1)} ↦ j p.1 p.2.1)) t =
      twoRoadStateVec j t := by
  have htT := (Finset.mem_Icc.1 ht).2
  dsimp only [twoRoadStateVec, diffBack_apply]
  rw [twoRoadIntExtend_eq_on_le hT hj.1 hj.2.1 0 htT,
    twoRoadIntExtend_eq_on_le hT hj.1 hj.2.1 1 htT,
    twoRoadIntExtend_eq_on_le hT hj.1 hj.2.1 0 (by omega : t - 1 ≤ T),
    twoRoadIntExtend_eq_on_le hT hj.1 hj.2.1 1 (by omega : t - 1 ≤ T)]

private lemma twoRoad_step_diff_sum {T : ℕ} (hT : 1 ≤ T)
    (H : (Edge twoRoadDigraph → ℝ) → ℝ) (j : Fin 2 → ℕ → ℝ)
    (vExt : Fin 2 → ℕ → ℝ) (hv0 : ∀ k, vExt k 0 = 0) (hvT : ∀ k, vExt k T = 0) :
    (∑ t ∈ Finset.Icc 1 T, ∑ k : Fin 2,
      (twoRoadDlj H j k t * vExt k t + twoRoadDldj H j k t * diffBack (vExt k) t)) =
      ∑ p : Fin 2 × {s : ℕ // s ∈ Finset.Icc 1 (T - 1)},
        (-diffFwd (twoRoadDldj H j p.1) p.2.1 + twoRoadDlj H j p.1 p.2.1) * vExt p.1 p.2.1 := by
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : (∑ t ∈ Finset.Icc 1 T, twoRoadDlj H j k t * vExt k t) =
      ∑ t ∈ Finset.Icc 1 (T - 1), twoRoadDlj H j k t * vExt k t := by
    conv_lhs => rw [← Nat.sub_add_cancel hT, Finset.sum_Icc_succ_top (by omega : 1 ≤ T - 1 + 1)]
    rw [Nat.sub_add_cancel hT, hvT k, mul_zero, add_zero]
  rw [Finset.sum_add_distrib, sum_mul_diffBack_eq (twoRoadDldj H j k) (vExt k) hT,
    hv0 k, hvT k, h1]
  simp only [mul_zero, sub_zero, zero_sub, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_attach (Finset.Icc 1 (T - 1))]
  exact Finset.sum_congr rfl fun ⟨s, _⟩ _ ↦ by ring

private lemma twoRoadFunctional_directional_deriv {T : ℕ} (hT : 1 ≤ T) {m : Fin 2 → ℝ}
    {H : (Edge twoRoadDigraph → ℝ) → ℝ} (hH : ContDiffOn ℝ 1 H (orthant (Edge twoRoadDigraph)))
    {j : Fin 2 → ℕ → ℝ} (hj : j ∈ twoRoadAdmissibleSeq T m)
    (d : Fin 2 × {s : ℕ // s ∈ Finset.Icc 1 (T - 1)} → ℝ)
    (hd_adm : ∃ r : ℝ, 0 < r ∧ twoRoadIntExtend m ((fun p ↦ j p.1 p.2.1) + r • d) ∈
      twoRoadAdmissibleSeq T m) :
    ∃ φ : StrongDual ℝ (Fin 2 × {s : ℕ // s ∈ Finset.Icc 1 (T - 1)} → ℝ),
      (∀ v, φ v = ∑ p : Fin 2 × {s : ℕ // s ∈ Finset.Icc 1 (T - 1)},
        (-diffFwd (twoRoadDldj H j p.1) p.2.1 + twoRoadDlj H j p.1 p.2.1) * v p) ∧
      (IsMinOn (twoRoadFunctional H T) (twoRoadAdmissibleSeq T m) j → 0 ≤ φ d) := by
  let IntIdx := Fin 2 × {s : ℕ // s ∈ Finset.Icc 1 (T - 1)}
  let x₀ : IntIdx → ℝ := fun p ↦ j p.1 p.2.1
  let φ_t (t : ℕ) : StrongDual ℝ (IntIdx → ℝ) :=
    (fderivWithin ℝ H (orthant (Edge twoRoadDigraph)) (twoRoadStateVec j t)).comp
      (twoRoadStateCLM T t)
  let φ : StrongDual ℝ (IntIdx → ℝ) := ∑ t ∈ Finset.Icc 1 T, φ_t t
  have hφ_apply (v : IntIdx → ℝ) : φ v = ∑ p : IntIdx,
      (-diffFwd (twoRoadDldj H j p.1) p.2.1 + twoRoadDlj H j p.1 p.2.1) * v p := by
    let vExt (k : Fin 2) (s : ℕ) : ℝ :=
      if hs : s ∈ Finset.Icc 1 (T - 1) then v (k, ⟨s, hs⟩) else 0
    have hclm_v (t : ℕ) (e : Edge twoRoadDigraph) : twoRoadStateCLM T t v e =
        twoRoadEdgeVec (vExt 0 t) (vExt 1 t) (-diffBack (vExt 0) t) (-diffBack (vExt 1) t) e := by
      rcases twoRoad_edge_cases e with rfl | rfl | rfl | rfl <;>
        simp [twoRoadStateCLM, (by decide : (1 : Fin 2) ≠ 0), diffBack_apply, vExt] <;>
        split_ifs <;> simp
    have hstep (t : ℕ) (_ : t ∈ Finset.Icc 1 T) : φ_t t v = ∑ k : Fin 2,
        (twoRoadDlj H j k t * vExt k t + twoRoadDldj H j k t * diffBack (vExt k) t) := by
      simp only [φ_t, ContinuousLinearMap.comp_apply, fderivWithin_orthant_apply, sum_edge_twoRoad,
        Fin.sum_univ_two, twoRoadDlj_apply, twoRoadDldj_apply, gradWithin_apply, hclm_v t,
        twoRoadEdgeVec_AA_zero, twoRoadEdgeVec_AA_one, twoRoadEdgeVec_AB_zero,
        twoRoadEdgeVec_AB_one]; ring
    rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_congr rfl hstep,
      twoRoad_step_diff_sum hT H j vExt (fun _ ↦ by simp [vExt])
        (fun _ ↦ dite_eq_right fun h ↦ by have := (Finset.mem_Icc.1 h).2; omega)]
    exact Finset.sum_congr rfl fun p _ ↦ by dsimp only [vExt]; rw [dite_eq_left p.2.2]
  refine ⟨φ, hφ_apply, fun hj_min ↦ ?_⟩
  obtain ⟨r, hr_pos, hrd_adm⟩ := hd_adm
  let C : Set (IntIdx → ℝ) := {x | twoRoadIntExtend m x ∈ twoRoadAdmissibleSeq T m}
  have hC_conv : Convex ℝ C := fun x hx y hy a b ha hb hab ↦
    ⟨twoRoadIntExtend_zero m _, twoRoadIntExtend_top hT m _, fun k s hs ↦ by
      have hdb : diffBack (twoRoadIntExtend m (a • x + b • y) k) s =
          a * diffBack (twoRoadIntExtend m x k) s + b * diffBack (twoRoadIntExtend m y k) s := by
        simp only [diffBack_apply, twoRoadIntExtend_add_smul m x y hab]; ring
      rw [hdb]; exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx.2.2 k s hs))
        (mul_nonpos_of_nonneg_of_nonpos hb (hy.2.2 k s hs))⟩
  let F : (IntIdx → ℝ) → ℝ := fun x ↦ twoRoadFunctional H T (twoRoadIntExtend m x)
  have hFD : HasFDerivWithinAt F φ C x₀ := by
    have hFeq : F = fun x ↦ ∑ t ∈ Finset.Icc 1 T,
        H (twoRoadStateCLM T t x + twoRoadStateConst m t) :=
      funext fun x ↦ Finset.sum_congr rfl fun t _ ↦ congrArg H (twoRoadStateVec_intExtend_eq m x t)
    rw [hFeq]; refine HasFDerivWithinAt.fun_sum fun t ht ↦ ?_
    have hst0 : twoRoadStateCLM T t x₀ + twoRoadStateConst m t = twoRoadStateVec j t := by
      rw [← twoRoadStateVec_intExtend_eq m x₀ t, twoRoadStateVec_intExtend_mem_of_mem hT hj ht]
    have hd_at : HasFDerivWithinAt H
        (fderivWithin ℝ H (orthant (Edge twoRoadDigraph)) (twoRoadStateVec j t))
        (orthant (Edge twoRoadDigraph)) (twoRoadStateCLM T t x₀ + twoRoadStateConst m t) := by
      rw [hst0]
      exact (hH.differentiableOn one_ne_zero _
        (twoRoadStateVec_mem_orthant_of_admissible hj ht)).hasFDerivWithinAt
    exact hd_at.comp x₀ (((twoRoadStateCLM T t).hasFDerivAt.add_const _).hasFDerivWithinAt)
      fun x hx ↦ (twoRoadStateVec_intExtend_eq m x t) ▸
        twoRoadStateVec_mem_orthant_of_admissible hx ht
  have hF_min : IsMinOn F C x₀ := isMinOn_iff.2 fun x hx ↦ by
    have h0 : F x₀ = twoRoadFunctional H T j :=
      Finset.sum_congr rfl fun t ht ↦ congrArg H (twoRoadStateVec_intExtend_mem_of_mem hT hj ht)
    rw [h0]; exact isMinOn_iff.1 hj_min _ hx
  let γ : ℝ →ᵃ[ℝ] IntIdx → ℝ := AffineMap.lineMap x₀ (x₀ + r • d)
  have hmapsC : MapsTo γ (Set.Icc (0 : ℝ) 1) C :=
    hC_conv.mapsTo_lineMap (twoRoadIntExtend_mem_admissible hT hj) hrd_adm
  have htend : Tendsto (slope (F ∘ γ) 0) (𝓝[Set.Ioc (0 : ℝ) 1] 0) (𝓝 (φ (r • d))) :=
    (hasDerivWithinAt_iff_tendsto_slope.1 (((show HasFDerivWithinAt F φ C (γ 0) by
      simpa [γ] using hFD).comp_hasDerivWithinAt 0 AffineMap.hasDerivWithinAt_lineMap
      hmapsC).congr_deriv (by simp))).mono_left
      (nhdsWithin_mono 0 fun _ hθ ↦ ⟨⟨hθ.1.le, hθ.2⟩, hθ.1.ne'⟩)
  have hnonneg : ∀ᶠ θ in 𝓝[Set.Ioc (0 : ℝ) 1] (0 : ℝ), 0 ≤ slope (F ∘ γ) 0 θ := by
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    rw [slope_def_field, sub_zero, Function.comp_apply, Function.comp_apply,
      AffineMap.lineMap_apply_zero]
    exact div_nonneg (sub_nonneg.2 (hF_min (hmapsC ⟨hθ.1.le, hθ.2⟩))) hθ.1.le
  have hne : (𝓝[Set.Ioc (0 : ℝ) 1] (0 : ℝ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (by simp [closure_Ioc zero_ne_one])
  have hvar : 0 ≤ φ (r • d) := ge_of_tendsto htend hnonneg
  rw [map_smul, smul_eq_mul] at hvar; exact nonneg_of_mul_nonneg_right hvar hr_pos

/-- First-order Karush–Kuhn–Tucker necessity for the two-road variational problem `eq:eq_2roads`
(lines 2609–2624): for $1 \le T$ and any $C^1$ stationary potential $H$ on
`orthant (Edge twoRoadDigraph)`, every minimizer $j \in \text{`twoRoadAdmissibleSeq`}\;T\;m$ of
`twoRoadFunctional H T` admits half-integer multipliers $\alpha : \mathrm{Fin}\,2 \to
\mathrm{Fin}\,T \to \mathbb{R}$ solving `eq:eq_2roads`. -/
theorem twoRoad_kkt_necessity {T : ℕ} (hT : 1 ≤ T) (m : Fin 2 → ℝ)
    {H : (Edge twoRoadDigraph → ℝ) → ℝ} (hH : ContDiffOn ℝ 1 H (orthant (Edge twoRoadDigraph)))
    {j : Fin 2 → ℕ → ℝ} (hj_adm : j ∈ twoRoadAdmissibleSeq T m)
    (hj_min : IsMinOn (twoRoadFunctional H T) (twoRoadAdmissibleSeq T m) j) :
    ∃ α : Fin 2 → Fin T → ℝ,
      (∀ k : Fin 2, ∀ (t : ℕ) (ht : t ∈ Finset.Icc 1 (T - 1)),
        -diffFwd (twoRoadDldj H j k) t + twoRoadDlj H j k t = twoRoadGradAlpha α k t ht) ∧
      (∀ k : Fin 2, ∀ s : Fin T, min (-diffFwd (j k) s.val) (α k s) = 0) := by
  classical
  let IntIdx := Fin 2 × {t : ℕ // t ∈ Finset.Icc 1 (T - 1)}
  let ActIdx := {q : Fin 2 × Fin T // diffFwd (j q.1) q.2.val = 0}
  let stepCLM (q : Fin 2 × Fin T) : StrongDual ℝ (IntIdx → ℝ) :=
    (if hs0 : q.2.val ∈ Finset.Icc 1 (T - 1) then
      ContinuousLinearMap.proj (q.1, ⟨q.2.val, hs0⟩) else 0) -
    (if hs1 : q.2.val + 1 ∈ Finset.Icc 1 (T - 1) then
      ContinuousLinearMap.proj (q.1, ⟨q.2.val + 1, hs1⟩) else 0)
  let f : ActIdx → StrongDual ℝ (IntIdx → ℝ) := fun q ↦ stepCLM q.1
  let g : StrongDual ℝ (IntIdx → ℝ) := ∑ p : IntIdx,
    (-diffFwd (twoRoadDldj H j p.1) p.2.1 + twoRoadDlj H j p.1 p.2.1) • ContinuousLinearMap.proj p
  have hnonneg : ∀ d : IntIdx → ℝ, (∀ q : ActIdx, 0 ≤ f q d) → 0 ≤ g d := fun d hd ↦ by
    have hpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
    have hall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ q : Fin 2 × Fin T,
        diffBack (twoRoadIntExtend m ((fun p ↦ j p.1 p.2.1) + r • d) q.1)
          (q.2.val + 1) ≤ 0 := eventually_all.2 fun q ↦ by
      have hstep_r (r : ℝ) :
          diffBack (twoRoadIntExtend m ((fun p ↦ j p.1 p.2.1) + r • d) q.1) (q.2.val + 1) =
            diffFwd (j q.1) q.2.val - r * stepCLM q d := by
        have h_at (s : ℕ) (hs : s ≤ T) :
            twoRoadIntExtend m ((fun p ↦ j p.1 p.2.1) + r • d) q.1 s =
              j q.1 s + r * (if hin : s ∈ Finset.Icc 1 (T - 1) then d (q.1, ⟨s, hin⟩) else 0) := by
          rcases Nat.eq_zero_or_pos s with rfl | hs_pos
          · simp [twoRoadIntExtend_zero, hj_adm.1]
          · rcases eq_or_lt_of_le hs with hsT | hs_lt
            · rw [hsT, twoRoadIntExtend_top hT, hj_adm.2.1,
                dite_eq_right (show T ∉ Finset.Icc 1 (T - 1) from by simp; omega), mul_zero,
                add_zero]
            · have hin : s ∈ Finset.Icc 1 (T - 1) := Finset.mem_Icc.2 ⟨hs_pos, by omega⟩
              rw [twoRoadIntExtend_interior _ _ _ hin, dite_eq_left hin, Pi.add_apply,
                Pi.smul_apply, smul_eq_mul]
        rw [diffBack_apply, Nat.add_sub_cancel, h_at (q.2.val + 1) (by omega),
          h_at q.2.val (by omega), diffFwd_apply]
        simp only [stepCLM, FunLike.coe_sub, Pi.sub_apply]; split_ifs <;> simp <;> ring
      by_cases hact : diffFwd (j q.1) q.2.val = 0
      · exact hpos.mono fun r _ ↦ by rw [hstep_r r, hact]; nlinarith [hd ⟨q, hact⟩]
      · have hlt0 : diffFwd (j q.1) q.2.val < 0 := lt_of_le_of_ne (by
          rw [← diffBack_succ]
          exact hj_adm.2.2 q.1 (q.2.val + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)) hact
        have hg0 : ContinuousAt (fun r ↦ diffFwd (j q.1) q.2.val - r * stepCLM q d) 0 := by fun_prop
        exact (Eventually.mono (nhdsWithin_le_nhds (hg0.eventually (Iio_mem_nhds
          (show diffFwd (j q.1) q.2.val - 0 * stepCLM q d < 0 by
            simpa [diffFwd_apply] using hlt0)))))
            fun r hr ↦ by rw [hstep_r r]; exact hr.le
    obtain ⟨r, hr_pos, hr_all⟩ := (hpos.and hall).exists
    obtain ⟨φ, hφ_eq, hφ_min⟩ := twoRoadFunctional_directional_deriv hT hH hj_adm d
      ⟨r, hr_pos, twoRoadIntExtend_zero m _, twoRoadIntExtend_top hT m _, fun k t ht ↦ by
        obtain ⟨ht1, htT⟩ := Finset.mem_Icc.1 ht
        simpa [Nat.sub_add_cancel ht1] using hr_all (k, ⟨t - 1, by omega⟩)⟩
    have hgd : g d = φ d := by
      rw [hφ_eq d]; dsimp only [g]; rw [FunLike.coe_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun p _ ↦ by simp [smul_eq_mul]
    rw [hgd]; exact hφ_min hj_min
  obtain ⟨c, hc_nn, hcsum⟩ := Optimization.exists_nonneg_sum_smul_eq_of_forall_nonneg f g hnonneg
  let α : Fin 2 → Fin T → ℝ := fun k s ↦
    if h : diffFwd (j k) s.val = 0 then c ⟨(k, s), h⟩ else 0
  refine ⟨α, fun k t ht ↦ ?_, fun k s ↦ ?_⟩
  · let p₀ : IntIdx := (k, ⟨t, ht⟩)
    have hp := congrArg (fun ψ : StrongDual ℝ (IntIdx → ℝ) ↦ ψ (basisVec p₀)) hcsum
    have hR : g (basisVec p₀) = -diffFwd (twoRoadDldj H j k) t + twoRoadDlj H j k t := by
      dsimp only [g]; rw [FunLike.coe_sum, Finset.sum_apply]
      simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      rw [Finset.sum_eq_single p₀ (fun _ _ hpne ↦ by rw [basisVec_apply_of_ne hpne, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ p₀) h), basisVec_apply_self, mul_one]
    have hsub : (∑ q : ActIdx, (c q • f q) (basisVec p₀)) =
        ∑ q : Fin 2 × Fin T, α q.1 q.2 * stepCLM q (basisVec p₀) := by
      symm; rw [← (Equiv.sumCompl (fun q : Fin 2 × Fin T ↦ diffFwd (j q.1) q.2.val = 0)).sum_comp,
        Fintype.sum_sum_type, add_comm, Finset.sum_eq_zero (fun q _ ↦ by
          simp only [Equiv.sumCompl_apply_inr, α, dite_eq_right q.2, zero_mul]), zero_add]
      exact Finset.sum_congr rfl fun q _ ↦ by simp only [Equiv.sumCompl_apply_inl, α,
        dite_eq_left q.2, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, f]
    obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.1 ht
    let q₀ : Fin 2 × Fin T := (k, ⟨t, by omega⟩); let q₁ : Fin 2 × Fin T := (k, ⟨t - 1, by omega⟩)
    have hbasis (q : Fin 2 × Fin T) : stepCLM q (basisVec p₀) =
        (if q = q₀ then 1 else 0) - (if q = q₁ then 1 else 0) := by
      rcases q with ⟨k', s⟩; simp only [stepCLM, FunLike.coe_sub, Pi.sub_apply]; congr 1
      · by_cases hq : (k', s) = q₀
        · obtain ⟨rfl, hs⟩ := Prod.mk.inj hq
          have hsv : s.val = t := congrArg Fin.val hs
          have hs0 : s.val ∈ Finset.Icc 1 (T - 1) := hsv.symm ▸ ht
          rw [dite_eq_left hs0, ite_eq_left hq, ContinuousLinearMap.proj_apply,
            show (k', ⟨s.val, hs0⟩) = p₀ from Prod.ext rfl (Subtype.ext hsv), basisVec_apply_self]
        · rw [ite_eq_right hq]; split_ifs with hs0
          · exact basisVec_apply_of_ne fun h ↦ hq <| Prod.ext
              (congrArg (Prod.fst : IntIdx → Fin 2) h)
              (Fin.ext (congrArg (fun x : IntIdx ↦ x.2.1) h))
          · rfl
      · by_cases hq : (k', s) = q₁
        · obtain ⟨rfl, hs⟩ := Prod.mk.inj hq
          have hsv1 : s.val + 1 = t := by
            have hsv := congrArg Fin.val hs; dsimp only [q₁] at hsv; omega
          have hs1 : s.val + 1 ∈ Finset.Icc 1 (T - 1) := hsv1.symm ▸ ht
          rw [dite_eq_left hs1, ite_eq_left hq, ContinuousLinearMap.proj_apply,
            show (k', ⟨s.val + 1, hs1⟩) = p₀ from Prod.ext rfl (Subtype.ext hsv1),
            basisVec_apply_self]
        · rw [ite_eq_right hq]; split_ifs with hs1
          · exact basisVec_apply_of_ne fun h ↦ hq <| Prod.ext
              (congrArg (Prod.fst : IntIdx → Fin 2) h) (Fin.ext (by
                have hv : s.val + 1 = t := congrArg (fun x : IntIdx ↦ x.2.1) h
                change s.val = t - 1; omega))
          · rfl
    have hL : (∑ q : ActIdx, c q • f q) (basisVec p₀) = twoRoadGradAlpha α k t ht := by
      rw [FunLike.coe_sum, Finset.sum_apply, hsub]
      simp_rw [hbasis, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq']
      simp [q₀, q₁, twoRoadGradAlpha_apply]
    linarith [hp, hL, hR]
  · by_cases h0 : diffFwd (j k) s.val = 0
    · simp only [h0, neg_zero, α, dite_eq_left h0]; exact min_eq_left (hc_nn ⟨(k, s), h0⟩)
    · simp only [α, dite_eq_right h0]
      have hdb := hj_adm.2.2 k (s.val + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      rw [diffBack_succ] at hdb; exact min_eq_right (by linarith)

/-- Convex Karush–Kuhn–Tucker sufficiency for the two-road variational problem `eq:eq_2roads`
(lines 2609–2624): when $H$ is convex and $C^1$ on `orthant (Edge twoRoadDigraph)`, any admissible
sequence $j \in \text{`twoRoadAdmissibleSeq`}\;T\;m$ admitting half-integer multipliers $\alpha$
solving `eq:eq_2roads` minimizes `twoRoadFunctional H T` on `twoRoadAdmissibleSeq T m`. -/
theorem twoRoad_kkt_sufficiency_of_convex {T : ℕ} (hT : 1 ≤ T) (m : Fin 2 → ℝ)
    {H : (Edge twoRoadDigraph → ℝ) → ℝ} (hH : ContDiffOn ℝ 1 H (orthant (Edge twoRoadDigraph)))
    (hconv : ConvexOn ℝ (orthant (Edge twoRoadDigraph)) H)
    {j : Fin 2 → ℕ → ℝ} (hj_adm : j ∈ twoRoadAdmissibleSeq T m)
    (α : Fin 2 → Fin T → ℝ)
    (heq : ∀ k : Fin 2, ∀ (t : ℕ) (ht : t ∈ Finset.Icc 1 (T - 1)),
      -diffFwd (twoRoadDldj H j k) t + twoRoadDlj H j k t = twoRoadGradAlpha α k t ht)
    (hcomp : ∀ k : Fin 2, ∀ s : Fin T, min (-diffFwd (j k) s.val) (α k s) = 0) :
    IsMinOn (twoRoadFunctional H T) (twoRoadAdmissibleSeq T m) j := by
  refine isMinOn_iff.2 fun j' hj'_adm ↦ ?_
  let δ : Fin 2 → ℕ → ℝ := fun k s ↦ j' k s - j k s
  have hstep_le : ∀ t ∈ Finset.Icc 1 T,
      (∑ k : Fin 2, (twoRoadDlj H j k t * δ k t + twoRoadDldj H j k t * diffBack (δ k) t)) ≤
      H (twoRoadStateVec j' t) - H (twoRoadStateVec j t) := fun t ht ↦ by
    have hi := twoRoadStateVec_mem_orthant_of_admissible hj_adm ht
    have htan := sub_ge_fderivWithin_of_convexOn_orthant (orthant_def _ ▸ hconv) hi
      (by rw [← orthant_def (Edge twoRoadDigraph)]; exact hH.differentiableOn one_ne_zero _ hi)
      (twoRoadStateVec_mem_orthant_of_admissible hj'_adm ht)
    rw [← orthant_def (Edge twoRoadDigraph), fderivWithin_orthant_apply, sum_edge_twoRoad] at htan
    refine le_trans ?_ htan
    rw [Fin.sum_univ_two]; simp only [twoRoadDlj_apply, twoRoadDldj_apply, twoRoadStateVec,
      Pi.sub_apply, twoRoadEdgeVec_AA_zero, twoRoadEdgeVec_AA_one, twoRoadEdgeVec_AB_zero,
      twoRoadEdgeVec_AB_one, diffBack_apply, δ]; exact le_of_eq (by ring)
  have hsum_le := Finset.sum_le_sum hstep_le
  rw [Finset.sum_sub_distrib, ← twoRoadFunctional_apply, ← twoRoadFunctional_apply] at hsum_le
  have hcomb : (∑ t ∈ Finset.Icc 1 T, ∑ k : Fin 2,
      (twoRoadDlj H j k t * δ k t + twoRoadDldj H j k t * diffBack (δ k) t)) =
      ∑ k : Fin 2, -∑ s : Fin T, α k s * diffFwd (δ k) s.val := by
    rw [twoRoad_step_diff_sum hT H j δ (fun k ↦ by simp [δ, hj'_adm.1 k, hj_adm.1 k])
      (fun k ↦ by simp [δ, hj'_adm.2.1 k, hj_adm.2.1 k]), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hibp := twoRoad_lagrangian_ibp hT α δ k
    simp only [δ, hj'_adm.1 k, hj_adm.1 k, hj'_adm.2.1 k, hj_adm.2.1 k, sub_self, mul_zero,
      add_zero, sub_zero, ← Finset.univ_eq_attach] at hibp
    have hsum_eq : (∑ y : {t : ℕ // t ∈ Finset.Icc 1 (T - 1)},
        (-diffFwd (twoRoadDldj H j (k, y).1) y.1 + twoRoadDlj H j (k, y).1 y.1) *
          δ (k, y).1 y.1) =
        ∑ y : {t : ℕ // t ∈ Finset.Icc 1 (T - 1)},
          twoRoadGradAlpha α k y.1 y.2 * (j' k y.1 - j k y.1) :=
      Finset.sum_congr rfl fun y _ ↦ by dsimp only [δ]; rw [heq k y.1 y.2]
    rw [hsum_eq]; change _ = -∑ x : Fin T, α k x * diffFwd (fun s ↦ j' k s - j k s) x.val
    linarith [hibp]
  have hnn : 0 ≤ ∑ k : Fin 2, -∑ s : Fin T, α k s * diffFwd (δ k) s.val :=
    Finset.sum_nonneg fun k _ ↦ by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_nonneg fun s _ ↦ ?_
      have hc := hcomp k s; have hα_nn : 0 ≤ α k s := hc ▸ min_le_right _ _
      have hj'_df : 0 ≤ -diffFwd (j' k) s.val := by
        have hdb := hj'_adm.2.2 k (s.val + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
        rw [diffBack_succ] at hdb; linarith
      have hprod_zero : α k s * (-diffFwd (j k) s.val) = 0 := by
        rcases min_cases (-diffFwd (j k) s.val) (α k s) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] at hc
        · rw [hc, mul_zero]
        · rw [hc, zero_mul]
      rw [show -(α k s * diffFwd (δ k) s.val) =
          α k s * (-diffFwd (j' k) s.val) - α k s * (-diffFwd (j k) s.val) by
        simp [δ, diffFwd_apply]; ring, hprod_zero, sub_zero]
      exact mul_nonneg hα_nn hj'_df
  linarith

/-! ### 3. Quadratic Potential, Strict Convexity, KKT/Wardrop Link & Coordinate Descent -/

/-- Stationary quadratic potential $H(i) = \frac{1}{2} i_{a_0 b_0}^2 + \varepsilon i_{a_0 a_0} +
\frac{1}{2} i_{a_1 b_1}^2 + \varepsilon i_{a_1 a_1} + \gamma i_{a_0 b_0} i_{a_1 b_1}$
(Section 5.2.1, line 2635). -/
noncomputable def twoRoadQuadPot (ε γ : ℝ) (i : Edge twoRoadDigraph → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (i (twoRoadAB 0)) ^ 2 + ε * i (twoRoadAA 0) +
    (1 / 2 : ℝ) * (i (twoRoadAB 1)) ^ 2 + ε * i (twoRoadAA 1) +
    γ * i (twoRoadAB 0) * i (twoRoadAB 1)
lemma twoRoadQuadPot_def (ε γ : ℝ) : twoRoadQuadPot ε γ = fun i ↦
    (1 / 2 : ℝ) * (i (twoRoadAB 0)) ^ 2 + ε * i (twoRoadAA 0) +
      (1 / 2 : ℝ) * (i (twoRoadAB 1)) ^ 2 + ε * i (twoRoadAA 1) +
      γ * i (twoRoadAB 0) * i (twoRoadAB 1) := rfl
@[simp, grind =] lemma twoRoadQuadPot_apply (ε γ : ℝ) (i : Edge twoRoadDigraph → ℝ) :
    twoRoadQuadPot ε γ i =
      (1 / 2 : ℝ) * (i (twoRoadAB 0)) ^ 2 + ε * i (twoRoadAA 0) +
        (1 / 2 : ℝ) * (i (twoRoadAB 1)) ^ 2 + ε * i (twoRoadAA 1) +
        γ * i (twoRoadAB 0) * i (twoRoadAB 1) := rfl

/-- Crossing interaction term $\frac{1}{2} a^2 + \frac{1}{2} b^2 + \gamma a b$ (line 2666). -/
noncomputable def twoRoadQuadInteraction (γ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * p.1 ^ 2 + (1 / 2 : ℝ) * p.2 ^ 2 + γ * p.1 * p.2
lemma twoRoadQuadInteraction_def (γ : ℝ) :
    twoRoadQuadInteraction γ = fun p ↦
      (1 / 2 : ℝ) * p.1 ^ 2 + (1 / 2 : ℝ) * p.2 ^ 2 + γ * p.1 * p.2 := rfl
@[simp, grind =] lemma twoRoadQuadInteraction_apply (γ : ℝ) (p : ℝ × ℝ) :
    twoRoadQuadInteraction γ p =
      (1 / 2 : ℝ) * p.1 ^ 2 + (1 / 2 : ℝ) * p.2 ^ 2 + γ * p.1 * p.2 := rfl

/-- Completing-the-square identity (line 2666):
$\frac{1}{2} a^2 + \frac{1}{2} b^2 + \gamma a b =
\frac{1}{2}(a + \gamma b)^2 + \frac{1}{2}(1 - \gamma^2) b^2$. -/
theorem twoRoadQuadInteraction_eq_sq (γ a b : ℝ) :
    twoRoadQuadInteraction γ (a, b) =
      (1 / 2 : ℝ) * (a + γ * b) ^ 2 + (1 / 2 : ℝ) * (1 - γ ^ 2) * b ^ 2 := by
  simp only [twoRoadQuadInteraction_apply]; ring

/-- `twoRoadQuadPot ε γ` is $C^1$ on `orthant (Edge twoRoadDigraph)`. -/
theorem twoRoadQuadPot_contDiffOn (ε γ : ℝ) :
    ContDiffOn ℝ 1 (twoRoadQuadPot ε γ) (orthant (Edge twoRoadDigraph)) := by
  let p (e : Edge twoRoadDigraph) : (Edge twoRoadDigraph → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj e
  exact (((((contDiff_const.mul ((p (twoRoadAB 0)).contDiff.pow 2)).add
    (contDiff_const.mul (p (twoRoadAA 0)).contDiff)).add
    (contDiff_const.mul ((p (twoRoadAB 1)).contDiff.pow 2))).add
    (contDiff_const.mul (p (twoRoadAA 1)).contDiff)).add
    ((contDiff_const.mul (p (twoRoadAB 0)).contDiff).mul (p (twoRoadAB 1)).contDiff)).contDiffOn

/-- Explicit gradient of `twoRoadQuadPot ε γ` within `orthant (Edge twoRoadDigraph)`. -/
theorem twoRoadQuadPot_gradWithin (ε γ : ℝ) {i : Edge twoRoadDigraph → ℝ}
    (hi : i ∈ orthant (Edge twoRoadDigraph)) (e : Edge twoRoadDigraph) :
    gradWithin (twoRoadQuadPot ε γ) i e =
      if e = twoRoadAA 0 ∨ e = twoRoadAA 1 then ε
      else if e = twoRoadAB 0 then i (twoRoadAB 0) + γ * i (twoRoadAB 1)
      else i (twoRoadAB 1) + γ * i (twoRoadAB 0) := by
  let p (e' : Edge twoRoadDigraph) : (Edge twoRoadDigraph → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj e'
  have hsq (k : Fin 2) : HasFDerivAt (fun x ↦ (1 / 2 : ℝ) * (p (twoRoadAB k) x) ^ 2)
      ((i (twoRoadAB k)) • p (twoRoadAB k)) i := by
    convert (((p (twoRoadAB k)).hasFDerivAt (x := i)).pow 2).const_smul (1 / 2 : ℝ) using 1
    ext v; simp [p, smul_eq_mul]; ring
  have h5 : HasFDerivAt (fun x ↦ γ * p (twoRoadAB 0) x * p (twoRoadAB 1) x)
      ((γ * i (twoRoadAB 0)) • p (twoRoadAB 1) + (γ * i (twoRoadAB 1)) • p (twoRoadAB 0)) i := by
    convert ((p (twoRoadAB 0)).hasFDerivAt.const_smul γ).mul (p (twoRoadAB 1)).hasFDerivAt using 1
    ext v; simp [p, smul_eq_mul]; ring
  have hfd : HasFDerivAt (twoRoadQuadPot ε γ) _ i :=
    ((((hsq 0).add ((p (twoRoadAA 0)).hasFDerivAt.const_smul ε)).add (hsq 1)).add
      ((p (twoRoadAA 1)).hasFDerivAt.const_smul ε)).add h5
  rw [gradWithin_apply, partialDerivWithin_def,
    hfd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_orthant _ i hi)]
  have h01 : twoRoadAA 0 ≠ twoRoadAA 1 := twoRoadAA_injective.ne (by decide)
  have hb01 : twoRoadAB 0 ≠ twoRoadAB 1 := twoRoadAB_injective.ne (by decide)
  simp only [p, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rcases twoRoad_edge_cases e with rfl | rfl | rfl | rfl <;>
    simp [h01, h01.symm, hb01, hb01.symm, twoRoadAA_ne_twoRoadAB,
      (twoRoadAA_ne_twoRoadAB _ _).symm]

lemma twoRoadQuadPot_gradWithin_nonneg {ε γ : ℝ} (hε : 0 ≤ ε) (hγ : 0 ≤ γ)
    {i : Edge twoRoadDigraph → ℝ} (hi : i ∈ orthant (Edge twoRoadDigraph))
    (e : Edge twoRoadDigraph) : 0 ≤ gradWithin (twoRoadQuadPot ε γ) i e := by
  rw [twoRoadQuadPot_gradWithin ε γ hi e]
  split_ifs <;> [exact hε; exact add_nonneg (hi _) (mul_nonneg hγ (hi _));
    exact add_nonneg (hi _) (mul_nonneg hγ (hi _))]

private lemma quad_convex_diff_id (γ x₁ x₂ y₁ y₂ a b : ℝ) (hab : a + b = 1) :
    a * ((1 / 2 : ℝ) * x₁ ^ 2 + (1 / 2 : ℝ) * x₂ ^ 2 + γ * x₁ * x₂) +
      b * ((1 / 2 : ℝ) * y₁ ^ 2 + (1 / 2 : ℝ) * y₂ ^ 2 + γ * y₁ * y₂) -
      ((1 / 2 : ℝ) * (a * x₁ + b * y₁) ^ 2 + (1 / 2 : ℝ) * (a * x₂ + b * y₂) ^ 2 +
        γ * (a * x₁ + b * y₁) * (a * x₂ + b * y₂)) =
      a * b * ((1 / 2 : ℝ) * (x₁ - y₁) ^ 2 + (1 / 2 : ℝ) * (x₂ - y₂) ^ 2 +
        γ * (x₁ - y₁) * (x₂ - y₂)) := by
  have h1 : a = 1 - b := eq_sub_of_add_eq hab; subst h1; ring

private lemma twoRoadQuadInteraction_nonneg {γ : ℝ} (hγ : |γ| ≤ 1) (a b : ℝ) :
    0 ≤ twoRoadQuadInteraction γ (a, b) := by
  rw [twoRoadQuadInteraction_eq_sq]
  have hsq : γ ^ 2 ≤ 1 := by simpa only [sq_abs] using (by nlinarith [abs_nonneg γ] : |γ| ^ 2 ≤ 1)
  nlinarith [sq_nonneg (a + γ * b), sq_nonneg b]

private lemma twoRoadQuadInteraction_pos {γ : ℝ} (hγ : |γ| < 1) {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    0 < twoRoadQuadInteraction γ (a, b) := by
  rw [twoRoadQuadInteraction_eq_sq]
  have hsq : γ ^ 2 < 1 := by simpa only [sq_abs] using (by nlinarith [abs_nonneg γ] : |γ| ^ 2 < 1)
  have h1g : 0 < 1 - γ ^ 2 := sub_pos.2 hsq
  rcases hab with ha | hb
  · by_cases hb0 : b = 0
    · rw [hb0, mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero]
      exact mul_pos (by norm_num) (sq_pos_of_ne_zero ha)
    · exact add_pos_of_nonneg_of_pos (by positivity)
        (mul_pos (mul_pos (by norm_num) h1g) (sq_pos_of_ne_zero hb0))
  · exact add_pos_of_nonneg_of_pos (by positivity)
      (mul_pos (mul_pos (by norm_num) h1g) (sq_pos_of_ne_zero hb))

/-- Convexity characterization of `twoRoadQuadPot ε γ` on `orthant (Edge twoRoadDigraph)`:
convex if and only if $|\gamma| \le 1$. -/
theorem twoRoadQuadPot_convexOn_iff (ε γ : ℝ) :
    ConvexOn ℝ (orthant (Edge twoRoadDigraph)) (twoRoadQuadPot ε γ) ↔ |γ| ≤ 1 := by
  have hdiff (x y : Edge twoRoadDigraph → ℝ) (a b : ℝ) (hab : a + b = 1) :
      a * twoRoadQuadPot ε γ x + b * twoRoadQuadPot ε γ y -
        twoRoadQuadPot ε γ (a • x + b • y) =
      a * b * twoRoadQuadInteraction γ
        (x (twoRoadAB 0) - y (twoRoadAB 0), x (twoRoadAB 1) - y (twoRoadAB 1)) := by
    have hq := quad_convex_diff_id γ (x (twoRoadAB 0)) (x (twoRoadAB 1))
      (y (twoRoadAB 0)) (y (twoRoadAB 1)) a b hab
    simp only [twoRoadQuadPot_apply, twoRoadQuadInteraction_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hq ⊢; linarith
  constructor
  · intro hconv; by_contra hgt; push Not at hgt
    let x : Edge twoRoadDigraph → ℝ := fun e ↦
      if e = twoRoadAB 0 then 1 else if e = twoRoadAB 1 then (if 0 ≤ γ then 0 else 1) else 0
    let y : Edge twoRoadDigraph → ℝ := fun e ↦
      if e = twoRoadAB 0 then 0 else if e = twoRoadAB 1 then (if 0 ≤ γ then 1 else 0) else 0
    have hx : x ∈ orthant (Edge twoRoadDigraph) := fun _ ↦ by
      dsimp only [x]; split_ifs <;> norm_num
    have hy : y ∈ orthant (Edge twoRoadDigraph) := fun _ ↦ by
      dsimp only [y]; split_ifs <;> norm_num
    have hineq := hconv.2 hx hy
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hd := hdiff x y (1 / 2) (1 / 2) (by norm_num)
    have hne0 : twoRoadAB 0 ≠ twoRoadAB 1 := twoRoadAB_injective.ne (by decide)
    have hval : twoRoadQuadInteraction γ
        (x (twoRoadAB 0) - y (twoRoadAB 0), x (twoRoadAB 1) - y (twoRoadAB 1)) = 1 - |γ| := by
      simp only [twoRoadQuadInteraction_apply, x, y, hne0.symm, ↓reduceIte]
      split_ifs with hγ <;> [rw [abs_of_nonneg hγ]; rw [abs_of_neg (lt_of_not_ge hγ)]] <;> ring
    rw [hval] at hd; simp only [smul_eq_mul] at hineq hd; linarith
  · intro hle; refine ⟨convex_orthant _, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hd := hdiff x y a b hab
    have hnn := mul_nonneg (mul_nonneg ha hb) (twoRoadQuadInteraction_nonneg hle
      (x (twoRoadAB 0) - y (twoRoadAB 0)) (x (twoRoadAB 1) - y (twoRoadAB 1)))
    simp only [smul_eq_mul] at hd ⊢; linarith

/-- `twoRoadQuadPot ε γ` is never strictly convex on `orthant (Edge twoRoadDigraph)` because it is
affine in the waiting coordinates $i_{a_k a_k}$. -/
theorem twoRoadQuadPot_strictConvexOn_iff_false (ε γ : ℝ) :
    ¬ StrictConvexOn ℝ (orthant (Edge twoRoadDigraph)) (twoRoadQuadPot ε γ) := by
  intro hsc
  let z : Edge twoRoadDigraph → ℝ := 0
  let y : Edge twoRoadDigraph → ℝ := fun e ↦ if e = twoRoadAA 0 then 1 else 0
  have hz : z ∈ orthant (Edge twoRoadDigraph) := fun _ ↦ le_rfl
  have hy : y ∈ orthant (Edge twoRoadDigraph) := fun _ ↦ by dsimp only [y]; split_ifs <;> norm_num
  have hlt := hsc.2 hz hy (fun h ↦ by have := congrFun h (twoRoadAA 0); simp [z, y] at this)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h01 : twoRoadAA 0 ≠ twoRoadAA 1 := twoRoadAA_injective.ne (by decide)
  have hval : twoRoadQuadPot ε γ ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • y) =
      (1 / 2 : ℝ) • twoRoadQuadPot ε γ z + (1 / 2 : ℝ) • twoRoadQuadPot ε γ y := by
    dsimp only [z, y]
    simp [twoRoadQuadPot_apply, h01.symm, (twoRoadAA_ne_twoRoadAB 0 0).symm,
      (twoRoadAA_ne_twoRoadAB 0 1).symm]; ring
  linarith

/-- Strict convexity of the crossing interaction `(a, b) ↦ (1/2)a² + (1/2)b² + γab` on
`Set.Ici 0 ×ˢ Set.Ici 0`: strictly convex if and only if $|\gamma| < 1$. -/
theorem twoRoadQuadInteraction_strictConvexOn_iff (γ : ℝ) :
    StrictConvexOn ℝ (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) (twoRoadQuadInteraction γ) ↔
      |γ| < 1 := by
  have hdiff (p q : ℝ × ℝ) (a b : ℝ) (hab : a + b = 1) :
      a * twoRoadQuadInteraction γ p + b * twoRoadQuadInteraction γ q -
        twoRoadQuadInteraction γ (a • p + b • q) =
      a * b * twoRoadQuadInteraction γ (p.1 - q.1, p.2 - q.2) := by
    simp only [twoRoadQuadInteraction_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
      Prod.snd_add, smul_eq_mul]; exact quad_convex_diff_id γ p.1 p.2 q.1 q.2 a b hab
  constructor
  · intro hsc; by_contra hge; push Not at hge
    let p : ℝ × ℝ := if 0 ≤ γ then (1, 0) else (1, 1)
    let q : ℝ × ℝ := if 0 ≤ γ then (0, 1) else (0, 0)
    have hp : p ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) := by dsimp [p]; split_ifs <;> simp
    have hq : q ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) := by dsimp [q]; split_ifs <;> simp
    have hpq : p ≠ q := by dsimp [p, q]; split_ifs <;> simp
    have hlt := hsc.2 hp hq hpq
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hd := hdiff p q (1 / 2) (1 / 2) (by norm_num)
    have hval : twoRoadQuadInteraction γ (p.1 - q.1, p.2 - q.2) = 1 - |γ| := by
      dsimp [p, q, twoRoadQuadInteraction]
      split_ifs with hγ <;> [rw [abs_of_nonneg hγ]; rw [abs_of_neg (lt_of_not_ge hγ)]] <;> ring
    rw [hval] at hd; simp only [smul_eq_mul] at hlt hd; linarith
  · intro hlt
    refine ⟨(convex_Ici (0 : ℝ)).prod (convex_Ici (0 : ℝ)), fun p _ q _ hpq a b ha hb hab ↦ ?_⟩
    have hd := hdiff p q a b hab
    have hpos := twoRoadQuadInteraction_pos hlt (a := p.1 - q.1) (b := p.2 - q.2)
      (by by_contra h; push Not at h; exact hpq (Prod.ext (sub_eq_zero.1 h.1) (sub_eq_zero.1 h.2)))
    have hmul := mul_pos (mul_pos ha hb) hpos
    change twoRoadQuadInteraction γ (a • p + b • q) <
      a * twoRoadQuadInteraction γ p + b * twoRoadQuadInteraction γ q; linarith

/-- Strict convexity of the reduced two-road quadratic functional in the interior variables
$\{1, \ldots, T - 1\}$ (line 2664): for $2 \le T$, the map
$x \mapsto L^T(\text{twoRoadIntExtend}\;m\;x)$ is strictly convex on `Set.univ` if and only if
$|\gamma| < 1$. -/
theorem twoRoadQuadFunctional_strictConvexOn_iff {T : ℕ} (hT : 2 ≤ T) (m : Fin 2 → ℝ) (ε γ : ℝ) :
    StrictConvexOn ℝ Set.univ
        (fun x : Fin 2 × {t : ℕ // t ∈ Finset.Icc 1 (T - 1)} → ℝ ↦
          twoRoadFunctional (twoRoadQuadPot ε γ) T (twoRoadIntExtend m x)) ↔
      |γ| < 1 := by
  let F : (Fin 2 × {t : ℕ // t ∈ Finset.Icc 1 (T - 1)} → ℝ) → ℝ :=
    fun x ↦ twoRoadFunctional (twoRoadQuadPot ε γ) T (twoRoadIntExtend m x)
  have hdiff (x y : Fin 2 × {t : ℕ // t ∈ Finset.Icc 1 (T - 1)} → ℝ) (a b : ℝ) (hab : a + b = 1) :
      a * F x + b * F y - F (a • x + b • y) =
        a * b * ∑ t ∈ Finset.Icc 1 T, twoRoadQuadInteraction γ
          (-diffBack (fun s ↦ twoRoadIntExtend m x 0 s - twoRoadIntExtend m y 0 s) t,
           -diffBack (fun s ↦ twoRoadIntExtend m x 1 s - twoRoadIntExtend m y 1 s) t) := by
    simp only [F, twoRoadFunctional_apply, twoRoadStateVec, twoRoadEdgeVec_AA_zero,
      twoRoadEdgeVec_AA_one, twoRoadEdgeVec_AB_zero, twoRoadEdgeVec_AB_one, twoRoadQuadPot_apply,
      twoRoadQuadInteraction_apply, diffBack_apply, twoRoadIntExtend_add_smul m x y hab,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hq := quad_convex_diff_id γ
      (-(twoRoadIntExtend m x 0 t - twoRoadIntExtend m x 0 (t - 1)))
      (-(twoRoadIntExtend m x 1 t - twoRoadIntExtend m x 1 (t - 1)))
      (-(twoRoadIntExtend m y 0 t - twoRoadIntExtend m y 0 (t - 1)))
      (-(twoRoadIntExtend m y 1 t - twoRoadIntExtend m y 1 (t - 1))) a b hab
    linarith
  constructor
  · intro hsc; by_contra hge; push Not at hge
    have ht1 : (1 : ℕ) ∈ Finset.Icc 1 (T - 1) := Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
    let p₀ : Fin 2 × {t : ℕ // t ∈ Finset.Icc 1 (T - 1)} := (0, ⟨1, ht1⟩)
    let p₁ : Fin 2 × {t : ℕ // t ∈ Finset.Icc 1 (T - 1)} := (1, ⟨1, ht1⟩)
    let x : Fin 2 × {t : ℕ // t ∈ Finset.Icc 1 (T - 1)} → ℝ :=
      fun p ↦ if p = p₀ then 1 else if p = p₁ then (if 0 ≤ γ then -1 else 1) else 0
    have h01 : p₀ ≠ p₁ := fun h ↦ by have := congrArg Prod.fst h; simp [p₀, p₁] at this
    have hlt := hsc.2 (Set.mem_univ x) (Set.mem_univ 0)
      (fun h ↦ by have := congrFun h p₀; simp [x] at this)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hd := hdiff x 0 (1 / 2) (1 / 2) (by norm_num)
    have hsub (k : Fin 2) (s : ℕ) :
        twoRoadIntExtend m x k s - twoRoadIntExtend (T := T) m 0 k s =
        if s = 1 then (if k = 0 then 1 else (if 0 ≤ γ then -1 else 1)) else 0 := by
      rcases eq_or_ne s 0 with rfl | hs0; · simp [twoRoadIntExtend]
      rcases eq_or_ne s 1 with rfl | hs1
      · fin_cases k <;> simp [twoRoadIntExtend, ht1, x, p₀, p₁, h01.symm]
      by_cases hs : s ∈ Finset.Icc 1 (T - 1)
      · have hne0 : (k, ⟨s, hs⟩) ≠ p₀ := fun h ↦ hs1 (congrArg (fun q ↦ q.2.1) h)
        have hne1 : (k, ⟨s, hs⟩) ≠ p₁ := fun h ↦ hs1 (congrArg (fun q ↦ q.2.1) h)
        simp [twoRoadIntExtend, hs0, hs, hs1, x, hne0, hne1]
      · simp [twoRoadIntExtend, hs0, hs, hs1]
    have hterm (t : ℕ) : twoRoadQuadInteraction γ
          (-diffBack (fun s ↦ twoRoadIntExtend m x 0 s - twoRoadIntExtend (T := T) m 0 0 s) t,
           -diffBack (fun s ↦ twoRoadIntExtend m x 1 s - twoRoadIntExtend (T := T) m 0 1 s) t) =
        if t = 1 ∨ t = 2 then 1 - |γ| else 0 := by
      simp only [twoRoadQuadInteraction_apply, diffBack_apply, hsub 0 t, hsub 0 (t - 1),
        hsub 1 t, hsub 1 (t - 1)]
      rcases eq_or_ne t 1 with rfl | ht1'
      · by_cases hγ : 0 ≤ γ <;> [simp [hγ, abs_of_nonneg hγ];
          simp [hγ, abs_of_neg (lt_of_not_ge hγ)]] <;> ring
      · rcases eq_or_ne t 2 with rfl | ht2'
        · by_cases hγ : 0 ≤ γ <;> [simp [hγ, abs_of_nonneg hγ];
            simp [hγ, abs_of_neg (lt_of_not_ge hγ)]] <;> ring
        · simp [ht1', ht2', show t - 1 ≠ 1 by omega]
    have hI_sum : ∑ t ∈ Finset.Icc 1 T, twoRoadQuadInteraction γ
        (-diffBack (fun s ↦ twoRoadIntExtend m x 0 s - twoRoadIntExtend (T := T) m 0 0 s) t,
         -diffBack (fun s ↦ twoRoadIntExtend m x 1 s - twoRoadIntExtend (T := T) m 0 1 s) t) =
        2 * (1 - |γ|) := by
      rw [Finset.sum_congr rfl fun t _ ↦ hterm t, ← Finset.sum_filter (p := fun t ↦ t = 1 ∨ t = 2)
        (f := fun _ ↦ 1 - |γ|), show (Finset.Icc 1 T).filter (fun t ↦ t = 1 ∨ t = 2) = {1, 2}
        from by
          ext t; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
            Finset.mem_singleton]; omega, Finset.sum_pair (by omega), two_mul]
    rw [hI_sum] at hd; simp only [smul_eq_mul] at hlt hd; linarith
  · intro hlt; refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    have hd := hdiff x y a b hab
    have hnn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ twoRoadQuadInteraction γ
        (-diffBack (fun s ↦ twoRoadIntExtend m x 0 s - twoRoadIntExtend m y 0 s) t,
         -diffBack (fun s ↦ twoRoadIntExtend m x 1 s - twoRoadIntExtend m y 1 s) t) := fun t _ ↦
      twoRoadQuadInteraction_nonneg hlt.le _ _
    have hne_ext : ∃ k : Fin 2, ∃ t ∈ Finset.Icc 1 T,
        diffBack (fun s ↦ twoRoadIntExtend m x k s - twoRoadIntExtend m y k s) t ≠ 0 := by
      by_contra hzero; push Not at hzero; apply hxy; ext ⟨k, ⟨t, ht⟩⟩
      have hconst (s : ℕ) (hs : s ≤ T) : twoRoadIntExtend m x k s - twoRoadIntExtend m y k s =
          twoRoadIntExtend m x k 0 - twoRoadIntExtend m y k 0 := by
        induction s with
        | zero => rfl
        | succ s ih =>
          have h0 := hzero k (s + 1) (Finset.mem_Icc.2 ⟨by omega, hs⟩)
          rw [diffBack_apply, Nat.add_sub_cancel] at h0; linarith [ih (by omega)]
      have hv := hconst t (by have := (Finset.mem_Icc.1 ht).2; omega)
      rw [twoRoadIntExtend_zero, twoRoadIntExtend_zero, sub_self,
        twoRoadIntExtend_interior m x k ht, twoRoadIntExtend_interior m y k ht] at hv
      exact sub_eq_zero.1 hv
    obtain ⟨k₀, t₀, ht₀, hk₀_ne⟩ := hne_ext
    have hpos_t₀ : 0 < twoRoadQuadInteraction γ
        (-diffBack (fun s ↦ twoRoadIntExtend m x 0 s - twoRoadIntExtend m y 0 s) t₀,
         -diffBack (fun s ↦ twoRoadIntExtend m x 1 s - twoRoadIntExtend m y 1 s) t₀) :=
      twoRoadQuadInteraction_pos hlt (by
        fin_cases k₀ <;> [left; right] <;> exact neg_ne_zero.2 (by simpa using hk₀_ne))
    have hmul_pos := mul_pos (mul_pos ha hb) (lt_of_lt_of_le hpos_t₀ (Finset.single_le_sum hnn ht₀))
    change F (a • x + b • y) < a * F x + b * F y; linarith

private lemma twoRoadQuad_eulerLagrange_lhs {T : ℕ} (ε γ : ℝ) (j : Fin 2 → ℕ → ℝ) (k : Fin 2)
    {t : ℕ} (ht1 : 1 ≤ t) (htT : t + 1 ≤ T) (hm : ∀ s ∈ Finset.Icc 1 T,
      twoRoadStateVec j s ∈ orthant (Edge twoRoadDigraph)) :
    -diffFwd (twoRoadDldj (twoRoadQuadPot ε γ) j k) t +
        twoRoadDlj (twoRoadQuadPot ε γ) j k t =
      -laplacian1D (j k) t + γ * (-laplacian1D (j (1 - k)) t) + ε := by
  have hdiff (s : ℕ) (hs : twoRoadStateVec j s ∈ orthant (Edge twoRoadDigraph)) :
      twoRoadDldj (twoRoadQuadPot ε γ) j k s = diffBack (j k) s + γ * diffBack (j (1 - k)) s ∧
      twoRoadDlj (twoRoadQuadPot ε γ) j k s = ε := by
    rw [twoRoadDldj_apply, twoRoadDlj_apply, twoRoadQuadPot_gradWithin ε γ hs (twoRoadAB k),
      twoRoadQuadPot_gradWithin ε γ hs (twoRoadAA k)]
    have hb01 : twoRoadAB 0 ≠ twoRoadAB 1 := twoRoadAB_injective.ne (by decide)
    have hna (a b : Fin 2) : twoRoadAB a ≠ twoRoadAA b := (twoRoadAA_ne_twoRoadAB b a).symm
    fin_cases k
    · simp [hna, twoRoadStateVec]; ring
    · simp [hna, hb01.symm, twoRoadStateVec]; ring
  rw [diffFwd_apply, (hdiff t (hm t (Finset.mem_Icc.2 ⟨ht1, by omega⟩))).2,
    (hdiff t (hm t (Finset.mem_Icc.2 ⟨ht1, by omega⟩))).1,
    (hdiff (t + 1) (hm (t + 1) (Finset.mem_Icc.2 ⟨by omega, htT⟩))).1,
    laplacian1D_apply, laplacian1D_apply, diffBack_apply, diffBack_apply, diffBack_apply,
    diffBack_apply, Nat.add_sub_cancel]; ring

/-- Source erratum counterexample for `eq:eq_2roads2` (lines 2651–2652 of `arXiv:2503.21039v1`):
for $\varepsilon = 1/4$, $\gamma = 0$, $T = 2$, and $m_1 = 1/2$, the unique admissible minimizer
$j^*$ ($j^*_k(0) = 1/2$, $j^*_k(1) = 1/8$, $j^*_k(2) = 0$) satisfies the repaired Euler–Lagrange
equation $(-\Delta) j_k + \gamma (-\Delta) j_{1-k} + \varepsilon = D\alpha_k$ with $\alpha = 0$,
yet admits no multiplier $\alpha$ solving the literal printed equation
$(-\Delta) j_k + \gamma (-\Delta) j_{1-k} + \varepsilon j_k = D\alpha_k$. -/
theorem twoRoadQuad_eq_2roads2_literal_counterexample :
    let ε : ℝ := 1 / 4; let γ : ℝ := 0; let T : ℕ := 2; let m₁ : ℝ := 1 / 2
    let jStar : Fin 2 → ℕ → ℝ := fun _ t ↦ if t = 0 then 1 / 2 else if t = 1 then 1 / 8 else 0
    jStar ∈ twoRoadAdmissibleSeq T (twoRoadMass m₁) ∧
      IsMinOn (twoRoadFunctional (twoRoadQuadPot ε γ) T)
        (twoRoadAdmissibleSeq T (twoRoadMass m₁)) jStar ∧
      (∃ α : Fin 2 → Fin T → ℝ,
        (∀ k : Fin 2, ∀ (t : ℕ) (ht : t ∈ Finset.Icc 1 (T - 1)),
          -laplacian1D (jStar k) t + γ * (-laplacian1D (jStar (1 - k)) t) + ε =
            twoRoadGradAlpha α k t ht) ∧
        (∀ k : Fin 2, ∀ s : Fin T, min (-diffFwd (jStar k) s.val) (α k s) = 0)) ∧
      ¬ ∃ α : Fin 2 → Fin T → ℝ,
        (∀ k : Fin 2, ∀ (t : ℕ) (ht : t ∈ Finset.Icc 1 (T - 1)),
          -laplacian1D (jStar k) t + γ * (-laplacian1D (jStar (1 - k)) t) + ε * jStar k t =
            twoRoadGradAlpha α k t ht) ∧
        (∀ k : Fin 2, ∀ s : Fin T, min (-diffFwd (jStar k) s.val) (α k s) = 0) := by
  intro ε γ T m₁ jStar
  have hadm : jStar ∈ twoRoadAdmissibleSeq T (twoRoadMass m₁) := by
    refine ⟨fun k ↦ by fin_cases k <;> norm_num [jStar], fun k ↦ by norm_num [jStar],
      fun k t ht ↦ ?_⟩
    rcases (by have := Finset.mem_Icc.1 ht; omega : t = 1 ∨ t = 2) with rfl | rfl <;>
      norm_num [jStar, diffBack_apply]
  have hkkt : ∃ α : Fin 2 → Fin T → ℝ,
      (∀ k : Fin 2, ∀ (t : ℕ) (ht : t ∈ Finset.Icc 1 (T - 1)),
        -laplacian1D (jStar k) t + γ * (-laplacian1D (jStar (1 - k)) t) + ε =
          twoRoadGradAlpha α k t ht) ∧
      (∀ k : Fin 2, ∀ s : Fin T, min (-diffFwd (jStar k) s.val) (α k s) = 0) :=
    ⟨0, fun k t ht ↦ by
        rcases (show t = 1 by have := Finset.mem_Icc.1 ht; omega) with rfl
        norm_num [jStar, ε, γ, laplacian1D_apply, twoRoadGradAlpha_apply],
      fun k s ↦ by fin_cases s <;> norm_num [jStar, diffFwd_apply]⟩
  have hmin : IsMinOn (twoRoadFunctional (twoRoadQuadPot ε γ) T)
      (twoRoadAdmissibleSeq T (twoRoadMass m₁)) jStar := by
    obtain ⟨α, heq, hcomp⟩ := hkkt
    refine twoRoad_kkt_sufficiency_of_convex (by decide : 1 ≤ T) (twoRoadMass m₁)
      (twoRoadQuadPot_contDiffOn ε γ) ((twoRoadQuadPot_convexOn_iff ε γ).2 (by norm_num [γ]))
      hadm α (fun k t ht ↦ ?_) hcomp
    rw [twoRoadQuad_eulerLagrange_lhs ε γ jStar k (Finset.mem_Icc.1 ht).1
      (by have := (Finset.mem_Icc.1 ht).2; omega)
      (fun s hs ↦ twoRoadStateVec_mem_orthant_of_admissible hadm hs)]
    exact heq k t ht
  refine ⟨hadm, hmin, hkkt, fun ⟨α, heq, hcomp⟩ ↦ ?_⟩
  have hmin_eq (a : ℝ) (ha : (0 : ℝ) < a) (x : ℝ) (h : min a x = 0) : x = 0 := by
    rcases min_cases a x with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
  have ha0 : α 0 ⟨0, by decide⟩ = 0 :=
    hmin_eq _ (by norm_num [jStar, diffFwd_apply]) _ (hcomp 0 ⟨0, by decide⟩)
  have ha1 : α 0 ⟨1, by decide⟩ = 0 :=
    hmin_eq _ (by norm_num [jStar, diffFwd_apply]) _ (hcomp 0 ⟨1, by decide⟩)
  have h1 := heq 0 1 (Finset.mem_Icc.2 ⟨le_rfl, le_rfl⟩)
  norm_num [jStar, ε, γ, laplacian1D_apply, twoRoadGradAlpha_apply] at h1
  change -(7 / 32 : ℝ) = α 0 ⟨1, by decide⟩ - α 0 ⟨0, by decide⟩ at h1; linarith

end Papers.arxiv_2503_21039

