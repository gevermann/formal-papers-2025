module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Héctor A. Chang-Lara and Sergio D. Zapeta-Tzul, "A dynamic model of congestion",
arXiv:2503.21039, https://arxiv.org/abs/2503.21039v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2503_21039.Appendix
public import Papers.arxiv_2503_21039.Beckmann
public import Papers.arxiv_2503_21039.DynamicKKT
public import Papers.arxiv_2503_21039.GeodesicWardrop
public import Papers.arxiv_2503_21039.TimeExtended

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-Road Dynamic Congestion Model and Obstacle Reduction

Section 5.1–5.1.1 (`arXiv:2503.21039v1`, lines 2088–2346) of Chang-Lara and Zapeta-Tzul,
"A dynamic model of congestion", proved under standard Lean axioms.

## Main declarations

- **One-road graph & Beckmann reduction** (lines 2088–2177): `oneRoadDigraph`, `oneRoadAA`,
  `oneRoadAB`, `oneRoad_edge_cases`, `oneRoadPair`, `oneRoadMu`, `oneRoadNu`, `oneRoadSeqOfFlow`,
  `oneRoadFlowOfSeq`, `divFlow_oneRoad_iff`, `oneRoadFlowOfSeq_mem_orthant`,
  `divFlow_oneRoadFlowOfSeq`, `oneRoad_beckmann_iff_monotone_opt`.
- **Obstacle problem & constitutive characterization** (Section 5.1.1, lines 2183–2346):
  `obstacleFunctional`, `ObstacleMinimizers`, `lem_obs_discontinuous_counterexample`,
  `oneRoad_obstacle_nonincreasing`, `oneRoad_beckmann_iff_obstacle`, `obstacle_eq_nonincreasing`,
  `obstacle_eq_implies_constitutive`, `obstacle_eq_iff_constitutive`,
  `lem_obs3_backward_counterexample`, `oneRoad_zeroExt_constitutive_of_le`,
  `oneRoad_zeroExt_constitutive_iff`.

## Formalization Notes

- Lemma `\label{lem:obs}` (line 2198): omits continuity of `H(·, t)` on `ℝ^E_{≥ 0}`
  (`lem_obs_discontinuous_counterexample`). Under continuity on the orthant, a plateau-lowering
  competitor repairs monotonicity and full Beckmann–obstacle equivalence
  (`oneRoad_obstacle_nonincreasing`, `oneRoad_beckmann_iff_obstacle`).
- Lemma `\label{lem:obs3}` & zero-extension corollary (lines 2289–2346): the forward direction
  (`obstacle_eq_implies_constitutive`, `oneRoad_zeroExt_constitutive_of_le`) holds as stated,
  while the converse (`←`) requires `∂_{ab} H(j, 0, t) = 0` for `j ≥ 0` because
  `dj ↦ H(j, |dj|, t)` otherwise has a strict kink at `dj = 0` (`lem_obs3_backward_counterexample`).
  Adding `∂_{ab} H(j, 0, t) = 0` restores both equivalences (`obstacle_eq_iff_constitutive`,
  `oneRoad_zeroExt_constitutive_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2503_21039

open Filter Finset Function Set TauCeti
open scoped ContDiff ENNReal Topology Papers.arxiv_2503_21039

/-! ### 1. One-Road Digraph, Divergence Parameterization, and Monotone Reduction -/

/-- One-road directed graph `G = ({a, b}, {(a, a), (a, b)})` on `Fin 2` (`0` = `a`, `1` = `b`,
Figure `fig:intersection1`, line 2090). -/
def oneRoadDigraph : Digraph (Fin 2) where Adj x _ := x = 0

theorem oneRoadDigraph_def : oneRoadDigraph.Adj = fun x _ ↦ x = 0 := rfl
@[simp, grind =] theorem oneRoadDigraph_adj (x y : Fin 2) :
    oneRoadDigraph.Adj x y ↔ x = 0 := Iff.rfl

/-- Waiting loop `(a, a) = (0, 0)` in `oneRoadDigraph`. -/
def oneRoadAA : Edge oneRoadDigraph := Edge.mk' (G := oneRoadDigraph) (x := 0) (y := 0) rfl
/-- Road traversal edge `(a, b) = (0, 1)` in `oneRoadDigraph`. -/
def oneRoadAB : Edge oneRoadDigraph := Edge.mk' (G := oneRoadDigraph) (x := 0) (y := 1) rfl

@[simp, grind =] theorem oneRoadAA_src : oneRoadAA.src = 0 := rfl
@[simp, grind =] theorem oneRoadAA_dst : oneRoadAA.dst = 0 := rfl
@[simp, grind =] theorem oneRoadAB_src : oneRoadAB.src = 0 := rfl
@[simp, grind =] theorem oneRoadAB_dst : oneRoadAB.dst = 1 := rfl

theorem oneRoadAA_ne_oneRoadAB : oneRoadAA ≠ oneRoadAB :=
  fun h ↦ by have := congrArg Edge.dst h; norm_num at this

/-- Every edge of `oneRoadDigraph` is either `oneRoadAA` or `oneRoadAB`. -/
theorem oneRoad_edge_cases (e : Edge oneRoadDigraph) : e = oneRoadAA ∨ e = oneRoadAB := by
  have hs : e.src = 0 := e.adj
  rcases e with ⟨⟨_, y⟩, _⟩
  fin_cases y <;> [exact Or.inl (Edge.ext hs rfl); exact Or.inr (Edge.ext hs rfl)]

/-- Coordinate vector `(a, b)` on `Edge oneRoadDigraph` assigning `a` to `oneRoadAA` and `b` to
`oneRoadAB`. -/
def oneRoadPair (a b : ℝ) : Edge oneRoadDigraph → ℝ := fun e ↦ if e = oneRoadAA then a else b

theorem oneRoadPair_def (a b : ℝ) :
    oneRoadPair a b = fun e ↦ if e = oneRoadAA then a else b := rfl
@[simp, grind =] theorem oneRoadPair_aa (a b : ℝ) : oneRoadPair a b oneRoadAA = a := by
  simp [oneRoadPair]
@[simp, grind =] theorem oneRoadPair_ab (a b : ℝ) : oneRoadPair a b oneRoadAB = b := by
  simp [oneRoadPair, oneRoadAA_ne_oneRoadAB.symm]
@[simp, grind =] theorem oneRoadPair_zero : oneRoadPair 0 0 = 0 := by
  ext e; rcases oneRoad_edge_cases e with rfl | rfl <;> simp

theorem oneRoadPair_mem_orthant_iff {a b : ℝ} :
    oneRoadPair a b ∈ orthant (Edge oneRoadDigraph) ↔ 0 ≤ a ∧ 0 ≤ b := by
  rw [mem_orthant_iff]
  refine ⟨fun h ↦ ⟨by simpa using h oneRoadAA, by simpa using h oneRoadAB⟩, fun ⟨ha, hb⟩ e ↦ ?_⟩
  rcases oneRoad_edge_cases e with rfl | rfl <;> simp [ha, hb]

theorem oneRoad_edge_eq_pair (j : Edge oneRoadDigraph → ℝ) :
    j = oneRoadPair (j oneRoadAA) (j oneRoadAB) := by
  ext e; rcases oneRoad_edge_cases e with rfl | rfl <;> simp

/-- Source distribution `μ = δ_a` (`μ(0) = 1, μ(1) = 0`, `eq:10`, line 2092). -/
noncomputable def oneRoadMu : Fin 2 → ℝ := basisVec 0
/-- Target distribution `ν = δ_b` (`ν(1) = 1, ν(0) = 0`, `eq:10`, line 2092). -/
noncomputable def oneRoadNu : Fin 2 → ℝ := basisVec 1
theorem oneRoadMu_def : oneRoadMu = basisVec 0 := rfl
theorem oneRoadNu_def : oneRoadNu = basisVec 1 := rfl
theorem oneRoadMu_mem_probDistSet : oneRoadMu ∈ ProbDistSet (Fin 2) := basisVec_mem_probDistSet 0
theorem oneRoadNu_mem_probDistSet : oneRoadNu ∈ ProbDistSet (Fin 2) := basisVec_mem_probDistSet 1

/-- Waiting-flow sequence `j : ℕ → ℝ` extracted from a deposit flow `i` on `G^{T,ω}`, setting
`j(0) = 1`, `j(t) = i(a, a, t)` for `1 ≤ t ≤ T`, and `j(t) = 0` for `t > T` (lines 2140–2143). -/
def oneRoadSeqOfFlow (T : ℕ) (i : Edge (depositDigraph oneRoadDigraph T) → ℝ) (t : ℕ) : ℝ :=
  if h : 1 ≤ t ∧ t ≤ T then i (timeEdge oneRoadAA ⟨t - 1, by omega⟩).toDeposit
  else if t = 0 then 1 else 0

theorem oneRoadSeqOfFlow_def (T : ℕ) (i : Edge (depositDigraph oneRoadDigraph T) → ℝ) (t : ℕ) :
    oneRoadSeqOfFlow T i t =
      if h : 1 ≤ t ∧ t ≤ T then i (timeEdge oneRoadAA ⟨t - 1, by omega⟩).toDeposit
      else if t = 0 then 1 else 0 := rfl
@[simp, grind =] theorem oneRoadSeqOfFlow_zero (T : ℕ)
    (i : Edge (depositDigraph oneRoadDigraph T) → ℝ) : oneRoadSeqOfFlow T i 0 = 1 := by
  simp [oneRoadSeqOfFlow]
@[simp] theorem oneRoadSeqOfFlow_succ (T : ℕ) (i : Edge (depositDigraph oneRoadDigraph T) → ℝ)
    (t : Fin T) : oneRoadSeqOfFlow T i (t.val + 1) = i (timeEdge oneRoadAA t).toDeposit := by
  rw [oneRoadSeqOfFlow_def, dite_eq_left ⟨by omega, by omega⟩]; congr 2
theorem oneRoadSeqOfFlow_of_gt (T : ℕ) (i : Edge (depositDigraph oneRoadDigraph T) → ℝ)
    {t : ℕ} (ht : T < t) : oneRoadSeqOfFlow T i t = 0 := by
  rw [oneRoadSeqOfFlow_def, dite_eq_right (fun h ↦ by omega), ite_eq_right_iff.mpr fun h ↦ by omega]

/-- Deposit flow `i : Edge (depositDigraph oneRoadDigraph T) → ℝ` reconstructed from a sequence
`j : ℕ → ℝ` via `i(a,a,t) = j(t)`, `i(a,b,t) = i(b,t,ω) = -D^- j(t)`, `i(a,t,ω) = 0`
(lines 2144–2145). -/
def oneRoadFlowOfSeq (T : ℕ) (j : ℕ → ℝ) (e : Edge (depositDigraph oneRoadDigraph T)) : ℝ :=
  match depositEdgeEquiv oneRoadDigraph T e with
  | Sum.inl te =>
    let p := timeEdgeEquiv oneRoadDigraph T te
    if p.1 = oneRoadAA then j (p.2.val + 1) else -diffBack j (p.2.val + 1)
  | Sum.inr (x, t) => if x = 0 then 0 else -diffBack j (t.val + 1)

theorem oneRoadFlowOfSeq_def (T : ℕ) (j : ℕ → ℝ) (e : Edge (depositDigraph oneRoadDigraph T)) :
    oneRoadFlowOfSeq T j e = match depositEdgeEquiv oneRoadDigraph T e with
      | Sum.inl te => let p := timeEdgeEquiv oneRoadDigraph T te
        if p.1 = oneRoadAA then j (p.2.val + 1) else -diffBack j (p.2.val + 1)
      | Sum.inr (x, t) => if x = 0 then 0 else -diffBack j (t.val + 1) := rfl
@[simp, grind =] theorem oneRoadFlowOfSeq_aa (T : ℕ) (j : ℕ → ℝ) (t : Fin T) :
    oneRoadFlowOfSeq T j (timeEdge oneRoadAA t).toDeposit = j (t.val + 1) := by
  simp [oneRoadFlowOfSeq]
@[simp, grind =] theorem oneRoadFlowOfSeq_ab (T : ℕ) (j : ℕ → ℝ) (t : Fin T) :
    oneRoadFlowOfSeq T j (timeEdge oneRoadAB t).toDeposit = -diffBack j (t.val + 1) := by
  simp [oneRoadFlowOfSeq, oneRoadAA_ne_oneRoadAB.symm]
@[simp, grind =] theorem oneRoadFlowOfSeq_deposit_zero (T : ℕ) (j : ℕ → ℝ) (t : Fin T) :
    oneRoadFlowOfSeq T j (depositEdge oneRoadDigraph T 0 t) = 0 := by simp [oneRoadFlowOfSeq]
@[simp, grind =] theorem oneRoadFlowOfSeq_deposit_one (T : ℕ) (j : ℕ → ℝ) (t : Fin T) :
    oneRoadFlowOfSeq T j (depositEdge oneRoadDigraph T 1 t) = -diffBack j (t.val + 1) := by
  simp [oneRoadFlowOfSeq]
@[simp] theorem depositTimeSlice_oneRoadFlowOfSeq (T : ℕ) (j : ℕ → ℝ) (t : Fin T) :
    depositTimeSlice (oneRoadFlowOfSeq T j) t =
      oneRoadPair (j (t.val + 1)) (-diffBack j (t.val + 1)) := by
  ext e; rcases oneRoad_edge_cases e with rfl | rfl <;> simp

@[simp] theorem oneRoadSeqOfFlow_oneRoadFlowOfSeq {T : ℕ} {j : ℕ → ℝ} (hj0 : j 0 = 1)
    (hgt : ∀ t, T < t → j t = 0) : oneRoadSeqOfFlow T (oneRoadFlowOfSeq T j) = j := by
  ext t; rw [oneRoadSeqOfFlow_def]; split_ifs with ht h0
  · simp [Nat.sub_add_cancel ht.1]
  · subst h0; exact hj0.symm
  · exact (hgt t (by omega)).symm

private lemma sum_fin_eq_Icc (T : ℕ) (f : ℕ → ℝ) :
    ∑ t : Fin T, f (t.val + 1) = ∑ k ∈ Finset.Icc 1 T, f k :=
  Finset.sum_bij (fun (t : Fin T) _ ↦ t.val + 1)
    (fun t _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun k hk ↦ ⟨⟨k - 1, by have := Finset.mem_Icc.mp hk; omega⟩, Finset.mem_univ _,
      by simp [Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1]⟩) (fun _ _ ↦ rfl)

theorem eq_oneRoadFlowOfSeq_of_rel {T : ℕ}
    {i : Edge (depositDigraph oneRoadDigraph T) → ℝ} {j : ℕ → ℝ}
    (haa : ∀ t : Fin T, i (timeEdge oneRoadAA t).toDeposit = j (t.val + 1))
    (hab : ∀ t : Fin T, i (timeEdge oneRoadAB t).toDeposit = -diffBack j (t.val + 1))
    (hd0 : ∀ t : Fin T, i (depositEdge oneRoadDigraph T 0 t) = 0)
    (hd1 : ∀ t : Fin T, i (depositEdge oneRoadDigraph T 1 t) = -diffBack j (t.val + 1)) :
    i = oneRoadFlowOfSeq T j := by
  ext e; rcases (depositEdgeEquiv oneRoadDigraph T).symm.surjective e with ⟨te | ⟨x, t⟩, rfl⟩
  · rcases (timeEdgeEquiv oneRoadDigraph T).symm.surjective te with ⟨⟨e₀, t⟩, rfl⟩
    rcases oneRoad_edge_cases e₀ with rfl | rfl <;> simp [haa t, hab t]
  · fin_cases x <;> simp [hd0 t, hd1 t]

private lemma sum_edge_deposit_oneRoad {M : Type*} [AddCommMonoid M] (T : ℕ)
    (f : Edge (depositDigraph oneRoadDigraph T) → M) :
    ∑ e : Edge (depositDigraph oneRoadDigraph T), f e =
      (∑ t : Fin T, (f (timeEdge oneRoadAA t).toDeposit + f (timeEdge oneRoadAB t).toDeposit)) +
      (∑ t : Fin T, (f (depositEdge oneRoadDigraph T 0 t) +
        f (depositEdge oneRoadDigraph T 1 t))) := by
  classical
  have huniv : (Finset.univ : Finset (Edge oneRoadDigraph)) = {oneRoadAA, oneRoadAB} := by
    ext e; simp [oneRoad_edge_cases e]
  rw [← (depositEdgeEquiv oneRoadDigraph T).symm.sum_comp, Fintype.sum_sum_type]; congr 1
  · rw [← (timeEdgeEquiv oneRoadDigraph T).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ ↦ by
      simp [depositEdgeEquiv_symm_inl, timeEdgeEquiv_symm_apply, huniv,
        Finset.sum_pair oneRoadAA_ne_oneRoadAB]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Fin.sum_univ_two _

private lemma divFlow_oneRoad_eval (T : ℕ) (i : Edge (depositDigraph oneRoadDigraph T) → ℝ) :
    (∀ s : Fin (T + 1), divFlow i (0, Sum.inl s) =
      (if hs : s.val < T then i (timeEdge oneRoadAA ⟨s.val, hs⟩).toDeposit +
        i (timeEdge oneRoadAB ⟨s.val, hs⟩).toDeposit else 0) +
      (if hs1 : 1 ≤ s.val then i (depositEdge oneRoadDigraph T 0 ⟨s.val - 1, by omega⟩) -
        i (timeEdge oneRoadAA ⟨s.val - 1, by omega⟩).toDeposit else 0)) ∧
    divFlow i (1, Sum.inl 0) = 0 ∧ (∀ t : Fin T, divFlow i (1, Sum.inl t.succ) =
      i (depositEdge oneRoadDigraph T 1 t) - i (timeEdge oneRoadAB t).toDeposit) ∧
    divFlow i (0, Sum.inr ()) = -∑ t : Fin T, i (depositEdge oneRoadDigraph T 0 t) ∧
    divFlow i (1, Sum.inr ()) = -∑ t : Fin T, i (depositEdge oneRoadDigraph T 1 t) := by
  classical
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hite_val : ∀ n (g : Fin T → ℝ),
      (∑ t : Fin T, if t.val = n then g t else 0) = if h : n < T then g ⟨n, h⟩ else 0 := by
    intro n g; split_ifs with h
    · rw [Finset.sum_eq_single ⟨n, h⟩ (fun _ _ ht ↦ ite_eq_right_iff.mpr fun hv ↦ absurd
        (Fin.ext hv) ht) (fun hm ↦ absurd (Finset.mem_univ _) hm)]; simp
    · exact Finset.sum_eq_zero fun t _ ↦ ite_eq_right_iff.mpr fun hv ↦ absurd (hv ▸ t.isLt) h
  have hite_succ : ∀ n (g : Fin T → ℝ), (∑ t : Fin T, if t.val + 1 = n then g t else 0) =
      if h : 1 ≤ n ∧ n ≤ T then g ⟨n - 1, by omega⟩ else 0 := by
    intro n g; split_ifs with h
    · rw [Finset.sum_eq_single ⟨n - 1, by omega⟩ (fun _ _ ht ↦ ite_eq_right_iff.mpr fun hv ↦
        absurd (Fin.ext (by simp; omega)) ht) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      exact ite_eq_left_iff.mpr fun hv ↦ absurd (by simp; omega) hv
    · exact Finset.sum_eq_zero fun t _ ↦
        ite_eq_right_iff.mpr fun hv ↦ absurd ⟨by omega, by have := t.isLt; omega⟩ h
  refine ⟨fun s ↦ ?_, ?_, fun t₀ ↦ ?_, ?_, ?_⟩ <;>
    rw [divFlow_def, sum_edge_deposit_oneRoad, sum_edge_deposit_oneRoad]
  · simp only [Edge.toDeposit_src, Edge.toDeposit_dst, timeEdge_src, timeEdge_dst,
      oneRoadAA_src, oneRoadAA_dst, oneRoadAB_src, oneRoadAB_dst, depositEdge_src,
      depositEdge_dst, Prod.mk.injEq, Sum.inl.injEq, reduceCtorEq, h10, and_false, true_and,
      false_and, ↓reduceIte, add_zero, Finset.sum_const_zero, Fin.ext_iff,
      Fin.val_castSucc, Fin.val_succ]
    rw [show (∑ t : Fin T, ((if t.val = s.val then i (timeEdge oneRoadAA t).toDeposit else 0) +
        if t.val = s.val then i (timeEdge oneRoadAB t).toDeposit else 0)) = ∑ t : Fin T,
        if t.val = s.val then
          i (timeEdge oneRoadAA t).toDeposit + i (timeEdge oneRoadAB t).toDeposit else 0 from
      Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring,
      hite_val, hite_succ, hite_succ]
    by_cases hs1 : 1 ≤ s.val
    · have hc : 1 ≤ s.val ∧ s.val ≤ T := ⟨hs1, Nat.le_of_lt_succ s.isLt⟩
      rw [dite_eq_left hc, dite_eq_left hc, dite_eq_left hs1]; linarith
    · have hc : ¬(1 ≤ s.val ∧ s.val ≤ T) := fun h ↦ hs1 h.1
      rw [dite_eq_right hc, dite_eq_right hc, dite_eq_right hs1]; linarith
  · simp [Fin.ext_iff, Fin.val_succ]
  · simp only [Edge.toDeposit_src, Edge.toDeposit_dst, timeEdge_src, timeEdge_dst,
      oneRoadAA_src, oneRoadAA_dst, oneRoadAB_src, oneRoadAB_dst, depositEdge_src,
      depositEdge_dst, Prod.mk.injEq, Sum.inl.injEq, reduceCtorEq, h01, and_false, true_and,
      false_and, ↓reduceIte, add_zero, Finset.sum_const_zero, Fin.succ_inj, Finset.sum_ite_eq',
      Finset.mem_univ, zero_add]
  · simp [h10, Finset.sum_const_zero]
  · simp [h01, Finset.sum_const_zero]

/-- Nonnegativity of `oneRoadFlowOfSeq T j` on `Edge (depositDigraph oneRoadDigraph T)` when `j` is
nonnegative and nonincreasing on `{1, ..., T}`. -/
theorem oneRoadFlowOfSeq_mem_orthant {T : ℕ} {j : ℕ → ℝ}
    (hj_nn : ∀ t ≤ T, 0 ≤ j t) (hj_mono : ∀ t ∈ Finset.Icc 1 T, diffBack j t ≤ 0) :
    oneRoadFlowOfSeq T j ∈ orthant (Edge (depositDigraph oneRoadDigraph T)) := fun e ↦ by
  rcases (depositEdgeEquiv oneRoadDigraph T).symm.surjective e with ⟨te | ⟨x, t⟩, rfl⟩
  · rcases (timeEdgeEquiv oneRoadDigraph T).symm.surjective te with ⟨⟨e₀, t⟩, rfl⟩
    rcases oneRoad_edge_cases e₀ with rfl | rfl
    · simpa using hj_nn (t.val + 1) (by omega)
    · simpa using neg_nonneg.mpr (hj_mono (t.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  · fin_cases x <;> [simp; simpa using
      neg_nonneg.mpr (hj_mono (t.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))]

/-- For `1 ≤ T`, `j 0 = 1`, and `j T = 0`, the reconstructed flow `oneRoadFlowOfSeq T j` satisfies
the exact deposit divergence equation `divFlow = ι₀[μ] - ι_ω[ν]`. -/
theorem divFlow_oneRoadFlowOfSeq {T : ℕ} (hT : 1 ≤ T) {j : ℕ → ℝ}
    (hj0 : j 0 = 1) (hjT : j T = 0) :
    divFlow (oneRoadFlowOfSeq T j) = depositInitInc T oneRoadMu - depositEndInc T oneRoadNu := by
  have hd := divFlow_oneRoad_eval T (oneRoadFlowOfSeq T j)
  ext ⟨x, a⟩; rcases a with s | ⟨⟩ <;> fin_cases x
  · change divFlow (oneRoadFlowOfSeq T j) (0, Sum.inl s) = _
    rw [hd.1 s, Pi.sub_apply, depositInitInc_inl, depositEndInc_inl, sub_zero]
    rcases eq_or_ne s 0 with rfl | hs0
    · simp [show 0 < T by omega, diffBack_apply, hj0, oneRoadMu_def]
    · have hs1 : 1 ≤ s.val := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hs0)
      simp only [hs0, ↓reduceIte, dite_eq_left hs1, oneRoadFlowOfSeq_deposit_zero,
        oneRoadFlowOfSeq_aa, zero_sub]
      split_ifs with hlt
      · simp [diffBack_apply, Nat.sub_add_cancel hs1]
      · rw [zero_add, show s.val - 1 + 1 = T by have := s.isLt; omega, hjT, neg_zero]
  · rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨t, rfl⟩
    · simp [hd.2.1, oneRoadMu_def]
    · simp [hd.2.2.1 t, Fin.succ_ne_zero]
  · change divFlow (oneRoadFlowOfSeq T j) (0, Sum.inr ()) = _
    rw [hd.2.2.2.1, Pi.sub_apply, depositInitInc_inr, depositEndInc_inr, zero_sub, oneRoadNu_def,
      show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, basisVec_apply_of_ne (by decide)]
    simp [neg_zero]
  · change divFlow (oneRoadFlowOfSeq T j) (1, Sum.inr ()) = _
    rw [hd.2.2.2.2, Pi.sub_apply, depositInitInc_inr, depositEndInc_inr, zero_sub, oneRoadNu_def,
      show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, basisVec_apply_self]
    simp only [oneRoadFlowOfSeq_deposit_one, Finset.sum_neg_distrib,
      sum_fin_eq_Icc T (diffBack j), sum_diffBack_eq, hjT, hj0]; ring

/-- Exact divergence parameterization for the one-road model (`arXiv:2503.21039v1`,
lines 2143–2172): for `1 ≤ T` and `i ∈ orthant`, `divFlow i = ι₀[μ] - ι_ω[ν]` holds if and only
if `j := oneRoadSeqOfFlow T i` satisfies `j(T) = 0`, `i(a,b,t) = i(b,t,ω) = -D^- j(t)`, and
`i(a,t,ω) = 0` (hence `D^- j ≤ 0` on `{1, ..., T}` and `i = oneRoadFlowOfSeq T j`). -/
theorem divFlow_oneRoad_iff {T : ℕ} (hT : 1 ≤ T)
    {i : Edge (depositDigraph oneRoadDigraph T) → ℝ}
    (hi : i ∈ orthant (Edge (depositDigraph oneRoadDigraph T))) :
    divFlow i = depositInitInc T oneRoadMu - depositEndInc T oneRoadNu ↔
      let j := oneRoadSeqOfFlow T i
      j T = 0 ∧ ∀ t : Fin T,
        i (timeEdge oneRoadAB t).toDeposit = -diffBack j (t.val + 1) ∧
        i (depositEdge oneRoadDigraph T 1 t) = -diffBack j (t.val + 1) ∧
        i (depositEdge oneRoadDigraph T 0 t) = 0 := by
  dsimp only; let j := oneRoadSeqOfFlow T i
  have hj0 : j 0 = 1 := oneRoadSeqOfFlow_zero T i
  have hjs : ∀ s : Fin T, j (s.val + 1) = i (timeEdge oneRoadAA s).toDeposit :=
    oneRoadSeqOfFlow_succ T i
  constructor
  · intro hdiv; have hd := divFlow_oneRoad_eval T i
    have hdep0 : ∀ t : Fin T, i (depositEdge oneRoadDigraph T 0 t) = 0 := fun t ↦ by
      have h0w := congr_fun hdiv (0, Sum.inr ()); rw [hd.2.2.2.1] at h0w
      simp only [Pi.sub_apply, depositInitInc_inr, depositEndInc_inr, zero_sub, oneRoadNu_def,
        basisVec_apply_of_ne (by decide : (0 : Fin 2) ≠ 1), neg_zero, neg_eq_zero] at h0w
      exact (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ hi _).mp h0w t (Finset.mem_univ t)
    have hjT : j T = 0 := by
      have hTw := congr_fun hdiv (0, Sum.inl ⟨T, Nat.lt_succ_self T⟩); rw [hd.1] at hTw
      simp only [lt_irrefl, ↓reduceDIte, hT, hdep0 ⟨T - 1, by omega⟩, zero_sub, zero_add,
        Pi.sub_apply, depositInitInc_inl, Fin.ext_iff, Fin.val_zero, Nat.ne_of_gt hT, ↓reduceIte,
        depositEndInc_inl, sub_zero] at hTw
      have h := hjs ⟨T - 1, by omega⟩; simp only [Nat.sub_add_cancel hT] at h; linarith
    have hab : ∀ t : Fin T, i (timeEdge oneRoadAB t).toDeposit = -diffBack j (t.val + 1) :=
      fun t ↦ by
        rw [diffBack_apply, show t.val + 1 - 1 = t.val from rfl, hjs t]
        rcases Nat.eq_zero_or_pos t.val with ht0 | ht_pos
        · have h00 := congr_fun hdiv (0, Sum.inl 0); rw [hd.1 0] at h00
          simp only [Fin.val_zero, show 0 < T by omega, ↓reduceDIte, Nat.not_le_of_lt zero_lt_one,
            add_zero, Pi.sub_apply, depositInitInc_inl, ↓reduceIte, oneRoadMu_def,
            basisVec_apply_self, depositEndInc_inl, sub_zero] at h00
          rw [ht0, hj0, show t = ⟨0, hT⟩ from Fin.ext ht0]; linarith
        · have hts := congr_fun hdiv (0, Sum.inl ⟨t.val, by omega⟩); rw [hd.1] at hts
          simp only [t.isLt, ↓reduceDIte, hdep0 ⟨t.val - 1, by omega⟩, zero_sub,
            Pi.sub_apply, depositInitInc_inl, Fin.ext_iff, Fin.val_zero, ht_pos.ne', ↓reduceIte,
            depositEndInc_inl, sub_zero] at hts
          rw [dite_eq_left (Nat.succ_le_of_lt ht_pos)] at hts
          have hp := hjs ⟨t.val - 1, by omega⟩; simp only [Nat.sub_add_cancel ht_pos] at hp
          rw [show (⟨t.val, t.isLt⟩ : Fin T) = t from Fin.ext rfl] at hts; linarith
    refine ⟨hjT, fun t ↦ ⟨hab t, ?_, hdep0 t⟩⟩
    have h1s := congr_fun hdiv (1, Sum.inl t.succ); rw [hd.2.2.1 t] at h1s
    simp only [Pi.sub_apply, depositInitInc_inl, Fin.succ_ne_zero, ↓reduceIte, depositEndInc_inl,
      sub_zero] at h1s; linarith [hab t]
  · rintro ⟨hjT, hrel⟩
    rw [eq_oneRoadFlowOfSeq_of_rel (fun t ↦ (hjs t).symm)
      (fun t ↦ (hrel t).1) (fun t ↦ (hrel t).2.2) (fun t ↦ (hrel t).2.1)]
    exact divFlow_oneRoadFlowOfSeq hT hj0 hjT

/-- Corollary of `divFlow_oneRoad_iff`: any feasible nonnegative deposit flow `i` induces a
nonnegative, nonincreasing sequence `j = oneRoadSeqOfFlow T i` with `i = oneRoadFlowOfSeq T j`. -/
theorem oneRoadSeqOfFlow_properties {T : ℕ} (hT : 1 ≤ T)
    {i : Edge (depositDigraph oneRoadDigraph T) → ℝ}
    (hi : i ∈ orthant (Edge (depositDigraph oneRoadDigraph T)))
    (hdiv : divFlow i = depositInitInc T oneRoadMu - depositEndInc T oneRoadNu) :
    let j := oneRoadSeqOfFlow T i
    j 0 = 1 ∧ j T = 0 ∧ (∀ t ≤ T, 0 ≤ j t) ∧
      (∀ t ∈ Finset.Icc 1 T, diffBack j t ≤ 0) ∧ i = oneRoadFlowOfSeq T j := by
  dsimp only; obtain ⟨hjT, hrel⟩ := (divFlow_oneRoad_iff hT hi).mp hdiv
  refine ⟨oneRoadSeqOfFlow_zero T i, hjT, fun t ht ↦ ?_, fun t ht ↦ ?_,
    eq_oneRoadFlowOfSeq_of_rel (fun t ↦ (oneRoadSeqOfFlow_succ T i t).symm)
      (fun t ↦ (hrel t).1) (fun t ↦ (hrel t).2.2) (fun t ↦ (hrel t).2.1)⟩
  · rcases Nat.eq_zero_or_pos t with rfl | hpos
    · simp
    · rw [← Nat.sub_add_cancel hpos, oneRoadSeqOfFlow_succ T i ⟨t - 1, by omega⟩]; exact hi _
  · obtain ⟨ht1, _⟩ := Finset.mem_Icc.mp ht
    have hnn := hi (timeEdge oneRoadAB ⟨t - 1, by omega⟩).toDeposit
    rw [(hrel ⟨t - 1, by omega⟩).1, Fin.val_mk, Nat.sub_add_cancel ht1] at hnn; linarith

private lemma depositTimeSumPotential_oneRoadFlowOfSeq (T : ℕ)
    (H : (Edge oneRoadDigraph → ℝ) → ℕ → ℝ) (j : ℕ → ℝ) :
    depositTimeSumPotential T H (oneRoadFlowOfSeq T j) =
      ∑ t ∈ Finset.Icc 1 T, H (oneRoadPair (j t) (-diffBack j t)) t := by
  rw [depositTimeSumPotential_apply,
    ← sum_fin_eq_Icc T fun k ↦ H (oneRoadPair (j k) (-diffBack j k)) k]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [depositTimeSlice_oneRoadFlowOfSeq]

/-- Reduction of the dynamic Beckmann problem on `oneRoadDigraph` to 1D monotone sequence
minimization (lines 2174–2177): for `1 ≤ T`, `i` minimizes `depositTimeSumPotential T H` over
`{i ≥ 0 | divFlow i = ι₀[μ] - ι_ω[ν]}` if and only if `i = oneRoadFlowOfSeq T j` for a sequence
`j` minimizing `∑_{t=1}^T H(j(t), -D^- j(t), t)` over `{j ≥ 0, D^- j ≤ 0, j(0) = 1, j(T) = 0}`. -/
theorem oneRoad_beckmann_iff_monotone_opt {T : ℕ} (hT : 1 ≤ T)
    (H : (Edge oneRoadDigraph → ℝ) → ℕ → ℝ)
    (i : Edge (depositDigraph oneRoadDigraph T) → ℝ) :
    i ∈ BeckmannMinimizers (depositDigraph oneRoadDigraph T)
      {depositInitInc T oneRoadMu - depositEndInc T oneRoadNu} (depositTimeSumPotential T H) ↔
      divFlow i = depositInitInc T oneRoadMu - depositEndInc T oneRoadNu ∧
      i ∈ orthant (Edge (depositDigraph oneRoadDigraph T)) ∧
      let j := oneRoadSeqOfFlow T i
      ∀ k : ℕ → ℝ, k 0 = 1 → k T = 0 → (∀ t ≤ T, 0 ≤ k t) →
        (∀ t ∈ Finset.Icc 1 T, diffBack k t ≤ 0) →
        (∑ t ∈ Finset.Icc 1 T, H (oneRoadPair (j t) (-diffBack j t)) t) ≤
          ∑ t ∈ Finset.Icc 1 T, H (oneRoadPair (k t) (-diffBack k t)) t := by
  rw [mem_beckmannMinimizers_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨hi_orth, hdiv, hmin⟩
    obtain ⟨_, _, _, _, hi_eq⟩ := oneRoadSeqOfFlow_properties hT hi_orth hdiv
    refine ⟨hdiv, hi_orth, fun k hk0 hkT hk_nn hk_mono ↦ ?_⟩
    have hm :=
      hmin ⟨oneRoadFlowOfSeq_mem_orthant hk_nn hk_mono, divFlow_oneRoadFlowOfSeq hT hk0 hkT⟩
    change depositTimeSumPotential T H i ≤ depositTimeSumPotential T H (oneRoadFlowOfSeq T k) at hm
    rwa [hi_eq, depositTimeSumPotential_oneRoadFlowOfSeq, depositTimeSumPotential_oneRoadFlowOfSeq]
      at hm
  · rintro ⟨hdiv, hi_orth, hmin⟩
    obtain ⟨_, _, _, _, hi_eq⟩ := oneRoadSeqOfFlow_properties hT hi_orth hdiv
    refine ⟨hi_orth, hdiv, fun i' ⟨hi'_orth, hi'_div⟩ ↦ ?_⟩
    obtain ⟨hk0, hkT, hk_nn, hk_mono, hi'_eq⟩ :=
      oneRoadSeqOfFlow_properties hT hi'_orth (Set.mem_singleton_iff.mp hi'_div)
    change depositTimeSumPotential T H i ≤ depositTimeSumPotential T H i'
    rw [hi_eq, hi'_eq, depositTimeSumPotential_oneRoadFlowOfSeq,
      depositTimeSumPotential_oneRoadFlowOfSeq]
    exact hmin (oneRoadSeqOfFlow T i') hk0 hkT hk_nn hk_mono

/-! ### 2. Obstacle Problem Equivalence and Constitutive Characterization (Section 5.1.1) -/

/-- Discrete 1D Lagrangian functional `∑_{t=1}^T L(j(t), D^- j(t), t)` for the obstacle problem
(Definition, line 2186). -/
def obstacleFunctional (L : ℝ → ℝ → ℕ → ℝ) (T : ℕ) (j : ℕ → ℝ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T, L (j t) (diffBack j t) t
theorem obstacleFunctional_def (L : ℝ → ℝ → ℕ → ℝ) (T : ℕ) (j : ℕ → ℝ) :
    obstacleFunctional L T j = ∑ t ∈ Finset.Icc 1 T, L (j t) (diffBack j t) t := rfl
@[simp, grind =] theorem obstacleFunctional_apply (L : ℝ → ℝ → ℕ → ℝ) (T : ℕ) (j : ℕ → ℝ) :
    obstacleFunctional L T j = ∑ t ∈ Finset.Icc 1 T, L (j t) (diffBack j t) t := rfl

/-- Solution set `OP^T(j₀, j_T, L)` of the discrete obstacle problem on `{0, ..., T}`
(Definition, lines 2183–2188). -/
def ObstacleMinimizers (L : ℝ → ℝ → ℕ → ℝ) (T : ℕ) (j₀ jT : ℝ) : Set (ℕ → ℝ) :=
  {j | (∀ t ≤ T, 0 ≤ j t) ∧ j 0 = j₀ ∧ j T = jT ∧ ∀ k : ℕ → ℝ,
    (∀ t ≤ T, 0 ≤ k t) → k 0 = j₀ → k T = jT → obstacleFunctional L T j ≤ obstacleFunctional L T k}
theorem obstacleMinimizers_def (L : ℝ → ℝ → ℕ → ℝ) (T : ℕ) (j₀ jT : ℝ) :
    ObstacleMinimizers L T j₀ jT = {j | (∀ t ≤ T, 0 ≤ j t) ∧ j 0 = j₀ ∧ j T = jT ∧
      ∀ k : ℕ → ℝ, (∀ t ≤ T, 0 ≤ k t) → k 0 = j₀ → k T = jT →
        obstacleFunctional L T j ≤ obstacleFunctional L T k} := rfl
@[simp, grind =] theorem mem_obstacleMinimizers_iff {L : ℝ → ℝ → ℕ → ℝ} {T : ℕ} {j₀ jT : ℝ}
    {j : ℕ → ℝ} :
    j ∈ ObstacleMinimizers L T j₀ jT ↔ (∀ t ≤ T, 0 ≤ j t) ∧ j 0 = j₀ ∧ j T = jT ∧
      ∀ k : ℕ → ℝ, (∀ t ≤ T, 0 ≤ k t) → k 0 = j₀ → k T = jT →
        obstacleFunctional L T j ≤ obstacleFunctional L T k := Iff.rfl

private noncomputable def lemObsCounterPot (i : Edge oneRoadDigraph → ℝ) (_ : ℕ) : ℝ :=
  if i oneRoadAB = 0 then (if 2 ≤ i oneRoadAA then -100 else 0) else i oneRoadAB + 1

private lemma obstacleFunctional_three (L : ℝ → ℝ → ℕ → ℝ) (k : ℕ → ℝ) :
    obstacleFunctional L 3 k =
      L (k 1) (k 1 - k 0) 1 + L (k 2) (k 2 - k 1) 2 + L (k 3) (k 3 - k 2) 3 := by
  rw [obstacleFunctional_apply, show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide]
  simp [diffBack_apply]; ring

/-- Counterexample to literal Lemma `\label{lem:obs}` (line 2198 of `arXiv:2503.21039v1`) when
`H(·, t)` is not required to be continuous on `orthant (Edge oneRoadDigraph)`: the potential
`H(a, b) = -100` for `b = 0, a ≥ 2`, `0` for `b = 0, a < 2`, and `b + 1` for `b > 0` satisfies
`H(i + h) > H(i)` for all `i, h ≥ 0` with `h_{ab} > 0`, yet for `T = 3`, `j* = (1, 2, 2, 0)` belongs
to `OP^3(1, 0, L)`, fails `D^- j* ≤ 0` (`D^- j*(1) = 1 > 0`), and achieves strictly smaller energy
than every feasible Beckmann flow. -/
theorem lem_obs_discontinuous_counterexample :
    ∃ (H : (Edge oneRoadDigraph → ℝ) → ℕ → ℝ) (jStar : ℕ → ℝ),
      (∀ t : ℕ, ∀ i h : Edge oneRoadDigraph → ℝ, i ∈ orthant (Edge oneRoadDigraph) →
        h ∈ orthant (Edge oneRoadDigraph) → 0 < h oneRoadAB → H i t < H (i + h) t) ∧
      jStar ∈ ObstacleMinimizers (fun j dj t ↦ H (oneRoadPair j |dj|) t) 3 1 0 ∧
      0 < diffBack jStar 1 ∧ ∀ i : Edge (depositDigraph oneRoadDigraph 3) → ℝ,
        i ∈ orthant (Edge (depositDigraph oneRoadDigraph 3)) →
        divFlow i = depositInitInc 3 oneRoadMu - depositEndInc 3 oneRoadNu →
        obstacleFunctional (fun j dj t ↦ H (oneRoadPair j |dj|) t) 3 jStar <
          depositTimeSumPotential 3 H i := by
  let L : ℝ → ℝ → ℕ → ℝ := fun j dj t ↦ lemObsCounterPot (oneRoadPair j |dj|) t
  let jStar : ℕ → ℝ := fun t ↦ if t = 0 then 1 else if t ≤ 2 then 2 else 0
  have hval : obstacleFunctional L 3 jStar = -95 := by
    rw [obstacleFunctional_three]; norm_num [L, lemObsCounterPot, jStar]
  have hnn_b : ∀ a b t, (a < 2 ∨ b ≠ 0) → 0 ≤ lemObsCounterPot (oneRoadPair a |b|) t := by
    intro a b t h; simp only [lemObsCounterPot, oneRoadPair_aa, oneRoadPair_ab, abs_eq_zero]
    split_ifs with hb ha
    · exact absurd ha (not_le.mpr (h.resolve_right fun hne ↦ hne hb))
    · rfl
    · linarith [abs_nonneg b]
  refine ⟨lemObsCounterPot, jStar, fun _ i h hi _ hp ↦ ?_, ?_,
    by norm_num [diffBack_apply, jStar], ?_⟩
  · simp only [lemObsCounterPot, Pi.add_apply]
    have hpos_ab : i oneRoadAB + h oneRoadAB ≠ 0 := by linarith [hi oneRoadAB]
    rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hpos_ab]; split_ifs <;> linarith [hi oneRoadAB]
  · refine ⟨fun t _ ↦ by dsimp only [jStar]; split_ifs <;> norm_num, by simp [jStar],
      by simp [jStar], fun k _ hk0 hk3 ↦ ?_⟩
    rw [hval, obstacleFunctional_three, hk0, hk3]
    by_cases hmid : k 2 - k 1 = 0 ∧ 2 ≤ k 2
    · have h1 : L (k 1) (k 1 - 1) 1 = k 1 := by
        simp only [L, lemObsCounterPot, oneRoadPair_ab, abs_eq_zero]
        rw [ite_eq_right_iff.mpr fun h ↦ by linarith [hmid.2],
          abs_of_pos (by linarith [hmid.2])]; ring
      have h3 : L 0 (0 - k 2) 3 = k 2 + 1 := by
        simp only [L, lemObsCounterPot, oneRoadPair_ab, abs_eq_zero, zero_sub, abs_neg]
        rw [ite_eq_right_iff.mpr fun h ↦ by linarith [hmid.2], abs_of_pos (by linarith [hmid.2])]
      have h2 : -100 ≤ L (k 2) (k 2 - k 1) 2 := by
        simp only [L, lemObsCounterPot, oneRoadPair_ab]
        split_ifs <;> linarith [abs_nonneg (k 2 - k 1)]
      linarith [hmid.2]
    · have h1 := hnn_b (k 1) (k 1 - 1) 1
        (if h0 : k 1 = 1 then Or.inl (by linarith) else Or.inr (sub_ne_zero.mpr h0))
      have h2 := hnn_b (k 2) (k 2 - k 1) 2
        (if ha : k 2 < 2 then Or.inl ha else Or.inr fun h0 ↦ hmid ⟨h0, not_lt.mp ha⟩)
      linarith [hnn_b 0 (0 - k 2) 3 (Or.inl (by norm_num))]
  · intro i hi hdiv
    obtain ⟨hj0, hj3, hj_nn, hj_mono, hi_eq⟩ := oneRoadSeqOfFlow_properties (by omega) hi hdiv
    set k := oneRoadSeqOfFlow 3 i
    rw [hval, hi_eq, depositTimeSumPotential_oneRoadFlowOfSeq,
      show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, diffBack_apply, hj0, hj3]
    have hle1 : diffBack k 1 ≤ 0 := hj_mono 1 (by decide)
    have hle2 : diffBack k 2 ≤ 0 := hj_mono 2 (by decide)
    simp only [diffBack_apply, hj0] at hle1; simp only [diffBack_apply] at hle2
    have hnn1 := hnn_b (k 1) (k 1 - 1) 1 (Or.inl (by linarith))
    have hnn2 := hnn_b (k 2) (k 2 - k 1) 2 (Or.inl (by linarith))
    have hnn3 := hnn_b 0 (0 - k 2) 3 (Or.inl (by norm_num))
    rw [abs_of_nonpos hle1] at hnn1
    rw [abs_of_nonpos hle2] at hnn2
    rw [abs_of_nonpos (by linarith [hj_nn 2 (by omega)] : 0 - k 2 ≤ 0)] at hnn3; linarith

private lemma oneRoad_mono_orthant {T : ℕ} {H : (Edge oneRoadDigraph → ℝ) → ℕ → ℝ}
    (hcont : ∀ t ∈ Finset.Icc 1 T, ContinuousOn (fun i ↦ H i t) (orthant (Edge oneRoadDigraph)))
    (hstrict : ∀ t ∈ Finset.Icc 1 T, ∀ i h : Edge oneRoadDigraph → ℝ,
      i ∈ orthant (Edge oneRoadDigraph) → h ∈ orthant (Edge oneRoadDigraph) →
      0 < h oneRoadAB → H i t < H (i + h) t)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T) {x y : Edge oneRoadDigraph → ℝ}
    (hx : x ∈ orthant (Edge oneRoadDigraph)) (hy : y ∈ orthant (Edge oneRoadDigraph)) :
    H x t ≤ H (x + y) t := by
  by_contra hlt; push Not at hlt
  let γ : ℝ → Edge oneRoadDigraph → ℝ := fun δ ↦ x + y + oneRoadPair 0 δ
  have hγ0 : γ 0 = x + y := by ext e; simp [γ, oneRoadPair]
  have hγ_c : Continuous γ := continuous_pi fun e ↦ by
    rcases oneRoad_edge_cases e with rfl | rfl
    · simp only [γ, Pi.add_apply, oneRoadPair_aa]; exact continuous_const
    · simp only [γ, Pi.add_apply, oneRoadPair_ab]; exact continuous_const.add continuous_id
  have hca : ContinuousWithinAt (fun δ ↦ H (γ δ) t) (Set.Ici (0 : ℝ)) 0 :=
    ((hcont t ht).continuousWithinAt (by rw [hγ0]; exact fun e ↦ add_nonneg (hx e) (hy e))).comp
      hγ_c.continuousWithinAt fun δ hδ e ↦ by
        rcases oneRoad_edge_cases e with rfl | rfl <;>
          · simp [γ]; linarith [hx oneRoadAA, hy oneRoadAA, hx oneRoadAB, hy oneRoadAB,
              Set.mem_Ici.mp hδ]
  rcases Metric.mem_nhdsWithin_iff.mp (hca.eventually (Iio_mem_nhds (by simpa [hγ0] using hlt)))
    with ⟨r, hr_pos, hr_sub⟩
  have hlt_r := hr_sub ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (div_pos hr_pos two_pos)]
    exact half_lt_self hr_pos, Set.mem_Ici.mpr (by linarith)⟩
  have hgt_r := hstrict t ht x (y + oneRoadPair 0 (r / 2)) hx (fun e ↦ by
    dsimp only [Pi.add_apply, oneRoadPair]; split_ifs <;> linarith [hy e])
    (by simp only [Pi.add_apply, oneRoadPair_ab]; linarith [hy oneRoadAB])
  rw [← add_assoc] at hgt_r; exact (lt_trans hlt_r hgt_r).false

private lemma oneRoad_mono_pair {T : ℕ} {H : (Edge oneRoadDigraph → ℝ) → ℕ → ℝ}
    (hcont : ∀ t ∈ Finset.Icc 1 T, ContinuousOn (fun i ↦ H i t) (orthant (Edge oneRoadDigraph)))
    (hstrict : ∀ t ∈ Finset.Icc 1 T, ∀ i h : Edge oneRoadDigraph → ℝ,
      i ∈ orthant (Edge oneRoadDigraph) → h ∈ orthant (Edge oneRoadDigraph) →
      0 < h oneRoadAB → H i t < H (i + h) t)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T) {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a₂) (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) :
    H (oneRoadPair a₁ b₁) t ≤ H (oneRoadPair a₂ b₂) t := by
  rw [show oneRoadPair a₂ b₂ = oneRoadPair a₁ b₁ + oneRoadPair (a₂ - a₁) (b₂ - b₁) by
    ext e; rcases oneRoad_edge_cases e with rfl | rfl <;> simp]
  exact oneRoad_mono_orthant hcont hstrict ht (oneRoadPair_mem_orthant_iff.mpr ⟨ha₁, hb₁⟩)
    (oneRoadPair_mem_orthant_iff.mpr ⟨sub_nonneg.mpr ha, sub_nonneg.mpr hb⟩)

private lemma oneRoad_strict_pair {T : ℕ} {H : (Edge oneRoadDigraph → ℝ) → ℕ → ℝ}
    (hstrict : ∀ t ∈ Finset.Icc 1 T, ∀ i h : Edge oneRoadDigraph → ℝ,
      i ∈ orthant (Edge oneRoadDigraph) → h ∈ orthant (Edge oneRoadDigraph) →
      0 < h oneRoadAB → H i t < H (i + h) t)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 T) {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a₂) (hb₁ : 0 ≤ b₁) (hb : b₁ < b₂) :
    H (oneRoadPair a₁ b₁) t < H (oneRoadPair a₂ b₂) t := by
  rw [show oneRoadPair a₂ b₂ = oneRoadPair a₁ b₁ + oneRoadPair (a₂ - a₁) (b₂ - b₁) by
    ext e; rcases oneRoad_edge_cases e with rfl | rfl <;> simp]
  exact hstrict t ht _ _ (oneRoadPair_mem_orthant_iff.mpr ⟨ha₁, hb₁⟩)
    (oneRoadPair_mem_orthant_iff.mpr ⟨sub_nonneg.mpr ha, by linarith⟩) (by simpa using by linarith)

/-- Repaired Lemma `\label{lem:obs}` (lines 2204–2222): when `H(·, t)` is continuous on
`orthant (Edge oneRoadDigraph)` and strictly increasing in the `(a, b)` coordinate, every minimizer
`j* ∈ OP^T(1, 0, L)` (`L(j, dj, t) = H(j, |dj|, t)`) satisfies `D^- j* ≤ 0` on `{1, ..., T}`
(proved by lowering an interior local maximum plateau `[t₁, t₂]`). -/
theorem oneRoad_obstacle_nonincreasing {T : ℕ} (_hT : 1 ≤ T)
    {H : (Edge oneRoadDigraph → ℝ) → ℕ → ℝ}
    (hcont : ∀ t ∈ Finset.Icc 1 T, ContinuousOn (fun i ↦ H i t) (orthant (Edge oneRoadDigraph)))
    (hstrict : ∀ t ∈ Finset.Icc 1 T, ∀ i h : Edge oneRoadDigraph → ℝ,
      i ∈ orthant (Edge oneRoadDigraph) → h ∈ orthant (Edge oneRoadDigraph) →
      0 < h oneRoadAB → H i t < H (i + h) t)
    {jStar : ℕ → ℝ}
    (hj : jStar ∈ ObstacleMinimizers (fun j dj t ↦ H (oneRoadPair j |dj|) t) T 1 0) :
    ∀ t ∈ Finset.Icc 1 T, diffBack jStar t ≤ 0 := by
  classical
  obtain ⟨hj_nn, hj0, hjT, hj_min⟩ := mem_obstacleMinimizers_iff.mp hj
  by_contra hnot; push Not at hnot; obtain ⟨tp, htp_mem, htp⟩ := hnot
  obtain ⟨htp1, htpT⟩ := Finset.mem_Icc.mp htp_mem
  have hprev_nn := hj_nn (tp - 1) (by omega)
  have hgt_prev : jStar (tp - 1) < jStar tp := by rw [diffBack_apply] at htp; linarith
  let A := (Finset.Icc tp T).filter (fun s ↦ jStar s ≤ jStar (tp - 1))
  have hT_A : T ∈ A :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨htpT, le_rfl⟩, hjT.symm ▸ hprev_nn⟩
  let b := A.min' ⟨T, hT_A⟩
  have hb_mem := Finset.mem_filter.mp (Finset.min'_mem A ⟨T, hT_A⟩)
  have hb_b := Finset.mem_Icc.mp hb_mem.1
  have hb_gt : tp < b := lt_of_le_of_ne hb_b.1 fun heq ↦ by
    have := hb_mem.2; change jStar b ≤ jStar (tp - 1) at this; rw [← heq] at this; linarith
  let W := Finset.Icc tp (b - 1)
  obtain ⟨tm, htm_W, htm_ge⟩ :=
    Finset.exists_max_image W jStar ⟨tp, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  set M := jStar tm
  have hM_gt : jStar (tp - 1) < M :=
    lt_of_lt_of_le hgt_prev (htm_ge tp (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
  let P₁ := W.filter (fun s ↦ jStar s = M)
  let t₁ := P₁.min' ⟨tm, Finset.mem_filter.mpr ⟨htm_W, rfl⟩⟩
  have ht₁_mem := Finset.mem_filter.mp (Finset.min'_mem P₁ ⟨tm, Finset.mem_filter.mpr ⟨htm_W, rfl⟩⟩)
  have ht₁_W := Finset.mem_Icc.mp ht₁_mem.1
  let P₂ := (Finset.Icc (t₁ + 1) b).filter (fun s ↦ jStar s < M)
  have hb_P₂ : b ∈ P₂ :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, lt_of_le_of_lt hb_mem.2 hM_gt⟩
  let r_end := P₂.min' ⟨b, hb_P₂⟩
  have hr_mem := Finset.mem_filter.mp (Finset.min'_mem P₂ ⟨b, hb_P₂⟩)
  have hr_b := Finset.mem_Icc.mp hr_mem.1
  let t₂ := r_end - 1
  have hplat : ∀ {s}, t₁ ≤ s → s ≤ t₂ → jStar s = M := fun hs1 hs2 ↦ by
    rcases eq_or_lt_of_le hs1 with rfl | _
    · exact ht₁_mem.2
    · refine le_antisymm (htm_ge _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) ?_
      by_contra hlt_M; push Not at hlt_M
      have := Finset.min'_le P₂ _ (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hlt_M⟩); omega
  have hleft_lt : jStar (t₁ - 1) < M := by
    rcases eq_or_lt_of_le ht₁_W.1 with heq | _
    · change tp = t₁ at heq; rw [← heq]; exact hM_gt
    · have hmW : t₁ - 1 ∈ W := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      refine lt_of_le_of_ne (htm_ge _ hmW) fun heq ↦ ?_
      have := Finset.min'_le P₁ _ (Finset.mem_filter.mpr ⟨hmW, heq⟩); omega
  have hright_lt : jStar (t₂ + 1) < M := by rw [show t₂ + 1 = r_end by omega]; exact hr_mem.2
  let ε₀ := min (M / 2) (min (M - jStar (t₁ - 1)) (M - jStar (t₂ + 1)))
  have hε₀ : 0 < ε₀ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hε_d₁ : ε₀ ≤ M - jStar (t₁ - 1) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε_d₂ : ε₀ ≤ M - jStar (t₂ + 1) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hε_M : ε₀ ≤ M / 2 := min_le_left _ _
  let jC : ℕ → ℝ := fun t ↦ if t₁ ≤ t ∧ t ≤ t₂ then jStar t - ε₀ else jStar t
  have hjc_in : ∀ {t}, t₁ ≤ t → t ≤ t₂ → jC t = M - ε₀ := fun h1 h2 ↦ by
    dsimp only [jC]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h2⟩ h, hplat h1 h2]
  have hjc_out : ∀ {t}, ¬(t₁ ≤ t ∧ t ≤ t₂) → jC t = jStar t :=
    fun h ↦ ite_eq_right_iff.mpr fun h' ↦ absurd h' h
  have hmin_le := hj_min jC (fun t ht ↦ by
    dsimp only [jC]; split_ifs with h
    · rw [hplat h.1 h.2]; linarith
    · exact hj_nn t ht) (by rw [hjc_out (by omega), hj0]) (by rw [hjc_out (by omega), hjT])
  have hstrict_t1 : H (oneRoadPair (jC t₁) |diffBack jC t₁|) t₁ <
      H (oneRoadPair (jStar t₁) |diffBack jStar t₁|) t₁ := by
    rw [hjc_in le_rfl (by omega), diffBack_apply, hjc_in le_rfl (by omega), hjc_out (by omega),
      diffBack_apply, hplat le_rfl (by omega), abs_of_nonneg (by linarith),
      abs_of_pos (by linarith)]
    exact oneRoad_strict_pair hstrict (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (by linarith) (by linarith) (by linarith) (by linarith)
  have hterm_le : ∀ t ∈ Finset.Icc 1 T, H (oneRoadPair (jC t) |diffBack jC t|) t ≤
      H (oneRoadPair (jStar t) |diffBack jStar t|) t := fun t ht ↦ by
    rcases lt_trichotomy t t₁ with hlt | rfl | hgt
    · rw [hjc_out (by omega), diffBack_apply, diffBack_apply,
        hjc_out (by omega), hjc_out (by omega)]
    · exact hstrict_t1.le
    · rcases le_or_gt t t₂ with hle2 | hgt2
      · rw [hjc_in hgt.le hle2, diffBack_apply, hjc_in hgt.le hle2, hjc_in (by omega) (by omega),
          sub_self, abs_zero, hplat hgt.le hle2, diffBack_apply, hplat hgt.le hle2,
          hplat (by omega) (by omega), sub_self, abs_zero]
        exact oneRoad_mono_pair hcont hstrict ht (by linarith) (by linarith) le_rfl le_rfl
      · by_cases h_t2 : t = t₂ + 1
        · subst h_t2
          rw [hjc_out (by omega), diffBack_apply, Nat.add_sub_cancel, hjc_out (by omega),
            hjc_in (by omega) le_rfl, diffBack_apply, Nat.add_sub_cancel, hplat (by omega) le_rfl,
            abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          exact (oneRoad_strict_pair hstrict ht (hj_nn (t₂ + 1) (by omega)) le_rfl
            (by linarith) (by linarith)).le
        · rw [hjc_out (by omega), diffBack_apply, diffBack_apply,
            hjc_out (by omega), hjc_out (by omega)]
  have hsum_lt :=
    Finset.sum_lt_sum hterm_le ⟨t₁, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hstrict_t1⟩
  rw [obstacleFunctional_apply, obstacleFunctional_apply] at hmin_le
  exact (lt_of_lt_of_le hsum_lt hmin_le).false

/-- Repaired Lemma `\label{lem:obs}` (Section 5.1.1, lines 2197–2202): under `1 ≤ T`, continuity of
`H(·, t)` on `orthant (Edge oneRoadDigraph)`, and strict monotonicity along `(a, b)`, a deposit
flow `i` solves the dynamic Beckmann problem if and only if it satisfies the divergence and
nonnegativity constraints and `oneRoadSeqOfFlow T i` solves `OP^T(1, 0, L)` with
`L(j, dj, t) = H(j, |dj|, t)`. -/
theorem oneRoad_beckmann_iff_obstacle {T : ℕ} (hT : 1 ≤ T)
    {H : (Edge oneRoadDigraph → ℝ) → ℕ → ℝ}
    (hcont : ∀ t ∈ Finset.Icc 1 T, ContinuousOn (fun i ↦ H i t) (orthant (Edge oneRoadDigraph)))
    (hstrict : ∀ t ∈ Finset.Icc 1 T, ∀ i h : Edge oneRoadDigraph → ℝ,
      i ∈ orthant (Edge oneRoadDigraph) → h ∈ orthant (Edge oneRoadDigraph) →
      0 < h oneRoadAB → H i t < H (i + h) t)
    (i : Edge (depositDigraph oneRoadDigraph T) → ℝ) :
    i ∈ BeckmannMinimizers (depositDigraph oneRoadDigraph T)
      {depositInitInc T oneRoadMu - depositEndInc T oneRoadNu} (depositTimeSumPotential T H) ↔
      divFlow i = depositInitInc T oneRoadMu - depositEndInc T oneRoadNu ∧
      i ∈ orthant (Edge (depositDigraph oneRoadDigraph T)) ∧
      oneRoadSeqOfFlow T i ∈ ObstacleMinimizers (fun j dj t ↦ H (oneRoadPair j |dj|) t) T 1 0 := by
  let L : ℝ → ℝ → ℕ → ℝ := fun j dj t ↦ H (oneRoadPair j |dj|) t
  have heq_mono : ∀ k : ℕ → ℝ, (∀ t ∈ Finset.Icc 1 T, diffBack k t ≤ 0) →
      obstacleFunctional L T k = ∑ t ∈ Finset.Icc 1 T, H (oneRoadPair (k t) (-diffBack k t)) t :=
    fun k hk ↦ Finset.sum_congr rfl fun t ht ↦ by dsimp only [L]; rw [abs_of_nonpos (hk t ht)]
  rw [oneRoad_beckmann_iff_monotone_opt hT H i]; constructor
  · rintro ⟨hdiv, hi_orth, hmin_mono⟩
    obtain ⟨hj0, hjT, hj_nn, hj_mono, _⟩ := oneRoadSeqOfFlow_properties hT hi_orth hdiv
    refine ⟨hdiv, hi_orth, hj_nn, hj0, hjT, fun k hk_nn hk0 hkT ↦ ?_⟩
    let kMono : ℕ → ℝ := Nat.rec (k 0) fun s prev ↦ min prev (k (s + 1))
    have hkM_b : ∀ t ≤ T, 0 ≤ kMono t ∧ kMono t ≤ k t := fun t ht ↦ by
      induction t with
      | zero => simp [kMono, hk0]
      | succ s ih => exact ⟨le_min (ih (by omega)).1 (hk_nn (s + 1) ht), min_le_right _ _⟩
    have hkM_T : kMono T = 0 := le_antisymm ((hkM_b T le_rfl).2.trans_eq hkT) (hkM_b T le_rfl).1
    have hkM_mono : ∀ t ∈ Finset.Icc 1 T, diffBack kMono t ≤ 0 := fun t ht ↦ by
      obtain ⟨ht1, _⟩ := Finset.mem_Icc.mp ht
      rw [← Nat.sub_add_cancel ht1, diffBack_succ, diffFwd_apply]
      exact sub_nonpos.mpr (min_le_left _ _)
    have hkM_le : obstacleFunctional L T kMono ≤ obstacleFunctional L T k :=
      Finset.sum_le_sum fun t ht ↦ oneRoad_mono_pair hcont hstrict ht
        (hkM_b t (Finset.mem_Icc.mp ht).2).1 (hkM_b t (Finset.mem_Icc.mp ht).2).2 (abs_nonneg _)
        (by
          obtain ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht
          obtain ⟨s, rfl⟩ : ∃ s, s + 1 = t := ⟨t - 1, Nat.sub_add_cancel ht1⟩
          rw [diffBack_succ, diffFwd_apply, diffBack_succ, diffFwd_apply]
          change |min (kMono s) (k (s + 1)) - kMono s| ≤ _
          rcases le_or_gt (kMono s) (k (s + 1)) with hle | hgt
          · rw [min_eq_left hle, sub_self, abs_zero]; exact abs_nonneg _
          · rw [min_eq_right hgt.le, abs_of_neg (by linarith), neg_sub,
              abs_of_nonpos (show k (s + 1) - k s ≤ 0 by linarith [(hkM_b s (by omega)).2])]
            linarith [(hkM_b s (by omega)).2])
    rw [heq_mono (oneRoadSeqOfFlow T i) hj_mono]
    exact (hmin_mono kMono hk0 hkM_T (fun t ht ↦ (hkM_b t ht).1) hkM_mono).trans
      ((heq_mono kMono hkM_mono).symm.trans_le hkM_le)
  · rintro ⟨hdiv, hi_orth, hj_obs⟩
    obtain ⟨_, _, _, hj_mono, _⟩ := oneRoadSeqOfFlow_properties hT hi_orth hdiv
    obtain ⟨_, _, _, hj_min⟩ := mem_obstacleMinimizers_iff.mp hj_obs
    refine ⟨hdiv, hi_orth, fun k hk0 hkT hk_nn hk_mono ↦ ?_⟩
    rw [← heq_mono (oneRoadSeqOfFlow T i) hj_mono, ← heq_mono k hk_mono]
    exact hj_min k hk_nn hk0 hkT

/-- Lemma `\label{lem:obs2}` (Section 5.1.1, lines 2243–2274): if `L(j, dj, t)` is even in `dj`
with nonnegative quadrant partial derivatives `dLj, dLdj` satisfying `0 < dLj + dLdj` on
`{0 < dj}`, and `j : ℕ → ℝ` (`j ≥ 0` on `{0, ..., T}`, `j(T) = 0`) solves the obstacle equation
`min (j t) (-D^+[signedDdj] + dLj) = 0` on `{1, ..., T - 1}` (with odd extension
`signedDdj(j, dj, t) = -dLdj(j, -dj, t)` for `dj ≤ 0`), then `D^- j ≤ 0` on `{1, ..., T}`. -/
theorem obstacle_eq_nonincreasing {T : ℕ} (hT : 1 ≤ T) (dLj dLdj : ℝ → ℝ → ℕ → ℝ)
    (hnonneg : ∀ t ∈ Finset.Icc 1 T, ∀ x dx : ℝ, 0 ≤ x → 0 ≤ dx →
      0 ≤ dLj x dx t ∧ 0 ≤ dLdj x dx t)
    (hstrict : ∀ t ∈ Finset.Icc 1 T, ∀ x dx : ℝ, 0 ≤ x → 0 < dx → 0 < dLj x dx t + dLdj x dx t)
    {j : ℕ → ℝ} (hj_nn : ∀ t ≤ T, 0 ≤ j t) (hjT : j T = 0)
    (heq : ∀ t ∈ Finset.Icc 1 (T - 1),
      let signedDdj := fun x dx s ↦ if dx ≤ 0 then -dLdj x (-dx) s else dLdj x dx s
      min (j t) (-diffFwd (fun s ↦ signedDdj (j s) (diffBack j s) s) t +
        dLj (j t) (diffBack j t) t) = 0) :
    ∀ t ∈ Finset.Icc 1 T, diffBack j t ≤ 0 := by
  classical
  by_contra hnot; push Not at hnot; obtain ⟨tp, htp_mem, htp⟩ := hnot
  let S := (Finset.Icc 1 T).filter (fun s ↦ 0 < diffBack j s)
  let t₀ := S.max' ⟨tp, Finset.mem_filter.mpr ⟨htp_mem, htp⟩⟩
  have ht₀_mem :=
    Finset.mem_filter.mp (Finset.max'_mem S ⟨tp, Finset.mem_filter.mpr ⟨htp_mem, htp⟩⟩)
  have ht₀_b := Finset.mem_Icc.mp ht₀_mem.1
  have ht₀_lt : t₀ < T := lt_of_le_of_ne ht₀_b.2 fun h ↦ by
    have hp := ht₀_mem.2; change 0 < diffBack j t₀ at hp
    rw [h, diffBack_apply, hjT] at hp; linarith [hj_nn (T - 1) (by omega)]
  have ht₀_next : diffBack j (t₀ + 1) ≤ 0 := by
    by_contra hgt; push Not at hgt
    have := Finset.le_max' S (t₀ + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hgt⟩); omega
  have hj_t₀ : 0 < j t₀ := by
    have := ht₀_mem.2; rw [diffBack_apply] at this; linarith [hj_nn (t₀ - 1) (by omega)]
  have heq_t₀ := heq t₀ (Finset.mem_Icc.mpr ⟨ht₀_b.1, by omega⟩); dsimp only at heq_t₀
  have hrhs_eq : -diffFwd (fun s ↦ if diffBack j s ≤ 0 then -dLdj (j s) (-diffBack j s) s
      else dLdj (j s) (diffBack j s) s) t₀ + dLj (j t₀) (diffBack j t₀) t₀ = 0 := by
    rcases min_eq_iff.mp heq_t₀ with ⟨h0, _⟩ | ⟨h0, _⟩ <;> linarith
  rw [diffFwd_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht₀_next h,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt ht₀_mem.2)] at hrhs_eq
  linarith [(hnonneg (t₀ + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (j (t₀ + 1)) (-diffBack j (t₀ + 1)) (hj_nn (t₀ + 1) (by omega)) (by linarith)).2,
    hstrict t₀ ht₀_mem.1 (j t₀) (diffBack j t₀) hj_t₀.le ht₀_mem.2]

private lemma obstacle_eq_signedDdj_of_nonpos {H : (Edge oneRoadDigraph → ℝ) → ℕ → ℝ}
    {j : ℕ → ℝ} {T : ℕ} (hmono : ∀ t ∈ Finset.Icc 1 T, diffBack j t ≤ 0)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 (T - 1)) :
    -(diffFwd (fun s ↦ if diffBack j s ≤ 0 then
        -gradWithin (fun m ↦ H m s) (oneRoadPair (j s) (-diffBack j s)) oneRoadAB
      else gradWithin (fun m ↦ H m s) (oneRoadPair (j s) (diffBack j s)) oneRoadAB) t) =
      gradWithin (fun m ↦ H m (t + 1)) (oneRoadPair (j (t + 1)) (-diffBack j (t + 1))) oneRoadAB -
        gradWithin (fun m ↦ H m t) (oneRoadPair (j t) (-diffBack j t)) oneRoadAB := by
  obtain ⟨ht1, _⟩ := Finset.mem_Icc.mp ht
  rw [diffFwd_apply, ite_eq_left_iff.mpr fun h ↦ absurd (hmono (t + 1)
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) h,
    ite_eq_left_iff.mpr fun h ↦ absurd (hmono t (Finset.mem_Icc.mpr ⟨ht1, by omega⟩)) h]; ring

private lemma gradWithin_oneRoad_toDeposit {T : ℕ} {H : (Edge oneRoadDigraph → ℝ) → ℕ → ℝ}
    (hH : ∀ t ∈ Finset.Icc 1 T, ContDiffOn ℝ 1 (fun k ↦ H k t) (orthant (Edge oneRoadDigraph)))
    {j : ℕ → ℝ} (hj_nn : ∀ t ≤ T, 0 ≤ j t) (hmono : ∀ t ∈ Finset.Icc 1 T, diffBack j t ≤ 0)
    (e₀ : Edge oneRoadDigraph) (t : Fin T) :
    gradWithin (depositTimeSumPotential T H) (oneRoadFlowOfSeq T j) (timeEdge e₀ t).toDeposit =
      gradWithin (fun m ↦ H m (t.val + 1))
        (oneRoadPair (j (t.val + 1)) (-diffBack j (t.val + 1))) e₀ := by
  rw [gradWithin_depositTimeSumPotential_toDeposit T
    (fun s ↦ hH (s.val + 1) (Finset.mem_Icc.mpr ⟨by omega, s.isLt⟩))
    (oneRoadFlowOfSeq_mem_orthant hj_nn hmono) e₀ t, depositTimeSlice_oneRoadFlowOfSeq]

private lemma gradWithin_oneRoad_depositEdge {T : ℕ} {H : (Edge oneRoadDigraph → ℝ) → ℕ → ℝ}
    (hH : ∀ t ∈ Finset.Icc 1 T, ContDiffOn ℝ 1 (fun k ↦ H k t) (orthant (Edge oneRoadDigraph)))
    {j : ℕ → ℝ} (hj_nn : ∀ t ≤ T, 0 ≤ j t) (hmono : ∀ t ∈ Finset.Icc 1 T, diffBack j t ≤ 0)
    (x : Fin 2) (t : Fin T) :
    gradWithin (depositTimeSumPotential T H) (oneRoadFlowOfSeq T j)
      (depositEdge oneRoadDigraph T x t) = 0 :=
  gradWithin_depositTimeSumPotential_depositEdge T
    (fun s ↦ hH (s.val + 1) (Finset.mem_Icc.mpr ⟨by omega, s.isLt⟩))
    (oneRoadFlowOfSeq_mem_orthant hj_nn hmono) x t

private lemma gradNode_oneRoad_aa {T : ℕ} (u : Fin 2 × (Fin (T + 1) ⊕ Unit) → ℝ) (t : Fin T) :
    gradNode u (timeEdge oneRoadAA t).toDeposit =
      u (0, Sum.inl t.succ) - u (0, Sum.inl t.castSucc) :=
  rfl

private lemma gradNode_oneRoad_ab {T : ℕ} (u : Fin 2 × (Fin (T + 1) ⊕ Unit) → ℝ) (t : Fin T) :
    gradNode u (timeEdge oneRoadAB t).toDeposit =
      u (1, Sum.inl t.succ) - u (0, Sum.inl t.castSucc) :=
  rfl

private lemma gradNode_oneRoad_dep {T : ℕ} (u : Fin 2 × (Fin (T + 1) ⊕ Unit) → ℝ) (x : Fin 2)
    (t : Fin T) :
    gradNode u (depositEdge oneRoadDigraph T x t) = u (x, Sum.inr ()) - u (x, Sum.inl t.succ) :=
  rfl

/-- Forward direction of Lemma `\label{lem:obs3}` (lines 2289–2328): under `1 ≤ T`, `C¹`
regularity and componentwise monotonicity of `H(·, t)` on the orthant with
`∂_{aa} H + ∂_{ab} H > 0` on `{i_{ab} > 0}`, any nonnegative sequence `j` (`j(T) = 0`) solving
the obstacle equation on `{1, ..., T - 1}` yields a constitutive multiplier `u` for
`oneRoadFlowOfSeq T j`. -/
theorem obstacle_eq_implies_constitutive {T : ℕ} (hT : 1 ≤ T)
    {H : (Edge oneRoadDigraph → ℝ) → ℕ → ℝ}
    (hH : ∀ t ∈ Finset.Icc 1 T, ContDiffOn ℝ 1 (fun k ↦ H k t) (orthant (Edge oneRoadDigraph)))
    (hnonneg : ∀ t ∈ Finset.Icc 1 T, ∀ k ∈ orthant (Edge oneRoadDigraph),
      ∀ e : Edge oneRoadDigraph, 0 ≤ gradWithin (fun m ↦ H m t) k e)
    (hstrict : ∀ t ∈ Finset.Icc 1 T, ∀ k ∈ orthant (Edge oneRoadDigraph), 0 < k oneRoadAB →
      0 < gradWithin (fun m ↦ H m t) k oneRoadAA + gradWithin (fun m ↦ H m t) k oneRoadAB)
    {j : ℕ → ℝ} (hj_nn : ∀ t ≤ T, 0 ≤ j t) (hjT : j T = 0)
    (jobs : ∀ t ∈ Finset.Icc 1 (T - 1),
      let dLj := fun x dx s ↦ gradWithin (fun m ↦ H m s) (oneRoadPair x |dx|) oneRoadAA
      let signedDdj := fun x dx s ↦
        if dx ≤ 0 then -gradWithin (fun m ↦ H m s) (oneRoadPair x (-dx)) oneRoadAB
        else gradWithin (fun m ↦ H m s) (oneRoadPair x dx) oneRoadAB
      min (j t) (-diffFwd (fun s ↦ signedDdj (j s) (diffBack j s) s) t +
        dLj (j t) (diffBack j t) t) = 0) :
    ∃ u : Fin 2 × (Fin (T + 1) ⊕ Unit) → ℝ, ∀ e : Edge (depositDigraph oneRoadDigraph T),
      min (oneRoadFlowOfSeq T j e)
        (gradWithin (depositTimeSumPotential T H) (oneRoadFlowOfSeq T j) e - gradNode u e) = 0 := by
  classical
  have hmono : ∀ t ∈ Finset.Icc 1 T, diffBack j t ≤ 0 := obstacle_eq_nonincreasing hT
    (fun x dx s ↦ gradWithin (fun m ↦ H m s) (oneRoadPair x |dx|) oneRoadAA)
    (fun x dx s ↦ gradWithin (fun m ↦ H m s) (oneRoadPair x dx) oneRoadAB)
    (fun t ht x dx hx hdx ↦
      ⟨hnonneg t ht _ (oneRoadPair_mem_orthant_iff.mpr ⟨hx, abs_nonneg _⟩) _,
       hnonneg t ht _ (oneRoadPair_mem_orthant_iff.mpr ⟨hx, hdx⟩) _⟩)
    (fun t ht x dx hx hdx ↦ by
      simpa [abs_of_pos hdx] using hstrict t ht (oneRoadPair x dx)
        (oneRoadPair_mem_orthant_iff.mpr ⟨hx, hdx.le⟩) (by simpa using hdx)) hj_nn hjT jobs
  set i := oneRoadFlowOfSeq T j; have hi_orth := oneRoadFlowOfSeq_mem_orthant hj_nn hmono
  set ξ := gradWithin (depositTimeSumPotential T H) i
  have hξ_eq := gradWithin_oneRoad_toDeposit hH hj_nn hmono
  let lam : ℕ → ℝ := fun s ↦ if h : 1 ≤ s ∧ s < T then
      ξ (timeEdge oneRoadAB ⟨s, by omega⟩).toDeposit -
        ξ (timeEdge oneRoadAB ⟨s - 1, by omega⟩).toDeposit +
        ξ (timeEdge oneRoadAA ⟨s - 1, by omega⟩).toDeposit else 0
  have hlam_eq : ∀ s (hs1 : 1 ≤ s) (hsT : s < T), min (j s) (lam s) = 0 := fun s hs1 hsT ↦ by
    have js := jobs s (Finset.mem_Icc.mpr ⟨hs1, by omega⟩); dsimp only at js
    rw [obstacle_eq_signedDdj_of_nonpos (H := H) hmono (Finset.mem_Icc.mpr ⟨hs1, by omega⟩),
      abs_of_nonpos (hmono s (Finset.mem_Icc.mpr ⟨hs1, by omega⟩))] at js
    have h1 := hξ_eq oneRoadAB ⟨s, hsT⟩
    have h2 := hξ_eq oneRoadAB ⟨s - 1, by omega⟩; have h3 := hξ_eq oneRoadAA ⟨s - 1, by omega⟩
    simp only [Nat.sub_add_cancel hs1] at h2 h3
    dsimp only [lam, ξ, i]; rwa [dite_eq_left ⟨hs1, hsT⟩, h1, h2, h3]
  let ua : ℕ → ℝ := Nat.rec 0 fun k prev ↦
    if hk : k < T then prev + ξ (timeEdge oneRoadAA ⟨k, hk⟩).toDeposit - lam (k + 1) else prev
  have hua_succ : ∀ k (hk : k < T),
      ua (k + 1) = ua k + ξ (timeEdge oneRoadAA ⟨k, hk⟩).toDeposit - lam (k + 1) :=
    fun _ hk ↦ dite_eq_left hk
  let ub : ℝ := ξ (timeEdge oneRoadAB ⟨0, hT⟩).toDeposit
  have hub_const : ∀ t : Fin T, ua t.val + ξ (timeEdge oneRoadAB t).toDeposit = ub :=
    fun ⟨t, ht⟩ ↦ by
    induction t with
    | zero => simp [ub, ua]
    | succ k ih =>
      rw [hua_succ k (by omega), show lam (k + 1) = ξ (timeEdge oneRoadAB ⟨k + 1, ht⟩).toDeposit -
        ξ (timeEdge oneRoadAB ⟨k, by omega⟩).toDeposit +
        ξ (timeEdge oneRoadAA ⟨k, by omega⟩).toDeposit from dite_eq_left ⟨by omega, ht⟩]
      linarith [ih (by omega)]
  obtain ⟨t_min, _, ht_min⟩ := (Finset.univ : Finset (Fin (T + 1))).exists_min_image
    (fun s : Fin (T + 1) ↦ ua s.val) ⟨0, Finset.mem_univ 0⟩
  let u : Fin 2 × (Fin (T + 1) ⊕ Unit) → ℝ := fun p ↦ match p with
    | (0, Sum.inl s) => ua s.val | (1, Sum.inl _) => ub
    | (0, Sum.inr ()) => ua t_min.val | (1, Sum.inr ()) => ub
  refine ⟨u, fun e ↦ ?_⟩
  rcases (depositEdgeEquiv oneRoadDigraph T).symm.surjective e with ⟨te | ⟨x, t⟩, rfl⟩
  · rcases (timeEdgeEquiv oneRoadDigraph T).symm.surjective te with ⟨⟨e₀, t⟩, rfl⟩
    rcases oneRoad_edge_cases e₀ with rfl | rfl <;>
      simp only [depositEdgeEquiv_symm_inl, timeEdgeEquiv_symm_apply]
    · have hgrad : gradNode u (timeEdge oneRoadAA t).toDeposit =
          ξ (timeEdge oneRoadAA t).toDeposit - lam (t.val + 1) := by
        rw [gradNode_oneRoad_aa]; simp only [u, Fin.val_succ, Fin.val_castSucc]
        rw [hua_succ t.val t.isLt]; ring
      change min (i (timeEdge oneRoadAA t).toDeposit) (ξ _ - gradNode u _) = 0
      rw [hgrad, sub_sub_cancel]; change min (j (t.val + 1)) (lam (t.val + 1)) = 0
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt t.isLt) with ht1 | ht_eq
      · exact hlam_eq (t.val + 1) (by omega) ht1
      · have hlam_T : lam T = 0 := dite_eq_right fun h ↦ absurd h.2 (lt_irrefl T)
        rw [Nat.succ_eq_add_one] at ht_eq; rw [ht_eq, hlam_T, hjT, min_self]
    · rw [show gradNode u (timeEdge oneRoadAB t).toDeposit = ξ (timeEdge oneRoadAB t).toDeposit by
        rw [gradNode_oneRoad_ab]; simp only [u, Fin.val_castSucc]; linarith [hub_const t],
        sub_self, min_eq_right (hi_orth _)]
  · rcases Fin.exists_fin_two.1 ⟨x, rfl⟩ with rfl | rfl <;> simp only [depositEdgeEquiv_symm_inr]
    · dsimp only [ξ, i]
      rw [oneRoadFlowOfSeq_deposit_zero, gradWithin_oneRoad_depositEdge hH hj_nn hmono 0 t,
        gradNode_oneRoad_dep, zero_sub]
      exact min_eq_left (by simp only [u]; linarith [ht_min t.succ (Finset.mem_univ t.succ)])
    · dsimp only [ξ]
      rw [gradWithin_oneRoad_depositEdge hH hj_nn hmono 1 t, gradNode_oneRoad_dep,
        show u (1, Sum.inr ()) - u (1, Sum.inl t.succ) = 0 from sub_self _,
        sub_zero, min_eq_right (hi_orth _)]

/-- Repaired Lemma `\label{lem:obs3}` (Section 5.1.1, lines 2276–2328): when additionally
`∂_{ab} H(j, 0, t) = 0` for all `j ≥ 0` and `t ∈ {1, ..., T}` (so `dj ↦ H(j, |dj|, t)` has no
kink at `dj = 0`), a nonnegative sequence `j` (`j(T) = 0`) solves the 1D obstacle equation on
`{1, ..., T - 1}` if and only if `oneRoadFlowOfSeq T j` satisfies the constitutive relations on
`depositDigraph oneRoadDigraph T`. -/
theorem obstacle_eq_iff_constitutive {T : ℕ} (hT : 1 ≤ T)
    {H : (Edge oneRoadDigraph → ℝ) → ℕ → ℝ}
    (hH : ∀ t ∈ Finset.Icc 1 T, ContDiffOn ℝ 1 (fun k ↦ H k t) (orthant (Edge oneRoadDigraph)))
    (hnonneg : ∀ t ∈ Finset.Icc 1 T, ∀ k ∈ orthant (Edge oneRoadDigraph),
      ∀ e : Edge oneRoadDigraph, 0 ≤ gradWithin (fun m ↦ H m t) k e)
    (hstrict : ∀ t ∈ Finset.Icc 1 T, ∀ k ∈ orthant (Edge oneRoadDigraph), 0 < k oneRoadAB →
      0 < gradWithin (fun m ↦ H m t) k oneRoadAA + gradWithin (fun m ↦ H m t) k oneRoadAB)
    (h0_ab : ∀ t ∈ Finset.Icc 1 T, ∀ x : ℝ, 0 ≤ x →
      gradWithin (fun m ↦ H m t) (oneRoadPair x 0) oneRoadAB = 0)
    {j : ℕ → ℝ} (hj_nn : ∀ t ≤ T, 0 ≤ j t) (hjT : j T = 0) :
    (∀ t ∈ Finset.Icc 1 (T - 1),
      let dLj := fun x dx s ↦ gradWithin (fun m ↦ H m s) (oneRoadPair x |dx|) oneRoadAA
      let signedDdj := fun x dx s ↦
        if dx ≤ 0 then -gradWithin (fun m ↦ H m s) (oneRoadPair x (-dx)) oneRoadAB
        else gradWithin (fun m ↦ H m s) (oneRoadPair x dx) oneRoadAB
      min (j t) (-diffFwd (fun s ↦ signedDdj (j s) (diffBack j s) s) t +
        dLj (j t) (diffBack j t) t) = 0) ↔
    ∃ u : Fin 2 × (Fin (T + 1) ⊕ Unit) → ℝ, ∀ e : Edge (depositDigraph oneRoadDigraph T),
      min (oneRoadFlowOfSeq T j e)
        (gradWithin (depositTimeSumPotential T H) (oneRoadFlowOfSeq T j) e - gradNode u e) = 0 := by
  classical
  refine ⟨obstacle_eq_implies_constitutive hT hH hnonneg hstrict hj_nn hjT, fun ⟨u, hu⟩ t ht ↦ ?_⟩
  obtain ⟨ht1, htT1⟩ := Finset.mem_Icc.mp ht; have htT : t < T := by omega
  set i := oneRoadFlowOfSeq T j
  have hi_orth : i ∈ orthant (Edge (depositDigraph oneRoadDigraph T)) :=
    fun e ↦ (hu e) ▸ min_le_left _ _
  have hmono : ∀ s ∈ Finset.Icc 1 T, diffBack j s ≤ 0 := fun s hs ↦ by
    obtain ⟨hs1, _⟩ := Finset.mem_Icc.mp hs
    have hnn := hi_orth (timeEdge oneRoadAB ⟨s - 1, by omega⟩).toDeposit
    change 0 ≤ oneRoadFlowOfSeq T j (timeEdge oneRoadAB ⟨s - 1, by omega⟩).toDeposit at hnn
    rw [oneRoadFlowOfSeq_ab, Fin.val_mk, Nat.sub_add_cancel hs1] at hnn; linarith
  set ξ := gradWithin (depositTimeSumPotential T H) i
  have hξ_eq := gradWithin_oneRoad_toDeposit hH hj_nn hmono
  have hξ_nn : ∀ e₀ (s : Fin T), 0 ≤ ξ (timeEdge e₀ s).toDeposit := fun e₀ s ↦ by
    dsimp only [ξ]; rw [hξ_eq e₀ s]
    exact hnonneg (s.val + 1) (Finset.mem_Icc.mpr ⟨by omega, s.isLt⟩) _
      (oneRoadPair_mem_orthant_iff.mpr ⟨hj_nn (s.val + 1) (by omega),
        by linarith [hmono (s.val + 1) (Finset.mem_Icc.mpr ⟨by omega, s.isLt⟩)]⟩) _
  have hξ_ab0 : ∀ s : Fin T, diffBack j (s.val + 1) = 0 →
      ξ (timeEdge oneRoadAB s).toDeposit = 0 := fun s hs0 ↦ by
    dsimp only [ξ]; rw [hξ_eq oneRoadAB s, hs0, neg_zero]
    exact h0_ab (s.val + 1) (Finset.mem_Icc.mpr ⟨by omega, s.isLt⟩) _ (hj_nn (s.val + 1) (by omega))
  have hgrad_le : ∀ e, gradNode u e ≤ ξ e :=
    fun e ↦ sub_nonneg.mp ((le_min_iff.mp (hu e).symm.le).2)
  have hgrad_eq : ∀ e, 0 < i e → gradNode u e = ξ e := fun e he ↦ by
    rcases min_eq_iff.mp (hu e) with ⟨h0, _⟩ | ⟨h0, _⟩
    · linarith
    · exact (sub_eq_zero.mp h0).symm
  have hua_le : ∀ k : Fin T, u (0, Sum.inl k.succ) - u (0, Sum.inl k.castSucc) ≤
      ξ (timeEdge oneRoadAA k).toDeposit := fun k ↦ hgrad_le (timeEdge oneRoadAA k).toDeposit
  have hua_eq : ∀ k : Fin T, 0 < j (k.val + 1) →
      u (0, Sum.inl k.succ) - u (0, Sum.inl k.castSucc) = ξ (timeEdge oneRoadAA k).toDeposit :=
    fun k hk ↦ hgrad_eq (timeEdge oneRoadAA k).toDeposit (by simpa [i])
  have hub_le : ∀ k : Fin T, u (1, Sum.inr ()) ≤ u (1, Sum.inl k.succ) ∧
      u (1, Sum.inl k.succ) - u (0, Sum.inl k.castSucc) ≤ ξ (timeEdge oneRoadAB k).toDeposit :=
    fun k ↦ by
      have h1 := hgrad_le (depositEdge oneRoadDigraph T 1 k)
      rw [gradNode_oneRoad_dep] at h1; dsimp only [ξ, i] at h1
      rw [gradWithin_oneRoad_depositEdge hH hj_nn hmono 1 k] at h1
      exact ⟨by linarith, hgrad_le (timeEdge oneRoadAB k).toDeposit⟩
  have hub_eq : ∀ k : Fin T, diffBack j (k.val + 1) < 0 →
      u (1, Sum.inr ()) = u (0, Sum.inl k.castSucc) + ξ (timeEdge oneRoadAB k).toDeposit :=
    fun k hk ↦ by
      have h1 := hgrad_eq (timeEdge oneRoadAB k).toDeposit (by
        change 0 < oneRoadFlowOfSeq T j _; rw [oneRoadFlowOfSeq_ab]; linarith)
      have h2 := hgrad_eq (depositEdge oneRoadDigraph T 1 k) (by
        change 0 < oneRoadFlowOfSeq T j _; rw [oneRoadFlowOfSeq_deposit_one]; linarith)
      rw [gradNode_oneRoad_ab] at h1
      rw [gradNode_oneRoad_dep] at h2; dsimp only [ξ, i] at h2
      rw [gradWithin_oneRoad_depositEdge hH hj_nn hmono 1 k] at h2; linarith
  let kt : Fin T := ⟨t - 1, by omega⟩; let kt1 : Fin T := ⟨t, htT⟩
  have hkt_val : kt.val + 1 = t := Nat.sub_add_cancel ht1
  have hkt1_cast : kt1.castSucc = kt.succ := Fin.ext (by simp [kt, kt1]; omega)
  dsimp only; rw [obstacle_eq_signedDdj_of_nonpos (H := H) hmono ht,
    abs_of_nonpos (hmono t (Finset.mem_Icc.mpr ⟨ht1, by omega⟩))]
  have h1 := hξ_eq oneRoadAB kt1; have h2 := hξ_eq oneRoadAB kt; have h3 := hξ_eq oneRoadAA kt
  dsimp only [kt1] at h1; rw [hkt_val] at h2 h3
  change min (j t) (_ - _ + _) = 0
  rw [show gradWithin (fun m ↦ H m (t + 1)) (oneRoadPair (j (t + 1)) (-diffBack j (t + 1)))
        oneRoadAB - gradWithin (fun m ↦ H m t) (oneRoadPair (j t) (-diffBack j t)) oneRoadAB +
      gradWithin (fun m ↦ H m t) (oneRoadPair (j t) (-diffBack j t)) oneRoadAA =
    ξ (timeEdge oneRoadAB kt1).toDeposit - ξ (timeEdge oneRoadAB kt).toDeposit +
      ξ (timeEdge oneRoadAA kt).toDeposit by rw [← h1, ← h2, ← h3]]
  have hdt_le := hmono t (Finset.mem_Icc.mpr ⟨ht1, by omega⟩)
  have hdt1_le := hmono (t + 1) (Finset.mem_Icc.mpr ⟨by omega, htT⟩)
  have hdt_kt : diffBack j (kt.val + 1) = diffBack j t := by rw [hkt_val]
  rcases eq_or_lt_of_le (hj_nn t (by omega)) with hjt0 | hjt_pos
  · rw [← hjt0, min_eq_left]
    have hjt1_0 : j (t + 1) = 0 := by
      rw [diffBack_apply, Nat.add_sub_cancel, ← hjt0] at hdt1_le
      exact le_antisymm (by linarith) (hj_nn (t + 1) (by omega))
    have hdt1_0 : diffBack j (t + 1) = 0 := by
      rw [diffBack_apply, Nat.add_sub_cancel, hjt1_0, ← hjt0, sub_self]
    rcases eq_or_lt_of_le hdt_le with hdt0 | hdt_neg
    · rw [hξ_ab0 kt (hdt_kt ▸ hdt0), hξ_ab0 kt1 hdt1_0]; linarith [hξ_nn oneRoadAA kt]
    · have heq := hub_eq kt (hdt_kt ▸ hdt_neg); have hle := hub_le kt1; rw [hkt1_cast] at hle
      linarith [hle.1, hle.2, hua_le kt]
  · suffices hzero : ξ (timeEdge oneRoadAB kt1).toDeposit - ξ (timeEdge oneRoadAB kt).toDeposit +
        ξ (timeEdge oneRoadAA kt).toDeposit = 0 by rw [hzero, min_eq_right hjt_pos.le]
    have hua_kt := hua_eq kt (hkt_val ▸ hjt_pos)
    let D := (Finset.Icc (t + 1) T).filter (fun s ↦ j s < j t)
    have hT_D : T ∈ D :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hjT ▸ hjt_pos⟩
    let s₀ := D.min' ⟨T, hT_D⟩
    have hs₀_mem := Finset.mem_filter.mp (Finset.min'_mem D ⟨T, hT_D⟩)
    have hs₀_b := Finset.mem_Icc.mp hs₀_mem.1
    have hdrop : ∀ r, t ≤ r → r < s₀ → j r = j t := fun r hr1 hr2 ↦ by
      rcases eq_or_lt_of_le hr1 with rfl | _
      · rfl
      · refine le_antisymm (nonincreasing_of_diffBack_nonpos
            (fun m hm1 hmT ↦ hmono m (Finset.mem_Icc.mpr ⟨hm1, hmT⟩)) hr1 (by omega)) ?_
        by_contra hlt; push Not at hlt
        have := Finset.min'_le D r (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hlt⟩); omega
    have hs_diff : diffBack j ((⟨s₀ - 1, by omega⟩ : Fin T).val + 1) < 0 := by
      rw [Fin.val_mk, Nat.sub_add_cancel (by omega), diffBack_apply,
        hdrop (s₀ - 1) (by omega) (by omega)]; linarith [hs₀_mem.2]
    have heq_s₀ := hub_eq ⟨s₀ - 1, by omega⟩ hs_diff
    have hchain : ∀ k : ℕ, (hk : k ≤ s₀ - 1) → t ≤ k →
        u (0, Sum.inl kt.succ) ≤ u (0, Sum.inl ⟨k, by omega⟩) := fun k hk hs_le ↦ by
      induction k, hs_le using Nat.le_induction with
      | base => rw [show (⟨t, by omega⟩ : Fin (T + 1)) = kt.succ from Fin.ext (by simp [kt]; omega)]
      | succ m hm ih =>
        have hm_pos : 0 < j (m + 1) := by rw [hdrop (m + 1) (by omega) (by omega)]; exact hjt_pos
        have hm_step := hua_eq ⟨m, by omega⟩ hm_pos
        change u (0, Sum.inl ⟨m + 1, _⟩) - u (0, Sum.inl ⟨m, _⟩) = _ at hm_step
        linarith [ih (by omega), hξ_nn oneRoadAA ⟨m, by omega⟩]
    have h_ub_lo : u (0, Sum.inl kt.succ) ≤ u (1, Sum.inr ()) := by
      have h0 : u (0, Sum.inl kt.succ) ≤ u (0, Sum.inl (⟨s₀ - 1, by omega⟩ : Fin T).castSucc) :=
        hchain (s₀ - 1) le_rfl (by omega)
      linarith [h0, hξ_nn oneRoadAB ⟨s₀ - 1, by omega⟩, heq_s₀]
    have h_le_lhs : 0 ≤ ξ (timeEdge oneRoadAB kt1).toDeposit -
        ξ (timeEdge oneRoadAB kt).toDeposit + ξ (timeEdge oneRoadAA kt).toDeposit := by
      have hle_b := hub_le kt1; rw [hkt1_cast] at hle_b
      rcases eq_or_lt_of_le hdt_le with hdt0 | hdt_neg
      · have h0t := hξ_ab0 kt (hdt_kt ▸ hdt0)
        linarith [hle_b.1, hle_b.2, h_ub_lo, hξ_nn oneRoadAA kt]
      · have heq_t := hub_eq kt (hdt_kt ▸ hdt_neg); linarith [hle_b.1, hle_b.2]
    have h_le_rhs : ξ (timeEdge oneRoadAB kt1).toDeposit -
        ξ (timeEdge oneRoadAB kt).toDeposit + ξ (timeEdge oneRoadAA kt).toDeposit ≤ 0 := by
      have hle_k := hub_le kt
      rcases eq_or_lt_of_le hdt1_le with hdt10 | hdt1_neg
      · have h0t1 := hξ_ab0 kt1 hdt10; linarith [hle_k.1, hle_k.2, h_ub_lo]
      · have heq_t1 := hub_eq kt1 hdt1_neg; rw [hkt1_cast] at heq_t1; linarith [hle_k.1, hle_k.2]
    linarith

/-- Polynomial counterexample showing that the converse (`←`) direction of Lemma `\label{lem:obs3}`
(lines 2289–2293) fails without `∂_{ab} H(j, 0, t) = 0`: for `T = 2` and
`H(a, b) = (1/2) a + b + 9 a b`, `j = (1, 1, 0)` satisfies the constitutive relations on
`depositDigraph oneRoadDigraph 2`, yet violates the obstacle equation at `t = 1`
(`min 1 (-8.5) = -8.5 ≠ 0`). -/
theorem lem_obs3_backward_counterexample :
    ∃ (H : (Edge oneRoadDigraph → ℝ) → ℕ → ℝ) (j : ℕ → ℝ) (u : Fin 2 × (Fin 3 ⊕ Unit) → ℝ),
      (∀ t ∈ Finset.Icc 1 2, ContDiffOn ℝ 1 (fun k ↦ H k t) (orthant (Edge oneRoadDigraph))) ∧
      (∀ t ∈ Finset.Icc 1 2, ∀ k ∈ orthant (Edge oneRoadDigraph),
        ∀ e : Edge oneRoadDigraph, 0 ≤ gradWithin (fun m ↦ H m t) k e) ∧
      (∀ t ∈ Finset.Icc 1 2, ∀ k ∈ orthant (Edge oneRoadDigraph), 0 < k oneRoadAB →
        0 < gradWithin (fun m ↦ H m t) k oneRoadAA + gradWithin (fun m ↦ H m t) k oneRoadAB) ∧
      (∀ t ≤ 2, 0 ≤ j t) ∧ j 2 = 0 ∧
      (∀ e : Edge (depositDigraph oneRoadDigraph 2),
        min (oneRoadFlowOfSeq 2 j e)
          (gradWithin (depositTimeSumPotential 2 H) (oneRoadFlowOfSeq 2 j) e - gradNode u e) = 0) ∧
      ¬ (∀ t ∈ Finset.Icc 1 1,
        let dLj := fun x dx s ↦ gradWithin (fun m ↦ H m s) (oneRoadPair x |dx|) oneRoadAA
        let signedDdj := fun x dx s ↦
          if dx ≤ 0 then -gradWithin (fun m ↦ H m s) (oneRoadPair x (-dx)) oneRoadAB
          else gradWithin (fun m ↦ H m s) (oneRoadPair x dx) oneRoadAB
        min (j t) (-diffFwd (fun s ↦ signedDdj (j s) (diffBack j s) s) t +
          dLj (j t) (diffBack j t) t) = 0) := by
  let H : (Edge oneRoadDigraph → ℝ) → ℕ → ℝ := fun k _ ↦
    (1 / 2 : ℝ) * k oneRoadAA + k oneRoadAB + 9 * k oneRoadAA * k oneRoadAB
  let j : ℕ → ℝ := fun t ↦ if t ≤ 1 then 1 else 0
  let u : Fin 2 × (Fin 3 ⊕ Unit) → ℝ := fun p ↦ match p.1 with
    | 0 => match p.2 with
      | Sum.inl s => if s.val = 0 then 0 else if s.val = 1 then 1 / 2 else 3 / 2
      | Sum.inr () => 0
    | 1 => 3 / 2
  let paa : (Edge oneRoadDigraph → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj oneRoadAA
  let pab : (Edge oneRoadDigraph → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj oneRoadAB
  have hH_c1 : ∀ t : ℕ, ContDiffOn ℝ 1 (fun k ↦ H k t) (orthant (Edge oneRoadDigraph)) :=
    fun _ ↦ (((contDiff_const.mul paa.contDiff).add pab.contDiff).add
      ((contDiff_const.mul paa.contDiff).mul pab.contDiff)).contDiffOn
  have hH_grad : ∀ t : ℕ, ∀ k ∈ orthant (Edge oneRoadDigraph),
      gradWithin (fun m ↦ H m t) k oneRoadAA = 1 / 2 + 9 * k oneRoadAB ∧
      gradWithin (fun m ↦ H m t) k oneRoadAB = 1 + 9 * k oneRoadAA := fun t k hk ↦ by
    have hfd : HasFDerivAt (fun m : Edge oneRoadDigraph → ℝ ↦ H m t)
        (((1 / 2 : ℝ) • paa + pab) + ((9 * k oneRoadAA) • pab + k oneRoadAB • ((9 : ℝ) • paa)))
        k := ((paa.hasFDerivAt.const_mul (1 / 2 : ℝ)).add pab.hasFDerivAt).add
      ((paa.hasFDerivAt.const_mul (9 : ℝ)).mul pab.hasFDerivAt)
    have hfw := hfd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_orthant _ k hk)
    refine ⟨?_, ?_⟩ <;> rw [gradWithin_apply, partialDerivWithin_def, hfw]
    · simp [paa, pab, oneRoadAA_ne_oneRoadAB.symm]; ring
    · simp [paa, pab, oneRoadAA_ne_oneRoadAB]
  have hj_nn : ∀ t ≤ 2, 0 ≤ j t := fun t _ ↦ by dsimp only [j]; split_ifs <;> norm_num
  have hmono : ∀ t ∈ Finset.Icc 1 2, diffBack j t ≤ 0 := fun t ht ↦ by
    obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
    rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl <;> norm_num [diffBack_apply, j]
  refine ⟨H, j, u, fun t _ ↦ hH_c1 t, fun t _ k hk e ↦ ?_, fun t _ k hk _ ↦ ?_, hj_nn,
    by simp [j], ?_, ?_⟩
  · rcases oneRoad_edge_cases e with rfl | rfl <;>
      [rw [(hH_grad t k hk).1]; rw [(hH_grad t k hk).2]] <;> linarith [hk oneRoadAA, hk oneRoadAB]
  · rw [(hH_grad t k hk).1, (hH_grad t k hk).2]; linarith [hk oneRoadAA, hk oneRoadAB]
  · intro e
    rcases (depositEdgeEquiv oneRoadDigraph 2).symm.surjective e with ⟨te | ⟨x, t⟩, rfl⟩
    · rcases (timeEdgeEquiv oneRoadDigraph 2).symm.surjective te with ⟨⟨e₀, t⟩, rfl⟩
      have hor1 : oneRoadPair (j 1) (-diffBack j 1) ∈ orthant (Edge oneRoadDigraph) :=
        oneRoadPair_mem_orthant_iff.mpr (by norm_num [j, diffBack_apply])
      have hor2 : oneRoadPair (j 2) (-diffBack j 2) ∈ orthant (Edge oneRoadDigraph) :=
        oneRoadPair_mem_orthant_iff.mpr (by norm_num [j, diffBack_apply])
      fin_cases t <;> rcases oneRoad_edge_cases e₀ with rfl | rfl <;>
        simp only [depositEdgeEquiv_symm_inl, timeEdgeEquiv_symm_apply] <;>
        rw [gradWithin_oneRoad_toDeposit (fun t _ ↦ hH_c1 t) hj_nn hmono _ _]
      · rw [(hH_grad 1 _ hor1).1, gradNode_def]; norm_num [j, u, diffBack_apply]
      · rw [(hH_grad 1 _ hor1).2, gradNode_def]; norm_num [j, u, diffBack_apply]
      · rw [(hH_grad 2 _ hor2).1, gradNode_def]; norm_num [j, u, diffBack_apply]
      · rw [(hH_grad 2 _ hor2).2, gradNode_def]; norm_num [j, u, diffBack_apply]
    · fin_cases t <;> fin_cases x <;>
        · simp only [depositEdgeEquiv_symm_inr]
          rw [gradWithin_oneRoad_depositEdge (fun t _ ↦ hH_c1 t) hj_nn hmono _ _, gradNode_def]
          first
          | (change min (oneRoadFlowOfSeq 2 j (depositEdge oneRoadDigraph 2 0 _)) _ = 0
             simp only [oneRoadFlowOfSeq_deposit_zero]; norm_num [u])
          | (change min (oneRoadFlowOfSeq 2 j (depositEdge oneRoadDigraph 2 1 _)) _ = 0
             simp only [oneRoadFlowOfSeq_deposit_one]; norm_num [j, u, diffBack_apply])
  · intro hobs
    have h1 := hobs 1 (by decide); dsimp only at h1
    rw [diffFwd_apply, show diffBack j 1 = 0 by norm_num [diffBack_apply, j],
      show diffBack j 2 = -1 by norm_num [diffBack_apply, j]] at h1
    have hp1 : oneRoadPair (j 1) |0| ∈ orthant (Edge oneRoadDigraph) :=
      oneRoadPair_mem_orthant_iff.mpr ⟨by norm_num [j], by norm_num⟩
    have hp2 : oneRoadPair (j 2) (-(-1)) ∈ orthant (Edge oneRoadDigraph) :=
      oneRoadPair_mem_orthant_iff.mpr ⟨by norm_num [j], by norm_num⟩
    have hp1' : oneRoadPair (j 1) (-0) ∈ orthant (Edge oneRoadDigraph) := by simpa using hp1
    rw [ite_eq_left_iff.mpr (by norm_num), ite_eq_left_iff.mpr (by norm_num),
      (hH_grad 1 _ hp1).1, (hH_grad 1 _ hp1').2, (hH_grad 2 _ hp2).2] at h1
    norm_num [j] at h1

private lemma zeroExt_diffBack_le {T : ℕ} {j : ℕ → ℝ} {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    diffBack (fun s ↦ if s ≤ T then j s else 0) t = diffBack j t := by
  simp only [diffBack_apply, ite_eq_left_iff.mpr fun h ↦ absurd htT h,
    ite_eq_left_iff.mpr fun h ↦ absurd (by omega : t - 1 ≤ T) h]

private lemma zeroExt_basics {T : ℕ} {j : ℕ → ℝ} (hj_nn : ∀ t ≤ T, 0 ≤ j t) (hjT : j T = 0) :
    let jExt : ℕ → ℝ := fun t ↦ if t ≤ T then j t else 0
    (∀ t ≤ T + 1, 0 ≤ jExt t) ∧ jExt (T + 1) = 0 ∧ jExt T = 0 ∧ diffBack jExt (T + 1) = 0 := by
  dsimp only; refine ⟨fun t _ ↦ by split_ifs with h; exacts [hj_nn t h, le_rfl],
    ite_eq_right_iff.mpr fun h ↦ by omega, by simp [hjT], ?_⟩
  rw [diffBack_apply, Nat.add_sub_cancel, ite_eq_right_iff.mpr fun h ↦ by omega,
    ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, hjT, sub_self]

/-- Sufficient boundary criterion for zero-extension of a one-road obstacle solution (`cor` after
`\label{lem:obs3}`, lines 2341–2346): if `j` solves the obstacle equation on `{1, ..., T - 1}`
with `j(T) = 0` and satisfies `∂_{ab} H(0, 0, T + 1) ≥ ∂_{ab} H(0, -D^- j(T), T) -
∂_{aa} H(0, -D^- j(T), T)`, then its zero-extension `jExt` admits a constitutive multiplier on
`depositDigraph oneRoadDigraph (T + 1)`. -/
theorem oneRoad_zeroExt_constitutive_of_le {T : ℕ} (hT : 1 ≤ T)
    {H : (Edge oneRoadDigraph → ℝ) → ℕ → ℝ}
    (hH : ∀ t ∈ Finset.Icc 1 (T + 1),
      ContDiffOn ℝ 1 (fun k ↦ H k t) (orthant (Edge oneRoadDigraph)))
    (hnonneg : ∀ t ∈ Finset.Icc 1 (T + 1), ∀ k ∈ orthant (Edge oneRoadDigraph),
      ∀ e : Edge oneRoadDigraph, 0 ≤ gradWithin (fun m ↦ H m t) k e)
    (hstrict : ∀ t ∈ Finset.Icc 1 (T + 1), ∀ k ∈ orthant (Edge oneRoadDigraph), 0 < k oneRoadAB →
      0 < gradWithin (fun m ↦ H m t) k oneRoadAA + gradWithin (fun m ↦ H m t) k oneRoadAB)
    {j : ℕ → ℝ} (hj_nn : ∀ t ≤ T, 0 ≤ j t) (hjT : j T = 0)
    (hmono : ∀ t ∈ Finset.Icc 1 T, diffBack j t ≤ 0)
    (jobs : ∀ t ∈ Finset.Icc 1 (T - 1),
      let dLj := fun x dx s ↦ gradWithin (fun m ↦ H m s) (oneRoadPair x |dx|) oneRoadAA
      let signedDdj := fun x dx s ↦
        if dx ≤ 0 then -gradWithin (fun m ↦ H m s) (oneRoadPair x (-dx)) oneRoadAB
        else gradWithin (fun m ↦ H m s) (oneRoadPair x dx) oneRoadAB
      min (j t) (-diffFwd (fun s ↦ signedDdj (j s) (diffBack j s) s) t +
        dLj (j t) (diffBack j t) t) = 0)
    (hbd : gradWithin (fun m ↦ H m T) (oneRoadPair 0 (-diffBack j T)) oneRoadAB -
        gradWithin (fun m ↦ H m T) (oneRoadPair 0 (-diffBack j T)) oneRoadAA ≤
      gradWithin (fun m ↦ H m (T + 1)) 0 oneRoadAB) :
    let jExt : ℕ → ℝ := fun t ↦ if t ≤ T then j t else 0
    ∃ u : Fin 2 × (Fin (T + 2) ⊕ Unit) → ℝ, ∀ e : Edge (depositDigraph oneRoadDigraph (T + 1)),
      min (oneRoadFlowOfSeq (T + 1) jExt e)
        (gradWithin (depositTimeSumPotential (T + 1) H)
          (oneRoadFlowOfSeq (T + 1) jExt) e - gradNode u e) = 0 := by
  dsimp only; set jExt : ℕ → ℝ := fun t ↦ if t ≤ T then j t else 0
  obtain ⟨hjExt_nn, hjExt_top, hjExt_T, hjExt_diff_top⟩ := zeroExt_basics hj_nn hjT
  refine obstacle_eq_implies_constitutive (by omega) hH hnonneg hstrict hjExt_nn hjExt_top
    fun t ht ↦ ?_
  obtain ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht
  rw [Nat.add_sub_cancel] at htT; dsimp only [jExt]; rw [diffFwd_apply]
  rcases lt_or_eq_of_le htT with hlt | ht_eq
  · have hstep := jobs t (Finset.mem_Icc.mpr ⟨ht1, by omega⟩); dsimp only at hstep
    rw [diffFwd_apply] at hstep
    rwa [ite_eq_left (show t ≤ T from htT), ite_eq_left (show t + 1 ≤ T from hlt),
      zeroExt_diffBack_le ht1 htT, zeroExt_diffBack_le (by omega) hlt]
  · rw [ht_eq]
    have hmono_T := hmono T (Finset.mem_Icc.mpr ⟨hT, le_rfl⟩)
    rw [show (if T ≤ T then j T else 0) = 0 from hjExt_T,
      show (if T + 1 ≤ T then j (T + 1) else 0) = 0 from hjExt_top,
      zeroExt_diffBack_le (j := j) hT le_rfl,
      show diffBack (fun s ↦ if s ≤ T then j s else 0) (T + 1) = 0 from hjExt_diff_top,
      ite_eq_left_iff.mpr (by norm_num), ite_eq_left_iff.mpr fun h ↦ absurd hmono_T h,
      neg_zero, abs_of_nonpos hmono_T, oneRoadPair_zero]
    exact min_eq_left (by linarith)

/-- Boundary zero-extension equivalence (`cor` after `\label{lem:obs3}`, lines 2341–2346): under
`∂_{ab} H(x, 0, t) = 0` (`t ∈ {1, ..., T + 1}`), the zero-extension of a solution `j` on
`{0, ..., T}` solves the dynamic Beckmann constitutive relations on `depositDigraph oneRoadDigraph
(T + 1)` if and only if
`∂_{ab} H(0, 0, T + 1) ≥ ∂_{ab} H(0, -D^- j(T), T) - ∂_{aa} H(0, -D^- j(T), T)`. -/
theorem oneRoad_zeroExt_constitutive_iff {T : ℕ} (hT : 1 ≤ T)
    {H : (Edge oneRoadDigraph → ℝ) → ℕ → ℝ}
    (hH : ∀ t ∈ Finset.Icc 1 (T + 1),
      ContDiffOn ℝ 1 (fun k ↦ H k t) (orthant (Edge oneRoadDigraph)))
    (hnonneg : ∀ t ∈ Finset.Icc 1 (T + 1), ∀ k ∈ orthant (Edge oneRoadDigraph),
      ∀ e : Edge oneRoadDigraph, 0 ≤ gradWithin (fun m ↦ H m t) k e)
    (hstrict : ∀ t ∈ Finset.Icc 1 (T + 1), ∀ k ∈ orthant (Edge oneRoadDigraph), 0 < k oneRoadAB →
      0 < gradWithin (fun m ↦ H m t) k oneRoadAA + gradWithin (fun m ↦ H m t) k oneRoadAB)
    (h0_ab : ∀ t ∈ Finset.Icc 1 (T + 1), ∀ x : ℝ, 0 ≤ x →
      gradWithin (fun m ↦ H m t) (oneRoadPair x 0) oneRoadAB = 0)
    {j : ℕ → ℝ} (hj_nn : ∀ t ≤ T, 0 ≤ j t) (hjT : j T = 0)
    (hmono : ∀ t ∈ Finset.Icc 1 T, diffBack j t ≤ 0)
    (jobs : ∀ t ∈ Finset.Icc 1 (T - 1),
      let dLj := fun x dx s ↦ gradWithin (fun m ↦ H m s) (oneRoadPair x |dx|) oneRoadAA
      let signedDdj := fun x dx s ↦
        if dx ≤ 0 then -gradWithin (fun m ↦ H m s) (oneRoadPair x (-dx)) oneRoadAB
        else gradWithin (fun m ↦ H m s) (oneRoadPair x dx) oneRoadAB
      min (j t) (-diffFwd (fun s ↦ signedDdj (j s) (diffBack j s) s) t +
        dLj (j t) (diffBack j t) t) = 0) :
    let jExt : ℕ → ℝ := fun t ↦ if t ≤ T then j t else 0
    (∃ u : Fin 2 × (Fin (T + 2) ⊕ Unit) → ℝ, ∀ e : Edge (depositDigraph oneRoadDigraph (T + 1)),
      min (oneRoadFlowOfSeq (T + 1) jExt e)
        (gradWithin (depositTimeSumPotential (T + 1) H)
          (oneRoadFlowOfSeq (T + 1) jExt) e - gradNode u e) = 0) ↔
    gradWithin (fun m ↦ H m T) (oneRoadPair 0 (-diffBack j T)) oneRoadAB -
        gradWithin (fun m ↦ H m T) (oneRoadPair 0 (-diffBack j T)) oneRoadAA ≤
      gradWithin (fun m ↦ H m (T + 1)) 0 oneRoadAB := by
  dsimp only; set jExt : ℕ → ℝ := fun t ↦ if t ≤ T then j t else 0
  obtain ⟨hjExt_nn, hjExt_top, hjExt_T, hjExt_diff_top⟩ := zeroExt_basics hj_nn hjT
  refine ⟨fun hconst ↦ ?_,
    oneRoad_zeroExt_constitutive_of_le hT hH hnonneg hstrict hj_nn hjT hmono jobs⟩
  have hobs := (obstacle_eq_iff_constitutive (by omega) hH hnonneg hstrict h0_ab
    hjExt_nn hjExt_top).mpr hconst T (Finset.mem_Icc.mpr ⟨hT, by omega⟩)
  have hmono_T := hmono T (Finset.mem_Icc.mpr ⟨hT, le_rfl⟩); dsimp only at hobs
  rw [diffFwd_apply, show (if T ≤ T then j T else 0) = 0 from hjExt_T,
    show (if T + 1 ≤ T then j (T + 1) else 0) = 0 from hjExt_top,
    zeroExt_diffBack_le (j := j) hT le_rfl,
    show diffBack (fun t ↦ if t ≤ T then j t else 0) (T + 1) = 0 from hjExt_diff_top,
    ite_eq_left_iff.mpr (by norm_num), ite_eq_left_iff.mpr fun h ↦ absurd hmono_T h,
    neg_zero, abs_of_nonpos hmono_T, oneRoadPair_zero] at hobs
  linarith [(le_min_iff.mp hobs.symm.le).2]

end Papers.arxiv_2503_21039

