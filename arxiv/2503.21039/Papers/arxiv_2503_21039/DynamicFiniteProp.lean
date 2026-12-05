module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Héctor A. Chang-Lara and Sergio D. Zapeta-Tzul, "A dynamic model of congestion",
arXiv:2503.21039, https://arxiv.org/abs/2503.21039v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.EReal.Operations
public import Papers.arxiv_2503_21039.Basic
public import Papers.arxiv_2503_21039.Beckmann
public import Papers.arxiv_2503_21039.DynamicKKT
public import Papers.arxiv_2503_21039.Symmetrization
public import Papers.arxiv_2503_21039.TimeExtended

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_21039.Smirnov

/-!
# Dynamic Finite Propagation and Zero-Extension Criteria

Section 4.4 (`\label{thm:fin_prop2}`, lines 1946–2062) of
Chang-Lara and Zapeta-Tzul, "A dynamic model of congestion" (`arXiv:2503.21039v1`).

## Formalization Notes

* `\label{thm:fin_prop2}` (lines 1956–2001): omits the disjoint-support hypothesis
  `Disjoint {x | 0 < μ x} {y | 0 < ν y}`. On a one-vertex digraph with a self-loop (`diam = 0`),
  `T = 1`, `μ = ν = 1`, and `H(j, t) = j(e)`, the dynamic Beckmann system admits a solution active
  at `t = 1` (`thm_fin_prop2_counterexample_non_disjoint`). Restoring `Disjoint {0 < μ} {0 < ν}`
  and `pairDiam unitWeight {0 < μ} {0 < ν} ≤ T` yields `dynamic_finite_propagation` (and its
  graph-diameter specialization `dynamic_finite_propagation_of_diam_le` and `Finset.sup` active
  horizon bound `dynamic_finite_propagation_sup`).
-/

@[expose] public section

namespace Papers.arxiv_2503_21039

open Filter Finset Function Set TauCeti
open scoped ContDiff ENNReal Topology Papers.arxiv_2503_21039

/-! ### 1. Time Indicator, Slice Mass Decay, Walk Lifts, and Finite Propagation (Section 4.4) -/

section DynamicFiniteProp
variable {V : Type*} {G : Digraph V}

/-- Indicator edge weight `1_{E^T}` on `Edge (depositDigraph G T)`, assigning `1` to
time-extended edges `e'.toDeposit` and `0` to deposit edges `depositEdge G T x t`. -/
def depositTimeIndicator (T : ℕ) (e : Edge (depositDigraph G T)) : ℝ≥0∞ :=
  match depositEdgeEquiv G T e with | Sum.inl _ => 1 | Sum.inr _ => 0

theorem depositTimeIndicator_def (T : ℕ) (e : Edge (depositDigraph G T)) :
    depositTimeIndicator T e =
      match depositEdgeEquiv G T e with | Sum.inl _ => 1 | Sum.inr _ => 0 := rfl
@[simp, grind =] theorem depositTimeIndicator_toDeposit (T : ℕ) (e' : Edge (timeDigraph G T)) :
    depositTimeIndicator T e'.toDeposit = 1 := by simp [depositTimeIndicator]
@[simp, grind =] theorem depositTimeIndicator_depositEdge (T : ℕ) (x : V) (t : Fin T) :
    depositTimeIndicator T (depositEdge G T x t) = 0 := by simp [depositTimeIndicator]

private lemma sum_depositEdge_eq [Fintype V] (T : ℕ) (f : Edge (depositDigraph G T) → ℝ) :
    (∑ e : Edge (depositDigraph G T), f e) =
      (∑ t : Fin T, ∑ e : Edge G, f (timeEdge e t).toDeposit) +
        ∑ p : V × Fin T, f (depositEdge G T p.1 p.2) := by
  rw [← (depositEdgeEquiv G T).symm.sum_comp, Fintype.sum_sum_type]; congr 1
  rw [← (timeEdgeEquiv G T).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]; rfl

private lemma divFlow_eq_sum {U : Type*} [Fintype U] {D : Digraph U}
    (i : Edge D → ℝ) (x : U) [DecidablePred (· = x)] :
    divFlow i x = (∑ e : Edge D, if e.src = x then i e else 0) -
      (∑ e : Edge D, if e.dst = x then i e else 0) := by
  rw [divFlow_def]; congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl

private lemma divFlow_deposit_inl_zero [Fintype V] {T : ℕ} (hT : 1 ≤ T)
    (i : Edge (depositDigraph G T) → ℝ) (x : V) [DecidablePred (· = x)] :
    divFlow i (x, Sum.inl 0) =
      ∑ e : Edge G, if e.src = x then depositTimeSlice i ⟨0, hT⟩ e else 0 := by
  classical
  have hz1 : ∀ (t : Fin T) (e : Edge G), (timeEdge e t).toDeposit.dst ≠ (x, Sum.inl 0) :=
    fun t _ h ↦ Fin.succ_ne_zero t (Sum.inl.inj (congrArg Prod.snd h))
  have hz2 : ∀ p : V × Fin T, (depositEdge G T p.1 p.2).src ≠ (x, Sum.inl 0) :=
    fun p h ↦ Fin.succ_ne_zero p.2 (Sum.inl.inj (congrArg Prod.snd h))
  have hz3 : ∀ p : V × Fin T, (depositEdge G T p.1 p.2).dst ≠ (x, Sum.inl 0) :=
    fun _ h ↦ Sum.inr_ne_inl (congrArg Prod.snd h)
  rw [divFlow_eq_sum, sum_depositEdge_eq T, sum_depositEdge_eq T]
  simp only [hz1, hz2, hz3, ↓reduceIte, Finset.sum_const_zero, add_zero, sub_zero]
  rw [Finset.sum_eq_single ⟨0, hT⟩ (fun t _ ht ↦ Finset.sum_eq_zero fun e _ ↦ ite_eq_right_iff.2
      fun h ↦ absurd (Fin.ext (by
        have := congrArg Prod.snd h
        simp only [Edge.toDeposit_src, timeEdge_src, Sum.inl.injEq, Fin.ext_iff,
          Fin.val_castSucc] at this; exact this)) ht)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  exact Finset.sum_congr rfl fun e _ ↦ by
    by_cases hx : e.src = x <;> simp [depositTimeSlice_apply, hx]

private lemma divFlow_deposit_inl_succ [Fintype V] {T : ℕ}
    (i : Edge (depositDigraph G T) → ℝ) (x : V) (s : Fin T) [DecidablePred (· = x)] :
    divFlow i (x, Sum.inl s.succ) =
      (if hs : s.val + 1 < T then
          ∑ e : Edge G, if e.src = x then depositTimeSlice i ⟨s.val + 1, hs⟩ e else 0
        else 0) + i (depositEdge G T x s) -
        ∑ e : Edge G, if e.dst = x then depositTimeSlice i s e else 0 := by
  classical
  rw [divFlow_eq_sum, sum_depositEdge_eq T, sum_depositEdge_eq T]
  have h1 : (∑ t : Fin T, ∑ e : Edge G, if (timeEdge e t).toDeposit.src = (x, Sum.inl s.succ)
      then i (timeEdge e t).toDeposit else 0) = if hs : s.val + 1 < T then
        ∑ e : Edge G, if e.src = x then depositTimeSlice i ⟨s.val + 1, hs⟩ e else 0 else 0 := by
    split_ifs with hs
    · rw [Finset.sum_eq_single ⟨s.val + 1, hs⟩ (fun t _ ht ↦ Finset.sum_eq_zero fun e _ ↦
          ite_eq_right_iff.2 fun h ↦ absurd (Fin.ext (by
            have hv := congrArg Prod.snd h
            simp only [Edge.toDeposit_src, timeEdge_src, Sum.inl.injEq, Fin.ext_iff,
              Fin.val_castSucc, Fin.val_succ] at hv; exact hv)) ht)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      exact Finset.sum_congr rfl fun e _ ↦ by
        by_cases hx : e.src = x <;> simp [Fin.ext_iff, depositTimeSlice_apply, hx]
    · exact Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun e _ ↦ ite_eq_right_iff.2 fun h ↦ by
        have hv := congrArg Prod.snd h
        simp only [Edge.toDeposit_src, timeEdge_src, Sum.inl.injEq, Fin.ext_iff,
          Fin.val_castSucc, Fin.val_succ] at hv; omega
  have h2 : (∑ p : V × Fin T, if (depositEdge G T p.1 p.2).src = (x, Sum.inl s.succ) then
      i (depositEdge G T p.1 p.2) else 0) = i (depositEdge G T x s) := by
    rw [Finset.sum_eq_single (x, s) (fun p _ hp ↦ ite_eq_right_iff.2 fun h ↦ absurd (by
        simp only [depositEdge_src, Prod.mk.injEq, Sum.inl.injEq] at h
        exact Prod.ext h.1 (Fin.succ_inj.1 h.2)) hp) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [depositEdge_src, ↓reduceIte]
  have h3 : (∑ t : Fin T, ∑ e : Edge G, if (timeEdge e t).toDeposit.dst = (x, Sum.inl s.succ)
      then i (timeEdge e t).toDeposit else 0) =
      ∑ e : Edge G, if e.dst = x then depositTimeSlice i s e else 0 := by
    rw [Finset.sum_eq_single s (fun t _ ht ↦ Finset.sum_eq_zero fun e _ ↦ ite_eq_right_iff.2
        fun h ↦ by
          simp only [Edge.toDeposit_dst, timeEdge_dst, Prod.mk.injEq, Sum.inl.injEq] at h
          exact absurd (Fin.succ_inj.1 h.2) ht)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    exact Finset.sum_congr rfl fun e _ ↦ by
      by_cases hx : e.dst = x <;> simp [depositTimeSlice_apply, hx]
  have h4 : (∑ p : V × Fin T, if (depositEdge G T p.1 p.2).dst = (x, Sum.inl s.succ) then
      i (depositEdge G T p.1 p.2) else 0) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ ite_eq_right_iff.2 fun h ↦
      absurd (congrArg Prod.snd h) Sum.inr_ne_inl
  rw [h1, h2, h3, h4, add_zero]

/-- On `G^{T,ω}`, a nonnegative flow `i` with `divFlow i = ι₀[μ] - ι_ω[ν]` (`μ ∈ ProbDistSet V`)
has total mass `1` on slice `0` (when `1 ≤ T`) and nonincreasing slice totals over time. -/
theorem sum_depositTimeSlice_eq_one_and_antitone [Fintype V] {T : ℕ}
    {i : Edge (depositDigraph G T) → ℝ} (hi : i ∈ orthant (Edge (depositDigraph G T)))
    {μ ν : V → ℝ} (hμ : μ ∈ ProbDistSet V)
    (hdiv : divFlow i = depositInitInc T μ - depositEndInc T ν) :
    (∀ hT : 1 ≤ T, ∑ e : Edge G, depositTimeSlice i ⟨0, hT⟩ e = 1) ∧
      ∀ (t : Fin T) (ht : t.val + 1 < T),
        ∑ e : Edge G, depositTimeSlice i ⟨t.val + 1, ht⟩ e ≤
          ∑ e : Edge G, depositTimeSlice i t e := by
  classical
  refine ⟨fun hT ↦ ?_, fun t ht ↦ ?_⟩
  · have hsum : ∑ x : V, divFlow i (x, Sum.inl 0) = ∑ x : V, μ x :=
      Finset.sum_congr rfl fun x _ ↦ by simp [hdiv]
    rw [(mem_probDistSet_iff_sum.1 hμ).2] at hsum; simp_rw [divFlow_deposit_inl_zero hT] at hsum
    rw [Finset.sum_comm] at hsum; simpa using hsum
  · have hsum : ∑ x : V, divFlow i (x, Sum.inl t.succ) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [hdiv, Fin.succ_ne_zero t]
    simp_rw [divFlow_deposit_inl_succ i _ t, dite_eq_left ht, Finset.sum_sub_distrib,
      Finset.sum_add_distrib] at hsum
    have h1 : (∑ x : V, ∑ e : Edge G, if e.src = x then
        depositTimeSlice i ⟨t.val + 1, ht⟩ e else 0) =
        ∑ e : Edge G, depositTimeSlice i ⟨t.val + 1, ht⟩ e := by rw [Finset.sum_comm]; simp
    have h2 : (∑ x : V, ∑ e : Edge G, if e.dst = x then depositTimeSlice i t e else 0) =
        ∑ e : Edge G, depositTimeSlice i t e := by rw [Finset.sum_comm]; simp
    have hd_nn : 0 ≤ ∑ x : V, i (depositEdge G T x t) :=
      Finset.sum_nonneg fun x _ ↦ hi (depositEdge G T x t)
    linarith

/-- Every time slice `depositTimeSlice i t` of a nonnegative solution to
`divFlow i = ι₀[μ] - ι_ω[ν]` (`μ ∈ ProbDistSet V`) lies in the unit cube `[0, 1]^E`. -/
theorem depositTimeSlice_mem_unitCube [Fintype V] {T : ℕ}
    {i : Edge (depositDigraph G T) → ℝ} (hi : i ∈ orthant (Edge (depositDigraph G T)))
    {μ ν : V → ℝ} (hμ : μ ∈ ProbDistSet V)
    (hdiv : divFlow i = depositInitInc T μ - depositEndInc T ν)
    (t : Fin T) (e : Edge G) :
    0 ≤ depositTimeSlice i t e ∧ depositTimeSlice i t e ≤ 1 := by
  obtain ⟨h0, hant⟩ := sum_depositTimeSlice_eq_one_and_antitone hi hμ hdiv
  have hsum_le : ∀ k : ℕ, ∀ hk : k < T, ∑ e' : Edge G, depositTimeSlice i ⟨k, hk⟩ e' ≤ 1 := by
    intro k; induction k with
    | zero => intro hk; exact (h0 hk).le
    | succ k ih =>
      intro hk; exact (hant ⟨k, Nat.lt_of_succ_lt hk⟩ hk).trans (ih (Nat.lt_of_succ_lt hk))
  exact ⟨hi (timeEdge e t).toDeposit, (Finset.single_le_sum (f := depositTimeSlice i t)
    (fun e' _ ↦ hi (timeEdge e' t).toDeposit) (Finset.mem_univ e)).trans (hsum_le t.val t.isLt)⟩

/-- Lift an `ArrowWalk` in `G` of length at most `T` to `timeDigraph G T` starting at time `0`. -/
def arrowWalkLiftTime (T : ℕ) {x : V} :
    ∀ {y : V} (p : ArrowWalk G.AdjHom x y) (hp : @Quiver.Path.length V ⟨G.AdjHom⟩ x y p ≤ T),
      ArrowWalk (timeDigraph G T).AdjHom (x, 0)
        (y, ⟨@Quiver.Path.length V ⟨G.AdjHom⟩ x y p, Nat.lt_succ_of_le hp⟩)
  | _, @Quiver.Path.nil _ .(_) _, _ => ArrowWalk.nil (x, 0)
  | _, @Quiver.Path.cons _ .(_) _ _ _ p a, hp =>
    (arrowWalkLiftTime T p (Nat.le_of_succ_le hp)).cons ⟨⟨rfl, a.down⟩⟩

private lemma arrowWalkLiftTime_length (T : ℕ) {x : V} :
    ∀ {y : V} (p : ArrowWalk G.AdjHom x y) (hp : @Quiver.Path.length V ⟨G.AdjHom⟩ x y p ≤ T),
      @Quiver.Path.length (V × Fin (T + 1)) ⟨(timeDigraph G T).AdjHom⟩ _ _
        (arrowWalkLiftTime T p hp) = @Quiver.Path.length V ⟨G.AdjHom⟩ x y p
  | _, @Quiver.Path.nil _ .(_) _, _ => rfl
  | _, @Quiver.Path.cons _ .(_) _ _ _ p _, hp =>
    congrArg (· + 1) (arrowWalkLiftTime_length T p (Nat.le_of_succ_le hp))

/-- Lift a walk `w : Walk G` of length `w.length ≤ T` to `timeDigraph G T`, starting at `(w.src, 0)`
and ending at `(w.dst, ⟨w.length, _⟩)`. -/
def walkLiftTime (T : ℕ) (w : Walk G) (hw : w.length ≤ T) : Walk (timeDigraph G T) :=
  ⟨(w.src, 0), (w.dst, ⟨w.length, Nat.lt_succ_of_le hw⟩), arrowWalkLiftTime T w.walk hw⟩

@[simp, grind =] theorem walkLiftTime_src (T : ℕ) (w : Walk G) (hw : w.length ≤ T) :
    (walkLiftTime T w hw).src = (w.src, 0) := rfl
@[simp, grind =] theorem walkLiftTime_dst (T : ℕ) (w : Walk G) (hw : w.length ≤ T) :
    (walkLiftTime T w hw).dst = (w.dst, ⟨w.length, Nat.lt_succ_of_le hw⟩) := rfl
@[simp, grind =] theorem walkLiftTime_length (T : ℕ) (w : Walk G) (hw : w.length ≤ T) :
    (walkLiftTime T w hw).length = w.length := arrowWalkLiftTime_length T w.walk hw

/-- Lift a walk `w : Walk G` with `1 ≤ w.length ≤ T` to `depositDigraph G T`, traversing
`((x₀, 0), ..., (x_ℓ, ℓ), (x_ℓ, ω))`. -/
def walkLiftDeposit (T : ℕ) (w : Walk G) (h1 : 1 ≤ w.length) (hT : w.length ≤ T) :
    Walk (depositDigraph G T) :=
  walkToDeposit T (walkLiftTime T w hT) (by simpa using h1)

@[simp, grind =] theorem walkLiftDeposit_src (T : ℕ) (w : Walk G) (h1 : 1 ≤ w.length)
    (hT : w.length ≤ T) : (walkLiftDeposit T w h1 hT).src = (w.src, Sum.inl 0) := rfl
@[simp, grind =] theorem walkLiftDeposit_dst (T : ℕ) (w : Walk G) (h1 : 1 ≤ w.length)
    (hT : w.length ≤ T) : (walkLiftDeposit T w h1 hT).dst = (w.dst, Sum.inr ()) := rfl

private lemma list_sum_map_one {α : Type*} (l : List α) :
    (l.map (fun _ ↦ (1 : ℝ≥0∞))).sum = (l.length : ℝ≥0∞) := by
  induction l with | nil => simp | cons _ _ _ => simp [add_comm]

private lemma walkLengthENN_depositTimeIndicator_walkToDeposit (T : ℕ)
    (w' : Walk (timeDigraph G T)) (hw : 1 ≤ w'.dst.2.val) :
    walkLengthENN (depositTimeIndicator T) (walkToDeposit T w' hw) = (w'.length : ℝ≥0∞) := by
  rw [walkLengthENN_def, walkToDeposit_edgeList, List.map_append, List.map_map, List.sum_append,
    List.map_singleton, List.sum_singleton, depositTimeIndicator_depositEdge, add_zero,
    List.map_congr_left (f := depositTimeIndicator T ∘ Edge.toDeposit)
      (g := fun _ ↦ (1 : ℝ≥0∞)) fun e' _ ↦ depositTimeIndicator_toDeposit T e',
    list_sum_map_one, Walk.length_edgeList]

@[simp, grind =] theorem walkLengthENN_depositTimeIndicator_walkLiftDeposit (T : ℕ) (w : Walk G)
    (h1 : 1 ≤ w.length) (hT : w.length ≤ T) :
    walkLengthENN (depositTimeIndicator T) (walkLiftDeposit T w h1 hT) = (w.length : ℝ≥0∞) := by
  dsimp only [walkLiftDeposit]
  rw [walkLengthENN_depositTimeIndicator_walkToDeposit, walkLiftTime_length]

private def arrowWalkTimeProj {T : ℕ} {a : V × Fin (T + 1)} :
    ∀ {b : V × Fin (T + 1)},
      ArrowWalk (timeDigraph G T).AdjHom a b → ArrowWalk G.AdjHom a.1 b.1
  | _, @Quiver.Path.nil _ .(_) _ => ArrowWalk.nil a.1
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e => (arrowWalkTimeProj p).cons ⟨e.down.2⟩

private lemma arrowWalkTimeProj_length {T : ℕ} {a : V × Fin (T + 1)} :
    ∀ {b : V × Fin (T + 1)} (p : ArrowWalk (timeDigraph G T).AdjHom a b),
      @Quiver.Path.length V ⟨G.AdjHom⟩ _ _ (arrowWalkTimeProj p) =
        @Quiver.Path.length (V × Fin (T + 1)) ⟨(timeDigraph G T).AdjHom⟩ _ _ p
  | _, @Quiver.Path.nil _ .(_) _ => rfl
  | _, @Quiver.Path.cons _ .(_) _ _ _ p _ =>
    congrArg (· + 1) (arrowWalkTimeProj_length p)

private def walkTimeProj {T : ℕ} (w' : Walk (timeDigraph G T)) : Walk G :=
  ⟨w'.src.1, w'.dst.1, arrowWalkTimeProj w'.walk⟩

private lemma walk_length_pos_of_inl_inr' {T : ℕ} {w : Walk (depositDigraph G T)}
    {x y : V} {t : Fin (T + 1)} (hs : w.src = (x, Sum.inl t)) (hd : w.dst = (y, Sum.inr ())) :
    1 ≤ w.length := by
  by_contra h0
  have hw := Walk.eq_nil_of_length_zero (Nat.eq_zero_of_not_pos h0)
  exact Sum.inl_ne_inr ((congrArg Prod.snd hs).symm.trans
    (((congrArg Walk.src hw).trans (congrArg Walk.dst hw).symm) ▸ congrArg Prod.snd hd))

/-- Pairwise diameter equality (`main.tex` line 1994): under disjoint supports
`Disjoint {x | 0 < μ x} {y | 0 < ν y}` and `pairDiam unitWeight {0 < μ} {0 < ν} ≤ T`,
the `depositTimeIndicator T` pairwise diameter between `{0 < ι₀[μ]}` and `{0 < ι_ω[ν]}` equals
`pairDiam unitWeight {0 < μ} {0 < ν}`. -/
theorem pairDiam_deposit_timeIndicator_eq [Finite V] (T : ℕ) (μ ν : V → ℝ)
    (hdisj : Disjoint {x : V | 0 < μ x} {y : V | 0 < ν y})
    (hT : pairDiam (unitWeight (G := G)) {x : V | 0 < μ x} {y : V | 0 < ν y} ≤ (T : ℝ≥0∞)) :
    pairDiam (depositTimeIndicator (G := G) T)
        {p : V × (Fin (T + 1) ⊕ Unit) | 0 < depositInitInc T μ p}
        {p : V × (Fin (T + 1) ⊕ Unit) | 0 < depositEndInc T ν p} =
      pairDiam (unitWeight (G := G)) {x : V | 0 < μ x} {y : V | 0 < ν y} := by
  have hed_eq : ∀ {x y : V}, 0 < μ x → 0 < ν y →
      edistWeight (depositTimeIndicator (G := G) T) (x, Sum.inl 0) (y, Sum.inr ()) =
        edistWeight (unitWeight (G := G)) x y := fun {x y} hx hy ↦ by
    have hxy : x ≠ y := fun h ↦ Set.disjoint_left.1 hdisj hx (h ▸ hy)
    have hle_T : edistWeight (unitWeight (G := G)) x y ≤ (T : ℝ≥0∞) :=
      (edistWeight_le_pairDiam (ξ := unitWeight (G := G)) hx hy).trans hT
    obtain ⟨w₀, hw₀s, hw₀d⟩ := (edistWeight_ne_top_iff_nonempty_walk (fun _ ↦ by simp) x y).1
      (ne_top_of_le_ne_top (ENNReal.natCast_ne_top T) hle_T)
    obtain ⟨sw, hsws, hswd, hswlen⟩ :=
      exists_simple_geodesic_of_nonempty_walk (unitWeight (G := G)) ⟨w₀, hw₀s, hw₀d⟩
    have hsw1 : 1 ≤ sw.1.length := by
      by_contra h0
      have hn := Walk.eq_nil_of_length_zero (Nat.eq_zero_of_not_pos h0)
      exact hxy (hsws.symm.trans ((congrArg Walk.src hn).trans
        ((Walk.dst_nil sw.1.src).symm ▸ (congrArg Walk.dst hn).symm.trans hswd)))
    have hswT : sw.1.length ≤ T := Nat.cast_le.1 <| by
      rw [← walkLengthENN_unitWeight (G := G), hswlen]; exact hle_T
    refine le_antisymm ?_ ?_
    · refine (edistWeight_le_walkLengthENN (depositTimeIndicator T)
        ((walkLiftDeposit_src T sw.1 hsw1 hswT).trans (by simp [hsws]))
        ((walkLiftDeposit_dst T sw.1 hsw1 hswT).trans (by simp [hswd]))).trans_eq ?_
      rw [walkLengthENN_depositTimeIndicator_walkLiftDeposit, ← walkLengthENN_unitWeight, hswlen]
    · rw [edistWeight_def]; refine le_iInf fun w ↦ ?_
      have hlen := walk_length_pos_of_inl_inr' w.2.1 w.2.2
      have hdst : w.1.dst.2 = Sum.inr () := congrArg Prod.snd w.2.2
      let w' := walkRestrict T w.1 hdst hlen
      have hsrc : (walkTimeProj w').src = x :=
        congrArg Prod.fst ((walkRestrict_src T w.1 hdst hlen).trans w.2.1)
      have hdstp : (walkTimeProj w').dst = y :=
        (walkRestrict_dst_fst T w.1 hdst hlen).trans (congrArg Prod.fst w.2.2)
      have hproj := edistWeight_le_walkLengthENN (unitWeight (G := G)) hsrc hdstp
      rwa [walkLengthENN_unitWeight, show (walkTimeProj w').length = w'.length from
        arrowWalkTimeProj_length w'.walk,
        ← walkLengthENN_depositTimeIndicator_walkToDeposit T w' (one_le_walkRestrict_dst _ _ _ _),
        walkToDeposit_walkRestrict] at hproj
  refine le_antisymm (pairDiam_le_iff.2 fun p hp q hq ↦ ?_)
    (pairDiam_le_iff.2 fun x hx y hy ↦ ?_)
  · rcases p with ⟨x, t | u⟩
    · rcases q with ⟨y, s | v⟩
      · simp at hq
      · cases v; simp only [Set.mem_ofPred_eq, depositInitInc_inl] at hp
        split_ifs at hp with ht
        · subst ht; have hqy : 0 < ν y := by simpa using hq
          rw [hed_eq hp hqy]; exact edistWeight_le_pairDiam hp hqy
        · simp at hp
    · cases u; simp at hp
  · rw [← hed_eq hx hy]
    exact edistWeight_le_pairDiam (A := {p | 0 < depositInitInc T μ p})
      (B := {p | 0 < depositEndInc T ν p}) (by simpa) (by simpa)

private lemma unit_edge_eq (G : Digraph Unit) (e : Edge G) :
    e = Edge.mk' (G := G) (x := ()) (y := ()) e.adj := Edge.ext rfl rfl

/-- Counterexample showing that `thm:fin_prop2` (`main.tex` lines 1956–2001) fails without the
disjoint-support assumption `Disjoint {0 < μ} {0 < ν}`: on `V = Unit` with a self-loop (`diam = 0`),
`T = 1`, `μ = ν = 1`, and `H(j, t) = j(e)` (`m = M = 1`), the dynamic Beckmann equations admit a
solution active at `t = 1` despite `pairDiam unitWeight {0 < μ} {0 < ν} = 0`. -/
theorem thm_fin_prop2_counterexample_non_disjoint :
    ∃ (G : Digraph Unit) (T : ℕ) (H : (Edge G → ℝ) → ℕ → ℝ) (m M : ℝ) (μ ν : Unit → ℝ)
      (i : Edge (depositDigraph G T) → ℝ) (u : Unit × (Fin (T + 1) ⊕ Unit) → ℝ),
      0 < m ∧ m ≤ M ∧ μ ∈ ProbDistSet Unit ∧ ν ∈ ProbDistSet Unit ∧
      pairDiam (unitWeight (G := G)) Set.univ Set.univ ≤ (T : ℝ≥0∞) ∧
      (∀ t ∈ Finset.Icc 1 T, ContDiffOn ℝ 1 (fun j ↦ H j t) (orthant (Edge G))) ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ j, (∀ e, 0 ≤ j e ∧ j e ≤ 1) →
        ∀ e, m ≤ gradWithin (fun k ↦ H k t) j e ∧ gradWithin (fun k ↦ H k t) j e ≤ M) ∧
      (∀ e : Edge (depositDigraph G T),
        min (i e) (gradWithin (depositTimeSumPotential T H) i e - gradNode u e) = 0) ∧
      divFlow i = depositInitInc T μ - depositEndInc T ν ∧
      ∃ t : Fin T, depositTimeSlice i t ≠ 0 ∧
        ENNReal.ofReal (M / m) *
            pairDiam (unitWeight (G := G)) {x : Unit | 0 < μ x} {y : Unit | 0 < ν y} <
          ((t.val + 1 : ℕ) : ℝ≥0∞) := by
  classical
  let G : Digraph Unit := ⟨fun _ _ ↦ True⟩
  let e₀ : Edge G := Edge.mk' (G := G) (x := ()) (y := ()) trivial
  let H : (Edge G → ℝ) → ℕ → ℝ := fun j _ ↦ j e₀
  let μ : Unit → ℝ := fun _ ↦ 1; let ν : Unit → ℝ := fun _ ↦ 1
  let i : Edge (depositDigraph G 1) → ℝ := fun _ ↦ 1
  let u : Unit × (Fin 2 ⊕ Unit) → ℝ := fun p ↦ match p.2 with
    | Sum.inl t => if t = 0 then 0 else 1 | Sum.inr () => 1
  have hH_c1 : ∀ t ∈ Finset.Icc 1 1, ContDiffOn ℝ 1 (fun j ↦ H j t) (orthant (Edge G)) :=
    fun _ _ ↦ (ContinuousLinearMap.proj e₀ : (Edge G → ℝ) →L[ℝ] ℝ).contDiff.contDiffOn
  have hH_grad : ∀ t : ℕ, ∀ j ∈ orthant (Edge G), ∀ e : Edge G,
      gradWithin (fun k ↦ H k t) j e = 1 := fun t j hj e ↦ by
    obtain rfl : e = e₀ := unit_edge_eq G e
    have hfd : HasFDerivWithinAt (fun k : Edge G → ℝ ↦ H k t)
        (ContinuousLinearMap.proj e₀ : (Edge G → ℝ) →L[ℝ] ℝ) (orthant (Edge G)) j :=
      ((ContinuousLinearMap.proj e₀ : (Edge G → ℝ) →L[ℝ] ℝ).hasFDerivAt (x := j)).hasFDerivWithinAt
    rw [gradWithin_apply, partialDerivWithin_def, hfd.fderivWithin (uniqueDiffOn_orthant _ j hj)]
    simp [basisVec_apply_self]
  have hpd_zero : pairDiam (unitWeight (G := G)) {x : Unit | 0 < μ x} {y : Unit | 0 < ν y} = 0 :=
    le_antisymm (pairDiam_le_iff.2 fun ⟨⟩ _ ⟨⟩ _ ↦ by simp) zero_le
  have hmin : ∀ e : Edge (depositDigraph G 1),
      min (i e) (gradWithin (depositTimeSumPotential 1 H) i e - gradNode u e) = 0 := fun e ↦ by
    have hi_orth : i ∈ orthant (Edge (depositDigraph G 1)) := fun _ ↦ zero_le_one
    rcases (depositEdgeEquiv G 1).symm.surjective e with ⟨e' | ⟨⟨⟩, s⟩, rfl⟩
    · obtain ⟨⟨e₁, s⟩, rfl⟩ := (timeEdgeEquiv G 1).symm.surjective e'
      obtain rfl : s = 0 := Subsingleton.elim s 0
      change min (i (timeEdge e₁ 0).toDeposit)
        (gradWithin (depositTimeSumPotential 1 H) i (timeEdge e₁ 0).toDeposit -
          gradNode u (timeEdge e₁ 0).toDeposit) = 0
      rw [gradWithin_depositTimeSumPotential_toDeposit 1
          (fun r ↦ hH_c1 (r.val + 1) (by fin_cases r; simp)) hi_orth e₁ 0,
        hH_grad 1 (depositTimeSlice i 0) (fun e' ↦ hi_orth (timeEdge e' 0).toDeposit) e₁,
        gradNode_def]
      norm_num [i, u, Edge.toDeposit_src, Edge.toDeposit_dst, timeEdge_src, timeEdge_dst]
    · obtain rfl : s = 0 := Subsingleton.elim s 0
      change min (i (depositEdge G 1 () 0))
        (gradWithin (depositTimeSumPotential 1 H) i (depositEdge G 1 () 0) -
          gradNode u (depositEdge G 1 () 0)) = 0
      rw [gradWithin_depositTimeSumPotential_depositEdge 1
          (fun r ↦ hH_c1 (r.val + 1) (by fin_cases r; simp)) hi_orth () 0, gradNode_def]
      norm_num [i, u, depositEdge_src, depositEdge_dst]
  have huniv : (Finset.univ : Finset (Edge G)) = {e₀} := by
    ext e; simp [show e = e₀ from unit_edge_eq G e]
  have hdiv : divFlow i = depositInitInc 1 μ - depositEndInc 1 ν := by
    ext ⟨⟨⟩, a⟩; rcases a with t | ⟨⟩
    · fin_cases t
      · change divFlow i ((), Sum.inl 0) = (depositInitInc 1 μ - depositEndInc 1 ν) ((), Sum.inl 0)
        rw [divFlow_deposit_inl_zero (T := 1) (by decide)]
        simp [huniv, i, μ, depositTimeSlice_apply]
      · change divFlow i ((), Sum.inl ((0 : Fin 1).succ)) =
          (depositInitInc 1 μ - depositEndInc 1 ν) ((), Sum.inl ((0 : Fin 1).succ))
        rw [divFlow_deposit_inl_succ]; simp [huniv, i, depositTimeSlice_apply]
    · rw [Pi.sub_apply, depositInitInc_inr, depositEndInc_inr, zero_sub, divFlow_eq_sum]
      have hsrc : ∀ e : Edge (depositDigraph G 1), e.src ≠ ((), Sum.inr ()) := fun e h ↦
        depositDigraph_not_adj_inr G 1 () e.dst (h ▸ e.adj)
      have hdst : ∀ e : Edge (depositDigraph G 1), e.dst = ((), Sum.inr ()) ↔
          e = depositEdge G 1 () 0 := fun e ↦ ⟨fun he ↦ by
        rcases (depositEdgeEquiv G 1).symm.surjective e with ⟨e' | ⟨⟨⟩, s⟩, rfl⟩
        · exact absurd (congrArg Prod.snd he) Sum.inl_ne_inr
        · obtain rfl : s = 0 := Subsingleton.elim s 0; rfl, fun he ↦ he ▸ rfl⟩
      simp only [hsrc, ↓reduceIte, Finset.sum_const_zero, zero_sub]
      rw [Finset.sum_eq_single (depositEdge G 1 () 0)
          (fun e _ hne ↦ ite_eq_right_iff.2 fun h ↦ absurd ((hdst e).1 h) hne)
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [i, ν]
  refine ⟨G, 1, H, 1, 1, μ, ν, i, u, one_pos, le_rfl,
    mem_probDistSet_iff_sum.2 ⟨fun _ ↦ zero_le_one, by simp [μ]⟩,
    mem_probDistSet_iff_sum.2 ⟨fun _ ↦ zero_le_one, by simp [ν]⟩,
    pairDiam_le_iff.2 fun ⟨⟩ _ ⟨⟩ _ ↦ by simp, hH_c1, fun t _ j hj e ↦ by
      have hg := hH_grad t j (fun e' ↦ (hj e').1) e; exact ⟨hg.ge, hg.le⟩,
    hmin, hdiv, (0 : Fin 1), fun h ↦ by
      have := congrFun h e₀; simp [depositTimeSlice_apply, i] at this,
    by rw [hpd_zero, mul_zero]; simp⟩

private lemma deposit_walk_first_edge_of_length_pos {U : Type*} {D : Digraph U} {w : Walk D}
    (hlen : 1 ≤ w.length) : ∃ e : Edge D, e.src = w.src ∧ w.memEdge e := by
  induction w using Walk.induction with
  | nil _ => simp at hlen
  | cons w e h ih =>
    by_cases hw0 : w.length = 0
    · exact ⟨e, by rw [Walk.src_cons, ← h, Walk.eq_nil_of_length_zero hw0, Walk.dst_nil,
        Walk.src_nil], (Walk.memEdge_cons w e e h).2 (Or.inr rfl)⟩
    · obtain ⟨e₀, hs, hm⟩ := ih (Nat.pos_of_ne_zero hw0)
      exact ⟨e₀, hs, (Walk.memEdge_cons w e₀ e h).2 (Or.inl hm)⟩

private lemma deposit_walk_last_edge_of_length_pos {U : Type*} {D : Digraph U} {w : Walk D}
    (hlen : 1 ≤ w.length) : ∃ e : Edge D, e.dst = w.dst ∧ w.memEdge e := by
  induction w using Walk.induction with
  | nil _ => simp at hlen
  | cons w e h _ => exact ⟨e, rfl, (Walk.memEdge_cons w e e h).2 (Or.inr rfl)⟩

private lemma sum_ite_pos_of_mem {α β : Type*} [Fintype α] [DecidableEq β] (proj : α → β)
    {b : β} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) {a₀ : α} (hp : proj a₀ = b) (ha₀ : 0 < f a₀) :
    0 < ∑ a : α, if proj a = b then f a else 0 :=
  ha₀.trans_le <| by
    have hle := Finset.single_le_sum (f := fun a ↦ if proj a = b then f a else 0)
      (fun a _ ↦ by split_ifs <;> [exact hf a; exact le_rfl]) (Finset.mem_univ a₀)
    rwa [ite_eq_left_iff.2 fun h ↦ absurd hp h] at hle

private lemma exists_deposit_bwd_walk [Fintype V] {T : ℕ} {i : Edge (depositDigraph G T) → ℝ}
    (hi : ∀ e, 0 ≤ i e) (hmid : ∀ x : V, ∀ s : Fin T, divFlow i (x, Sum.inl s.succ) = 0) :
    ∀ (k : ℕ) (s : Fin (T + 1)) (_ : s.val = k) (x : V),
      (∃ e : Edge (depositDigraph G T), e.src = (x, Sum.inl s) ∧ 0 < i e) →
      ∃ (x₀ : V) (w : Walk (depositDigraph G T)),
        w.src = (x₀, Sum.inl 0) ∧ w.dst = (x, Sum.inl s) ∧
        (∀ e, w.memEdge e → 0 < i e) ∧
        walkLengthENN (depositTimeIndicator T) w = (k : ℝ≥0∞) := by
  classical
  intro k; induction k with
  | zero =>
    intro s hs x _; obtain rfl : s = 0 := Fin.ext hs
    exact ⟨x, Walk.nil _, rfl, rfl, fun _ h ↦ absurd h (Walk.not_memEdge_nil _ _), by simp⟩
  | succ k ih =>
    intro s hs x ⟨e_out, he_src, he_pos⟩
    have hdiv0 : divFlow i (x, Sum.inl s) = 0 :=
      (show s = (⟨k, by have := s.isLt; omega⟩ : Fin T).succ from Fin.ext (by simp [hs])) ▸
        hmid x ⟨k, by have := s.isLt; omega⟩
    have hout_pos := sum_ite_pos_of_mem Edge.src hi he_src he_pos
    have hin_pos : (∑ _ : Edge (depositDigraph G T), (0 : ℝ)) <
        ∑ e : Edge (depositDigraph G T), if e.dst = (x, Sum.inl s) then i e else 0 := by
      rw [divFlow_eq_sum] at hdiv0; simp only [Finset.sum_const_zero]; linarith
    obtain ⟨e_in, _, he_in⟩ := Finset.exists_lt_of_sum_lt hin_pos
    split_ifs at he_in with hed
    · rcases (depositEdgeEquiv G T).symm.surjective e_in with ⟨e' | ⟨y, t'⟩, rfl⟩
      · obtain ⟨⟨e₁, t⟩, rfl⟩ := (timeEdgeEquiv G T).symm.surjective e'
        have ht_val : t.val = k := by
          have := congrArg Prod.snd hed
          simp only [depositEdgeEquiv_symm_inl, timeEdgeEquiv_symm_apply, Edge.toDeposit_dst,
            timeEdge_dst, Sum.inl.injEq, Fin.ext_iff, Fin.val_succ] at this; omega
        obtain ⟨x₀, w', hw's, hw'd, hw'm, hw'len⟩ := ih t.castSucc (by simpa using ht_val) e₁.src
          ⟨(timeEdge e₁ t).toDeposit, by simp, he_in⟩
        refine ⟨x₀, w'.cons (timeEdge e₁ t).toDeposit (by simpa using hw'd), hw's, hed,
          fun e he ↦ ?_, ?_⟩
        · rcases (Walk.memEdge_cons _ _ _ _).1 he with h1 | rfl <;> [exact hw'm e h1; exact he_in]
        · rw [walkLengthENN_cons, hw'len, depositTimeIndicator_toDeposit, Nat.cast_add,
            Nat.cast_one]
      · simp at hed
    · exact absurd he_in (lt_irrefl 0)

private lemma exists_deposit_fwd_walk [Fintype V] {T : ℕ} {i : Edge (depositDigraph G T) → ℝ}
    (hi : ∀ e, 0 ≤ i e) (hmid : ∀ x : V, ∀ s : Fin T, divFlow i (x, Sum.inl s.succ) = 0) :
    ∀ (n : ℕ) (s : Fin (T + 1)) (_ : T - s.val = n) (_ : 1 ≤ s.val) (y : V),
      (∃ e : Edge (depositDigraph G T), e.dst = (y, Sum.inl s) ∧ 0 < i e) →
      ∃ (y₀ : V) (w : Walk (depositDigraph G T)),
        w.src = (y, Sum.inl s) ∧ w.dst = (y₀, Sum.inr ()) ∧ ∀ e, w.memEdge e → 0 < i e := by
  classical
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hns hs1 y ⟨e_in, he_dst, he_pos⟩
    have hdiv0 : divFlow i (y, Sum.inl s) = 0 :=
      (show s = (⟨s.val - 1, by have := s.isLt; omega⟩ : Fin T).succ from
        Fin.ext (by simp; omega)) ▸ hmid y ⟨s.val - 1, by have := s.isLt; omega⟩
    have hin_pos := sum_ite_pos_of_mem Edge.dst hi he_dst he_pos
    have hout_pos : (∑ _ : Edge (depositDigraph G T), (0 : ℝ)) <
        ∑ e : Edge (depositDigraph G T), if e.src = (y, Sum.inl s) then i e else 0 := by
      rw [divFlow_eq_sum] at hdiv0; simp only [Finset.sum_const_zero]; linarith
    obtain ⟨e_out, _, he_out⟩ := Finset.exists_lt_of_sum_lt hout_pos
    split_ifs at he_out with hes
    · rcases (depositEdgeEquiv G T).symm.surjective e_out with ⟨e' | ⟨z, t'⟩, rfl⟩
      · obtain ⟨⟨e₁, t⟩, rfl⟩ := (timeEdgeEquiv G T).symm.surjective e'
        have ht_val : t.val = s.val := by
          have := congrArg Prod.snd hes
          simp only [depositEdgeEquiv_symm_inl, timeEdgeEquiv_symm_apply, Edge.toDeposit_src,
            timeEdge_src, Sum.inl.injEq, Fin.ext_iff, Fin.val_castSucc] at this; exact this
        have hlt : T - t.succ.val < n := by have := t.isLt; simp only [Fin.val_succ]; omega
        obtain ⟨y₀, w', hw's, hw'd, hw'm⟩ := ih (T - t.succ.val) hlt t.succ rfl
          (by simp [Fin.val_succ]) e₁.dst ⟨(timeEdge e₁ t).toDeposit, by simp, he_out⟩
        refine ⟨y₀, (Walk.single (timeEdge e₁ t).toDeposit).comp w' (by simpa using hw's.symm),
          by simpa using hes, hw'd, fun e he ↦ ?_⟩
        rcases (Walk.memEdge_comp _ _ _ _).1 he with h1 | h2
        · rw [Walk.memEdge_single] at h1; exact h1 ▸ he_out
        · exact hw'm e h2
      · refine ⟨z, Walk.single (depositEdge G T z t'), by simpa using hes, by simp, fun e he ↦ ?_⟩
        rw [Walk.memEdge_single] at he; exact he ▸ he_out
    · exact absurd he_out (lt_irrefl 0)

private lemma walkLengthENN_mul_indicator {U : Type*} {D : Digraph U}
    {ξ ind : Edge D → ℝ≥0∞} {a b : ℝ≥0∞} (hab : ∀ e : Edge D, a * ind e ≤ ξ e ∧ ξ e ≤ b * ind e)
    (w : Walk D) :
    a * walkLengthENN ind w ≤ walkLengthENN ξ w ∧ walkLengthENN ξ w ≤ b * walkLengthENN ind w := by
  induction w using Walk.induction with
  | nil _ => simp
  | cons _ e _ ih =>
    exact ⟨by simpa [walkLengthENN_cons, mul_add] using add_le_add ih.1 (hab e).1,
      by simpa [walkLengthENN_cons, mul_add] using add_le_add ih.2 (hab e).2⟩

private lemma pairDiam_le_mul_depositTimeIndicator [Finite V] {T : ℕ}
    {ξ : Edge (depositDigraph G T) → ℝ≥0∞} {M : ℝ≥0∞} (hM0 : M ≠ 0)
    (hM : ∀ e : Edge (depositDigraph G T), ξ e ≤ M * depositTimeIndicator T e)
    (A B : Set (V × (Fin (T + 1) ⊕ Unit))) :
    pairDiam ξ A B ≤ M * pairDiam (depositTimeIndicator (G := G) T) A B :=
  pairDiam_le_iff.2 fun p hp q hq ↦ by
    by_cases hw : ∃ w : Walk (depositDigraph G T), w.src = p ∧ w.dst = q
    · obtain ⟨sw, hs, hd, hlen⟩ :=
        exists_simple_geodesic_of_nonempty_walk (depositTimeIndicator (G := G) T) hw
      exact (edistWeight_le_walkLengthENN ξ hs hd).trans
        ((walkLengthENN_mul_indicator (a := 0) (fun e ↦ ⟨by simp, hM e⟩) sw.1).2.trans
          (hlen ▸ mul_le_mul_right (edistWeight_le_pairDiam hp hq) M))
    · have htop : edistWeight (depositTimeIndicator (G := G) T) p q = ⊤ := by_contra fun hne ↦
        hw ((edistWeight_ne_top_iff_nonempty_walk (fun e ↦ by
          rcases (depositEdgeEquiv G T).symm.surjective e with ⟨e' | ⟨z, s⟩, rfl⟩ <;> simp)
          p q).1 hne)
      rw [top_le_iff.1 (htop.symm.le.trans (edistWeight_le_pairDiam hp hq)), ENNReal.mul_top hM0]
      exact le_top

/-- **Dynamic finite propagation** (`thm:fin_prop2`, `main.tex` lines 1956–2001, repaired with
disjoint supports `Disjoint {0 < μ} {0 < ν}` and `pairDiam unitWeight {0 < μ} {0 < ν} ≤ T`):
for any solution `(i, u)` of the dynamic Beckmann equations on `G^{T,ω}` with `0 < m ≤ ∇H ≤ M` on
`[0, 1]^E`, every active time slice `t : Fin T` satisfies
`t + 1 ≤ (M / m) * pairDiam unitWeight {0 < μ} {0 < ν}` in `ℝ≥0∞`.
Note: `ν ∈ ProbDistSet V` is not required by the proof once `divFlow i = ι₀[μ] - ι_ω[ν]` holds,
so omitting it strictly generalizes the theorem. -/
theorem dynamic_finite_propagation [Fintype V] {T : ℕ} (H : (Edge G → ℝ) → ℕ → ℝ)
    {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) {μ : V → ℝ} (ν : V → ℝ)
    (hμ : μ ∈ ProbDistSet V)
    (hdisj : Disjoint {x : V | 0 < μ x} {y : V | 0 < ν y})
    (hT : pairDiam (unitWeight (G := G)) {x : V | 0 < μ x} {y : V | 0 < ν y} ≤ (T : ℝ≥0∞))
    (hH : ∀ t ∈ Finset.Icc 1 T, ContDiffOn ℝ 1 (fun j ↦ H j t) (orthant (Edge G)))
    (hgrad : ∀ t ∈ Finset.Icc 1 T, ∀ j, (∀ e, 0 ≤ j e ∧ j e ≤ 1) →
      ∀ e, m ≤ gradWithin (fun k ↦ H k t) j e ∧ gradWithin (fun k ↦ H k t) j e ≤ M)
    {i : Edge (depositDigraph G T) → ℝ} {u : V × (Fin (T + 1) ⊕ Unit) → ℝ}
    (hmin : ∀ e : Edge (depositDigraph G T),
      min (i e) (gradWithin (depositTimeSumPotential T H) i e - gradNode u e) = 0)
    (hdiv : divFlow i = depositInitInc T μ - depositEndInc T ν)
    (t : Fin T) (ht : depositTimeSlice i t ≠ 0) :
    ((t.val + 1 : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal (M / m) *
      pairDiam (unitWeight (G := G)) {x : V | 0 < μ x} {y : V | 0 < ν y} := by
  classical
  have hi_orth : i ∈ orthant (Edge (depositDigraph G T)) := fun e ↦ (hmin e) ▸ min_le_left _ _
  obtain ⟨e₀, he₀_pos⟩ : ∃ e₀ : Edge G, 0 < depositTimeSlice i t e₀ := by
    by_contra hnone; push Not at hnone; apply ht; ext e
    exact le_antisymm (hnone e) (hi_orth (timeEdge e t).toDeposit)
  have hmid : ∀ x : V, ∀ s : Fin T, divFlow i (x, Sum.inl s.succ) = 0 :=
    fun x s ↦ by simp [hdiv, Fin.succ_ne_zero s]
  obtain ⟨x₀, wB, hwBs, hwBd, hwBm, hwBind⟩ :=
    exists_deposit_bwd_walk hi_orth hmid t.val t.castSucc (by simp) e₀.src
      ⟨(timeEdge e₀ t).toDeposit, by simp, he₀_pos⟩
  obtain ⟨y₀, wF, hwFs, hwFd, hwFm⟩ :=
    exists_deposit_fwd_walk hi_orth hmid (T - t.succ.val) t.succ rfl (by simp) e₀.dst
      ⟨(timeEdge e₀ t).toDeposit, by simp, he₀_pos⟩
  let wMid : Walk (depositDigraph G T) := wB.cons (timeEdge e₀ t).toDeposit (by simpa using hwBd)
  let wBar : Walk (depositDigraph G T) := wMid.comp wF (by simpa [wMid] using hwFs.symm)
  have hwBar_mem : ∀ e, wBar.memEdge e → 0 < i e := fun e he ↦ by
    rcases (Walk.memEdge_comp _ _ _ _).1 he with h1 | h2
    · rcases (Walk.memEdge_cons _ _ _ _).1 h1 with h11 | rfl <;> [exact hwBm e h11; exact he₀_pos]
    · exact hwFm e h2
  have hx₀_pos : 0 < μ x₀ := by
    obtain ⟨e_f, he_f_src, he_f_mem⟩ :=
      deposit_walk_first_edge_of_length_pos (show 1 ≤ wMid.length by simp [wMid])
    have he_f_pos : 0 < i e_f := by
      rcases (Walk.memEdge_cons _ _ _ _).1 he_f_mem with h1 | rfl <;>
        [exact hwBm e_f h1; exact he₀_pos]
    have hout := sum_ite_pos_of_mem Edge.src hi_orth (he_f_src.trans hwBs) he_f_pos
    have hdiv_x₀ : divFlow i (x₀, Sum.inl 0) = μ x₀ := by simp [hdiv]
    have hzero : (∑ e : Edge (depositDigraph G T),
        if e.dst = (x₀, Sum.inl 0) then i e else 0) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ ite_eq_right_iff.2 fun h ↦ by
        rcases (depositEdgeEquiv G T).symm.surjective e with ⟨e' | ⟨z, s⟩, rfl⟩
        · obtain ⟨⟨e₁, s⟩, rfl⟩ := (timeEdgeEquiv G T).symm.surjective e'
          have := congrArg Prod.snd h; simp [Fin.ext_iff] at this
        · exact absurd (congrArg Prod.snd h) Sum.inr_ne_inl
    rw [divFlow_eq_sum, hzero, sub_zero] at hdiv_x₀; linarith
  have hy₀_pos : 0 < ν y₀ := by
    obtain ⟨e_l, he_l_dst, he_l_mem⟩ :=
      deposit_walk_last_edge_of_length_pos (walk_length_pos_of_inl_inr' hwFs hwFd)
    have hin := sum_ite_pos_of_mem Edge.dst hi_orth (he_l_dst.trans hwFd) (hwFm e_l he_l_mem)
    have hdiv_y₀ : divFlow i (y₀, Sum.inr ()) = -ν y₀ := by simp [hdiv]
    have hzero : (∑ e : Edge (depositDigraph G T),
        if e.src = (y₀, Sum.inr ()) then i e else 0) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ ite_eq_right_iff.2 fun h ↦
        absurd (h ▸ e.adj) (depositDigraph_not_adj_inr G T y₀ e.dst)
    rw [divFlow_eq_sum, hzero, zero_sub] at hdiv_y₀; linarith
  have hH_fin : ∀ s : Fin T, ContDiffOn ℝ 1 (fun j ↦ H j (s.val + 1)) (orthant (Edge G)) :=
    fun s ↦ hH (s.val + 1) (Finset.mem_Icc.2 ⟨by omega, s.isLt⟩)
  let ξ := gradWithin (depositTimeSumPotential T H) i
  have hξ_bd : ∀ e : Edge (depositDigraph G T),
      0 ≤ ξ e ∧ ENNReal.ofReal m * depositTimeIndicator T e ≤ toENNReal ξ e ∧
        toENNReal ξ e ≤ ENNReal.ofReal M * depositTimeIndicator T e := fun e ↦ by
    rcases (depositEdgeEquiv G T).symm.surjective e with ⟨e' | ⟨z, s⟩, rfl⟩
    · obtain ⟨⟨e₁, s⟩, rfl⟩ := (timeEdgeEquiv G T).symm.surjective e'
      have hb := hgrad (s.val + 1) (Finset.mem_Icc.2 ⟨by omega, s.isLt⟩)
        (depositTimeSlice i s) (depositTimeSlice_mem_unitCube hi_orth hμ hdiv s) e₁
      have hg : ξ (timeEdge e₁ s).toDeposit =
          gradWithin (fun j ↦ H j (s.val + 1)) (depositTimeSlice i s) e₁ :=
        gradWithin_depositTimeSumPotential_toDeposit T hH_fin hi_orth e₁ s
      simp only [depositEdgeEquiv_symm_inl, timeEdgeEquiv_symm_apply,
        depositTimeIndicator_toDeposit, mul_one, toENNReal_apply, hg]
      exact ⟨hm.le.trans hb.1, ENNReal.ofReal_le_ofReal hb.1, ENNReal.ofReal_le_ofReal hb.2⟩
    · have hg : ξ (depositEdge G T z s) = 0 :=
        gradWithin_depositTimeSumPotential_depositEdge T hH_fin hi_orth z s
      simp [depositTimeIndicator_depositEdge, hg]
  have hgeo := (isGeodesic_of_constitutive (fun e ↦ (hξ_bd e).1) hmin hwBar_mem).1
  have hlen_ge : ((t.val + 1 : ℕ) : ℝ≥0∞) ≤ walkLengthENN (depositTimeIndicator T) wBar := by
    dsimp only [wBar, wMid]
    rw [walkLengthENN_comp, walkLengthENN_cons, hwBind, depositTimeIndicator_toDeposit,
      Nat.cast_add, Nat.cast_one]; exact le_self_add
  have hchain : ENNReal.ofReal m * ((t.val + 1 : ℕ) : ℝ≥0∞) ≤
      ENNReal.ofReal M * pairDiam (unitWeight (G := G)) {x : V | 0 < μ x} {y : V | 0 < ν y} :=
    calc ENNReal.ofReal m * ((t.val + 1 : ℕ) : ℝ≥0∞)
        ≤ ENNReal.ofReal m * walkLengthENN (depositTimeIndicator T) wBar :=
            mul_le_mul_right hlen_ge _
      _ ≤ walkLengthENN (toENNReal ξ) wBar :=
          (walkLengthENN_mul_indicator (fun e ↦ (hξ_bd e).2) wBar).1
      _ = edistWeight (toENNReal ξ) (x₀, Sum.inl 0) (y₀, Sum.inr ()) := by
          rw [(isGeodesic_iff _ wBar).1 hgeo]; exact congrArg₂ (edistWeight (toENNReal ξ)) hwBs hwFd
      _ ≤ pairDiam (toENNReal ξ) {p | 0 < depositInitInc T μ p} {p | 0 < depositEndInc T ν p} :=
          edistWeight_le_pairDiam (by simpa using hx₀_pos) (by simpa using hy₀_pos)
      _ ≤ ENNReal.ofReal M * pairDiam (depositTimeIndicator (G := G) T)
            {p | 0 < depositInitInc T μ p} {p | 0 < depositEndInc T ν p} :=
          pairDiam_le_mul_depositTimeIndicator
            (ENNReal.ofReal_pos.2 (lt_of_lt_of_le hm hmM)).ne' (fun e ↦ (hξ_bd e).2.2) _ _
      _ = ENNReal.ofReal M * pairDiam (unitWeight (G := G)) {x | 0 < μ x} {y | 0 < ν y} := by
          rw [pairDiam_deposit_timeIndicator_eq T μ ν hdisj hT]
  rw [ENNReal.ofReal_div_of_pos hm, div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hm).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact hchain

/-- Graph-diameter specialization of `dynamic_finite_propagation` under
`pairDiam unitWeight Set.univ Set.univ ≤ T` (`T ≥ diam_1(G)`). -/
theorem dynamic_finite_propagation_of_diam_le [Fintype V] {T : ℕ} (H : (Edge G → ℝ) → ℕ → ℝ)
    {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) {μ : V → ℝ} (ν : V → ℝ)
    (hμ : μ ∈ ProbDistSet V)
    (hdisj : Disjoint {x : V | 0 < μ x} {y : V | 0 < ν y})
    (hT : pairDiam (unitWeight (G := G)) Set.univ Set.univ ≤ (T : ℝ≥0∞))
    (hH : ∀ t ∈ Finset.Icc 1 T, ContDiffOn ℝ 1 (fun j ↦ H j t) (orthant (Edge G)))
    (hgrad : ∀ t ∈ Finset.Icc 1 T, ∀ j, (∀ e, 0 ≤ j e ∧ j e ≤ 1) →
      ∀ e, m ≤ gradWithin (fun k ↦ H k t) j e ∧ gradWithin (fun k ↦ H k t) j e ≤ M)
    {i : Edge (depositDigraph G T) → ℝ} {u : V × (Fin (T + 1) ⊕ Unit) → ℝ}
    (hmin : ∀ e : Edge (depositDigraph G T),
      min (i e) (gradWithin (depositTimeSumPotential T H) i e - gradNode u e) = 0)
    (hdiv : divFlow i = depositInitInc T μ - depositEndInc T ν)
    (t : Fin T) (ht : depositTimeSlice i t ≠ 0) :
    ((t.val + 1 : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal (M / m) *
      pairDiam (unitWeight (G := G)) {x : V | 0 < μ x} {y : V | 0 < ν y} :=
  dynamic_finite_propagation H hm hmM ν hμ hdisj
    ((pairDiam_mono_subset (unitWeight (G := G)) (Set.subset_univ _) (Set.subset_univ _)).trans hT)
    hH hgrad hmin hdiv t ht

/-- Active propagation horizon `T₀ = max {t + 1 | i(t) ≠ 0}` (`0` if all time slices vanish). -/
noncomputable def activeHorizon (T : ℕ) (i : Edge (depositDigraph G T) → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun t : Fin T ↦ depositTimeSlice i t ≠ 0).sup (fun t ↦ t.val + 1)

theorem activeHorizon_def (T : ℕ) (i : Edge (depositDigraph G T) → ℝ) :
    activeHorizon T i = by
      classical
      exact (Finset.univ.filter fun t : Fin T ↦ depositTimeSlice i t ≠ 0).sup (fun t ↦ t.val + 1) :=
  rfl

theorem le_activeHorizon_of_ne_zero {T : ℕ} {i : Edge (depositDigraph G T) → ℝ}
    {t : Fin T} (ht : depositTimeSlice i t ≠ 0) : t.val + 1 ≤ activeHorizon T i := by
  classical
  exact Finset.le_sup (f := fun s : Fin T ↦ s.val + 1)
    (Finset.mem_filter.2 ⟨Finset.mem_univ t, ht⟩)

/-- Active-horizon `Finset.sup` form of `dynamic_finite_propagation`
(`T₀ := max {t | i(t) ≠ 0}`). -/
theorem dynamic_finite_propagation_sup [Fintype V] {T : ℕ} (H : (Edge G → ℝ) → ℕ → ℝ)
    {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) {μ : V → ℝ} (ν : V → ℝ)
    (hμ : μ ∈ ProbDistSet V)
    (hdisj : Disjoint {x : V | 0 < μ x} {y : V | 0 < ν y})
    (hT : pairDiam (unitWeight (G := G)) {x : V | 0 < μ x} {y : V | 0 < ν y} ≤ (T : ℝ≥0∞))
    (hH : ∀ t ∈ Finset.Icc 1 T, ContDiffOn ℝ 1 (fun j ↦ H j t) (orthant (Edge G)))
    (hgrad : ∀ t ∈ Finset.Icc 1 T, ∀ j, (∀ e, 0 ≤ j e ∧ j e ≤ 1) →
      ∀ e, m ≤ gradWithin (fun k ↦ H k t) j e ∧ gradWithin (fun k ↦ H k t) j e ≤ M)
    {i : Edge (depositDigraph G T) → ℝ} {u : V × (Fin (T + 1) ⊕ Unit) → ℝ}
    (hmin : ∀ e : Edge (depositDigraph G T),
      min (i e) (gradWithin (depositTimeSumPotential T H) i e - gradNode u e) = 0)
    (hdiv : divFlow i = depositInitInc T μ - depositEndInc T ν) :
    (activeHorizon T i : ℝ≥0∞) ≤ ENNReal.ofReal (M / m) *
      pairDiam (unitWeight (G := G)) {x : V | 0 < μ x} {y : V | 0 < ν y} := by
  classical
  let S : Finset (Fin T) := Finset.univ.filter fun t : Fin T ↦ depositTimeSlice i t ≠ 0
  have hact : activeHorizon T i = S.sup (fun t ↦ t.val + 1) := by
    rw [activeHorizon_def]; congr 1; ext t; simp [S]
  rw [hact]
  by_cases hne : S.Nonempty
  · obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := Finset.exists_mem_eq_sup S hne (fun t ↦ t.val + 1)
    rw [ht₀_eq]
    exact dynamic_finite_propagation H hm hmM ν hμ hdisj hT hH hgrad hmin hdiv t₀
      (Finset.mem_filter.1 ht₀_mem).2
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp

end DynamicFiniteProp

/-! ### 2. Zero-Extension of Dynamic Constitutive Solutions (`thm:dyn_ext`, `cor:5`) -/

section DepositZeroExtension
variable {V : Type*} {G : Digraph V}

/-- Vertex embedding `N^{T,ω} ↪ N^{T+1,ω}` mapping `(x, t) ↦ (x, t.castSucc)` and
`(x, ω) ↦ (x, ω)`. -/
def embedDepositVertex (T : ℕ) :
    V × (Fin (T + 1) ⊕ Unit) ↪ V × (Fin (T + 2) ⊕ Unit) where
  toFun p := (p.1, match p.2 with | Sum.inl t => Sum.inl t.castSucc | Sum.inr () => Sum.inr ())
  inj' p₁ p₂ h := by
    rcases p₁ with ⟨x, t | ⟨⟩⟩ <;> rcases p₂ with ⟨y, s | ⟨⟩⟩
    · simp only [Prod.mk.injEq, Sum.inl.injEq] at h
      exact Prod.ext h.1 (congrArg Sum.inl (Fin.castSucc_inj.1 h.2))
    · exact absurd (congrArg Prod.snd h) Sum.inl_ne_inr
    · exact absurd (congrArg Prod.snd h) Sum.inr_ne_inl
    · simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 rfl

@[simp, grind =] theorem embedDepositVertex_inl (T : ℕ) (x : V) (t : Fin (T + 1)) :
    embedDepositVertex T (x, Sum.inl t) = (x, Sum.inl t.castSucc) := rfl
@[simp, grind =] theorem embedDepositVertex_inr (T : ℕ) (x : V) :
    embedDepositVertex T (x, Sum.inr ()) = (x, Sum.inr ()) := rfl

theorem embedDepositVertex_adj_iff (T : ℕ) {p₁ p₂ : V × (Fin (T + 1) ⊕ Unit)} :
    (depositDigraph G (T + 1)).Adj (embedDepositVertex T p₁) (embedDepositVertex T p₂) ↔
      (depositDigraph G T).Adj p₁ p₂ := by
  rcases p₁ with ⟨x, t | u⟩ <;> rcases p₂ with ⟨y, s | v⟩
  · simp [depositDigraph_adj_inl_inl]
  · cases v; simp [depositDigraph_adj_inl_inr]
  · cases u; simp [depositDigraph_not_adj_inr]
  · cases u; cases v; simp [depositDigraph_not_adj_inr]

/-- Edge embedding `E^{T,ω} ↪ E^{T+1,ω}` induced by `embedDepositVertex T`. -/
def embedDepositEdge (T : ℕ) :
    Edge (depositDigraph G T) ↪ Edge (depositDigraph G (T + 1)) where
  toFun e := Edge.mk' (G := depositDigraph G (T + 1))
    (x := embedDepositVertex T e.src) (y := embedDepositVertex T e.dst)
    ((embedDepositVertex_adj_iff (G := G) T).2 e.adj)
  inj' _ _ h := Edge.ext
    ((embedDepositVertex T).injective (congrArg Edge.src h))
    ((embedDepositVertex T).injective (congrArg Edge.dst h))

theorem embedDepositEdge_def (T : ℕ) (e : Edge (depositDigraph G T)) :
    embedDepositEdge T e = Edge.mk' (G := depositDigraph G (T + 1))
      (x := embedDepositVertex T e.src) (y := embedDepositVertex T e.dst)
      ((embedDepositVertex_adj_iff (G := G) T).2 e.adj) := rfl
@[simp, grind =] theorem embedDepositEdge_src (T : ℕ) (e : Edge (depositDigraph G T)) :
    (embedDepositEdge T e).src = embedDepositVertex T e.src := rfl
@[simp, grind =] theorem embedDepositEdge_dst (T : ℕ) (e : Edge (depositDigraph G T)) :
    (embedDepositEdge T e).dst = embedDepositVertex T e.dst := rfl
@[simp, grind =] theorem embedDepositEdge_timeEdge (T : ℕ) (e : Edge G) (t : Fin T) :
    embedDepositEdge T (timeEdge e t).toDeposit = (timeEdge e t.castSucc).toDeposit :=
  Edge.ext (by simp) (by simp)
@[simp, grind =] theorem embedDepositEdge_depositEdge (T : ℕ) (x : V) (t : Fin T) :
    embedDepositEdge T (depositEdge G T x t) = depositEdge G (T + 1) x t.castSucc :=
  Edge.ext (by simp) (by simp)

/-- Zero-extension `j = i 1_{E^{T,ω}}` of an edge flow `i : Edge (depositDigraph G T) → ℝ`
to `Edge (depositDigraph G (T + 1))`, vanishing on step `T + 1` time and deposit edges. -/
def depositZeroExt (T : ℕ) (i : Edge (depositDigraph G T) → ℝ)
    (e : Edge (depositDigraph G (T + 1))) : ℝ :=
  match depositEdgeEquiv G (T + 1) e with
  | Sum.inl e' =>
    let p := timeEdgeEquiv G (T + 1) e'
    if ht : p.2.val < T then i (timeEdge p.1 ⟨p.2.val, ht⟩).toDeposit else 0
  | Sum.inr (x, t) =>
    if ht : t.val < T then i (depositEdge G T x ⟨t.val, ht⟩) else 0

theorem depositZeroExt_def (T : ℕ) (i : Edge (depositDigraph G T) → ℝ)
    (e : Edge (depositDigraph G (T + 1))) :
    depositZeroExt T i e =
      match depositEdgeEquiv G (T + 1) e with
      | Sum.inl e' =>
        let p := timeEdgeEquiv G (T + 1) e'
        if ht : p.2.val < T then i (timeEdge p.1 ⟨p.2.val, ht⟩).toDeposit else 0
      | Sum.inr (x, t) =>
        if ht : t.val < T then i (depositEdge G T x ⟨t.val, ht⟩) else 0 := rfl

@[simp, grind =] theorem depositZeroExt_embedDepositEdge (T : ℕ)
    (i : Edge (depositDigraph G T) → ℝ) (e : Edge (depositDigraph G T)) :
    depositZeroExt T i (embedDepositEdge T e) = i e := by
  rcases (depositEdgeEquiv G T).symm.surjective e with ⟨e' | ⟨x, t⟩, rfl⟩
  · obtain ⟨⟨e₁, t⟩, rfl⟩ := (timeEdgeEquiv G T).symm.surjective e'
    simp [depositZeroExt, t.isLt]
  · simp [depositZeroExt, t.isLt]

@[simp, grind =] theorem depositZeroExt_timeEdge_last (T : ℕ)
    (i : Edge (depositDigraph G T) → ℝ) (e : Edge G) :
    depositZeroExt T i (timeEdge e (Fin.last T)).toDeposit = 0 := by simp [depositZeroExt]
@[simp, grind =] theorem depositZeroExt_depositEdge_last (T : ℕ)
    (i : Edge (depositDigraph G T) → ℝ) (x : V) :
    depositZeroExt T i (depositEdge G (T + 1) x (Fin.last T)) = 0 := by simp [depositZeroExt]
@[simp, grind =] theorem depositTimeSlice_depositZeroExt_castSucc (T : ℕ)
    (i : Edge (depositDigraph G T) → ℝ) (t : Fin T) :
    depositTimeSlice (depositZeroExt T i) t.castSucc = depositTimeSlice i t := by
  ext e; rw [depositTimeSlice_apply, depositTimeSlice_apply, ← embedDepositEdge_timeEdge,
    depositZeroExt_embedDepositEdge]
@[simp, grind =] theorem depositTimeSlice_depositZeroExt_last (T : ℕ)
    (i : Edge (depositDigraph G T) → ℝ) :
    depositTimeSlice (depositZeroExt T i) (Fin.last T) = 0 := by
  ext e; simp [depositTimeSlice_apply]

theorem depositZeroExt_mem_orthant {T : ℕ} {i : Edge (depositDigraph G T) → ℝ}
    (hi : i ∈ orthant (Edge (depositDigraph G T))) :
    depositZeroExt T i ∈ orthant (Edge (depositDigraph G (T + 1))) := fun e ↦ by
  rcases (depositEdgeEquiv G (T + 1)).symm.surjective e with ⟨e' | ⟨x, t⟩, rfl⟩
  · obtain ⟨⟨e₁, t⟩, rfl⟩ := (timeEdgeEquiv G (T + 1)).symm.surjective e'
    simp only [depositEdgeEquiv_symm_inl, timeEdgeEquiv_symm_apply, depositZeroExt,
      depositEdgeEquiv_toDeposit, timeEdgeEquiv_timeEdge]
    split_ifs <;> [exact hi _; exact le_rfl]
  · simp only [depositEdgeEquiv_symm_inr, depositZeroExt, depositEdgeEquiv_depositEdge]
    split_ifs <;> [exact hi _; exact le_rfl]

private lemma fin_castSucc_or_last {n : ℕ} (t : Fin (n + 1)) :
    (∃ s : Fin n, t = s.castSucc) ∨ t = Fin.last n :=
  Fin.lastCases (Or.inr rfl) (fun s ↦ Or.inl ⟨s, rfl⟩) t

private lemma depositEdge_succ_cases {T : ℕ} (e : Edge (depositDigraph G (T + 1))) :
    (∃ e₀ : Edge (depositDigraph G T), e = embedDepositEdge T e₀) ∨
      (∃ e₁ : Edge G, e = (timeEdge e₁ (Fin.last T)).toDeposit) ∨
      (∃ x : V, e = depositEdge G (T + 1) x (Fin.last T)) := by
  rcases (depositEdgeEquiv G (T + 1)).symm.surjective e with ⟨e' | ⟨x, t⟩, rfl⟩
  · obtain ⟨⟨e₁, t⟩, rfl⟩ := (timeEdgeEquiv G (T + 1)).symm.surjective e'
    rcases fin_castSucc_or_last t with ⟨s, rfl⟩ | rfl
    · exact Or.inl ⟨(timeEdge e₁ s).toDeposit, (embedDepositEdge_timeEdge T e₁ s).symm⟩
    · exact Or.inr (Or.inl ⟨e₁, rfl⟩)
  · rcases fin_castSucc_or_last t with ⟨s, rfl⟩ | rfl
    · exact Or.inl ⟨depositEdge G T x s, (embedDepositEdge_depositEdge T x s).symm⟩
    · exact Or.inr (Or.inr ⟨x, rfl⟩)

/-- Gradient evaluation of `depositTimeSumPotential (T + 1) H` at `depositZeroExt T i` across
embedded edges, step-`(T + 1)` time edges, and step-`(T + 1)` deposit edges. -/
theorem gradWithin_depositTimeSumPotential_zeroExt [Fintype V] (T : ℕ)
    {H : (Edge G → ℝ) → ℕ → ℝ}
    (hH : ∀ t ∈ Finset.Icc 1 (T + 1), ContDiffOn ℝ 1 (fun k ↦ H k t) (orthant (Edge G)))
    {i : Edge (depositDigraph G T) → ℝ} (hi : i ∈ orthant (Edge (depositDigraph G T))) :
    (∀ e : Edge (depositDigraph G T),
      gradWithin (depositTimeSumPotential (T + 1) H) (depositZeroExt T i) (embedDepositEdge T e) =
        gradWithin (depositTimeSumPotential T H) i e) ∧
    (∀ e : Edge G,
      gradWithin (depositTimeSumPotential (T + 1) H) (depositZeroExt T i)
          (timeEdge e (Fin.last T)).toDeposit =
        gradWithin (fun k ↦ H k (T + 1)) 0 e) ∧
    (∀ x : V,
      gradWithin (depositTimeSumPotential (T + 1) H) (depositZeroExt T i)
          (depositEdge G (T + 1) x (Fin.last T)) = 0) := by
  have hH_T : ∀ s : Fin T, ContDiffOn ℝ 1 (fun k ↦ H k (s.val + 1)) (orthant (Edge G)) :=
    fun s ↦ hH (s.val + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  have hH_succ : ∀ s : Fin (T + 1), ContDiffOn ℝ 1 (fun k ↦ H k (s.val + 1)) (orthant (Edge G)) :=
    fun s ↦ hH (s.val + 1) (Finset.mem_Icc.2 ⟨by omega, s.isLt⟩)
  have hj := depositZeroExt_mem_orthant hi
  refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun x ↦
    gradWithin_depositTimeSumPotential_depositEdge (T + 1) hH_succ hj x (Fin.last T)⟩
  · rcases (depositEdgeEquiv G T).symm.surjective e with ⟨e' | ⟨x, s⟩, rfl⟩
    · obtain ⟨⟨e₁, s⟩, rfl⟩ := (timeEdgeEquiv G T).symm.surjective e'
      simp only [depositEdgeEquiv_symm_inl, timeEdgeEquiv_symm_apply, embedDepositEdge_timeEdge]
      rw [gradWithin_depositTimeSumPotential_toDeposit (T + 1) hH_succ hj e₁ s.castSucc,
        gradWithin_depositTimeSumPotential_toDeposit T hH_T hi e₁ s,
        depositTimeSlice_depositZeroExt_castSucc, Fin.val_castSucc]
    · simp only [depositEdgeEquiv_symm_inr, embedDepositEdge_depositEdge]
      rw [gradWithin_depositTimeSumPotential_depositEdge (T + 1) hH_succ hj x s.castSucc,
        gradWithin_depositTimeSumPotential_depositEdge T hH_T hi x s]
  · rw [gradWithin_depositTimeSumPotential_toDeposit (T + 1) hH_succ hj e (Fin.last T),
      depositTimeSlice_depositZeroExt_last, Fin.val_last]

private def isSliceLast {T : ℕ} (p : V × (Fin (T + 2) ⊕ Unit)) : Prop :=
  p.2 = Sum.inl (Fin.last (T + 1))

private lemma not_isSliceLast_iff_range_embed {T : ℕ} (p : V × (Fin (T + 2) ⊕ Unit)) :
    ¬ isSliceLast p ↔ ∃ q : V × (Fin (T + 1) ⊕ Unit), embedDepositVertex T q = p := by
  rcases p with ⟨x, t | ⟨⟩⟩
  · simp only [isSliceLast, Sum.inl.injEq]; constructor
    · intro hne; rcases fin_castSucc_or_last t with ⟨s, rfl⟩ | rfl
      · exact ⟨(x, Sum.inl s), rfl⟩
      · exact absurd rfl hne
    · rintro ⟨⟨y, s | ⟨⟩⟩, h⟩
      · simp only [embedDepositVertex_inl, Prod.mk.injEq, Sum.inl.injEq] at h
        rw [← h.2]; exact Fin.castSucc_ne_last s
      · exact absurd (congrArg Prod.snd h) Sum.inr_ne_inl
  · exact ⟨fun _ ↦ ⟨(x, Sum.inr ()), rfl⟩, fun _ ↦ Sum.inr_ne_inl⟩

private def unembedDepositVertex {T : ℕ} (p : V × (Fin (T + 2) ⊕ Unit))
    (hp : ¬ isSliceLast p) : V × (Fin (T + 1) ⊕ Unit) :=
  (p.1, match h2 : p.2 with
    | Sum.inl t => Sum.inl ⟨t.val, by
        have hlt := t.isLt
        have hne : t.val ≠ T + 1 := fun hv ↦ hp (by
          change p.2 = Sum.inl (Fin.last (T + 1)); rw [h2]; exact congrArg Sum.inl (Fin.ext hv))
        omega⟩
    | Sum.inr () => Sum.inr ())

private lemma embed_unembedDepositVertex {T : ℕ} (p : V × (Fin (T + 2) ⊕ Unit))
    (hp : ¬ isSliceLast p) : embedDepositVertex T (unembedDepositVertex p hp) = p := by
  rcases p with ⟨x, t | ⟨⟩⟩ <;> simp [unembedDepositVertex]
private lemma unembed_eq_of_eq_embed {T : ℕ} {a : V × (Fin (T + 2) ⊕ Unit)}
    (ha : ¬ isSliceLast a) {q : V × (Fin (T + 1) ⊕ Unit)} (haq : a = embedDepositVertex T q) :
    unembedDepositVertex a ha = q :=
  (embedDepositVertex T).injective ((embed_unembedDepositVertex _ _).trans haq)

private lemma symDeposit_zeroExt_edge_cases {T : ℕ} {i : Edge (depositDigraph G T) → ℝ}
    (ξT : Edge (depositDigraph G T) → ℝ) (ξ1 : Edge (depositDigraph G (T + 1)) → ℝ)
    (hξ_emb : ∀ e₀ : Edge (depositDigraph G T), ξ1 (embedDepositEdge T e₀) = ξT e₀)
    (e' : Edge (symDigraph (depositDigraph G (T + 1)) {e | 0 < depositZeroExt T i e})) :
    (isSliceLast e'.dst ∧ ¬ isSliceLast e'.src ∧
      ∃ e₁ : Edge G, e' = ((timeEdge e₁ (Fin.last T)).toDeposit).toSym _ ∧
        e'.src = (e₁.src, Sum.inl (Fin.last T).castSucc) ∧
        e'.dst = (e₁.dst, Sum.inl (Fin.last (T + 1)))) ∨
    (isSliceLast e'.src ∧ ¬ isSliceLast e'.dst ∧
      ∃ y : V, e' = (depositEdge G (T + 1) y (Fin.last T)).toSym _ ∧
        e'.src = (y, Sum.inl (Fin.last (T + 1))) ∧ e'.dst = (y, Sum.inr ())) ∨
    (∃ (hs : ¬ isSliceLast e'.src) (hd : ¬ isSliceLast e'.dst)
      (e₀' : Edge (symDigraph (depositDigraph G T) {e | 0 < i e})),
      e₀'.src = unembedDepositVertex e'.src hs ∧ e₀'.dst = unembedDepositVertex e'.dst hd ∧
      symWeight {e | 0 < depositZeroExt T i e} ξ1 e' = symWeight {e | 0 < i e} ξT e₀') := by
  let ST : Set (Edge (depositDigraph G T)) := {e | 0 < i e}
  rcases Edge.eq_toSym_or_revToSym e' with ⟨e, rfl⟩ | ⟨e, he, rfl⟩
  · rcases depositEdge_succ_cases e with ⟨e₀, rfl⟩ | ⟨e₁, rfl⟩ | ⟨y, rfl⟩
    · refine Or.inr (Or.inr ⟨(not_isSliceLast_iff_range_embed _).2 ⟨e₀.src, rfl⟩,
        (not_isSliceLast_iff_range_embed _).2 ⟨e₀.dst, rfl⟩, e₀.toSym ST,
        (unembed_eq_of_eq_embed _ rfl).symm, (unembed_eq_of_eq_embed _ rfl).symm,
        by rw [symWeight_toSym, symWeight_toSym, hξ_emb]⟩)
    · refine Or.inl ⟨congrArg Sum.inl (Fin.ext (by simp)), fun h ↦
        Fin.castSucc_ne_last (Fin.last T) (Sum.inl.inj h), e₁, rfl, rfl,
        Prod.ext rfl (congrArg Sum.inl (Fin.ext (by simp)))⟩
    · exact Or.inr (Or.inl ⟨congrArg Sum.inl (Fin.ext (by simp)), fun h ↦ Sum.inr_ne_inl h, y,
        rfl, Prod.ext rfl (congrArg Sum.inl (Fin.ext (by simp))), rfl⟩)
  · rcases depositEdge_succ_cases e with ⟨e₀, rfl⟩ | ⟨e₁, rfl⟩ | ⟨y, rfl⟩
    · have he₀ : e₀ ∈ ST := by
        change 0 < i e₀; have hp : 0 < depositZeroExt T i (embedDepositEdge T e₀) := he
        rwa [depositZeroExt_embedDepositEdge] at hp
      refine Or.inr (Or.inr ⟨(not_isSliceLast_iff_range_embed _).2 ⟨e₀.dst, rfl⟩,
        (not_isSliceLast_iff_range_embed _).2 ⟨e₀.src, rfl⟩, Edge.revToSym he₀,
        (unembed_eq_of_eq_embed _ rfl).symm, (unembed_eq_of_eq_embed _ rfl).symm,
        by rw [symWeight_revToSym_of_not_adj ξ1 he
            (depositDigraph_not_adj_symm (embedDepositEdge T e₀).adj),
          symWeight_revToSym_of_not_adj ξT he₀ (depositDigraph_not_adj_symm e₀.adj), hξ_emb]⟩)
    · simp at he
    · simp at he

private lemma walk_eq_nil_or_cons {U : Type*} {D : Digraph U} (w : Walk D) :
    w = Walk.nil w.src ∨ ∃ (u : Walk D) (e : Edge D) (h : u.dst = e.src), w = u.cons e h := by
  induction w using Walk.induction with
  | nil _ => exact Or.inl rfl | cons u e h _ => exact Or.inr ⟨u, e, h, rfl⟩

private lemma walk_unembed_symDeposit {T : ℕ} {i : Edge (depositDigraph G T) → ℝ}
    (ξT : Edge (depositDigraph G T) → ℝ) (ξ1 : Edge (depositDigraph G (T + 1)) → ℝ)
    (hξ_emb : ∀ e₀ : Edge (depositDigraph G T), ξ1 (embedDepositEdge T e₀) = ξT e₀) :
    ∀ (w : Walk (symDigraph (depositDigraph G (T + 1)) {e | 0 < depositZeroExt T i e}))
      (hs : ¬ isSliceLast w.src) (hd : ¬ isSliceLast w.dst)
      (_ : ∀ e', w.memEdge e' → ¬ isSliceLast e'.src ∧ ¬ isSliceLast e'.dst),
      ∃ w₀ : Walk (symDigraph (depositDigraph G T) {e | 0 < i e}),
        w₀.src = unembedDepositVertex w.src hs ∧ w₀.dst = unembedDepositVertex w.dst hd ∧
        walkLength (symWeight {e | 0 < i e} ξT) w₀ =
          walkLength (symWeight {e | 0 < depositZeroExt T i e} ξ1) w := by
  intro w; induction w using Walk.induction with
  | nil p => intro hs hd _; exact ⟨Walk.nil (unembedDepositVertex p hs), rfl, rfl, by simp⟩
  | cons w e' h ih =>
    intro hs hd hno
    have he'_no := hno e' ((Walk.memEdge_cons w e' e' h).2 (Or.inr rfl))
    obtain ⟨w₀, hw₀s, hw₀d, hw₀w⟩ := ih hs (h ▸ he'_no.1) fun e'' hm ↦
      hno e'' ((Walk.memEdge_cons w e'' e' h).2 (Or.inl hm))
    rcases symDeposit_zeroExt_edge_cases ξT ξ1 hξ_emb e' with
      ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨hs', hd', e₀', he₀'s, he₀'d, he₀'w⟩
    · exact absurd h1 he'_no.2
    · exact absurd h1 he'_no.1
    · exact ⟨w₀.cons e₀' (hw₀d.trans (unembed_eq_of_eq_embed _
          (h.trans (embed_unembedDepositVertex _ _).symm)) |>.trans he₀'s.symm),
        hw₀s, by rw [Walk.dst_cons, he₀'d]; rfl,
        by rw [walkLength_cons, walkLength_cons, hw₀w, he₀'w]⟩

private noncomputable def chainTerm {T : ℕ} (i : Edge (depositDigraph G T) → ℝ)
    (H : (Edge G → ℝ) → ℕ → ℝ) (ξT : Edge (depositDigraph G T) → ℝ) {k : ℕ}
    (es : Fin k → Edge G) (dst : V × (Fin (T + 1) ⊕ Unit)) (m : Fin k) : EReal :=
  (gradWithin (fun k' ↦ H k' (T + 1)) 0 (es m) : EReal) +
    if hm : m.val + 1 < k then
      signedDist (symWeight {e | 0 < i e} ξT) ((es m).dst, Sum.inr ())
        ((es ⟨m.val + 1, hm⟩).src, Sum.inl (Fin.last T))
    else signedDist (symWeight {e | 0 < i e} ξT) ((es m).dst, Sum.inr ()) dst

private noncomputable def chainSum {T : ℕ} (i : Edge (depositDigraph G T) → ℝ)
    (H : (Edge G → ℝ) → ℕ → ℝ) (ξT : Edge (depositDigraph G T) → ℝ) {k : ℕ}
    (es : Fin k → Edge G) (dst : V × (Fin (T + 1) ⊕ Unit)) : EReal :=
  ∑ m : Fin k, chainTerm i H ξT es dst m

private lemma chain_from_not_isSliceLast {T : ℕ} {H : (Edge G → ℝ) → ℕ → ℝ}
    {i : Edge (depositDigraph G T) → ℝ}
    (ξT : Edge (depositDigraph G T) → ℝ) (ξ1 : Edge (depositDigraph G (T + 1)) → ℝ)
    (hξ_emb : ∀ e₀ : Edge (depositDigraph G T), ξ1 (embedDepositEdge T e₀) = ξT e₀)
    (hξ_time : ∀ e₁ : Edge G, ξ1 (timeEdge e₁ (Fin.last T)).toDeposit =
      gradWithin (fun k ↦ H k (T + 1)) 0 e₁)
    (hξ_dep : ∀ y : V, ξ1 (depositEdge G (T + 1) y (Fin.last T)) = 0) :
    ∀ (n : ℕ)
      (w : Walk (symDigraph (depositDigraph G (T + 1)) {e | 0 < depositZeroExt T i e}))
      (_ : w.length ≤ n) (hs : ¬ isSliceLast w.src) (hd : ¬ isSliceLast w.dst),
      (∃ w₀ : Walk (symDigraph (depositDigraph G T) {e | 0 < i e}),
        w₀.src = unembedDepositVertex w.src hs ∧ w₀.dst = unembedDepositVertex w.dst hd ∧
        walkLength (symWeight {e | 0 < i e} ξT) w₀ =
          walkLength (symWeight {e | 0 < depositZeroExt T i e} ξ1) w) ∨
      (∃ (k : ℕ) (hk : 1 ≤ k) (es : Fin k → Edge G),
        signedDist (symWeight {e | 0 < i e} ξT)
            (unembedDepositVertex w.src hs) ((es ⟨0, hk⟩).src, Sum.inl (Fin.last T)) +
          chainSum i H ξT es (unembedDepositVertex w.dst hd) ≤
        (walkLength (symWeight {e | 0 < depositZeroExt T i e} ξ1) w : EReal)) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hwn hs hd
    by_cases hall : ∀ e', w.memEdge e' → ¬ isSliceLast e'.src ∧ ¬ isSliceLast e'.dst
    · exact Or.inl (walk_unembed_symDeposit ξT ξ1 hξ_emb w hs hd hall)
    · rcases walk_eq_nil_or_cons w with hw_nil | ⟨u, e', h_join, rfl⟩
      · rw [hw_nil] at hall
        exact absurd (fun _ hm ↦ absurd hm (Walk.not_memEdge_nil _ _)) hall
      · by_cases hu_dst : isSliceLast u.dst
        · rcases symDeposit_zeroExt_edge_cases ξT ξ1 hξ_emb e' with
            ⟨_, hns, _⟩ | ⟨_, _, y, he'_eq, he'_src, _⟩ | ⟨hns, _, _⟩
          · exact absurd (h_join ▸ hu_dst) hns
          · rcases walk_eq_nil_or_cons u with hu_nil | ⟨v, e_in, h_join2, rfl⟩
            · rw [hu_nil] at hu_dst; exact absurd hu_dst hs
            · rcases symDeposit_zeroExt_edge_cases ξT ξ1 hξ_emb e_in with
                ⟨_, hein_ns, e₁, hein_eq, hein_s, hein_d⟩ | ⟨_, hnd, _⟩ | ⟨_, hnd, _⟩
              · have hv_dst : ¬ isSliceLast v.dst := h_join2 ▸ hein_ns
                obtain rfl : e₁.dst = y := (Prod.mk.inj (hein_d.symm.trans
                  ((Walk.dst_cons v e_in h_join2).symm.trans (h_join.trans he'_src)))).1
                have hv_len : v.length < n := by simp only [Walk.length_cons] at hwn; omega
                have hw_len_eq : walkLength (symWeight {e | 0 < depositZeroExt T i e} ξ1)
                      ((v.cons e_in h_join2).cons e' h_join) =
                    walkLength (symWeight {e | 0 < depositZeroExt T i e} ξ1) v +
                      gradWithin (fun k' ↦ H k' (T + 1)) 0 e₁ := by
                  rw [walkLength_cons, walkLength_cons, hein_eq, he'_eq, symWeight_toSym,
                    symWeight_toSym, hξ_time, hξ_dep, add_zero]
                have hv_unemb : unembedDepositVertex v.dst hv_dst =
                    (e₁.src, Sum.inl (Fin.last T)) :=
                  unembed_eq_of_eq_embed hv_dst (h_join2.trans hein_s)
                have hd_unemb :
                    unembedDepositVertex ((v.cons e_in h_join2).cons e' h_join).dst hd =
                      (e₁.dst, Sum.inr ()) :=
                  unembed_eq_of_eq_embed hd (by rw [Walk.dst_cons, he'_eq]; rfl)
                rcases ih v.length hv_len v le_rfl hs hv_dst with
                  ⟨w₀, hw₀s, hw₀d, hw₀w⟩ | ⟨k, hk, es, hchain⟩
                · refine Or.inr ⟨1, le_rfl, fun _ ↦ e₁, ?_⟩
                  simp only [chainSum, chainTerm, Finset.univ_unique, Fin.default_eq_zero,
                    Fin.val_zero, Nat.zero_add, lt_self_iff_false,
                    ↓reduceDIte, Finset.sum_singleton]
                  have hd1 : signedDist (symWeight {e | 0 < i e} ξT)
                      (unembedDepositVertex ((v.cons e_in h_join2).cons e' h_join).src hs)
                      (e₁.src, Sum.inl (Fin.last T)) ≤
                      (walkLength (symWeight {e | 0 < depositZeroExt T i e} ξ1) v : EReal) := by
                    rw [← hw₀w]; exact signedDist_le_walkLength _ hw₀s (hw₀d.trans hv_unemb)
                  rw [hd_unemb, hw_len_eq, EReal.coe_add]
                  exact add_le_add hd1
                    ((add_le_add le_rfl (signedDist_self_le_zero _ _)).trans_eq (add_zero _))
                · let es' : Fin (k + 1) → Edge G := Fin.snoc es e₁
                  refine Or.inr ⟨k + 1, by omega, es', ?_⟩
                  have hsnoc0 : es' ⟨0, by omega⟩ = es ⟨0, hk⟩ := by
                    simpa [Fin.castSucc_mk] using
                      Fin.snoc_castSucc (α := fun _ ↦ Edge G) e₁ es ⟨0, hk⟩
                  have hsum_eq :
                      (∑ m : Fin k, chainTerm i H ξT es' (e₁.dst, Sum.inr ()) m.castSucc) =
                      chainSum i H ξT es (unembedDepositVertex v.dst hv_dst) := by
                    refine Finset.sum_congr rfl fun m _ ↦ ?_; dsimp only [chainTerm]
                    have hm_lt1 : (m.castSucc).val + 1 < k + 1 := by simp [m.isLt]
                    rw [show es' m.castSucc = es m by simp [es'], dite_eq_left hm_lt1]
                    by_cases hm : m.val + 1 < k
                    · rw [dite_eq_left hm,
                        show es' ⟨(m.castSucc).val + 1, hm_lt1⟩ = es ⟨m.val + 1, hm⟩ from by
                          simpa [Fin.castSucc_mk] using
                            Fin.snoc_castSucc (α := fun _ ↦ Edge G) e₁ es ⟨m.val + 1, hm⟩]
                    · rw [dite_eq_right hm]
                      have hm_eq : m.val + 1 = k := by have := m.isLt; omega
                      rw [show (⟨(m.castSucc).val + 1, hm_lt1⟩ : Fin (k + 1)) = Fin.last k from
                        Fin.ext (by simp [hm_eq]),
                        show es' (Fin.last k) = e₁ by simp [es'], hv_unemb]
                  rw [hsnoc0, chainSum, Fin.sum_univ_castSucc, hd_unemb, hsum_eq,
                    show chainTerm i H ξT es' (e₁.dst, Sum.inr ()) (Fin.last k) =
                      (gradWithin (fun k' ↦ H k' (T + 1)) 0 e₁ : EReal) +
                        signedDist (symWeight {e | 0 < i e} ξT) (e₁.dst, Sum.inr ())
                          (e₁.dst, Sum.inr ()) by
                      dsimp only [chainTerm]
                      rw [show es' (Fin.last k) = e₁ by simp [es'],
                        dite_eq_right (show ¬ (Fin.last k).val + 1 < k + 1 by simp)],
                    hw_len_eq, EReal.coe_add, ← add_assoc]
                  exact add_le_add hchain
                    ((add_le_add le_rfl (signedDist_self_le_zero _ _)).trans_eq (add_zero _))
              · exact absurd hu_dst hnd
              · exact absurd hu_dst hnd
          · exact absurd (h_join ▸ hu_dst) hns
        · rcases symDeposit_zeroExt_edge_cases ξT ξ1 hξ_emb e' with
            ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨hs', hd', e₀', he₀'s, he₀'d, he₀'w⟩
          · exact absurd h1 hd
          · exact absurd (h_join ▸ h1) hu_dst
          · have hu_len : u.length < n := by simp only [Walk.length_cons] at hwn; omega
            rcases ih u.length hu_len u le_rfl hs hu_dst with
              ⟨w₀, hw₀s, hw₀d, hw₀w⟩ | ⟨k, hk, es, hchain⟩
            · exact Or.inl ⟨w₀.cons e₀' ((hw₀d.trans (unembed_eq_of_eq_embed _
                  (h_join.trans (embed_unembedDepositVertex _ _).symm))).trans he₀'s.symm),
                hw₀s, by rw [Walk.dst_cons, he₀'d]; exact (unembed_eq_of_eq_embed _
                  (embed_unembedDepositVertex _ _).symm).symm,
                by rw [walkLength_cons, walkLength_cons, hw₀w, he₀'w]⟩
            · refine Or.inr ⟨k, hk, es, ?_⟩
              rw [walkLength_cons, he₀'w, EReal.coe_add]
              have he₀'_src_eq : unembedDepositVertex u.dst hu_dst = e₀'.src :=
                (unembed_eq_of_eq_embed _
                  (h_join.trans (embed_unembedDepositVertex _ _).symm)).trans he₀'s.symm
              have he₀'_dst_eq : unembedDepositVertex (u.cons e' h_join).dst hd = e₀'.dst :=
                (unembed_eq_of_eq_embed _ (embed_unembedDepositVertex _ _).symm).trans he₀'d.symm
              have hstep_tri : ∀ q : V × (Fin (T + 1) ⊕ Unit),
                  signedDist (symWeight {e | 0 < i e} ξT) q e₀'.dst ≤
                    signedDist (symWeight {e | 0 < i e} ξT) q e₀'.src +
                      (symWeight {e | 0 < i e} ξT e₀' : EReal) := fun q ↦ by
                by_cases htop : signedDist (symWeight {e | 0 < i e} ξT) q e₀'.src = ⊤
                · rw [htop, EReal.top_add_coe]; exact le_top
                · exact (signedDist_triangle _ htop fun ht ↦
                    (EReal.coe_lt_top _).not_ge (ht ▸ signedDist_le_of_edge _ e₀')).trans
                    (add_le_add le_rfl (signedDist_le_of_edge _ e₀'))
              let mLast : Fin k := ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
              have hmLast_not : ¬ mLast.val + 1 < k := by dsimp [mLast]; omega
              have hrest_eq : ∀ m ∈ Finset.univ.erase mLast,
                  chainTerm i H ξT es e₀'.dst m = chainTerm i H ξT es e₀'.src m := fun m hm_er ↦ by
                have hm_lt : m.val + 1 < k := by
                  have := m.isLt; have := (Finset.mem_erase.1 hm_er).1
                  have : m.val ≠ k - 1 := fun hv ↦ absurd (Fin.ext hv) this; omega
                dsimp only [chainTerm]; rw [dite_eq_left hm_lt, dite_eq_left hm_lt]
              let d_dst := signedDist (symWeight {e | 0 < i e} ξT)
                ((es mLast).dst, Sum.inr ()) e₀'.src
              let gL : EReal := gradWithin (fun k' ↦ H k' (T + 1)) 0 (es mLast)
              let S_er := ∑ m ∈ Finset.univ.erase mLast, chainTerm i H ξT es e₀'.src m
              have hsplit_new : chainSum i H ξT es e₀'.dst =
                  S_er + (gL + signedDist (symWeight {e | 0 < i e} ξT)
                    ((es mLast).dst, Sum.inr ()) e₀'.dst) := by
                rw [chainSum, ← Finset.sum_erase_add _ _ (Finset.mem_univ mLast),
                  Finset.sum_congr rfl hrest_eq]
                congr 1; dsimp only [chainTerm]; rw [dite_eq_right hmLast_not]
              have hsplit_old : chainSum i H ξT es e₀'.src = S_er + (gL + d_dst) := by
                rw [chainSum, ← Finset.sum_erase_add _ _ (Finset.mem_univ mLast)]
                congr 1; dsimp only [chainTerm]; rw [dite_eq_right hmLast_not]
              rw [he₀'_dst_eq, hsplit_new]
              calc signedDist (symWeight {e | 0 < i e} ξT)
                      (unembedDepositVertex u.src hs) ((es ⟨0, hk⟩).src, Sum.inl (Fin.last T)) +
                    (S_er + (gL + signedDist (symWeight {e | 0 < i e} ξT)
                      ((es mLast).dst, Sum.inr ()) e₀'.dst))
                  ≤ signedDist (symWeight {e | 0 < i e} ξT)
                      (unembedDepositVertex u.src hs) ((es ⟨0, hk⟩).src, Sum.inl (Fin.last T)) +
                    (S_er + (gL + (d_dst + (symWeight {e | 0 < i e} ξT e₀' : EReal)))) :=
                      add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl (hstep_tri _)))
                _ = (signedDist (symWeight {e | 0 < i e} ξT)
                      (unembedDepositVertex u.src hs) ((es ⟨0, hk⟩).src, Sum.inl (Fin.last T)) +
                    chainSum i H ξT es e₀'.src) + (symWeight {e | 0 < i e} ξT e₀' : EReal) := by
                      rw [hsplit_old]; simp only [add_assoc]
                _ ≤ (walkLength (symWeight {e | 0 < depositZeroExt T i e} ξ1) u : EReal) +
                      (symWeight {e | 0 < i e} ξT e₀' : EReal) := by
                      rw [← he₀'_src_eq]; exact add_le_add hchain le_rfl

private lemma ereal_sum_ne_bot {α : Type*} (s : Finset α) (f : α → EReal)
    (hbot : ∀ a ∈ s, f a ≠ ⊥) : (∑ a ∈ s, f a) ≠ ⊥ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact EReal.add_ne_bot_iff.2 ⟨hbot a (Finset.mem_insert_self a t),
      ih fun b hb ↦ hbot b (Finset.mem_insert_of_mem hb)⟩

private lemma ereal_coe_finset_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    ((∑ a ∈ s, f a : ℝ) : EReal) = ∑ a ∈ s, (f a : EReal) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, EReal.coe_add, ih]

private lemma ereal_sum_nonneg_of_ne_bot {α : Type*} (s : Finset α) (f : α → EReal)
    (hbot : ∀ a ∈ s, f a ≠ ⊥) (hsum : (∀ a ∈ s, f a ≠ ⊤) → 0 ≤ ∑ a ∈ s, (f a).toReal) :
    (0 : EReal) ≤ ∑ a ∈ s, f a := by
  classical
  by_cases htop : ∃ a ∈ s, f a = ⊤
  · obtain ⟨a₀, ha₀, htop₀⟩ := htop
    rw [← Finset.add_sum_erase s f ha₀, htop₀, EReal.top_add_of_ne_bot
      (ereal_sum_ne_bot _ f fun b hb ↦ hbot b (Finset.mem_of_mem_erase hb))]; exact le_top
  · push Not at htop
    have heq : ∑ a ∈ s, f a = ((∑ a ∈ s, (f a).toReal : ℝ) : EReal) := by
      rw [ereal_coe_finset_sum]
      exact Finset.sum_congr rfl fun a ha ↦ (EReal.coe_toReal (htop a ha) (hbot a ha)).symm
    rw [heq, show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff]; exact hsum htop

private def cyclicPermFin {k : ℕ} (hk : 1 ≤ k) : Equiv.Perm (Fin k) where
  toFun m := ⟨(m.val + 1) % k, Nat.mod_lt _ hk⟩
  invFun m := ⟨(m.val + (k - 1)) % k, Nat.mod_lt _ hk⟩
  left_inv m := Fin.ext <| by
    have hm_lt := m.isLt; dsimp only
    by_cases hm : m.val + 1 < k
    · rw [Nat.mod_eq_of_lt hm, show m.val + 1 + (k - 1) = m.val + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hm_lt]
    · have hm_eq : m.val + 1 = k := by omega
      rw [hm_eq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  right_inv m := Fin.ext <| by
    have hm_lt := m.isLt; dsimp only
    rw [Nat.mod_add_mod, show m.val + (k - 1) + 1 = m.val + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hm_lt]

private lemma sum_cyclic_telescope {T k : ℕ} (hk : 1 ≤ k) (es : Fin k → Edge G)
    (v : V × (Fin (T + 1) ⊕ Unit) → ℝ) :
    ∑ m : Fin k, v ((es ⟨(m.val + 1) % k, Nat.mod_lt _ hk⟩).src, Sum.inl (Fin.last T)) =
      ∑ m : Fin k, v ((es m).src, Sum.inl (Fin.last T)) :=
  Equiv.sum_comp (cyclicPermFin hk) (fun m ↦ v ((es m).src, Sum.inl (Fin.last T)))

/-- **Dynamic zero-extension criterion** (`thm:dyn_ext`, `main.tex` lines 2005–2038):
for any `T : ℕ`, time-separable `C¹` potential `H`, and constitutive solution `(i, u)` on
`G^{T,ω}`, the zero-extension `j = depositZeroExt T i` on `G^{T+1,ω}` admits a constitutive
multiplier `v` if and only if every cyclic sequence of edges `e₁, ..., e_k ∈ Edge G` satisfies
`∑_m (∂_{e_m} H(0, T + 1) + d_{Sym_{i>0}[∇H^T(i)]}((y_m, ω), (x_{m+1}, T))) ≥ 0` in `EReal`.
Note: the intermediate divergence condition `divFlow i = 0` in `N × {1, ..., T}` stated at line
2009 is unused in the proof and omitted here as a strict generalization. -/
theorem exists_multiplier_depositZeroExt_iff [Fintype V] (T : ℕ)
    (H : (Edge G → ℝ) → ℕ → ℝ)
    (hH : ∀ t ∈ Finset.Icc 1 (T + 1), ContDiffOn ℝ 1 (fun k ↦ H k t) (orthant (Edge G)))
    {i : Edge (depositDigraph G T) → ℝ} {u : V × (Fin (T + 1) ⊕ Unit) → ℝ}
    (hconst : ∀ e : Edge (depositDigraph G T),
      min (i e) (gradWithin (depositTimeSumPotential T H) i e - gradNode u e) = 0) :
    (∃ v : V × (Fin (T + 2) ⊕ Unit) → ℝ, ∀ e : Edge (depositDigraph G (T + 1)),
        min (depositZeroExt T i e)
          (gradWithin (depositTimeSumPotential (T + 1) H) (depositZeroExt T i) e -
            gradNode v e) = 0) ↔
      ∀ (k : ℕ) (hk : 1 ≤ k) (es : Fin k → Edge G),
        (0 : EReal) ≤ ∑ m : Fin k,
          ((gradWithin (fun k' ↦ H k' (T + 1)) 0 (es m) : EReal) +
            signedDist (symWeight {e | 0 < i e} (gradWithin (depositTimeSumPotential T H) i))
              ((es m).dst, Sum.inr ())
              ((es ⟨(m.val + 1) % k, Nat.mod_lt _ hk⟩).src, Sum.inl (Fin.last T))) := by
  have hi_orth : i ∈ orthant (Edge (depositDigraph G T)) := fun e ↦ (hconst e) ▸ min_le_left _ _
  have hj_orth := depositZeroExt_mem_orthant hi_orth
  let ξT := gradWithin (depositTimeSumPotential T H) i
  let ξ1 := gradWithin (depositTimeSumPotential (T + 1) H) (depositZeroExt T i)
  obtain ⟨hξ_emb, hξ_time, hξ_dep⟩ := gradWithin_depositTimeSumPotential_zeroExt T hH hi_orth
  have hasymmT : ∀ e : Edge (depositDigraph G T),
      0 < i e → ¬ (depositDigraph G T).Adj e.dst e.src :=
    fun e _ ↦ depositDigraph_not_adj_symm e.adj
  have hasymm1 : ∀ e : Edge (depositDigraph G (T + 1)),
      0 < depositZeroExt T i e → ¬ (depositDigraph G (T + 1)).Adj e.dst e.src :=
    fun e _ ↦ depositDigraph_not_adj_symm e.adj
  have hodd1 : IsOddOver {e | 0 < depositZeroExt T i e} ξ1 :=
    fun e₁ _ _ _ hsd hds ↦ absurd (hsd ▸ hds ▸ (‹Edge _›).adj) (depositDigraph_not_adj_symm e₁.adj)
  have hloopT : NonnegLoopCond (symWeight {e | 0 < i e} ξT) :=
    (exists_gradNode_le_iff_nonnegLoopCond _).1
      ⟨u, (constitutive_iff_gradNode_le_symWeight_of_asymm hi_orth ξT hasymmT u).1 hconst⟩
  constructor
  · rintro ⟨v, hv⟩ k hk es
    let v₀ : V × (Fin (T + 1) ⊕ Unit) → ℝ := fun q ↦ v (embedDepositVertex T q)
    have hv₀_le : ∀ e' : Edge (symDigraph (depositDigraph G T) {e | 0 < i e}),
        gradNode v₀ e' ≤ symWeight {e | 0 < i e} ξT e' :=
      (constitutive_iff_gradNode_le_symWeight_of_asymm hi_orth ξT hasymmT v₀).1 fun e₀ ↦ by
        have hm := hv (embedDepositEdge T e₀)
        rwa [depositZeroExt_embedDepositEdge, hξ_emb e₀, gradNode_def, embedDepositEdge_src,
          embedDepositEdge_dst] at hm
    have hv_step : ∀ e₁ : Edge G,
        v₀ (e₁.dst, Sum.inr ()) - v₀ (e₁.src, Sum.inl (Fin.last T)) ≤
          gradWithin (fun k' ↦ H k' (T + 1)) 0 e₁ := fun e₁ ↦ by
      have h1 := (hv (timeEdge e₁ (Fin.last T)).toDeposit) ▸
        min_le_right (depositZeroExt T i (timeEdge e₁ (Fin.last T)).toDeposit) _
      have h2 := (hv (depositEdge G (T + 1) e₁.dst (Fin.last T))) ▸
        min_le_right (depositZeroExt T i (depositEdge G (T + 1) e₁.dst (Fin.last T))) _
      rw [hξ_time e₁, gradNode_def, Edge.toDeposit_src, Edge.toDeposit_dst,
        timeEdge_src, timeEdge_dst] at h1
      rw [hξ_dep e₁.dst, gradNode_def, depositEdge_src, depositEdge_dst] at h2
      dsimp only [v₀, embedDepositVertex_inl, embedDepositVertex_inr] at *; linarith
    refine ereal_sum_nonneg_of_ne_bot Finset.univ _ (fun m _ ↦ EReal.add_ne_bot_iff.2
      ⟨EReal.coe_ne_bot _, signedDist_ne_bot_of_nonnegLoopCond hloopT _ _⟩) fun hno_top ↦ ?_
    have hterm_ge : ∀ m : Fin k, gradWithin (fun k' ↦ H k' (T + 1)) 0 (es m) +
          (v₀ ((es ⟨(m.val + 1) % k, Nat.mod_lt _ hk⟩).src, Sum.inl (Fin.last T)) -
            v₀ ((es m).dst, Sum.inr ())) ≤
        (((gradWithin (fun k' ↦ H k' (T + 1)) 0 (es m) : EReal) +
          signedDist (symWeight {e | 0 < i e} ξT) ((es m).dst, Sum.inr ())
            ((es ⟨(m.val + 1) % k, Nat.mod_lt _ hk⟩).src,
              Sum.inl (Fin.last T)))).toReal := fun m ↦ by
      let d := signedDist (symWeight {e | 0 < i e} ξT) ((es m).dst, Sum.inr ())
        ((es ⟨(m.val + 1) % k, Nat.mod_lt _ hk⟩).src, Sum.inl (Fin.last T))
      have hd_ne_bot : d ≠ ⊥ := signedDist_ne_bot_of_nonnegLoopCond hloopT _ _
      have hd_ne_top : d ≠ ⊤ := fun ht ↦ hno_top m (Finset.mem_univ m) <| by
        change (gradWithin (fun k' ↦ H k' (T + 1)) 0 (es m) : EReal) + d = ⊤
        rw [ht, EReal.coe_add_top]
      have hlip : ((v₀ ((es ⟨(m.val + 1) % k, Nat.mod_lt _ hk⟩).src, Sum.inl (Fin.last T)) -
          v₀ ((es m).dst, Sum.inr ()) : ℝ) : EReal) ≤ d :=
        (signedDist_neg_le_sub_le_signedDist hv₀_le _ _).2
      rw [← EReal.coe_toReal hd_ne_top hd_ne_bot, EReal.coe_le_coe_iff] at hlip
      rw [show (gradWithin (fun k' ↦ H k' (T + 1)) 0 (es m) : EReal) + d =
          ((gradWithin (fun k' ↦ H k' (T + 1)) 0 (es m) + d.toReal : ℝ) : EReal) by
          rw [EReal.coe_add, EReal.coe_toReal hd_ne_top hd_ne_bot], EReal.toReal_coe]; linarith
    calc 0 ≤ ∑ m : Fin k, (gradWithin (fun k' ↦ H k' (T + 1)) 0 (es m) -
              (v₀ ((es m).dst, Sum.inr ()) - v₀ ((es m).src, Sum.inl (Fin.last T)))) :=
          Finset.sum_nonneg fun m _ ↦ sub_nonneg.2 (hv_step (es m))
      _ = ∑ m : Fin k, (gradWithin (fun k' ↦ H k' (T + 1)) 0 (es m) +
            (v₀ ((es ⟨(m.val + 1) % k, Nat.mod_lt _ hk⟩).src, Sum.inl (Fin.last T)) -
              v₀ ((es m).dst, Sum.inr ()))) := by
          simp only [sub_eq_add_neg, neg_add_rev, neg_neg, Finset.sum_add_distrib,
            Finset.sum_neg_distrib, sum_cyclic_telescope hk es v₀]
      _ ≤ _ := Finset.sum_le_sum fun m _ ↦ hterm_ge m
  · intro hcyc
    rw [exists_constitutive_multiplier_iff_of_asymm hj_orth ξ1 hasymm1]
    refine ⟨hodd1, fun w hw ↦ ?_⟩
    have hw_rot : ∃ w' : Walk (symDigraph (depositDigraph G (T + 1))
        {e | 0 < depositZeroExt T i e}), w'.IsLoop ∧ ¬ isSliceLast w'.src ∧
        walkLength (symWeight {e | 0 < depositZeroExt T i e} ξ1) w' =
          walkLength (symWeight {e | 0 < depositZeroExt T i e} ξ1) w := by
      by_cases hs : ¬ isSliceLast w.src
      · exact ⟨w, hw, hs, rfl⟩
      · push Not at hs; obtain ⟨hsd, hlen1⟩ := (Walk.isLoop_def w).1 hw
        rcases walk_eq_nil_or_cons w with hw_nil | ⟨u, e_last, h_join, rfl⟩
        · rw [hw_nil] at hlen1; simp at hlen1
        · have hel_dst : isSliceLast e_last.dst := by
            rw [← Walk.dst_cons u e_last h_join, ← hsd, Walk.src_cons]; exact hs
          rcases symDeposit_zeroExt_edge_cases ξT ξ1 hξ_emb e_last with
            ⟨_, hns, _⟩ | ⟨_, hnd, _⟩ | ⟨_, hnd, _⟩
          · refine ⟨(Walk.single e_last).comp u (by
              rw [Walk.dst_single, ← Walk.dst_cons u e_last h_join, ← hsd, Walk.src_cons]),
              ⟨by rw [Walk.src_comp, Walk.dst_comp, Walk.src_single, ← h_join], by simp⟩, hns, ?_⟩
            rw [walkLength_comp, walkLength_single, walkLength_cons, add_comm]
          · exact absurd hel_dst hnd
          · exact absurd hel_dst hnd
    obtain ⟨w', hw'_loop, hw'_ns, hw'_eq⟩ := hw_rot
    rw [← hw'_eq]; obtain ⟨hsd', _⟩ := (Walk.isLoop_def w').1 hw'_loop
    have hw'_nd : ¬ isSliceLast w'.dst := hsd' ▸ hw'_ns
    have hunemb_eq : unembedDepositVertex w'.src hw'_ns = unembedDepositVertex w'.dst hw'_nd :=
      unembed_eq_of_eq_embed hw'_ns (hsd'.trans (embed_unembedDepositVertex _ hw'_nd).symm)
    rcases chain_from_not_isSliceLast ξT ξ1 hξ_emb hξ_time hξ_dep w'.length w' le_rfl hw'_ns hw'_nd
      with ⟨w₀, hw₀s, hw₀d, hw₀w⟩ | ⟨k, hk, es, hchain⟩
    · rw [← hw₀w]; rcases Nat.eq_zero_or_pos w₀.length with h0 | hp
      · rw [Walk.eq_nil_of_length_zero h0, walkLength_nil]
      · exact hloopT w₀ ⟨hw₀s.trans (hunemb_eq.trans hw₀d.symm), hp⟩
    · let mLast : Fin k := ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
      have hmLast_not : ¬ mLast.val + 1 < k := by dsimp [mLast]; omega
      let termFn := chainTerm i H ξT es (unembedDepositVertex w'.dst hw'_nd)
      have hterm_ne_bot : ∀ m : Fin k, termFn m ≠ ⊥ := fun m ↦ by
        dsimp only [termFn, chainTerm]; split_ifs <;> exact EReal.add_ne_bot_iff.2
          ⟨EReal.coe_ne_bot _, signedDist_ne_bot_of_nonnegLoopCond hloopT _ _⟩
      by_cases htop0 : signedDist (symWeight {e | 0 < i e} ξT)
          (unembedDepositVertex w'.src hw'_ns) ((es ⟨0, hk⟩).src, Sum.inl (Fin.last T)) = ⊤
      · exfalso; change signedDist _ _ _ + ∑ m : Fin k, termFn m ≤ _ at hchain
        rw [htop0, EReal.top_add_of_ne_bot (ereal_sum_ne_bot _ _ fun m _ ↦ hterm_ne_bot m)]
          at hchain; exact (EReal.coe_lt_top _).not_ge hchain
      by_cases htopL : signedDist (symWeight {e | 0 < i e} ξT)
          ((es mLast).dst, Sum.inr ()) (unembedDepositVertex w'.dst hw'_nd) = ⊤
      · exfalso; change signedDist _ _ _ + ∑ m : Fin k, termFn m ≤ _ at hchain
        rw [← Finset.add_sum_erase _ termFn (Finset.mem_univ mLast),
          show termFn mLast = ⊤ by dsimp only [termFn, chainTerm]; rw [dite_eq_right hmLast_not,
            htopL, EReal.coe_add_top],
          EReal.top_add_of_ne_bot (ereal_sum_ne_bot _ termFn fun m _ ↦ hterm_ne_bot m),
          EReal.add_top_of_ne_bot (signedDist_ne_bot_of_nonnegLoopCond hloopT _ _)] at hchain
        exact (EReal.coe_lt_top _).not_ge hchain
      · rw [← hunemb_eq] at htopL
        have htri := signedDist_triangle (symWeight {e | 0 < i e} ξT) htopL htop0
        have hcyc_le : ∑ m : Fin k,
            ((gradWithin (fun k' ↦ H k' (T + 1)) 0 (es m) : EReal) +
              signedDist (symWeight {e | 0 < i e} ξT) ((es m).dst, Sum.inr ())
                ((es ⟨(m.val + 1) % k, Nat.mod_lt _ hk⟩).src, Sum.inl (Fin.last T))) ≤
          signedDist (symWeight {e | 0 < i e} ξT)
              (unembedDepositVertex w'.src hw'_ns) ((es ⟨0, hk⟩).src, Sum.inl (Fin.last T)) +
            chainSum i H ξT es (unembedDepositVertex w'.dst hw'_nd) := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ mLast)]
          change _ ≤ _ + ∑ m : Fin k, termFn m
          conv_rhs => arg 2; rw [← Finset.sum_erase_add _ termFn (Finset.mem_univ mLast)]
          have hmod_last : (⟨(mLast.val + 1) % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨0, hk⟩ :=
            Fin.ext (by dsimp [mLast]; rw [show k - 1 + 1 = k by omega, Nat.mod_self])
          have her_eq : ∀ m ∈ (Finset.univ : Finset (Fin k)).erase mLast,
              ((gradWithin (fun k' ↦ H k' (T + 1)) 0 (es m) : EReal) +
                signedDist (symWeight {e | 0 < i e} ξT) ((es m).dst, Sum.inr ())
                  ((es ⟨(m.val + 1) % k, Nat.mod_lt _ hk⟩).src, Sum.inl (Fin.last T))) =
                termFn m := fun m hm_er ↦ by
            have hm_lt : m.val + 1 < k := by
              have := m.isLt; have := (Finset.mem_erase.1 hm_er).1
              have : m.val ≠ k - 1 := fun hv ↦ absurd (Fin.ext hv) this; omega
            dsimp only [termFn, chainTerm]; rw [dite_eq_left hm_lt,
              show (⟨(m.val + 1) % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨m.val + 1, hm_lt⟩ from
                Fin.ext (Nat.mod_eq_of_lt hm_lt)]
          rw [Finset.sum_congr rfl her_eq, hmod_last]
          have hlast_eq : termFn mLast = (gradWithin (fun k' ↦ H k' (T + 1)) 0 (es mLast) : EReal) +
              signedDist (symWeight {e | 0 < i e} ξT) ((es mLast).dst, Sum.inr ())
                (unembedDepositVertex w'.src hw'_ns) := by
            dsimp only [termFn, chainTerm]; rw [dite_eq_right hmLast_not, hunemb_eq]
          let S_er := ∑ x ∈ (Finset.univ : Finset (Fin k)).erase mLast, termFn x
          let gL := (gradWithin (fun k' ↦ H k' (T + 1)) 0 (es mLast) : EReal)
          let d1 := signedDist (symWeight {e | 0 < i e} ξT)
            ((es mLast).dst, Sum.inr ()) (unembedDepositVertex w'.src hw'_ns)
          let d2 := signedDist (symWeight {e | 0 < i e} ξT)
            (unembedDepositVertex w'.src hw'_ns) ((es ⟨0, hk⟩).src, Sum.inl (Fin.last T))
          calc S_er + (gL + signedDist (symWeight {e | 0 < i e} ξT)
                  ((es mLast).dst, Sum.inr ()) ((es ⟨0, hk⟩).src, Sum.inl (Fin.last T)))
              ≤ S_er + (gL + (d1 + d2)) := add_le_add le_rfl (add_le_add le_rfl htri)
            _ = d2 + (S_er + (gL + d1)) := by
                rw [← add_assoc gL d1 d2, add_comm (gL + d1) d2, add_left_comm]
            _ = d2 + (S_er + termFn mLast) := by rw [← hlast_eq]
        have h0_le : (0 : EReal) ≤
            (walkLength (symWeight {e | 0 < depositZeroExt T i e} ξ1) w' : EReal) :=
          (hcyc k hk es).trans (hcyc_le.trans hchain)
        rwa [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff] at h0_le

/-- **Multiplier criterion for dynamic zero-extension** (`cor:5`, `main.tex` lines 2042–2062):
if `(i, u)` solves the constitutive relation on `G^{T,ω}` and
`0 ≤ ∂_e H(0, T + 1) + u(e.src, T) - u(e.dst, ω)` for every `e : Edge G`, then
`depositZeroExt T i` admits a constitutive multiplier `v` on `G^{T+1,ω}`.
Note: as in `exists_multiplier_depositZeroExt_iff`, the intermediate divergence condition
`divFlow i = 0` in `N × {1, ..., T}` stated at line 2046 is unused and omitted. -/
theorem exists_multiplier_depositZeroExt_of_multiplier [Fintype V] (T : ℕ)
    (H : (Edge G → ℝ) → ℕ → ℝ)
    (hH : ∀ t ∈ Finset.Icc 1 (T + 1), ContDiffOn ℝ 1 (fun k ↦ H k t) (orthant (Edge G)))
    {i : Edge (depositDigraph G T) → ℝ} {u : V × (Fin (T + 1) ⊕ Unit) → ℝ}
    (hconst : ∀ e : Edge (depositDigraph G T),
      min (i e) (gradWithin (depositTimeSumPotential T H) i e - gradNode u e) = 0)
    (hmult : ∀ e : Edge G,
      0 ≤ gradWithin (fun k ↦ H k (T + 1)) 0 e +
        u (e.src, Sum.inl (Fin.last T)) - u (e.dst, Sum.inr ())) :
    ∃ v : V × (Fin (T + 2) ⊕ Unit) → ℝ, ∀ e : Edge (depositDigraph G (T + 1)),
      min (depositZeroExt T i e)
        (gradWithin (depositTimeSumPotential (T + 1) H) (depositZeroExt T i) e -
          gradNode v e) = 0 := by
  rw [exists_multiplier_depositZeroExt_iff T H hH (u := u) hconst]
  intro k hk es
  have hu_le : ∀ e' : Edge (symDigraph (depositDigraph G T) {e | 0 < i e}),
      gradNode u e' ≤ symWeight {e | 0 < i e} (gradWithin (depositTimeSumPotential T H) i) e' :=
    (constitutive_iff_gradNode_le_symWeight_of_asymm (fun e ↦ (hconst e) ▸ min_le_left _ _) _
      (fun e _ ↦ depositDigraph_not_adj_symm e.adj) u).1 hconst
  let f : Fin k → ℝ := fun m ↦ gradWithin (fun k' ↦ H k' (T + 1)) 0 (es m) +
    (u ((es ⟨(m.val + 1) % k, Nat.mod_lt _ hk⟩).src, Sum.inl (Fin.last T)) -
      u ((es m).dst, Sum.inr ()))
  have hsum_real : 0 ≤ ∑ m : Fin k, f m := by
    have h0 := Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) ↦ hmult (es m)
    dsimp only [f]; simp only [sub_eq_add_neg, Finset.sum_add_distrib] at h0 ⊢
    linarith [sum_cyclic_telescope hk es u]
  calc (0 : EReal)
      ≤ ((∑ m : Fin k, f m : ℝ) : EReal) := EReal.coe_nonneg.2 hsum_real
    _ = ∑ m : Fin k, (f m : EReal) := ereal_coe_finset_sum _ _
    _ ≤ _ := Finset.sum_le_sum fun m _ ↦ by
        dsimp only [f]; rw [EReal.coe_add]
        exact add_le_add le_rfl (signedDist_neg_le_sub_le_signedDist hu_le _ _).2

end DepositZeroExtension

end Papers.arxiv_2503_21039
