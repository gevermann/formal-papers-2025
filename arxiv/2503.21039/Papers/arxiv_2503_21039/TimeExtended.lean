module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Héctor A. Chang-Lara and Sergio D. Zapeta-Tzul, "A dynamic model of congestion",
arXiv:2503.21039, https://arxiv.org/abs/2503.21039v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Compactness.Compact
public import Papers.arxiv_2503_21039.Basic
public import Papers.arxiv_2503_21039.GeodesicWardrop
public import Papers.arxiv_2503_21039.Smirnov

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Time-Extended Digraph, Auxiliary Deposit Construction, and Dynamic Wardrop Equivalence

Sections 4.1–4.2 of Chang-Lara and Zapeta-Tzul, "A dynamic model of congestion"
(`arXiv:2503.21039v1`): `G^T`, `Γ^T`, `M^T(S)`, `M^T`, `π^T`, `G^{T,ω}`, deposit inclusions,
cost/potential extensions, walk/profile lifts, and dynamic Wardrop equivalence (`thm:ext2`).

## Formalization Notes

* Section 4.2, Lemma (line 1802): states `\iota[\pi[\gamma[q']]] = \gamma[\Omega[q']]` assuming
  only support starting at `N \times \{0\}`. Since `E^\omega` has edges only for `1 \le t \le T`,
  `Walk.nil (x, 0)` has no deposit lift
  (`depositPlanInc_timeProjPlan_transportPlan_trivial_walk_counterexample`). Adding
  `1 \le w'.dst.2.val` repairs it (`depositPlanInc_timeProjPlan_transportPlan`); the corollary
  (line 1835) and `\label{thm:ext2}` (line 1848) hold as stated.
-/

@[expose] public section

namespace Papers.arxiv_2503_21039

open Filter Finset Function Set TauCeti
open scoped ContDiff ENNReal Topology Papers.arxiv_2503_21039

private lemma isSimple_of_rank_lt {U : Type*} {D : Digraph U} (rank : U → ℕ)
    (hrank : ∀ {u v}, D.Adj u v → rank u < rank v) (w : Walk D) : w.IsSimple := by
  have hmono : ∀ {x y : U} (p : ArrowWalk D.AdjHom x y), ∀ z ∈ p.vertices, rank z ≤ rank y := by
    intro x y p; induction p with
    | nil => simp
    | @cons u v p a ih =>
      intro z hz; rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
        List.mem_singleton] at hz
      rcases hz with hz | rfl <;> [exact (ih z hz).trans (hrank a.down).le; exact le_rfl]
  rcases w with ⟨x, y, p⟩; rw [Walk.isSimple_def, TauCeti.ArrowWalk.isPath_def]
  induction p with
  | nil => simp
  | @cons u v p a ih =>
    rw [TauCeti.ArrowWalk.vertices_cons]
    exact ih.concat fun hmem ↦ (hrank a.down).not_ge (hmono p v hmem)

private lemma transportPlan_eq_zero_of_forall {U : Type*} {D : Digraph U} {q : Walk D → ℝ}
    (hq : q ∈ ProbDistSet (Walk D)) {u v : U}
    (hzero : ∀ w : Walk D, w.src = u → w.dst = v → 0 < q w → False) :
    transportPlan q (u, v) = 0 :=
  (transportPlan_def q (u, v) ▸ tsum_congr fun w : {w : Walk D // w.src = u ∧ w.dst = v} ↦
    le_antisymm (not_lt.1 fun hp ↦ hzero w.1 w.2.1 w.2.2 hp)
      (ProbDistSet.nonneg hq w.1)).trans tsum_zero

/-! ### 1. Time-Extended Digraph `G^T` (Section 4.1) -/

section TimeDigraph
variable {V : Type*}

/-- Time-extended digraph `G^T` on `V × Fin (T + 1)` with edges `((x, t), (y, t + 1))`. -/
def timeDigraph (G : Digraph V) (T : ℕ) : Digraph (V × Fin (T + 1)) where
  Adj p₁ p₂ := p₁.2.val + 1 = p₂.2.val ∧ G.Adj p₁.1 p₂.1
theorem timeDigraph_def (G : Digraph V) (T : ℕ) :
    (timeDigraph G T).Adj = fun p₁ p₂ ↦ p₁.2.val + 1 = p₂.2.val ∧ G.Adj p₁.1 p₂.1 := rfl
@[simp, grind =] theorem timeDigraph_adj (G : Digraph V) (T : ℕ) (p₁ p₂ : V × Fin (T + 1)) :
    (timeDigraph G T).Adj p₁ p₂ ↔ p₁.2.val + 1 = p₂.2.val ∧ G.Adj p₁.1 p₂.1 := Iff.rfl
/-- `timeDigraph G T` is asymmetric: every edge strictly advances time. -/
theorem timeDigraph_not_adj_symm {G : Digraph V} {T : ℕ} {p₁ p₂ : V × Fin (T + 1)}
    (h : (timeDigraph G T).Adj p₁ p₂) : ¬(timeDigraph G T).Adj p₂ p₁ := by
  rw [timeDigraph_adj] at h ⊢; omega

/-- Time-extended edge `(e, t) = ((e.src, t), (e.dst, t + 1))` in `Edge (timeDigraph G T)`. -/
def timeEdge {G : Digraph V} {T : ℕ} (e : Edge G) (t : Fin T) : Edge (timeDigraph G T) :=
  Edge.mk' (G := timeDigraph G T) (x := (e.src, t.castSucc)) (y := (e.dst, t.succ))
    ⟨by simp [Fin.val_castSucc, Fin.val_succ], e.adj⟩
@[simp, grind =] theorem timeEdge_src {G : Digraph V} {T : ℕ} (e : Edge G) (t : Fin T) :
    (timeEdge e t).src = (e.src, t.castSucc) := rfl
@[simp, grind =] theorem timeEdge_dst {G : Digraph V} {T : ℕ} (e : Edge G) (t : Fin T) :
    (timeEdge e t).dst = (e.dst, t.succ) := rfl

/-- Partition equivalence `Edge (timeDigraph G T) ≃ Edge G × Fin T`. -/
def timeEdgeEquiv (G : Digraph V) (T : ℕ) : Edge (timeDigraph G T) ≃ Edge G × Fin T where
  toFun e := (Edge.mk' e.adj.2, ⟨e.src.2.val, by have := e.dst.2.isLt; have := e.adj.1; omega⟩)
  invFun p := timeEdge p.1 p.2
  left_inv e := Edge.ext (Prod.ext rfl (Fin.ext (by simp)))
    (Prod.ext rfl (Fin.ext (by simp [e.adj.1])))
  right_inv p := Prod.ext (Edge.ext rfl rfl) (Fin.ext (by simp))
@[simp] theorem timeEdgeEquiv_symm_apply (G : Digraph V) (T : ℕ) (p : Edge G × Fin T) :
    (timeEdgeEquiv G T).symm p = timeEdge p.1 p.2 := rfl
@[simp] theorem timeEdgeEquiv_timeEdge (G : Digraph V) (T : ℕ) (e : Edge G) (t : Fin T) :
    timeEdgeEquiv G T (timeEdge e t) = (e, t) := (timeEdgeEquiv G T).apply_symm_apply (e, t)

/-- Every walk in `timeDigraph G T` advances the time coordinate by its length. -/
theorem timeDigraph_walk_time_add_length {G : Digraph V} {T : ℕ} (w : Walk (timeDigraph G T)) :
    w.src.2.val + w.length = w.dst.2.val := by
  induction w using Walk.induction with
  | nil _ => simp
  | cons _ e h ih =>
    have := congrArg (fun p : V × Fin (T + 1) ↦ p.2.val) h
    have := e.adj.1; simp only [Walk.src_cons, Walk.length_cons, Walk.dst_cons]; omega

/-- Every walk in `timeDigraph G T` is simple. -/
theorem timeDigraph_walk_isSimple {G : Digraph V} {T : ℕ} (w : Walk (timeDigraph G T)) :
    w.IsSimple :=
  isSimple_of_rank_lt (fun p ↦ p.2.val) (fun h ↦ by rw [timeDigraph_adj] at h; omega) w

/-- On a finite vertex set, every path profile on `timeDigraph G T` has finite edge flow. -/
theorem hasFiniteFlow_timeDigraph [Finite V] {G : Digraph V} {T : ℕ}
    (q' : Walk (timeDigraph G T) → ℝ) : HasFiniteFlow q' :=
  hasFiniteFlow_of_simple_support fun w _ ↦ timeDigraph_walk_isSimple w
end TimeDigraph

/-! ### 2. Extended Plans, Projections, and Dynamic Divergence Sets (Section 4.1) -/

section ExtendedPlans
variable {V : Type*}

/-- Time projection `π[γ](x, y) = ∑ t s, γ ((x, t), (y, s))` of a joint function on `N^T × N^T`. -/
def timeProjPlan (T : ℕ) (γ : (V × Fin (T + 1)) × (V × Fin (T + 1)) → ℝ) (p : V × V) : ℝ :=
  ∑ t : Fin (T + 1), ∑ s : Fin (T + 1), γ ((p.1, t), (p.2, s))
@[simp, grind =] theorem timeProjPlan_apply (T : ℕ)
    (γ : (V × Fin (T + 1)) × (V × Fin (T + 1)) → ℝ) (p : V × V) :
    timeProjPlan T γ p = ∑ t : Fin (T + 1), ∑ s : Fin (T + 1), γ ((p.1, t), (p.2, s)) := rfl
@[simp, grind =] theorem timeProjPlan_zero (T : ℕ) : timeProjPlan (V := V) T 0 = 0 := by ext; simp
@[simp, grind =] theorem timeProjPlan_add (T : ℕ)
    (γ₁ γ₂ : (V × Fin (T + 1)) × (V × Fin (T + 1)) → ℝ) :
    timeProjPlan T (γ₁ + γ₂) = timeProjPlan T γ₁ + timeProjPlan T γ₂ := by
  ext; simp [Finset.sum_add_distrib]
@[simp, grind =] theorem timeProjPlan_smul (T : ℕ) (c : ℝ)
    (γ : (V × Fin (T + 1)) × (V × Fin (T + 1)) → ℝ) :
    timeProjPlan T (c • γ) = c • timeProjPlan T γ := by ext; simp [Finset.mul_sum]
@[simp, grind =] theorem timeProjPlan_sub (T : ℕ)
    (γ₁ γ₂ : (V × Fin (T + 1)) × (V × Fin (T + 1)) → ℝ) :
    timeProjPlan T (γ₁ - γ₂) = timeProjPlan T γ₁ - timeProjPlan T γ₂ := by
  ext; simp [Finset.sum_sub_distrib]
theorem timeProjPlan_nonneg {T : ℕ} {γ : (V × Fin (T + 1)) × (V × Fin (T + 1)) → ℝ}
    (hγ : ∀ q, 0 ≤ γ q) (p : V × V) : 0 ≤ timeProjPlan T γ p :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hγ _

private def timePairEquiv (V : Type*) (T : ℕ) :
    (V × V) × (Fin (T + 1) × Fin (T + 1)) ≃ (V × Fin (T + 1)) × (V × Fin (T + 1)) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2)); invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv _ := rfl; right_inv _ := rfl

theorem continuous_timeProjPlan (T : ℕ) : Continuous (timeProjPlan (V := V) T) :=
  continuous_pi fun _ ↦ by simp only [timeProjPlan_apply]; fun_prop

theorem timeProjPlan_mem_probDistSet [Finite V] {T : ℕ}
    {γ : (V × Fin (T + 1)) × (V × Fin (T + 1)) → ℝ}
    (hγ : γ ∈ ProbDistSet ((V × Fin (T + 1)) × (V × Fin (T + 1)))) :
    timeProjPlan T γ ∈ ProbDistSet (V × V) := by
  have := Fintype.ofFinite V; rw [mem_probDistSet_iff_sum] at hγ ⊢
  refine ⟨timeProjPlan_nonneg hγ.1, Eq.symm ?_⟩
  rw [← hγ.2, ← (timePairEquiv V T).sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [timeProjPlan_apply, Fintype.sum_prod_type]; rfl

/-- Time projection `π[f](x) = ∑ t, f (x, t)` of a node function on `N^T`. -/
def timeProjDiv (T : ℕ) (f : V × Fin (T + 1) → ℝ) (x : V) : ℝ := ∑ t : Fin (T + 1), f (x, t)
@[simp, grind =] theorem timeProjDiv_apply (T : ℕ) (f : V × Fin (T + 1) → ℝ) (x : V) :
    timeProjDiv T f x = ∑ t : Fin (T + 1), f (x, t) := rfl
@[simp, grind =] theorem timeProjDiv_zero (T : ℕ) : timeProjDiv (V := V) T 0 = 0 := by ext; simp
@[simp, grind =] theorem timeProjDiv_add (T : ℕ) (f₁ f₂ : V × Fin (T + 1) → ℝ) :
    timeProjDiv T (f₁ + f₂) = timeProjDiv T f₁ + timeProjDiv T f₂ := by
  ext; simp [Finset.sum_add_distrib]
@[simp, grind =] theorem timeProjDiv_smul (T : ℕ) (c : ℝ) (f : V × Fin (T + 1) → ℝ) :
    timeProjDiv T (c • f) = c • timeProjDiv T f := by ext; simp [Finset.mul_sum]
@[simp, grind =] theorem timeProjDiv_sub (T : ℕ) (f₁ f₂ : V × Fin (T + 1) → ℝ) :
    timeProjDiv T (f₁ - f₂) = timeProjDiv T f₁ - timeProjDiv T f₂ := by
  ext; simp [Finset.sum_sub_distrib]

theorem timeProjDiv_posPart_sub_negPart (T : ℕ) (f : V × Fin (T + 1) → ℝ) :
    timeProjDiv T (f⁺) - timeProjDiv T (f⁻) = timeProjDiv T f := by
  rw [← timeProjDiv_sub, posPart_sub_negPart]

theorem timeProjDiv_posPart_of_sign {T : ℕ} {f : V × Fin (T + 1) → ℝ}
    (h0 : ∀ x : V, ∀ t : Fin (T + 1), t.val = 0 → 0 ≤ f (x, t))
    (h1 : ∀ x : V, ∀ t : Fin (T + 1), 1 ≤ t.val → f (x, t) ≤ 0) (x : V) :
    timeProjDiv T (f⁺) x = f (x, 0) := by
  rw [timeProjDiv_apply, Finset.sum_eq_single (0 : Fin (T + 1)) (fun t _ ht ↦ by
      rw [Pi.posPart_apply,
        posPart_eq_zero.2 (h1 x t (Nat.one_le_iff_ne_zero.2 (Fin.val_ne_of_ne ht)))])
    (fun h ↦ absurd (Finset.mem_univ (0 : Fin (T + 1))) h),
    Pi.posPart_apply, posPart_eq_self.2 (h0 x 0 rfl)]

theorem timeProjDiv_negPart_of_sign {T : ℕ} {f : V × Fin (T + 1) → ℝ}
    (h0 : ∀ x : V, ∀ t : Fin (T + 1), t.val = 0 → 0 ≤ f (x, t))
    (h1 : ∀ x : V, ∀ t : Fin (T + 1), 1 ≤ t.val → f (x, t) ≤ 0) (x : V) :
    timeProjDiv T (f⁻) x = -∑ t : Fin (T + 1), if 1 ≤ t.val then f (x, t) else 0 := by
  rw [timeProjDiv_apply, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases ht : 1 ≤ t.val
  · simp [ht, Pi.negPart_apply, negPart_eq_neg.2 (h1 x t ht)]
  · simp [ht, Pi.negPart_apply, negPart_eq_zero.2 (h0 x t (by omega))]

theorem margSrc_timeProjPlan [Fintype V] (T : ℕ) (γ : (V × Fin (T + 1)) × (V × Fin (T + 1)) → ℝ) :
    margSrc (timeProjPlan T γ) = timeProjDiv T (margSrc γ) := by
  ext x; simp only [margSrc_def, timeProjPlan_apply, timeProjDiv_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm
theorem margDst_timeProjPlan [Fintype V] (T : ℕ) (γ : (V × Fin (T + 1)) × (V × Fin (T + 1)) → ℝ) :
    margDst (timeProjPlan T γ) = timeProjDiv T (margDst γ) := by
  ext y; simp only [margDst_def, timeProjPlan_apply, timeProjDiv_apply, Fintype.sum_prod_type]
  exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
theorem timeProjDiv_margSrc_sub_margDst [Fintype V] (T : ℕ)
    (γ : (V × Fin (T + 1)) × (V × Fin (T + 1)) → ℝ) :
    timeProjDiv T (margSrc γ - margDst γ) =
      margSrc (timeProjPlan T γ) - margDst (timeProjPlan T γ) := by
  rw [timeProjDiv_sub, margSrc_timeProjPlan, margDst_timeProjPlan]

/-- Time-extended transport plan set `Γ^T` (lines 1518–1523). -/
def extendedPlanSet [Fintype V] (T : ℕ) (Γ : Set (V × V → ℝ)) :
    Set ((V × Fin (T + 1)) × (V × Fin (T + 1)) → ℝ) :=
  {γ ∈ ProbDistSet ((V × Fin (T + 1)) × (V × Fin (T + 1))) |
    (∀ x : V, ∀ t : Fin (T + 1), 0 < margSrc γ (x, t) → t.val = 0) ∧
    (∀ y : V, ∀ s : Fin (T + 1), 0 < margDst γ (y, s) → 1 ≤ s.val) ∧ timeProjPlan T γ ∈ Γ}
theorem extendedPlanSet_def [Fintype V] (T : ℕ) (Γ : Set (V × V → ℝ)) :
    extendedPlanSet T Γ = {γ ∈ ProbDistSet ((V × Fin (T + 1)) × (V × Fin (T + 1))) |
      (∀ x : V, ∀ t : Fin (T + 1), 0 < margSrc γ (x, t) → t.val = 0) ∧
      (∀ y : V, ∀ s : Fin (T + 1), 0 < margDst γ (y, s) → 1 ≤ s.val) ∧
      timeProjPlan T γ ∈ Γ} := rfl
@[simp, grind =] theorem mem_extendedPlanSet_iff [Fintype V] (T : ℕ) (Γ : Set (V × V → ℝ))
    {γ : (V × Fin (T + 1)) × (V × Fin (T + 1)) → ℝ} :
    γ ∈ extendedPlanSet T Γ ↔ γ ∈ ProbDistSet ((V × Fin (T + 1)) × (V × Fin (T + 1))) ∧
      (∀ x : V, ∀ t : Fin (T + 1), 0 < margSrc γ (x, t) → t.val = 0) ∧
      (∀ y : V, ∀ s : Fin (T + 1), 0 < margDst γ (y, s) → 1 ≤ s.val) ∧
      timeProjPlan T γ ∈ Γ := Iff.rfl
theorem extendedPlanSet_subset_probDistSet [Fintype V] (T : ℕ) (Γ : Set (V × V → ℝ)) :
    extendedPlanSet T Γ ⊆ ProbDistSet ((V × Fin (T + 1)) × (V × Fin (T + 1))) := fun _ h ↦ h.1

theorem isClosed_extendedPlanSet [Fintype V] (T : ℕ) {Γ : Set (V × V → ℝ)} (hΓ : IsClosed Γ) :
    IsClosed (extendedPlanSet T Γ) := by
  have hcl := ((isCompact_probDistSet.isClosed.inter (isClosed_iInter fun p :
      V × {t : Fin (T + 1) // t.val ≠ 0} ↦ isClosed_le ((continuous_apply (p.1, p.2.1)).comp
      continuous_margSrc) (continuous_const (y := (0 : ℝ))))).inter (isClosed_iInter fun p :
      V × {s : Fin (T + 1) // s.val = 0} ↦ isClosed_le ((continuous_apply (p.1, p.2.1)).comp
      continuous_margDst) (continuous_const (y := (0 : ℝ))))).inter
    (hΓ.preimage (continuous_timeProjPlan T))
  refine Eq.mpr (congrArg IsClosed ?_) hcl
  ext γ; simp only [mem_extendedPlanSet_iff, Set.mem_inter_iff, Set.mem_iInter,
    Set.mem_preimage, Set.mem_ofPred_eq, Prod.forall, Subtype.forall]
  exact ⟨fun ⟨hγ, hs, hd, hG⟩ ↦ ⟨⟨⟨hγ, fun x t ht ↦ not_lt.1 fun hp ↦ ht (hs x t hp)⟩,
      fun y s hs' ↦ not_lt.1 fun hp ↦ by have := hd y s hp; omega⟩, hG⟩,
    fun ⟨⟨⟨hγ, hs⟩, hd⟩, hG⟩ ↦ ⟨hγ, fun x t hp ↦ by_contra fun ht ↦ (hs x t ht).not_gt hp,
      fun y s hp ↦ Nat.one_le_iff_ne_zero.2 fun hs' ↦ (hd y s hs').not_gt hp, hG⟩⟩

theorem isCompact_extendedPlanSet [Fintype V] (T : ℕ) {Γ : Set (V × V → ℝ)} (hΓ : IsClosed Γ) :
    IsCompact (extendedPlanSet T Γ) :=
  isCompact_probDistSet.of_isClosed_subset (isClosed_extendedPlanSet T hΓ)
    (extendedPlanSet_subset_probDistSet T Γ)

theorem convex_extendedPlanSet [Fintype V] (T : ℕ) {Γ : Set (V × V → ℝ)} (hΓ : Convex ℝ Γ) :
    Convex ℝ (extendedPlanSet T Γ) := by
  rintro γ₁ h₁ γ₂ h₂ a b ha hb hab
  refine ⟨convex_probDistSet _ h₁.1 h₂.1 ha hb hab, fun x t hp ↦ by_contra fun ht ↦ ?_,
    fun y s hp ↦ by_contra fun hs ↦ ?_, by
      rw [timeProjPlan_add, timeProjPlan_smul, timeProjPlan_smul]
      exact hΓ h₁.2.2.2 h₂.2.2.2 ha hb hab⟩
  · simp only [margSrc_add, margSrc_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp
    nlinarith [not_lt.1 fun h ↦ ht (h₁.2.1 x t h), not_lt.1 fun h ↦ ht (h₂.2.1 x t h)]
  · simp only [margDst_add, margDst_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp
    nlinarith [not_lt.1 fun h ↦ hs (h₁.2.2.1 y s h), not_lt.1 fun h ↦ hs (h₂.2.2.1 y s h)]

/-- Dynamic divergence constraint set `M^T(S)` (`eq:ext_gamma`, lines 1538–1542). -/
def dynamicMSet (T : ℕ) (S : Set ((V → ℝ) × (V → ℝ))) : Set (V × Fin (T + 1) → ℝ) :=
  {f : V × Fin (T + 1) → ℝ | (∀ x : V, ∀ t : Fin (T + 1), t.val = 0 → 0 ≤ f (x, t)) ∧
    (∀ x : V, ∀ t : Fin (T + 1), 1 ≤ t.val → f (x, t) ≤ 0) ∧
    (timeProjDiv T (f⁺), timeProjDiv T (f⁻)) ∈ S}
@[simp, grind =] theorem mem_dynamicMSet_iff (T : ℕ) (S : Set ((V → ℝ) × (V → ℝ)))
    {f : V × Fin (T + 1) → ℝ} :
    f ∈ dynamicMSet T S ↔ (∀ x : V, ∀ t : Fin (T + 1), t.val = 0 → 0 ≤ f (x, t)) ∧
      (∀ x : V, ∀ t : Fin (T + 1), 1 ≤ t.val → f (x, t) ≤ 0) ∧
      (timeProjDiv T (f⁺), timeProjDiv T (f⁻)) ∈ S := Iff.rfl

private lemma extended_marginals_facts [Fintype V] {T : ℕ}
    {γ : (V × Fin (T + 1)) × (V × Fin (T + 1)) → ℝ}
    (hγ : γ ∈ ProbDistSet ((V × Fin (T + 1)) × (V × Fin (T + 1))))
    (hs : ∀ x t, 0 < margSrc γ (x, t) → t.val = 0)
    (hd : ∀ y s, 0 < margDst γ (y, s) → 1 ≤ s.val) :
    (∀ x t, t.val = 0 → 0 ≤ (margSrc γ - margDst γ) (x, t)) ∧
    (∀ x t, 1 ≤ t.val → (margSrc γ - margDst γ) (x, t) ≤ 0) ∧
    (margSrc γ - margDst γ)⁺ = margSrc γ ∧ (margSrc γ - margDst γ)⁻ = margDst γ := by
  have hsrcP := margSrc_mem_probDistSet hγ; have hdstP := margDst_mem_probDistSet hγ
  have hd0 (x t) (_ : t.val = 0) : margDst γ (x, t) = 0 :=
    le_antisymm (not_lt.1 fun hp ↦ by have := hd x t hp; omega) (ProbDistSet.nonneg hdstP _)
  have hs0 (x t) (_ : 1 ≤ t.val) : margSrc γ (x, t) = 0 :=
    le_antisymm (not_lt.1 fun hp ↦ by have := hs x t hp; omega) (ProbDistSet.nonneg hsrcP _)
  have hf0 (x t) (ht : t.val = 0) : 0 ≤ (margSrc γ - margDst γ) (x, t) := by
    simp [hd0 x t ht, ProbDistSet.nonneg hsrcP (x, t)]
  have hf1 (x t) (ht : 1 ≤ t.val) : (margSrc γ - margDst γ) (x, t) ≤ 0 := by
    simp [hs0 x t ht, ProbDistSet.nonneg hdstP (x, t)]
  refine ⟨hf0, hf1, ?_, ?_⟩ <;> ext ⟨x, t⟩ <;> by_cases ht : t.val = 0
  · rw [Pi.posPart_apply, posPart_eq_self.2 (hf0 x t ht)]; simp [hd0 x t ht]
  · have h1 := Nat.one_le_iff_ne_zero.2 ht
    rw [Pi.posPart_apply, posPart_eq_zero.2 (hf1 x t h1), hs0 x t h1]
  · rw [Pi.negPart_apply, negPart_eq_zero.2 (hf0 x t ht), hd0 x t ht]
  · have h1 := Nat.one_le_iff_ne_zero.2 ht
    rw [Pi.negPart_apply, negPart_eq_neg.2 (hf1 x t h1)]; simp [hs0 x t h1]

/-- Coupling decomposition `Γ^T = ⋃_{f ∈ M^T(S)} Π(f⁺, f⁻)` (lines 1532–1535). -/
theorem extendedPlanSet_eq_iUnion_piCouplings [Fintype V] (T : ℕ) (S : Set ((V → ℝ) × (V → ℝ))) :
    extendedPlanSet T (⋃ p ∈ S, PiCouplings p.1 p.2) =
      ⋃ f ∈ dynamicMSet T S, PiCouplings (f⁺) (f⁻) := by
  ext γ; simp only [mem_extendedPlanSet_iff, Set.mem_iUnion, mem_piCouplings_iff,
    mem_dynamicMSet_iff, exists_prop]
  constructor
  · rintro ⟨hγ, hsrc, hdst, _, hS, _, htpSrc, htpDst⟩
    obtain ⟨hf0, hf1, hfpos, hfneg⟩ := extended_marginals_facts hγ hsrc hdst
    refine ⟨margSrc γ - margDst γ, ⟨hf0, hf1, ?_⟩, hγ, hfpos.symm, hfneg.symm⟩
    rw [hfpos, hfneg, ← margSrc_timeProjPlan, ← margDst_timeProjPlan, htpSrc, htpDst]; exact hS
  · rintro ⟨f, ⟨hf0, hf1, hfS⟩, hγ, hsrc, hdst⟩
    refine ⟨hγ, fun x t hp ↦ by_contra fun ht ↦ ?_, fun y s hp ↦ by_contra fun hs ↦ ?_,
      ⟨(timeProjDiv T (f⁺), timeProjDiv T (f⁻)), hfS, timeProjPlan_mem_probDistSet hγ,
        by rw [margSrc_timeProjPlan, hsrc], by rw [margDst_timeProjPlan, hdst]⟩⟩
    · linarith [hsrc ▸ Pi.posPart_apply f (x, t) ▸
        posPart_eq_zero.2 (hf1 x t (Nat.one_le_iff_ne_zero.2 ht))]
    · linarith [hdst ▸ Pi.negPart_apply f (y, s) ▸ negPart_eq_zero.2 (hf0 y s (by omega))]

/-- Corollary (`cor:ext_gamma`, lines 1549–1554): for `S ⊆ ProbDistSet V ×ˢ ProbDistSet V`,
`extendedPlanSet T (⋃ p ∈ S, PiCouplings p.1 p.2) = PiDiv (dynamicMSet T S)`. -/
theorem extendedPlanSet_eq_piDiv_dynamicMSet [Fintype V] (T : ℕ)
    {S : Set ((V → ℝ) × (V → ℝ))} (hS : S ⊆ ProbDistSet V ×ˢ ProbDistSet V) :
    extendedPlanSet T (⋃ p ∈ S, PiCouplings p.1 p.2) = PiDiv (dynamicMSet T S) := by
  rw [extendedPlanSet_eq_iUnion_piCouplings]
  refine iUnion_piCouplings_posPart_negPart_eq_of_subset fun f hf ↦ ?_
  obtain ⟨h1, h2⟩ := Set.mem_prod.1 (hS hf.2.2)
  refine ⟨?_, ?_⟩ <;> rw [mem_probDistSet_iff_sum]
  · exact ⟨fun _ ↦ posPart_nonneg _, by
      rw [Fintype.sum_prod_type]; simpa [timeProjDiv_apply] using (mem_probDistSet_iff_sum.1 h1).2⟩
  · exact ⟨fun _ ↦ negPart_nonneg _, by
      rw [Fintype.sum_prod_type]; simpa [timeProjDiv_apply] using (mem_probDistSet_iff_sum.1 h2).2⟩

/-- Time-extended divergence constraint set `M^T` (lines 1560–1565). -/
def dynamicDivSet (T : ℕ) (M : Set (V → ℝ)) : Set (V × Fin (T + 1) → ℝ) :=
  {f : V × Fin (T + 1) → ℝ | (∀ x : V, ∀ t : Fin (T + 1), t.val = 0 → 0 ≤ f (x, t)) ∧
    (∀ x : V, ∀ t : Fin (T + 1), 1 ≤ t.val → f (x, t) ≤ 0) ∧ timeProjDiv T f ∈ M}
@[simp, grind =] theorem mem_dynamicDivSet_iff (T : ℕ) (M : Set (V → ℝ))
    {f : V × Fin (T + 1) → ℝ} :
    f ∈ dynamicDivSet T M ↔ (∀ x : V, ∀ t : Fin (T + 1), t.val = 0 → 0 ≤ f (x, t)) ∧
      (∀ x : V, ∀ t : Fin (T + 1), 1 ≤ t.val → f (x, t) ≤ 0) ∧ timeProjDiv T f ∈ M := Iff.rfl

private lemma eq_of_le_of_sum_eq [Fintype V] {a b : V → ℝ}
    (hle : ∀ x : V, a x ≤ b x) (hsum : ∑ x : V, a x = ∑ x : V, b x) : a = b := by
  have hpt := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ sub_nonneg.2 (hle x)).1
    (by rw [Finset.sum_sub_distrib, hsum, sub_self])
  ext x; linarith [hpt x (Finset.mem_univ x)]

/-- Corollary (lines 1558–1566): for `M ⊆ {f | f⁺ ∈ ProbDistSet V ∧ f⁻ ∈ ProbDistSet V}`,
`extendedPlanSet T (PiDiv M) = PiDiv (dynamicDivSet T M)`. -/
theorem extendedPlanSet_piDiv_eq [Fintype V] (T : ℕ) {M : Set (V → ℝ)}
    (hM : M ⊆ {f : V → ℝ | f⁺ ∈ ProbDistSet V ∧ f⁻ ∈ ProbDistSet V}) :
    extendedPlanSet T (PiDiv M) = PiDiv (dynamicDivSet T M) := by
  ext γ; rw [mem_extendedPlanSet_iff, mem_piDiv_iff, mem_piDiv_iff, mem_dynamicDivSet_iff]
  constructor
  · rintro ⟨hγ, hsrc, hdst, _, hM_mem⟩
    obtain ⟨hf0, hf1, _, _⟩ := extended_marginals_facts hγ hsrc hdst
    exact ⟨hγ, hf0, hf1, by rwa [timeProjDiv_margSrc_sub_margDst]⟩
  · rintro ⟨hγ, hf0, hf1, hgM⟩
    set f : V × Fin (T + 1) → ℝ := margSrc γ - margDst γ; set g : V → ℝ := timeProjDiv T f
    have hgP := hM hgM; have hsrcP := margSrc_mem_probDistSet hγ
    have hdstP := margDst_mem_probDistSet hγ
    let μ₀ : V → ℝ := fun x ↦ margSrc γ (x, 0) - margDst γ (x, 0)
    let μ₁ : V → ℝ := fun x ↦ margSrc γ (x, 0)
    let μ₂ : V → ℝ := fun x ↦ ∑ t : Fin (T + 1), margSrc γ (x, t)
    have hle01 (x : V) : (g⁺) x ≤ μ₀ x := by
      have hg_le : g x ≤ f (x, 0) := by
        dsimp only [g]
        rw [timeProjDiv_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (T + 1)))]
        linarith [Finset.sum_nonpos (s := univ.erase (0 : Fin (T + 1))) fun t ht ↦ hf1 x t
          (Nat.one_le_iff_ne_zero.2 (Fin.val_ne_of_ne (Finset.mem_erase.1 ht).1))]
      rw [Pi.posPart_apply, posPart_def]; exact sup_le hg_le (hf0 x 0 rfl)
    have hle12 (x : V) : μ₀ x ≤ μ₁ x := sub_le_self _ (ProbDistSet.nonneg hdstP (x, 0))
    have hle23 (x : V) : μ₁ x ≤ μ₂ x :=
      Finset.single_le_sum (fun _ _ ↦ ProbDistSet.nonneg hsrcP _) (Finset.mem_univ 0)
    have hsum_eq : ∑ x : V, (g⁺) x = ∑ x : V, μ₂ x :=
      (mem_probDistSet_iff_sum.1 hgP.1).2.trans <| by
        dsimp only [μ₂]; rw [← Fintype.sum_prod_type]
        exact (mem_probDistSet_iff_sum.1 hsrcP).2.symm
    have hs01 : ∑ x : V, (g⁺) x ≤ ∑ x : V, μ₀ x := Finset.sum_le_sum fun x _ ↦ hle01 x
    have hs12 : ∑ x : V, μ₀ x ≤ ∑ x : V, μ₁ x := Finset.sum_le_sum fun x _ ↦ hle12 x
    have hs23 : ∑ x : V, μ₁ x ≤ ∑ x : V, μ₂ x := Finset.sum_le_sum fun x _ ↦ hle23 x
    have heq12 := eq_of_le_of_sum_eq hle12 (by linarith)
    have heq23 := eq_of_le_of_sum_eq hle23 (by linarith)
    refine ⟨hγ, fun x t hpos ↦ by_contra fun ht ↦ ?_, fun y s hpos ↦ by_contra fun hs ↦ ?_,
      timeProjPlan_mem_probDistSet hγ, by rw [← timeProjDiv_margSrc_sub_margDst]; exact hgM⟩
    · have hx := congrFun heq23 x; dsimp only [μ₁, μ₂] at hx
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (T + 1)))] at hx
      linarith [(Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ ProbDistSet.nonneg hsrcP _).1
        (by linarith : ∑ s ∈ univ.erase (0 : Fin (T + 1)), margSrc γ (x, s) = 0) t
        (Finset.mem_erase.2 ⟨fun h ↦ ht (congrArg Fin.val h), Finset.mem_univ t⟩)]
    · have hy := congrFun heq12 y; dsimp only [μ₀, μ₁] at hy
      rw [show s = 0 from Fin.ext (by simp only [Fin.val_zero]; omega)] at hpos; linarith

/-- Transpose operator `π^T[v](x, t) = v(x)` (line 1590). -/
def timeProjTranspose (T : ℕ) (v : V → ℝ) (p : V × Fin (T + 1)) : ℝ := v p.1
@[simp, grind =] theorem timeProjTranspose_apply (T : ℕ) (v : V → ℝ) (p : V × Fin (T + 1)) :
    timeProjTranspose T v p = v p.1 := rfl
@[simp, grind =] theorem timeProjTranspose_zero (T : ℕ) : timeProjTranspose (V := V) T 0 = 0 := rfl
@[simp, grind =] theorem timeProjTranspose_add (T : ℕ) (v₁ v₂ : V → ℝ) :
    timeProjTranspose T (v₁ + v₂) = timeProjTranspose T v₁ + timeProjTranspose T v₂ := rfl
@[simp, grind =] theorem timeProjTranspose_smul (T : ℕ) (c : ℝ) (v : V → ℝ) :
    timeProjTranspose T (c • v) = c • timeProjTranspose T v := rfl
@[simp, grind =] theorem timeProjTranspose_sub (T : ℕ) (v₁ v₂ : V → ℝ) :
    timeProjTranspose T (v₁ - v₂) = timeProjTranspose T v₁ - timeProjTranspose T v₂ := rfl

/-- Adjoint pairing `∑ x, v x * π[f](x) = ∑ p, π^T[v](p) * f(p)`. -/
theorem sum_mul_timeProjDiv_eq_sum_timeProjTranspose_mul [Fintype V] (T : ℕ)
    (v : V → ℝ) (f : V × Fin (T + 1) → ℝ) :
    ∑ x : V, v x * timeProjDiv T f x = ∑ p : V × Fin (T + 1), timeProjTranspose T v p * f p := by
  simp_rw [timeProjDiv_apply, Finset.mul_sum, Fintype.sum_prod_type, timeProjTranspose_apply]
end ExtendedPlans

/-! ### 3. Auxiliary Deposit Digraph `G^{T,ω}` (Section 4.2) -/

section DepositDigraph
variable {V : Type*}

/-- Auxiliary deposit digraph `G^{T,ω}` on `V × (Fin (T + 1) ⊕ Unit)`, retaining `E^T` on
`Sum.inl` and adding zero-cost deposit edges `((x, t), (x, ω))` for `1 ≤ t ≤ T`. -/
def depositDigraph (G : Digraph V) (T : ℕ) : Digraph (V × (Fin (T + 1) ⊕ Unit)) where
  Adj p₁ p₂ := match p₁.2, p₂.2 with
    | Sum.inl t, Sum.inl s => t.val + 1 = s.val ∧ G.Adj p₁.1 p₂.1
    | Sum.inl t, Sum.inr () => 1 ≤ t.val ∧ p₁.1 = p₂.1
    | Sum.inr (), _ => False
theorem depositDigraph_def (G : Digraph V) (T : ℕ) :
    (depositDigraph G T).Adj = fun p₁ p₂ ↦ match p₁.2, p₂.2 with
      | Sum.inl t, Sum.inl s => t.val + 1 = s.val ∧ G.Adj p₁.1 p₂.1
      | Sum.inl t, Sum.inr () => 1 ≤ t.val ∧ p₁.1 = p₂.1
      | Sum.inr (), _ => False := rfl
@[grind =] theorem depositDigraph_adj (G : Digraph V) (T : ℕ)
    (p₁ p₂ : V × (Fin (T + 1) ⊕ Unit)) :
    (depositDigraph G T).Adj p₁ p₂ ↔
      (∃ t s : Fin (T + 1),
        p₁.2 = Sum.inl t ∧ p₂.2 = Sum.inl s ∧ t.val + 1 = s.val ∧ G.Adj p₁.1 p₂.1) ∨
      (∃ t : Fin (T + 1), 1 ≤ t.val ∧ p₁.2 = Sum.inl t ∧ p₂.2 = Sum.inr () ∧ p₁.1 = p₂.1) := by
  rcases p₁ with ⟨x, t | u⟩ <;> rcases p₂ with ⟨y, s | v⟩ <;> simp [depositDigraph]
@[simp] theorem depositDigraph_adj_inl_inl (G : Digraph V) (T : ℕ) (x y : V) (t s : Fin (T + 1)) :
    (depositDigraph G T).Adj (x, Sum.inl t) (y, Sum.inl s) ↔ t.val + 1 = s.val ∧ G.Adj x y :=
  Iff.rfl
@[simp] theorem depositDigraph_adj_inl_inr (G : Digraph V) (T : ℕ) (x y : V) (t : Fin (T + 1)) :
    (depositDigraph G T).Adj (x, Sum.inl t) (y, Sum.inr ()) ↔ 1 ≤ t.val ∧ x = y := Iff.rfl
@[simp] theorem depositDigraph_not_adj_inr (G : Digraph V) (T : ℕ) (x : V)
    (b : V × (Fin (T + 1) ⊕ Unit)) : ¬(depositDigraph G T).Adj (x, Sum.inr ()) b := by
  rcases b with ⟨y, s | u⟩ <;> simp [depositDigraph]

/-- `depositDigraph G T` is asymmetric. -/
theorem depositDigraph_not_adj_symm {G : Digraph V} {T : ℕ}
    {p₁ p₂ : V × (Fin (T + 1) ⊕ Unit)} (h : (depositDigraph G T).Adj p₁ p₂) :
    ¬(depositDigraph G T).Adj p₂ p₁ := by
  rcases p₁ with ⟨x, t | ⟨⟩⟩
  · rcases p₂ with ⟨y, s | ⟨⟩⟩
    · intro hs; have := h.1; have := hs.1; omega
    · exact depositDigraph_not_adj_inr G T y _
  · exact absurd h (depositDigraph_not_adj_inr G T x _)

/-- Embed an edge of `timeDigraph G T` into `depositDigraph G T`. -/
def Edge.toDeposit {G : Digraph V} {T : ℕ} (e : Edge (timeDigraph G T)) :
    Edge (depositDigraph G T) :=
  Edge.mk' (G := depositDigraph G T)
    (x := (e.src.1, Sum.inl e.src.2)) (y := (e.dst.1, Sum.inl e.dst.2)) e.adj
@[simp, grind =] theorem Edge.toDeposit_src {G : Digraph V} {T : ℕ} (e : Edge (timeDigraph G T)) :
    e.toDeposit.src = (e.src.1, Sum.inl e.src.2) := rfl
@[simp, grind =] theorem Edge.toDeposit_dst {G : Digraph V} {T : ℕ} (e : Edge (timeDigraph G T)) :
    e.toDeposit.dst = (e.dst.1, Sum.inl e.dst.2) := rfl
theorem Edge.toDeposit_injective {G : Digraph V} {T : ℕ} :
    Function.Injective (Edge.toDeposit (V := V) (G := G) (T := T)) := fun _ _ h ↦ Edge.ext
  (Prod.ext (congrArg (fun x ↦ x.src.1) h) (Sum.inl.inj (congrArg (fun x ↦ x.src.2) h)))
  (Prod.ext (congrArg (fun x ↦ x.dst.1) h) (Sum.inl.inj (congrArg (fun x ↦ x.dst.2) h)))

/-- Deposit edge `((x, t + 1), (x, ω))` in `Edge (depositDigraph G T)` for `t : Fin T`. -/
def depositEdge (G : Digraph V) (T : ℕ) (x : V) (t : Fin T) : Edge (depositDigraph G T) :=
  Edge.mk' (G := depositDigraph G T) (x := (x, Sum.inl t.succ)) (y := (x, Sum.inr ()))
    ⟨by simp [Fin.val_succ], rfl⟩
@[simp, grind =] theorem depositEdge_src (G : Digraph V) (T : ℕ) (x : V) (t : Fin T) :
    (depositEdge G T x t).src = (x, Sum.inl t.succ) := rfl
@[simp, grind =] theorem depositEdge_dst (G : Digraph V) (T : ℕ) (x : V) (t : Fin T) :
    (depositEdge G T x t).dst = (x, Sum.inr ()) := rfl
theorem Edge.toDeposit_ne_depositEdge {G : Digraph V} {T : ℕ} (e : Edge (timeDigraph G T))
    (x : V) (t : Fin T) : e.toDeposit ≠ depositEdge G T x t :=
  fun h ↦ Sum.inl_ne_inr (congrArg (fun u ↦ u.dst.2) h)

/-- Partition equivalence `Edge (depositDigraph G T) ≃ Edge (timeDigraph G T) ⊕ (V × Fin T)`. -/
def depositEdgeEquiv (G : Digraph V) (T : ℕ) :
    Edge (depositDigraph G T) ≃ Edge (timeDigraph G T) ⊕ (V × Fin T) where
  toFun
    | ⟨((x, Sum.inl t), (y, Sum.inl s)), h⟩ =>
      Sum.inl (Edge.mk' (G := timeDigraph G T) (x := (x, t)) (y := (y, s)) h)
    | ⟨((x, Sum.inl t), (_, Sum.inr ())), h⟩ =>
      Sum.inr (x, ⟨t.val - 1, by have := t.isLt; have := h.1; omega⟩)
    | ⟨((_, Sum.inr ()), _), h⟩ => False.elim h
  invFun := Sum.elim Edge.toDeposit (fun p ↦ depositEdge G T p.1 p.2)
  left_inv
    | ⟨((_, Sum.inl _), (_, Sum.inl _)), _⟩ => Edge.ext rfl rfl
    | ⟨((_, Sum.inl t), (_, Sum.inr ())), h⟩ => Edge.ext
      (Prod.ext rfl (congrArg Sum.inl (Fin.ext (by simp; have := h.1; omega)))) (Prod.ext h.2 rfl)
    | ⟨((_, Sum.inr ()), _), h⟩ => False.elim h
  right_inv
    | Sum.inl _ => congrArg Sum.inl (Edge.ext rfl rfl)
    | Sum.inr _ => congrArg Sum.inr (Prod.ext rfl (Fin.ext (by simp)))
@[simp] theorem depositEdgeEquiv_toDeposit {G : Digraph V} {T : ℕ} (e : Edge (timeDigraph G T)) :
    depositEdgeEquiv G T e.toDeposit = Sum.inl e :=
  (depositEdgeEquiv G T).apply_symm_apply (Sum.inl e)
@[simp] theorem depositEdgeEquiv_depositEdge (G : Digraph V) (T : ℕ) (x : V) (t : Fin T) :
    depositEdgeEquiv G T (depositEdge G T x t) = Sum.inr (x, t) :=
  (depositEdgeEquiv G T).apply_symm_apply (Sum.inr (x, t))
@[simp] theorem depositEdgeEquiv_symm_inl {G : Digraph V} {T : ℕ} (e : Edge (timeDigraph G T)) :
    (depositEdgeEquiv G T).symm (Sum.inl e) = e.toDeposit := rfl
@[simp] theorem depositEdgeEquiv_symm_inr (G : Digraph V) (T : ℕ) (p : V × Fin T) :
    (depositEdgeEquiv G T).symm (Sum.inr p) = depositEdge G T p.1 p.2 := rfl

private def depositTimeRank (T : ℕ) : Fin (T + 1) ⊕ Unit → ℕ
  | Sum.inl t => t.val | Sum.inr () => T + 1

/-- Every walk in `depositDigraph G T` is simple. -/
theorem depositDigraph_walk_isSimple {G : Digraph V} {T : ℕ} (w : Walk (depositDigraph G T)) :
    w.IsSimple :=
  isSimple_of_rank_lt (fun p ↦ depositTimeRank T p.2) (fun {p₁ p₂} h ↦ by
    rcases p₁ with ⟨x, t | ⟨⟩⟩ <;> rcases p₂ with ⟨y, s | ⟨⟩⟩
    · have := h.1; simp only [depositTimeRank]; omega
    · exact t.isLt
    · exact False.elim (depositDigraph_not_adj_inr G T x _ h)
    · exact False.elim (depositDigraph_not_adj_inr G T x _ h)) w

/-- On a finite vertex set, every path profile on `depositDigraph G T` has finite edge flow. -/
theorem hasFiniteFlow_depositDigraph [Finite V] {G : Digraph V} {T : ℕ}
    (q : Walk (depositDigraph G T) → ℝ) : HasFiniteFlow q :=
  hasFiniteFlow_of_simple_support fun w _ ↦ depositDigraph_walk_isSimple w
end DepositDigraph

/-! ### 4. Deposit Plans, Marginals, and Cost/Potential Extensions (Section 4.2) -/

private lemma eq_zero_of_margSrc_eq_zero {U : Type*} [Fintype U] {γ : U × U → ℝ}
    (hγ : ∀ q, 0 ≤ γ q) {u : U} (h0 : margSrc γ u = 0) (v : U) : γ (u, v) = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ hγ _).1 (margSrc_def γ u ▸ h0) v (mem_univ v)

private lemma eq_zero_of_margDst_eq_zero {U : Type*} [Fintype U] {γ : U × U → ℝ}
    (hγ : ∀ q, 0 ≤ γ q) {v : U} (h0 : margDst γ v = 0) (u : U) : γ (u, v) = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ hγ (w, v)).1 (margDst_def γ v ▸ h0) u (mem_univ u)

section DepositPlans
variable {V : Type*}

private lemma sum_deposit_vertex {M : Type*} [AddCommMonoid M] [Fintype V] (T : ℕ)
    (f : V × (Fin (T + 1) ⊕ Unit) → M) : (∑ p : V × (Fin (T + 1) ⊕ Unit), f p) =
      (∑ x : V, ∑ t : Fin (T + 1), f (x, Sum.inl t)) + ∑ x : V, f (x, Sum.inr ()) := by
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_sum_type, Fintype.sum_unique]
  exact Finset.sum_add_distrib

/-- Inclusion `ι : (V × V → ℝ) → ((N^{T,ω} × N^{T,ω}) → ℝ)` placing mass at `((x, 0), (y, ω))`. -/
def depositPlanInc (T : ℕ) (γ : V × V → ℝ)
    (p : (V × (Fin (T + 1) ⊕ Unit)) × (V × (Fin (T + 1) ⊕ Unit))) : ℝ :=
  match p.1.2, p.2.2 with
  | Sum.inl t, Sum.inr () => if t = 0 then γ (p.1.1, p.2.1) else 0 | _, _ => 0
@[simp] theorem depositPlanInc_inl_inr (T : ℕ) (γ : V × V → ℝ) (x y : V) (t : Fin (T + 1)) :
    depositPlanInc T γ ((x, Sum.inl t), (y, Sum.inr ())) = if t = 0 then γ (x, y) else 0 := rfl
theorem depositPlanInc_zero_inr (T : ℕ) (γ : V × V → ℝ) (x y : V) :
    depositPlanInc T γ ((x, Sum.inl 0), (y, Sum.inr ())) = γ (x, y) := by simp
@[simp] theorem depositPlanInc_inl_inl (T : ℕ) (γ : V × V → ℝ) (x y : V) (t s : Fin (T + 1)) :
    depositPlanInc T γ ((x, Sum.inl t), (y, Sum.inl s)) = 0 := rfl
@[simp] theorem depositPlanInc_inr_left (T : ℕ) (γ : V × V → ℝ) (x : V)
    (q : V × (Fin (T + 1) ⊕ Unit)) : depositPlanInc T γ ((x, Sum.inr ()), q) = 0 := rfl
theorem depositPlanInc_injective (T : ℕ) :
    Function.Injective (depositPlanInc (V := V) T) := fun _ _ h ↦ by
  ext ⟨x, y⟩; simpa using congrFun h ((x, Sum.inl 0), (y, Sum.inr ()))
theorem depositPlanInc_nonneg {T : ℕ} {γ : V × V → ℝ} (hγ : ∀ p, 0 ≤ γ p)
    (q : (V × (Fin (T + 1) ⊕ Unit)) × (V × (Fin (T + 1) ⊕ Unit))) :
    0 ≤ depositPlanInc T γ q := by
  rcases q with ⟨⟨x, t | ⟨⟩⟩, ⟨y, s | ⟨⟩⟩⟩
  all_goals first
    | exact le_rfl | (rw [depositPlanInc_inl_inr]; split_ifs <;> [exact hγ _; exact le_rfl])

private lemma sum_depositPlanInc_eq [Fintype V] {M : Type*} [AddCommMonoid M] (T : ℕ)
    (F : (V × (Fin (T + 1) ⊕ Unit)) × (V × (Fin (T + 1) ⊕ Unit)) → M)
    (h0_ll : ∀ x t y s, F ((x, Sum.inl t), (y, Sum.inl s)) = 0)
    (h0_r : ∀ x q, F ((x, Sum.inr ()), q) = 0)
    (h_lr : ∀ x t y, F ((x, Sum.inl t), (y, Sum.inr ())) =
      if t = 0 then F ((x, Sum.inl 0), (y, Sum.inr ())) else 0) :
    (∑ q, F q) = ∑ p : V × V, F ((p.1, Sum.inl 0), (p.2, Sum.inr ())) := by
  rw [Fintype.sum_prod_type, sum_deposit_vertex T]; simp only [h0_r, sum_const_zero, add_zero]
  have hrow (x t) : (∑ q, F ((x, Sum.inl t), q)) = ∑ y : V, F ((x, Sum.inl t), (y, Sum.inr ())) :=
    (sum_deposit_vertex T _).trans (by simp [h0_ll])
  have hcol (x y) : (∑ t : Fin (T + 1), F ((x, Sum.inl t), (y, Sum.inr ()))) =
      F ((x, Sum.inl 0), (y, Sum.inr ())) := by
    rw [Finset.sum_congr rfl fun t _ ↦ h_lr x t y]; simp
  simp_rw [hrow]; rw [Finset.sum_congr rfl fun x _ ↦
    Finset.sum_comm (f := fun t y ↦ F ((x, Sum.inl t), (y, Sum.inr ())))]; simp_rw [hcol]
  exact (Fintype.sum_prod_type (f := fun p : V × V ↦ F ((p.1, Sum.inl 0), (p.2, Sum.inr ())))).symm

theorem depositPlanInc_mem_probDistSet_iff [Finite V] {T : ℕ} {γ : V × V → ℝ} :
    depositPlanInc T γ ∈ ProbDistSet ((V × (Fin (T + 1) ⊕ Unit)) × (V × (Fin (T + 1) ⊕ Unit))) ↔
      γ ∈ ProbDistSet (V × V) := by
  have := Fintype.ofFinite V
  have hsum : (∑ q, depositPlanInc T γ q) = ∑ p : V × V, γ p :=
    (sum_depositPlanInc_eq T (depositPlanInc T γ) (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
      fun _ _ _ ↦ by simp).trans (by simp)
  rw [mem_probDistSet_iff_sum, mem_probDistSet_iff_sum, hsum]
  exact ⟨fun ⟨h0, hs⟩ ↦ ⟨fun ⟨x, y⟩ ↦ by simpa using h0 ((x, Sum.inl 0), (y, Sum.inr ())), hs⟩,
    fun ⟨h0, hs⟩ ↦ ⟨depositPlanInc_nonneg h0, hs⟩⟩

/-- Deposit-extended plan set `Γ^{T,ω} = {ι[γ] ∈ 𝒫(N^{T,ω} × N^{T,ω}) | γ ∈ Γ}` (line 1728). -/
def depositExtendedPlanSet (T : ℕ) (Γ : Set (V × V → ℝ)) :
    Set ((V × (Fin (T + 1) ⊕ Unit)) × (V × (Fin (T + 1) ⊕ Unit)) → ℝ) :=
  {γ' ∈ ProbDistSet ((V × (Fin (T + 1) ⊕ Unit)) × (V × (Fin (T + 1) ⊕ Unit))) |
    ∃ γ ∈ Γ, γ' = depositPlanInc T γ}
@[simp, grind =] theorem mem_depositExtendedPlanSet_iff (T : ℕ) (Γ : Set (V × V → ℝ))
    {γ' : (V × (Fin (T + 1) ⊕ Unit)) × (V × (Fin (T + 1) ⊕ Unit)) → ℝ} :
    γ' ∈ depositExtendedPlanSet T Γ ↔
      γ' ∈ ProbDistSet ((V × (Fin (T + 1) ⊕ Unit)) × (V × (Fin (T + 1) ⊕ Unit))) ∧
        ∃ γ ∈ Γ, γ' = depositPlanInc T γ := Iff.rfl

/-- Initial-time inclusion `ι₀[μ](x, t)` on `V × (Fin (T + 1) ⊕ Unit)` (lines 1733–1736). -/
def depositInitInc (T : ℕ) (μ : V → ℝ) (p : V × (Fin (T + 1) ⊕ Unit)) : ℝ :=
  match p.2 with | Sum.inl t => if t = 0 then μ p.1 else 0 | Sum.inr () => 0
@[simp] theorem depositInitInc_inl (T : ℕ) (μ : V → ℝ) (x : V) (t : Fin (T + 1)) :
    depositInitInc T μ (x, Sum.inl t) = if t = 0 then μ x else 0 := rfl
@[simp] theorem depositInitInc_inr (T : ℕ) (μ : V → ℝ) (x : V) :
    depositInitInc T μ (x, Sum.inr ()) = 0 := rfl
theorem depositInitInc_injective (T : ℕ) :
    Function.Injective (depositInitInc (V := V) T) := fun _ _ h ↦ by
  ext x; simpa using congrFun h (x, Sum.inl 0)

/-- Final-deposit inclusion `ι_ω[ν](y, s)` on `V × (Fin (T + 1) ⊕ Unit)` (lines 1738–1741). -/
def depositEndInc (T : ℕ) (ν : V → ℝ) (p : V × (Fin (T + 1) ⊕ Unit)) : ℝ :=
  match p.2 with | Sum.inl _ => 0 | Sum.inr () => ν p.1
@[simp] theorem depositEndInc_inl (T : ℕ) (ν : V → ℝ) (x : V) (t : Fin (T + 1)) :
    depositEndInc T ν (x, Sum.inl t) = 0 := rfl
@[simp] theorem depositEndInc_inr (T : ℕ) (ν : V → ℝ) (y : V) :
    depositEndInc T ν (y, Sum.inr ()) = ν y := rfl
theorem depositEndInc_injective (T : ℕ) :
    Function.Injective (depositEndInc (V := V) T) := fun _ _ h ↦ by
  ext y; simpa using congrFun h (y, Sum.inr ())

theorem depositInitInc_mem_probDistSet [Finite V] {T : ℕ} {μ : V → ℝ}
    (hμ : μ ∈ ProbDistSet V) : depositInitInc T μ ∈ ProbDistSet (V × (Fin (T + 1) ⊕ Unit)) := by
  have := Fintype.ofFinite V; rw [mem_probDistSet_iff_sum] at hμ ⊢
  refine ⟨fun ⟨x, a⟩ ↦ ?_, by rw [sum_deposit_vertex T]; simp [hμ.2]⟩
  cases a with
  | inl _ => simp only [depositInitInc_inl]; split_ifs <;> [exact hμ.1 x; exact le_rfl]
  | inr u => cases u; simp

theorem depositEndInc_mem_probDistSet [Finite V] {T : ℕ} {ν : V → ℝ}
    (hν : ν ∈ ProbDistSet V) : depositEndInc T ν ∈ ProbDistSet (V × (Fin (T + 1) ⊕ Unit)) := by
  have := Fintype.ofFinite V; rw [mem_probDistSet_iff_sum] at hν ⊢
  refine ⟨fun ⟨y, a⟩ ↦ ?_, by rw [sum_deposit_vertex T]; simp [hν.2]⟩
  cases a with
  | inl _ => exact le_rfl
  | inr u => cases u; exact hν.1 y

/-- Lemma (lines 1744–1749): source marginal `π⁻[ι[γ]] = ι₀[π⁻[γ]]`. -/
theorem margSrc_depositPlanInc [Fintype V] (T : ℕ) (γ : V × V → ℝ) :
    margSrc (depositPlanInc T γ) = depositInitInc T (margSrc γ) := by
  ext ⟨x, a⟩; rw [margSrc_def, sum_deposit_vertex T]
  cases a with
  | inl t =>
    simp only [depositPlanInc_inl_inl, depositPlanInc_inl_inr, sum_const_zero, zero_add,
      depositInitInc_inl]; split_ifs <;> [exact (margSrc_def γ x).symm; simp]
  | inr u => cases u; simp

/-- Lemma (lines 1744–1749): target marginal `π⁺[ι[γ]] = ι_ω[π⁺[γ]]`. -/
theorem margDst_depositPlanInc [Fintype V] (T : ℕ) (γ : V × V → ℝ) :
    margDst (depositPlanInc T γ) = depositEndInc T (margDst γ) := by
  ext ⟨y, b⟩; rw [margDst_def, sum_deposit_vertex T]
  cases b with
  | inl _ => simp
  | inr v => cases v; simp [margDst_def]

/-- Deposit divergence constraint set `M^ω(S)` (`eq:ext_gamma_omega`, line 1770). -/
def depositMSet (T : ℕ) (S : Set ((V → ℝ) × (V → ℝ))) :
    Set (V × (Fin (T + 1) ⊕ Unit) → ℝ) :=
  {f | ∃ p ∈ S, f = depositInitInc T p.1 - depositEndInc T p.2}
@[simp, grind =] theorem mem_depositMSet_iff (T : ℕ) (S : Set ((V → ℝ) × (V → ℝ)))
    {f : V × (Fin (T + 1) ⊕ Unit) → ℝ} :
    f ∈ depositMSet T S ↔ ∃ p ∈ S, f = depositInitInc T p.1 - depositEndInc T p.2 := Iff.rfl

/-- Corollary (`cor:ext_gamma2`, lines 1763–1772): for `S ⊆ ProbDistSet V ×ˢ ProbDistSet V`,
`Γ^{T,ω} = ⋃_{(μ, ν) ∈ S} Π(ι₀[μ], ι_ω[ν]) = Π(G^{T,ω}, M^ω(S))`. -/
theorem depositExtendedPlanSet_eq_piDiv [Fintype V] (T : ℕ)
    {S : Set ((V → ℝ) × (V → ℝ))} (hS : S ⊆ ProbDistSet V ×ˢ ProbDistSet V) :
    depositExtendedPlanSet T (⋃ p ∈ S, PiCouplings p.1 p.2) =
        ⋃ p ∈ S, PiCouplings (depositInitInc T p.1) (depositEndInc T p.2) ∧
      depositExtendedPlanSet T (⋃ p ∈ S, PiCouplings p.1 p.2) =
        PiDiv (depositMSet T S) := by
  have h1 : depositExtendedPlanSet T (⋃ p ∈ S, PiCouplings p.1 p.2) =
      ⋃ p ∈ S, PiCouplings (depositInitInc T p.1) (depositEndInc T p.2) := by
    ext γ'; simp only [mem_depositExtendedPlanSet_iff, Set.mem_iUnion, mem_piCouplings_iff,
      exists_prop]
    constructor
    · rintro ⟨hγ', γ, ⟨⟨μ, ν⟩, hμν, _, hsrc, hdst⟩, rfl⟩
      exact ⟨(μ, ν), hμν, hγ', by rw [margSrc_depositPlanInc, hsrc],
        by rw [margDst_depositPlanInc, hdst]⟩
    · rintro ⟨⟨μ, ν⟩, hμν, hγ', hsrc', hdst'⟩
      let γ : V × V → ℝ := fun p ↦ γ' ((p.1, Sum.inl 0), (p.2, Sum.inr ()))
      have heq : γ' = depositPlanInc T γ := by
        ext ⟨⟨x, a⟩, ⟨y, b⟩⟩
        cases a with
        | inl t =>
          cases b with
          | inl _ =>
            exact eq_zero_of_margDst_eq_zero (ProbDistSet.nonneg hγ') (by rw [hdst']; simp) _
          | inr v =>
            cases v; rw [depositPlanInc_inl_inr]; split_ifs with ht
            · simp [γ, ht]
            · exact eq_zero_of_margSrc_eq_zero (ProbDistSet.nonneg hγ') (by rw [hsrc']; simp [ht]) _
        | inr u =>
          cases u; exact eq_zero_of_margSrc_eq_zero (ProbDistSet.nonneg hγ') (by rw [hsrc']; simp) _
      exact ⟨hγ', γ, ⟨⟨(μ, ν), hμν, depositPlanInc_mem_probDistSet_iff.1 (heq ▸ hγ'),
        depositInitInc_injective T (by rw [← margSrc_depositPlanInc, ← heq, hsrc']),
        depositEndInc_injective T (by rw [← margDst_depositPlanInc, ← heq, hdst'])⟩, heq⟩⟩
  refine ⟨h1, ?_⟩
  rw [h1, Set.iUnion₂_congr fun p hp ↦ piCouplings_eq_piDiv_singleton_of_disjoint
    (depositInitInc_mem_probDistSet (Set.mem_prod.1 (hS hp)).1)
    (depositEndInc_mem_probDistSet (Set.mem_prod.1 (hS hp)).2) fun ⟨x, a⟩ ↦ by
      cases a with
      | inl t => exact Or.inr (depositEndInc_inl T p.2 x t)
      | inr u => cases u; exact Or.inl (depositInitInc_inr T p.1 x)]
  ext γ'; simp only [Set.mem_iUnion, mem_piDiv_iff, Set.mem_singleton_iff, exists_prop,
    mem_depositMSet_iff]
  exact ⟨fun ⟨p, hp, hγ', hd⟩ ↦ ⟨hγ', p, hp, hd⟩, fun ⟨hγ', p, hp, hd⟩ ↦ ⟨p, hp, hγ', hd⟩⟩
end DepositPlans

/-! ### 5. Cost and Potential Extensions on `G^{T,ω}` (Section 4.2) -/

section DepositExtensions
variable {V : Type*} {G : Digraph V}

/-- Restrict an edge flow `i` on `depositDigraph G T` to `Edge (timeDigraph G T)`. -/
def depositEdgeRestrict (T : ℕ) (i : Edge (depositDigraph G T) → ℝ)
    (e : Edge (timeDigraph G T)) : ℝ := i e.toDeposit
@[simp, grind =] theorem depositEdgeRestrict_apply (T : ℕ) (i : Edge (depositDigraph G T) → ℝ)
    (e : Edge (timeDigraph G T)) : depositEdgeRestrict T i e = i e.toDeposit := rfl

/-- Extend a cost function `g` on `G^T` to `G^{T,ω}` by `0` on deposit edges (lines 1778–1784). -/
def depositCostExt (T : ℕ) (g : (Edge (timeDigraph G T) → ℝ) → (Edge (timeDigraph G T) → ℝ))
    (i : Edge (depositDigraph G T) → ℝ) (e : Edge (depositDigraph G T)) : ℝ :=
  match depositEdgeEquiv G T e with | Sum.inl e' => g (depositEdgeRestrict T i) e' | Sum.inr _ => 0
@[simp] theorem depositCostExt_toDeposit (T : ℕ)
    (g : (Edge (timeDigraph G T) → ℝ) → (Edge (timeDigraph G T) → ℝ))
    (i : Edge (depositDigraph G T) → ℝ) (e : Edge (timeDigraph G T)) :
    depositCostExt T g i e.toDeposit = g (depositEdgeRestrict T i) e := by simp [depositCostExt]
@[simp] theorem depositCostExt_depositEdge (T : ℕ)
    (g : (Edge (timeDigraph G T) → ℝ) → (Edge (timeDigraph G T) → ℝ))
    (i : Edge (depositDigraph G T) → ℝ) (x : V) (t : Fin T) :
    depositCostExt T g i (depositEdge G T x t) = 0 := by simp [depositCostExt]
theorem depositCostExt_nonneg {T : ℕ}
    {g : (Edge (timeDigraph G T) → ℝ) → (Edge (timeDigraph G T) → ℝ)}
    (hg : ∀ j ∈ orthant (Edge (timeDigraph G T)), ∀ e', 0 ≤ g j e')
    {i : Edge (depositDigraph G T) → ℝ} (hi : i ∈ orthant (Edge (depositDigraph G T)))
    (e : Edge (depositDigraph G T)) : 0 ≤ depositCostExt T g i e := by
  dsimp [depositCostExt]; cases depositEdgeEquiv G T e with
  | inl e' => exact hg (depositEdgeRestrict T i) (fun _ ↦ hi _) e' | inr _ => exact le_rfl

/-- Extend a potential `H` on `G^T` to `G^{T,ω}` via `H(i) = H(i')` (lines 1785–1786). -/
def depositPotentialExt (T : ℕ) (H : (Edge (timeDigraph G T) → ℝ) → ℝ)
    (i : Edge (depositDigraph G T) → ℝ) : ℝ := H (depositEdgeRestrict T i)
@[simp, grind =] theorem depositPotentialExt_apply (T : ℕ) (H : (Edge (timeDigraph G T) → ℝ) → ℝ)
    (i : Edge (depositDigraph G T) → ℝ) :
    depositPotentialExt T H i = H (depositEdgeRestrict T i) := rfl
theorem convexOn_depositPotentialExt (T : ℕ) {H : (Edge (timeDigraph G T) → ℝ) → ℝ}
    (hconv : ConvexOn ℝ (orthant (Edge (timeDigraph G T))) H) :
    ConvexOn ℝ (orthant (Edge (depositDigraph G T))) (depositPotentialExt T H) :=
  ⟨convex_orthant _, fun _ hx _ hy _ _ ha hb hab ↦
    hconv.2 (fun e ↦ hx e.toDeposit) (fun e ↦ hy e.toDeposit) ha hb hab⟩

section DepositCalculus
variable [Fintype V]

private noncomputable def depositRestrictCLM (T : ℕ) :
    (Edge (depositDigraph G T) → ℝ) →L[ℝ] (Edge (timeDigraph G T) → ℝ) :=
  ContinuousLinearMap.pi fun e ↦ ContinuousLinearMap.proj e.toDeposit

theorem contDiffOn_depositPotentialExt (T : ℕ) {H : (Edge (timeDigraph G T) → ℝ) → ℝ}
    (hH : ContDiffOn ℝ 1 H (orthant (Edge (timeDigraph G T)))) :
    ContDiffOn ℝ 1 (depositPotentialExt T H) (orthant (Edge (depositDigraph G T))) :=
  hH.comp (depositRestrictCLM (G := G) T).contDiff.contDiffOn fun _ hj e ↦ hj e.toDeposit

private lemma fderivWithin_depositPotentialExt (T : ℕ) {H : (Edge (timeDigraph G T) → ℝ) → ℝ}
    (hH : ContDiffOn ℝ 1 H (orthant (Edge (timeDigraph G T))))
    {i : Edge (depositDigraph G T) → ℝ} (hi : i ∈ orthant (Edge (depositDigraph G T))) :
    fderivWithin ℝ (depositPotentialExt T H) (orthant (Edge (depositDigraph G T))) i =
      (fderivWithin ℝ H (orthant (Edge (timeDigraph G T)))
        (depositEdgeRestrict T i)).comp (depositRestrictCLM (G := G) T) :=
  have hm : MapsTo (depositRestrictCLM (G := G) T) (orthant (Edge (depositDigraph G T)))
      (orthant (Edge (timeDigraph G T))) := fun _ hx e' ↦ hx e'.toDeposit
  ((hH.differentiableOn one_ne_zero (depositEdgeRestrict T i) (hm hi)).hasFDerivWithinAt.comp i
    (depositRestrictCLM (G := G) T).hasFDerivAt.hasFDerivWithinAt hm).fderivWithin
    (uniqueDiffOn_orthant _ i hi)

theorem gradWithin_depositPotentialExt_toDeposit (T : ℕ) {H : (Edge (timeDigraph G T) → ℝ) → ℝ}
    (hH : ContDiffOn ℝ 1 H (orthant (Edge (timeDigraph G T))))
    {i : Edge (depositDigraph G T) → ℝ} (hi : i ∈ orthant (Edge (depositDigraph G T)))
    (e : Edge (timeDigraph G T)) :
    gradWithin (depositPotentialExt T H) i e.toDeposit =
      gradWithin H (depositEdgeRestrict T i) e := by
  have hR : depositRestrictCLM (G := G) T (basisVec e.toDeposit) = basisVec e := by
    ext e'; by_cases h : e' = e <;> simp [depositRestrictCLM, h, Edge.toDeposit_injective.ne]
  rw [gradWithin_apply, partialDerivWithin_def, fderivWithin_depositPotentialExt T hH hi,
    ContinuousLinearMap.comp_apply, hR, ← partialDerivWithin_def, ← gradWithin_apply]

theorem gradWithin_depositPotentialExt_depositEdge (T : ℕ) {H : (Edge (timeDigraph G T) → ℝ) → ℝ}
    (hH : ContDiffOn ℝ 1 H (orthant (Edge (timeDigraph G T))))
    {i : Edge (depositDigraph G T) → ℝ} (hi : i ∈ orthant (Edge (depositDigraph G T)))
    (x : V) (t : Fin T) :
    gradWithin (depositPotentialExt T H) i (depositEdge G T x t) = 0 := by
  have hR : depositRestrictCLM (G := G) T (basisVec (depositEdge G T x t)) = 0 := by
    ext e'; exact basisVec_apply_of_ne (Edge.toDeposit_ne_depositEdge e' x t)
  rw [gradWithin_apply, partialDerivWithin_def, fderivWithin_depositPotentialExt T hH hi,
    ContinuousLinearMap.comp_apply, hR, map_zero]

theorem gradWithin_depositPotentialExt (T : ℕ) {H : (Edge (timeDigraph G T) → ℝ) → ℝ}
    (hH : ContDiffOn ℝ 1 H (orthant (Edge (timeDigraph G T))))
    {i : Edge (depositDigraph G T) → ℝ} (hi : i ∈ orthant (Edge (depositDigraph G T))) :
    gradWithin (depositPotentialExt T H) i = depositCostExt T (gradWithin H) i := by
  ext e; rcases (depositEdgeEquiv G T).symm.surjective e with ⟨e' | ⟨x, t⟩, rfl⟩
  · simpa using gradWithin_depositPotentialExt_toDeposit T hH hi e'
  · simpa using gradWithin_depositPotentialExt_depositEdge T hH hi x t

theorem isPotentialFor_depositPotentialExt (T : ℕ) {H : (Edge (timeDigraph G T) → ℝ) → ℝ}
    {g : (Edge (timeDigraph G T) → ℝ) → (Edge (timeDigraph G T) → ℝ)}
    (hH : IsPotentialFor H g) :
    IsPotentialFor (depositPotentialExt T H) (depositCostExt T g) := by
  rw [isPotentialFor_iff] at hH ⊢
  refine ⟨contDiffOn_depositPotentialExt T hH.1, fun i hi ↦ ?_⟩
  rw [gradWithin_depositPotentialExt T hH.1 hi]
  ext e; rcases (depositEdgeEquiv G T).symm.surjective e with ⟨e' | ⟨x, t⟩, rfl⟩
  · rw [depositEdgeEquiv_symm_inl, depositCostExt_toDeposit, depositCostExt_toDeposit,
      hH.2 (depositEdgeRestrict T i) (fun _ ↦ hi _)]
  · simp
end DepositCalculus
end DepositExtensions

/-! ### 6. Walk and Profile Deposit Lifts, Counterexample, and Wardrop Equivalence (Section 4.2) -/

private lemma walk_vertices_injective {U : Type*} {D : Digraph U} :
    Function.Injective (fun w : Walk D ↦ w.walk.vertices) := by
  rintro ⟨x₁, y₁, p₁⟩ ⟨x₂, y₂, p₂⟩ h
  have hs : x₁ = x₂ := Option.some.inj <| by
    rw [← @Quiver.Path.vertices_head? U ⟨D.AdjHom⟩ x₁ y₁ p₁,
      ← @Quiver.Path.vertices_head? U ⟨D.AdjHom⟩ x₂ y₂ p₂]; exact congrArg List.head? h
  have ht : y₁ = y₂ := Option.some.inj <| by
    rw [← TauCeti.ArrowWalk.vertices_getLast? p₁,
      ← TauCeti.ArrowWalk.vertices_getLast? p₂]; exact congrArg List.getLast? h
  subst hs ht; exact Sigma.ext rfl
    (heq_of_eq (Sigma.ext rfl (heq_of_eq (TauCeti.ArrowWalk.vertices_injective h))))

private lemma walk_cons_vertices {U : Type*} {D : Digraph U} (w : Walk D) (e : Edge D)
    (h : w.dst = e.src) : (w.cons e h).walk.vertices = w.walk.vertices.concat e.dst :=
  TauCeti.ArrowWalk.vertices_cons w.walk ⟨h ▸ e.adj⟩

section WalkAndProfileLifts
variable {V : Type*}

private lemma walk_length_pos_of_inl_inr {G : Digraph V} {T : ℕ} {w : Walk (depositDigraph G T)}
    {x y : V} {t : Fin (T + 1)} (hs : w.src = (x, Sum.inl t)) (hd : w.dst = (y, Sum.inr ())) :
    1 ≤ w.length := by
  by_contra h0; have hw := Walk.eq_nil_of_length_zero (Nat.eq_zero_of_not_pos h0)
  exact Sum.inl_ne_inr ((congrArg Prod.snd hs).symm.trans
    (((congrArg Walk.src hw).trans (congrArg Walk.dst hw).symm) ▸ congrArg Prod.snd hd))

/-- Lift an `ArrowWalk` from `timeDigraph G T` to `depositDigraph G T`. -/
def arrowWalkToDeposit {G : Digraph V} {T : ℕ} {a b : V × Fin (T + 1)}
    (p : ArrowWalk (timeDigraph G T).AdjHom a b) :
    ArrowWalk (depositDigraph G T).AdjHom (a.1, Sum.inl a.2) (b.1, Sum.inl b.2) :=
  @Quiver.Path.rec (V × Fin (T + 1)) ⟨(timeDigraph G T).AdjHom⟩ a
    (fun b _ ↦ ArrowWalk (depositDigraph G T).AdjHom (a.1, Sum.inl a.2) (b.1, Sum.inl b.2))
    (ArrowWalk.nil (a.1, Sum.inl a.2)) (fun {_ _} _ e ih ↦ ArrowWalk.cons ih ⟨e.down⟩) b p

/-- Embed `w' : Walk (timeDigraph G T)` into `Walk (depositDigraph G T)` without a deposit edge. -/
def Walk.toDepositBase {G : Digraph V} {T : ℕ} (w' : Walk (timeDigraph G T)) :
    Walk (depositDigraph G T) :=
  ⟨(w'.src.1, Sum.inl w'.src.2), (w'.dst.1, Sum.inl w'.dst.2), arrowWalkToDeposit w'.walk⟩
@[simp, grind =] theorem Walk.toDepositBase_src {G : Digraph V} {T : ℕ}
    (w' : Walk (timeDigraph G T)) : w'.toDepositBase.src = (w'.src.1, Sum.inl w'.src.2) := rfl
@[simp, grind =] theorem Walk.toDepositBase_dst {G : Digraph V} {T : ℕ}
    (w' : Walk (timeDigraph G T)) : w'.toDepositBase.dst = (w'.dst.1, Sum.inl w'.dst.2) := rfl

private lemma toDepositBase_nil {G : Digraph V} {T : ℕ} (x : V × Fin (T + 1)) :
    (Walk.nil x : Walk (timeDigraph G T)).toDepositBase = Walk.nil (x.1, Sum.inl x.2) := rfl
private lemma toDepositBase_cons {G : Digraph V} {T : ℕ} (w' : Walk (timeDigraph G T))
    (e' : Edge (timeDigraph G T)) (h : w'.dst = e'.src) :
    (w'.cons e' h).toDepositBase = w'.toDepositBase.cons e'.toDeposit
      (by rw [Walk.toDepositBase_dst, Edge.toDeposit_src, h]) := by
  rcases w' with ⟨x, y, p⟩; change y = e'.src at h; subst h; rfl
private lemma Walk.toDepositBase_vertices {G : Digraph V} {T : ℕ} (w' : Walk (timeDigraph G T)) :
    w'.toDepositBase.walk.vertices = w'.walk.vertices.map (fun p ↦ (p.1, Sum.inl p.2)) := by
  induction w' using Walk.induction with
  | nil _ => rfl
  | cons _ _ _ ih =>
    rw [toDepositBase_cons, walk_cons_vertices, walk_cons_vertices, List.map_concat, ih]; rfl
@[simp, grind =] theorem Walk.toDepositBase_length {G : Digraph V} {T : ℕ}
    (w' : Walk (timeDigraph G T)) : w'.toDepositBase.length = w'.length := by
  induction w' using Walk.induction with
  | nil _ => rfl
  | cons _ _ _ ih => rw [toDepositBase_cons, Walk.length_cons, Walk.length_cons, ih]
@[simp, grind =] theorem Walk.toDepositBase_edgeList {G : Digraph V} {T : ℕ}
    (w' : Walk (timeDigraph G T)) : w'.toDepositBase.edgeList = w'.edgeList.map Edge.toDeposit := by
  induction w' using Walk.induction with
  | nil _ => simp [toDepositBase_nil]
  | cons _ _ _ ih => simp [toDepositBase_cons, ih]
private lemma Walk.toDepositBase_edgeCount {G : Digraph V} {T : ℕ} (w' : Walk (timeDigraph G T))
    (e' : Edge (timeDigraph G T)) : w'.toDepositBase.edgeCount e'.toDeposit = w'.edgeCount e' := by
  induction w' using Walk.induction with
  | nil _ => simp [toDepositBase_nil]
  | cons _ _ _ ih =>
    rw [toDepositBase_cons, Walk.edgeCount_cons, Walk.edgeCount_cons, ih]
    split_ifs with h1 h2 h2 <;> try rfl
    · exact absurd (Edge.toDeposit_injective h1) h2
    · exact absurd (congrArg Edge.toDeposit h2) h1

/-- Extend `w' : Walk (timeDigraph G T)` (`1 ≤ w'.dst.2.val`) to `depositDigraph G T` (`Ω(w')`). -/
def walkToDeposit {G : Digraph V} (T : ℕ) (w' : Walk (timeDigraph G T)) (hw : 1 ≤ w'.dst.2.val) :
    Walk (depositDigraph G T) :=
  w'.toDepositBase.cons
    (depositEdge G T w'.dst.1 ⟨w'.dst.2.val - 1, by have := w'.dst.2.isLt; omega⟩)
    (by simp only [Walk.toDepositBase_dst, depositEdge_src]
        exact Prod.ext rfl (congrArg Sum.inl (Fin.ext (by simp; omega))))
@[simp, grind =] theorem walkToDeposit_src {G : Digraph V} (T : ℕ) (w' : Walk (timeDigraph G T))
    (hw : 1 ≤ w'.dst.2.val) : (walkToDeposit T w' hw).src = (w'.src.1, Sum.inl w'.src.2) := rfl
@[simp, grind =] theorem walkToDeposit_dst {G : Digraph V} (T : ℕ) (w' : Walk (timeDigraph G T))
    (hw : 1 ≤ w'.dst.2.val) : (walkToDeposit T w' hw).dst = (w'.dst.1, Sum.inr ()) := rfl
@[simp, grind =] theorem walkToDeposit_length {G : Digraph V} (T : ℕ) (w' : Walk (timeDigraph G T))
    (hw : 1 ≤ w'.dst.2.val) : (walkToDeposit T w' hw).length = w'.length + 1 := by
  dsimp only [walkToDeposit]; rw [Walk.length_cons, Walk.toDepositBase_length]
@[simp, grind =] theorem walkToDeposit_edgeList {G : Digraph V} (T : ℕ)
    (w' : Walk (timeDigraph G T)) (hw : 1 ≤ w'.dst.2.val) :
    (walkToDeposit T w' hw).edgeList = w'.edgeList.map Edge.toDeposit ++
      [depositEdge G T w'.dst.1 ⟨w'.dst.2.val - 1, by have := w'.dst.2.isLt; omega⟩] := by
  dsimp only [walkToDeposit]; rw [Walk.edgeList_cons, Walk.toDepositBase_edgeList]
theorem walkToDeposit_edgeCount_toDeposit {G : Digraph V} (T : ℕ) (w' : Walk (timeDigraph G T))
    (hw : 1 ≤ w'.dst.2.val) (e' : Edge (timeDigraph G T)) :
    (walkToDeposit T w' hw).edgeCount e'.toDeposit = w'.edgeCount e' := by
  dsimp only [walkToDeposit]; rw [Walk.edgeCount_cons, Walk.toDepositBase_edgeCount]
  split_ifs with h <;> [exact absurd h.symm (Edge.toDeposit_ne_depositEdge e' _ _); exact rfl]

/-- Auxiliary restriction of an `ArrowWalk` in `depositDigraph G T` ending at `Sum.inl`. -/
def arrowWalkToTime {G : Digraph V} {T : ℕ} :
    ∀ {a b : V × (Fin (T + 1) ⊕ Unit)} (p : ArrowWalk (depositDigraph G T).AdjHom a b)
      {y : V} {s : Fin (T + 1)}, b = (y, Sum.inl s) →
        {w' : Walk (timeDigraph G T) // a = (w'.src.1, Sum.inl w'.src.2) ∧ w'.dst = (y, s) ∧
          w'.walk.vertices.map (fun q ↦ (q.1, Sum.inl q.2)) = p.vertices}
  | _, _, @Quiver.Path.nil _ .(_) _, y, s, hb => ⟨Walk.nil (y, s), hb, rfl, by subst hb; rfl⟩
  | _, _, @Quiver.Path.cons _ .(_) _ ⟨z₁, Sum.inr ⟨⟩⟩ _ _ e, y, s, hb =>
    False.elim (depositDigraph_not_adj_inr G T z₁ (y, Sum.inl s) (hb ▸ e.down))
  | _, _, @Quiver.Path.cons _ .(_) _ ⟨z₁, Sum.inl t⟩ _ q e, y, s, hb =>
    let res := arrowWalkToTime q rfl
    let edge : Edge (timeDigraph G T) := Edge.mk' (G := timeDigraph G T) (x := (z₁, t))
      (y := (y, s)) ((depositDigraph_adj_inl_inl G T z₁ y t s).1 (hb ▸ e.down))
    ⟨res.1.cons edge (res.2.2.1.trans (Edge.src_mk' _).symm), res.2.1, rfl, by
      subst hb; rw [walk_cons_vertices, List.map_concat, res.2.2.2]
      exact (TauCeti.ArrowWalk.vertices_cons q e).symm⟩

/-- Auxiliary restriction of an `ArrowWalk` ending at `Sum.inr ()` with `1 ≤ p.length`. -/
def walkRestrictAux {G : Digraph V} (T : ℕ) {a b : V × (Fin (T + 1) ⊕ Unit)}
    (p : ArrowWalk (depositDigraph G T).AdjHom a b)
    (hdst : b.2 = Sum.inr ()) (hlen : 1 ≤ p.length) :
    {w' : Walk (timeDigraph G T) //
      a = (w'.src.1, Sum.inl w'.src.2) ∧ w'.dst.1 = b.1 ∧ 1 ≤ w'.dst.2.val ∧
      (w'.walk.vertices.map (fun q ↦ (q.1, Sum.inl q.2))).concat b = p.vertices} :=
  match p with
  | @Quiver.Path.nil _ .(_) _ => False.elim (by simp at hlen)
  | @Quiver.Path.cons _ .(_) _ ⟨z₁, Sum.inr ⟨⟩⟩ _ _ e =>
    False.elim (depositDigraph_not_adj_inr G T z₁ b e.down)
  | @Quiver.Path.cons _ .(_) _ ⟨z₁, Sum.inl t⟩ _ q e =>
    have hadj : 1 ≤ t.val ∧ z₁ = b.1 := (depositDigraph_adj_inl_inr G T z₁ b.1 t).1
      ((Prod.ext rfl hdst : b = (b.1, Sum.inr ())) ▸ e.down)
    let res := arrowWalkToTime q (y := z₁) (s := t) rfl
    ⟨res.1, res.2.1, (congrArg Prod.fst res.2.2.1).trans hadj.2,
      (congrArg (fun p : V × Fin (T + 1) ↦ p.2.val) res.2.2.1) ▸ hadj.1,
      by rw [res.2.2.2]; exact (TauCeti.ArrowWalk.vertices_cons q e).symm⟩

/-- Restrict a walk `w : Walk (depositDigraph G T)` ending at `Sum.inr ()` with `1 ≤ w.length`. -/
def walkRestrict {G : Digraph V} (T : ℕ) (w : Walk (depositDigraph G T))
    (hdst : w.dst.2 = Sum.inr ()) (hlen : 1 ≤ w.length) : Walk (timeDigraph G T) :=
  (walkRestrictAux T w.walk hdst hlen).1
theorem walkRestrict_src {G : Digraph V} (T : ℕ) (w : Walk (depositDigraph G T))
    (hdst : w.dst.2 = Sum.inr ()) (hlen : 1 ≤ w.length) :
    ((walkRestrict T w hdst hlen).src.1, Sum.inl (walkRestrict T w hdst hlen).src.2) = w.src :=
  (walkRestrictAux T w.walk hdst hlen).2.1.symm
theorem walkRestrict_dst_fst {G : Digraph V} (T : ℕ) (w : Walk (depositDigraph G T))
    (hdst : w.dst.2 = Sum.inr ()) (hlen : 1 ≤ w.length) :
    (walkRestrict T w hdst hlen).dst.1 = w.dst.1 := (walkRestrictAux T w.walk hdst hlen).2.2.1
theorem one_le_walkRestrict_dst {G : Digraph V} (T : ℕ) (w : Walk (depositDigraph G T))
    (hdst : w.dst.2 = Sum.inr ()) (hlen : 1 ≤ w.length) :
    1 ≤ (walkRestrict T w hdst hlen).dst.2.val := (walkRestrictAux T w.walk hdst hlen).2.2.2.1

theorem walkToDeposit_walkRestrict {G : Digraph V} (T : ℕ) (w : Walk (depositDigraph G T))
    (hdst : w.dst.2 = Sum.inr ()) (hlen : 1 ≤ w.length) :
    walkToDeposit T (walkRestrict T w hdst hlen) (one_le_walkRestrict_dst T w hdst hlen) = w :=
  walk_vertices_injective <| by
    dsimp only [walkToDeposit]
    rw [walk_cons_vertices, Walk.toDepositBase_vertices, depositEdge_dst]
    rw [show ((walkRestrict T w hdst hlen).dst.1, (Sum.inr () : Fin (T + 1) ⊕ Unit)) = w.dst from
      Prod.ext (walkRestrict_dst_fst T w hdst hlen) hdst.symm]
    exact (walkRestrictAux T w.walk hdst hlen).2.2.2.2

theorem walkToDeposit_injective {G : Digraph V} (T : ℕ) {w₁ w₂ : Walk (timeDigraph G T)}
    {h₁ : 1 ≤ w₁.dst.2.val} {h₂ : 1 ≤ w₂.dst.2.val}
    (heq : walkToDeposit T w₁ h₁ = walkToDeposit T w₂ h₂) : w₁ = w₂ := by
  have hdrop (w : Walk (timeDigraph G T)) (hw : 1 ≤ w.dst.2.val) :
      (walkToDeposit T w hw).walk.vertices.dropLast =
        w.walk.vertices.map (fun p ↦ (p.1, Sum.inl p.2)) := by
    dsimp only [walkToDeposit]; rw [walk_cons_vertices, List.concat_eq_append,
      List.dropLast_concat, Walk.toDepositBase_vertices]
  have hv := congrArg (fun w : Walk (depositDigraph G T) ↦ w.walk.vertices.dropLast) heq
  rw [hdrop w₁ h₁, hdrop w₂ h₂] at hv
  exact walk_vertices_injective <|
    (List.map_injective_iff.2 fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simpa using h) hv

theorem walkRestrict_walkToDeposit {G : Digraph V} (T : ℕ) (w' : Walk (timeDigraph G T))
    (hw : 1 ≤ w'.dst.2.val) : walkRestrict T (walkToDeposit T w' hw) rfl (by simp) = w' :=
  walkToDeposit_injective T (walkToDeposit_walkRestrict T (walkToDeposit T w' hw) rfl (by simp))

/-- Bijection between walks in `G^T` ending at `1 ≤ t` and walks in `G^{T,ω}` ending at `N^ω`. -/
def walkDepositEquiv (G : Digraph V) (T : ℕ) :
    {w' : Walk (timeDigraph G T) // 1 ≤ w'.dst.2.val} ≃
      {w : Walk (depositDigraph G T) // w.dst.2 = Sum.inr () ∧ 1 ≤ w.length} where
  toFun w' := ⟨walkToDeposit T w'.1 w'.2, rfl, by simp⟩
  invFun w := ⟨walkRestrict T w.1 w.2.1 w.2.2, one_le_walkRestrict_dst T w.1 w.2.1 w.2.2⟩
  left_inv w' := by dsimp only; exact Subtype.ext (walkRestrict_walkToDeposit T w'.1 w'.2)
  right_inv w := by dsimp only; exact Subtype.ext (walkToDeposit_walkRestrict T w.1 w.2.1 w.2.2)
@[simp] theorem walkDepositEquiv_apply (G : Digraph V) (T : ℕ)
    (w' : {w' : Walk (timeDigraph G T) // 1 ≤ w'.dst.2.val}) :
    (walkDepositEquiv G T w' : Walk (depositDigraph G T)) = walkToDeposit T w'.1 w'.2 := rfl

/-- Deposit lift `Ω[q']` of a path profile `q'` on `G^T` to `G^{T,ω}` (lines 1793–1800). -/
def profileToDeposit {G : Digraph V} (T : ℕ) (q' : Walk (timeDigraph G T) → ℝ)
    (w : Walk (depositDigraph G T)) : ℝ :=
  if hw : w.dst.2 = Sum.inr () ∧ 1 ≤ w.length then q' (walkRestrict T w hw.1 hw.2) else 0
@[simp] theorem profileToDeposit_walkToDeposit {G : Digraph V} (T : ℕ)
    (q' : Walk (timeDigraph G T) → ℝ) (w' : Walk (timeDigraph G T)) (hw : 1 ≤ w'.dst.2.val) :
    profileToDeposit T q' (walkToDeposit T w' hw) = q' w' := by
  have hc : (walkToDeposit T w' hw).dst.2 = Sum.inr () ∧ 1 ≤ (walkToDeposit T w' hw).length :=
    ⟨rfl, by simp⟩
  dsimp only [profileToDeposit]; rw [dite_eq_left hc, walkRestrict_walkToDeposit]
theorem profileToDeposit_eq_zero_of_not {G : Digraph V} (T : ℕ) (q' : Walk (timeDigraph G T) → ℝ)
    {w : Walk (depositDigraph G T)} (hw : ¬(w.dst.2 = Sum.inr () ∧ 1 ≤ w.length)) :
    profileToDeposit T q' w = 0 := by dsimp only [profileToDeposit]; rw [dite_eq_right hw]
theorem profileToDeposit_nonneg {G : Digraph V} {T : ℕ} {q' : Walk (timeDigraph G T) → ℝ}
    (hq' : ∀ w', 0 ≤ q' w') (w : Walk (depositDigraph G T)) : 0 ≤ profileToDeposit T q' w := by
  dsimp only [profileToDeposit]; split_ifs <;> [exact hq' _; exact le_rfl]

private lemma hasSum_subtype_of_supp {α : Type*} {p : α → Prop} {f : α → ℝ} {r : ℝ}
    (h0 : ∀ a, ¬p a → f a = 0) : HasSum (fun a : {a // p a} ↦ f a.1) r ↔ HasSum f r :=
  Subtype.coe_injective.hasSum_iff fun a ha ↦ h0 a fun hp ↦ ha ⟨⟨a, hp⟩, rfl⟩

private lemma hasSum_profileToDeposit_iff {G : Digraph V} {T : ℕ}
    (q' : Walk (timeDigraph G T) → ℝ) :
    HasSum (profileToDeposit T q') 1 ↔
      HasSum (fun w' : {w' : Walk (timeDigraph G T) // 1 ≤ w'.dst.2.val} ↦ q' w'.1) 1 := by
  rw [← hasSum_subtype_of_supp (p := fun w : Walk (depositDigraph G T) ↦
    w.dst.2 = Sum.inr () ∧ 1 ≤ w.length) fun w hw ↦ profileToDeposit_eq_zero_of_not T q' hw,
    ← (walkDepositEquiv G T).hasSum_iff]; simp [Function.comp_def]

theorem profileToDeposit_mem_probDistSet_iff {G : Digraph V} {T : ℕ}
    {q' : Walk (timeDigraph G T) → ℝ} (hq' : q' ∈ ProbDistSet (Walk (timeDigraph G T))) :
    profileToDeposit T q' ∈ ProbDistSet (Walk (depositDigraph G T)) ↔
      ∀ w' : Walk (timeDigraph G T), 0 < q' w' → 1 ≤ w'.dst.2.val := by
  rw [mem_probDistSet_iff, hasSum_profileToDeposit_iff]
  constructor
  · rintro ⟨_, hsum⟩ w' hpos; by_contra hw'
    have hs_sub : Summable fun u : {u : Walk (timeDigraph G T) // 1 ≤ u.dst.2.val} ↦ q' u.1 :=
      (ProbDistSet.summable hq').comp_injective Subtype.coe_injective
    have hs_neg : Summable fun u : {u : Walk (timeDigraph G T) // ¬(1 ≤ u.dst.2.val)} ↦ q' u.1 :=
      (ProbDistSet.summable hq').comp_injective Subtype.coe_injective
    have hsplit : ∑' u, q' u = (∑' u : {u // 1 ≤ u.dst.2.val}, q' u.1) +
        ∑' u : {u // ¬(1 ≤ u.dst.2.val)}, q' u.1 := by
      rw [← (Equiv.sumCompl (fun u : Walk (timeDigraph G T) ↦ 1 ≤ u.dst.2.val)).tsum_eq q',
        tsum_congr (g := Sum.elim (fun u : {u // 1 ≤ u.dst.2.val} ↦ q' u.1)
          (fun u : {u // ¬(1 ≤ u.dst.2.val)} ↦ q' u.1)) fun x ↦ by cases x <;> rfl]
      exact hs_sub.tsum_sum hs_neg
    rw [ProbDistSet.tsum_eq_one hq', hsum.tsum_eq] at hsplit
    linarith [hs_neg.le_tsum ⟨w', hw'⟩ fun u _ ↦ ProbDistSet.nonneg hq' u.1]
  · exact fun hsupp ↦ ⟨profileToDeposit_nonneg hq'.1,
      (hasSum_subtype_of_supp (p := fun w' : Walk (timeDigraph G T) ↦ 1 ≤ w'.dst.2.val)
        fun w' hw' ↦ le_antisymm (not_lt.1 fun hp ↦ hw' (hsupp w' hp))
          (ProbDistSet.nonneg hq' w')).2 (ProbDistSet.hasSum hq')⟩

/-- Restriction `q'` of a deposit profile `q` on `G^{T,ω}` to `G^T` (line 1800). -/
def profileRestrict {G : Digraph V} (T : ℕ) (q : Walk (depositDigraph G T) → ℝ)
    (w' : Walk (timeDigraph G T)) : ℝ :=
  if hw : 1 ≤ w'.dst.2.val then q (walkToDeposit T w' hw) else 0

/-- Unique restriction characterization (lines 1799–1800). -/
theorem existsUnique_profileToDeposit_eq {G : Digraph V} {T : ℕ}
    {q : Walk (depositDigraph G T) → ℝ} (hq : q ∈ ProbDistSet (Walk (depositDigraph G T)))
    (hsupp : ∀ w : Walk (depositDigraph G T), 0 < q w → w.dst.2 = Sum.inr () ∧ 1 ≤ w.length) :
    ∃! q' : Walk (timeDigraph G T) → ℝ,
      q' ∈ ProbDistSet (Walk (timeDigraph G T)) ∧ profileToDeposit T q' = q := by
  refine ⟨profileRestrict T q, ⟨⟨fun w' ↦ ?_, ?_⟩, ?_⟩, ?_⟩
  · dsimp only [profileRestrict]; split_ifs <;> [exact ProbDistSet.nonneg hq _; exact le_rfl]
  · refine (hasSum_subtype_of_supp (p := fun w' : Walk (timeDigraph G T) ↦ 1 ≤ w'.dst.2.val)
      fun w' hw' ↦ by dsimp only [profileRestrict]; rw [dite_eq_right hw']).1
      (((walkDepositEquiv G T).hasSum_iff.2 ((hasSum_subtype_of_supp (p := fun w :
        Walk (depositDigraph G T) ↦ w.dst.2 = Sum.inr () ∧ 1 ≤ w.length) fun w hw ↦ le_antisymm
        (not_lt.1 fun hp ↦ hw (hsupp w hp)) (ProbDistSet.nonneg hq w)).2
        (ProbDistSet.hasSum hq))).congr_fun fun w' ↦ by simp [profileRestrict, w'.2])
  · ext w; dsimp only [profileToDeposit]; split_ifs with hw
    · dsimp only [profileRestrict]
      rw [dite_eq_left (one_le_walkRestrict_dst T w hw.1 hw.2), walkToDeposit_walkRestrict]
    · exact (le_antisymm (not_lt.1 fun hpos ↦ hw (hsupp w hpos)) (ProbDistSet.nonneg hq w)).symm
  · rintro q' ⟨hq'P, rfl⟩
    have hq'_supp := (profileToDeposit_mem_probDistSet_iff hq'P).1 hq
    ext w'; dsimp only [profileRestrict]; split_ifs with hw'
    · rw [profileToDeposit_walkToDeposit]
    · exact le_antisymm (not_lt.1 fun hpos ↦ hw' (hq'_supp w' hpos)) (ProbDistSet.nonneg hq'P w')

private lemma walkPair_sigma_ext {G : Digraph V} {T : ℕ} {x y : V} {t : Fin (T + 1)}
    {s₁ s₂ : {s : Fin (T + 1) // 1 ≤ s.val}} (hs : s₁ = s₂)
    {w₁ : {w' : Walk (timeDigraph G T) // w'.src = (x, t) ∧ w'.dst = (y, s₁.1)}}
    {w₂ : {w' : Walk (timeDigraph G T) // w'.src = (x, t) ∧ w'.dst = (y, s₂.1)}}
    (hw : w₁.1 = w₂.1) :
    (⟨s₁, w₁⟩ : Σ s : {s : Fin (T + 1) // 1 ≤ s.val},
      {w' : Walk (timeDigraph G T) // w'.src = (x, t) ∧ w'.dst = (y, s.1)}) = ⟨s₂, w₂⟩ := by
  subst hs; exact congrArg (Sigma.mk s₁) (Subtype.ext hw)

private def walkPairDepositEquiv (G : Digraph V) (T : ℕ) (x y : V) (t : Fin (T + 1)) :
    (Σ s : {s : Fin (T + 1) // 1 ≤ s.val},
        {w' : Walk (timeDigraph G T) // w'.src = (x, t) ∧ w'.dst = (y, s.1)}) ≃
      {w : Walk (depositDigraph G T) // w.src = (x, Sum.inl t) ∧ w.dst = (y, Sum.inr ())} where
  toFun p := ⟨walkToDeposit T p.2.1 (by rw [p.2.2.2]; exact p.1.2), by simp [p.2.2.1],
    by simp [p.2.2.2]⟩
  invFun w :=
    have hlen := walk_length_pos_of_inl_inr w.2.1 w.2.2
    have hdst : w.1.dst.2 = Sum.inr () := congrArg Prod.snd w.2.2
    have hsrc := (walkRestrict_src T w.1 hdst hlen).trans w.2.1
    let w' := walkRestrict T w.1 hdst hlen
    ⟨⟨w'.dst.2, one_le_walkRestrict_dst T w.1 hdst hlen⟩, ⟨w',
      Prod.ext (congrArg (fun p ↦ p.1) hsrc) (Sum.inl.inj (congrArg (fun p ↦ p.2) hsrc)),
      Prod.ext ((walkRestrict_dst_fst T w.1 hdst hlen).trans (congrArg Prod.fst w.2.2)) rfl⟩⟩
  left_inv := by
    rintro ⟨⟨s, hs⟩, ⟨w', _, hwd⟩⟩; dsimp only
    have h1 := walkRestrict_walkToDeposit T w' (hwd ▸ hs)
    exact walkPair_sigma_ext (Subtype.ext (by dsimp only; rw [h1, hwd])) h1
  right_inv w := by dsimp only; exact Subtype.ext (walkToDeposit_walkRestrict T w.1 _ _)

/-- Counterexample showing literal Lemma (line 1802) fails on trivial length-`0` walks
`Walk.nil (x, 0)` when `1 ≤ T`. -/
theorem depositPlanInc_timeProjPlan_transportPlan_trivial_walk_counterexample :
    ∃ (V : Type) (_ : Fintype V) (G : Digraph V) (T : ℕ) (q' : Walk (timeDigraph G T) → ℝ),
      1 ≤ T ∧ q' ∈ ProbDistSet (Walk (timeDigraph G T)) ∧
      (∀ w' : Walk (timeDigraph G T), 0 < q' w' → w'.src.2.val = 0) ∧
      depositPlanInc T (timeProjPlan T (transportPlan q')) ≠
        transportPlan (profileToDeposit T q') := by
  let G : Digraph (Fin 2) := ⟨fun x y ↦ x = 0 ∧ y = 1⟩
  let w₀ : Walk (timeDigraph G 1) := Walk.nil ((0 : Fin 2), (0 : Fin 2))
  refine ⟨Fin 2, inferInstance, G, 1, basisVec w₀, le_rfl, basisVec_mem_probDistSet w₀,
    fun w' hw' ↦ by_contra fun h ↦ by
      rw [basisVec_apply_of_ne fun he ↦ h (by rw [he]; simp [w₀])] at hw'; simp at hw',
    fun heq ↦ ?_⟩
  have hpt := congrFun heq (((0 : Fin 2), Sum.inl (0 : Fin 2)), ((0 : Fin 2), Sum.inr ()))
  have hL : depositPlanInc 1 (timeProjPlan 1 (transportPlan (basisVec w₀)))
      (((0 : Fin 2), Sum.inl (0 : Fin 2)), ((0 : Fin 2), Sum.inr ())) = 1 := by
    rw [depositPlanInc_zero_inr, timeProjPlan_apply, transportPlan_single_walk w₀]
    simp [w₀, Fin.sum_univ_two]
  have hR : transportPlan (profileToDeposit 1 (basisVec w₀))
      (((0 : Fin 2), Sum.inl (0 : Fin 2)), ((0 : Fin 2), Sum.inr ())) = 0 := by
    rw [transportPlan_def]; refine (tsum_congr fun w ↦ ?_).trans tsum_zero
    have hc : w.1.dst.2 = Sum.inr () ∧ 1 ≤ w.1.length :=
      ⟨congrArg Prod.snd w.2.2, walk_length_pos_of_inl_inr w.2.1 w.2.2⟩
    dsimp only [profileToDeposit]; rw [dite_eq_left hc]
    exact basisVec_apply_of_ne fun heqw ↦ by
      have h1 := one_le_walkRestrict_dst 1 w.1 hc.1 hc.2; rw [heqw] at h1; simp [w₀] at h1
  linarith

private lemma transportPlan_profileToDeposit_eq_zero {G : Digraph V} {T : ℕ}
    {q' : Walk (timeDigraph G T) → ℝ} (hωP : profileToDeposit T q' ∈ ProbDistSet _)
    {u v : V × (Fin (T + 1) ⊕ Unit)} (huv : u.2 = Sum.inr () ∨ ∃ s, v.2 = Sum.inl s) :
    transportPlan (profileToDeposit T q') (u, v) = 0 :=
  transportPlan_eq_zero_of_forall hωP fun w hws hwd hpos ↦ by
    dsimp only [profileToDeposit] at hpos; split_ifs at hpos with hw
    · rcases huv with hu | ⟨s, hv⟩
      · exact Sum.inl_ne_inr ((congrArg Prod.snd (walkRestrict_src T w hw.1 hw.2)).trans (hws ▸ hu))
      · exact Sum.inl_ne_inr (hv ▸ hwd ▸ hw.1)
    · exact lt_irrefl (0 : ℝ) hpos

/-- Repaired transport-plan lemma (line 1802): when `q' ∈ 𝒫(Path(G^T))` is supported on walks
starting at `N × {0}` and ending at `N × {1, ..., T}`, `ι[π[γ[q']]] = γ[Ω[q']]`. -/
theorem depositPlanInc_timeProjPlan_transportPlan {G : Digraph V} (T : ℕ)
    {q' : Walk (timeDigraph G T) → ℝ} (hq' : q' ∈ ProbDistSet (Walk (timeDigraph G T)))
    (hsupp : ∀ w' : Walk (timeDigraph G T), 0 < q' w' →
      w'.src.2.val = 0 ∧ 1 ≤ w'.dst.2.val) :
    depositPlanInc T (timeProjPlan T (transportPlan q')) =
      transportPlan (profileToDeposit T q') := by
  have hωP := (profileToDeposit_mem_probDistSet_iff hq').2 fun w' hpos ↦ (hsupp w' hpos).2
  ext ⟨⟨x, a⟩, ⟨y, b⟩⟩; rcases a with t | ⟨⟩ <;> rcases b with s | ⟨⟩
  · rw [depositPlanInc_inl_inl, transportPlan_profileToDeposit_eq_zero hωP (Or.inr ⟨s, rfl⟩)]
  · rw [depositPlanInc_inl_inr]
    have hsum_R : transportPlan (profileToDeposit T q') ((x, Sum.inl t), (y, Sum.inr ())) =
        ∑ s : {s : Fin (T + 1) // 1 ≤ s.val}, transportPlan q' ((x, t), (y, s.1)) := by
      rw [transportPlan_def]
      have hs : Summable fun p : Σ s : {s : Fin (T + 1) // 1 ≤ s.val},
          {w' : Walk (timeDigraph G T) // w'.src = (x, t) ∧ w'.dst = (y, s.1)} ↦ q' p.2.1 :=
        (ProbDistSet.summable hq').comp_injective <| by
          rintro ⟨s₁, w₁, _, hw₁d⟩ ⟨s₂, w₂, _, hw₂d⟩ (rfl : w₁ = w₂)
          exact walkPair_sigma_ext (Subtype.ext (congrArg Prod.snd (hw₁d.symm.trans hw₂d))) rfl
      have hcomp : (fun p : Σ s : {s : Fin (T + 1) // 1 ≤ s.val},
          {w' : Walk (timeDigraph G T) // w'.src = (x, t) ∧ w'.dst = (y, s.1)} ↦
          profileToDeposit T q' ((walkPairDepositEquiv G T x y t) p).1) = fun p ↦ q' p.2.1 := by
        ext p; exact profileToDeposit_walkToDeposit T q' p.2.1 (by rw [p.2.2.2]; exact p.1.2)
      rw [← (walkPairDepositEquiv G T x y t).tsum_eq _, hcomp,
        hs.tsum_sigma' fun _ ↦ hs.comp_injective sigma_mk_injective, tsum_fintype]; rfl
    have h0_s0 : transportPlan q' ((x, t), (y, 0)) = 0 :=
      transportPlan_eq_zero_of_forall hq' fun w' _ hwd hpos ↦ by
        have h1 := (hsupp w' hpos).2; rw [hwd] at h1; simp at h1
    have hsum_sub :
        (∑ s : {s : Fin (T + 1) // 1 ≤ s.val}, transportPlan q' ((x, t), (y, s.1))) =
          ∑ s : Fin (T + 1), transportPlan q' ((x, t), (y, s)) :=
      (Finset.sum_subtype (univ.erase (0 : Fin (T + 1))) (fun s ↦ by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff,
            Fin.val_zero]; exact Nat.one_le_iff_ne_zero.symm)
        fun s ↦ transportPlan q' ((x, t), (y, s))).symm.trans <| by
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin (T + 1))), h0_s0, sub_zero]
    rw [hsum_R, hsum_sub]; split_ifs with ht
    · rw [timeProjPlan_apply, Finset.sum_eq_single t _ fun h ↦ absurd (Finset.mem_univ t) h]
      intro t' _ ht'; refine Finset.sum_eq_zero fun s _ ↦
        transportPlan_eq_zero_of_forall hq' fun w' hws _ hp ↦ ?_
      have h0 := (hsupp w' hp).1; rw [hws] at h0
      exact ht' (Fin.ext (h0.trans (congrArg Fin.val ht).symm))
    · symm; refine Finset.sum_eq_zero fun s _ ↦
        transportPlan_eq_zero_of_forall hq' fun w' hws _ hp ↦ ?_
      have h0 := (hsupp w' hp).1; rw [hws] at h0; exact ht (Fin.ext h0)
  all_goals rw [depositPlanInc_inr_left, transportPlan_profileToDeposit_eq_zero hωP (Or.inl rfl)]

private lemma transportPlan_pos_of_walk_pos {U : Type*} {D : Digraph U} {q : Walk D → ℝ}
    (hq : q ∈ ProbDistSet (Walk D)) {w : Walk D} (hw : 0 < q w) :
    0 < transportPlan q (w.src, w.dst) :=
  hw.trans_le ((ProbDistSet.summable hq).comp_injective Subtype.coe_injective |>.le_tsum
    ⟨w, rfl, rfl⟩ fun u _ ↦ ProbDistSet.nonneg hq u.1)

/-- Corollary (lines 1834–1836): for `q' ∈ 𝒫(Path(G^T))`, `q' ∈ 𝒬(Γ^T)` iff `Ω[q'] ∈ 𝒬(Γ^{T,ω})`. -/
theorem mem_feasibleProfiles_extendedPlanSet_iff [Fintype V] {G : Digraph V} (T : ℕ)
    (Γ : Set (V × V → ℝ)) {q' : Walk (timeDigraph G T) → ℝ}
    (hq' : q' ∈ ProbDistSet (Walk (timeDigraph G T))) :
    q' ∈ FeasibleProfiles (timeDigraph G T) (extendedPlanSet T Γ) ↔
      profileToDeposit T q' ∈
        FeasibleProfiles (depositDigraph G T) (depositExtendedPlanSet T Γ) := by
  rw [mem_feasibleProfiles_iff, mem_feasibleProfiles_iff, mem_extendedPlanSet_iff,
    mem_depositExtendedPlanSet_iff]
  constructor
  · rintro ⟨_, _, hsrc, hdst, htpG⟩
    have hsupp (w' : Walk (timeDigraph G T)) (hpos : 0 < q' w') :
        w'.src.2.val = 0 ∧ 1 ≤ w'.dst.2.val :=
      have htp := transportPlan_pos_of_walk_pos hq' hpos
      ⟨hsrc w'.src.1 w'.src.2 (margSrc_def (transportPlan q') w'.src ▸ htp.trans_le
        (Finset.single_le_sum (fun p _ ↦ transportPlan_nonneg hq'.1 (w'.src, p)) (mem_univ _))),
       hdst w'.dst.1 w'.dst.2 (margDst_def (transportPlan q') w'.dst ▸ htp.trans_le
        (Finset.single_le_sum (fun p _ ↦ transportPlan_nonneg hq'.1 (p, w'.dst)) (mem_univ _)))⟩
    have hωP := (profileToDeposit_mem_probDistSet_iff hq').2 fun w' hpos ↦ (hsupp w' hpos).2
    exact ⟨hωP, transportPlan_mem_probDistSet hωP, timeProjPlan T (transportPlan q'), htpG,
      (depositPlanInc_timeProjPlan_transportPlan T hq' hsupp).symm⟩
  · rintro ⟨hωP, _, γ, hγG, htpω⟩
    have hsupp (w' : Walk (timeDigraph G T)) (hpos : 0 < q' w') :
        w'.src.2.val = 0 ∧ 1 ≤ w'.dst.2.val := by
      have h1 := (profileToDeposit_mem_probDistSet_iff hq').1 hωP w' hpos
      have htp := transportPlan_pos_of_walk_pos hωP
        (by simpa using hpos : 0 < profileToDeposit T q' (walkToDeposit T w' h1))
      rw [walkToDeposit_src, walkToDeposit_dst, htpω, depositPlanInc_inl_inr] at htp
      split_ifs at htp with hs0 <;>
        [exact ⟨congrArg Fin.val hs0, h1⟩; exact absurd htp (lt_irrefl 0)]
    have htp_eq : depositPlanInc T (timeProjPlan T (transportPlan q')) = depositPlanInc T γ :=
      (depositPlanInc_timeProjPlan_transportPlan T hq' hsupp).trans htpω
    exact ⟨hq', transportPlan_mem_probDistSet hq',
      fun x t hp ↦ by_contra fun ht ↦ (lt_irrefl (0 : ℝ) <| hp.trans_eq <|
        margSrc_def (transportPlan q') (x, t) ▸ Finset.sum_eq_zero fun _ _ ↦
          transportPlan_eq_zero_of_forall hq' fun w' hws _ h ↦
            ht ((congrArg (fun p : V × Fin (T + 1) ↦ p.2.val) hws).symm.trans (hsupp w' h).1)),
      fun y s hp ↦ by_contra fun hs ↦ (lt_irrefl (0 : ℝ) <| hp.trans_eq <|
        margDst_def (transportPlan q') (y, s) ▸ Finset.sum_eq_zero fun _ _ ↦
          transportPlan_eq_zero_of_forall hq' fun w' _ hwd h ↦
            hs ((congrArg (fun p : V × Fin (T + 1) ↦ p.2.val) hwd) ▸ (hsupp w' h).2)),
      (depositPlanInc_injective T htp_eq).symm ▸ hγG⟩

private lemma tsum_subtype_of_supp {α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    {p : α → Prop} {f : α → M} (h0 : ∀ a, ¬p a → f a = 0) :
    (∑' a : {a // p a}, f a.1) = ∑' a : α, f a :=
  Subtype.coe_injective.tsum_eq fun a ha ↦ by
    by_contra hnot; exact ha (h0 a fun hp ↦ hnot ⟨⟨a, hp⟩, rfl⟩)

private lemma tsum_deposit_eq_tsum_time {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    {G : Digraph V} (T : ℕ) (F : Walk (depositDigraph G T) → M) (F' : Walk (timeDigraph G T) → M)
    (h0_dep : ∀ w : Walk (depositDigraph G T), ¬(w.dst.2 = Sum.inr () ∧ 1 ≤ w.length) → F w = 0)
    (h0_time : ∀ w' : Walk (timeDigraph G T), ¬(1 ≤ w'.dst.2.val) → F' w' = 0)
    (hmatch : ∀ (w' : Walk (timeDigraph G T)) (hw : 1 ≤ w'.dst.2.val),
      F (walkToDeposit T w' hw) = F' w') :
    (∑' w : Walk (depositDigraph G T), F w) = ∑' w' : Walk (timeDigraph G T), F' w' := by
  rw [← tsum_subtype_of_supp h0_dep, ← tsum_subtype_of_supp h0_time,
    ← (walkDepositEquiv G T).tsum_eq fun w : {w : Walk (depositDigraph G T) //
      w.dst.2 = Sum.inr () ∧ 1 ≤ w.length} ↦ F w.1]
  exact tsum_congr fun w' ↦ hmatch w'.1 w'.2

private lemma edgeFlow_profileToDeposit {G : Digraph V} (T : ℕ)
    {q' : Walk (timeDigraph G T) → ℝ} (hq' : q' ∈ ProbDistSet (Walk (timeDigraph G T)))
    (hsupp : ∀ w' : Walk (timeDigraph G T), 0 < q' w' → 1 ≤ w'.dst.2.val) :
    depositEdgeRestrict T (edgeFlow (profileToDeposit T q')) = edgeFlow q' := by
  ext e'; rw [depositEdgeRestrict_apply, edgeFlow_def, edgeFlow_def]
  exact tsum_deposit_eq_tsum_time T
    (fun w ↦ (w.edgeCount e'.toDeposit : ℝ) * profileToDeposit T q' w)
    (fun w' ↦ (w'.edgeCount e' : ℝ) * q' w')
    (fun w hn ↦ by rw [profileToDeposit_eq_zero_of_not T q' hn, mul_zero])
    (fun w' hn ↦ by
      rw [le_antisymm (not_lt.1 fun hp ↦ hn (hsupp w' hp)) (ProbDistSet.nonneg hq' w'), mul_zero])
    (fun w' hw ↦ by rw [walkToDeposit_edgeCount_toDeposit, profileToDeposit_walkToDeposit])

private lemma walkLengthENN_walkToDeposit {G : Digraph V} (T : ℕ)
    {ξ' : Edge (timeDigraph G T) → ℝ≥0∞} {ξ : Edge (depositDigraph G T) → ℝ≥0∞}
    (hξ_to : ∀ e', ξ e'.toDeposit = ξ' e') (hξ_dep : ∀ x t, ξ (depositEdge G T x t) = 0)
    (w' : Walk (timeDigraph G T)) (hw : 1 ≤ w'.dst.2.val) :
    walkLengthENN ξ (walkToDeposit T w' hw) = walkLengthENN ξ' w' := by
  rw [walkLengthENN_def, walkToDeposit_edgeList, List.map_append, List.map_map,
    List.sum_append, List.map_singleton, List.sum_singleton, hξ_dep, add_zero, walkLengthENN_def]
  congr 1; exact List.map_congr_left fun e' _ ↦ hξ_to e'

private lemma edistWeight_deposit_eq {G : Digraph V} (T : ℕ)
    {ξ' : Edge (timeDigraph G T) → ℝ≥0∞} {ξ : Edge (depositDigraph G T) → ℝ≥0∞}
    (hξ_to : ∀ e', ξ e'.toDeposit = ξ' e') (hξ_dep : ∀ x t, ξ (depositEdge G T x t) = 0)
    (x y : V) :
    edistWeight ξ (x, Sum.inl 0) (y, Sum.inr ()) =
      ⨅ t : {t : Fin (T + 1) // 1 ≤ t.val}, edistWeight ξ' (x, 0) (y, t.1) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun t ↦ ?_; rw [edistWeight_def]; refine le_iInf fun w' ↦ ?_
    have hlen := edistWeight_le_walkLengthENN ξ (x := (x, Sum.inl 0)) (y := (y, Sum.inr ()))
      (w := walkToDeposit T w'.1 (by rw [w'.2.2]; exact t.2)) (by simp [w'.2.1]) (by simp [w'.2.2])
    rwa [walkLengthENN_walkToDeposit T hξ_to hξ_dep] at hlen
  · rw [edistWeight_def]; refine le_iInf fun w ↦ ?_
    have hlen := walk_length_pos_of_inl_inr w.2.1 w.2.2
    have hdst : w.1.dst.2 = Sum.inr () := congrArg Prod.snd w.2.2
    have hsrc := (walkRestrict_src T w.1 hdst hlen).trans w.2.1
    let w' := walkRestrict T w.1 hdst hlen; have ht := one_le_walkRestrict_dst T w.1 hdst hlen
    refine (iInf_le (fun t : {t : Fin (T + 1) // 1 ≤ t.val} ↦ edistWeight ξ' (x, 0) (y, t.1))
      ⟨w'.dst.2, ht⟩).trans ((edistWeight_le_walkLengthENN ξ' (x := (x, 0)) (y := (y, w'.dst.2))
        (Prod.ext (congrArg (fun p ↦ p.1) hsrc) (Sum.inl.inj (congrArg (fun p ↦ p.2) hsrc)))
        (Prod.ext ((walkRestrict_dst_fst T w.1 hdst hlen).trans (congrArg Prod.fst w.2.2)) rfl)
      ).trans_eq ?_)
    rw [← walkLengthENN_walkToDeposit T hξ_to hξ_dep w' ht, walkToDeposit_walkRestrict]

private lemma sum_edistWeight_depositPlanInc [Fintype V] {G : Digraph V} (T : ℕ)
    (ξ : Edge (depositDigraph G T) → ℝ≥0∞) (γ : V × V → ℝ) :
    (∑ p : (V × (Fin (T + 1) ⊕ Unit)) × (V × (Fin (T + 1) ⊕ Unit)),
        edistWeight ξ p.1 p.2 * ENNReal.ofReal (depositPlanInc T γ p)) =
      ∑ p : V × V, edistWeight ξ (p.1, Sum.inl 0) (p.2, Sum.inr ()) * ENNReal.ofReal (γ p) :=
  (sum_depositPlanInc_eq T (fun p ↦ edistWeight ξ p.1 p.2 * ENNReal.ofReal (depositPlanInc T γ p))
    (fun _ _ _ _ ↦ by simp) (fun _ _ ↦ by simp) fun x t y ↦ by
      simp only [depositPlanInc_inl_inr]; split_ifs with ht <;> [subst ht; simp]; simp).trans
    (by simp)

private lemma sum_fin_ite_and {M : Type*} [AddCommMonoid M] (T : ℕ) (s₀ : Fin (T + 1))
    (F : Fin (T + 1) → Fin (T + 1) → M) :
    (∑ t : Fin (T + 1), ∑ s : Fin (T + 1), if t = 0 ∧ s = s₀ then F t s else 0) = F 0 s₀ := by
  rw [Finset.sum_eq_single (0 : Fin (T + 1)) (fun t _ ht ↦ Finset.sum_eq_zero fun s _ ↦
      ite_eq_right fun h ↦ ht h.1) (fun h ↦ absurd (Finset.mem_univ (0 : Fin (T + 1))) h),
    Finset.sum_eq_single s₀ (fun _ _ hs ↦ ite_eq_right fun h ↦ hs h.2)
      (fun h ↦ absurd (Finset.mem_univ s₀) h), ite_eq_left ⟨rfl, rfl⟩]

private lemma sInf_edistWeight_deposit_eq [Fintype V] {G : Digraph V} (T : ℕ) (hT : 1 ≤ T)
    (Γ : Set (V × V → ℝ)) {ξ' : Edge (timeDigraph G T) → ℝ≥0∞}
    {ξ : Edge (depositDigraph G T) → ℝ≥0∞}
    (hξ_to : ∀ e', ξ e'.toDeposit = ξ' e') (hξ_dep : ∀ x t, ξ (depositEdge G T x t) = 0) :
    sInf ((fun γ' ↦ ∑ p : (V × Fin (T + 1)) × (V × Fin (T + 1)),
        edistWeight ξ' p.1 p.2 * ENNReal.ofReal (γ' p)) '' extendedPlanSet T Γ) =
      sInf ((fun γ'' ↦ ∑ p : (V × (Fin (T + 1) ⊕ Unit)) × (V × (Fin (T + 1) ⊕ Unit)),
        edistWeight ξ p.1 p.2 * ENNReal.ofReal (γ'' p)) '' depositExtendedPlanSet T Γ) := by
  refine le_antisymm (le_sInf ?_) (le_sInf ?_)
  · rintro _ ⟨γ'', ⟨hγ''P, γ, hγG, rfl⟩, rfl⟩
    have hγP := depositPlanInc_mem_probDistSet_iff.1 hγ''P
    have ht_min (p : V × V) : ∃ t₀ : {t : Fin (T + 1) // 1 ≤ t.val},
        edistWeight ξ' (p.1, 0) (p.2, t₀.1) = edistWeight ξ (p.1, Sum.inl 0) (p.2, Sum.inr ()) := by
      obtain ⟨t₀, _, ht₀⟩ := (univ : Finset {t : Fin (T + 1) // 1 ≤ t.val}).exists_min_image
        (fun t ↦ edistWeight ξ' (p.1, 0) (p.2, t.1)) ⟨⟨⟨1, by omega⟩, by simp⟩, mem_univ _⟩
      rw [edistWeight_deposit_eq T hξ_to hξ_dep]
      exact ⟨t₀, le_antisymm (le_iInf fun t ↦ ht₀ t (mem_univ t)) (iInf_le _ t₀)⟩
    choose tOpt htOpt using ht_min
    let γ' : (V × Fin (T + 1)) × (V × Fin (T + 1)) → ℝ := fun q ↦
      if q.1.2 = 0 ∧ q.2.2 = (tOpt (q.1.1, q.2.1)).1 then γ (q.1.1, q.2.1) else 0
    have hγ'_sum (p : V × V) : (∑ t, ∑ s, γ' ((p.1, t), (p.2, s))) = γ p :=
      sum_fin_ite_and T (tOpt p).1 fun _ _ ↦ γ p
    have hγ'_P : γ' ∈ ProbDistSet ((V × Fin (T + 1)) × (V × Fin (T + 1))) :=
      mem_probDistSet_iff_sum.2 ⟨fun q ↦ by
          dsimp only [γ']; split_ifs <;> [exact ProbDistSet.nonneg hγP _; exact le_rfl], by
        rw [← (timePairEquiv V T).sum_comp, Fintype.sum_prod_type]
        exact (Finset.sum_congr rfl fun p _ ↦ (Fintype.sum_prod_type (f := fun ts :
          Fin (T + 1) × Fin (T + 1) ↦ γ' ((p.1, ts.1), (p.2, ts.2)))).trans (hγ'_sum p)).trans
          (mem_probDistSet_iff_sum.1 hγP).2⟩
    have hγ'_ext : γ' ∈ extendedPlanSet T Γ := by
      refine ⟨hγ'_P, fun x t hpos ↦ by_contra fun ht ↦ ?_, fun y s hpos ↦ by_contra fun hs ↦ ?_,
        (show timeProjPlan T γ' = γ from funext hγ'_sum) ▸ hγG⟩
      · linarith [show margSrc γ' (x, t) = 0 from margSrc_def γ' (x, t) ▸ sum_eq_zero fun _ _ ↦ by
          dsimp only [γ']; split_ifs with h <;> [exact absurd (congrArg Fin.val h.1) ht; rfl]]
      · linarith [show margDst γ' (y, s) = 0 from margDst_def γ' (y, s) ▸ sum_eq_zero fun q _ ↦ by
          dsimp only [γ']; split_ifs with h <;> [exact absurd (h.2 ▸ (tOpt (q.1, y)).2) hs; rfl]]
    have hinf : sInf ((fun γ' ↦ ∑ p : (V × Fin (T + 1)) × (V × Fin (T + 1)),
        edistWeight ξ' p.1 p.2 * ENNReal.ofReal (γ' p)) '' extendedPlanSet T Γ) ≤ _ :=
      sInf_le ⟨γ', hγ'_ext, rfl⟩
    refine hinf.trans_eq ?_; dsimp only
    rw [sum_edistWeight_depositPlanInc, ← (timePairEquiv V T).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Fintype.sum_prod_type]; simp only [timePairEquiv, Equiv.coe_fn_mk]
    have hterm (t s : Fin (T + 1)) : edistWeight ξ' (p.1, t) (p.2, s) *
        ENNReal.ofReal (γ' ((p.1, t), (p.2, s))) = if t = 0 ∧ s = (tOpt p).1 then
          edistWeight ξ' (p.1, 0) (p.2, (tOpt p).1) * ENNReal.ofReal (γ p) else 0 := by
      dsimp only [γ']; split_ifs with h
      · rcases h with ⟨rfl, rfl⟩; rfl
      · simp
    simp_rw [hterm, sum_fin_ite_and, htOpt p]
  · rintro _ ⟨γ', hγ', rfl⟩
    have hinf : sInf ((fun γ'' ↦ ∑ p : (V × (Fin (T + 1) ⊕ Unit)) × (V × (Fin (T + 1) ⊕ Unit)),
        edistWeight ξ p.1 p.2 * ENNReal.ofReal (γ'' p)) '' depositExtendedPlanSet T Γ) ≤ _ :=
      sInf_le ⟨depositPlanInc T (timeProjPlan T γ'),
        ⟨depositPlanInc_mem_probDistSet_iff.2 (timeProjPlan_mem_probDistSet hγ'.1),
          timeProjPlan T γ', hγ'.2.2.2, rfl⟩, rfl⟩
    refine hinf.trans ?_; dsimp only; rw [sum_edistWeight_depositPlanInc]
    conv_rhs => rw [← (timePairEquiv V T).sum_comp, Fintype.sum_prod_type]
    refine sum_le_sum fun p _ ↦ ?_
    simp only [timePairEquiv, Equiv.coe_fn_mk, timeProjPlan_apply]
    rw [ENNReal.ofReal_sum_of_nonneg fun t _ ↦ sum_nonneg fun s _ ↦ ProbDistSet.nonneg hγ'.1 _,
      mul_sum, Fintype.sum_prod_type]
    simp_rw [ENNReal.ofReal_sum_of_nonneg fun s _ ↦ ProbDistSet.nonneg hγ'.1 _, mul_sum]
    refine sum_le_sum fun t _ ↦ sum_le_sum fun s _ ↦ ?_
    by_cases hpos : 0 < γ' ((p.1, t), (p.2, s))
    · have ht0 : t = 0 := Fin.ext (hγ'.2.1 p.1 t (hpos.trans_le (single_le_sum
        (fun _ _ ↦ ProbDistSet.nonneg hγ'.1 _) (mem_univ (p.2, s)))))
      subst ht0; gcongr; rw [edistWeight_deposit_eq T hξ_to hξ_dep]
      exact iInf_le (fun s : {s : Fin (T + 1) // 1 ≤ s.val} ↦ edistWeight ξ' (p.1, 0) (p.2, s.1))
        ⟨s, hγ'.2.2.1 p.2 s (hpos.trans_le (single_le_sum
          (fun q _ ↦ ProbDistSet.nonneg hγ'.1 (q, (p.2, s))) (mem_univ (p.1, 0))))⟩
    · simp [le_antisymm (not_lt.1 hpos) (ProbDistSet.nonneg hγ'.1 _)]

/-- Equivalence of dynamic efficient Wardrop equilibria (`thm:ext2`, lines 1848–1850): for
`q' ∈ 𝒫(Path(G^T))`, `q' ∈ WE(G^T, Γ^T, g)` if and only if `Ω[q'] ∈ WE(G^{T,ω}, Γ^{T,ω}, g)`. -/
theorem mem_wardropEquilibria_timeExtended_iff [Fintype V] {G : Digraph V} (T : ℕ)
    (Γ : Set (V × V → ℝ)) (g : (Edge (timeDigraph G T) → ℝ) → (Edge (timeDigraph G T) → ℝ))
    {q' : Walk (timeDigraph G T) → ℝ} (hq' : q' ∈ ProbDistSet (Walk (timeDigraph G T))) :
    q' ∈ WardropEquilibria (timeDigraph G T) (extendedPlanSet T Γ) g ↔
      profileToDeposit T q' ∈
        WardropEquilibria (depositDigraph G T) (depositExtendedPlanSet T Γ)
          (depositCostExt T g) := by
  by_cases hfeas : q' ∈ FeasibleProfiles (timeDigraph G T) (extendedPlanSet T Γ)
  · have hωfeas := (mem_feasibleProfiles_extendedPlanSet_iff T Γ hq').1 hfeas
    have hsupp_dst := (profileToDeposit_mem_probDistSet_iff hq').1 hωfeas.1
    have hT_pos : 1 ≤ T := by
      by_contra hT; have hq0 : q' = 0 := by
        ext w'; refine le_antisymm (not_lt.1 fun hp ↦ ?_) (ProbDistSet.nonneg hq' w')
        have := hsupp_dst w' hp; have := w'.dst.2.isLt; omega
      linarith [ProbDistSet.tsum_eq_one hq', show (∑' w', q' w') = 0 by simp [hq0]]
    have hflow_eq := edgeFlow_profileToDeposit T hq' hsupp_dst
    rw [mem_wardropEquilibria_iff, mem_wardropEquilibria_iff, and_iff_right hfeas,
      and_iff_right hωfeas, isWardropEquilibrium_iff, isWardropEquilibrium_iff,
      and_iff_right hq', and_iff_right (hasFiniteFlow_timeDigraph q'),
      and_iff_right hωfeas.1, and_iff_right (hasFiniteFlow_depositDigraph _),
      isGeodesic_and_isEfficientProfile_iff (toENNReal_ne_top _) (extendedPlanSet T Γ) hfeas,
      isGeodesic_and_isEfficientProfile_iff (toENNReal_ne_top _)
        (depositExtendedPlanSet T Γ) hωfeas]
    set ξ' := toENNReal (g (edgeFlow q'))
    set ξ := toENNReal (depositCostExt T g (edgeFlow (profileToDeposit T q')))
    have hξ_to (e') : ξ e'.toDeposit = ξ' e' := by simp [ξ, ξ', hflow_eq]
    have hξ_dep (x t) : ξ (depositEdge G T x t) = 0 := by simp [ξ]
    have hL := tsum_deposit_eq_tsum_time T
      (fun w ↦ walkLengthENN ξ w * ENNReal.ofReal (profileToDeposit T q' w))
      (fun w' ↦ walkLengthENN ξ' w' * ENNReal.ofReal (q' w'))
      (fun w hn ↦ by rw [profileToDeposit_eq_zero_of_not T q' hn, ENNReal.ofReal_zero, mul_zero])
      (fun w' hn ↦ by rw [le_antisymm (not_lt.1 fun hp ↦ hn (hsupp_dst w' hp))
        (ProbDistSet.nonneg hq' w'), ENNReal.ofReal_zero, mul_zero])
      (fun w' hw ↦ by
        rw [walkLengthENN_walkToDeposit T hξ_to hξ_dep, profileToDeposit_walkToDeposit])
    rw [← hL, sInf_edistWeight_deposit_eq T hT_pos Γ hξ_to hξ_dep]
  · exact ⟨fun h ↦ absurd h.1 hfeas,
      fun h ↦ absurd ((mem_feasibleProfiles_extendedPlanSet_iff T Γ hq').2 h.1) hfeas⟩
end WalkAndProfileLifts

end Papers.arxiv_2503_21039
