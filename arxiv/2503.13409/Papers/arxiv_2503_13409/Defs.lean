module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, Guillaume Lagarde, "A
   $(1+ε)$-Approximation for Ultrametric Embedding in Subquadratic Time", arXiv:2503.13409,
   https://arxiv.org/abs/2503.13409. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Topology.MetricSpace.Ultra.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod

/-!
# Core Definitions for Subquadratic $(1+\varepsilon)$-Ultrametric Embedding

This module formalizes the foundational definitions from Sections 2 and 3 of Bathie and Lagarde,
*"A $(1+\varepsilon)$-Approximation for Ultrametric Embedding in Subquadratic Time"*
(`arXiv:2503.13409`):

* Soft-O asymptotic notation `IsOtilde` ($\tilde{O}(\cdot)$, §2).
* Ultrametrics on a carrier `UltrametricOn` (bridged to Mathlib's `IsUltrametricDist`),
  rooted weighted dendrogram representations `Dendrogram`, distortion ratio `distortionRatio`,
  optimal distortion `optDistortion`, and $c$-approximations of the best ultrametric fit
  `IsBufApprox` ($\mathrm{BUF}_\infty$, §2).
* $\gamma$-Kruskal trees `IsGammaKruskalTree` (`def:gammakt`, §3), ordered-edge cut weights
  `cutWeight` (`def:cw`, §3, together with literal and untie-broken variants used in
  formalization-note counterexamples), $\alpha$-approximate cut weights `IsApproxCutWeight`,
  and metric spread `metricSpread` (§3–§4).

## Main definitions

* `Papers.arxiv_2503_13409.IsOtilde`
* `Papers.arxiv_2503_13409.UltrametricOn`
* `Papers.arxiv_2503_13409.Dendrogram`
* `Papers.arxiv_2503_13409.distortionRatio`, `optDistortion`, `IsBufApprox`
* `Papers.arxiv_2503_13409.IsGammaKruskalTree`
* `Papers.arxiv_2503_13409.OrderedTreeEdges`, `leftComponent`, `rightComponent`, `cutWeight`
* `Papers.arxiv_2503_13409.IsApproxCutWeight`, `metricSpread`

## Main results

* `Papers.arxiv_2503_13409.UltrametricOn.dist_le_walkMaxWeight`
* `Papers.arxiv_2503_13409.isBufApprox_iff_distortionRatio_le`
* `Papers.arxiv_2503_13409.OrderedTreeEdges.prefixGraph_eq_deleteEdges_of_injOn`
-/

public section

namespace Papers.arxiv_2503_13409

open SimpleGraph

/-! ### Soft-O Asymptotic Notation (§2) -/

/-- Soft-O notation `f ∈ Õ(g)` (`main.tex` Section 2): there exist `c > 0`, `k : ℕ`, and `N : ℕ`
such that `|f n| ≤ c * g n * (Real.log n) ^ k` for all `n ≥ N`. -/
def IsOtilde (f g : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ k N : ℕ, ∀ n : ℕ, N ≤ n → |f n| ≤ c * g n * (Real.log n) ^ k

/-- Characterization of `IsOtilde`. -/
theorem isOtilde_iff {f g : ℕ → ℝ} :
    IsOtilde f g ↔
      ∃ c : ℝ, 0 < c ∧ ∃ k N : ℕ, ∀ n : ℕ, N ≤ n → |f n| ≤ c * g n * (Real.log n) ^ k :=
  Iff.rfl

/-- Reflexivity of `IsOtilde` for eventually nonnegative functions. -/
theorem IsOtilde.refl {g : ℕ → ℝ} (hg : ∃ N, ∀ n ≥ N, 0 ≤ g n) : IsOtilde g g := by
  obtain ⟨N, hN⟩ := hg
  refine ⟨1, one_pos, 0, N, fun n hn ↦ ?_⟩
  rw [abs_of_nonneg (hN n hn), pow_zero, one_mul, mul_one]

/-- Comparison principle for `IsOtilde`. -/
theorem IsOtilde.of_le {f h g : ℕ → ℝ} (hfh : ∃ N, ∀ n ≥ N, |f n| ≤ |h n|)
    (hhg : IsOtilde h g) : IsOtilde f g := by
  obtain ⟨N₁, hN₁⟩ := hfh
  obtain ⟨c, hc, k, N₂, hN₂⟩ := hhg
  exact ⟨c, hc, k, max N₁ N₂, fun n hn ↦
    (hN₁ n (le_of_max_le_left hn)).trans (hN₂ n (le_of_max_le_right hn))⟩

/-- Pointwise upper bound on `|f|` by a constant times `g * (log n)^k`. -/
theorem IsOtilde.of_bound {f g : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (k N : ℕ)
    (h : ∀ n ≥ N, |f n| ≤ c * g n * (Real.log n) ^ k) : IsOtilde f g :=
  ⟨c, hc, k, N, h⟩

/-- Scaling by a constant preserves `IsOtilde`. -/
theorem IsOtilde.const_mul {f g : ℕ → ℝ} (a : ℝ) (h : IsOtilde f g) :
    IsOtilde (fun n ↦ a * f n) g := by
  obtain ⟨c, hc, k, N, hN⟩ := h
  refine ⟨(|a| + 1) * c, by positivity, k, max N 3, fun n hn ↦ ?_⟩
  have hfn := hN n (le_of_max_le_left hn)
  rw [abs_mul]
  calc
    |a| * |f n| ≤ (|a| + 1) * |f n| := by nlinarith [abs_nonneg (f n)]
    _ ≤ (|a| + 1) * (c * g n * (Real.log n) ^ k) :=
        mul_le_mul_of_nonneg_left hfn (by positivity)
    _ = (|a| + 1) * c * g n * (Real.log n) ^ k := by ring

/-- Absorbing a polylogarithmic factor into `IsOtilde`. -/
theorem IsOtilde.mul_log_pow {g : ℕ → ℝ} (m : ℕ) (hg : ∃ N, ∀ n ≥ N, 0 ≤ g n) :
    IsOtilde (fun n ↦ g n * (Real.log n) ^ m) g := by
  obtain ⟨N, hN⟩ := hg
  refine ⟨1, one_pos, m, max N 3, fun n hn ↦ ?_⟩
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by
    have : 3 ≤ n := le_of_max_le_right hn
    exact_mod_cast (by omega : 1 ≤ n))
  rw [abs_of_nonneg (mul_nonneg (hN n (le_of_max_le_left hn)) (pow_nonneg hlog m)), one_mul]

/-- Addition closure for `IsOtilde` against the same upper bound. -/
theorem IsOtilde.add {f₁ f₂ g : ℕ → ℝ} (h₁ : IsOtilde f₁ g) (h₂ : IsOtilde f₂ g) :
    IsOtilde (fun n ↦ f₁ n + f₂ n) g := by
  obtain ⟨c₁, hc₁, k₁, N₁, hN₁⟩ := h₁
  obtain ⟨c₂, hc₂, k₂, N₂, hN₂⟩ := h₂
  refine ⟨c₁ + c₂, add_pos hc₁ hc₂, max k₁ k₂, max (max N₁ N₂) 3, fun n hn ↦ ?_⟩
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast (le_of_max_le_right hn)
  have hlog1 : 1 ≤ Real.log n := by
    have he : Real.exp 1 ≤ n := Real.exp_one_lt_d9.le.trans (by linarith)
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log n := Real.log_le_log (Real.exp_pos 1) he
  have h1 := hN₁ n (le_trans (le_max_left _ _) (le_of_max_le_left hn))
  have h2 := hN₂ n (le_trans (le_max_right _ _) (le_of_max_le_left hn))
  have hg : 0 ≤ g n := by
    have hlogpos : 0 < (Real.log n) ^ k₁ := pow_pos (by linarith) k₁
    have h0 : 0 ≤ c₁ * g n * (Real.log n) ^ k₁ := (abs_nonneg _).trans h1
    have h0' : 0 ≤ (c₁ * (Real.log n) ^ k₁) * g n := by linarith
    exact nonneg_of_mul_nonneg_right h0' (mul_pos hc₁ hlogpos)
  have hp1 : (Real.log n) ^ k₁ ≤ (Real.log n) ^ max k₁ k₂ :=
    pow_le_pow_right₀ hlog1 (le_max_left _ _)
  have hp2 : (Real.log n) ^ k₂ ≤ (Real.log n) ^ max k₁ k₂ :=
    pow_le_pow_right₀ hlog1 (le_max_right _ _)
  calc
    |f₁ n + f₂ n| ≤ |f₁ n| + |f₂ n| := abs_add_le _ _
    _ ≤ c₁ * g n * (Real.log n) ^ k₁ + c₂ * g n * (Real.log n) ^ k₂ := add_le_add h1 h2
    _ ≤ c₁ * g n * (Real.log n) ^ max k₁ k₂ + c₂ * g n * (Real.log n) ^ max k₁ k₂ := by
        have hmul1 : c₁ * g n * (Real.log n) ^ k₁ ≤ c₁ * g n * (Real.log n) ^ max k₁ k₂ :=
          mul_le_mul_of_nonneg_left hp1 (mul_nonneg hc₁.le hg)
        have hmul2 : c₂ * g n * (Real.log n) ^ k₂ ≤ c₂ * g n * (Real.log n) ^ max k₁ k₂ :=
          mul_le_mul_of_nonneg_left hp2 (mul_nonneg hc₂.le hg)
        exact add_le_add hmul1 hmul2
    _ = (c₁ + c₂) * g n * (Real.log n) ^ max k₁ k₂ := by ring

/-- Addition closure for `IsOtilde` combining two nonnegative upper bounds. -/
theorem IsOtilde.add_bound {f₁ f₂ g₁ g₂ : ℕ → ℝ}
    (hg₁ : ∃ N, ∀ n ≥ N, 0 ≤ g₁ n) (hg₂ : ∃ N, ∀ n ≥ N, 0 ≤ g₂ n)
    (h₁ : IsOtilde f₁ g₁) (h₂ : IsOtilde f₂ g₂) :
    IsOtilde (fun n ↦ f₁ n + f₂ n) (fun n ↦ g₁ n + g₂ n) := by
  obtain ⟨N₁, hN₁⟩ := hg₁
  obtain ⟨N₂, hN₂⟩ := hg₂
  have lift₁ : IsOtilde f₁ (fun n ↦ g₁ n + g₂ n) := by
    obtain ⟨c, hc, k, N, hN⟩ := h₁
    refine ⟨c, hc, k, max (max N N₂) 3, fun n hn ↦ ?_⟩
    have hlog : 0 ≤ (Real.log n) ^ k := pow_nonneg (Real.log_nonneg (by
      have : 3 ≤ n := le_of_max_le_right hn
      exact_mod_cast (by omega : 1 ≤ n))) k
    have hg2n : 0 ≤ g₂ n := hN₂ n (le_trans (le_max_right _ _) (le_of_max_le_left hn))
    have hf1 := hN n (le_trans (le_max_left _ _) (le_of_max_le_left hn))
    calc
      |f₁ n| ≤ c * g₁ n * (Real.log n) ^ k := hf1
      _ ≤ c * (g₁ n + g₂ n) * (Real.log n) ^ k := by
          have : c * g₁ n ≤ c * (g₁ n + g₂ n) := by nlinarith
          exact mul_le_mul_of_nonneg_right this hlog
  have lift₂ : IsOtilde f₂ (fun n ↦ g₁ n + g₂ n) := by
    obtain ⟨c, hc, k, N, hN⟩ := h₂
    refine ⟨c, hc, k, max (max N N₁) 3, fun n hn ↦ ?_⟩
    have hlog : 0 ≤ (Real.log n) ^ k := pow_nonneg (Real.log_nonneg (by
      have : 3 ≤ n := le_of_max_le_right hn
      exact_mod_cast (by omega : 1 ≤ n))) k
    have hg1n : 0 ≤ g₁ n := hN₁ n (le_trans (le_max_right _ _) (le_of_max_le_left hn))
    have hf2 := hN n (le_trans (le_max_left _ _) (le_of_max_le_left hn))
    calc
      |f₂ n| ≤ c * g₂ n * (Real.log n) ^ k := hf2
      _ ≤ c * (g₁ n + g₂ n) * (Real.log n) ^ k := by
          have : c * g₂ n ≤ c * (g₁ n + g₂ n) := by nlinarith
          exact mul_le_mul_of_nonneg_right this hlog
  exact lift₁.add lift₂

/-- Multiplication closure for `IsOtilde`. -/
theorem IsOtilde.mul {f₁ f₂ g₁ g₂ : ℕ → ℝ} (h₁ : IsOtilde f₁ g₁) (h₂ : IsOtilde f₂ g₂) :
    IsOtilde (fun n ↦ f₁ n * f₂ n) (fun n ↦ g₁ n * g₂ n) := by
  obtain ⟨c₁, hc₁, k₁, N₁, hN₁⟩ := h₁
  obtain ⟨c₂, hc₂, k₂, N₂, hN₂⟩ := h₂
  refine ⟨c₁ * c₂, mul_pos hc₁ hc₂, k₁ + k₂, max N₁ N₂, fun n hn ↦ ?_⟩
  rw [abs_mul]
  calc
    |f₁ n| * |f₂ n| ≤ (c₁ * g₁ n * (Real.log n) ^ k₁) * (c₂ * g₂ n * (Real.log n) ^ k₂) :=
      mul_le_mul (hN₁ n (le_of_max_le_left hn)) (hN₂ n (le_of_max_le_right hn))
        (abs_nonneg _) ((abs_nonneg _).trans (hN₁ n (le_of_max_le_left hn)))
    _ = c₁ * c₂ * (g₁ n * g₂ n) * (Real.log n) ^ (k₁ + k₂) := by rw [pow_add]; ring

/-- Transitivity of `IsOtilde`. -/
theorem IsOtilde.trans {f g h : ℕ → ℝ} (hfg : IsOtilde f g) (hgh : IsOtilde g h) :
    IsOtilde f h := by
  obtain ⟨c₁, hc₁, k₁, N₁, hN₁⟩ := hfg
  obtain ⟨c₂, hc₂, k₂, N₂, hN₂⟩ := hgh
  refine ⟨c₁ * c₂, mul_pos hc₁ hc₂, k₁ + k₂, max (max N₁ N₂) 3, fun n hn ↦ ?_⟩
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by
    have : 3 ≤ n := le_of_max_le_right hn
    exact_mod_cast (by omega : 1 ≤ n))
  have h1 := hN₁ n (le_trans (le_max_left _ _) (le_of_max_le_left hn))
  have h2 := hN₂ n (le_trans (le_max_right _ _) (le_of_max_le_left hn))
  have hg_le : g n ≤ c₂ * h n * (Real.log n) ^ k₂ := (le_abs_self (g n)).trans h2
  calc
    |f n| ≤ c₁ * g n * (Real.log n) ^ k₁ := h1
    _ ≤ c₁ * (c₂ * h n * (Real.log n) ^ k₂) * (Real.log n) ^ k₁ := by
        have : c₁ * g n ≤ c₁ * (c₂ * h n * (Real.log n) ^ k₂) :=
          mul_le_mul_of_nonneg_left hg_le hc₁.le
        exact mul_le_mul_of_nonneg_right this (pow_nonneg hlog k₁)
    _ = c₁ * c₂ * h n * (Real.log n) ^ (k₁ + k₂) := by rw [pow_add]; ring

/-! ### Ultrametrics, Dendrograms, Distortion, and Best Ultrametric Fit (§2) -/

/-- An ultrametric distance function on a carrier `X` (`main.tex` Section 2). Bundling `dist`
avoids typeclass diamonds with the ambient Euclidean metric on `X`, while
`UltrametricOn.toIsUltrametricDist` bridges directly to Mathlib's `IsUltrametricDist`. -/
@[ext]
structure UltrametricOn (X : Type*) where
  /-- Distance between two points. -/
  dist : X → X → ℝ
  /-- Distance from a point to itself is zero. -/
  dist_self : ∀ x, dist x x = 0
  /-- Distance is symmetric. -/
  dist_comm : ∀ x y, dist x y = dist y x
  /-- Strong triangle (ultrametric) inequality. -/
  dist_triangle_max : ∀ x y z, dist x z ≤ max (dist x y) (dist y z)
  /-- Zero distance implies equality of points. -/
  eq_of_dist_eq_zero : ∀ {x y}, dist x y = 0 → x = y

namespace UltrametricOn

variable {X : Type*}

/-- Every ultrametric distance is nonnegative. -/
theorem dist_nonneg (Δ : UltrametricOn X) (x y : X) : 0 ≤ Δ.dist x y := by
  have h := Δ.dist_triangle_max x y x
  rw [Δ.dist_self, Δ.dist_comm y x, max_self] at h
  exact h

/-- Distinct points have strictly positive ultrametric distance. -/
theorem dist_pos (Δ : UltrametricOn X) {x y : X} (hxy : x ≠ y) : 0 < Δ.dist x y :=
  lt_of_le_of_ne (Δ.dist_nonneg x y) fun h ↦ hxy (Δ.eq_of_dist_eq_zero h.symm)

/-- Standard triangle inequality derived from the ultrametric inequality. -/
theorem dist_triangle (Δ : UltrametricOn X) (x y z : X) :
    Δ.dist x z ≤ Δ.dist x y + Δ.dist y z :=
  (Δ.dist_triangle_max x y z).trans (max_le
    (le_add_of_nonneg_right (Δ.dist_nonneg y z))
    (le_add_of_nonneg_left (Δ.dist_nonneg x y)))

/-- Type synonym carrying the `MetricSpace` and `IsUltrametricDist` instances induced by `Δ`. -/
@[expose] def Carrier (_Δ : UltrametricOn X) : Type _ := X

/-- `MetricSpace` instance induced by an `UltrametricOn X`. -/
@[expose, instance_reducible] noncomputable def toMetricSpace (Δ : UltrametricOn X) :
    MetricSpace (Carrier Δ) where
  dist := Δ.dist
  dist_self := Δ.dist_self
  dist_comm := Δ.dist_comm
  dist_triangle := Δ.dist_triangle
  eq_of_dist_eq_zero := Δ.eq_of_dist_eq_zero

/-- Bridge from `UltrametricOn` to Mathlib's `IsUltrametricDist`. -/
theorem toIsUltrametricDist (Δ : UltrametricOn X) :
    let _ : MetricSpace (Carrier Δ) := Δ.toMetricSpace
    IsUltrametricDist (Carrier Δ) := by
  let _ : MetricSpace (Carrier Δ) := Δ.toMetricSpace
  exact ⟨fun x y z ↦ Δ.dist_triangle_max x y z⟩

end UltrametricOn

/-- Maximum weight of an edge along a walk in a simple graph (returning `0` on the empty walk). -/
@[expose] def walkMaxWeight {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ℝ) :
    ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => max (w s(u, v)) (walkMaxWeight w p)

/-- Maximum edge weight on the empty walk is `0`. -/
theorem walkMaxWeight_nil {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ℝ) (u : V) :
    walkMaxWeight w (SimpleGraph.Walk.nil : G.Walk u u) = 0 := by rfl

/-- Maximum edge weight on a `cons` walk. -/
theorem walkMaxWeight_cons {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ℝ)
    {u v z : V} (h : G.Adj u v) (p : G.Walk v z) :
    walkMaxWeight w (SimpleGraph.Walk.cons h p) = max (w s(u, v)) (walkMaxWeight w p) := by rfl

/-- The edge weight of any edge in a walk is at most `walkMaxWeight`. -/
theorem le_walkMaxWeight_of_mem_edges {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {u v : V} {p : G.Walk u v} {e : Sym2 V} (he : e ∈ p.edges) :
    w e ≤ walkMaxWeight w p := by
  induction p with
  | nil => simp at he
  | cons h p ih =>
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact le_max_left _ _
    · exact (ih he).trans (le_max_right _ _)

/-- `walkMaxWeight` is bounded by `B` whenever `0 ≤ B` and every edge on the walk has weight
`≤ B`. -/
theorem walkMaxWeight_le_of_forall {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {u v : V} {p : G.Walk u v} {B : ℝ} (hB : 0 ≤ B) (hp : ∀ e ∈ p.edges, w e ≤ B) :
    walkMaxWeight w p ≤ B := by
  induction p with
  | nil => exact hB
  | cons h p ih =>
    simp only [walkMaxWeight]
    exact max_le (hp _ (by simp)) (ih fun e he ↦ hp e (by simp [he]))

/-- On any nonempty walk, `walkMaxWeight` is attained by some edge of the walk (assuming
nonnegative weights). -/
theorem exists_mem_edges_walkMaxWeight_eq {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {u v : V} (p : G.Walk u v) (hne : ¬ p.Nil) (hw : ∀ e ∈ p.edges, 0 ≤ w e) :
    ∃ e ∈ p.edges, walkMaxWeight w p = w e := by
  induction p with
  | nil => exact absurd Walk.Nil.nil hne
  | @cons a b c h p ih =>
    cases p with
    | nil =>
      refine ⟨s(a, b), by simp, ?_⟩
      simp only [walkMaxWeight]
      exact max_eq_left (hw s(a, b) (by simp))
    | cons h' p' =>
      obtain ⟨e, he, hmax⟩ := ih (by simp) fun e he ↦
        hw e (List.mem_cons_of_mem _ he)
      rw [walkMaxWeight, hmax]
      rcases le_total (w s(a, b)) (w e) with hle | hle
      · exact ⟨e, List.mem_cons_of_mem _ he, max_eq_right hle⟩
      · exact ⟨s(a, b), List.mem_cons_self, max_eq_left hle⟩

/-- `walkMaxWeight` is invariant under reversing a walk. -/
theorem walkMaxWeight_reverse {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ℝ)
    {u v : V} (p : G.Walk u v) (hw : ∀ e ∈ p.edges, 0 ≤ w e) :
    walkMaxWeight w p.reverse = walkMaxWeight w p := by
  by_cases hnil : p.Nil
  · cases hnil; rfl
  · have hne_rev : ¬ p.reverse.Nil := fun h ↦ by
      have h1 : p.reverse.length = 0 := Walk.length_eq_zero_iff.mpr h
      rw [Walk.length_reverse] at h1
      exact hnil (Walk.length_eq_zero_iff.mp h1)
    have hmem_rev : ∀ e, e ∈ p.reverse.edges ↔ e ∈ p.edges := fun e ↦ by
      rw [Walk.edges_reverse, List.mem_reverse]
    obtain ⟨e₁, he₁, h1⟩ := exists_mem_edges_walkMaxWeight_eq p hnil hw
    obtain ⟨e₂, he₂, h2⟩ := exists_mem_edges_walkMaxWeight_eq p.reverse hne_rev
      fun e he ↦ hw e ((hmem_rev e).mp he)
    have hle1 : walkMaxWeight w p ≤ walkMaxWeight w p.reverse := by
      rw [h1]
      exact le_walkMaxWeight_of_mem_edges ((hmem_rev e₁).mpr he₁)
    have hle2 : walkMaxWeight w p.reverse ≤ walkMaxWeight w p := by
      rw [h2]
      exact le_walkMaxWeight_of_mem_edges ((hmem_rev e₂).mp he₂)
    exact le_antisymm hle2 hle1

/-- `walkMaxWeight` of a concatenation is the maximum of the two parts. -/
theorem walkMaxWeight_append {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ℝ)
    {u v x : V} (p : G.Walk u v) (q : G.Walk v x) (hw : ∀ e ∈ (p.append q).edges, 0 ≤ w e) :
    walkMaxWeight w (p.append q) = max (walkMaxWeight w p) (walkMaxWeight w q) := by
  induction p with
  | nil =>
    simp only [Walk.nil_append, walkMaxWeight]
    have hq : 0 ≤ walkMaxWeight w q := by
      cases q with
      | nil => exact le_rfl
      | cons _ _ => exact (hw _ (by simp)).trans (le_max_left _ _)
    exact (max_eq_right hq).symm
  | cons h p ih =>
    simp only [Walk.cons_append, walkMaxWeight]
    rw [ih q (fun e he ↦ hw e (by rw [Walk.cons_append, Walk.edges_cons]; exact .tail _ he)),
      max_assoc]

/-- `walkMaxWeight` is invariant under walk transfer into a supergraph. -/
theorem walkMaxWeight_mapLe {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G)
    (w : Sym2 V → ℝ) {u v : V} (p : H.Walk u v) :
    walkMaxWeight w (p.mapLe hle) = walkMaxWeight w p := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [walkMaxWeight, ih]

/-- Iterated ultrametric inequality along any walk in a graph. -/
theorem UltrametricOn.dist_le_walkMaxWeight {X : Type*} {G : SimpleGraph X}
    (Δ : UltrametricOn X) {u v : X} (p : G.Walk u v) :
    Δ.dist u v ≤ walkMaxWeight (Sym2.lift ⟨Δ.dist, Δ.dist_comm⟩) p := by
  induction p with
  | nil => simp [Δ.dist_self, walkMaxWeight]
  | @cons a b c h p ih =>
    simp only [walkMaxWeight, Sym2.lift_mk]
    exact (Δ.dist_triangle_max a b c).trans (max_le_max_left _ ih)

/-- A binary dendrogram (weighted rooted tree) with leaves labeled in `X` (`main.tex` §2). -/
inductive Dendrogram (X : Type*) where
  /-- A leaf carrying a point `x : X` (weight `0`). -/
  | leaf (x : X) : Dendrogram X
  /-- An internal node of weight `w` with left and right subtrees. -/
  | node (w : ℝ) (left right : Dendrogram X) : Dendrogram X

namespace Dendrogram

variable {X : Type*}

/-- Weight of the root of a dendrogram (`0` at a leaf). -/
@[expose] def rootWeight : Dendrogram X → ℝ
  | leaf _ => 0
  | node w _ _ => w

/-- The set of points occurring as leaves in a dendrogram. -/
@[expose] def leaves [DecidableEq X] : Dendrogram X → Finset X
  | leaf x => {x}
  | node _ l r => l.leaves ∪ r.leaves

/-- Leaf set of a single-leaf dendrogram. -/
theorem leaves_leaf [DecidableEq X] (x : X) : (leaf x).leaves = {x} := by rfl

/-- Leaf set of an internal dendrogram node. -/
theorem leaves_node [DecidableEq X] (w : ℝ) (l r : Dendrogram X) :
    (node w l r).leaves = l.leaves ∪ r.leaves := by rfl

/-- A dendrogram is valid if weights are strictly positive at internal nodes, nonincreasing along
root-to-leaf paths, and sibling subtrees have disjoint leaf sets. -/
def IsValid [DecidableEq X] : Dendrogram X → Prop
  | leaf _ => True
  | node w l r =>
    0 < w ∧ l.rootWeight ≤ w ∧ r.rootWeight ≤ w ∧
      Disjoint l.leaves r.leaves ∧ l.IsValid ∧ r.IsValid

/-- Every single-leaf dendrogram is valid. -/
theorem isValid_leaf [DecidableEq X] (x : X) : (leaf x).IsValid := trivial

/-- Constructor lemma for `Dendrogram.IsValid` at an internal node. -/
theorem isValid_node [DecidableEq X] {w : ℝ} {l r : Dendrogram X} (hw : 0 < w)
    (hlw : l.rootWeight ≤ w) (hrw : r.rootWeight ≤ w) (hdisj : Disjoint l.leaves r.leaves)
    (hl : l.IsValid) (hr : r.IsValid) : (node w l r).IsValid :=
  ⟨hw, hlw, hrw, hdisj, hl, hr⟩

/-- Weight of the least common ancestor of `u` and `v` in a dendrogram (`0` when `u = v`). -/
@[expose] def lcaWeight [DecidableEq X] : Dendrogram X → X → X → ℝ
  | leaf _, _, _ => 0
  | node w l r, u, v =>
    if u ∈ l.leaves ∧ v ∈ l.leaves then l.lcaWeight u v
    else if u ∈ r.leaves ∧ v ∈ r.leaves then r.lcaWeight u v
    else if (u ∈ l.leaves ∧ v ∈ r.leaves) ∨ (u ∈ r.leaves ∧ v ∈ l.leaves) then w
    else 0

/-- LCA weight at a leaf dendrogram is `0`. -/
theorem lcaWeight_leaf [DecidableEq X] (x u v : X) : (leaf x).lcaWeight u v = 0 := by rfl

/-- LCA weight at an internal dendrogram node. -/
theorem lcaWeight_node [DecidableEq X] (w : ℝ) (l r : Dendrogram X) (u v : X) :
    (node w l r).lcaWeight u v =
      if u ∈ l.leaves ∧ v ∈ l.leaves then l.lcaWeight u v
      else if u ∈ r.leaves ∧ v ∈ r.leaves then r.lcaWeight u v
      else if (u ∈ l.leaves ∧ v ∈ r.leaves) ∨ (u ∈ r.leaves ∧ v ∈ l.leaves) then w
      else 0 := by rfl

/-- Every valid dendrogram has nonnegative root weight. -/
theorem IsValid.rootWeight_nonneg [DecidableEq X] {T : Dendrogram X} (hT : T.IsValid) :
    0 ≤ T.rootWeight := by
  cases T with
  | leaf _ => exact le_rfl
  | node w _ _ => exact hT.1.le

/-- `lcaWeight T u v` is always bounded above by `T.rootWeight` for valid dendrograms. -/
theorem IsValid.lcaWeight_le_rootWeight [DecidableEq X] {T : Dendrogram X} (hT : T.IsValid)
    (u v : X) : T.lcaWeight u v ≤ T.rootWeight := by
  induction T with
  | leaf x => simp [lcaWeight, rootWeight]
  | node w l r ihl ihr =>
    obtain ⟨hw, hlw, hrw, _, hl, hr⟩ := hT
    simp only [lcaWeight, rootWeight]
    split_ifs
    · exact (ihl hl).trans hlw
    · exact (ihr hr).trans hrw
    · exact le_rfl
    · exact hw.le

/-- `lcaWeight T u u = 0` on a valid dendrogram. -/
theorem IsValid.lcaWeight_self [DecidableEq X] {T : Dendrogram X} (hT : T.IsValid) (u : X) :
    T.lcaWeight u u = 0 := by
  induction T with
  | leaf _ => rfl
  | node w l r ihl ihr =>
    obtain ⟨_, _, _, hdisj, hl, hr⟩ := hT
    simp only [lcaWeight, and_self]
    split_ifs with h1 h2 h3
    · exact ihl hl
    · exact ihr hr
    · exfalso
      rcases h3 with ⟨hu1, hu2⟩ | ⟨hu2, hu1⟩
      · exact Finset.disjoint_left.mp hdisj hu1 hu2
      · exact Finset.disjoint_left.mp hdisj hu1 hu2
    · rfl

/-- `lcaWeight` is symmetric. -/
theorem lcaWeight_comm [DecidableEq X] (T : Dendrogram X) (u v : X) :
    T.lcaWeight u v = T.lcaWeight v u := by
  induction T with
  | leaf _ => rfl
  | node w l r ihl ihr =>
    simp only [lcaWeight]
    by_cases hul : u ∈ l.leaves <;> by_cases hvl : v ∈ l.leaves <;>
      by_cases hur : u ∈ r.leaves <;> by_cases hvr : v ∈ r.leaves <;>
      simp [hul, hvl, hur, hvr, ihl, ihr]

/-- `lcaWeight` satisfies the ultrametric inequality on leaves of a valid dendrogram. -/
theorem IsValid.lcaWeight_triangle_max [DecidableEq X] {T : Dendrogram X} (hT : T.IsValid)
    {u v x : X} (hu : u ∈ T.leaves) (hv : v ∈ T.leaves) (hx : x ∈ T.leaves) :
    T.lcaWeight u x ≤ max (T.lcaWeight u v) (T.lcaWeight v x) := by
  induction T with
  | leaf a => simp [lcaWeight]
  | node w l r ihl ihr =>
    obtain ⟨_, hlw, hrw, hdisj, hl, hr⟩ := hT
    simp only [leaves, Finset.mem_union] at hu hv hx
    have hnot : ∀ z, z ∈ l.leaves → z ∉ r.leaves := fun z hz ↦ Finset.disjoint_left.mp hdisj hz
    have hnot' : ∀ z, z ∈ r.leaves → z ∉ l.leaves := fun z hz ↦ Finset.disjoint_right.mp hdisj hz
    rcases hu with hul | hur <;> rcases hv with hvl | hvr <;> rcases hx with hxl | hxr
    · simp only [lcaWeight, hul, hvl, hxl, and_self, ↓reduceIte]
      exact ihl hl hul hvl hxl
    · simp only [lcaWeight, hul, hvl, hxr, hnot u hul, hnot v hvl, hnot' x hxr,
        and_true, and_false, or_false, ↓reduceIte]
      exact le_max_right _ _
    · simp only [lcaWeight, hul, hvr, hxl, hnot u hul, hnot x hxl, hnot' v hvr,
        and_true, and_false, or_false, ↓reduceIte]
      exact ((hl.lcaWeight_le_rootWeight u x).trans hlw).trans (le_max_left _ _)
    · simp only [lcaWeight, hul, hvr, hxr, hnot u hul, hnot' v hvr, hnot' x hxr,
        and_true, and_false, or_false, ↓reduceIte]
      exact le_max_left _ _
    · simp only [lcaWeight, hur, hvl, hxl, hnot v hvl, hnot x hxl, hnot' u hur,
        and_true, and_false, false_or, ↓reduceIte]
      exact le_max_left _ _
    · simp only [lcaWeight, hur, hvl, hxr, hnot v hvl, hnot' u hur, hnot' x hxr,
        and_true, and_false, false_or, ↓reduceIte]
      exact ((hr.lcaWeight_le_rootWeight u x).trans hrw).trans (le_max_left _ _)
    · simp only [lcaWeight, hur, hvr, hxl, hnot x hxl, hnot' u hur, hnot' v hvr,
        and_true, and_false, false_or, ↓reduceIte]
      exact le_max_right _ _
    · simp only [lcaWeight, hur, hvr, hxr, hnot' u hur, hnot' v hvr, hnot' x hxr,
        and_true, and_false, ↓reduceIte]
      exact ihr hr hur hvr hxr

/-- Distinct leaves of a valid dendrogram have strictly positive `lcaWeight`. -/
theorem IsValid.eq_of_lcaWeight_eq_zero [DecidableEq X] {T : Dendrogram X} (hT : T.IsValid)
    {u v : X} (hu : u ∈ T.leaves) (hv : v ∈ T.leaves) (h0 : T.lcaWeight u v = 0) : u = v := by
  induction T with
  | leaf a =>
    simp only [leaves, Finset.mem_singleton] at hu hv
    exact hu.trans hv.symm
  | node w l r ihl ihr =>
    obtain ⟨hw, _, _, hdisj, hl, hr⟩ := hT
    simp only [leaves, Finset.mem_union] at hu hv
    have hnot : ∀ z, z ∈ l.leaves → z ∉ r.leaves := fun z hz ↦ Finset.disjoint_left.mp hdisj hz
    have hnot' : ∀ z, z ∈ r.leaves → z ∉ l.leaves := fun z hz ↦ Finset.disjoint_right.mp hdisj hz
    rcases hu with hul | hur <;> rcases hv with hvl | hvr
    · simp only [lcaWeight, hul, hvl, and_self, ↓reduceIte] at h0
      exact ihl hl hul hvl h0
    · simp only [lcaWeight, hul, hvr, hnot u hul, hnot' v hvr,
        and_true, and_false, or_false, ↓reduceIte] at h0
      linarith
    · simp only [lcaWeight, hur, hvl, hnot v hvl, hnot' u hur,
        and_true, and_false, false_or, ↓reduceIte] at h0
      linarith
    · simp only [lcaWeight, hur, hvr, hnot' u hur, hnot' v hvr, and_true, and_false,
        ↓reduceIte] at h0
      exact ihr hr hur hvr h0

/-- The ultrametric induced by a valid dendrogram covering all points of `X`. -/
def toUltrametric [DecidableEq X] [Fintype X] (T : Dendrogram X) (hT : T.IsValid)
    (hcov : T.leaves = Finset.univ) : UltrametricOn X where
  dist := T.lcaWeight
  dist_self := hT.lcaWeight_self
  dist_comm := T.lcaWeight_comm
  dist_triangle_max x y z :=
    hT.lcaWeight_triangle_max (hcov ▸ Finset.mem_univ x) (hcov ▸ Finset.mem_univ y)
      (hcov ▸ Finset.mem_univ z)
  eq_of_dist_eq_zero h0 :=
    hT.eq_of_lcaWeight_eq_zero (hcov ▸ Finset.mem_univ _) (hcov ▸ Finset.mem_univ _) h0

/-- The distance function of `T.toUltrametric` is `T.lcaWeight`. -/
theorem toUltrametric_dist [DecidableEq X] [Fintype X] (T : Dendrogram X) (hT : T.IsValid)
    (hcov : T.leaves = Finset.univ) (u v : X) :
    (T.toUltrametric hT hcov).dist u v = T.lcaWeight u v := by
  rfl

end Dendrogram

section BUF

variable {X : Type*} [MetricSpace X]

/-- `Δ` dominates the metric `dist` on `X` (`main.tex` §2: `ℓ(x, y) ≤ Δ(x, y)` for all `x, y`). -/
def Dominates (Δ : UltrametricOn X) : Prop :=
  ∀ x y : X, dist x y ≤ Δ.dist x y

/-- Characterization of `Dominates`. -/
theorem dominates_iff {Δ : UltrametricOn X} :
    Dominates Δ ↔ ∀ x y : X, dist x y ≤ Δ.dist x y :=
  Iff.rfl

/-- Pointwise domination bound. -/
theorem Dominates.le {Δ : UltrametricOn X} (h : Dominates Δ) (x y : X) :
    dist x y ≤ Δ.dist x y :=
  h x y

/-- The maximum distortion ratio `dist_∞(ℓ, Δ) = max_{x ≠ y} Δ(x, y) / ℓ(x, y)` on a finite metric
space (`main.tex` §2), defaulting to `1` when `|X| ≤ 1`. -/
noncomputable def distortionRatio [Fintype X] (Δ : UltrametricOn X) : ℝ := by
  classical
  exact if h : (Finset.offDiag (Finset.univ : Finset X)).Nonempty then
    (Finset.offDiag (Finset.univ : Finset X)).sup' h fun p ↦ Δ.dist p.1 p.2 / dist p.1 p.2
  else 1

/-- For any distinct `x, y`, `Δ.dist x y / dist x y ≤ distortionRatio Δ`. -/
theorem div_le_distortionRatio [Fintype X] (Δ : UltrametricOn X) {x y : X} (hxy : x ≠ y) :
    Δ.dist x y / dist x y ≤ distortionRatio Δ := by
  classical
  have hmem : (x, y) ∈ Finset.offDiag (Finset.univ : Finset X) :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ x, Finset.mem_univ y, hxy⟩
  have hne : (Finset.offDiag (Finset.univ : Finset X)).Nonempty := ⟨(x, y), hmem⟩
  simp only [distortionRatio, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun p : X × X ↦ Δ.dist p.1 p.2 / dist p.1 p.2) hmem

/-- `Δ.dist x y ≤ distortionRatio Δ * dist x y` for all `x, y`. -/
theorem dist_le_distortionRatio_mul [Fintype X] (Δ : UltrametricOn X) (x y : X) :
    Δ.dist x y ≤ distortionRatio Δ * dist x y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp [Δ.dist_self]
  · have hd : 0 < dist x y := dist_pos.mpr hxy
    exact (div_le_iff₀ hd).mp (div_le_distortionRatio Δ hxy)

/-- Characterization of upper bounds on `distortionRatio Δ` for nontrivial finite spaces. -/
theorem distortionRatio_le_iff [Fintype X] [Nontrivial X] (Δ : UltrametricOn X) {c : ℝ} :
    distortionRatio Δ ≤ c ↔ ∀ x y : X, Δ.dist x y ≤ c * dist x y := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  have hne : (Finset.offDiag (Finset.univ : Finset X)).Nonempty :=
    ⟨(a, b), Finset.mem_offDiag.mpr ⟨Finset.mem_univ a, Finset.mem_univ b, hab⟩⟩
  simp only [distortionRatio, hne, ↓reduceDIte, Finset.sup'_le_iff, Finset.mem_offDiag,
    Finset.mem_univ, true_and]
  constructor
  · intro h x y
    rcases eq_or_ne x y with rfl | hxy
    · simp [Δ.dist_self]
    · exact (div_le_iff₀ (dist_pos.mpr hxy)).mp (h (x, y) hxy)
  · intro h p hp
    exact (div_le_iff₀ (dist_pos.mpr hp)).mpr (h p.1 p.2)

/-- Every dominating ultrametric has distortion ratio at least `1`. -/
theorem one_le_distortionRatio [Fintype X] {Δ : UltrametricOn X} (hdom : Dominates Δ) :
    1 ≤ distortionRatio Δ := by
  by_cases hnt : Nontrivial X
  · obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    have hd : 0 < dist x y := dist_pos.mpr hxy
    exact ((one_le_div hd).mpr (hdom x y)).trans (div_le_distortionRatio Δ hxy)
  · classical
    have hemp : ¬ (Finset.offDiag (Finset.univ : Finset X)).Nonempty := by
      rintro ⟨⟨x, y⟩, hmem⟩
      rw [Finset.mem_offDiag] at hmem
      exact hnt ⟨⟨x, y, hmem.2.2⟩⟩
    simp [distortionRatio, hemp]

/-- The uniform ultrametric on a finite metric space assigning `max 1 (diam X)` to distinct
pairs. -/
noncomputable def uniformUltrametric : UltrametricOn X := by
  classical
  let D : ℝ := max 1 (Metric.diam (Set.univ : Set X))
  have hD : 0 < D := lt_of_lt_of_le one_pos (le_max_left _ _)
  exact {
    dist := fun x y ↦ if x = y then 0 else D
    dist_self := fun x ↦ by simp
    dist_comm := fun x y ↦ by by_cases h : x = y <;> simp [h, eq_comm]
    dist_triangle_max := fun x y z ↦ by
      by_cases hxz : x = z
      · simp only [hxz, ↓reduceIte]
        by_cases hxy : z = y
        · simp [hxy]
        · exact le_trans hD.le (by simp [hxy])
      · by_cases hxy : x = y
        · subst hxy; simp [hxz]
        · simp [hxz, hxy]
    eq_of_dist_eq_zero := fun {x y} h ↦ by
      by_contra hne
      simp [hne] at h
      linarith
  }

/-- Every finite metric space admits a dominating ultrametric. -/
theorem exists_dominates [Finite X] : ∃ Δ : UltrametricOn X, Dominates Δ := by
  refine ⟨uniformUltrametric, fun x y ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hxy
  · simp [uniformUltrametric]
  · simp only [uniformUltrametric, hxy, ↓reduceIte]
    exact (Metric.dist_le_diam_of_mem (Set.finite_univ.isBounded) (Set.mem_univ x)
      (Set.mem_univ y)).trans (le_max_right _ _)

/-- The optimal distortion ratio `dist_∞^*` of the best ultrametric fit (`main.tex` §2). -/
noncomputable def optDistortion (Y : Type*) [MetricSpace Y] [Fintype Y] : ℝ :=
  sInf {r : ℝ | ∃ Δ : UltrametricOn Y, Dominates Δ ∧ r = distortionRatio Δ}

/-- The set of achievable dominating distortions is bounded below by `1`. -/
theorem bddBelow_distortionRatios [Fintype X] :
    BddBelow {r : ℝ | ∃ Δ : UltrametricOn X, Dominates Δ ∧ r = distortionRatio Δ} :=
  ⟨1, by rintro r ⟨Δ, hdom, rfl⟩; exact one_le_distortionRatio hdom⟩

/-- The set of achievable dominating distortions is nonempty. -/
theorem nonempty_distortionRatios [Fintype X] :
    {r : ℝ | ∃ Δ : UltrametricOn X, Dominates Δ ∧ r = distortionRatio Δ}.Nonempty := by
  obtain ⟨Δ, hdom⟩ := exists_dominates (X := X)
  exact ⟨distortionRatio Δ, Δ, hdom, rfl⟩

/-- `1 ≤ optDistortion X` on any finite metric space. -/
theorem one_le_optDistortion [Fintype X] : 1 ≤ optDistortion X :=
  le_csInf nonempty_distortionRatios fun _ ⟨_, hdom, hr⟩ ↦ hr ▸ one_le_distortionRatio hdom

/-- Every dominating ultrametric has distortion ratio at least `optDistortion X`. -/
theorem optDistortion_le [Fintype X] {Δ : UltrametricOn X} (hdom : Dominates Δ) :
    optDistortion X ≤ distortionRatio Δ :=
  csInf_le bddBelow_distortionRatios ⟨Δ, hdom, rfl⟩

/-- `Δ` is a `c`-approximation of the best ultrametric fit $\mathrm{BUF}_\infty$ (`main.tex` §2):
`dist x y ≤ Δ.dist x y ≤ c * optDistortion X * dist x y` for all `x, y ∈ X`. -/
def IsBufApprox [Fintype X] (c : ℝ) (Δ : UltrametricOn X) : Prop :=
  Dominates Δ ∧ ∀ x y : X, Δ.dist x y ≤ c * optDistortion X * dist x y

/-- Equivalence between pointwise and distortion-ratio characterizations of `IsBufApprox` on
nontrivial finite metric spaces (`main.tex` §2, lines 369–373). -/
theorem isBufApprox_iff_distortionRatio_le [Fintype X] [Nontrivial X] {c : ℝ}
    {Δ : UltrametricOn X} :
    IsBufApprox c Δ ↔ Dominates Δ ∧ distortionRatio Δ ≤ c * optDistortion X := by
  rw [IsBufApprox, distortionRatio_le_iff]

/-- If `Δ` dominates `dist` and has distortion at most `c` times every dominating ultrametric's
distortion, then `Δ` is a `c`-approximation of $\mathrm{BUF}_\infty$. -/
theorem isBufApprox_of_forall_le [Fintype X] [Nontrivial X] {c : ℝ} (hc : 0 ≤ c)
    {Δ : UltrametricOn X} (hdom : Dominates Δ)
    (h : ∀ Δ' : UltrametricOn X, Dominates Δ' → distortionRatio Δ ≤ c * distortionRatio Δ') :
    IsBufApprox c Δ := by
  rw [isBufApprox_iff_distortionRatio_le]
  refine ⟨hdom, ?_⟩
  rcases hc.eq_or_lt with rfl | hcpos
  · obtain ⟨Δ₀, hdom₀⟩ := exists_dominates (X := X)
    have h0 := h Δ₀ hdom₀
    have h1 := one_le_distortionRatio hdom
    linarith
  · rw [← div_le_iff₀' hcpos]
    exact le_csInf nonempty_distortionRatios fun r ⟨Δ', hdom', hr⟩ ↦ by
      rw [hr, div_le_iff₀' hcpos]
      exact h Δ' hdom'

end BUF

/-! ### $\gamma$-Kruskal Trees, Ordered Cut Weights, and Metric Spread (§3) -/

section TreeDefs

variable {V : Type*}

/-- **Definition 2 (`def:gammakt`, `main.tex` lines 384–390)**: a spanning tree `T` of a weighted
graph `(G, w)` is a `γ`-Kruskal tree (`γ`-KT) if for every non-tree edge `s(u, v) ∈ G \ T`,
every edge along the unique `u`–`v` path in `T` has weight at most `γ * w s(u, v)`. -/
def IsGammaKruskalTree (G : SimpleGraph V) (w : Sym2 V → ℝ) (γ : ℝ)
    (T : SimpleGraph V) : Prop :=
  G.IsSpanningTree T ∧
    ∀ ⦃u v : V⦄, G.Adj u v → ¬ T.Adj u v →
      ∀ (p : T.Walk u v), p.IsPath → walkMaxWeight w p ≤ γ * w s(u, v)

/-- Characterization of `IsGammaKruskalTree`. -/
theorem isGammaKruskalTree_iff {G T : SimpleGraph V} {w : Sym2 V → ℝ} {γ : ℝ} :
    IsGammaKruskalTree G w γ T ↔
      G.IsSpanningTree T ∧
        ∀ ⦃u v : V⦄, G.Adj u v → ¬ T.Adj u v →
          ∀ (p : T.Walk u v), p.IsPath → walkMaxWeight w p ≤ γ * w s(u, v) :=
  Iff.rfl

/-- A `γ`-Kruskal tree of `G` is a spanning tree of `G`. -/
theorem IsGammaKruskalTree.isSpanningTree {G T : SimpleGraph V} {w : Sym2 V → ℝ} {γ : ℝ}
    (h : IsGammaKruskalTree G w γ T) : G.IsSpanningTree T :=
  h.1

/-- A `γ`-Kruskal tree is a tree. -/
theorem IsGammaKruskalTree.isTree {G T : SimpleGraph V} {w : Sym2 V → ℝ} {γ : ℝ}
    (h : IsGammaKruskalTree G w γ T) : T.IsTree :=
  h.1.2

/-- On a `γ`-Kruskal tree with `1 ≤ γ` and nonnegative weights, the path-max bound holds for all
edges of `G` (including edges of `T`). -/
theorem IsGammaKruskalTree.walkMaxWeight_le {G T : SimpleGraph V} {w : Sym2 V → ℝ} {γ : ℝ}
    (hγ : 1 ≤ γ) (hw : ∀ e ∈ T.edgeSet, 0 ≤ w e) (hKT : IsGammaKruskalTree G w γ T)
    {u v : V} (hadj : G.Adj u v) (p : T.Walk u v) (hp : p.IsPath) :
    walkMaxWeight w p ≤ γ * w s(u, v) := by
  by_cases hT : T.Adj u v
  · have huniq : p = Walk.cons hT Walk.nil :=
      (hKT.1.2.existsUnique_path u v).unique hp
        (Walk.IsPath.cons Walk.IsPath.nil (by simp [hT.ne]))
    rw [huniq]
    simp only [walkMaxWeight]
    have hw0 : 0 ≤ w s(u, v) := hw s(u, v) (T.mem_edgeSet.mpr hT)
    rw [max_eq_left hw0]
    nlinarith
  · exact hKT.2 hadj hT p hp

/-- The simple graph spanned by a list of directed vertex pairs (ignoring self-loops). -/
@[expose] def graphOfEdges (es : List (V × V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | ∃ p ∈ es, e = s(p.1, p.2)}

theorem graphOfEdges_adj {es : List (V × V)} {u v : V} :
    (graphOfEdges es).Adj u v ↔ (∃ p ∈ es, s(u, v) = s(p.1, p.2)) ∧ u ≠ v := by
  simp [graphOfEdges, SimpleGraph.fromEdgeSet_adj]

theorem graphOfEdges_le_of_subset {es₁ es₂ : List (V × V)} (h : ∀ p ∈ es₁, p ∈ es₂) :
    graphOfEdges es₁ ≤ graphOfEdges es₂ := fun _ _ huv ↦ by
  rw [graphOfEdges_adj] at huv ⊢
  obtain ⟨⟨p, hp, heq⟩, hne⟩ := huv
  exact ⟨⟨p, h p hp, heq⟩, hne⟩

/-- A non-decreasing ordering of the edges of a spanning tree `T` with respect to `w`.
This matches the edge order processed by Algorithm 3 (`algo:cw`, `main.tex` line 859/863) and
resolves equal-weight ties consistently across `cutWeight` and Algorithm 3. -/
structure OrderedTreeEdges (T : SimpleGraph V) (w : Sym2 V → ℝ) where
  /-- The ordered list of tree edges, given by ordered pairs of endpoints. -/
  edges : List (V × V)
  /-- Every listed pair is an edge of `T`. -/
  mem_edgeSet : ∀ p ∈ edges, T.Adj p.1 p.2
  /-- Every edge of `T` appears in `edges`. -/
  complete : ∀ ⦃u v : V⦄, T.Adj u v → ∃ p ∈ edges, s(u, v) = s(p.1, p.2)
  /-- No unordered edge appears twice. -/
  nodup_sym2 : (edges.map fun p ↦ s(p.1, p.2)).Nodup
  /-- The edge list is sorted in non-decreasing order of weight `w`. -/
  sorted : edges.Pairwise fun a b ↦ w s(a.1, a.2) ≤ w s(b.1, b.2)

namespace OrderedTreeEdges

variable {T : SimpleGraph V} {w : Sym2 V → ℝ}

/-- The prefix forest of the first `i` edges of `ord`. -/
@[expose] def prefixGraph (ord : OrderedTreeEdges T w) (i : ℕ) : SimpleGraph V :=
  graphOfEdges (ord.edges.take i)

/-- Adjacency characterization of `OrderedTreeEdges.prefixGraph`. -/
theorem prefixGraph_adj (ord : OrderedTreeEdges T w) (i : ℕ) {u v : V} :
    (ord.prefixGraph i).Adj u v ↔ (∃ p ∈ ord.edges.take i, s(u, v) = s(p.1, p.2)) ∧ u ≠ v :=
  graphOfEdges_adj

/-- Every prefix graph is a subgraph of `T`. -/
theorem prefixGraph_le (ord : OrderedTreeEdges T w) (i : ℕ) : ord.prefixGraph i ≤ T := by
  intro u v huv
  rw [prefixGraph, graphOfEdges_adj] at huv
  obtain ⟨⟨p, hp, heq⟩, _⟩ := huv
  have hadj := ord.mem_edgeSet p (List.mem_of_mem_take hp)
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hadj
  · exact hadj.symm

/-- Every edge of `prefixGraph i` has weight at most the `i`-th edge's weight. -/
theorem weight_le_of_prefixGraph_adj (ord : OrderedTreeEdges T w) {i : ℕ}
    (hi : i < ord.edges.length) {u v : V} (huv : (ord.prefixGraph i).Adj u v) :
    w s(u, v) ≤ w s((ord.edges[i]).1, (ord.edges[i]).2) := by
  rw [prefixGraph, graphOfEdges_adj] at huv
  obtain ⟨⟨p, hp, heq⟩, _⟩ := huv
  obtain ⟨j, hj_len, hpj⟩ := List.mem_iff_getElem.mp hp
  have hj_lt : j < i := by
    have := List.length_take_le i ord.edges
    omega
  have hj_edges : j < ord.edges.length := hj_lt.trans hi
  have hpeq : ord.edges[j] = p := by
    simpa [List.getElem_take] using hpj
  rw [heq, ← hpeq]
  exact List.pairwise_iff_getElem.mp ord.sorted j i hj_edges hi hj_lt

/-- When `w` is injective on `T.edgeSet`, the prefix forest before edge `i` coincides identically
with `T.deleteEdges {e' | w e_i ≤ w e'}` (matching Figure 2, `main.tex` line 441). -/
theorem prefixGraph_eq_deleteEdges_of_injOn (ord : OrderedTreeEdges T w)
    (hinj : Set.InjOn w T.edgeSet) {i : ℕ} (hi : i < ord.edges.length) :
    ord.prefixGraph i =
      T.deleteEdges {e' | w s((ord.edges[i]).1, (ord.edges[i]).2) ≤ w e'} := by
  ext u v
  simp only [deleteEdges_adj, Set.mem_ofPred_eq, not_le]
  constructor
  · intro huv
    have hT : T.Adj u v := ord.prefixGraph_le i huv
    refine ⟨hT, ?_⟩
    have hle := ord.weight_le_of_prefixGraph_adj hi huv
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    rw [prefixGraph, graphOfEdges_adj] at huv
    obtain ⟨⟨p, hp, hsym⟩, _⟩ := huv
    obtain ⟨j, hj_len, hpj⟩ := List.mem_iff_getElem.mp hp
    have hj_lt : j < i := by
      have := List.length_take_le i ord.edges
      omega
    have hj_edges : j < ord.edges.length := hj_lt.trans hi
    have hpeq : ord.edges[j] = p := by simpa [List.getElem_take] using hpj
    have hsym_eq : s((ord.edges[j]).1, (ord.edges[j]).2) =
        s((ord.edges[i]).1, (ord.edges[i]).2) := by
      apply hinj (T.mem_edgeSet.mpr (ord.mem_edgeSet _ (List.getElem_mem hj_edges)))
        (T.mem_edgeSet.mpr (ord.mem_edgeSet _ (List.getElem_mem hi)))
      rw [hpeq, ← hsym]
      exact heq
    have hnodup := List.pairwise_iff_getElem.mp ord.nodup_sym2 j i
      (by simp [hj_edges]) (by simp [hi]) hj_lt
    simp only [List.getElem_map] at hnodup
    exact hnodup hsym_eq
  · rintro ⟨hT, hlt⟩
    obtain ⟨p, hp, hsym⟩ := ord.complete hT
    obtain ⟨j, hj_edges, rfl⟩ := List.mem_iff_getElem.mp hp
    have hj_lt : j < i := by
      by_contra hge
      have hij : i ≤ j := Nat.le_of_not_lt hge
      rcases eq_or_lt_of_le hij with rfl | hlt_ij
      · rw [hsym] at hlt; exact lt_irrefl _ hlt
      · have hle := List.pairwise_iff_getElem.mp ord.sorted i j hi hj_edges hlt_ij
        rw [hsym] at hlt
        linarith
    rw [prefixGraph, graphOfEdges_adj]
    refine ⟨⟨ord.edges[j], ?_, hsym⟩, hT.ne⟩
    rw [List.mem_iff_getElem]
    exact ⟨j, by simp [Nat.lt_min.mpr ⟨hj_lt, hj_edges⟩], by simp⟩

/-- The `L(e_i)` component of the `i`-th edge `e_i = (x, y)` in `ord`: vertices reachable from `x`
in `prefixGraph i`. -/
noncomputable def leftComponent [Fintype V] (ord : OrderedTreeEdges T w)
    (i : Fin ord.edges.length) : Finset V := by
  classical
  exact Finset.univ.filter fun z ↦ (ord.prefixGraph i.1).Reachable (ord.edges[i.1]).1 z

/-- The `R(e_i)` component of the `i`-th edge `e_i = (x, y)` in `ord`: vertices reachable from `y`
in `prefixGraph i`. -/
noncomputable def rightComponent [Fintype V] (ord : OrderedTreeEdges T w)
    (i : Fin ord.edges.length) : Finset V := by
  classical
  exact Finset.univ.filter fun z ↦ (ord.prefixGraph i.1).Reachable (ord.edges[i.1]).2 z

theorem mem_leftComponent [Fintype V] (ord : OrderedTreeEdges T w)
    (i : Fin ord.edges.length) {z : V} :
    z ∈ ord.leftComponent i ↔ (ord.prefixGraph i.1).Reachable (ord.edges[i.1]).1 z := by
  classical
  simp [leftComponent]

theorem mem_rightComponent [Fintype V] (ord : OrderedTreeEdges T w)
    (i : Fin ord.edges.length) {z : V} :
    z ∈ ord.rightComponent i ↔ (ord.prefixGraph i.1).Reachable (ord.edges[i.1]).2 z := by
  classical
  simp [rightComponent]

theorem leftComponent_nonempty [Fintype V] (ord : OrderedTreeEdges T w)
    (i : Fin ord.edges.length) : (ord.leftComponent i).Nonempty :=
  ⟨(ord.edges[i.1]).1, (ord.mem_leftComponent i).mpr .rfl⟩

theorem rightComponent_nonempty [Fintype V] (ord : OrderedTreeEdges T w)
    (i : Fin ord.edges.length) : (ord.rightComponent i).Nonempty :=
  ⟨(ord.edges[i.1]).2, (ord.mem_rightComponent i).mpr .rfl⟩

/-- **Definition 3 (`def:cw`, `main.tex` lines 394–397)**: cut weight `CW(e_i)` of the `i`-th edge
in `ord`, defined as `max_{x ∈ L(e_i), y ∈ R(e_i)} dist x y`. -/
noncomputable def cutWeight [Fintype V] [Dist V] (ord : OrderedTreeEdges T w)
    (i : Fin ord.edges.length) : ℝ :=
  (ord.leftComponent i ×ˢ ord.rightComponent i).sup'
    ((ord.leftComponent_nonempty i).product (ord.rightComponent_nonempty i))
    fun p ↦ dist p.1 p.2

/-- Every pair `(x, y) ∈ L(e_i) × R(e_i)` has distance at most `cutWeight i`. -/
theorem dist_le_cutWeight [Fintype V] [Dist V] (ord : OrderedTreeEdges T w)
    (i : Fin ord.edges.length) {x y : V}
    (hx : x ∈ ord.leftComponent i) (hy : y ∈ ord.rightComponent i) :
    dist x y ≤ ord.cutWeight i := by
  unfold cutWeight
  exact Finset.le_sup' (f := fun p : V × V ↦ dist p.1 p.2)
    (b := (x, y)) (Finset.mem_product.mpr ⟨hx, hy⟩)

/-- `cutWeight i` is attained by some pair `(x, y) ∈ L(e_i) × R(e_i)`. -/
theorem exists_mem_cutWeight_eq [Fintype V] [Dist V] (ord : OrderedTreeEdges T w)
    (i : Fin ord.edges.length) :
    ∃ x ∈ ord.leftComponent i, ∃ y ∈ ord.rightComponent i, ord.cutWeight i = dist x y := by
  unfold cutWeight
  obtain ⟨⟨x, y⟩, hmem, heq⟩ := Finset.exists_mem_eq_sup'
    ((ord.leftComponent_nonempty i).product (ord.rightComponent_nonempty i))
    (fun p : V × V ↦ dist p.1 p.2)
  rw [Finset.mem_product] at hmem
  exact ⟨x, hmem.1, y, hmem.2, heq⟩

/-- In a tree `T`, `L(e_i)` and `R(e_i)` are disjoint because `e_i` does not appear in the prefix
`edges.take i`. -/
theorem disjoint_left_right [Fintype V] (hT : T.IsTree) (ord : OrderedTreeEdges T w)
    (i : Fin ord.edges.length) : Disjoint (ord.leftComponent i) (ord.rightComponent i) := by
  rw [Finset.disjoint_left]
  intro z hzl hzr
  have hreach : (ord.prefixGraph i.1).Reachable (ord.edges[i.1]).1 (ord.edges[i.1]).2 :=
    ((ord.mem_leftComponent i).mp hzl).trans ((ord.mem_rightComponent i).mp hzr).symm
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  have hpT : (p.mapLe (ord.prefixGraph_le i.1)).IsPath := hp.mapLe _
  have hadj : T.Adj (ord.edges[i.1]).1 (ord.edges[i.1]).2 :=
    ord.mem_edgeSet _ (List.getElem_mem i.2)
  have huniq : p.mapLe (ord.prefixGraph_le i.1) = Walk.cons hadj Walk.nil :=
    (hT.existsUnique_path _ _).unique hpT (Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne]))
  have hmem_p : s((ord.edges[i.1]).1, (ord.edges[i.1]).2) ∈ p.edges := by
    have hmem_map : s((ord.edges[i.1]).1, (ord.edges[i.1]).2) ∈
        (p.mapLe (ord.prefixGraph_le i.1)).edges := by
      rw [huniq]; simp
    simpa [Walk.edges_map] using hmem_map
  have hadj_pre : (ord.prefixGraph i.1).Adj (ord.edges[i.1]).1 (ord.edges[i.1]).2 :=
    (ord.prefixGraph i.1).mem_edgeSet.mp (p.edges_subset_edgeSet hmem_p)
  rw [prefixGraph, graphOfEdges_adj] at hadj_pre
  obtain ⟨⟨q, hq, hsym⟩, _⟩ := hadj_pre
  obtain ⟨j, hj_len, hqj⟩ := List.mem_iff_getElem.mp hq
  have hj_lt : j < i.1 := by
    have := List.length_take_le i.1 ord.edges
    omega
  have hj_edges : j < ord.edges.length := hj_lt.trans i.2
  have hqeq : ord.edges[j] = q := by simpa [List.getElem_take] using hqj
  have hnodup := List.pairwise_iff_getElem.mp ord.nodup_sym2 j i.1
    (by simp [hj_edges]) (by simp [i.2]) hj_lt
  simp only [List.getElem_map] at hnodup
  exact hnodup (hqeq ▸ hsym.symm)

/-- Lookup the unique index of a tree edge `s(u, v) ∈ T.edgeSet` in `ord`. -/
noncomputable def indexOf (ord : OrderedTreeEdges T w) {u v : V} (huv : T.Adj u v) :
    Fin ord.edges.length := by
  classical
  have hex : ∃ i : Fin ord.edges.length, s(u, v) = s((ord.edges[i.1]).1, (ord.edges[i.1]).2) := by
    obtain ⟨p, hp, hsym⟩ := ord.complete huv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    exact ⟨⟨j, hj⟩, hsym⟩
  exact Classical.choose hex

theorem indexOf_spec (ord : OrderedTreeEdges T w) {u v : V} (huv : T.Adj u v) :
    s(u, v) = s((ord.edges[(ord.indexOf huv).1]).1, (ord.edges[(ord.indexOf huv).1]).2) := by
  classical
  exact Classical.choose_spec
    (show ∃ i : Fin ord.edges.length, s(u, v) = s((ord.edges[i.1]).1, (ord.edges[i.1]).2) by
      obtain ⟨p, hp, hsym⟩ := ord.complete huv
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
      exact ⟨⟨j, hj⟩, hsym⟩)

theorem indexOf_unique (ord : OrderedTreeEdges T w) {u v : V} (huv : T.Adj u v)
    (i : Fin ord.edges.length) (hsym : s(u, v) = s((ord.edges[i.1]).1, (ord.edges[i.1]).2)) :
    ord.indexOf huv = i := by
  have h1 := ord.indexOf_spec huv
  have heq : s((ord.edges[(ord.indexOf huv).1]).1, (ord.edges[(ord.indexOf huv).1]).2) =
      s((ord.edges[i.1]).1, (ord.edges[i.1]).2) := h1.symm.trans hsym
  ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hnd := List.pairwise_iff_getElem.mp ord.nodup_sym2 (ord.indexOf huv).1 i.1
      (by simp [(ord.indexOf huv).2]) (by simp [i.2]) hlt
    simp only [List.getElem_map] at hnd
    exact hnd heq
  · have hnd := List.pairwise_iff_getElem.mp ord.nodup_sym2 i.1 (ord.indexOf huv).1
      (by simp [i.2]) (by simp [(ord.indexOf huv).2]) hgt
    simp only [List.getElem_map] at hnd
    exact hnd heq.symm

/-- Every finite tree admits a non-decreasing `OrderedTreeEdges` enumeration. -/
theorem exists_orderedTreeEdges [Finite V] (T : SimpleGraph V) (w : Sym2 V → ℝ) :
    Nonempty (OrderedTreeEdges T w) := by
  have := Fintype.ofFinite V
  classical
  let raw : List (V × V) :=
    (T.edgeFinset.toList).map fun e ↦ ((Quot.out e).1, (Quot.out e).2)
  let leFn : V × V → V × V → Bool := fun a b ↦ decide (w s(a.1, a.2) ≤ w s(b.1, b.2))
  let sorted := raw.mergeSort leFn
  have hperm : sorted.Perm raw := List.mergeSort_perm raw leFn
  have hraw_sym : raw.map (fun p ↦ s(p.1, p.2)) = T.edgeFinset.toList := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id T.edgeFinset.toList]
    refine List.map_congr_left fun e _ ↦ ?_
    exact Quot.out_eq e
  refine ⟨{
    edges := sorted
    mem_edgeSet := fun p hp ↦ by
      have hp' := hperm.subset hp
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp'
      have heT : e ∈ T.edgeSet := T.mem_edgeFinset.mp (Finset.mem_toList.mp he)
      have hq : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e
      exact T.mem_edgeSet.mp (hq.symm ▸ heT)
    complete := fun u v huv ↦ by
      have hmem : s(u, v) ∈ raw.map (fun p ↦ s(p.1, p.2)) := by
        rw [hraw_sym]
        exact Finset.mem_toList.mpr (T.mem_edgeFinset.mpr (T.mem_edgeSet.mpr huv))
      obtain ⟨p, hp, heq⟩ := List.mem_map.mp hmem
      exact ⟨p, hperm.symm.subset hp, heq.symm⟩
    nodup_sym2 := by
      rw [(hperm.map _).nodup_iff, hraw_sym]
      exact Finset.nodup_toList _
    sorted := by
      have hp := List.pairwise_mergeSort (le := leFn)
        (fun a b c hab hbc ↦ by
          dsimp only [leFn] at hab hbc ⊢
          rw [decide_eq_true_eq] at hab hbc ⊢
          exact hab.trans hbc)
        (fun a b ↦ by
          dsimp only [leFn]
          rw [Bool.or_eq_true]
          rcases le_total (w s(a.1, a.2)) (w s(b.1, b.2)) with h | h
          · exact Or.inl (decide_eq_true h)
          · exact Or.inr (decide_eq_true h))
        raw
      exact hp.imp fun {a b} hab ↦ by
        dsimp only [leFn] at hab
        exact of_decide_eq_true hab
  }⟩

end OrderedTreeEdges

/-- Symmetric distance on unordered vertex pairs `Sym2 V`. -/
@[expose] def sym2Dist [PseudoMetricSpace V] : Sym2 V → ℝ :=
  Sym2.lift ⟨dist, dist_comm⟩

theorem sym2Dist_mk [PseudoMetricSpace V] (u v : V) : sym2Dist s(u, v) = dist u v := rfl

/-- Literal `main.tex` line 392 cut-weight definition (removing edges of weight `≤ w(e)`), kept for
explicit formalization-note counterexamples. -/
noncomputable def literalCutWeightL392 [Fintype V] [PseudoMetricSpace V]
    (T : SimpleGraph V) (u v : V) : ℝ := by
  classical
  let H : SimpleGraph V := T.deleteEdges {e' | sym2Dist e' ≤ dist u v}
  let L : Finset V := Finset.univ.filter fun z ↦ H.Reachable u z
  let R : Finset V := Finset.univ.filter fun z ↦ H.Reachable v z
  have hL : L.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, .rfl⟩⟩
  have hR : R.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, .rfl⟩⟩
  exact (L ×ˢ R).sup' (hL.product hR) fun p ↦ dist p.1 p.2

/-- Upper bound on `literalCutWeightL392` from all cross-component pairs. -/
theorem literalCutWeightL392_le [Fintype V] [PseudoMetricSpace V]
    {T : SimpleGraph V} {u v : V} {B : ℝ}
    (hB : ∀ a b : V,
      (T.deleteEdges {e' | sym2Dist e' ≤ dist u v}).Reachable u a →
      (T.deleteEdges {e' | sym2Dist e' ≤ dist u v}).Reachable v b →
      dist a b ≤ B) :
    literalCutWeightL392 T u v ≤ B := by
  classical
  unfold literalCutWeightL392
  rw [Finset.sup'_le_iff]
  rintro ⟨a, b⟩ hab
  rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hab
  exact hB a b hab.1.2 hab.2.2

/-- Lower bound on `literalCutWeightL392` from any cross-component pair. -/
theorem le_literalCutWeightL392 [Fintype V] [PseudoMetricSpace V]
    {T : SimpleGraph V} {u v a b : V}
    (ha : (T.deleteEdges {e' | sym2Dist e' ≤ dist u v}).Reachable u a)
    (hb : (T.deleteEdges {e' | sym2Dist e' ≤ dist u v}).Reachable v b) :
    dist a b ≤ literalCutWeightL392 T u v := by
  classical
  unfold literalCutWeightL392
  have hmem : (a, b) ∈
      (Finset.univ.filter fun z ↦ (T.deleteEdges {e' | sym2Dist e' ≤ dist u v}).Reachable u z) ×ˢ
      (Finset.univ.filter fun z ↦
        (T.deleteEdges {e' | sym2Dist e' ≤ dist u v}).Reachable v z) := by
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ a, ha⟩, ⟨Finset.mem_univ b, hb⟩⟩
  exact Finset.le_sup' (f := fun p : V × V ↦ dist p.1 p.2) (b := (a, b)) hmem

/-- Untie-broken cut-weight definition (removing all edges of weight `≥ w(e)` without breaking
equal-weight ties), kept for the equal-weight counterexample in `## Formalization Notes`. -/
noncomputable def untiebrokenCutWeight [Fintype V] [PseudoMetricSpace V]
    (T : SimpleGraph V) (u v : V) : ℝ := by
  classical
  let H : SimpleGraph V := T.deleteEdges {e' | dist u v ≤ sym2Dist e'}
  let L : Finset V := Finset.univ.filter fun z ↦ H.Reachable u z
  let R : Finset V := Finset.univ.filter fun z ↦ H.Reachable v z
  have hL : L.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, .rfl⟩⟩
  have hR : R.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, .rfl⟩⟩
  exact (L ×ˢ R).sup' (hL.product hR) fun p ↦ dist p.1 p.2

/-- Upper bound on `untiebrokenCutWeight` from all cross-component pairs. -/
theorem untiebrokenCutWeight_le [Fintype V] [PseudoMetricSpace V]
    {T : SimpleGraph V} {u v : V} {B : ℝ}
    (hB : ∀ a b : V,
      (T.deleteEdges {e' | dist u v ≤ sym2Dist e'}).Reachable u a →
      (T.deleteEdges {e' | dist u v ≤ sym2Dist e'}).Reachable v b →
      dist a b ≤ B) :
    untiebrokenCutWeight T u v ≤ B := by
  classical
  unfold untiebrokenCutWeight
  rw [Finset.sup'_le_iff]
  rintro ⟨a, b⟩ hab
  rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hab
  exact hB a b hab.1.2 hab.2.2

/-- Lower bound on `untiebrokenCutWeight` from any cross-component pair. -/
theorem le_untiebrokenCutWeight [Fintype V] [PseudoMetricSpace V]
    {T : SimpleGraph V} {u v a b : V}
    (ha : (T.deleteEdges {e' | dist u v ≤ sym2Dist e'}).Reachable u a)
    (hb : (T.deleteEdges {e' | dist u v ≤ sym2Dist e'}).Reachable v b) :
    dist a b ≤ untiebrokenCutWeight T u v := by
  classical
  unfold untiebrokenCutWeight
  have hmem : (a, b) ∈
      (Finset.univ.filter fun z ↦ (T.deleteEdges {e' | dist u v ≤ sym2Dist e'}).Reachable u z) ×ˢ
      (Finset.univ.filter fun z ↦
        (T.deleteEdges {e' | dist u v ≤ sym2Dist e'}).Reachable v z) := by
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ a, ha⟩, ⟨Finset.mem_univ b, hb⟩⟩
  exact Finset.le_sup' (f := fun p : V × V ↦ dist p.1 p.2) (b := (a, b)) hmem

/-- An `α`-approximation of edge cut weights (`main.tex` lines 478–479):
`cw e ≤ acw e ≤ α * cw e` for every edge `e`. -/
def IsApproxCutWeight {E : Type*} (α : ℝ) (cw acw : E → ℝ) : Prop :=
  ∀ e : E, cw e ≤ acw e ∧ acw e ≤ α * cw e

/-- Characterization of `IsApproxCutWeight`. -/
theorem isApproxCutWeight_iff {E : Type*} {α : ℝ} {cw acw : E → ℝ} :
    IsApproxCutWeight α cw acw ↔ ∀ e : E, cw e ≤ acw e ∧ acw e ≤ α * cw e :=
  Iff.rfl

/-- Lower bound from `IsApproxCutWeight`. -/
theorem IsApproxCutWeight.le_acw {E : Type*} {α : ℝ} {cw acw : E → ℝ}
    (h : IsApproxCutWeight α cw acw) (e : E) : cw e ≤ acw e :=
  (h e).1

/-- Upper bound from `IsApproxCutWeight`. -/
theorem IsApproxCutWeight.acw_le {E : Type*} {α : ℝ} {cw acw : E → ℝ}
    (h : IsApproxCutWeight α cw acw) (e : E) : acw e ≤ α * cw e :=
  (h e).2

/-- Exact cut weights form a `1`-approximation. -/
theorem IsApproxCutWeight.refl {E : Type*} (cw : E → ℝ) : IsApproxCutWeight 1 cw cw :=
  fun _ ↦ ⟨le_rfl, by rw [one_mul]⟩

/-! ### Metric Spread (§3–§4) -/

/-- Minimum positive pairwise distance of a nontrivial finite metric space (`d_min`, `main.tex`
line 739), defaulting to `1` on subsingletons. -/
noncomputable def minPairDist (X : Type*) [MetricSpace X] [Fintype X] : ℝ := by
  classical
  exact if h : (Finset.offDiag (Finset.univ : Finset X)).Nonempty then
    (Finset.offDiag (Finset.univ : Finset X)).inf' h fun p ↦ dist p.1 p.2
  else 1

/-- Maximum pairwise distance of a finite metric space (`d_max`, `main.tex` line 739), defaulting
to `1` on subsingletons. -/
noncomputable def maxPairDist (X : Type*) [MetricSpace X] [Fintype X] : ℝ := by
  classical
  exact if h : (Finset.offDiag (Finset.univ : Finset X)).Nonempty then
    (Finset.offDiag (Finset.univ : Finset X)).sup' h fun p ↦ dist p.1 p.2
  else 1

/-- The spread `δ = d_max / d_min` of a finite metric space (`main.tex` lines 531, 739). -/
noncomputable def metricSpread (X : Type*) [MetricSpace X] [Fintype X] : ℝ :=
  maxPairDist X / minPairDist X

/-- Explicit ratio characterization of `metricSpread`. -/
theorem metricSpread_eq (X : Type*) [MetricSpace X] [Fintype X] :
    metricSpread X = maxPairDist X / minPairDist X := by
  rfl

theorem minPairDist_pos (X : Type*) [MetricSpace X] [Fintype X] : 0 < minPairDist X := by
  classical
  by_cases h : (Finset.offDiag (Finset.univ : Finset X)).Nonempty
  · simp only [minPairDist, h, ↓reduceDIte, Finset.lt_inf'_iff, Finset.mem_offDiag]
    intro p hp
    exact dist_pos.mpr hp.2.2
  · simp [minPairDist, h]

theorem minPairDist_le_dist {X : Type*} [MetricSpace X] [Fintype X] {x y : X} (hxy : x ≠ y) :
    minPairDist X ≤ dist x y := by
  classical
  have hmem : (x, y) ∈ Finset.offDiag (Finset.univ : Finset X) :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ x, Finset.mem_univ y, hxy⟩
  have hne : (Finset.offDiag (Finset.univ : Finset X)).Nonempty := ⟨(x, y), hmem⟩
  simp only [minPairDist, hne, ↓reduceDIte]
  exact Finset.inf'_le (fun p : X × X ↦ dist p.1 p.2) hmem

theorem dist_le_maxPairDist {X : Type*} [MetricSpace X] [Fintype X] {x y : X} (hxy : x ≠ y) :
    dist x y ≤ maxPairDist X := by
  classical
  have hmem : (x, y) ∈ Finset.offDiag (Finset.univ : Finset X) :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ x, Finset.mem_univ y, hxy⟩
  have hne : (Finset.offDiag (Finset.univ : Finset X)).Nonempty := ⟨(x, y), hmem⟩
  simp only [maxPairDist, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun p : X × X ↦ dist p.1 p.2) hmem

theorem one_le_metricSpread (X : Type*) [MetricSpace X] [Fintype X] : 1 ≤ metricSpread X := by
  classical
  rw [metricSpread, one_le_div (minPairDist_pos X)]
  by_cases h : (Finset.offDiag (Finset.univ : Finset X)).Nonempty
  · obtain ⟨p, hp⟩ := h
    have hpne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    exact (minPairDist_le_dist hpne).trans (dist_le_maxPairDist hpne)
  · simp [minPairDist, maxPairDist, h]

end TreeDefs

end Papers.arxiv_2503_13409
