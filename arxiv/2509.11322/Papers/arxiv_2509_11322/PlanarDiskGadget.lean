module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ramya, Pratik Shastri, "Lower bounds for
   planar Arithmetic Circuits", arXiv:2509.11322, https://arxiv.org/abs/2509.11322. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11322.PlanarTriangulation

import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CornerGenus
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Dual
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.EdgeDeletionGenus
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.DisjointGenus
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.VertexMergeGenus
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.VertexJoinGenus
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.IntervalOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Planar Triangular Grids, Vertex Splitting, and Parallel Edge Duplication

This module provides reusable planar graph and rotation-system surgery primitives used by all
planar circuit and ABP transformations in `PlanarTransform.lean`:

* `triGrid` and `isPlanarGraph_triGrid`: the `M × N` triangular grid graph (horizontal, vertical,
  and `↘` diagonal edges) has an explicit straight-line polygonal planar embedding in `ℂ`.
* `splitVertex_rotation`: splitting any vertex `v` of a genus-zero rotation system along a proper
  cyclic interval `[a, ..., b]` into two adjacent vertices `v` and `w` preserves numerical genus
  zero and retains all other vertex rotations verbatim (via dual corner insertion).
* `addParallelEdge_rotation`: duplicating any edge adjacent to a dart preserves numerical genus
  zero.
* `isPlanarGraph_splitVertex`: simple-graph corollary of `splitVertex_rotation` for vertex
  splitting in planar circuits (used by `Lemma fan-in`).
-/

public section

namespace Papers.arxiv_2509_11322

open Cslib.Complexity Cslib.Complexity.Graph Cslib.Complexity.Graph.RotationSystem Equiv

/-! ### 1. Triangular Grid Planarity via Straight-Line Polygonal Drawing -/

/-- Directed step relation on `M × N` grid coordinates: East `(0, +1)`, South `(+1, 0)`, or
South-East `(+1, +1)`. -/
def triGridStep (M N : ℕ) (u v : Fin (M * N)) : Prop :=
  0 < N ∧
  let r₁ := u.val / N; let c₁ := u.val % N
  let r₂ := v.val / N; let c₂ := v.val % N
  (r₂ = r₁ ∧ c₂ = c₁ + 1) ∨ (r₂ = r₁ + 1 ∧ c₂ = c₁) ∨ (r₂ = r₁ + 1 ∧ c₂ = c₁ + 1)

/-- The `M × N` triangular grid simple graph on `Fin (M * N)`, with vertex `(r, c)` encoded as
`r * N + c`, and undirected edges along horizontal, vertical, and `↘` diagonal steps. -/
def triGrid (M N : ℕ) : SimpleGraph (Fin (M * N)) where
  Adj u v := triGridStep M N u v ∨ triGridStep M N v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => by
    rcases h with ⟨_, h | h | h⟩ | ⟨_, h | h | h⟩ <;> omega⟩

lemma triGridStep_iff (M N : ℕ) (u v : Fin (M * N)) :
    triGridStep M N u v ↔
      0 < N ∧
      ((v.val / N = u.val / N ∧ v.val % N = u.val % N + 1) ∨
       (v.val / N = u.val / N + 1 ∧ v.val % N = u.val % N) ∨
       (v.val / N = u.val / N + 1 ∧ v.val % N = u.val % N + 1)) :=
  Iff.rfl

lemma triGrid_adj_iff (M N : ℕ) (u v : Fin (M * N)) :
    (triGrid M N).Adj u v ↔ triGridStep M N u v ∨ triGridStep M N v u :=
  Iff.rfl

lemma triGrid_adj_of_step {M N : ℕ} {u v : Fin (M * N)} (h : triGridStep M N u v) :
    (triGrid M N).Adj u v :=
  Or.inl h

/-- Auxiliary integer-grid straight-line non-intersection lemma: if two `triGrid` segments meet at
parameters `s, t ∈ [0, 1]` and at least one parameter is strictly interior (`∈ (0, 1)`), then the
two segments have the exact same ordered endpoints. -/
private lemma triGrid_segment_eq_of_interior_hit {c₁ r₁ dc₁ dr₁ c₂ r₂ dc₂ dr₂ : ℕ}
    (h1 : (dc₁ = 1 ∧ dr₁ = 0) ∨ (dc₁ = 0 ∧ dr₁ = 1) ∨ (dc₁ = 1 ∧ dr₁ = 1))
    (h2 : (dc₂ = 1 ∧ dr₂ = 0) ∨ (dc₂ = 0 ∧ dr₂ = 1) ∨ (dc₂ = 1 ∧ dr₂ = 1))
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hx : (c₁ : ℝ) + s * (dc₁ : ℝ) = (c₂ : ℝ) + t * (dc₂ : ℝ))
    (hy : (r₁ : ℝ) + s * (dr₁ : ℝ) = (r₂ : ℝ) + t * (dr₂ : ℝ))
    (hint : (0 < s ∧ s < 1) ∨ (0 < t ∧ t < 1)) :
    c₁ = c₂ ∧ r₁ = r₂ ∧ dc₁ = dc₂ ∧ dr₁ = dr₂ := by
  -- Helper: if `n + u = m` with `n, m : ℕ` and `0 < u < 1`, contradiction.
  have hnotInt : ∀ (a b : ℕ) (u : ℝ), 0 < u → u < 1 → (a : ℝ) + u ≠ (b : ℝ) := by
    intro a b u hu0 hu1 heq
    by_cases hab : b ≤ a
    · have : (b : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr hab
      linarith
    · have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (by omega : a + 1 ≤ b)
      linarith
  -- Helper: if `a + u = b + v` with `0 < u < 1` and `0 ≤ v ≤ 1`, then `a = b` and `u = v`.
  have hmatch : ∀ (a b : ℕ) (u v : ℝ), 0 < u → u < 1 → 0 ≤ v → v ≤ 1 →
      (a : ℝ) + u = (b : ℝ) + v → a = b ∧ u = v := by
    intro a b u v hu0 hu1 hv0 hv1 heq
    have hlt1 : a < b + 1 := by
      have : (a : ℝ) < (b : ℝ) + 1 := by linarith
      exact_mod_cast this
    have hlt2 : b < a + 1 := by
      have : (b : ℝ) < (a : ℝ) + 1 := by linarith
      exact_mod_cast this
    have hab : a = b := by omega
    subst hab
    exact ⟨rfl, by linarith⟩
  -- Symmetric helper when `0 < s < 1`.
  have hmain : ∀ {c₁ r₁ dc₁ dr₁ c₂ r₂ dc₂ dr₂ : ℕ}
      (_ : (dc₁ = 1 ∧ dr₁ = 0) ∨ (dc₁ = 0 ∧ dr₁ = 1) ∨ (dc₁ = 1 ∧ dr₁ = 1))
      (_ : (dc₂ = 1 ∧ dr₂ = 0) ∨ (dc₂ = 0 ∧ dr₂ = 1) ∨ (dc₂ = 1 ∧ dr₂ = 1))
      {s t : ℝ}, 0 < s → s < 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      (c₁ : ℝ) + s * (dc₁ : ℝ) = (c₂ : ℝ) + t * (dc₂ : ℝ) →
      (r₁ : ℝ) + s * (dr₁ : ℝ) = (r₂ : ℝ) + t * (dr₂ : ℝ) →
      c₁ = c₂ ∧ r₁ = r₂ ∧ dc₁ = dc₂ ∧ dr₁ = dr₂ := by
    intro c₁ r₁ dc₁ dr₁ c₂ r₂ dc₂ dr₂ h1 h2 s t hs0 hs1 ht hx hy
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- Segment 1 is horizontal: `x = c₁ + s` (non-int), `y = r₁` (int).
      simp only [Nat.cast_one, mul_one, Nat.cast_zero, mul_zero, add_zero] at hx hy
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [Nat.cast_one, mul_one, Nat.cast_zero, mul_zero, add_zero] at hx hy
        have hr : r₁ = r₂ := Nat.cast_inj.mp hy
        have ⟨hc, _⟩ := hmatch c₁ c₂ s t hs0 hs1 ht.1 ht.2 hx
        exact ⟨hc, hr, rfl, rfl⟩
      · simp only [Nat.cast_one, mul_one, Nat.cast_zero, mul_zero, add_zero] at hx hy
        exact absurd hx (hnotInt c₁ c₂ s hs0 hs1)
      · simp only [Nat.cast_one, mul_one] at hx hy
        have ⟨hc, hst⟩ := hmatch c₁ c₂ s t hs0 hs1 ht.1 ht.2 hx
        exact absurd hy.symm (hnotInt r₂ r₁ t (hst ▸ hs0) (hst ▸ hs1))
    · -- Segment 1 is vertical: `x = c₁` (int), `y = r₁ + s` (non-int).
      simp only [Nat.cast_one, mul_one, Nat.cast_zero, mul_zero, add_zero] at hx hy
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [Nat.cast_one, mul_one, Nat.cast_zero, mul_zero, add_zero] at hx hy
        exact absurd hy (hnotInt r₁ r₂ s hs0 hs1)
      · simp only [Nat.cast_one, mul_one, Nat.cast_zero, mul_zero, add_zero] at hx hy
        have hc : c₁ = c₂ := Nat.cast_inj.mp hx
        have ⟨hr, _⟩ := hmatch r₁ r₂ s t hs0 hs1 ht.1 ht.2 hy
        exact ⟨hc, hr, rfl, rfl⟩
      · simp only [Nat.cast_one, mul_one] at hx hy
        have ⟨hr, hst⟩ := hmatch r₁ r₂ s t hs0 hs1 ht.1 ht.2 hy
        exact absurd hx.symm (hnotInt c₂ c₁ t (hst ▸ hs0) (hst ▸ hs1))
    · -- Segment 1 is diagonal: both `x = c₁ + s` and `y = r₁ + s` are non-int.
      simp only [Nat.cast_one, mul_one] at hx hy
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [Nat.cast_one, mul_one, Nat.cast_zero, mul_zero, add_zero] at hx hy
        exact absurd hy (hnotInt r₁ r₂ s hs0 hs1)
      · simp only [Nat.cast_one, mul_one, Nat.cast_zero, mul_zero, add_zero] at hx hy
        exact absurd hx (hnotInt c₁ c₂ s hs0 hs1)
      · simp only [Nat.cast_one, mul_one] at hx hy
        have ⟨hc, _⟩ := hmatch c₁ c₂ s t hs0 hs1 ht.1 ht.2 hx
        have ⟨hr, _⟩ := hmatch r₁ r₂ s t hs0 hs1 ht.1 ht.2 hy
        exact ⟨hc, hr, rfl, rfl⟩
  rcases hint with ⟨hs0, hs1⟩ | ⟨ht0, ht1⟩
  · exact hmain h1 h2 hs0 hs1 ht hx hy
  · obtain ⟨hc, hr, hdc, hdr⟩ := hmain h2 h1 ht0 ht1 hs hx.symm hy.symm
    exact ⟨hc.symm, hr.symm, hdc.symm, hdr.symm⟩

/-- Every `M × N` triangular grid graph `triGrid M N` is planar, witnessed directly by a
straight-line polygonal embedding in `ℂ` placing `(r, c)` at `c + r * I`. -/
theorem isPlanarGraph_triGrid (M N : ℕ) : IsPlanarGraph (triGrid M N) := by
  classical
  let LG := toListedGraph (triGrid M N)
  by_cases hN : N = 0
  · subst hN
    refine (isPlanarGraph_iff_exists_rotationSystem (triGrid M 0)).mpr ?_
    have hLG_edges : LG.edges = [] := by
      have : ∀ e ∈ LG.edges, False := by
        intro e he
        obtain ⟨hu, _, _, _⟩ := (mem_toListedGraph_edges (triGrid M 0) e).mp he
        omega
      cases h : LG.edges with
      | nil => rfl
      | cons a _ => exact absurd (h ▸ List.mem_cons_self) (this a)
    let r0 : RotationSystem LG :=
      ⟨Equiv.refl _, fun d _ => Fin.elim0 (Fin.cast (by rw [hLG_edges]; rfl) d.1)⟩
    refine ⟨r0, ?_⟩
    rw [r0.numericalGenusZero_iff_component_cards (toListedGraph_endpoints_declared _)]
    intro d
    exact Fin.elim0 (Fin.cast (by rw [hLG_edges]; rfl) d.1)
  have hN_pos : 0 < N := Nat.pos_of_ne_zero hN
  let pt (v : ℕ) : ℂ := ((v % N : ℕ) : ℂ) + ((v / N : ℕ) : ℂ) * Complex.I
  have hpt_re (v : ℕ) : (pt v).re = (v % N : ℕ) := by simp [pt]
  have hpt_im (v : ℕ) : (pt v).im = (v / N : ℕ) := by simp [pt]
  have hpt_inj : Function.Injective pt := by
    intro u v h
    have hre : u % N = v % N := by simpa [hpt_re] using congrArg Complex.re h
    have him : u / N = v / N := by simpa [hpt_im] using congrArg Complex.im h
    rw [← Nat.div_add_mod u N, ← Nat.div_add_mod v N, hre, him]
  -- For every listed edge `e` of `LG`, its first endpoint `<` second endpoint, so it is a forward
  -- `triGridStep`!
  have hedge_step : ∀ e : Fin LG.edges.length,
      let u := Dart.vertex (G := LG) (e, false)
      let v := Dart.vertex (G := LG) (e, true)
      u < v ∧
      ((v % N = u % N + 1 ∧ v / N = u / N) ∨
       (v % N = u % N ∧ v / N = u / N + 1) ∨
       (v % N = u % N + 1 ∧ v / N = u / N + 1)) := by
    intro e
    have hmem : LG.edges[e.val] ∈ LG.edges := List.getElem_mem e.isLt
    obtain ⟨hu_lt, hv_lt, huv_lt, hadj⟩ := (mem_toListedGraph_edges (triGrid M N) _).mp hmem
    have huf : Dart.vertex (G := LG) (e, false) = LG.edges[e.val].1 := by
      rw [dart_vertex_false]
    have hvf : Dart.vertex (G := LG) (e, true) = LG.edges[e.val].2 := by
      rw [dart_vertex_true]
    dsimp only
    rw [huf, hvf]
    refine ⟨huv_lt, ?_⟩
    have hdir : ∀ (a b : ℕ), a < b →
        ((b / N = a / N ∧ b % N = a % N + 1) ∨ (b / N = a / N + 1 ∧ b % N = a % N) ∨
         (b / N = a / N + 1 ∧ b % N = a % N + 1)) →
        ((b % N = a % N + 1 ∧ b / N = a / N) ∨ (b % N = a % N ∧ b / N = a / N + 1) ∨
         (b % N = a % N + 1 ∧ b / N = a / N + 1)) := by
      intro a b _ h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
    rcases hadj with ⟨_, h⟩ | ⟨_, h⟩
    · exact hdir _ _ huv_lt h
    · exfalso
      have ha := Nat.div_add_mod LG.edges[e.val].1 N
      have hb := Nat.div_add_mod LG.edges[e.val].2 N
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
  have hedge_nodup : LG.edges.Nodup := toListedGraph_edges_nodup (triGrid M N)
  let D : PolygonalDrawing LG :=
    { vertex := pt
      route := fun e =>
        { bends := 0
          point := ![pt (Dart.vertex (G := LG) (e, false)),
                     pt (Dart.vertex (G := LG) (e, true))] }
      endpoint_eq := fun e b => by cases b <;> rfl }
  refine (isPlanarGraph_iff_exists_rotationSystem (triGrid M N)).mpr
    ((exists_numericalGenusZero_iff_exists_polygonalDrawing
      (toListedGraph_endpoints_declared (triGrid M N))).mpr ⟨D, ?_⟩)
  have hseg_eq : ∀ (e : Fin LG.edges.length) (i : Fin (D.route e).segments), i = 0 := by
    intro e i
    apply Fin.ext
    have hi : i.val < 1 := i.isLt
    change i.val = 0
    omega
  have heval : ∀ (e : Fin LG.edges.length) (i : Fin (D.route e).segments) (t : ℝ),
      (D.route e).eval i t =
        (1 - t) • pt (Dart.vertex (G := LG) (e, false)) +
        t • pt (Dart.vertex (G := LG) (e, true)) := by
    intro e i t
    rw [hseg_eq e i]
    simp [Cslib.Polygonal.Route.eval, D, AffineMap.lineMap_apply_module]
  have heval_re : ∀ (e : Fin LG.edges.length) (i : Fin (D.route e).segments) (t : ℝ),
      ((D.route e).eval i t).re =
        ((Dart.vertex (G := LG) (e, false) % N : ℕ) : ℝ) +
          t * (((Dart.vertex (G := LG) (e, true) % N : ℕ) : ℝ) -
               ((Dart.vertex (G := LG) (e, false) % N : ℕ) : ℝ)) := by
    intro e i t
    rw [heval, Complex.add_re, Complex.real_smul, Complex.real_smul,
      Complex.mul_re, Complex.mul_re]
    simp [hpt_re]
    ring
  have heval_im : ∀ (e : Fin LG.edges.length) (i : Fin (D.route e).segments) (t : ℝ),
      ((D.route e).eval i t).im =
        ((Dart.vertex (G := LG) (e, false) / N : ℕ) : ℝ) +
          t * (((Dart.vertex (G := LG) (e, true) / N : ℕ) : ℝ) -
               ((Dart.vertex (G := LG) (e, false) / N : ℕ) : ℝ)) := by
    intro e i t
    rw [heval, Complex.add_im, Complex.real_smul, Complex.real_smul,
      Complex.mul_im, Complex.mul_im]
    simp [hpt_im]
    ring
  constructor
  · -- `vertices_injective`
    intro u _ v _ h; exact hpt_inj h
  · -- `simple`
    intro e i j s t _ _ heq
    left
    rw [hseg_eq e i, hseg_eq e j] at heq ⊢
    simp only [Cslib.Polygonal.Route.position, Fin.val_zero, Nat.cast_zero, zero_add]
    have hre := congrArg Complex.re heq
    have him := congrArg Complex.im heq
    rw [heval_re, heval_re] at hre
    rw [heval_im, heval_im] at him
    rcases (hedge_step e).2 with ⟨hc, _⟩ | ⟨_, hr⟩ | ⟨hc, _⟩
    · rw [hc] at hre; push_cast at hre; linarith
    · rw [hr] at him; push_cast at him; linarith
    · rw [hc] at hre; push_cast at hre; linarith
  · -- `vertex_contacts`
    intro e i t ht v _ heq
    rw [hseg_eq e i] at heq ⊢
    have hre := congrArg Complex.re heq
    have him := congrArg Complex.im heq
    rw [heval_re, hpt_re] at hre
    rw [heval_im, hpt_im] at him
    have ht01 : t = 0 ∨ t = 1 := by
      by_contra hne
      push Not at hne
      have ht0 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hne.1)
      have ht1 : t < 1 := lt_of_le_of_ne ht.2 hne.2
      have hnotInt : ∀ (a b : ℕ), (a : ℝ) + t ≠ (b : ℝ) := fun a b h => by
        by_cases hab : b ≤ a
        · have : (b : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr hab; linarith
        · have hab1 : a + 1 ≤ b := by omega
          have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab1
          linarith
      rcases (hedge_step e).2 with ⟨hc, _⟩ | ⟨_, hr⟩ | ⟨hc, _⟩
      · rw [hc] at hre; push_cast at hre
        exact hnotInt (Dart.vertex (G := LG) (e, false) % N) (v % N) (by linarith)
      · rw [hr] at him; push_cast at him
        exact hnotInt (Dart.vertex (G := LG) (e, false) / N) (v / N) (by linarith)
      · rw [hc] at hre; push_cast at hre
        exact hnotInt (Dart.vertex (G := LG) (e, false) % N) (v % N) (by linarith)
    rcases ht01 with rfl | rfl
    · refine ⟨false, ?_, hpt_inj (by simpa [heval] using heq)⟩
      simp [Cslib.Polygonal.Route.AtEnd, Cslib.Polygonal.Route.position, D]
    · refine ⟨true, ?_, hpt_inj (by simpa [heval] using heq)⟩
      simp [Cslib.Polygonal.Route.AtEnd, Cslib.Polygonal.Route.position,
        Cslib.Polygonal.Route.segments, D]
  · -- `edge_contacts`
    intro e f hef i j s t hs ht heq
    rw [hseg_eq e i, hseg_eq f j] at heq ⊢
    have hbd : (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) := by
      by_contra hnot
      have hint : (0 < s ∧ s < 1) ∨ (0 < t ∧ t < 1) := by
        by_cases hs0 : s = 0
        · by_cases ht0 : t = 0
          · exact absurd ⟨Or.inl hs0, Or.inl ht0⟩ hnot
          · by_cases ht1 : t = 1
            · exact absurd ⟨Or.inl hs0, Or.inr ht1⟩ hnot
            · exact Or.inr ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
        · by_cases hs1 : s = 1
          · by_cases ht0 : t = 0
            · exact absurd ⟨Or.inr hs1, Or.inl ht0⟩ hnot
            · by_cases ht1 : t = 1
              · exact absurd ⟨Or.inr hs1, Or.inr ht1⟩ hnot
              · exact Or.inr ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
          · exact Or.inl ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩
      have hre := congrArg Complex.re heq
      have him := congrArg Complex.im heq
      rw [heval_re, heval_re] at hre
      rw [heval_im, heval_im] at him
      let dc₁ := Dart.vertex (G := LG) (e, true) % N - Dart.vertex (G := LG) (e, false) % N
      let dr₁ := Dart.vertex (G := LG) (e, true) / N - Dart.vertex (G := LG) (e, false) / N
      let dc₂ := Dart.vertex (G := LG) (f, true) % N - Dart.vertex (G := LG) (f, false) % N
      let dr₂ := Dart.vertex (G := LG) (f, true) / N - Dart.vertex (G := LG) (f, false) / N
      have hstep1 : (dc₁ = 1 ∧ dr₁ = 0) ∨ (dc₁ = 0 ∧ dr₁ = 1) ∨ (dc₁ = 1 ∧ dr₁ = 1) := by
        rcases (hedge_step e).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp [dc₁, dr₁] <;> omega
      have hstep2 : (dc₂ = 1 ∧ dr₂ = 0) ∨ (dc₂ = 0 ∧ dr₂ = 1) ∨ (dc₂ = 1 ∧ dr₂ = 1) := by
        rcases (hedge_step f).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp [dc₂, dr₂] <;> omega
      have hre' : ((Dart.vertex (G := LG) (e, false) % N : ℕ) : ℝ) + s * (dc₁ : ℝ) =
          ((Dart.vertex (G := LG) (f, false) % N : ℕ) : ℝ) + t * (dc₂ : ℝ) := by
        have hle1 : Dart.vertex (G := LG) (e, false) % N ≤ Dart.vertex (G := LG) (e, true) % N := by
          rcases (hedge_step e).2 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
        have hle2 : Dart.vertex (G := LG) (f, false) % N ≤ Dart.vertex (G := LG) (f, true) % N := by
          rcases (hedge_step f).2 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
        dsimp [dc₁, dc₂]
        rw [Nat.cast_sub hle1, Nat.cast_sub hle2]
        exact hre
      have him' : ((Dart.vertex (G := LG) (e, false) / N : ℕ) : ℝ) + s * (dr₁ : ℝ) =
          ((Dart.vertex (G := LG) (f, false) / N : ℕ) : ℝ) + t * (dr₂ : ℝ) := by
        have hle1 : Dart.vertex (G := LG) (e, false) / N ≤ Dart.vertex (G := LG) (e, true) / N := by
          rcases (hedge_step e).2 with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
        have hle2 : Dart.vertex (G := LG) (f, false) / N ≤ Dart.vertex (G := LG) (f, true) / N := by
          rcases (hedge_step f).2 with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
        dsimp [dr₁, dr₂]
        rw [Nat.cast_sub hle1, Nat.cast_sub hle2]
        exact him
      obtain ⟨hc, hr, hdc, hdr⟩ :=
        triGrid_segment_eq_of_interior_hit hstep1 hstep2 hs ht hre' him' hint
      have hu_eq : Dart.vertex (G := LG) (e, false) = Dart.vertex (G := LG) (f, false) := by
        rw [← Nat.div_add_mod (Dart.vertex (G := LG) (e, false)) N,
          ← Nat.div_add_mod (Dart.vertex (G := LG) (f, false)) N, hc, hr]
      have hv_eq : Dart.vertex (G := LG) (e, true) = Dart.vertex (G := LG) (f, true) := by
        have hle1c :
            Dart.vertex (G := LG) (e, false) % N ≤ Dart.vertex (G := LG) (e, true) % N := by
          rcases (hedge_step e).2 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
        have hle2c :
            Dart.vertex (G := LG) (f, false) % N ≤ Dart.vertex (G := LG) (f, true) % N := by
          rcases (hedge_step f).2 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
        have hle1r :
            Dart.vertex (G := LG) (e, false) / N ≤ Dart.vertex (G := LG) (e, true) / N := by
          rcases (hedge_step e).2 with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
        have hle2r :
            Dart.vertex (G := LG) (f, false) / N ≤ Dart.vertex (G := LG) (f, true) / N := by
          rcases (hedge_step f).2 with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
        dsimp [dc₁, dc₂, dr₁, dr₂] at hdc hdr
        have hc2 : Dart.vertex (G := LG) (e, true) % N = Dart.vertex (G := LG) (f, true) % N := by
          omega
        have hr2 : Dart.vertex (G := LG) (e, true) / N = Dart.vertex (G := LG) (f, true) / N := by
          omega
        rw [← Nat.div_add_mod (Dart.vertex (G := LG) (e, true)) N,
          ← Nat.div_add_mod (Dart.vertex (G := LG) (f, true)) N, hc2, hr2]
      have hpair : LG.edges[e.val] = LG.edges[f.val] := by
        apply Prod.ext
        · rwa [← dart_vertex_false e, ← dart_vertex_false f]
        · rwa [← dart_vertex_true e, ← dart_vertex_true f]
      exact hef (Fin.ext ((List.Nodup.getElem_inj_iff hedge_nodup).mp hpair))
    rcases hbd with ⟨rfl | rfl, rfl | rfl⟩
    · refine ⟨false, false, ?_, ?_, hpt_inj (by simpa [heval] using heq)⟩ <;>
        simp [Cslib.Polygonal.Route.AtEnd, Cslib.Polygonal.Route.position, D]
    · refine ⟨false, true, ?_, ?_, hpt_inj (by simpa [heval] using heq)⟩ <;>
        simp [Cslib.Polygonal.Route.AtEnd, Cslib.Polygonal.Route.position,
          Cslib.Polygonal.Route.segments, D]
    · refine ⟨true, false, ?_, ?_, hpt_inj (by simpa [heval] using heq)⟩ <;>
        simp [Cslib.Polygonal.Route.AtEnd, Cslib.Polygonal.Route.position,
          Cslib.Polygonal.Route.segments, D]
    · refine ⟨true, true, ?_, ?_, hpt_inj (by simpa [heval] using heq)⟩ <;>
        simp [Cslib.Polygonal.Route.AtEnd, Cslib.Polygonal.Route.position,
          Cslib.Polygonal.Route.segments, D]

/-! ### 2. Planar Vertex Splitting via Dual Corner Insertion -/

/-- Splitting a vertex `v` of a genus-zero rotation system along a proper cyclic dart interval
`[a, ..., b]` (`a.vertex = b.vertex`, `r.rotate b ≠ a`) into `v` (carrying the complement) and a
fresh vertex `w` (carrying `[a, ..., b]`), joined by a new edge `(v, w)`, preserves numerical genus
zero and retains the exact cyclic order on every vertex. -/
theorem splitVertex_rotation {G : Graph} (r : RotationSystem G)
    (hG : ∀ u ∈ G.incidenceVertices, u ∈ G.vertices) (hr : r.NumericalGenusZero)
    (a b : Dart G) (hab : a.vertex = b.vertex) (hproper : r.rotate b ≠ a)
    (w : ℕ) (hw_fresh : w ∉ G.vertices) :
    let selected (d : Dart G) : Prop :=
      d.vertex = a.vertex ∧ r.rotationDistance a d ≤ r.rotationDistance a b
    ∃ (H : Graph) (rH : RotationSystem H) (e : Dart G ≃ {d : Dart H // d.1.val < G.edges.length})
      (hHlen : H.edges.length = G.edges.length + 1),
      H.vertices = w :: G.vertices ∧
      (∀ u ∈ H.incidenceVertices, u ∈ H.vertices) ∧
      rH.NumericalGenusZero ∧
      (∀ d : Dart G, (e d).val.reverse = (e d.reverse).val) ∧
      (∀ d : Dart G, (e d).val.vertex = if selected d then w else d.vertex) ∧
      Dart.vertex (G := H) (⟨G.edges.length, by omega⟩, false) = a.vertex ∧
      Dart.vertex (G := H) (⟨G.edges.length, by omega⟩, true) = w ∧
      (∀ d : Dart G, d ≠ b → d ≠ r.rotate.symm a →
        rH.rotate (e d).val = (e (r.rotate d)).val) ∧
      rH.rotate (e b).val = (⟨G.edges.length, by omega⟩, true) ∧
      rH.rotate (⟨G.edges.length, by omega⟩, true) = (e a).val ∧
      rH.rotate (e (r.rotate.symm a)).val = (⟨G.edges.length, by omega⟩, false) ∧
      rH.rotate (⟨G.edges.length, by omega⟩, false) = (e (r.rotate b)).val := by
  classical
  let selected (d : Dart G) : Prop :=
    d.vertex = a.vertex ∧ r.rotationDistance a d ≤ r.rotationDistance a b
  let c : Dart G := r.rotate.symm a
  have hca : r.rotate c = a := r.rotate.apply_symm_apply a
  have hc_v : a.vertex = c.vertex := hca ▸ r.vertex_rotate c
  have hnext_dist := r.rotationDistance_rotate_of_ne a b hab hproper
  have hlast_dist := r.rotationDistance_of_rotate_eq a c hc_v hca
  have hper := r.rotationDistance_lt_period (hab.trans (r.vertex_rotate b).symm)
  have hb_sel : selected b := ⟨hab.symm, le_rfl⟩
  have ha_sel : selected a :=
    ⟨rfl, le_trans (r.rotationDistance_le rfl (by simp)) (Nat.zero_le _)⟩
  have hc_nsel : ¬ selected c := fun ⟨_, h⟩ => by omega
  have hrb_nsel : ¬ selected (r.rotate b) := fun ⟨_, h⟩ => by omega
  have hbc_ne : b ≠ c := fun h => hc_nsel (h ▸ hb_sel)
  -- Step 1: Dualize `r` to `rD`, insert the cofacial dual edge between `a.reverse` and
  -- `(r.rotate b).reverse`, then dualize back to `r2`!
  let rD := r.dualRotation
  have hrD : rD.NumericalGenusZero := (r.numericalGenusZero_dual_iff hG).mpr hr
  have hGD : ∀ u ∈ r.dualGraph.incidenceVertices, u ∈ r.dualGraph.vertices :=
    r.dualGraph_endpoints_declared
  let hD : Dart r.dualGraph := r.dualDartEquiv a.reverse
  let kD : Dart r.dualGraph := r.dualDartEquiv (r.rotate b).reverse
  have hD_cofacial : rD.faceNext.SameCycle hD kD := by
    rw [r.dual_sameFace_iff]
    simp only [Dart.reverse_reverse, r.vertex_rotate, hab]
  have hD_ne_kD : hD ≠ kD := fun h =>
    hproper (((Dart.reversal G).injective (r.dualDartEquiv.injective h)).symm)
  let rD' := rD.insertEdge hD kD
  have hrD' : rD'.NumericalGenusZero :=
    rD.numericalGenusZero_insertEdge hGD hrD hD kD hD_cofacial
  have hGD' : ∀ u ∈ (cornerGraph hD kD).incidenceVertices, u ∈ (cornerGraph hD kD).vertices :=
    cornerGraph_endpoints_declared hD kD hGD
  let r2 := rD'.dualRotation
  have hr2 : r2.NumericalGenusZero := (rD'.numericalGenusZero_dual_iff hGD').mpr hrD'
  have hG2 : ∀ u ∈ rD'.dualGraph.incidenceVertices, u ∈ rD'.dualGraph.vertices :=
    rD'.dualGraph_endpoints_declared
  -- Step 2: Explicit dart equivalence `φ : Option (Option (Dart G)) ≃ Dart rD'.dualGraph`
  -- transporting `some (some d)` to the reversed dart of `d` in `r2`, `some none` to
  -- `(last, false)` (at `v`), and `none` to `(last, true)` (at `w`), so `φ` commutes with reversal!
  have hlen2 : rD'.dualGraph.edges.length = G.edges.length + 1 := by
    rw [RotationSystem.dualGraph_length]
    simp [cornerGraph, RotationSystem.dualGraph_length]
  -- Define target graph `H` directly with edges relabeled and `(a.vertex, w)` appended!
  let newEnd (d : Dart G) : ℕ := if selected d then w else d.vertex
  let H : Graph :=
    ⟨w :: G.vertices,
      (List.ofFn fun i : Fin G.edges.length => (newEnd (i, false), newEnd (i, true))) ++
        [(a.vertex, w)]⟩
  have hH_len : H.edges.length = G.edges.length + 1 := by simp [H]
  have hH_decl : ∀ u ∈ H.incidenceVertices, u ∈ H.vertices := by
    intro u hu
    simp only [H, Graph.incidenceVertices, List.flatMap_append, List.mem_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hu
    rcases hu with h1 | (rfl | rfl)
    · obtain ⟨pair, hp, hup⟩ := List.mem_flatMap.mp h1
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hup
      rcases hup with rfl | rfl
      · dsimp only [newEnd]; split_ifs
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (vertex_mem hG (i, false))
      · dsimp only [newEnd]; split_ifs
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (vertex_mem hG (i, true))
    · exact List.mem_cons_of_mem _ (vertex_mem hG a)
    · exact List.mem_cons_self
  -- Coordinate equivalence `D2 : Dart rD'.dualGraph ≃ Option (Option (Dart G))` where we apply
  -- reversal on the old darts so that `rD.faceNext` conjugates directly to `r.rotate`!
  let revOpt : Option (Option (Dart G)) ≃ Option (Option (Dart G)) :=
    { toFun := fun
        | none => none
        | some none => some none
        | some (some d) => some (some d.reverse)
      invFun := fun
        | none => none
        | some none => some none
        | some (some d) => some (some d.reverse)
      left_inv := fun | none => rfl | some none => rfl | some (some d) => by simp
      right_inv := fun | none => rfl | some none => rfl | some (some d) => by simp }
  let oldOptEquiv : Dart rD'.dualGraph ≃ Option (Option (Dart G)) :=
    rD'.dualDartEquiv.symm.trans
      ((cornerDartEquiv hD kD).trans
        (Equiv.optionCongr (Equiv.optionCongr r.dualDartEquiv.symm)))
  -- Map `Option (Option (Dart G))` to `Dart H` via `appendedDartEquiv`!
  let optToH : Option (Option (Dart G)) ≃ Dart H :=
    (appendedDartEquiv G.edges.length).symm.trans
      (Equiv.prodCongr (finCongr hH_len.symm) (Equiv.refl Bool))
  -- Wait: check reversal compatibility between `Dart rD'.dualGraph` and `Dart H`!
  -- In `rD'.dualGraph`: `oldOptEquiv d.reverse` reverses old darts and swaps `some none ↔ none`!
  -- Wait: `revOpt (oldOptEquiv d)` has `some (some d_orig)` where `d_orig = (old dart).reverse`.
  -- So `revOpt ∘ oldOptEquiv` sends `(e, b)` of `rD'.dualGraph` to:
  --   * old edge `i`: `some (some (i, !b))` → `optToH` sends it to `(i, !b)` in `H`!
  --   * new edge `last, false` (`some none`): `optToH` sends it to `(last, false)` in `H`!
  --   * new edge `last, true` (`none`): `optToH` sends it to `(last, true)` in `H`!
  -- Let's check reversal on `ψ := (oldOptEquiv.trans revOpt).trans optToH`!
  -- For old dart `(i, b)` in `rD'.dualGraph`:
  --   `ψ (i, b) = (i, !b)`, `ψ (i, !b) = (i, b) = (ψ (i, b)).reverse`!
  -- For new dart `(last, false)` in `rD'.dualGraph` (`oldOptEquiv = some none`):
  --   `ψ (last, false) = (last, false)`, `ψ (last, true) = (last, true)`.
  -- SO `ψ : Dart rD'.dualGraph ≃ Dart H` COMMUTES WITH REVERSAL ON EVERY DART!!
  let ψ : Dart rD'.dualGraph ≃ Dart H := (oldOptEquiv.trans revOpt).trans optToH
  have hψ_rev : ∀ d : Dart rD'.dualGraph, ψ d.reverse = (ψ d).reverse := by
    intro d
    obtain ⟨z, rfl⟩ := oldOptEquiv.symm.surjective d
    have hrev_old : oldOptEquiv (oldOptEquiv.symm z).reverse = match z with
        | none => some none
        | some none => none
        | some (some g) => some (some g.reverse) := by
      let y : Dart (cornerGraph hD kD) := rD'.dualDartEquiv.symm (oldOptEquiv.symm z)
      have hy_val : oldOptEquiv (oldOptEquiv.symm z).reverse =
          r.dualDartEquiv.symm.optionCongr.optionCongr (cornerDartEquiv hD kD y.reverse) := by
        simp only [oldOptEquiv, y, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm,
          ← RotationSystem.dualDartEquiv_reverse, Equiv.symm_apply_apply]
      have hy_eq : cornerDartEquiv hD kD y = r.dualDartEquiv.optionCongr.optionCongr z := by
        simp only [y, oldOptEquiv, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.optionCongr_symm,
          Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      rw [hy_val, cornerDartEquiv_reverse hD kD y, hy_eq]
      rcases z with _ | _ | g
      · rfl
      · rfl
      · change Option.map (Option.map r.dualDartEquiv.symm)
          (Option.map (Option.map (Dart.reversal r.dualGraph))
            (swap (some none) none (some (some (r.dualDartEquiv g))))) = some (some g.reverse)
        rw [swap_apply_of_ne_of_ne (by simp) (by simp)]
        simp only [Option.map_some, Dart.reversal, Equiv.coe_fn_mk]
        rw [← RotationSystem.dualDartEquiv_reverse, Equiv.symm_apply_apply]
    simp only [ψ, Equiv.trans_apply, Equiv.apply_symm_apply, hrev_old]
    rcases z with _ | _ | ⟨i, s⟩
    · rfl
    · rfl
    · cases s <;> rfl
  -- Compute the exact conjugated rotation `f_rot := (oldOptEquiv.trans revOpt).permCongr
  -- r2.rotate` on `Option (Option (Dart G))`!
  let f_rot : Perm (Option (Option (Dart G))) := (oldOptEquiv.trans revOpt).permCongr r2.rotate
  have hf_rot_apply : ∀ z : Option (Option (Dart G)),
      f_rot z = match z with
        | none => some (some a)
        | some none => some (some (r.rotate b))
        | some (some d) =>
            if d = b then none
            else if d = c then some none
            else some (some (r.rotate d)) := by
    have hstep : ∀ w' : Option (Option (Dart G)),
        oldOptEquiv (r2.rotate (oldOptEquiv.symm w')) =
          (Equiv.optionCongr (Equiv.optionCongr r.dualDartEquiv.symm))
            (Equiv.Perm.CycleSurgery.splice rD.faceNext hD kD
              ((Equiv.optionCongr (Equiv.optionCongr r.dualDartEquiv)) w')) := by
      intro w'
      have harg : oldOptEquiv.symm w' =
          rD'.dualDartEquiv ((cornerDartEquiv hD kD).symm
            ((Equiv.optionCongr (Equiv.optionCongr r.dualDartEquiv)) w')) := by
        simp only [oldOptEquiv, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.optionCongr_symm]
      rw [harg]
      have h1 := rD'.dualRotation_rotate
        ((cornerDartEquiv hD kD).symm ((Equiv.optionCongr (Equiv.optionCongr r.dualDartEquiv)) w'))
      have h2 := congrArg (fun p => p ((Equiv.optionCongr (Equiv.optionCongr r.dualDartEquiv)) w'))
        (rD.faceNext_insertEdge hD kD)
      simp only [Equiv.permCongr_apply] at h2
      change r.dualDartEquiv.symm.optionCongr.optionCongr
        ((cornerDartEquiv hD kD) (rD'.dualDartEquiv.symm (rD'.dualRotation.rotate _))) = _
      rw [h1, Equiv.symm_apply_apply, h2]
    intro z
    change revOpt (oldOptEquiv (r2.rotate (oldOptEquiv.symm (revOpt.symm z)))) = _
    rw [hstep (revOpt.symm z)]
    rcases z with _ | _ | d
    · -- `z = none`: `splice` maps `none ↦ some (some hD)`.
      have hsp : Equiv.Perm.CycleSurgery.splice rD.faceNext hD kD none = some (some hD) := by
        simp [Equiv.Perm.CycleSurgery.splice, swap_apply_def, hD_ne_kD]
      change revOpt (r.dualDartEquiv.symm.optionCongr.optionCongr
        (Equiv.Perm.CycleSurgery.splice rD.faceNext hD kD none)) = some (some a)
      rw [hsp]
      change revOpt (some (some (r.dualDartEquiv.symm hD))) = some (some a)
      dsimp only [hD]
      rw [Equiv.symm_apply_apply]
      simp [revOpt]
    · -- `z = some none`: `splice` maps `some none ↦ some (some kD)`.
      have hsp : Equiv.Perm.CycleSurgery.splice rD.faceNext hD kD (some none) = some (some kD) := by
        simp [Equiv.Perm.CycleSurgery.splice, swap_apply_def]
      change revOpt (r.dualDartEquiv.symm.optionCongr.optionCongr
        (Equiv.Perm.CycleSurgery.splice rD.faceNext hD kD (some none))) = some (some (r.rotate b))
      rw [hsp]
      change revOpt (some (some (r.dualDartEquiv.symm kD))) = some (some (r.rotate b))
      dsimp only [kD]
      rw [Equiv.symm_apply_apply]
      simp [revOpt]
    · -- `z = some (some d)`
      have hfn : rD.faceNext (r.dualDartEquiv d.reverse) =
          r.dualDartEquiv (r.rotate d).reverse := by
        simpa only [Dart.reverse_reverse] using r.dualRotation_faceNext d.reverse
      have hsp : Equiv.Perm.CycleSurgery.splice rD.faceNext hD kD
          (some (some (r.dualDartEquiv d.reverse))) =
          if d = b then none
          else if d = c then some none
          else some (some (r.dualDartEquiv (r.rotate d).reverse)) := by
        have h1 : (r.dualDartEquiv (r.rotate d).reverse = hD) ↔ d = c := by
          constructor
          · intro h
            have := (Dart.reversal G).injective (r.dualDartEquiv.injective h)
            exact r.rotate.injective (this.trans hca.symm)
          · rintro rfl; simp [hD, hca]
        have h2 : (r.dualDartEquiv (r.rotate d).reverse = kD) ↔ d = b := by
          constructor
          · intro h
            have := (Dart.reversal G).injective (r.dualDartEquiv.injective h)
            exact r.rotate.injective this
          · rintro rfl; rfl
        have hpre : Equiv.Perm.CycleSurgery.splice rD.faceNext hD kD
            (some (some (r.dualDartEquiv d.reverse))) =
            swap (some (some kD)) none
              (swap (some (some hD)) (some none)
                (some (some (r.dualDartEquiv (r.rotate d).reverse)))) := by
          change swap (some (some kD)) none
            (swap (some (some hD)) (some none)
              (Option.map (Option.map rD.faceNext)
                (swap (some none) none (some (some (r.dualDartEquiv d.reverse)))))) = _
          have hsw : (swap (some none) none : Perm (Option (Option (Dart r.dualGraph))))
              (some (some (r.dualDartEquiv d.reverse))) =
              some (some (r.dualDartEquiv d.reverse)) :=
            swap_apply_of_ne_of_ne (by simp) (by simp)
          rw [hsw]
          simp only [Option.map_some, hfn]
        rw [hpre]
        by_cases hdb : d = b
        · have hdc : d ≠ c := fun h => hbc_ne (hdb.symm.trans h)
          have hk_eq : r.dualDartEquiv (r.rotate d).reverse = kD := h2.mpr hdb
          have hh_ne : r.dualDartEquiv (r.rotate d).reverse ≠ hD := mt h1.mp hdc
          rw [ite_eq_left hdb,
            swap_apply_of_ne_of_ne (fun h => hh_ne (Option.some.inj (Option.some.inj h)))
              (by simp),
            hk_eq, swap_apply_left]
        · by_cases hdc : d = c
          · have hh_eq : r.dualDartEquiv (r.rotate d).reverse = hD := h1.mpr hdc
            rw [ite_eq_right hdb, ite_eq_left hdc, hh_eq, swap_apply_left,
              swap_apply_of_ne_of_ne (by simp) (by simp)]
          · have hh_ne : r.dualDartEquiv (r.rotate d).reverse ≠ hD := mt h1.mp hdc
            have hk_ne : r.dualDartEquiv (r.rotate d).reverse ≠ kD := mt h2.mp hdb
            rw [ite_eq_right hdb, ite_eq_right hdc,
              swap_apply_of_ne_of_ne (fun h => hh_ne (Option.some.inj (Option.some.inj h)))
                (by simp),
              swap_apply_of_ne_of_ne (fun h => hk_ne (Option.some.inj (Option.some.inj h)))
                (by simp)]
      change revOpt (r.dualDartEquiv.symm.optionCongr.optionCongr
        (Equiv.Perm.CycleSurgery.splice rD.faceNext hD kD
          (some (some (r.dualDartEquiv d.reverse))))) = _
      rw [hsp]
      dsimp only
      by_cases hdb : d = b
      · rw [ite_eq_left hdb, ite_eq_left hdb]; rfl
      · by_cases hdc : d = c
        · rw [ite_eq_right hdb, ite_eq_left hdc, ite_eq_right hdb, ite_eq_left hdc]; rfl
        · rw [ite_eq_right hdb, ite_eq_right hdc, ite_eq_right hdb, ite_eq_right hdc]
          change revOpt (some (some (r.dualDartEquiv.symm (r.dualDartEquiv (r.rotate d).reverse))))
            = some (some (r.rotate d))
          rw [Equiv.symm_apply_apply]
          simp [revOpt]
  -- Compute the vertex of `optToH z` in `H`!
  have hvertex_optToH : ∀ z : Option (Option (Dart G)),
      (optToH z).vertex = match z with
        | none => w
        | some none => a.vertex
        | some (some d) => newEnd d := by
    intro z
    rcases z with _ | _ | ⟨i, s⟩
    · change ((List.ofFn (fun i : Fin G.edges.length => (newEnd (i, false), newEnd (i, true))) ++
        [(a.vertex, w)]).getD G.edges.length (0, 0)).2 = w
      simp
    · change ((List.ofFn (fun i : Fin G.edges.length => (newEnd (i, false), newEnd (i, true))) ++
        [(a.vertex, w)]).getD G.edges.length (0, 0)).1 = a.vertex
      simp
    · have hi : i.val < H.edges.length := by rw [hH_len]; exact Nat.lt_succ_of_lt i.isLt
      have hget : H.edges.getD i.val (0, 0) = (newEnd (i, false), newEnd (i, true)) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        dsimp only [H]
        rw [List.getElem_append_left (by simp [i.isLt]), List.getElem_ofFn]
      cases s
      · change (H.edges.getD i.val (0, 0)).1 = newEnd (i, false)
        rw [hget]
      · change (H.edges.getD i.val (0, 0)).2 = newEnd (i, true)
        rw [hget]
  -- Verify `ψ` preserves vertex equality (`SameCycle f_rot ↔ vertex eq in H`)!
  have hsameCycle_frot : ∀ x y : Option (Option (Dart G)),
      f_rot.SameCycle x y ↔ (optToH x).vertex = (optToH y).vertex := by
    -- Express `f_rot` orbits via invariant vertex label `(optToH ·).vertex`:
    have hv_inv : ∀ z : Option (Option (Dart G)),
        (optToH (f_rot z)).vertex = (optToH z).vertex := by
      intro z
      rw [hf_rot_apply]
      rcases z with _ | _ | d
      · simp [hvertex_optToH, newEnd, ha_sel]
      · simp [hvertex_optToH, newEnd, hrb_nsel, r.vertex_rotate, hab]
      · by_cases hdb : d = b
        · subst hdb; simp [hvertex_optToH, newEnd, hb_sel]
        · by_cases hdc : d = c
          · subst hdc; simp [hdb, hvertex_optToH, newEnd, hc_nsel, hc_v]
          · simp only [hdb, hdc, ↓reduceIte, hvertex_optToH, newEnd]
            by_cases hdv : d.vertex = a.vertex
            · have hdist := r.rotationDistance_rotate_of_ne a d hdv.symm fun h =>
                hdc (r.rotate.injective (h.trans hca.symm))
              have hdiff : r.rotationDistance a d ≠ r.rotationDistance a b := fun h =>
                hdb ((r.pow_rotationDistance a d hdv.symm).symm.trans
                  (h ▸ r.pow_rotationDistance a b hab))
              have hsel_iff : selected (r.rotate d) ↔ selected d := by
                simp only [selected, r.vertex_rotate, hdv, true_and, hdist]; omega
              by_cases hs : selected d
              · rw [ite_eq_left (hsel_iff.mpr hs), ite_eq_left hs]
              · rw [ite_eq_right (mt hsel_iff.mp hs), ite_eq_right hs, r.vertex_rotate]
            · have h1 : ¬ selected d := fun h => hdv h.1
              have h2 : ¬ selected (r.rotate d) := fun h => hdv ((r.vertex_rotate d).symm.trans h.1)
              rw [ite_eq_right h2, ite_eq_right h1, r.vertex_rotate]
    have hfwd : ∀ x y, f_rot.SameCycle x y → (optToH x).vertex = (optToH y).vertex := by
      intro x y hxy
      obtain ⟨k, rfl⟩ := hxy.exists_nat_pow_eq
      clear hxy
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, hv_inv, ih]
    -- Conversely, verify every fiber of `(optToH ·).vertex` lies in one `f_rot` cycle!
    have hnone_to_a : f_rot.SameCycle none (some (some a)) :=
      ⟨1, by simpa using hf_rot_apply none⟩
    have hsnone_to_rb : f_rot.SameCycle (some none) (some (some (r.rotate b))) :=
      ⟨1, by simpa using hf_rot_apply (some none)⟩
    have hwalk_sel : ∀ (k : ℕ), k ≤ r.rotationDistance a b →
        f_rot.SameCycle (some (some a)) (some (some ((r.rotate ^ k) a))) := by
      intro k hk
      induction k with
      | zero => exact .rfl
      | succ k ih =>
        have hk_lt : k < r.rotationDistance a b := by omega
        have hstep_d : f_rot (some (some ((r.rotate ^ k) a))) =
            some (some ((r.rotate ^ (k + 1)) a)) := by
          rw [hf_rot_apply]
          have hneb : (r.rotate ^ k) a ≠ b := by
            intro h
            have hle := r.rotationDistance_le hab h
            omega
          have hnec : (r.rotate ^ k) a ≠ c := by
            intro h
            have hle := r.rotationDistance_le hc_v h
            omega
          simp [hneb, hnec, pow_succ']
        exact (ih (by omega)).trans ⟨1, by simpa using hstep_d⟩
    have hwalk_unsel : ∀ (k : ℕ), r.rotationDistance a b + 1 + k <
        Function.minimalPeriod r.rotate a →
        f_rot.SameCycle (some (some (r.rotate b)))
          (some (some ((r.rotate ^ (r.rotationDistance a b + 1 + k)) a))) := by
      intro k hk
      induction k with
      | zero =>
        have heq : (r.rotate ^ (r.rotationDistance a b + 1 + 0)) a = r.rotate b := by
          rw [Nat.add_zero, pow_succ', Equiv.Perm.mul_apply, r.pow_rotationDistance a b hab]
        rw [heq]
      | succ k ih =>
        have hstep_d : f_rot (some (some ((r.rotate ^ (r.rotationDistance a b + 1 + k)) a))) =
            some (some ((r.rotate ^ (r.rotationDistance a b + 1 + (k + 1))) a)) := by
          rw [hf_rot_apply]
          have hneb : (r.rotate ^ (r.rotationDistance a b + 1 + k)) a ≠ b := by
            intro h
            have h1 := r.pow_rotationDistance a b hab
            have hmod : (r.rotate ^ (r.rotationDistance a b + 1 + k)) a =
                (r.rotate ^ r.rotationDistance a b) a := h.trans h1.symm
            have hper_pt : Function.IsPeriodicPt r.rotate (k + 1) a := by
              rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow]
              apply (r.rotate ^ r.rotationDistance a b).injective
              rw [← Equiv.Perm.mul_apply, ← pow_add,
                show r.rotationDistance a b + (k + 1) = r.rotationDistance a b + 1 + k by omega]
              exact hmod
            have := hper_pt.minimalPeriod_le (Nat.succ_pos k)
            omega
          have hnec : (r.rotate ^ (r.rotationDistance a b + 1 + k)) a ≠ c := by
            intro h
            have h1 := r.pow_rotationDistance a c hc_v
            have hmod : (r.rotate ^ (r.rotationDistance a b + 1 + k)) a =
                (r.rotate ^ r.rotationDistance a c) a := h.trans h1.symm
            have hlt : r.rotationDistance a b + 1 + k < r.rotationDistance a c := by omega
            have hper_pt : Function.IsPeriodicPt r.rotate
                (r.rotationDistance a c - (r.rotationDistance a b + 1 + k)) a := by
              rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow]
              apply (r.rotate ^ (r.rotationDistance a b + 1 + k)).injective
              rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hlt.le]
              exact hmod.symm
            have := hper_pt.minimalPeriod_le (Nat.sub_pos_of_lt hlt)
            omega
          simp [hneb, hnec, show r.rotationDistance a b + 1 + (k + 1) =
            (r.rotationDistance a b + 1 + k) + 1 by omega, pow_succ']
        exact (ih (by omega)).trans ⟨1, by simpa using hstep_d⟩
    intro x y
    refine ⟨hfwd x y, fun hveq => ?_⟩
    -- Helper: every `z` with `(optToH z).vertex = w` is in the cycle of `none`;
    -- every `z` with `(optToH z).vertex = a.vertex` is in the cycle of `some none`;
    -- every `z` with `(optToH z).vertex = u ∉ {w, a.vertex}` is `some (some d)` with
    -- `d.vertex = u`, and `f_rot` equals `r.rotate` on that orbit!
    have hne_wa : ∀ d : Dart G, d.vertex ≠ w := fun d h => hw_fresh (h ▸ vertex_mem hG d)
    by_cases hxw : (optToH x).vertex = w
    · have hyw : (optToH y).vertex = w := hveq.symm.trans hxw
      have hto_none : ∀ z, (optToH z).vertex = w → f_rot.SameCycle none z := by
        intro z hzw
        rcases z with _ | _ | d
        · exact .rfl
        · rw [hvertex_optToH] at hzw; exact absurd hzw (hne_wa a)
        · rw [hvertex_optToH] at hzw
          have hsel : selected d := by
            by_contra hn
            simp only [newEnd, hn, ↓reduceIte] at hzw
            exact hne_wa d hzw
          have hpow := r.pow_rotationDistance a d hsel.1.symm
          exact hnone_to_a.trans (hpow ▸ hwalk_sel (r.rotationDistance a d) hsel.2)
      exact (hto_none x hxw).symm.trans (hto_none y hyw)
    · by_cases hxa : (optToH x).vertex = a.vertex
      · have hya : (optToH y).vertex = a.vertex := hveq.symm.trans hxa
        have hto_snone : ∀ z, (optToH z).vertex = a.vertex → f_rot.SameCycle (some none) z := by
          intro z hza
          rcases z with _ | _ | d
          · rw [hvertex_optToH] at hza; exact absurd hza.symm (hne_wa a)
          · exact .rfl
          · rw [hvertex_optToH] at hza
            have hnsel : ¬ selected d := by
              intro hs
              simp only [newEnd, hs, ↓reduceIte] at hza
              exact hne_wa a hza.symm
            have hdv : d.vertex = a.vertex := by simpa [newEnd, hnsel] using hza
            have hgt : r.rotationDistance a b < r.rotationDistance a d := by
              by_contra hle; exact hnsel ⟨hdv, by omega⟩
            have hlt : r.rotationDistance a d < Function.minimalPeriod r.rotate a :=
              r.rotationDistance_lt_period hdv.symm
            have hpow := r.pow_rotationDistance a d hdv.symm
            have hk_eq : r.rotationDistance a b + 1 +
                (r.rotationDistance a d - (r.rotationDistance a b + 1)) =
                r.rotationDistance a d := by omega
            exact hsnone_to_rb.trans
              (by simpa [hk_eq, hpow] using
                hwalk_unsel (r.rotationDistance a d - (r.rotationDistance a b + 1)) (by omega))
        exact (hto_snone x hxa).symm.trans (hto_snone y hya)
      · -- Neither `w` nor `a.vertex`: both `x` and `y` are `some (some d)` on another vertex!
        rcases x with _ | _ | dx
        · rw [hvertex_optToH] at hxw; exact absurd rfl hxw
        · rw [hvertex_optToH] at hxa; exact absurd rfl hxa
        rcases y with _ | _ | dy
        · rw [hvertex_optToH none] at hveq; exact absurd hveq hxw
        · rw [hvertex_optToH (some none)] at hveq; exact absurd hveq hxa
        have hdx_ne : dx.vertex ≠ a.vertex := by
          intro h; by_cases hs : selected dx
          · rw [hvertex_optToH] at hxw; simp [newEnd, hs] at hxw
          · rw [hvertex_optToH] at hxa; simp [newEnd, hs, h] at hxa
        have hdx_nsel : ¬ selected dx := fun h => hdx_ne h.1
        have hdy_nsel : ¬ selected dy := by
          intro h; rw [hvertex_optToH, hvertex_optToH] at hveq
          simp only [newEnd, hdx_nsel, h, ↓reduceIte] at hveq
          exact hne_wa dx hveq
        have hvxy : dx.vertex = dy.vertex := by
          rw [hvertex_optToH, hvertex_optToH] at hveq
          simpa [newEnd, hdx_nsel, hdy_nsel] using hveq
        obtain ⟨k, hk⟩ := ((r.sameCycle_iff dx dy).mpr hvxy).exists_nat_pow_eq
        refine ⟨k, ?_⟩
        rw [zpow_natCast]
        have hiter : ∀ m : ℕ, (f_rot ^ m) (some (some dx)) = some (some ((r.rotate ^ m) dx)) := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm =>
            rw [pow_succ', Equiv.Perm.mul_apply, ihm, hf_rot_apply]
            have hmv : ((r.rotate ^ m) dx).vertex = dx.vertex := by
              have hsc : r.rotate.SameCycle dx ((r.rotate ^ m) dx) := ⟨m, rfl⟩
              exact ((r.sameCycle_iff _ _).mp hsc).symm
            have hneb : (r.rotate ^ m) dx ≠ b := fun h => hdx_ne (hmv.symm.trans (h ▸ hab.symm))
            have hnec : (r.rotate ^ m) dx ≠ c := fun h => hdx_ne (hmv.symm.trans (h ▸ hc_v.symm))
            simp [hneb, hnec, pow_succ']
        rw [hiter, hk]
  -- Step 3: Transport `r2` along `ψ : Dart rD'.dualGraph ≃ Dart H`!
  have hψ_vert : ∀ d₁ d₂ : Dart rD'.dualGraph,
      (ψ d₁).vertex = (ψ d₂).vertex ↔ d₁.vertex = d₂.vertex := by
    intro d₁ d₂
    rw [← r2.sameCycle_iff d₁ d₂]
    have hsc := Equiv.Perm.sameCycle_equiv_iff (oldOptEquiv.trans revOpt) r2.rotate f_rot
      (fun x => by simp [f_rot]) d₁ d₂
    rw [← hsc, hsameCycle_frot]
    rfl
  let rH : RotationSystem H := r2.transport ψ hψ_vert
  have hrH : rH.NumericalGenusZero :=
    r2.numericalGenusZero_transport ψ hψ_vert hψ_rev hG2 hH_decl hr2
  have hrH_rot : ∀ z : Option (Option (Dart G)),
      rH.rotate (optToH z) = optToH (f_rot z) := by
    intro z
    change ψ (r2.rotate (ψ.symm (optToH z))) = optToH (f_rot z)
    simp only [ψ, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_apply_apply, f_rot,
      Equiv.permCongr_apply]
  -- Build the old-dart embedding `e : Dart G ≃ {d : Dart H // d.1.val < G.edges.length}`.
  let e : Dart G ≃ {d : Dart H // d.1.val < G.edges.length} :=
    { toFun := fun d => ⟨optToH (some (some d)), by
        rcases d with ⟨i, s⟩
        simp [optToH, appendedDartEquiv]⟩
      invFun := fun d => (⟨d.val.1.val, d.property⟩, d.val.2)
      left_inv := by rintro ⟨i, s⟩; rfl
      right_inv := by
        rintro ⟨⟨⟨i, hi⟩, s⟩, hlt⟩
        apply Subtype.ext
        simp [optToH, appendedDartEquiv] }
  have he_val : ∀ d : Dart G, (e d).val = optToH (some (some d)) := fun _ => rfl
  have hnew_f : optToH (some none) = (⟨G.edges.length, by omega⟩, false) := by
    apply Prod.ext <;> simp [optToH, appendedDartEquiv, Fin.last]
  have hnew_t : optToH none = (⟨G.edges.length, by omega⟩, true) := by
    apply Prod.ext <;> simp [optToH, appendedDartEquiv, Fin.last]
  refine ⟨H, rH, e, hH_len, rfl, hH_decl, hrH, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d; rcases d with ⟨i, s⟩; cases s <;> rfl
  · intro d; rw [he_val, hvertex_optToH]
  · rw [← hnew_f, hvertex_optToH]
  · rw [← hnew_t, hvertex_optToH]
  · intro d hdb hdc
    rw [he_val, he_val, hrH_rot, hf_rot_apply]
    simp [hdb, show d ≠ c from hdc]
  · rw [he_val, hrH_rot, hf_rot_apply, ← hnew_t]
    simp
  · rw [← hnew_t, hrH_rot, hf_rot_apply, he_val]
  · rw [he_val, hrH_rot, hf_rot_apply, ← hnew_f]
    have hcc : r.rotate.symm a = c := rfl
    rw [hcc]
    dsimp only
    rw [ite_eq_right hbc_ne.symm, ite_eq_left rfl]
  · rw [← hnew_f, hrH_rot, hf_rot_apply, he_val]

/-! ### 3. Parallel Edge Duplication and Simple-Graph Vertex Splitting -/

/-- Appending a parallel copy of edge `d.1` immediately after `d` (and `r.faceNext d`) preserves
numerical genus zero. -/
theorem addParallelEdge_rotation {G : Graph} (r : RotationSystem G)
    (hG : ∀ u ∈ G.incidenceVertices, u ∈ G.vertices) (hr : r.NumericalGenusZero)
    (d : Dart G) :
    let H := cornerGraph d (r.faceNext d)
    ∃ rH : RotationSystem H,
      rH.NumericalGenusZero ∧
      (∀ u ∈ H.incidenceVertices, u ∈ H.vertices) ∧
      (newCornerDart d (r.faceNext d) false).vertex = d.vertex ∧
      (newCornerDart d (r.faceNext d) true).vertex = d.reverse.vertex := by
  refine ⟨r.insertEdge d (r.faceNext d),
    r.numericalGenusZero_insertEdge hG hr d (r.faceNext d) ⟨1, rfl⟩,
    cornerGraph_endpoints_declared d (r.faceNext d) hG,
    by simp, ?_⟩
  simp only [vertex_newCornerDart, ↓reduceIte]
  exact (r.vertex_rotate (r.faceNext d)).symm.trans (by simp [RotationSystem.faceNext]; rfl)

/-- Simple-graph vertex splitting: given a planar graph `G` on `Fin n` with a rotation system `r`
of numerical genus zero on `toListedGraph G`, splitting a vertex `v` along a proper cyclic interval
`[a, ..., b]` into `v` and a new vertex `n` (joined by edge `(v, n)`) yields a planar graph on
`Fin (n + 1)`. -/
theorem isPlanarGraph_splitVertex {n : ℕ} (G : SimpleGraph (Fin n))
    (r : RotationSystem (toListedGraph G)) (hr : r.NumericalGenusZero)
    (a b : Dart (toListedGraph G)) (hab : a.vertex = b.vertex) (hproper : r.rotate b ≠ a) :
    let selected (d : Dart (toListedGraph G)) : Prop :=
      d.vertex = a.vertex ∧ r.rotationDistance a d ≤ r.rotationDistance a b
    let G' : SimpleGraph (Fin (n + 1)) := SimpleGraph.fromRel fun x y =>
      (x.val = a.vertex ∧ y = Fin.last n) ∨
      ∃ d : Dart (toListedGraph G),
        x.val = (if selected d then n else d.vertex) ∧
        y.val = (if selected d.reverse then n else d.reverse.vertex)
    IsPlanarGraph G' := by
  classical
  have hn_fresh : n ∉ (toListedGraph G).vertices := by
    intro h; have := (mem_toListedGraph_vertices G n).mp h; omega
  obtain ⟨H, rH, e, hHe_len, hHv, hHdecl, hrH, he_rev, he_v, hnew_f, hnew_t, _, _, _, _, _⟩ :=
    splitVertex_rotation r (toListedGraph_endpoints_declared G) hr a b hab hproper n hn_fresh
  refine isPlanarGraph_of_listed_supergraph _ H ⟨Fin.val, Fin.val_injective⟩ hHdecl ⟨rH, hrH⟩ ?_
  intro x y hxy
  rw [SimpleGraph.fromRel_adj] at hxy
  have hdir : ∀ u v : Fin (n + 1),
      ((u.val = a.vertex ∧ v = Fin.last n) ∨
        ∃ d : Dart (toListedGraph G),
          u.val = (if d.vertex = a.vertex ∧ r.rotationDistance a d ≤ r.rotationDistance a b
            then n else d.vertex) ∧
          v.val = (if d.reverse.vertex = a.vertex ∧
              r.rotationDistance a d.reverse ≤ r.rotationDistance a b
            then n else d.reverse.vertex)) →
      (u.val, v.val) ∈ H.edges ∨ (v.val, u.val) ∈ H.edges := by
    intro u v h
    rcases h with ⟨hu, rfl⟩ | ⟨d, hu, hv⟩
    · left
      have hidx : (toListedGraph G).edges.length < H.edges.length := by omega
      have hmem : H.edges[(toListedGraph G).edges.length] ∈ H.edges := List.getElem_mem hidx
      have hpair : H.edges[(toListedGraph G).edges.length] = (u.val, (Fin.last n).val) := by
        apply Prod.ext
        · rw [← dart_vertex_false ⟨(toListedGraph G).edges.length, hidx⟩, hnew_f, hu]
        · rw [← dart_vertex_true ⟨(toListedGraph G).edges.length, hidx⟩, hnew_t]; rfl
      exact hpair ▸ hmem
    · rcases hed : (e d).val with ⟨j, side⟩
      have hmem : H.edges[j.val] ∈ H.edges := List.getElem_mem j.isLt
      have hvf : Dart.vertex (G := H) (j, side) = u.val := by
        rw [← hed, he_v d, hu]
      have hvt : Dart.vertex (G := H) (j, !side) = v.val := by
        have : (j, !side) = (e d).val.reverse := by rw [hed]; cases side <;> rfl
        rw [this, he_rev d, he_v d.reverse, hv]
      cases side
      · left
        have hpair : H.edges[j.val] = (u.val, v.val) := by
          apply Prod.ext
          · rwa [← dart_vertex_false j]
          · rwa [← dart_vertex_true j]
        exact hpair ▸ hmem
      · right
        have hpair : H.edges[j.val] = (v.val, u.val) := by
          apply Prod.ext
          · rwa [← dart_vertex_false j]
          · rwa [← dart_vertex_true j]
        exact hpair ▸ hmem
  rcases hxy.2 with h1 | h2
  · exact hdir x y h1
  · exact (hdir y x h2).symm

end Papers.arxiv_2509_11322
