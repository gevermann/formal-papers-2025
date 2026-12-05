module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Alexander Castro Guevara, "The
   Poisson's Problems on graphs", arXiv:2505.17289, https://arxiv.org/abs/2505.17289. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2505_17289.Calculus

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Perron's Method on Finite Simple Graphs

This module formalizes Perron's method for the discrete Dirichlet problem on finite connected
simple graphs from Section 3.1 of *The Poisson's Problems on graphs* (`arXiv:2505.17289`).

## Main declarations

- **Perron class and barriers**: `perronClass`, `mem_perronClass_iff`, `boundaryMin`,
  `boundaryBarrier`, `isSubharmonicOn_boundaryBarrier`, `boundaryBarrier_mem_perronClass`,
  `const_boundaryMin_mem_perronClass`, `perronClass_nonempty`.
- **Perron envelope and upper bounds**: `perronSolution`, `perronSolution_def`,
  `bddAbove_perronClass_at`, `le_perronSolution`, `perronSolution_le_on_boundary`.
- **Harmonic lifting**: `harmonicLifting`, `harmonicLifting_def`, `harmonicLifting_self`,
  `harmonicLifting_of_ne`, `laplacian_harmonicLifting_self`,
  `harmonicLifting_eq_self_of_laplacian_eq_zero`, `le_harmonicLifting_of_subharmonic`,
  `isSubharmonicOn_harmonicLifting`, `harmonicLifting_mem_perronClass`.
- **Dirichlet solvability via Perron's method**: `isSubharmonicOn_perronSolution`,
  `perronSolution_mem_perronClass`, `isHarmonicOn_perronSolution`,
  `perronSolution_eq_on_boundary`, `perronSolution_eq_of_harmonic`,
  `exists_unique_harmonic_eq_on_boundary`.

## Source correspondence

Corresponds to Section 3.1 (The Perron's Method) of `arXiv:2505.17289`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2505_17289

section Helpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every neighbor of a vertex in `D` belongs to the closure `D ∪ vertexBoundary G D`. -/
theorem neighbor_mem_closure_of_mem (G : SimpleGraph V) [DecidableRel G.Adj] {D : Finset V}
    {x w : V} (hx : x ∈ D) (hw : w ∈ G.neighborFinset x) :
    w ∈ D ∪ vertexBoundary G D := by
  by_cases hwD : w ∈ D
  · exact Finset.mem_union_left _ hwD
  · have hadj : G.Adj w x := ((G.mem_neighborFinset x w).mp hw).symm
    exact Finset.mem_union_right _ ((mem_vertexBoundary_iff G).mpr ⟨hwD, x, hx, hadj⟩)

omit [DecidableEq V] in
private lemma degree_pos_of_mem_of_notMem (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {D : Finset V} (infty : V) (hinfty : infty ∉ D)
    {x : V} (hx : x ∈ D) : 0 < G.degree x := by
  have hne : x ≠ infty := fun h => hinfty (h ▸ hx)
  exact (hconn.preconnected x infty).degree_pos_left hne

end Helpers

/-! ### Perron Class, Lower Barriers, and Upper Envelope -/

section PerronClass

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Perron class $S_g$ of functions that are subharmonic on `D` and bounded above by `g` on
`vertexBoundary G D`. -/
def perronClass (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (g : V → ℝ) :
    Set (V → ℝ) :=
  {φ | IsSubharmonicOn G D φ ∧ ∀ y ∈ vertexBoundary G D, φ y ≤ g y}

theorem perronClass_def (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (g : V → ℝ) :
    perronClass G D g =
      {φ | IsSubharmonicOn G D φ ∧ ∀ y ∈ vertexBoundary G D, φ y ≤ g y} :=
  rfl

@[simp]
theorem mem_perronClass_iff (G : SimpleGraph V) [DecidableRel G.Adj] {D : Finset V}
    {g φ : V → ℝ} :
    φ ∈ perronClass G D g ↔ IsSubharmonicOn G D φ ∧ ∀ y ∈ vertexBoundary G D, φ y ≤ g y :=
  Iff.rfl

/-- The Perron upper envelope $u(x) = \sup_{\phi \in S_g} \phi(x)$ associated to the boundary
datum `g` on `vertexBoundary G D`. -/
noncomputable def perronSolution (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (g : V → ℝ) (x : V) : ℝ :=
  sSup ((fun φ : V → ℝ => φ x) '' perronClass G D g)

theorem perronSolution_def (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (g : V → ℝ) (x : V) :
    perronSolution G D g x = sSup ((fun φ : V → ℝ => φ x) '' perronClass G D g) :=
  rfl

/-- The minimum of `g` on `vertexBoundary G D`, defaulting to `0` when the boundary is empty. -/
noncomputable def boundaryMin (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (g : V → ℝ) : ℝ :=
  if h : (vertexBoundary G D).Nonempty then (vertexBoundary G D).inf' h g else 0

theorem boundaryMin_def (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (g : V → ℝ) :
    boundaryMin G D g =
      if h : (vertexBoundary G D).Nonempty then (vertexBoundary G D).inf' h g else 0 :=
  rfl

theorem boundaryMin_le (G : SimpleGraph V) [DecidableRel G.Adj] {D : Finset V} (g : V → ℝ)
    {y : V} (hy : y ∈ vertexBoundary G D) :
    boundaryMin G D g ≤ g y := by
  rw [boundaryMin]
  split_ifs with h
  · exact Finset.inf'_le g hy
  · exact False.elim (h ⟨y, hy⟩)

/-- A lower barrier function agreeing with `g` on `vertexBoundary G D` and taking the constant
value `boundaryMin G D g` elsewhere. -/
noncomputable def boundaryBarrier (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (g : V → ℝ) (x : V) : ℝ :=
  if x ∈ vertexBoundary G D then g x else boundaryMin G D g

theorem boundaryBarrier_def (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (g : V → ℝ) (x : V) :
    boundaryBarrier G D g x = if x ∈ vertexBoundary G D then g x else boundaryMin G D g :=
  rfl

@[simp]
theorem boundaryBarrier_of_mem_boundary (G : SimpleGraph V) [DecidableRel G.Adj]
    {D : Finset V} (g : V → ℝ) {y : V} (hy : y ∈ vertexBoundary G D) :
    boundaryBarrier G D g y = g y := by
  simp [boundaryBarrier, hy]

theorem boundaryBarrier_of_notMem_boundary (G : SimpleGraph V) [DecidableRel G.Adj]
    {D : Finset V} (g : V → ℝ) {x : V} (hx : x ∉ vertexBoundary G D) :
    boundaryBarrier G D g x = boundaryMin G D g := by
  simp [boundaryBarrier, hx]

theorem boundaryMin_le_boundaryBarrier (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V) (g : V → ℝ) (x : V) :
    boundaryMin G D g ≤ boundaryBarrier G D g x := by
  rw [boundaryBarrier]
  split_ifs with hx
  · exact boundaryMin_le G g hx
  · exact le_rfl

theorem isSubharmonicOn_boundaryBarrier (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V) (g : V → ℝ) :
    IsSubharmonicOn G D (boundaryBarrier G D g) := by
  intro v hv
  have hv_bdy : v ∉ vertexBoundary G D :=
    Finset.disjoint_left.mp (disjoint_vertexBoundary G D) hv
  rw [laplacian_def]
  refine div_nonneg (Finset.sum_nonneg fun w _ => ?_) (Nat.cast_nonneg _)
  rw [boundaryBarrier_of_notMem_boundary G g hv_bdy]
  linarith [boundaryMin_le_boundaryBarrier G D g w]

theorem boundaryBarrier_mem_perronClass (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V) (g : V → ℝ) :
    boundaryBarrier G D g ∈ perronClass G D g :=
  ⟨isSubharmonicOn_boundaryBarrier G D g, fun _ hy =>
    le_of_eq (boundaryBarrier_of_mem_boundary G g hy)⟩

theorem const_boundaryMin_mem_perronClass (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V) (g : V → ℝ) :
    (fun _ => boundaryMin G D g) ∈ perronClass G D g :=
  ⟨isSubharmonicOn_const G D (boundaryMin G D g), fun _ hy => boundaryMin_le G g hy⟩

theorem perronClass_nonempty (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (g : V → ℝ) :
    (perronClass G D g).Nonempty :=
  ⟨boundaryBarrier G D g, boundaryBarrier_mem_perronClass G D g⟩

/-- For a nonempty proper domain `D` in a finite connected graph, the evaluations of functions in
`perronClass G D g` are bounded above at every vertex of `D ∪ vertexBoundary G D`. -/
theorem bddAbove_perronClass_at (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {D : Finset V} (infty : V) (hD_ne : D.Nonempty)
    (hinfty : infty ∉ D) (g : V → ℝ) :
    ∀ x ∈ D ∪ vertexBoundary G D, BddAbove ((fun φ : V → ℝ => φ x) '' perronClass G D g) := by
  have hbdy_ne := vertexBoundary_nonempty G hconn infty hD_ne hinfty
  let M : ℝ := (vertexBoundary G D).sup' hbdy_ne g
  intro x hx
  refine ⟨M, ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  obtain ⟨w, hw_bdy, hw_max⟩ := maximum_principle G hconn infty hD_ne hinfty hφ.1
  exact (hw_max x hx).trans ((hφ.2 w hw_bdy).trans (Finset.le_sup' g hw_bdy))

theorem le_perronSolution (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {D : Finset V} (infty : V) (hD_ne : D.Nonempty)
    (hinfty : infty ∉ D) {g φ : V → ℝ} (hφ : φ ∈ perronClass G D g)
    {x : V} (hx : x ∈ D ∪ vertexBoundary G D) :
    φ x ≤ perronSolution G D g x :=
  le_csSup (bddAbove_perronClass_at G hconn infty hD_ne hinfty g x hx) ⟨φ, hφ, rfl⟩

theorem perronSolution_le_on_boundary (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V) (g : V → ℝ) :
    ∀ y ∈ vertexBoundary G D, perronSolution G D g y ≤ g y := by
  intro y hy
  obtain ⟨φ₀, hφ₀⟩ := perronClass_nonempty G D g
  refine csSup_le ⟨φ₀ y, φ₀, hφ₀, rfl⟩ ?_
  rintro _ ⟨φ, hφ, rfl⟩
  exact hφ.2 y hy

end PerronClass

/-! ### Harmonic Lifting -/

section HarmonicLifting

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The harmonic lifting $u^{B_{x_0}}$ of `u` at vertex `x₀`, replacing the value at `x₀` by
the neighbor average of `u` at `x₀` while leaving all other vertices fixed. -/
noncomputable def harmonicLifting (G : SimpleGraph V) [DecidableRel G.Adj] (x₀ : V)
    (u : V → ℝ) (x : V) : ℝ :=
  if x = x₀ then (∑ w ∈ G.neighborFinset x₀, u w) / (G.degree x₀ : ℝ) else u x

theorem harmonicLifting_def (G : SimpleGraph V) [DecidableRel G.Adj] (x₀ : V)
    (u : V → ℝ) (x : V) :
    harmonicLifting G x₀ u x =
      if x = x₀ then (∑ w ∈ G.neighborFinset x₀, u w) / (G.degree x₀ : ℝ) else u x :=
  rfl

@[simp]
theorem harmonicLifting_self (G : SimpleGraph V) [DecidableRel G.Adj] (x₀ : V)
    (u : V → ℝ) :
    harmonicLifting G x₀ u x₀ = (∑ w ∈ G.neighborFinset x₀, u w) / (G.degree x₀ : ℝ) := by
  simp [harmonicLifting]

@[simp]
theorem harmonicLifting_of_ne (G : SimpleGraph V) [DecidableRel G.Adj] {x₀ x : V}
    {u : V → ℝ} (hx : x ≠ x₀) :
    harmonicLifting G x₀ u x = u x := by
  simp [harmonicLifting, hx]

theorem laplacian_harmonicLifting_self (G : SimpleGraph V) [DecidableRel G.Adj] (x₀ : V)
    (u : V → ℝ) :
    laplacian G (harmonicLifting G x₀ u) x₀ = 0 := by
  by_cases hdeg : G.degree x₀ = 0
  · simp [laplacian_def, hdeg]
  · have hdeg_pos : 0 < G.degree x₀ := Nat.pos_of_ne_zero hdeg
    rw [laplacian_eq_neighbor_avg_sub G (harmonicLifting G x₀ u) hdeg_pos]
    have hsum : ∑ w ∈ G.neighborFinset x₀, harmonicLifting G x₀ u w =
        ∑ w ∈ G.neighborFinset x₀, u w := by
      refine Finset.sum_congr rfl fun w hw => ?_
      have hne : w ≠ x₀ := ((G.mem_neighborFinset x₀ w).mp hw).ne.symm
      exact harmonicLifting_of_ne G hne
    rw [hsum, harmonicLifting_self, sub_self]

theorem harmonicLifting_eq_self_of_laplacian_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    {x₀ : V} {u : V → ℝ} (hlap : laplacian G u x₀ = 0) (hdeg : 0 < G.degree x₀) :
    harmonicLifting G x₀ u = u := by
  ext x
  by_cases hx : x = x₀
  · subst hx
    rw [harmonicLifting_self]
    rw [laplacian_eq_neighbor_avg_sub G u hdeg] at hlap
    linarith
  · exact harmonicLifting_of_ne G hx

theorem le_harmonicLifting_of_subharmonic (G : SimpleGraph V) [DecidableRel G.Adj]
    {x₀ : V} {u : V → ℝ} (hlap : 0 ≤ laplacian G u x₀) (hdeg : 0 < G.degree x₀) :
    ∀ x, u x ≤ harmonicLifting G x₀ u x := by
  intro x
  by_cases hx : x = x₀
  · subst hx
    rw [harmonicLifting_self]
    rw [laplacian_eq_neighbor_avg_sub G u hdeg] at hlap
    linarith
  · rw [harmonicLifting_of_ne G hx]

theorem isSubharmonicOn_harmonicLifting (G : SimpleGraph V) [DecidableRel G.Adj]
    {D : Finset V} {u : V → ℝ} (hsub : IsSubharmonicOn G D u) {x₀ : V} (hx₀ : x₀ ∈ D) :
    IsSubharmonicOn G D (harmonicLifting G x₀ u) := by
  intro v hv
  by_cases hvx₀ : v = x₀
  · subst hvx₀
    exact le_of_eq (laplacian_harmonicLifting_self G v u).symm
  · by_cases hdeg : G.degree v = 0
    · simp [laplacian_def, hdeg]
    · have hdeg_pos : 0 < G.degree v := Nat.pos_of_ne_zero hdeg
      have hle_nbr : ∀ w ∈ G.neighborFinset v, u w ≤ harmonicLifting G x₀ u w := by
        intro w hw
        by_cases hwx₀ : w = x₀
        · subst hwx₀
          have hdeg_w : 0 < G.degree w := by
            have hadj : G.Adj w v := ((G.mem_neighborFinset v w).mp hw).symm
            rw [← G.card_neighborFinset_eq_degree w]
            exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset w v).mpr hadj⟩
          exact le_harmonicLifting_of_subharmonic G (hsub w hx₀) hdeg_w w
        · exact le_of_eq (harmonicLifting_of_ne G hwx₀).symm
      rw [laplacian_eq_neighbor_avg_sub G (harmonicLifting G x₀ u) hdeg_pos,
        harmonicLifting_of_ne G hvx₀]
      have havg := le_neighbor_avg_of_subharmonic G hsub hv hdeg_pos
      have hsum : ∑ w ∈ G.neighborFinset v, u w ≤
          ∑ w ∈ G.neighborFinset v, harmonicLifting G x₀ u w :=
        Finset.sum_le_sum hle_nbr
      have hdiv : (∑ w ∈ G.neighborFinset v, u w) / (G.degree v : ℝ) ≤
          (∑ w ∈ G.neighborFinset v, harmonicLifting G x₀ u w) / (G.degree v : ℝ) :=
        div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
      linarith

theorem harmonicLifting_mem_perronClass (G : SimpleGraph V) [DecidableRel G.Adj]
    {D : Finset V} {g u : V → ℝ} (hu : u ∈ perronClass G D g) {x₀ : V} (hx₀ : x₀ ∈ D) :
    harmonicLifting G x₀ u ∈ perronClass G D g := by
  refine ⟨isSubharmonicOn_harmonicLifting G hu.1 hx₀, fun y hy => ?_⟩
  have hy_ne : y ≠ x₀ := fun h => notMem_of_mem_vertexBoundary hy (h ▸ hx₀)
  rw [harmonicLifting_of_ne G hy_ne]
  exact hu.2 y hy

end HarmonicLifting

/-! ### Perron's Method for Harmonic Functions -/

section PerronsMethod

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Perron upper envelope `perronSolution G D g` is subharmonic on `D`. -/
theorem isSubharmonicOn_perronSolution (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {D : Finset V} (infty : V) (hD_ne : D.Nonempty)
    (hinfty : infty ∉ D) (g : V → ℝ) :
    IsSubharmonicOn G D (perronSolution G D g) := by
  intro x₀ hx₀
  have hdeg : 0 < G.degree x₀ := degree_pos_of_mem_of_notMem G hconn infty hinfty hx₀
  rw [laplacian_eq_neighbor_avg_sub G (perronSolution G D g) hdeg]
  suffices hle : perronSolution G D g x₀ ≤
      (∑ w ∈ G.neighborFinset x₀, perronSolution G D g w) / (G.degree x₀ : ℝ) by
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨φ₀, hφ₀⟩ := perronClass_nonempty G D g
  have hne : ((fun φ : V → ℝ => φ x₀) '' perronClass G D g).Nonempty :=
    ⟨φ₀ x₀, φ₀, hφ₀, rfl⟩
  have hlt : perronSolution G D g x₀ - ε < perronSolution G D g x₀ := by linarith
  obtain ⟨_, ⟨φ, hφ, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hne hlt
  have hφ_avg := le_neighbor_avg_of_subharmonic G hφ.1 hx₀ hdeg
  have hsum : ∑ w ∈ G.neighborFinset x₀, φ w ≤
      ∑ w ∈ G.neighborFinset x₀, perronSolution G D g w := by
    refine Finset.sum_le_sum fun w hw => ?_
    exact le_perronSolution G hconn infty hD_ne hinfty hφ
      (neighbor_mem_closure_of_mem G hx₀ hw)
  have hdiv : (∑ w ∈ G.neighborFinset x₀, φ w) / (G.degree x₀ : ℝ) ≤
      (∑ w ∈ G.neighborFinset x₀, perronSolution G D g w) / (G.degree x₀ : ℝ) :=
    div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
  linarith

theorem perronSolution_mem_perronClass (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {D : Finset V} (infty : V) (hD_ne : D.Nonempty)
    (hinfty : infty ∉ D) (g : V → ℝ) :
    perronSolution G D g ∈ perronClass G D g :=
  ⟨isSubharmonicOn_perronSolution G hconn infty hD_ne hinfty g,
    perronSolution_le_on_boundary G D g⟩

/-- **Perron's Method**: the Perron envelope `perronSolution G D g` is harmonic on `D`. -/
theorem isHarmonicOn_perronSolution (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {D : Finset V} (infty : V) (hD_ne : D.Nonempty)
    (hinfty : infty ∉ D) (g : V → ℝ) :
    IsHarmonicOn G D (perronSolution G D g) := by
  intro x₀ hx₀
  have hu_mem := perronSolution_mem_perronClass G hconn infty hD_ne hinfty g
  have hdeg : 0 < G.degree x₀ := degree_pos_of_mem_of_notMem G hconn infty hinfty hx₀
  have hle1 : perronSolution G D g x₀ ≤
      harmonicLifting G x₀ (perronSolution G D g) x₀ :=
    le_harmonicLifting_of_subharmonic G (hu_mem.1 x₀ hx₀) hdeg x₀
  have hle2 : harmonicLifting G x₀ (perronSolution G D g) x₀ ≤
      perronSolution G D g x₀ :=
    le_perronSolution G hconn infty hD_ne hinfty
      (harmonicLifting_mem_perronClass G hu_mem hx₀) (Finset.mem_union_left _ hx₀)
  have heq : perronSolution G D g x₀ =
      (∑ w ∈ G.neighborFinset x₀, perronSolution G D g w) / (G.degree x₀ : ℝ) := by
    rw [← harmonicLifting_self G x₀ (perronSolution G D g)]
    exact le_antisymm hle1 hle2
  rw [laplacian_eq_neighbor_avg_sub G (perronSolution G D g) hdeg, ← heq, sub_self]

/-- The Perron envelope `perronSolution G D g` attains the prescribed boundary datum `g` on
`vertexBoundary G D`. -/
theorem perronSolution_eq_on_boundary (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {D : Finset V} (infty : V) (hD_ne : D.Nonempty)
    (hinfty : infty ∉ D) (g : V → ℝ) :
    ∀ y ∈ vertexBoundary G D, perronSolution G D g y = g y := by
  intro y hy
  refine le_antisymm (perronSolution_le_on_boundary G D g y hy) ?_
  have hbar := boundaryBarrier_mem_perronClass G D g
  have hle := le_perronSolution G hconn infty hD_ne hinfty hbar (Finset.mem_union_right _ hy)
  rwa [boundaryBarrier_of_mem_boundary G g hy] at hle

/-- **Dirichlet uniqueness for the Perron envelope**: any function `u` that is harmonic on `D`
and agrees with `g` on `vertexBoundary G D` coincides with `perronSolution G D g` on
`D ∪ vertexBoundary G D`. -/
theorem perronSolution_eq_of_harmonic (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {D : Finset V} (infty : V) (hD_ne : D.Nonempty)
    (hinfty : infty ∉ D) {g u : V → ℝ} (hharm : IsHarmonicOn G D u)
    (hbdy : ∀ y ∈ vertexBoundary G D, u y = g y) :
    ∀ x ∈ D ∪ vertexBoundary G D, u x = perronSolution G D g x := by
  refine eq_on_closure_of_laplacian_eq_of_eq_on_boundary G hconn infty hD_ne hinfty
    (fun v hv => ?_) (fun y hy => ?_)
  · rw [hharm v hv, isHarmonicOn_perronSolution G hconn infty hD_ne hinfty g v hv]
  · rw [hbdy y hy, perronSolution_eq_on_boundary G hconn infty hD_ne hinfty g y hy]

/-- **Dirichlet existence and uniqueness on finite connected graphs**: on any nonempty proper
subset `D` (avoiding `infty`), `perronSolution G D g` is the unique function on
`D ∪ vertexBoundary G D` that is harmonic on `D` and equals `g` on `vertexBoundary G D`. -/
theorem exists_unique_harmonic_eq_on_boundary (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {D : Finset V} (infty : V) (hD_ne : D.Nonempty)
    (hinfty : infty ∉ D) (g : V → ℝ) :
    ∃ u : V → ℝ, (IsHarmonicOn G D u ∧ ∀ y ∈ vertexBoundary G D, u y = g y) ∧
      ∀ w : V → ℝ, IsHarmonicOn G D w → (∀ y ∈ vertexBoundary G D, w y = g y) →
        ∀ x ∈ D ∪ vertexBoundary G D, w x = u x :=
  ⟨perronSolution G D g,
    ⟨isHarmonicOn_perronSolution G hconn infty hD_ne hinfty g,
      perronSolution_eq_on_boundary G hconn infty hD_ne hinfty g⟩,
    fun _ hw_harm hw_bdy =>
      perronSolution_eq_of_harmonic G hconn infty hD_ne hinfty hw_harm hw_bdy⟩

end PerronsMethod

section Examples

/-- Non-vacuity witness on `SimpleGraph.pathGraph 4` with interior `D = {1, 2}`, exterior
vertex `infty = 0`, boundary `{0, 3}`, and non-constant boundary datum `g k = (k : ℝ)`. -/
theorem pathGraph_four_perron_witness :
    let G := SimpleGraph.pathGraph 4
    let D : Finset (Fin 4) := {1, 2}
    let g : Fin 4 → ℝ := fun k => (k : ℝ)
    G.Connected ∧ D.Nonempty ∧ (0 : Fin 4) ∉ D ∧
      vertexBoundary G D = {0, 3} ∧
      IsHarmonicOn G D (perronSolution G D g) ∧
      ∀ x : Fin 4, perronSolution G D g x = (x : ℝ) := by
  have hconn : (SimpleGraph.pathGraph 4).Connected := SimpleGraph.connected_pathGraph_add_one 3
  have hD_ne : ({1, 2} : Finset (Fin 4)).Nonempty := ⟨1, by simp⟩
  have hinfty : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4)) := by decide
  have hbdy : vertexBoundary (SimpleGraph.pathGraph 4) {1, 2} = {0, 3} := by
    ext w
    rw [mem_vertexBoundary_iff]
    fin_cases w <;> simp [SimpleGraph.pathGraph_adj]
  have hharm_id : IsHarmonicOn (SimpleGraph.pathGraph 4) {1, 2} (fun k : Fin 4 => (k : ℝ)) := by
    intro v hv
    have hv' : v = 1 ∨ v = 2 := by simpa using hv
    rcases hv' with rfl | rfl
    · have hnbr : (SimpleGraph.pathGraph 4).neighborFinset 1 = {0, 2} := by
        ext w; fin_cases w <;> simp [SimpleGraph.pathGraph_adj]
      have hdeg : (SimpleGraph.pathGraph 4).degree 1 = 2 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr]; simp
      simp [laplacian_def, hnbr, hdeg]
    · have hnbr : (SimpleGraph.pathGraph 4).neighborFinset 2 = {1, 3} := by
        ext w; fin_cases w <;> simp [SimpleGraph.pathGraph_adj]
      have hdeg : (SimpleGraph.pathGraph 4).degree 2 = 2 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr]; simp
      simp [laplacian_def, hnbr, hdeg]
      norm_num
  have heq : ∀ x ∈ ({1, 2} : Finset (Fin 4)) ∪ vertexBoundary (SimpleGraph.pathGraph 4) {1, 2},
      (x : ℝ) = perronSolution (SimpleGraph.pathGraph 4) {1, 2} (fun k => (k : ℝ)) x :=
    perronSolution_eq_of_harmonic (SimpleGraph.pathGraph 4) hconn 0 hD_ne hinfty hharm_id
      (fun _ _ => rfl)
  refine ⟨hconn, hD_ne, hinfty, hbdy,
    isHarmonicOn_perronSolution (SimpleGraph.pathGraph 4) hconn 0 hD_ne hinfty _, fun x => ?_⟩
  have hx : x ∈ ({1, 2} : Finset (Fin 4)) ∪ vertexBoundary (SimpleGraph.pathGraph 4) {1, 2} := by
    rw [hbdy]
    fin_cases x <;> simp
  exact (heq x hx).symm

end Examples

end Papers.arxiv_2505_17289
