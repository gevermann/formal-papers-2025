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

public import Papers.arxiv_2505_17289.Calculus

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fundamental Solution and Newtonian Potential on Finite Simple Graphs

This module formalizes the discrete fundamental solution $\Phi_x$ with boundary vertex $\infty$,
existence and uniqueness via finite-dimensional linear algebra and the maximum principle,
nonnegativity, the degree-weighted symmetry identity (Green's second identity), and the
Newtonian potential $\Phi^\mu$ on finite connected simple graphs.

## Main declarations

- **Point-mass delta function**: `delta`, `delta_def`, `delta_self`, `delta_of_ne`, `delta_nonneg`,
  `delta_le_one`, `delta_comm`.
- **Fundamental solution**: `IsFundamentalSolution`, `isFundamentalSolution_def`,
  `isFundamentalSolution_iff`, `existsUnique_fundamentalSolution`, `fundamentalSolution`,
  `isFundamentalSolution_fundamentalSolution`, `fundamentalSolution_infty`,
  `neg_laplacian_fundamentalSolution`, `laplacian_fundamentalSolution`,
  `eq_fundamentalSolution_of_isFundamentalSolution`, `fundamentalSolution_nonneg`,
  `fundamentalSolution_le_self`.
- **Green's second identity and symmetry**: `edgeBoundary_univ`, `boundaryIntegral_univ`,
  `degIntegral_univ_laplacian`, `degIntegral_mul_laplacian_symm`,
  `sum_mul_laplacian_mul_degree_symm`, `degree_mul_fundamentalSolution_symm`,
  `fundamentalSolution_symm_of_degree_eq`.
- **Newtonian potential**: `newtonianPotential`, `newtonianPotential_def`,
  `newtonianPotential_infty`, `neg_laplacian_newtonianPotential`, `newtonianPotential_nonneg`,
  `newtonianPotential_zero`, `newtonianPotential_add`, `newtonianPotential_sub`,
  `newtonianPotential_neg`, `newtonianPotential_smul`, `degree_mul_newtonianPotential_eq`,
  `newtonianPotential_le_of_weighted_mass_le`.
- **Examples**: `pathGraph_three_fundamentalSolution_counterexample`,
  `pathGraph_three_newtonianPotential_witness`.

## Source correspondence

Corresponds to the fundamental solution definition and symmetry theorem in Section 2, as well as
the Newtonian potential $\Phi^\mu$ used in Section 3 (Poisson's problem and balayage) of
`arXiv:2505.17289`.

## Formalization Notes

In `arXiv:2505.17289` (Section 2, Theorem 4), the symmetry identity for the fundamental solution
is stated as the unweighted equality $\Phi_x(v) = \Phi_v(x)$ for $x \neq v$. In the proof,
evaluating the degree-weighted integral
$\int_V \Phi_x(z) \Delta \Phi_v(z) \, dz =
  \sum_{z \in V} \Phi_x(z) \Delta \Phi_v(z) \#\partial\{z\}$
against $-\Delta \Phi_v(z) = \delta_v(z)$ omits the vertex degree weight $\#\partial\{v\}$, yielding
$-\Phi_x(v)$ instead of $-\#\partial\{v\}\, \Phi_x(v)$. Consequently, the unweighted equality
$\Phi_x(v) = \Phi_v(x)$ holds when $\deg_G(x) = \deg_G(v)$
(`fundamentalSolution_symm_of_degree_eq`),
while on general finite connected graphs the exact relation is
$\#\partial\{v\} \Phi_x(v) = \#\partial\{x\} \Phi_v(x)$ (`degree_mul_fundamentalSolution_symm`).
An explicit counterexample on `SimpleGraph.pathGraph 3` is proved in
`pathGraph_three_fundamentalSolution_counterexample`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2505_17289

/-! ### Point-Mass Delta Function -/

section Delta

variable {V : Type*} [DecidableEq V]

/-- The point-mass indicator $1_{x(v)}$ (Kronecker delta) at vertex `x`, taking value `1` at
`v = x` and `0` otherwise. -/
def delta (x v : V) : ℝ :=
  if v = x then 1 else 0

theorem delta_def (x v : V) : delta x v = if v = x then 1 else 0 :=
  rfl

@[simp]
theorem delta_self (x : V) : delta x x = 1 := by
  simp [delta]

@[simp]
theorem delta_of_ne {x v : V} (h : v ≠ x) : delta x v = 0 := by
  simp [delta, h]

@[simp]
theorem delta_nonneg (x v : V) : 0 ≤ delta x v := by
  rw [delta]
  split_ifs <;> norm_num

theorem delta_le_one (x v : V) : delta x v ≤ 1 := by
  rw [delta]
  split_ifs <;> norm_num

theorem delta_comm (x v : V) : delta x v = delta v x := by
  rw [delta, delta]
  by_cases h : v = x
  · subst h; simp
  · simp [h, Ne.symm h]

end Delta

/-! ### Fundamental Solution: Existence, Uniqueness, and Positivity -/

section FundamentalSolution

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `Φ : V → ℝ` is a fundamental solution for the discrete Laplacian on `G` with pole `x` and
reference vertex `infty` if `Φ infty = 0` and `-laplacian G Φ v = delta x v` for all
`v ≠ infty`. -/
def IsFundamentalSolution (G : SimpleGraph V) [DecidableRel G.Adj] (infty x : V)
    (Φ : V → ℝ) : Prop :=
  Φ infty = 0 ∧ ∀ v : V, v ≠ infty → -laplacian G Φ v = delta x v

theorem isFundamentalSolution_def (G : SimpleGraph V) [DecidableRel G.Adj] (infty x : V)
    (Φ : V → ℝ) :
    IsFundamentalSolution G infty x Φ =
      (Φ infty = 0 ∧ ∀ v : V, v ≠ infty → -laplacian G Φ v = delta x v) :=
  rfl

theorem isFundamentalSolution_iff (G : SimpleGraph V) [DecidableRel G.Adj] (infty x : V)
    (Φ : V → ℝ) :
    IsFundamentalSolution G infty x Φ ↔
      Φ infty = 0 ∧ ∀ v : V, v ≠ infty → -laplacian G Φ v = delta x v :=
  Iff.rfl

/-- In a finite connected graph with at least two vertices, the vertex boundary of
`Finset.univ.erase infty` is `{infty}`. -/
theorem vertexBoundary_erase_singleton (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (infty : V) (hD_ne : (Finset.univ.erase infty).Nonempty) :
    vertexBoundary G (Finset.univ.erase infty) = {infty} := by
  have hinfty : infty ∉ Finset.univ.erase infty := Finset.notMem_erase infty Finset.univ
  have hne : (vertexBoundary G (Finset.univ.erase infty)).Nonempty :=
    vertexBoundary_nonempty G hconn infty hD_ne hinfty
  ext y
  simp only [Finset.mem_singleton]
  constructor
  · intro hy
    have hy_not : y ∉ Finset.univ.erase infty := notMem_of_mem_vertexBoundary hy
    by_contra hne_y
    exact hy_not (Finset.mem_erase.mpr ⟨hne_y, Finset.mem_univ y⟩)
  · intro hy
    obtain ⟨w, hw⟩ := hne
    have hw_not : w ∉ Finset.univ.erase infty := notMem_of_mem_vertexBoundary hw
    have hw_eq : w = infty := by
      by_contra hne_w
      exact hw_not (Finset.mem_erase.mpr ⟨hne_w, Finset.mem_univ w⟩)
    have hmem : y = w := hy.trans hw_eq.symm
    rw [hmem]
    exact hw

/-- On a finite connected graph, for every pole `x ≠ infty`, there exists a unique fundamental
solution `Φ` vanishing at `infty`. -/
theorem existsUnique_fundamentalSolution {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {infty x : V} (hx : x ≠ infty) :
    ∃! Φ : V → ℝ, IsFundamentalSolution G infty x Φ := by
  let V' := {v : V // v ≠ infty}
  let extendZero : (V' → ℝ) → V → ℝ := fun f v =>
    if hv : v = infty then 0 else f ⟨v, hv⟩
  have hextend_infty : ∀ f : V' → ℝ, extendZero f infty = 0 := fun f => by
    simp [extendZero]
  have hextend_ne : ∀ (f : V' → ℝ) {v : V} (hv : v ≠ infty),
      extendZero f v = f ⟨v, hv⟩ := fun f v hv => by
    simp [extendZero, hv]
  let L : (V' → ℝ) →ₗ[ℝ] (V' → ℝ) :=
    { toFun := fun f v => -laplacian G (extendZero f) v.1
      map_add' := fun f g => by
        ext v
        have hadd : extendZero (f + g) = extendZero f + extendZero g := by
          ext w
          by_cases hw : w = infty <;> simp [extendZero, hw]
        simp [hadd]
        ring
      map_smul' := fun c f => by
        ext v
        have hsmul : extendZero (c • f) = c • extendZero f := by
          ext w
          by_cases hw : w = infty <;> simp [extendZero, hw]
        simp [hsmul] }
  let D : Finset V := Finset.univ.erase infty
  have hD_ne : D.Nonempty := ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩
  have hinfty : infty ∉ D := Finset.notMem_erase infty Finset.univ
  have hL_inj : Function.Injective L := by
    intro f₁ f₂ hfeq
    have hsub : L (f₁ - f₂) = 0 := by rw [map_sub, hfeq, sub_self]
    have hharm : IsHarmonicOn G D (extendZero (f₁ - f₂)) := by
      intro v hv
      have hv' : v ≠ infty := (Finset.mem_erase.mp hv).1
      have hLv := congr_fun hsub ⟨v, hv'⟩
      change -laplacian G (extendZero (f₁ - f₂)) v = 0 at hLv
      linarith
    have hbdy : ∀ y ∈ vertexBoundary G D, extendZero (f₁ - f₂) y = 0 := by
      intro y hy
      have hy_not : y ∉ D := notMem_of_mem_vertexBoundary hy
      have hy_eq : y = infty := by
        by_contra hne
        exact hy_not (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ y⟩)
      rw [hy_eq]
      exact hextend_infty (f₁ - f₂)
    have hzero := eq_zero_of_harmonic_of_boundary_zero G hconn infty hD_ne hinfty hharm hbdy
    rw [← sub_eq_zero]
    ext v
    have hv_mem : v.1 ∈ D ∪ vertexBoundary G D :=
      Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ v.1⟩)
    have hv_zero := hzero v.1 hv_mem
    rwa [hextend_ne (f₁ - f₂) v.2] at hv_zero
  have hL_surj : Function.Surjective L := LinearMap.surjective_of_injective hL_inj
  obtain ⟨f, hf⟩ := hL_surj (fun v : V' => delta x v.1)
  refine ⟨extendZero f, ⟨hextend_infty f, fun v hv => ?_⟩, fun Ψ hΨ => ?_⟩
  · have hfv := congr_fun hf ⟨v, hv⟩
    simpa [L] using hfv
  · have hlap : ∀ v ∈ D, laplacian G Ψ v = laplacian G (extendZero f) v := by
      intro v hv
      have hv' : v ≠ infty := (Finset.mem_erase.mp hv).1
      have h1 := hΨ.2 v hv'
      have h2 := congr_fun hf ⟨v, hv'⟩
      change -laplacian G (extendZero f) v = delta x v at h2
      linarith
    have hbdy : ∀ y ∈ vertexBoundary G D, Ψ y = extendZero f y := by
      intro y hy
      have hy_not : y ∉ D := notMem_of_mem_vertexBoundary hy
      have hy_eq : y = infty := by
        by_contra hne
        exact hy_not (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ y⟩)
      rw [hy_eq, hΨ.1, hextend_infty f]
    have hcl := eq_on_closure_of_laplacian_eq_of_eq_on_boundary G hconn infty hD_ne hinfty hlap hbdy
    ext v
    by_cases hv : v = infty
    · rw [hv, hΨ.1, hextend_infty f]
    · exact hcl v (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩))

/-- The canonical fundamental solution $\Phi_x$ on `G` with boundary vertex `infty` and pole `x`.
Returns `0` outside the connected-graph, `x ≠ infty` domain. -/
noncomputable def fundamentalSolution (G : SimpleGraph V) [DecidableRel G.Adj]
    (infty x : V) : V → ℝ :=
  by
    classical
    exact if h : G.Connected ∧ x ≠ infty then
      Classical.choose (existsUnique_fundamentalSolution h.1 h.2).exists
    else 0

theorem isFundamentalSolution_fundamentalSolution {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {infty x : V} (hx : x ≠ infty) :
    IsFundamentalSolution G infty x (fundamentalSolution G infty x) := by
  classical
  rw [fundamentalSolution]
  split_ifs with h
  · exact Classical.choose_spec (existsUnique_fundamentalSolution h.1 h.2).exists
  · exact False.elim (h ⟨hconn, hx⟩)

@[simp]
theorem fundamentalSolution_infty (G : SimpleGraph V) [DecidableRel G.Adj] (infty x : V) :
    fundamentalSolution G infty x infty = 0 := by
  classical
  by_cases h : G.Connected ∧ x ≠ infty
  · exact (isFundamentalSolution_fundamentalSolution h.1 h.2).1
  · simp [fundamentalSolution, h]

theorem neg_laplacian_fundamentalSolution {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {infty x v : V} (hx : x ≠ infty) (hv : v ≠ infty) :
    -laplacian G (fundamentalSolution G infty x) v = delta x v :=
  (isFundamentalSolution_fundamentalSolution hconn hx).2 v hv

theorem laplacian_fundamentalSolution {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {infty x v : V} (hx : x ≠ infty) (hv : v ≠ infty) :
    laplacian G (fundamentalSolution G infty x) v = -delta x v := by
  linarith [neg_laplacian_fundamentalSolution hconn hx hv]

theorem eq_fundamentalSolution_of_isFundamentalSolution {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {infty x : V} (hx : x ≠ infty) {Φ : V → ℝ}
    (hΦ : IsFundamentalSolution G infty x Φ) :
    Φ = fundamentalSolution G infty x :=
  (existsUnique_fundamentalSolution hconn hx).unique hΦ
    (isFundamentalSolution_fundamentalSolution hconn hx)

/-- Nonnegativity of the fundamental solution: `0 ≤ fundamentalSolution G infty x v` for all
vertices `v`. -/
theorem fundamentalSolution_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (infty x v : V) :
    0 ≤ fundamentalSolution G infty x v := by
  classical
  by_cases h : G.Connected ∧ x ≠ infty
  · let D : Finset V := Finset.univ.erase infty
    have hinfty : infty ∉ D := Finset.notMem_erase infty Finset.univ
    have hsup : IsSuperharmonicOn G D (fundamentalSolution G infty x) := by
      intro w hw
      have hw' : w ≠ infty := (Finset.mem_erase.mp hw).1
      rw [laplacian_fundamentalSolution h.1 h.2 hw']
      linarith [delta_nonneg x w]
    have hbdy : ∀ y ∈ vertexBoundary G D, 0 ≤ fundamentalSolution G infty x y := by
      intro y hy
      have hy_not : y ∉ D := notMem_of_mem_vertexBoundary hy
      have hy_eq : y = infty := by
        by_contra hne
        exact hy_not (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ y⟩)
      rw [hy_eq, fundamentalSolution_infty]
    have hnn := nonneg_of_superharmonic_of_boundary_nonneg G h.1 infty hinfty hsup hbdy
    by_cases hv : v = infty
    · rw [hv, fundamentalSolution_infty]
    · exact hnn v (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩))
  · simp [fundamentalSolution, h]

/-- The fundamental solution `fundamentalSolution G infty x` attains its global maximum at the
pole `x`. -/
theorem fundamentalSolution_le_self (G : SimpleGraph V) [DecidableRel G.Adj] (infty x v : V) :
    fundamentalSolution G infty x v ≤ fundamentalSolution G infty x x := by
  classical
  by_cases h : G.Connected ∧ x ≠ infty
  · let Φ := fundamentalSolution G infty x
    let D' : Finset V := (Finset.univ.erase infty).erase x
    have hinfty' : infty ∉ D' := fun hm => Finset.notMem_erase infty Finset.univ
      (Finset.mem_of_mem_erase hm)
    have hsub : IsSubharmonicOn G D' (fun z => Φ z - Φ x) := by
      intro w hw
      have hw_x : w ≠ x := (Finset.mem_erase.mp hw).1
      have hw_inf : w ≠ infty := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw)).1
      change 0 ≤ laplacian G (Φ - fun _ => Φ x) w
      rw [laplacian_sub, laplacian_const, sub_zero,
        laplacian_fundamentalSolution h.1 h.2 hw_inf, delta_of_ne hw_x, neg_zero]
    have hbdy : ∀ y ∈ vertexBoundary G D', (fun z => Φ z - Φ x) y ≤ 0 := by
      intro y hy
      have hy_not : y ∉ D' := notMem_of_mem_vertexBoundary hy
      have hy_cases : y = x ∨ y = infty := by
        by_contra hneither
        rw [not_or] at hneither
        exact hy_not (Finset.mem_erase.mpr
          ⟨hneither.1, Finset.mem_erase.mpr ⟨hneither.2, Finset.mem_univ y⟩⟩)
      rcases hy_cases with hy_x | hy_inf
      · simp [hy_x]
      · simp only [Φ, hy_inf, fundamentalSolution_infty, zero_sub, neg_nonpos]
        exact fundamentalSolution_nonneg G infty x x
    have hnp := nonpos_of_subharmonic_of_boundary_nonpos G h.1 infty hinfty' hsub hbdy
    by_cases hv_inf : v = infty
    · rw [hv_inf, fundamentalSolution_infty]
      exact fundamentalSolution_nonneg G infty x x
    · by_cases hv_x : v = x
      · rw [hv_x]
      · have hv_mem : v ∈ D' ∪ vertexBoundary G D' := Finset.mem_union_left _
          (Finset.mem_erase.mpr ⟨hv_x, Finset.mem_erase.mpr ⟨hv_inf, Finset.mem_univ v⟩⟩)
        have hle := hnp v hv_mem
        change Φ v - Φ x ≤ 0 at hle
        linarith
  · simp [fundamentalSolution, h]

end FundamentalSolution

/-! ### Green's Second Identity and Symmetry of the Fundamental Solution -/

section Symmetry

section UnivBoundaries

variable {V : Type*} [Fintype V] [DecidableEq V]

@[simp]
theorem edgeBoundary_univ (G : SimpleGraph V) [DecidableRel G.Adj] (o : EdgeOrientation G) :
    edgeBoundary o Finset.univ = ∅ := by
  rw [edgeBoundary_def]
  ext e
  simp

@[simp]
theorem boundaryIntegral_univ (G : SimpleGraph V) [DecidableRel G.Adj] (o : EdgeOrientation G)
    (i : G.edgeSet → ℝ) :
    boundaryIntegral o Finset.univ i = 0 := by
  rw [boundaryIntegral_def, edgeBoundary_univ, Finset.sum_empty]

end UnivBoundaries

section GreenIdentity

variable {V : Type*} [Fintype V]

/-- On a finite graph, the degree-weighted integral of `laplacian G U` over all vertices
vanishes. -/
theorem degIntegral_univ_laplacian (G : SimpleGraph V) [DecidableRel G.Adj] (U : V → ℝ) :
    degIntegral G Finset.univ (laplacian G U) = 0 := by
  classical
  obtain ⟨o⟩ := nonempty_edgeOrientation G
  have hfun : laplacian G U = div o (grad o U) :=
    funext fun v => (div_grad_eq_laplacian G o U v).symm
  rw [hfun, degIntegral_div_eq_boundaryIntegral, boundaryIntegral_univ]

/-- **Green's second identity** (degree-weighted integral form): the degree-weighted discrete
Laplacian is symmetric. -/
theorem degIntegral_mul_laplacian_symm (G : SimpleGraph V) [DecidableRel G.Adj]
    (Φ₁ Φ₂ : V → ℝ) :
    degIntegral G Finset.univ (fun z => Φ₁ z * laplacian G Φ₂ z) =
      degIntegral G Finset.univ (fun z => Φ₂ z * laplacian G Φ₁ z) := by
  classical
  obtain ⟨o⟩ := nonempty_edgeOrientation G
  have h1 := degIntegral_mul_laplacian_eq G o Finset.univ Φ₁ Φ₂
  have h2 := degIntegral_mul_laplacian_eq G o Finset.univ Φ₂ Φ₁
  rw [boundaryIntegral_univ, zero_sub] at h1 h2
  have hdot : degIntegral G Finset.univ (edgeDot o (grad o Φ₂) (grad o Φ₁)) =
      degIntegral G Finset.univ (edgeDot o (grad o Φ₁) (grad o Φ₂)) := by
    simp only [degIntegral_def]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [edgeDot_comm]
  linarith

/-- **Green's second identity** (explicit sum form):
`∑ z, Φ₁ z * laplacian G Φ₂ z * G.degree z = ∑ z, Φ₂ z * laplacian G Φ₁ z * G.degree z`. -/
theorem sum_mul_laplacian_mul_degree_symm (G : SimpleGraph V) [DecidableRel G.Adj]
    (Φ₁ Φ₂ : V → ℝ) :
    ∑ z : V, Φ₁ z * laplacian G Φ₂ z * (G.degree z : ℝ) =
      ∑ z : V, Φ₂ z * laplacian G Φ₁ z * (G.degree z : ℝ) := by
  simpa [degIntegral_def] using degIntegral_mul_laplacian_symm G Φ₁ Φ₂

end GreenIdentity

section FundamentalSolutionSymmetry

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_fundamentalSolution_mul_laplacian {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {infty a b : V} (hb : b ≠ infty) :
    ∑ z : V, fundamentalSolution G infty a z * laplacian G (fundamentalSolution G infty b) z *
        (G.degree z : ℝ) =
      -((G.degree b : ℝ) * fundamentalSolution G infty a b) := by
  let Φa := fundamentalSolution G infty a
  let Φb := fundamentalSolution G infty b
  rw [← Finset.add_sum_erase Finset.univ
    (fun z => Φa z * laplacian G Φb z * (G.degree z : ℝ)) (Finset.mem_univ infty)]
  have hinf : Φa infty * laplacian G Φb infty * (G.degree infty : ℝ) = 0 := by
    simp [Φa]
  rw [hinf, zero_add]
  have hsub : ∑ z ∈ Finset.univ.erase infty, Φa z * laplacian G Φb z * (G.degree z : ℝ) =
      ∑ z ∈ Finset.univ.erase infty,
        if z = b then -((G.degree b : ℝ) * Φa b) else 0 := by
    refine Finset.sum_congr rfl fun z hz => ?_
    have hz_ne : z ≠ infty := (Finset.mem_erase.mp hz).1
    rw [laplacian_fundamentalSolution hconn hb hz_ne]
    by_cases hzb : z = b
    · subst hzb
      simp [delta_self]
      ring
    · simp [hzb]
  rw [hsub, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · exact False.elim (hmem (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩))

/-- **Repaired fundamental solution symmetry**: on any finite connected graph, for `x ≠ infty` and
`v ≠ infty`, `#∂{v} * Φ_x(v) = #∂{x} * Φ_v(x)`. -/
theorem degree_mul_fundamentalSolution_symm {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {infty x v : V} (hx : x ≠ infty) (hv : v ≠ infty) :
    (G.degree v : ℝ) * fundamentalSolution G infty x v =
      (G.degree x : ℝ) * fundamentalSolution G infty v x := by
  have hsymm := sum_mul_laplacian_mul_degree_symm G
    (fundamentalSolution G infty x) (fundamentalSolution G infty v)
  rw [sum_fundamentalSolution_mul_laplacian hconn hv,
    sum_fundamentalSolution_mul_laplacian hconn hx] at hsymm
  linarith

/-- On vertices of equal degree (in particular on regular graphs), the fundamental solution is
unweighted-symmetric: `Φ_x(v) = Φ_v(x)`. -/
theorem fundamentalSolution_symm_of_degree_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {infty x v : V} (hx : x ≠ infty) (hv : v ≠ infty)
    (hdeg : G.degree x = G.degree v) :
    fundamentalSolution G infty x v = fundamentalSolution G infty v x := by
  have hpos : 0 < G.degree x := (hconn.preconnected x infty).degree_pos_left hx
  have hne : (G.degree x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  have hmul := degree_mul_fundamentalSolution_symm hconn hx hv
  rw [← hdeg] at hmul
  exact mul_left_cancel₀ hne hmul

end FundamentalSolutionSymmetry

end Symmetry

/-! ### Newtonian Potential -/

section LaplacianSum

variable {V : Type*} [Fintype V]

/-- Linearity of the discrete Laplacian over finite sums of scalar fields. -/
theorem laplacian_sum {ι : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset ι) (f : ι → V → ℝ) (v : V) :
    laplacian G (fun w => ∑ i ∈ s, f i w) v = ∑ i ∈ s, laplacian G (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun w => ∑ i ∈ insert a s, f i w) = f a + fun w => ∑ i ∈ s, f i w := by
      ext w
      exact Finset.sum_insert ha
    rw [hfun, laplacian_add, ih, Finset.sum_insert ha]

end LaplacianSum

section NewtonianPotential

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Newtonian potential $\Phi^\mu(v) = \sum_{x \neq \infty} \mu(x) \Phi_x(v)$ associated to
a vertex weight `μ : V → ℝ` and boundary vertex `infty`. -/
noncomputable def newtonianPotential (G : SimpleGraph V) [DecidableRel G.Adj] (infty : V)
    (μ : V → ℝ) (v : V) : ℝ :=
  ∑ x ∈ Finset.univ.erase infty, μ x * fundamentalSolution G infty x v

theorem newtonianPotential_def (G : SimpleGraph V) [DecidableRel G.Adj] (infty : V)
    (μ : V → ℝ) (v : V) :
    newtonianPotential G infty μ v =
      ∑ x ∈ Finset.univ.erase infty, μ x * fundamentalSolution G infty x v :=
  rfl

@[simp]
theorem newtonianPotential_infty (G : SimpleGraph V) [DecidableRel G.Adj] (infty : V)
    (μ : V → ℝ) :
    newtonianPotential G infty μ infty = 0 := by
  simp [newtonianPotential]

/-- The Newtonian potential solves the Poisson equation `-Δ Φ^μ = μ` on `V \ {infty}`. -/
theorem neg_laplacian_newtonianPotential {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {infty : V} (μ : V → ℝ) {v : V} (hv : v ≠ infty) :
    -laplacian G (newtonianPotential G infty μ) v = μ v := by
  have hfun : newtonianPotential G infty μ =
      fun w => ∑ x ∈ Finset.univ.erase infty, (μ x • fundamentalSolution G infty x) w := by
    ext w
    simp [newtonianPotential, Pi.smul_apply, smul_eq_mul]
  rw [hfun, laplacian_sum G (Finset.univ.erase infty)
    (fun x => μ x • fundamentalSolution G infty x) v, ← Finset.sum_neg_distrib]
  have hterms : ∑ x ∈ Finset.univ.erase infty,
        -laplacian G (μ x • fundamentalSolution G infty x) v =
      ∑ x ∈ Finset.univ.erase infty, if x = v then μ v else 0 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx_ne : x ≠ infty := (Finset.mem_erase.mp hx).1
    rw [laplacian_smul]
    have hneg : -(μ x * laplacian G (fundamentalSolution G infty x) v) =
        μ x * (-laplacian G (fundamentalSolution G infty x) v) := by ring
    rw [hneg, neg_laplacian_fundamentalSolution hconn hx_ne hv]
    by_cases hxv : x = v
    · subst hxv; simp
    · simp [hxv, delta_of_ne (Ne.symm hxv)]
  rw [hterms, Finset.sum_ite_eq']
  simp [Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩]

/-- Nonnegativity of the Newtonian potential for nonnegative weights on `V \ {infty}`. -/
theorem newtonianPotential_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (infty : V)
    {μ : V → ℝ} (hμ : ∀ x : V, x ≠ infty → 0 ≤ μ x) (v : V) :
    0 ≤ newtonianPotential G infty μ v := by
  rw [newtonianPotential]
  refine Finset.sum_nonneg fun x hx => ?_
  have hx_ne : x ≠ infty := (Finset.mem_erase.mp hx).1
  exact mul_nonneg (hμ x hx_ne) (fundamentalSolution_nonneg G infty x v)

@[simp]
theorem newtonianPotential_zero (G : SimpleGraph V) [DecidableRel G.Adj] (infty : V) (v : V) :
    newtonianPotential G infty 0 v = 0 := by
  simp [newtonianPotential]

@[simp]
theorem newtonianPotential_add (G : SimpleGraph V) [DecidableRel G.Adj] (infty : V)
    (μ ν : V → ℝ) (v : V) :
    newtonianPotential G infty (μ + ν) v =
      newtonianPotential G infty μ v + newtonianPotential G infty ν v := by
  simp only [newtonianPotential, Pi.add_apply, add_mul, Finset.sum_add_distrib]

@[simp]
theorem newtonianPotential_sub (G : SimpleGraph V) [DecidableRel G.Adj] (infty : V)
    (μ ν : V → ℝ) (v : V) :
    newtonianPotential G infty (μ - ν) v =
      newtonianPotential G infty μ v - newtonianPotential G infty ν v := by
  simp only [newtonianPotential, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

@[simp]
theorem newtonianPotential_neg (G : SimpleGraph V) [DecidableRel G.Adj] (infty : V)
    (μ : V → ℝ) (v : V) :
    newtonianPotential G infty (-μ) v = -newtonianPotential G infty μ v := by
  simp only [newtonianPotential, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

@[simp]
theorem newtonianPotential_smul (G : SimpleGraph V) [DecidableRel G.Adj] (infty : V)
    (c : ℝ) (μ : V → ℝ) (v : V) :
    newtonianPotential G infty (c • μ) v = c * newtonianPotential G infty μ v := by
  simp only [newtonianPotential, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Degree-weighted symmetry identity for the Newtonian potential at `v ≠ infty`. -/
theorem degree_mul_newtonianPotential_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {infty : V} (μ : V → ℝ) {v : V} (hv : v ≠ infty) :
    (G.degree v : ℝ) * newtonianPotential G infty μ v =
      ∑ x ∈ Finset.univ.erase infty,
        μ x * (G.degree x : ℝ) * fundamentalSolution G infty v x := by
  rw [newtonianPotential, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx_ne : x ≠ infty := (Finset.mem_erase.mp hx).1
  have hsymm := degree_mul_fundamentalSolution_symm hconn hx_ne hv
  calc
    (G.degree v : ℝ) * (μ x * fundamentalSolution G infty x v)
      = μ x * ((G.degree v : ℝ) * fundamentalSolution G infty x v) := by ring
    _ = μ x * ((G.degree x : ℝ) * fundamentalSolution G infty v x) := by rw [hsymm]
    _ = μ x * (G.degree x : ℝ) * fundamentalSolution G infty v x := by ring

/-- Pointwise upper bound on the Newtonian potential in terms of the degree-weighted total mass on
`V \ {infty}`. -/
theorem newtonianPotential_le_of_weighted_mass_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {infty : V} {μ : V → ℝ} (hμ : ∀ x : V, x ≠ infty → 0 ≤ μ x) {M : ℝ}
    (hmass : ∑ x ∈ Finset.univ.erase infty, μ x * (G.degree x : ℝ) ≤ M) (v : V) :
    newtonianPotential G infty μ v ≤ M * fundamentalSolution G infty v v := by
  by_cases hv : v = infty
  · subst hv
    simp
  · have hpos : 0 < G.degree v := (hconn.preconnected v infty).degree_pos_left hv
    have hdeg_one : (1 : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast hpos
    have hpot_nn : 0 ≤ newtonianPotential G infty μ v :=
      newtonianPotential_nonneg G infty hμ v
    have hstep1 : newtonianPotential G infty μ v ≤
        (G.degree v : ℝ) * newtonianPotential G infty μ v :=
      le_mul_of_one_le_left hpot_nn hdeg_one
    have hstep2 : (G.degree v : ℝ) * newtonianPotential G infty μ v ≤
        (∑ x ∈ Finset.univ.erase infty, μ x * (G.degree x : ℝ)) *
          fundamentalSolution G infty v v := by
      rw [degree_mul_newtonianPotential_eq hconn μ hv, Finset.sum_mul]
      refine Finset.sum_le_sum fun x hx => ?_
      have hx_ne : x ≠ infty := (Finset.mem_erase.mp hx).1
      have hw_nn : 0 ≤ μ x * (G.degree x : ℝ) := mul_nonneg (hμ x hx_ne) (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_left (fundamentalSolution_le_self G infty v x) hw_nn
    have hstep3 : (∑ x ∈ Finset.univ.erase infty, μ x * (G.degree x : ℝ)) *
          fundamentalSolution G infty v v ≤
        M * fundamentalSolution G infty v v :=
      mul_le_mul_of_nonneg_right hmass (fundamentalSolution_nonneg G infty v v)
    exact hstep1.trans (hstep2.trans hstep3)

end NewtonianPotential

/-! ### Examples and Counterexample -/

section Examples

private lemma pathGraph_three_neighborFinset_zero :
    (SimpleGraph.pathGraph 3).neighborFinset 0 = {1} := by
  ext w; fin_cases w <;> simp [SimpleGraph.pathGraph_adj]

private lemma pathGraph_three_neighborFinset_one :
    (SimpleGraph.pathGraph 3).neighborFinset 1 = {0, 2} := by
  ext w; fin_cases w <;> simp [SimpleGraph.pathGraph_adj]

private lemma pathGraph_three_degree_zero : (SimpleGraph.pathGraph 3).degree 0 = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, pathGraph_three_neighborFinset_zero]; simp

private lemma pathGraph_three_degree_one : (SimpleGraph.pathGraph 3).degree 1 = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, pathGraph_three_neighborFinset_one]; simp

private lemma pathGraph_three_isFundamentalSolution_zero :
    IsFundamentalSolution (SimpleGraph.pathGraph 3) 2 0 ![2, 1, 0] := by
  refine ⟨rfl, fun v hv => ?_⟩
  fin_cases v
  · simp [laplacian_def, pathGraph_three_neighborFinset_zero, pathGraph_three_degree_zero]
    norm_num
  · simp [laplacian_def, pathGraph_three_neighborFinset_one, pathGraph_three_degree_one]
  · exact False.elim (hv rfl)

private lemma pathGraph_three_isFundamentalSolution_one :
    IsFundamentalSolution (SimpleGraph.pathGraph 3) 2 1 ![2, 2, 0] := by
  refine ⟨rfl, fun v hv => ?_⟩
  fin_cases v
  · simp [laplacian_def, pathGraph_three_neighborFinset_zero, pathGraph_three_degree_zero]
  · simp [laplacian_def, pathGraph_three_neighborFinset_one, pathGraph_three_degree_one]
    norm_num
  · exact False.elim (hv rfl)

/-- Explicit counterexample on `SimpleGraph.pathGraph 3` showing that unweighted symmetry
`Φ_x(v) = Φ_v(x)` fails when `G.degree x ≠ G.degree v`, whereas the degree-weighted identity
`(G.degree v : ℝ) * Φ_x(v) = (G.degree x : ℝ) * Φ_v(x)` holds. Here `infty = 2`, `x = 0`,
`v = 1`, `Φ_0 = (2, 1, 0)`, and `Φ_1 = (2, 2, 0)`. -/
theorem pathGraph_three_fundamentalSolution_counterexample :
    let G := SimpleGraph.pathGraph 3
    G.Connected ∧ (0 : Fin 3) ≠ 2 ∧ (1 : Fin 3) ≠ 2 ∧ (0 : Fin 3) ≠ 1 ∧
      fundamentalSolution G 2 0 1 = 1 ∧
      fundamentalSolution G 2 1 0 = 2 ∧
      fundamentalSolution G 2 0 1 ≠ fundamentalSolution G 2 1 0 ∧
      (G.degree 1 : ℝ) * fundamentalSolution G 2 0 1 =
        (G.degree 0 : ℝ) * fundamentalSolution G 2 1 0 := by
  have hconn : (SimpleGraph.pathGraph 3).Connected := SimpleGraph.connected_pathGraph_add_one 2
  have heq0 : (![2, 1, 0] : Fin 3 → ℝ) = fundamentalSolution (SimpleGraph.pathGraph 3) 2 0 :=
    eq_fundamentalSolution_of_isFundamentalSolution hconn (by decide)
      pathGraph_three_isFundamentalSolution_zero
  have heq1 : (![2, 2, 0] : Fin 3 → ℝ) = fundamentalSolution (SimpleGraph.pathGraph 3) 2 1 :=
    eq_fundamentalSolution_of_isFundamentalSolution hconn (by decide)
      pathGraph_three_isFundamentalSolution_one
  have hv01 : fundamentalSolution (SimpleGraph.pathGraph 3) 2 0 1 = 1 := by
    rw [← heq0]; rfl
  have hv10 : fundamentalSolution (SimpleGraph.pathGraph 3) 2 1 0 = 2 := by
    rw [← heq1]; rfl
  refine ⟨hconn, by decide, by decide, by decide, hv01, hv10, ?_, ?_⟩
  · rw [hv01, hv10]; norm_num
  · rw [hv01, hv10, pathGraph_three_degree_one, pathGraph_three_degree_zero]
    norm_num

/-- Non-vacuity witness for `newtonianPotential` on `SimpleGraph.pathGraph 3` with boundary
vertex `infty = 2` and constant unit weight `μ = 1`. -/
theorem pathGraph_three_newtonianPotential_witness :
    let G := SimpleGraph.pathGraph 3
    let μ : Fin 3 → ℝ := fun _ => 1
    newtonianPotential G 2 μ 0 = 4 ∧
      newtonianPotential G 2 μ 1 = 3 ∧
      newtonianPotential G 2 μ 2 = 0 ∧
      -laplacian G (newtonianPotential G 2 μ) 0 = 1 ∧
      -laplacian G (newtonianPotential G 2 μ) 1 = 1 := by
  have hconn : (SimpleGraph.pathGraph 3).Connected := SimpleGraph.connected_pathGraph_add_one 2
  have hΦ0 : fundamentalSolution (SimpleGraph.pathGraph 3) 2 0 = (![2, 1, 0] : Fin 3 → ℝ) :=
    (eq_fundamentalSolution_of_isFundamentalSolution hconn (by decide)
      pathGraph_three_isFundamentalSolution_zero).symm
  have hΦ1 : fundamentalSolution (SimpleGraph.pathGraph 3) 2 1 = (![2, 2, 0] : Fin 3 → ℝ) :=
    (eq_fundamentalSolution_of_isFundamentalSolution hconn (by decide)
      pathGraph_three_isFundamentalSolution_one).symm
  have herase : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
  have h0 : newtonianPotential (SimpleGraph.pathGraph 3) 2 (fun _ => 1) 0 = 4 := by
    rw [newtonianPotential, herase]
    simp [hΦ0, hΦ1]
    norm_num
  have h1 : newtonianPotential (SimpleGraph.pathGraph 3) 2 (fun _ => 1) 1 = 3 := by
    rw [newtonianPotential, herase]
    simp [hΦ0, hΦ1]
    norm_num
  refine ⟨h0, h1, newtonianPotential_infty _ _ _, ?_, ?_⟩
  · exact neg_laplacian_newtonianPotential hconn (fun _ => 1) (by decide)
  · exact neg_laplacian_newtonianPotential hconn (fun _ => 1) (by decide)

end Examples

end Papers.arxiv_2505_17289
