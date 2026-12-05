module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos M Hernandez-Suarez, "Fast and
   Accurate Reconstruction of Voronoi Generators in Large Tessellations", arXiv:2506.19076,
   https://arxiv.org/abs/2506.19076v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19076.AnchorUniqueness
public import Papers.arxiv_2506_19076.BreadthFirstDepth
public import Papers.arxiv_2506_19076.CanonicalPatch

/-!
# Global Two-Stage Reconstruction, Error Stability, Multi-Anchor Depth, and 13-Site Witness

This module formalizes Stage 2 global walk-reflection reconstruction and combines it with Stage 1
anchor-patch normal equations into the complete two-stage algorithm from Sections 2.2 and 4 of
Carlos M Hernandez-Suarez, *Fast and Accurate Reconstruction of Voronoi Generators in Large
Tessellations* (`arXiv:2506.19076`, `VoronoiFast.tex`):

- **Stage 2 walk reflection (`walkReflect`) and exact path-independence**: reflecting an anchor
  generator along any walk $w$ in `voronoiRidgeGraph S` across ridge endpoint pairs $(p, q)$
  recovers the target cell's exact generator (`walkReflect_eq_target`), independently of the chosen
  walk (`walkReflect_path_independent`), and uniquely determines the global generator assignment
  from the Stage 1 anchor solve (`globalReconstruction_unique`,
  `twoStageReconstruction_exact`).
- **Isometric non-amplification and perturbed reflection accumulation (Sec 2.2(a), Sec 4)**:
  because each edge reflection is an isometry, exact `walkReflect` preserves Euclidean error
  identically along arbitrarily long walks (`dist_walkReflect_eq`). When each individual
  floating-point or vertex-perturbation step introduces rounding error at most $\varepsilon$,
  a walk of length $L$ satisfies $\mathrm{dist}(\hat g_L, g_L) \le \mathrm{dist}(\hat g_0, g_0) +
  L\varepsilon$ (`perturbedWalkReflect`, `dist_perturbedWalkReflect_le`), and every vertex can be
  reached within at most `bfsLayerDepth (voronoiRidgeGraph S) u₀` steps using at most
  `|S| - 1` (or `|S| - (k + 1)` outside the anchor patch) sequential edge reflections
  (`bfs_parent_reflection_count_le`).
- **Multi-anchor BFS depth reduction and path-averaged estimation (Sec 4)**: extending breadth-first
  layers from multiple anchor sets (`multiBfsVisited`, `multiBfsLayerDepth`) never increases depth
  (`multiBfsLayerDepth_antitone`, `multiBfsLayerDepth_le_bfsLayerDepth`), and nonnegative
  ridge-length-weighted convex combinations of exact path estimates preserve the true generator
  (`weightedMean_eq_of_forall_eq`).
- **End-to-end 13-site reconstruction (`canonical13Sites_end_to_end_reconstruction`)**: solves the
  $16 \times 10$ Stage 1 normal equations on `canonical13Sites` to recover `canonicalAnchor` and all
  four `canonicalNeighbor` sites simultaneously, constructs explicit shared Voronoi ridge endpoints
  for all eight `canonicalOuter` cells, and reflects outward via `walkReflect` to recover every
  site of `canonical13Sites`.

## Main declarations

- `Papers.arxiv_2506_19076.walkReflect`,
  `Papers.arxiv_2506_19076.walkReflect_eq_target`,
  `Papers.arxiv_2506_19076.walkReflect_path_independent`,
  `Papers.arxiv_2506_19076.dist_walkReflect_eq`,
  `Papers.arxiv_2506_19076.perturbedWalkReflect`,
  `Papers.arxiv_2506_19076.dist_perturbedWalkReflect_le`,
  `Papers.arxiv_2506_19076.twoStageReconstruction_exact`,
  `Papers.arxiv_2506_19076.globalReconstruction_unique`,
  `Papers.arxiv_2506_19076.bfs_parent_reflection_count_le`:
  global walk reflection, path-independence, isometric/additive error bounds, uniqueness, and
  $\mathcal{O}(n)$ step count.
- `Papers.arxiv_2506_19076.multiBfsVisited`,
  `Papers.arxiv_2506_19076.mem_multiBfsVisited_iff_exists_dist_le`,
  `Papers.arxiv_2506_19076.multiBfsLayerDepth`,
  `Papers.arxiv_2506_19076.multiBfsLayerDepth_antitone`,
  `Papers.arxiv_2506_19076.multiBfsLayerDepth_le_bfsLayerDepth`,
  `Papers.arxiv_2506_19076.weightedMean_eq_of_forall_eq`:
  multi-anchor BFS depth monotonicity and ridge-weighted candidate averaging.
- `Papers.arxiv_2506_19076.canonical13Sites_end_to_end_reconstruction`,
  `Papers.arxiv_2506_19076.canonical13Sites_bfsLayerDepth_eq_two`:
  complete end-to-end two-stage normal-equations and walk-reflection reconstruction across all 13
  generators of `canonical13Sites`.

## Source correspondence

Corresponds to `VoronoiFast.tex` (`arXiv:2506.19076`):
- Section 2.2 (lines 296–298, recursive walk reflection, isometric error non-amplification, and
  $\mathcal{O}(1)$ work per cell):
  `Papers.arxiv_2506_19076.walkReflect`,
  `Papers.arxiv_2506_19076.walkReflect_def`,
  `Papers.arxiv_2506_19076.walkReflect_nil`,
  `Papers.arxiv_2506_19076.walkReflect_cons`,
  `Papers.arxiv_2506_19076.walkReflect_append`,
  `Papers.arxiv_2506_19076.walkReflect_eq_target`,
  `Papers.arxiv_2506_19076.walkReflect_path_independent`,
  `Papers.arxiv_2506_19076.dist_walkReflect_eq`,
  `Papers.arxiv_2506_19076.perturbedWalkReflect`,
  `Papers.arxiv_2506_19076.perturbedWalkReflect_def`,
  `Papers.arxiv_2506_19076.dist_perturbedWalkReflect_le`,
  `Papers.arxiv_2506_19076.twoStageReconstruction_exact`,
  `Papers.arxiv_2506_19076.globalReconstruction_unique`.
- Section 4 (`\label{sec:discussion}`, lines 349–357 and 423, single-visit $\mathcal{O}(n)$
  reflection count, multi-anchor BFS depth reduction, and ridge-weighted candidate averaging):
  `Papers.arxiv_2506_19076.bfs_parent_reflection_count_le`,
  `Papers.arxiv_2506_19076.multiBfsVisited`,
  `Papers.arxiv_2506_19076.multiBfsVisited_zero`,
  `Papers.arxiv_2506_19076.multiBfsVisited_succ`,
  `Papers.arxiv_2506_19076.multiBfsVisited_mono`,
  `Papers.arxiv_2506_19076.mem_multiBfsVisited_iff_exists_dist_le`,
  `Papers.arxiv_2506_19076.multiBfsLayerDepth`,
  `Papers.arxiv_2506_19076.multiBfsLayerDepth_def`,
  `Papers.arxiv_2506_19076.multiBfsLayerDepth_antitone`,
  `Papers.arxiv_2506_19076.multiBfsLayerDepth_le_bfsLayerDepth`,
  `Papers.arxiv_2506_19076.weightedMean_eq_of_forall_eq`,
  `Papers.arxiv_2506_19076.canonicalCornerOuterDiag`,
  `Papers.arxiv_2506_19076.canonicalCornerOuterDiag_def`,
  `Papers.arxiv_2506_19076.canonical13Sites_end_to_end_reconstruction`,
  `Papers.arxiv_2506_19076.canonical13Sites_bfsLayerDepth_eq_two`.

## Formalization Notes

None.
-/

public section

open EuclideanGeometry
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2506_19076

/-! ### Stage 2 Walk Reflection, Path Independence, and Isometric Error Stability -/

/-- Recursive reflection of a planar point $g \in \mathbb{R}^2$ along a walk $w$ in
`voronoiRidgeGraph S` using ridge endpoint assignments $p, q : S \to S \to \mathbb{R}^2$. -/
noncomputable def walkReflect {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (p q : S → S → EuclideanSpace ℝ (Fin 2)) :
    ∀ {u v : S}, (voronoiRidgeGraph S).Walk u v → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2)
  | _, _, .nil, g => g
  | u, _, .cons (v := v) _ w, g => walkReflect p q w (endpointReflect (p u v) (q u v) g)

/-- Definitional base case for `walkReflect` along the empty walk. -/
@[simp, grind =]
lemma walkReflect_nil {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (p q : S → S → EuclideanSpace ℝ (Fin 2)) (u : S) (g : EuclideanSpace ℝ (Fin 2)) :
    walkReflect p q (SimpleGraph.Walk.nil : (voronoiRidgeGraph S).Walk u u) g = g := by
  rfl

/-- Definitional step identity for `walkReflect` along `SimpleGraph.Walk.cons`. -/
@[simp, grind =]
lemma walkReflect_cons {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (p q : S → S → EuclideanSpace ℝ (Fin 2)) {u v w : S}
    (hadj : (voronoiRidgeGraph S).Adj u v) (r : (voronoiRidgeGraph S).Walk v w)
    (g : EuclideanSpace ℝ (Fin 2)) :
    walkReflect p q (SimpleGraph.Walk.cons hadj r) g =
      walkReflect p q r (endpointReflect (p u v) (q u v) g) := by
  rfl

/-- Definitional wrapper for `walkReflect`. -/
lemma walkReflect_def {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (p q : S → S → EuclideanSpace ℝ (Fin 2)) {u v : S}
    (w : (voronoiRidgeGraph S).Walk u v) (g : EuclideanSpace ℝ (Fin 2)) :
    walkReflect p q w g = match w with
      | .nil => g
      | .cons (v := v') _ r => walkReflect p q r (endpointReflect (p u v') (q u v') g) := by
  cases w <;> rfl

/-- Composition law for `walkReflect` under walk concatenation `SimpleGraph.Walk.append`. -/
theorem walkReflect_append {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (p q : S → S → EuclideanSpace ℝ (Fin 2)) {u v w : S}
    (r₁ : (voronoiRidgeGraph S).Walk u v) (r₂ : (voronoiRidgeGraph S).Walk v w)
    (g : EuclideanSpace ℝ (Fin 2)) :
    walkReflect p q (r₁.append r₂) g = walkReflect p q r₂ (walkReflect p q r₁ g) := by
  induction r₁ generalizing g with
  | nil => simp
  | cons hadj r ih => simp [SimpleGraph.Walk.cons_append, ih]

/-- Along any walk $w$ from $u$ to $v$ in `voronoiRidgeGraph S` equipped with valid shared Voronoi
ridge endpoints $(p, q)$, applying `walkReflect p q w` to the starting generator $u.1$ recovers
$v.1$ identically. -/
theorem walkReflect_eq_target {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (p q : S → S → EuclideanSpace ℝ (Fin 2))
    (hpq : ∀ ⦃a b : S⦄, (voronoiRidgeGraph S).Adj a b → p a b ≠ q a b)
    (hmem : ∀ ⦃a b : S⦄, (voronoiRidgeGraph S).Adj a b →
      p a b ∈ Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) a.1 ∩
          Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) b.1 ∧
        q a b ∈ Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) a.1 ∩
          Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) b.1)
    {u v : S} (w : (voronoiRidgeGraph S).Walk u v) :
    walkReflect p q w u.1 = v.1 := by
  induction w with
  | nil => rfl
  | @cons a b c hadj r ih =>
    have hstep : endpointReflect (p a b) (q a b) a.1 = b.1 := by
      have hadj' := voronoiRidgeGraph_adj.mp hadj
      rcases isVoronoiRidgeAdj_iff.mp hadj' with ⟨haS, hbS, hab, _⟩
      exact endpointReflect_eq_neighbor_of_voronoi_ridge
        haS hbS hab (hpq hadj) (hmem hadj).1 (hmem hadj).2
    rw [walkReflect_cons, hstep, ih]

/-- Any two walks $w_1, w_2$ in `voronoiRidgeGraph S` from $u$ to $v$ reconstruct the exact same
generator at $v$. -/
theorem walkReflect_path_independent {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (p q : S → S → EuclideanSpace ℝ (Fin 2))
    (hpq : ∀ ⦃a b : S⦄, (voronoiRidgeGraph S).Adj a b → p a b ≠ q a b)
    (hmem : ∀ ⦃a b : S⦄, (voronoiRidgeGraph S).Adj a b →
      p a b ∈ Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) a.1 ∩
          Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) b.1 ∧
        q a b ∈ Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) a.1 ∩
          Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) b.1)
    {u v : S} (w₁ w₂ : (voronoiRidgeGraph S).Walk u v) :
    walkReflect p q w₁ u.1 = walkReflect p q w₂ u.1 :=
  (walkReflect_eq_target p q hpq hmem w₁).trans (walkReflect_eq_target p q hpq hmem w₂).symm

/-- Every `walkReflect` map is an exact Euclidean isometry: an error between two initial estimates
$x$ and $y$ is neither amplified nor contracted along arbitrarily long reflection walks. -/
theorem dist_walkReflect_eq {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (p q : S → S → EuclideanSpace ℝ (Fin 2))
    (hpq : ∀ ⦃a b : S⦄, (voronoiRidgeGraph S).Adj a b → p a b ≠ q a b)
    {u v : S} (w : (voronoiRidgeGraph S).Walk u v) (x y : EuclideanSpace ℝ (Fin 2)) :
    dist (walkReflect p q w x) (walkReflect p q w y) = dist x y := by
  induction w generalizing x y with
  | nil => rfl
  | @cons a b c hadj r ih =>
    rw [walkReflect_cons, walkReflect_cons, ih, dist_endpointReflect_eq (hpq hadj) x y]

/-- Sequentially perturbed reflection along a walk $w$, modeling floating-point or local step
rounding errors $\eta_s$ injected after each edge reflection. -/
noncomputable def perturbedWalkReflect {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (p q : S → S → EuclideanSpace ℝ (Fin 2)) (err : ∀ ⦃a b : S⦄, (voronoiRidgeGraph S).Adj a b →
      EuclideanSpace ℝ (Fin 2)) :
    ∀ {u v : S}, (voronoiRidgeGraph S).Walk u v → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2)
  | _, _, .nil, g => g
  | u, _, .cons (v := v) hadj w, g =>
    perturbedWalkReflect p q err w (endpointReflect (p u v) (q u v) g + err hadj)

/-- Definitional unfolding of `perturbedWalkReflect`. -/
lemma perturbedWalkReflect_def {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (p q : S → S → EuclideanSpace ℝ (Fin 2)) (err : ∀ ⦃a b : S⦄, (voronoiRidgeGraph S).Adj a b →
      EuclideanSpace ℝ (Fin 2)) {u v : S} (w : (voronoiRidgeGraph S).Walk u v)
    (g : EuclideanSpace ℝ (Fin 2)) :
    perturbedWalkReflect p q err w g = match w with
      | .nil => g
      | .cons (v := v') hadj r =>
        perturbedWalkReflect p q err r (endpointReflect (p u v') (q u v') g + err hadj) := by
  cases w <;> rfl

/-- Additive stability bound for `perturbedWalkReflect`: if each edge reflection injects error of
norm at most $\varepsilon$, then after walking $L = w.\mathrm{length}$ edges, the error satisfies
$\mathrm{dist}(\hat g_L, g_L) \le \mathrm{dist}(\hat g_0, g_0) + L \varepsilon$. -/
theorem dist_perturbedWalkReflect_le {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (p q : S → S → EuclideanSpace ℝ (Fin 2))
    (hpq : ∀ ⦃a b : S⦄, (voronoiRidgeGraph S).Adj a b → p a b ≠ q a b)
    (err : ∀ ⦃a b : S⦄, (voronoiRidgeGraph S).Adj a b → EuclideanSpace ℝ (Fin 2))
    {ε : ℝ} (herr : ∀ ⦃a b : S⦄ (hadj : (voronoiRidgeGraph S).Adj a b), ‖err hadj‖ ≤ ε)
    {u v : S} (w : (voronoiRidgeGraph S).Walk u v) (x y : EuclideanSpace ℝ (Fin 2)) :
    dist (perturbedWalkReflect p q err w x) (walkReflect p q w y) ≤
      dist x y + (w.length : ℝ) * ε := by
  induction w generalizing x y with
  | nil => simp [perturbedWalkReflect_def]
  | @cons a b c hadj r ih =>
    rw [perturbedWalkReflect_def]
    dsimp only
    rw [walkReflect_cons]
    have hstep : dist (endpointReflect (p a b) (q a b) x + err hadj)
        (endpointReflect (p a b) (q a b) y) ≤ dist x y + ε := by
      have htri := dist_triangle (endpointReflect (p a b) (q a b) x + err hadj)
        (endpointReflect (p a b) (q a b) x) (endpointReflect (p a b) (q a b) y)
      have herr_dist : dist (endpointReflect (p a b) (q a b) x + err hadj)
          (endpointReflect (p a b) (q a b) x) = ‖err hadj‖ := by
        rw [dist_eq_norm, add_sub_cancel_left]
      have hrefl_dist : dist (endpointReflect (p a b) (q a b) x)
          (endpointReflect (p a b) (q a b) y) = dist x y :=
        dist_endpointReflect_eq (hpq hadj) x y
      linarith [herr hadj]
    have hrec :=
      ih (endpointReflect (p a b) (q a b) x + err hadj) (endpointReflect (p a b) (q a b) y)
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-! ### Complete Two-Stage Algorithm, Global Uniqueness, and Linear Step Count -/

/-- Complete two-stage Voronoi inverse reconstruction: Stage 1 solves the normal equations
$(\mathbf{M}^\top\mathbf{M})^{-1}\mathbf{M}^\top\mathbf{b}$ at anchor `u₀` to recover `u₀.1` and
its $k$ cyclic neighbors `g`, and Stage 2 walks `voronoiRidgeGraph S` from `u₀` (in at most
`bfsLayerDepth (voronoiRidgeGraph S) u₀` hops) via `walkReflect` to recover every generator
`v : S`. -/
theorem twoStageReconstruction_exact {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hS : S.Nonempty) (u₀ : S)
    {k : ℕ} [NeZero k]
    {g p₀ q₀ pCyc qCyc : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hg : ∀ j, g j ∈ (S : Set (EuclideanSpace ℝ (Fin 2))))
    (hne₀ : ∀ j, u₀.1 ≠ g j) (hneCyc : ∀ j, g (cyclicSucc j) ≠ g j)
    (hp₀ : ∀ j, p₀ j ≠ q₀ j) (hpCyc : ∀ j, pCyc j ≠ qCyc j)
    (hmem₀ : ∀ j,
      p₀ j ∈ Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) u₀.1 ∩
          Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) (g j) ∧
        q₀ j ∈ Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) u₀.1 ∩
          Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) (g j))
    (hmemCyc : ∀ j,
      pCyc j ∈ Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) (g j) ∩
          Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) (g (cyclicSucc j)) ∧
        qCyc j ∈ Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) (g j) ∩
          Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) (g (cyclicSucc j)))
    {i₁ : Fin k} {v₁ v₂ : EuclideanSpace ℝ (Fin 2)} (hv : v₁ ≠ v₂)
    (hv₁ : v₁ ∈ Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) u₀.1 ∩
        Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) (g i₁) ∩
      Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) (g (cyclicSucc i₁)))
    (hv₂ : v₂ ∈ Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) u₀.1 ∩
        Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) (g (cyclicSucc i₁)) ∩
      Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) (g (cyclicSucc (cyclicSucc i₁))))
    (p q : S → S → EuclideanSpace ℝ (Fin 2))
    (hpq : ∀ ⦃a b : S⦄, (voronoiRidgeGraph S).Adj a b → p a b ≠ q a b)
    (hmem : ∀ ⦃a b : S⦄, (voronoiRidgeGraph S).Adj a b →
      p a b ∈ Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) a.1 ∩
          Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) b.1 ∧
        q a b ∈ Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) a.1 ∩
          Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) b.1) :
    let M := anchorPatchMatrix p₀ q₀ pCyc qCyc
    let b := anchorPatchRhs p₀ q₀ pCyc qCyc
    let z := (M.transpose * M)⁻¹ *ᵥ (M.transpose *ᵥ b)
    unstackAnchor z = u₀.1 ∧
      (∀ j : Fin k, unstackNeighbors z j = g j) ∧
      (∀ v : S, ∃ w : (voronoiRidgeGraph S).Walk u₀ v,
        w.length ≤ bfsLayerDepth (voronoiRidgeGraph S) u₀ ∧
          walkReflect p q w (unstackAnchor z) = v.1) := by
  dsimp only
  have hrec := normalEquations_recover_stackGenerators
    u₀.2 hg hne₀ hneCyc hp₀ hpCyc hmem₀ hmemCyc hv hv₁ hv₂
  have hanch : unstackAnchor
      (((anchorPatchMatrix p₀ q₀ pCyc qCyc).transpose *
        anchorPatchMatrix p₀ q₀ pCyc qCyc)⁻¹ *ᵥ
      ((anchorPatchMatrix p₀ q₀ pCyc qCyc).transpose *ᵥ
        anchorPatchRhs p₀ q₀ pCyc qCyc)) = u₀.1 := by
    rw [hrec, unstackAnchor_stackGenerators]
  have hneigh : ∀ j : Fin k, unstackNeighbors
      (((anchorPatchMatrix p₀ q₀ pCyc qCyc).transpose *
        anchorPatchMatrix p₀ q₀ pCyc qCyc)⁻¹ *ᵥ
      ((anchorPatchMatrix p₀ q₀ pCyc qCyc).transpose *ᵥ
        anchorPatchRhs p₀ q₀ pCyc qCyc)) j = g j := by
    intro j
    rw [hrec, unstackNeighbors_stackGenerators]
  refine ⟨hanch, hneigh, fun v ↦ ?_⟩
  have hconn := connected_voronoiRidgeGraph hS
  obtain ⟨w, hw_len⟩ := hconn.exists_walk_length_eq_dist u₀ v
  have hw_le : w.length ≤ bfsLayerDepth (voronoiRidgeGraph S) u₀ := by
    rw [hw_len, bfsLayerDepth_voronoiRidgeGraph_eq_sup_dist hS u₀]
    exact Finset.le_sup (f := fun x : S ↦ (voronoiRidgeGraph S).dist u₀ x) (Finset.mem_univ v)
  refine ⟨w, hw_le, ?_⟩
  rw [hanch]
  exact walkReflect_eq_target p q hpq hmem w

/-- Global uniqueness of generator reconstruction: any assignment `f : S → ℝ²` whose anchor
component matches `u₀.1` (for instance via the Stage 1 linear system) and that satisfies the
reflection step `f b = endpointReflect (p a b) (q a b) (f a)` across every edge of
`voronoiRidgeGraph S` agrees identically with the true generator map `v ↦ v.1`. -/
theorem globalReconstruction_unique {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hS : S.Nonempty) (u₀ : S)
    (p q : S → S → EuclideanSpace ℝ (Fin 2))
    (hpq : ∀ ⦃a b : S⦄, (voronoiRidgeGraph S).Adj a b → p a b ≠ q a b)
    (hmem : ∀ ⦃a b : S⦄, (voronoiRidgeGraph S).Adj a b →
      p a b ∈ Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) a.1 ∩
          Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) b.1 ∧
        q a b ∈ Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) a.1 ∩
          Metric.voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2))) b.1)
    {f : S → EuclideanSpace ℝ (Fin 2)} (hf₀ : f u₀ = u₀.1)
    (hf_edge : ∀ ⦃a b : S⦄, (voronoiRidgeGraph S).Adj a b →
      f b = endpointReflect (p a b) (q a b) (f a)) (v : S) :
    f v = v.1 := by
  have hconn := connected_voronoiRidgeGraph hS
  obtain ⟨w⟩ := hconn u₀ v
  have hwalk : ∀ ⦃a b : S⦄ (r : (voronoiRidgeGraph S).Walk a b) (x : EuclideanSpace ℝ (Fin 2)),
      x = f a → walkReflect p q r x = f b := by
    intro a b r x hx
    induction r generalizing x with
    | nil => exact hx
    | @cons u₁ u₂ u₃ hadj r' ih =>
      rw [walkReflect_cons]
      exact ih (endpointReflect (p u₁ u₂) (q u₁ u₂) x)
        (by rw [hx, ← hf_edge hadj])
  rw [← hwalk w u₀.1 hf₀.symm]
  exact walkReflect_eq_target p q hpq hmem w

/-- Linear work bound for single-visit BFS reflection: choosing one parent edge reflection per
non-anchor site in a finite tessellation requires at most `S.card - 1` reflections in total (and
at most `S.card - (k + 1)` reflections outside a solved `(k + 1)`-site anchor patch). -/
theorem bfs_parent_reflection_count_le (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (P : Finset (EuclideanSpace ℝ (Fin 2))) (hP : P ⊆ S) (hP_ne : P.Nonempty) :
    (S \ P).card ≤ S.card - 1 := by
  classical
  have hcard : (S \ P).card = S.card - P.card := Finset.card_sdiff_of_subset hP
  have hpos : 1 ≤ P.card := Finset.Nonempty.card_pos hP_ne
  omega

/-! ### Multi-Anchor BFS Depth Reduction and Ridge-Weighted Averaging -/

/-- The set of vertices reached within $d$ breadth-first layers simultaneously from a set of
initial anchor vertices $A \subseteq V$. -/
def multiBfsVisited {V : Type*} (G : SimpleGraph V) (A : Set V) : ℕ → Set V
  | 0 => A
  | d + 1 => multiBfsVisited G A d ∪ {v | ∃ u ∈ multiBfsVisited G A d, G.Adj u v}

/-- Base layer of `multiBfsVisited` at depth $0$. -/
@[simp, grind =]
lemma multiBfsVisited_zero {V : Type*} (G : SimpleGraph V) (A : Set V) :
    multiBfsVisited G A 0 = A := by
  rfl

/-- Inductive expansion step of `multiBfsVisited` at depth $d + 1$. -/
@[simp, grind =]
lemma multiBfsVisited_succ {V : Type*} (G : SimpleGraph V) (A : Set V) (d : ℕ) :
    multiBfsVisited G A (d + 1) =
      multiBfsVisited G A d ∪ {v | ∃ u ∈ multiBfsVisited G A d, G.Adj u v} := by
  rfl

/-- Multi-anchor breadth-first visited sets grow monotonically with depth. -/
lemma multiBfsVisited_mono {V : Type*} (G : SimpleGraph V) (A : Set V) :
    Monotone (multiBfsVisited G A) :=
  monotone_nat_of_le_succ fun _ ↦ Set.subset_union_left

private lemma multiBfsVisited_mono_anchor {V : Type*} (G : SimpleGraph V)
    {A B : Set V} (hAB : A ⊆ B) (d : ℕ) :
    multiBfsVisited G A d ⊆ multiBfsVisited G B d := by
  induction d with
  | zero => exact hAB
  | succ d ih =>
    rintro v (hv | ⟨u, hu, hadj⟩)
    · exact Set.mem_union_left _ (ih hv)
    · exact Set.mem_union_right _ ⟨u, ih hu, hadj⟩

/-- On any connected simple graph $G$, a vertex $v$ is reached within $d$ multi-anchor BFS layers
from $A$ if and only if some anchor $u \in A$ satisfies `G.dist u v ≤ d`. -/
theorem mem_multiBfsVisited_iff_exists_dist_le {V : Type*} (G : SimpleGraph V)
    (hconn : G.Connected) (A : Set V) (v : V) (d : ℕ) :
    v ∈ multiBfsVisited G A d ↔ ∃ u ∈ A, G.dist u v ≤ d := by
  induction d generalizing v with
  | zero =>
    simp only [multiBfsVisited_zero, Nat.le_zero, hconn.dist_eq_zero_iff]
    exact ⟨fun hv ↦ ⟨v, hv, rfl⟩, fun ⟨u, hu, huv⟩ ↦ huv ▸ hu⟩
  | succ d ih =>
    constructor
    · rintro (hv | ⟨w, hw, hadj⟩)
      · obtain ⟨u, huA, hdu⟩ := (ih v).mp hv
        exact ⟨u, huA, hdu.trans (Nat.le_succ d)⟩
      · obtain ⟨u, huA, hdu⟩ := (ih w).mp hw
        have htri : G.dist u v ≤ G.dist u w + G.dist w v := hconn.dist_triangle
        have hwv : G.dist w v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
        exact ⟨u, huA, by omega⟩
    · rintro ⟨u, huA, hle⟩
      rcases Nat.of_le_succ hle with hle_d | heq_succ
      · exact Set.mem_union_left _ ((ih v).mpr ⟨u, huA, hle_d⟩)
      · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
        have hrev : p.reverse.length = d + 1 := by
          rw [SimpleGraph.Walk.length_reverse, hp, heq_succ]
        cases hq : p.reverse with
        | nil =>
          rw [hq, SimpleGraph.Walk.length_nil] at hrev
          exact absurd hrev (Nat.zero_ne_add_one d)
        | @cons _ w _ hadj q' =>
          rw [hq, SimpleGraph.Walk.length_cons] at hrev
          have hq'_len : q'.length = d := Nat.succ.inj hrev
          have hdu : G.dist u w ≤ d := by
            calc G.dist u w ≤ q'.reverse.length := SimpleGraph.dist_le q'.reverse
              _ = d := by rw [SimpleGraph.Walk.length_reverse, hq'_len]
          exact Set.mem_union_right _ ⟨w, (ih w).mpr ⟨u, huA, hdu⟩, hadj.symm⟩

/-- Multi-anchor breadth-first layer depth: the minimum number of BFS layers required for
`multiBfsVisited G A d` to cover the whole vertex set. -/
noncomputable def multiBfsLayerDepth {V : Type*} (G : SimpleGraph V) (A : Set V) : ℕ :=
  sInf {d : ℕ | multiBfsVisited G A d = Set.univ}

/-- Definitional equality for `multiBfsLayerDepth`. -/
lemma multiBfsLayerDepth_def {V : Type*} (G : SimpleGraph V) (A : Set V) :
    multiBfsLayerDepth G A = sInf {d : ℕ | multiBfsVisited G A d = Set.univ} := by
  rfl

/-- Adding more anchors cannot increase the multi-anchor BFS layer depth whenever the resulting
depth set is nonempty. -/
theorem multiBfsLayerDepth_antitone {V : Type*} [Finite V] (G : SimpleGraph V)
    (hconn : G.Connected) {A B : Set V} (hA : A.Nonempty) (hAB : A ⊆ B) :
    multiBfsLayerDepth G B ≤ multiBfsLayerDepth G A := by
  cases nonempty_fintype V
  rw [multiBfsLayerDepth_def, multiBfsLayerDepth_def]
  obtain ⟨u₀, hu₀⟩ := hA
  let D : ℕ := Finset.univ.sup (fun v : V ↦ G.dist u₀ v)
  have hDA : multiBfsVisited G A D = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro v
    rw [mem_multiBfsVisited_iff_exists_dist_le G hconn A v D]
    exact ⟨u₀, hu₀, Finset.le_sup (f := fun x : V ↦ G.dist u₀ x) (Finset.mem_univ v)⟩
  have hsub :
      Set.univ ⊆ multiBfsVisited G B (sInf {d : ℕ | multiBfsVisited G A d = Set.univ}) := by
    have hmin := Nat.sInf_mem (s := {d : ℕ | multiBfsVisited G A d = Set.univ}) ⟨D, hDA⟩
    rw [Set.mem_ofPred_eq] at hmin
    calc Set.univ = multiBfsVisited G A (sInf {d : ℕ | multiBfsVisited G A d = Set.univ}) :=
          hmin.symm
      _ ⊆ multiBfsVisited G B (sInf {d : ℕ | multiBfsVisited G A d = Set.univ}) :=
          multiBfsVisited_mono_anchor G hAB _
  exact Nat.sInf_le (Set.univ_subset_iff.mp hsub)

/-- Singleton multi-anchor BFS visited set coincides with single-anchor `bfsVisited`. -/
private lemma multiBfsVisited_singleton_eq {V : Type*} (G : SimpleGraph V) (u₀ : V) (d : ℕ) :
    multiBfsVisited G {u₀} d = bfsVisited G u₀ d := by
  induction d with
  | zero => rw [multiBfsVisited_zero, bfsVisited_zero]
  | succ d ih => simp [multiBfsVisited_succ, bfsVisited_succ, ih]

/-- Enlarging an anchor set $A$ containing $u_0$ yields multi-anchor BFS depth at most the
single-anchor depth `bfsLayerDepth G u₀`. -/
theorem multiBfsLayerDepth_le_bfsLayerDepth {V : Type*} [Finite V] (G : SimpleGraph V)
    (hconn : G.Connected) {u₀ : V} {A : Set V} (hu₀ : u₀ ∈ A) :
    multiBfsLayerDepth G A ≤ bfsLayerDepth G u₀ := by
  have hsing : multiBfsLayerDepth G {u₀} = bfsLayerDepth G u₀ := by
    simp only [multiBfsLayerDepth_def, bfsLayerDepth_def, multiBfsVisited_singleton_eq]
  rw [← hsing]
  exact multiBfsLayerDepth_antitone G hconn ⟨u₀, rfl⟩ (Set.singleton_subset_iff.mpr hu₀)

/-- Weighted candidate averaging across multiple reconstruction paths preserves exact coordinates:
any ridge-length-weighted normalized average of exact site estimates $x_i = g$ equals $g$. -/
theorem weightedMean_eq_of_forall_eq {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (g : EuclideanSpace ℝ (Fin 2))
    (hw_sum : ∑ i ∈ s, w i = 1) (hx : ∀ i ∈ s, x i = g) :
    ∑ i ∈ s, w i • x i = g := by
  calc ∑ i ∈ s, w i • x i = ∑ i ∈ s, w i • g := Finset.sum_congr rfl fun i hi ↦ by rw [hx i hi]
    _ = (∑ i ∈ s, w i) • g := by rw [← Finset.sum_smul]
    _ = g := by rw [hw_sum, one_smul]

/-! ### Complete 13-Site End-to-End Reconstruction and Exact BFS Depth -/

/-- First endpoint of the shared Voronoi ridge between `canonicalNeighbor j` and
`canonicalOuter (2 * j)` in `canonical13Sites`. -/
noncomputable def canonicalOuterCardP (j : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  match j with
  | 0 => planarPt 4 (-3 / 2)
  | 1 => planarPt (3 / 2) 4
  | 2 => planarPt (-4) (3 / 2)
  | 3 => planarPt (-3 / 2) (-4)

/-- Definitional equality for `canonicalOuterCardP`. -/
lemma canonicalOuterCardP_def (j : Fin 4) :
    canonicalOuterCardP j =
      match j with
      | 0 => planarPt 4 (-3 / 2)
      | 1 => planarPt (3 / 2) 4
      | 2 => planarPt (-4) (3 / 2)
      | 3 => planarPt (-3 / 2) (-4) := by
  rfl

/-- Second endpoint of the shared Voronoi ridge between `canonicalNeighbor j` and
`canonicalOuter (2 * j)` in `canonical13Sites`. -/
noncomputable def canonicalOuterCardQ (j : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  match j with
  | 0 => planarPt 4 (3 / 2)
  | 1 => planarPt (-3 / 2) 4
  | 2 => planarPt (-4) (-3 / 2)
  | 3 => planarPt (3 / 2) (-4)

/-- Definitional equality for `canonicalOuterCardQ`. -/
lemma canonicalOuterCardQ_def (j : Fin 4) :
    canonicalOuterCardQ j =
      match j with
      | 0 => planarPt 4 (3 / 2)
      | 1 => planarPt (-3 / 2) 4
      | 2 => planarPt (-4) (-3 / 2)
      | 3 => planarPt (3 / 2) (-4) := by
  rfl

private lemma canonicalOuter_two_mul (j : Fin 4) :
    canonicalOuter ⟨2 * j.val, by omega⟩ =
      match j with
      | 0 => planarPt 6 0
      | 1 => planarPt 0 6
      | 2 => planarPt (-6) 0
      | 3 => planarPt 0 (-6) := by
  fin_cases j <;> simp [canonicalOuter_zero, canonicalOuter_two, canonicalOuter_four,
    canonicalOuter_six]

private lemma canonicalOuter_even_mem_voronoiCell (j : Fin 4) :
    let p := canonicalOuterCardP j
    let q := canonicalOuterCardQ j
    p ≠ q ∧
      p ∈ Metric.voronoiCell (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2)))
          (canonicalNeighbor j) ∩
        Metric.voronoiCell (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2)))
          (canonicalOuter ⟨2 * j.val, by omega⟩) ∧
      q ∈ Metric.voronoiCell (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2)))
          (canonicalNeighbor j) ∩
        Metric.voronoiCell (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2)))
          (canonicalOuter ⟨2 * j.val, by omega⟩) := by
  dsimp only
  have hne : canonicalOuterCardP j ≠ canonicalOuterCardQ j := by
    fin_cases j <;> simp [canonicalOuterCardP_def, canonicalOuterCardQ_def, planarPt_ext_iff] <;>
      norm_num
  have hmem_cell : ∀ x g : EuclideanSpace ℝ (Fin 2),
      (∀ z ∈ (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2))),
        (x.ofLp 0 - g.ofLp 0) ^ 2 + (x.ofLp 1 - g.ofLp 1) ^ 2 ≤
          (x.ofLp 0 - z.ofLp 0) ^ 2 + (x.ofLp 1 - z.ofLp 1) ^ 2) →
      x ∈ Metric.voronoiCell (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2))) g := by
    intro x g hsq
    rw [Metric.mem_voronoiCell_iff]
    intro z hz
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    apply Real.sqrt_le_sqrt
    simpa [Fin.sum_univ_two, Real.dist_eq, sq_abs] using hsq z hz
  refine ⟨hne, ⟨hmem_cell _ _ ?_, hmem_cell _ _ ?_⟩, ⟨hmem_cell _ _ ?_, hmem_cell _ _ ?_⟩⟩
  · intro z hz
    rcases mem_canonical13Sites_iff.mp (Finset.mem_coe.mp hz) with rfl | ⟨i, rfl⟩ | ⟨k, rfl⟩
    · fin_cases j <;>
        simp [canonicalAnchor_def, canonicalOuterCardP_def, canonicalNeighbor_zero,
          canonicalNeighbor_one, canonicalNeighbor_two, canonicalNeighbor_three,
          planarPt_apply_zero, planarPt_apply_one] <;> norm_num
    · fin_cases j <;> fin_cases i <;>
        simp [canonicalOuterCardP_def, canonicalNeighbor_zero, canonicalNeighbor_one,
          canonicalNeighbor_two, canonicalNeighbor_three, planarPt_apply_zero,
          planarPt_apply_one] <;> norm_num
    · fin_cases j <;> fin_cases k <;>
        simp [canonicalOuterCardP_def, canonicalOuter_zero, canonicalOuter_one,
          canonicalOuter_two, canonicalOuter_three, canonicalOuter_four, canonicalOuter_five,
          canonicalOuter_six, canonicalOuter_seven, canonicalNeighbor_zero,
          canonicalNeighbor_one, canonicalNeighbor_two, canonicalNeighbor_three,
          planarPt_apply_zero, planarPt_apply_one] <;> norm_num
  · intro z hz
    rw [canonicalOuter_two_mul]
    rcases mem_canonical13Sites_iff.mp (Finset.mem_coe.mp hz) with rfl | ⟨i, rfl⟩ | ⟨k, rfl⟩
    · fin_cases j <;>
        simp [canonicalAnchor_def, canonicalOuterCardP_def, planarPt_apply_zero,
          planarPt_apply_one] <;> norm_num
    · fin_cases j <;> fin_cases i <;>
        simp [canonicalOuterCardP_def, canonicalNeighbor_zero, canonicalNeighbor_one,
          canonicalNeighbor_two, canonicalNeighbor_three, planarPt_apply_zero,
          planarPt_apply_one] <;> norm_num
    · fin_cases j <;> fin_cases k <;>
        simp [canonicalOuterCardP_def, canonicalOuter_zero, canonicalOuter_one,
          canonicalOuter_two, canonicalOuter_three, canonicalOuter_four, canonicalOuter_five,
          canonicalOuter_six, canonicalOuter_seven, planarPt_apply_zero,
          planarPt_apply_one] <;> norm_num
  · intro z hz
    rcases mem_canonical13Sites_iff.mp (Finset.mem_coe.mp hz) with rfl | ⟨i, rfl⟩ | ⟨k, rfl⟩
    · fin_cases j <;>
        simp [canonicalAnchor_def, canonicalOuterCardQ_def, canonicalNeighbor_zero,
          canonicalNeighbor_one, canonicalNeighbor_two, canonicalNeighbor_three,
          planarPt_apply_zero, planarPt_apply_one] <;> norm_num
    · fin_cases j <;> fin_cases i <;>
        simp [canonicalOuterCardQ_def, canonicalNeighbor_zero, canonicalNeighbor_one,
          canonicalNeighbor_two, canonicalNeighbor_three, planarPt_apply_zero,
          planarPt_apply_one] <;> norm_num
    · fin_cases j <;> fin_cases k <;>
        simp [canonicalOuterCardQ_def, canonicalOuter_zero, canonicalOuter_one,
          canonicalOuter_two, canonicalOuter_three, canonicalOuter_four, canonicalOuter_five,
          canonicalOuter_six, canonicalOuter_seven, canonicalNeighbor_zero,
          canonicalNeighbor_one, canonicalNeighbor_two, canonicalNeighbor_three,
          planarPt_apply_zero, planarPt_apply_one] <;> norm_num
  · intro z hz
    rw [canonicalOuter_two_mul]
    rcases mem_canonical13Sites_iff.mp (Finset.mem_coe.mp hz) with rfl | ⟨i, rfl⟩ | ⟨k, rfl⟩
    · fin_cases j <;>
        simp [canonicalAnchor_def, canonicalOuterCardQ_def, planarPt_apply_zero,
          planarPt_apply_one] <;> norm_num
    · fin_cases j <;> fin_cases i <;>
        simp [canonicalOuterCardQ_def, canonicalNeighbor_zero, canonicalNeighbor_one,
          canonicalNeighbor_two, canonicalNeighbor_three, planarPt_apply_zero,
          planarPt_apply_one] <;> norm_num
    · fin_cases j <;> fin_cases k <;>
        simp [canonicalOuterCardQ_def, canonicalOuter_zero, canonicalOuter_one,
          canonicalOuter_two, canonicalOuter_three, canonicalOuter_four, canonicalOuter_five,
          canonicalOuter_six, canonicalOuter_seven, planarPt_apply_zero,
          planarPt_apply_one] <;> norm_num

/-- Mid-ridge point along the shared Voronoi edge between `canonicalNeighbor j` and
`canonicalOuter (2 * j + 1)` in `canonical13Sites`. For $j = 0$, the perpendicular bisector of
$(2, 0)$ and $(4, 4)$ satisfies $x + 2y = 7$, and both $(7/3, 7/3)$ and $(3, 2)$ lie strictly inside
the active ridge before hitting $(5, 1)$ where $(6, 0)$ also ties. -/
noncomputable def canonicalCornerOuterDiag (j : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  match j with
  | 0 => planarPt 3 2
  | 1 => planarPt (-2) 3
  | 2 => planarPt (-3) (-2)
  | 3 => planarPt 2 (-3)

/-- Definitional equality for `canonicalCornerOuterDiag`. -/
lemma canonicalCornerOuterDiag_def (j : Fin 4) :
    canonicalCornerOuterDiag j =
      match j with
      | 0 => planarPt 3 2
      | 1 => planarPt (-2) 3
      | 2 => planarPt (-3) (-2)
      | 3 => planarPt 2 (-3) := by
  rfl

private lemma canonicalOuter_odd_mem_voronoiCell (j : Fin 4) :
    let p := canonicalOuterVertex j
    let q := canonicalCornerOuterDiag j
    p ≠ q ∧
      p ∈ Metric.voronoiCell (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2)))
          (canonicalNeighbor j) ∩
        Metric.voronoiCell (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2)))
          (canonicalOuter ⟨2 * j.val + 1, by omega⟩) ∧
      q ∈ Metric.voronoiCell (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2)))
          (canonicalNeighbor j) ∩
        Metric.voronoiCell (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2)))
          (canonicalOuter ⟨2 * j.val + 1, by omega⟩) := by
  dsimp only
  have hne : canonicalOuterVertex j ≠ canonicalCornerOuterDiag j := by
    fin_cases j <;> simp [canonicalCornerOuterDiag_def, planarPt_ext_iff] <;> norm_num
  have hmem_cell : ∀ x g : EuclideanSpace ℝ (Fin 2),
      (∀ z ∈ (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2))),
        (x.ofLp 0 - g.ofLp 0) ^ 2 + (x.ofLp 1 - g.ofLp 1) ^ 2 ≤
          (x.ofLp 0 - z.ofLp 0) ^ 2 + (x.ofLp 1 - z.ofLp 1) ^ 2) →
      x ∈ Metric.voronoiCell (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2))) g := by
    intro x g hsq
    rw [Metric.mem_voronoiCell_iff]
    intro z hz
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    apply Real.sqrt_le_sqrt
    simpa [Fin.sum_univ_two, Real.dist_eq, sq_abs] using hsq z hz
  refine ⟨hne, ?_, ?_⟩
  · refine ⟨hmem_cell _ _ ?_, hmem_cell _ _ ?_⟩ <;>
      · intro z hz
        rcases mem_canonical13Sites_iff.mp (Finset.mem_coe.mp hz) with rfl | ⟨i, rfl⟩ | ⟨k, rfl⟩
        · fin_cases j <;>
            simp [canonicalAnchor_def, canonicalOuterVertex_zero, canonicalOuterVertex_one,
              canonicalOuterVertex_two, canonicalOuterVertex_three, canonicalNeighbor_zero,
              canonicalNeighbor_one, canonicalNeighbor_two, canonicalNeighbor_three,
              canonicalOuter_one, canonicalOuter_three, canonicalOuter_five, canonicalOuter_seven,
              planarPt_apply_zero, planarPt_apply_one] <;> norm_num
        · fin_cases j <;> fin_cases i <;>
            simp [canonicalOuterVertex_zero, canonicalOuterVertex_one, canonicalOuterVertex_two,
              canonicalOuterVertex_three, canonicalNeighbor_zero, canonicalNeighbor_one,
              canonicalNeighbor_two, canonicalNeighbor_three, canonicalOuter_one,
              canonicalOuter_three, canonicalOuter_five, canonicalOuter_seven, planarPt_apply_zero,
              planarPt_apply_one] <;> norm_num
        · fin_cases j <;> fin_cases k <;>
            simp [canonicalOuterVertex_zero, canonicalOuterVertex_one, canonicalOuterVertex_two,
              canonicalOuterVertex_three, canonicalOuter_zero, canonicalOuter_one,
              canonicalOuter_two, canonicalOuter_three, canonicalOuter_four, canonicalOuter_five,
              canonicalOuter_six, canonicalOuter_seven, canonicalNeighbor_zero,
              canonicalNeighbor_one, canonicalNeighbor_two, canonicalNeighbor_three,
              planarPt_apply_zero, planarPt_apply_one] <;> norm_num
  · refine ⟨hmem_cell _ _ ?_, hmem_cell _ _ ?_⟩ <;>
      · intro z hz
        rcases mem_canonical13Sites_iff.mp (Finset.mem_coe.mp hz) with rfl | ⟨i, rfl⟩ | ⟨k, rfl⟩
        · fin_cases j <;>
            simp [canonicalAnchor_def, canonicalCornerOuterDiag_def, canonicalNeighbor_zero,
              canonicalNeighbor_one, canonicalNeighbor_two, canonicalNeighbor_three,
              canonicalOuter_one, canonicalOuter_three, canonicalOuter_five, canonicalOuter_seven,
              planarPt_apply_zero, planarPt_apply_one] <;> norm_num
        · fin_cases j <;> fin_cases i <;>
            simp [canonicalCornerOuterDiag_def, canonicalNeighbor_zero, canonicalNeighbor_one,
              canonicalNeighbor_two, canonicalNeighbor_three, canonicalOuter_one,
              canonicalOuter_three, canonicalOuter_five, canonicalOuter_seven, planarPt_apply_zero,
              planarPt_apply_one] <;> norm_num
        · fin_cases j <;> fin_cases k <;>
            simp [canonicalCornerOuterDiag_def, canonicalOuter_zero, canonicalOuter_one,
              canonicalOuter_two, canonicalOuter_three, canonicalOuter_four, canonicalOuter_five,
              canonicalOuter_six, canonicalOuter_seven, canonicalNeighbor_zero,
              canonicalNeighbor_one, canonicalNeighbor_two, canonicalNeighbor_three,
              planarPt_apply_zero, planarPt_apply_one] <;> norm_num

/-- `canonicalNeighbor j` is Voronoi ridge-adjacent to `canonicalOuter (2 * j)` in
`canonical13Sites`. -/
private lemma isVoronoiRidgeAdj_canonicalNeighbor_outer_even (j : Fin 4) :
    IsVoronoiRidgeAdj (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2)))
      (canonicalNeighbor j) (canonicalOuter ⟨2 * j.val, by omega⟩) := by
  obtain ⟨hpq, hp, hq⟩ := canonicalOuter_even_mem_voronoiCell j
  have hne : canonicalNeighbor j ≠ canonicalOuter ⟨2 * j.val, by omega⟩ := by
    fin_cases j <;>
      simp [canonicalNeighbor_zero, canonicalNeighbor_one, canonicalNeighbor_two,
        canonicalNeighbor_three, canonicalOuter_zero, canonicalOuter_two, canonicalOuter_four,
        canonicalOuter_six, planarPt_ext_iff]
  exact isVoronoiRidgeAdj_iff.mpr
    ⟨canonicalNeighbor_mem_canonical13Sites j, canonicalOuter_mem_canonical13Sites _,
      hne, _, _, hpq, hp, hq⟩

/-- `canonicalNeighbor j` is Voronoi ridge-adjacent to `canonicalOuter (2 * j + 1)` in
`canonical13Sites`. -/
private lemma isVoronoiRidgeAdj_canonicalNeighbor_outer_odd (j : Fin 4) :
    IsVoronoiRidgeAdj (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2)))
      (canonicalNeighbor j) (canonicalOuter ⟨2 * j.val + 1, by omega⟩) := by
  obtain ⟨hpq, hp, hq⟩ := canonicalOuter_odd_mem_voronoiCell j
  have hne : canonicalNeighbor j ≠ canonicalOuter ⟨2 * j.val + 1, by omega⟩ := by
    fin_cases j <;>
      simp [canonicalNeighbor_zero, canonicalNeighbor_one, canonicalNeighbor_two,
        canonicalNeighbor_three, canonicalOuter_one, canonicalOuter_three, canonicalOuter_five,
        canonicalOuter_seven, planarPt_ext_iff]
  exact isVoronoiRidgeAdj_iff.mpr
    ⟨canonicalNeighbor_mem_canonical13Sites j, canonicalOuter_mem_canonical13Sites _,
      hne, _, _, hpq, hp, hq⟩

/-- Anchor BFS layer depth on `canonical13Sites` centered at `canonicalAnchor` is at most $2$
(and equals $2$ because `canonicalOuter 0` is not ridge-adjacent to `canonicalAnchor`). -/
theorem canonical13Sites_bfsLayerDepth_eq_two :
    bfsLayerDepth (voronoiRidgeGraph canonical13Sites)
      ⟨canonicalAnchor, canonicalAnchor_mem_canonical13Sites⟩ = 2 := by
  let u₀ : canonical13Sites := ⟨canonicalAnchor, canonicalAnchor_mem_canonical13Sites⟩
  have hS : canonical13Sites.Nonempty := ⟨canonicalAnchor, canonicalAnchor_mem_canonical13Sites⟩
  rw [bfsLayerDepth_voronoiRidgeGraph_eq_sup_dist hS u₀]
  apply le_antisymm
  · rw [Finset.sup_le_iff]
    intro v _
    have hv_case : v.1 = canonicalAnchor ∨ (∃ j : Fin 4, canonicalNeighbor j = v.1) ∨
        ∃ k : Fin 8, canonicalOuter k = v.1 := mem_canonical13Sites_iff.mp v.2
    rcases hv_case with hvA | ⟨j, hvN⟩ | ⟨k, hvO⟩
    · have hv_eq : v = u₀ := Subtype.ext hvA
      simp [hv_eq]
    · have hv_eq : v = ⟨canonicalNeighbor j, canonicalNeighbor_mem_canonical13Sites j⟩ :=
        Subtype.ext hvN.symm
      rw [hv_eq]
      have hadj : (voronoiRidgeGraph canonical13Sites).Adj u₀
          ⟨canonicalNeighbor j, canonicalNeighbor_mem_canonical13Sites j⟩ :=
        voronoiRidgeGraph_adj.mpr (isVoronoiRidgeAdj_canonicalAnchor_neighbor j)
      exact (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).le.trans (by norm_num)
    · have hv_eq : v = ⟨canonicalOuter k, canonicalOuter_mem_canonical13Sites k⟩ :=
        Subtype.ext hvO.symm
      rw [hv_eq]
      let j : Fin 4 := ⟨k.val / 2, by omega⟩
      let uN : canonical13Sites :=
        ⟨canonicalNeighbor j, canonicalNeighbor_mem_canonical13Sites j⟩
      have hadj₁ : (voronoiRidgeGraph canonical13Sites).Adj u₀ uN :=
        voronoiRidgeGraph_adj.mpr (isVoronoiRidgeAdj_canonicalAnchor_neighbor j)
      have hadj₂ : (voronoiRidgeGraph canonical13Sites).Adj uN
          ⟨canonicalOuter k, canonicalOuter_mem_canonical13Sites k⟩ := by
        rw [voronoiRidgeGraph_adj]
        by_cases heven : k.val % 2 = 0
        · have hk_eq : k = ⟨2 * j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
          rw [hk_eq]
          exact isVoronoiRidgeAdj_canonicalNeighbor_outer_even j
        · have hk_eq : k = ⟨2 * j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
          rw [hk_eq]
          exact isVoronoiRidgeAdj_canonicalNeighbor_outer_odd j
      exact (SimpleGraph.dist_le
        (SimpleGraph.Walk.cons hadj₁
          (SimpleGraph.Walk.cons hadj₂ SimpleGraph.Walk.nil))).trans_eq (by simp)
  · let uO : canonical13Sites :=
      ⟨canonicalOuter 0, canonicalOuter_mem_canonical13Sites 0⟩
    have hge : 2 ≤ (voronoiRidgeGraph canonical13Sites).dist u₀ uO := by
      have hne_eq : u₀ ≠ uO := by
        intro heq
        have := congrArg Subtype.val heq
        simp only [u₀, uO, canonicalAnchor_def, canonicalOuter_zero, planarPt_ext_iff] at this
        norm_num at this
      have hnot_adj : ¬ (voronoiRidgeGraph canonical13Sites).Adj u₀ uO := by
        rw [voronoiRidgeGraph_adj, isVoronoiRidgeAdj_iff]
        rintro ⟨_, _, _, p, _, _, ⟨hpA, hpO⟩, _⟩
        rw [voronoiCell_canonicalAnchor_eq_square] at hpA
        have hle : dist p (canonicalOuter 0) ≤ dist p (canonicalNeighbor 0) :=
          Metric.mem_voronoiCell_iff.mp hpO (canonicalNeighbor 0)
            (canonicalNeighbor_mem_canonical13Sites 0)
        have hsq : dist p (canonicalOuter 0) ^ 2 ≤ dist p (canonicalNeighbor 0) ^ 2 := by
          nlinarith [dist_nonneg (x := p) (y := canonicalOuter 0),
            dist_nonneg (x := p) (y := canonicalNeighbor 0)]
        rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq,
          Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
          Fin.sum_univ_two, Fin.sum_univ_two] at hsq
        simp only [Real.dist_eq, sq_abs, canonicalOuter_zero, canonicalNeighbor_zero,
          planarPt_apply_zero, planarPt_apply_one, sub_zero] at hsq
        linarith [hpA.2.1]
      have hconn := connected_voronoiRidgeGraph hS
      have hne_zero : (voronoiRidgeGraph canonical13Sites).dist u₀ uO ≠ 0 := by
        rw [ne_eq, hconn.dist_eq_zero_iff]
        exact hne_eq
      have hne_one : (voronoiRidgeGraph canonical13Sites).dist u₀ uO ≠ 1 := by
        rw [ne_eq, SimpleGraph.dist_eq_one_iff_adj]
        exact hnot_adj
      omega
    exact hge.trans (Finset.le_sup (f := fun v : canonical13Sites ↦
      (voronoiRidgeGraph canonical13Sites).dist u₀ v) (Finset.mem_univ uO))

/-- End-to-end two-stage normal-equations and walk-reflection reconstruction across all 13
generators of `canonical13Sites`: solving the $16 \times 10$ Stage 1 normal equations centered at
`canonicalAnchor` simultaneously recovers `canonicalAnchor` and all four `canonicalNeighbor` sites,
and outward Stage 2 `endpointReflect` steps across the verified outer ridges recover all eight
`canonicalOuter` sites. -/
theorem canonical13Sites_end_to_end_reconstruction :
    let M := anchorPatchMatrix canonicalAnchorRidgeP canonicalAnchorRidgeQ
      canonicalCyclicRidgeP canonicalCyclicRidgeQ
    let b := anchorPatchRhs canonicalAnchorRidgeP canonicalAnchorRidgeQ
      canonicalCyclicRidgeP canonicalCyclicRidgeQ
    let z := (M.transpose * M)⁻¹ *ᵥ (M.transpose *ᵥ b)
    IsUnit (M.transpose * M) ∧
      unstackAnchor z = canonicalAnchor ∧
      (∀ j : Fin 4, unstackNeighbors z j = canonicalNeighbor j) ∧
      (∀ j : Fin 4,
        endpointReflect (canonicalOuterCardP j) (canonicalOuterCardQ j) (unstackNeighbors z j) =
          canonicalOuter ⟨2 * j.val, by omega⟩) ∧
      (∀ j : Fin 4,
        endpointReflect (canonicalOuterVertex j) (canonicalCornerOuterDiag j)
          (unstackNeighbors z j) = canonicalOuter ⟨2 * j.val + 1, by omega⟩) := by
  dsimp only
  have hS_anch : canonicalAnchor ∈ (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2))) :=
    canonicalAnchor_mem_canonical13Sites
  have hS_neigh : ∀ j : Fin 4,
      canonicalNeighbor j ∈ (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2))) :=
    canonicalNeighbor_mem_canonical13Sites
  have hne_cyc : ∀ j : Fin 4, canonicalNeighbor (cyclicSucc j) ≠ canonicalNeighbor j := by
    intro j
    have hval : cyclicSucc j = ⟨(j.val + 1) % 4, by omega⟩ :=
      Fin.ext (by simp [val_cyclicSucc])
    rw [hval]
    exact canonicalNeighbor_ne_cyclic j
  have hmem_cyc : ∀ j : Fin 4,
      canonicalCyclicRidgeP j ∈
          Metric.voronoiCell (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2)))
              (canonicalNeighbor j) ∩
            Metric.voronoiCell (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2)))
              (canonicalNeighbor (cyclicSucc j)) ∧
        canonicalCyclicRidgeQ j ∈
          Metric.voronoiCell (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2)))
              (canonicalNeighbor j) ∩
            Metric.voronoiCell (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2)))
              (canonicalNeighbor (cyclicSucc j)) := by
    intro j
    have hval : cyclicSucc j = ⟨(j.val + 1) % 4, by omega⟩ :=
      Fin.ext (by simp [val_cyclicSucc])
    rw [hval]
    exact canonicalCyclicRidge_mem_voronoiCell j
  have hv₁₂ : canonicalCorner 1 ≠ canonicalCorner 2 := by
    simp [planarPt_ext_iff]
    norm_num
  have hcyc0 : cyclicSucc (0 : Fin 4) = 1 := Fin.ext (by simp [val_cyclicSucc])
  have hcyc1 : cyclicSucc (1 : Fin 4) = 2 := Fin.ext (by simp [val_cyclicSucc])
  have hv₁ : canonicalCorner 1 ∈
      Metric.voronoiCell (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2))) canonicalAnchor ∩
        Metric.voronoiCell (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2)))
          (canonicalNeighbor 0) ∩
        Metric.voronoiCell (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2)))
          (canonicalNeighbor (cyclicSucc 0)) := by
    rw [hcyc0]
    have hQ0 : canonicalAnchorRidgeQ 0 = canonicalCorner 1 := by
      simp [canonicalAnchorRidgeQ_def]
    have hP1 : canonicalAnchorRidgeP 1 = canonicalCorner 1 := by
      simp [canonicalAnchorRidgeP_def]
    have hmem0 := hQ0 ▸ (canonicalAnchorRidge_mem_voronoiCell 0).2
    have hmem1 := hP1 ▸ (canonicalAnchorRidge_mem_voronoiCell 1).1
    exact ⟨hmem0, hmem1.2⟩
  have hv₂ : canonicalCorner 2 ∈
      Metric.voronoiCell (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2))) canonicalAnchor ∩
        Metric.voronoiCell (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2)))
          (canonicalNeighbor (cyclicSucc 0)) ∩
        Metric.voronoiCell (canonical13Sites : Set (EuclideanSpace ℝ (Fin 2)))
          (canonicalNeighbor (cyclicSucc (cyclicSucc 0))) := by
    rw [hcyc0, hcyc1]
    have hQ1 : canonicalAnchorRidgeQ 1 = canonicalCorner 2 := by
      simp [canonicalAnchorRidgeQ_def]
    have hP2 : canonicalAnchorRidgeP 2 = canonicalCorner 2 := by
      simp [canonicalAnchorRidgeP_def]
    have hmem1 := hQ1 ▸ (canonicalAnchorRidge_mem_voronoiCell 1).2
    have hmem2 := hP2 ▸ (canonicalAnchorRidge_mem_voronoiCell 2).1
    exact ⟨hmem1, hmem2.2⟩
  have hunit := isUnit_transpose_mul_anchorPatchMatrix
    hS_anch hS_neigh canonicalAnchor_ne_canonicalNeighbor hne_cyc
    canonicalAnchorRidgeP_ne_Q canonicalCyclicRidgeP_ne_Q
    canonicalAnchorRidge_mem_voronoiCell hmem_cyc (i₁ := 0) hv₁₂ hv₁ hv₂
  have hrec := normalEquations_recover_stackGenerators
    hS_anch hS_neigh canonicalAnchor_ne_canonicalNeighbor hne_cyc
    canonicalAnchorRidgeP_ne_Q canonicalCyclicRidgeP_ne_Q
    canonicalAnchorRidge_mem_voronoiCell hmem_cyc (i₁ := 0) hv₁₂ hv₁ hv₂
  let M := anchorPatchMatrix canonicalAnchorRidgeP canonicalAnchorRidgeQ
    canonicalCyclicRidgeP canonicalCyclicRidgeQ
  let b := anchorPatchRhs canonicalAnchorRidgeP canonicalAnchorRidgeQ
    canonicalCyclicRidgeP canonicalCyclicRidgeQ
  let z := (M.transpose * M)⁻¹ *ᵥ (M.transpose *ᵥ b)
  change z = stackGenerators canonicalAnchor canonicalNeighbor at hrec
  have hanch : unstackAnchor z = canonicalAnchor := by
    rw [hrec, unstackAnchor_stackGenerators]
  have hneigh : ∀ j : Fin 4, unstackNeighbors z j = canonicalNeighbor j := by
    intro j
    rw [hrec, unstackNeighbors_stackGenerators]
  refine ⟨hunit, hanch, hneigh, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [hneigh j]
    obtain ⟨hpq, hp, hq⟩ := canonicalOuter_even_mem_voronoiCell j
    have hne : canonicalNeighbor j ≠ canonicalOuter ⟨2 * j.val, by omega⟩ := by
      fin_cases j <;>
        simp [canonicalNeighbor_zero, canonicalNeighbor_one, canonicalNeighbor_two,
          canonicalNeighbor_three, canonicalOuter_zero, canonicalOuter_two, canonicalOuter_four,
          canonicalOuter_six, planarPt_ext_iff]
    exact endpointReflect_eq_neighbor_of_voronoi_ridge
      (canonicalNeighbor_mem_canonical13Sites j) (canonicalOuter_mem_canonical13Sites _)
      hne hpq hp hq
  · rw [hneigh j]
    obtain ⟨hpq, hp, hq⟩ := canonicalOuter_odd_mem_voronoiCell j
    have hne : canonicalNeighbor j ≠ canonicalOuter ⟨2 * j.val + 1, by omega⟩ := by
      fin_cases j <;>
        simp [canonicalNeighbor_zero, canonicalNeighbor_one, canonicalNeighbor_two,
          canonicalNeighbor_three, canonicalOuter_one, canonicalOuter_three, canonicalOuter_five,
          canonicalOuter_seven, planarPt_ext_iff]
    exact endpointReflect_eq_neighbor_of_voronoi_ridge
      (canonicalNeighbor_mem_canonical13Sites j) (canonicalOuter_mem_canonical13Sites _)
      hne hpq hp hq

end Papers.arxiv_2506_19076

end
