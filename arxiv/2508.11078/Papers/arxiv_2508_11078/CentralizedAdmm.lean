module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yacine Mokhtari, "A Heuristic Alternating
   Direction Method of Multipliers Framework for Distributed and Centralized Tree-Constrained
   Optimization: Applications to Hop-Constrained Spanning Tree Multicommodity Flow Design",
   arXiv:2508.11078 (2026-03-08), https://arxiv.org/abs/2508.11078. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements, formulations, and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied. See
   Papers/arxiv_2508_11078/README.md.
-/

public import Papers.arxiv_2508_11078.ArborescenceProjection
public import Papers.arxiv_2508_11078.SpanningTreePolytope

/-!
# Centralized ADMM Framework for Tree-Constrained Optimization

This module formalizes the centralized Alternating Direction Method of Multipliers (ADMM)
framework from Yacine Mokhtari, *A Heuristic Alternating Direction Method of Multipliers Framework
for Distributed and Centralized Tree-Constrained Optimization: Applications to Hop-Constrained
Spanning Tree Multicommodity Flow Design* (`arXiv:2508.11078`,
`interacttfssample.tex`):

1. **MINLP formulation and continuous relaxation**: `Papers.arxiv_2508_11078.minlpFeasibleSet`
   models the mixed-integer nonlinear feasible region `𝒳 × 𝒵` constrained by `g(x, z) ≤ 0`,
   `Papers.arxiv_2508_11078.relaxedSigma` defines the continuous relaxation `Σ` over
   `𝒳 × [0, 1]^E`, and `Papers.arxiv_2508_11078.centralAugLagrangian` defines the consensus
   augmented Lagrangian `L_ρ(x, w, z, μ)`.
2. **Convexity and scaled-dual equivalence**: `Papers.arxiv_2508_11078.convex_relaxedSigma`,
   `Papers.arxiv_2508_11078.convexOn_norm_sq_sub_add_snd`, and
   `Papers.arxiv_2508_11078.convexOn_central_primal_subproblem` establish convexity of `Σ` and the
   `(AA1)` primal subproblem objective;
   `Papers.arxiv_2508_11078.isMinOn_centralAugLagrangian_iff_scaled` and
   `Papers.arxiv_2508_11078.isMinOn_centralAugLagrangian_iff_inv_smul` establish equivalence
   between
   the unscaled augmented Lagrangian and the scaled `(AA1)` subproblem.
3. **Combinatorial reduction of `(AA2)`**:
`Papers.arxiv_2508_11078.isMinOn_norm_sq_sub_add_iff_inner`
   proves that quadratic projection onto any constant-norm subset `𝒵` reduces to linear
   minimization against `μ - w`, and `Papers.arxiv_2508_11078.centralized_admm_z_update_iff_mst`,
   `Papers.arxiv_2508_11078.kruskal_solves_centralized_admm_z_update`, and
   `Papers.arxiv_2508_11078.centralized_admm_z_update_iff_mwra` specialize this reduction to
   Minimum Spanning Tree (MST) and Minimum Weight Rooted Arborescence (MWRA) subproblems.
4. **Iterates, centralized stopping residual, and fixed-point feasibility**:
   `Papers.arxiv_2508_11078.CentralAdmmState`, `Papers.arxiv_2508_11078.IsCentralAdmmStep`,
   `Papers.arxiv_2508_11078.centralResidual`, and
   `Papers.arxiv_2508_11078.isFeasible_of_isCentralAdmmStep_of_centralResidual_eq_zero`, together
   with
   concrete non-vacuity witnesses on the complete graph `K_3`.

## Main declarations

* `Papers.arxiv_2508_11078.minlpFeasibleSet`, `Papers.arxiv_2508_11078.minlpFeasibleSet_def`,
  `Papers.arxiv_2508_11078.mem_minlpFeasibleSet_iff`, `Papers.arxiv_2508_11078.relaxedSigma`,
  `Papers.arxiv_2508_11078.relaxedSigma_def`, `Papers.arxiv_2508_11078.mem_relaxedSigma_iff`,
  `Papers.arxiv_2508_11078.minlpFeasibleSet_eq_relaxedSigma_inter`,
  `Papers.arxiv_2508_11078.minlpFeasibleSet_subset_relaxedSigma`.
* `Papers.arxiv_2508_11078.centralAugLagrangian`,
  `Papers.arxiv_2508_11078.centralAugLagrangian_def`,
  `Papers.arxiv_2508_11078.centralAugLagrangian_eq_of_eq`.
* `Papers.arxiv_2508_11078.convex_relaxedSigma`,
  `Papers.arxiv_2508_11078.convexOn_norm_sq_sub_add_snd`,
  `Papers.arxiv_2508_11078.convexOn_central_primal_subproblem`,
  `Papers.arxiv_2508_11078.centralAugLagrangian_smul_add_eq`,
  `Papers.arxiv_2508_11078.isMinOn_centralAugLagrangian_iff_scaled`,
  `Papers.arxiv_2508_11078.isMinOn_centralAugLagrangian_iff_inv_smul`.
* `Papers.arxiv_2508_11078.norm_sq_sub_add_eq_of_norm_sq_eq`,
  `Papers.arxiv_2508_11078.norm_sq_eq_card_sub_one_of_zero_one_sum`,
  `Papers.arxiv_2508_11078.isMinOn_norm_sq_sub_add_iff_inner`,
  `Papers.arxiv_2508_11078.centralized_admm_z_update_iff_mst`,
  `Papers.arxiv_2508_11078.kruskal_solves_centralized_admm_z_update`,
  `Papers.arxiv_2508_11078.centralized_admm_z_update_iff_mwra`.
* `Papers.arxiv_2508_11078.CentralAdmmState`, `Papers.arxiv_2508_11078.IsCentralAdmmStep`,
  `Papers.arxiv_2508_11078.isCentralAdmmStep_def`,
  `Papers.arxiv_2508_11078.isCentralAdmmStep_iff`,
  `Papers.arxiv_2508_11078.centralResidual`, `Papers.arxiv_2508_11078.centralResidual_def`,
  `Papers.arxiv_2508_11078.centralResidual_nonneg`,
  `Papers.arxiv_2508_11078.centralResidual_eq_zero_iff`,
  `Papers.arxiv_2508_11078.isFeasible_of_isCentralAdmmStep_of_centralResidual_eq_zero`,
  `Papers.arxiv_2508_11078.isCentralAdmmStep_mst_fin_three_witness`,
  `Papers.arxiv_2508_11078.isCentralAdmmStep_fixed_point_mst_fin_three_witness`.

## Source correspondence

Source file: `interacttfssample.tex` (`arXiv:2508.11078`):

* Section 1.1: MINLP feasible set `minlpFeasibleSet` and continuous
  relaxation `relaxedSigma`.
* Section 2.2:
  augmented Lagrangian `centralAugLagrangian`, convexity of `Σ` and `(AA1)`
  (`convex_relaxedSigma`, `convexOn_norm_sq_sub_add_snd`,
  `convexOn_central_primal_subproblem`), scaled/unscaled `(AA1)` equivalence
  (`isMinOn_centralAugLagrangian_iff_scaled`, `isMinOn_centralAugLagrangian_iff_inv_smul`), and
  state transition `CentralAdmmState` / `IsCentralAdmmStep`.
* Section 2.2: norm-squared expansion `norm_sq_sub_add_eq_of_norm_sq_eq`,
  `norm_sq_eq_card_sub_one_of_zero_one_sum`, abstract equivalence
  `isMinOn_norm_sq_sub_add_iff_inner`, MST specialization
  `centralized_admm_z_update_iff_mst`, Kruskal solver realization
  `kruskal_solves_centralized_admm_z_update`, and MWRA specialization
  `centralized_admm_z_update_iff_mwra`.
* Section 2.4: centralized stopping residual `centralResidual` and
  zero-residual feasibility/stationarity theorem
  `isFeasible_of_isCentralAdmmStep_of_centralResidual_eq_zero`.

## Formalization Notes

Section 1.1 of `interacttfssample.tex` (`arXiv:2508.11078`,
2026-03-08) refers to `[0, 1]^m` as the convex hull of `\mathcal{Z}` (see `SpanningTreePolytope`
for the strict inclusion on `K_3`); Sections 2.2 and 2.4 contain no discrepancies in the
formalized statements (with `\mathcal{X}` generalized from `\mathbb{R}^m` to
`EuclideanSpace ℝ P`).
-/

@[expose] public section

namespace Papers.arxiv_2508_11078

open scoped BigOperators InnerProductSpace

/-! ### MINLP Feasible Set, Continuous Relaxation `Σ`, and Augmented Lagrangian -/

section Formulations

/-- Feasible set of the tree-constrained MINLP problem: pairs `(x, z)` with `x ∈ 𝒳`, `z ∈ 𝒵`,
and `g (x, z) j ≤ 0` for all `j : Q`. -/
def minlpFeasibleSet {P E Q : Type*} (𝒳 : Set (EuclideanSpace ℝ P))
    (𝒵 : Set (EuclideanSpace ℝ E)) (g : EuclideanSpace ℝ P × EuclideanSpace ℝ E → Q → ℝ) :
    Set (EuclideanSpace ℝ P × EuclideanSpace ℝ E) :=
  { p | p.1 ∈ 𝒳 ∧ p.2 ∈ 𝒵 ∧ ∀ j : Q, g p j ≤ 0 }

/-- Definitional unfolding of `minlpFeasibleSet`. -/
theorem minlpFeasibleSet_def {P E Q : Type*} (𝒳 : Set (EuclideanSpace ℝ P))
    (𝒵 : Set (EuclideanSpace ℝ E)) (g : EuclideanSpace ℝ P × EuclideanSpace ℝ E → Q → ℝ) :
    minlpFeasibleSet 𝒳 𝒵 g = { p | p.1 ∈ 𝒳 ∧ p.2 ∈ 𝒵 ∧ ∀ j : Q, g p j ≤ 0 } :=
  rfl

/-- Membership characterization for `minlpFeasibleSet`. -/
@[simp, grind =] theorem mem_minlpFeasibleSet_iff {P E Q : Type*}
    {𝒳 : Set (EuclideanSpace ℝ P)} {𝒵 : Set (EuclideanSpace ℝ E)}
    {g : EuclideanSpace ℝ P × EuclideanSpace ℝ E → Q → ℝ}
    {p : EuclideanSpace ℝ P × EuclideanSpace ℝ E} :
    p ∈ minlpFeasibleSet 𝒳 𝒵 g ↔ p.1 ∈ 𝒳 ∧ p.2 ∈ 𝒵 ∧ ∀ j : Q, g p j ≤ 0 :=
  Iff.rfl

/-- Continuous relaxation feasible set `Σ` obtained by replacing `𝒵` with `unitCube E`. -/
def relaxedSigma {P E Q : Type*} (𝒳 : Set (EuclideanSpace ℝ P))
    (g : EuclideanSpace ℝ P × EuclideanSpace ℝ E → Q → ℝ) :
    Set (EuclideanSpace ℝ P × EuclideanSpace ℝ E) :=
  { p | p.1 ∈ 𝒳 ∧ p.2 ∈ unitCube E ∧ ∀ j : Q, g p j ≤ 0 }

/-- Definitional unfolding of `relaxedSigma`. -/
theorem relaxedSigma_def {P E Q : Type*} (𝒳 : Set (EuclideanSpace ℝ P))
    (g : EuclideanSpace ℝ P × EuclideanSpace ℝ E → Q → ℝ) :
    relaxedSigma 𝒳 g = { p | p.1 ∈ 𝒳 ∧ p.2 ∈ unitCube E ∧ ∀ j : Q, g p j ≤ 0 } :=
  rfl

/-- Membership characterization for `relaxedSigma`. -/
@[simp, grind =] theorem mem_relaxedSigma_iff {P E Q : Type*}
    {𝒳 : Set (EuclideanSpace ℝ P)} {g : EuclideanSpace ℝ P × EuclideanSpace ℝ E → Q → ℝ}
    {p : EuclideanSpace ℝ P × EuclideanSpace ℝ E} :
    p ∈ relaxedSigma 𝒳 g ↔ p.1 ∈ 𝒳 ∧ p.2 ∈ unitCube E ∧ ∀ j : Q, g p j ≤ 0 :=
  Iff.rfl

/-- Whenever `𝒵 ⊆ unitCube E`, `minlpFeasibleSet 𝒳 𝒵 g` equals the subset of `relaxedSigma 𝒳 g`
whose second coordinate lies in `𝒵`. -/
theorem minlpFeasibleSet_eq_relaxedSigma_inter {P E Q : Type*}
    {𝒳 : Set (EuclideanSpace ℝ P)} {𝒵 : Set (EuclideanSpace ℝ E)}
    {g : EuclideanSpace ℝ P × EuclideanSpace ℝ E → Q → ℝ} (h𝒵 : 𝒵 ⊆ unitCube E) :
    minlpFeasibleSet 𝒳 𝒵 g = { p ∈ relaxedSigma 𝒳 g | p.2 ∈ 𝒵 } := by
  ext p
  simp only [mem_minlpFeasibleSet_iff, mem_relaxedSigma_iff]
  exact ⟨fun ⟨hx, hz, hg⟩ ↦ ⟨⟨hx, h𝒵 hz, hg⟩, hz⟩,
    fun ⟨⟨hx, _, hg⟩, hz⟩ ↦ ⟨hx, hz, hg⟩⟩

/-- Whenever `𝒵 ⊆ unitCube E`, every MINLP-feasible pair belongs to `relaxedSigma 𝒳 g`. -/
theorem minlpFeasibleSet_subset_relaxedSigma {P E Q : Type*}
    {𝒳 : Set (EuclideanSpace ℝ P)} {𝒵 : Set (EuclideanSpace ℝ E)}
    {g : EuclideanSpace ℝ P × EuclideanSpace ℝ E → Q → ℝ} (h𝒵 : 𝒵 ⊆ unitCube E) :
    minlpFeasibleSet 𝒳 𝒵 g ⊆ relaxedSigma 𝒳 g := by
  rw [minlpFeasibleSet_eq_relaxedSigma_inter h𝒵]
  exact Set.sep_subset _ _

/-- Unscaled augmented Lagrangian `L_ρ(x, w, z, μ) = f(x, w) + ⟪μ, z - w⟫_ℝ + (ρ / 2) * ‖z - w‖ ^ 2`
associated with the consensus constraint `w = z`. -/
noncomputable def centralAugLagrangian {P E : Type*} [Fintype E]
    (f : EuclideanSpace ℝ P × EuclideanSpace ℝ E → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ P) (w z μ : EuclideanSpace ℝ E) : ℝ :=
  f (x, w) + ⟪μ, z - w⟫_ℝ + (ρ / 2) * ‖z - w‖ ^ 2

/-- Definitional unfolding of `centralAugLagrangian`. -/
theorem centralAugLagrangian_def {P E : Type*} [Fintype E]
    (f : EuclideanSpace ℝ P × EuclideanSpace ℝ E → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ P) (w z μ : EuclideanSpace ℝ E) :
    centralAugLagrangian f ρ x w z μ = f (x, w) + ⟪μ, z - w⟫_ℝ + (ρ / 2) * ‖z - w‖ ^ 2 :=
  rfl

/-- At consensus `w = z`, `centralAugLagrangian` reduces to the objective `f (x, z)`. -/
theorem centralAugLagrangian_eq_of_eq {P E : Type*} [Fintype E]
    (f : EuclideanSpace ℝ P × EuclideanSpace ℝ E → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ P) {w z : EuclideanSpace ℝ E} (μ : EuclideanSpace ℝ E)
    (hwz : w = z) :
    centralAugLagrangian f ρ x w z μ = f (x, z) := by
  subst hwz
  simp [centralAugLagrangian_def]

end Formulations

/-! ### Convexity of `Σ` and `(AA1)`, and Scaled vs Unscaled Equivalence -/

section ConvexityAndScaling

/-- If `𝒳` is convex and every constraint `p ↦ g p j` is convex on `𝒳 ×ˢ unitCube E`, then
`relaxedSigma 𝒳 g` is convex over `ℝ`. -/
theorem convex_relaxedSigma {P E Q : Type*}
    {𝒳 : Set (EuclideanSpace ℝ P)} {g : EuclideanSpace ℝ P × EuclideanSpace ℝ E → Q → ℝ}
    (h𝒳 : Convex ℝ 𝒳)
    (hg : ∀ j : Q, ConvexOn ℝ (𝒳 ×ˢ unitCube E) (fun p ↦ g p j)) :
    Convex ℝ (relaxedSigma 𝒳 g) := by
  intro p hp q hq a b ha hb hab
  rw [mem_relaxedSigma_iff] at hp hq ⊢
  refine ⟨h𝒳 hp.1 hq.1 ha hb hab, convex_unitCube E hp.2.1 hq.2.1 ha hb hab, fun j ↦ ?_⟩
  have hconv : g (a • p + b • q) j ≤ a * g p j + b * g q j := by
    simpa only [smul_eq_mul] using (hg j).2 ⟨hp.1, hp.2.1⟩ ⟨hq.1, hq.2.1⟩ ha hb hab
  have ha_le : a * g p j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha (hp.2.2 j)
  have hb_le : b * g q j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (hq.2.2 j)
  exact hconv.trans (add_nonpos ha_le hb_le)

/-- Convexity of the quadratic consensus penalty `p ↦ ‖z - p.2 + μ‖ ^ 2` on `Set.univ`, proved
directly via inner-product expansion. -/
theorem convexOn_norm_sq_sub_add_snd {P E : Type*} [Fintype E] (z μ : EuclideanSpace ℝ E) :
    ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ P × EuclideanSpace ℝ E))
      (fun p ↦ ‖z - p.2 + μ‖ ^ 2) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  let u : EuclideanSpace ℝ E := z - p.2 + μ
  let v : EuclideanSpace ℝ E := z - q.2 + μ
  have hlin : z - (a • p + b • q).2 + μ = a • u + b • v := by
    have h1 : (a + b) • (z + μ) = z + μ := by rw [hab, one_smul]
    calc
      z - (a • p + b • q).2 + μ = (z + μ) - (a • p.2 + b • q.2) := by
        simp only [Prod.snd_add, Prod.smul_snd]; abel
      _ = (a + b) • (z + μ) - (a • p.2 + b • q.2) := by rw [h1]
      _ = a • u + b • v := by
        simp only [u, v, add_smul, smul_add, smul_sub]; abel
  dsimp only
  rw [hlin, smul_eq_mul, smul_eq_mul]
  have hnorm_sum : ‖a • u + b • v‖ ^ 2 =
      a ^ 2 * ‖u‖ ^ 2 + 2 * a * b * ⟪u, v⟫_ℝ + b ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      inner_smul_left, inner_smul_right, conj_trivial]
    ring
  have hnorm_sub : 0 ≤ a * b * (‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2) := by
    rw [← norm_sub_sq_real]
    positivity
  have hinner_le : 2 * a * b * ⟪u, v⟫_ℝ ≤ a * b * ‖u‖ ^ 2 + a * b * ‖v‖ ^ 2 := by
    linarith
  have ha_id : a = a ^ 2 + a * b := by
    calc a = a * (a + b) := by rw [hab, mul_one]
      _ = a ^ 2 + a * b := by ring
  have hb_id : b = a * b + b ^ 2 := by
    calc b = b * (a + b) := by rw [hab, mul_one]
      _ = a * b + b ^ 2 := by ring
  calc
    ‖a • u + b • v‖ ^ 2
      = a ^ 2 * ‖u‖ ^ 2 + 2 * a * b * ⟪u, v⟫_ℝ + b ^ 2 * ‖v‖ ^ 2 := hnorm_sum
    _ ≤ (a ^ 2 + a * b) * ‖u‖ ^ 2 + (a * b + b ^ 2) * ‖v‖ ^ 2 := by linarith
    _ = a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by rw [← ha_id, ← hb_id]

/-- Under convexity of `𝒳`, `f`, and each `g · j` on `𝒳 ×ˢ unitCube E`, together with `0 ≤ ρ`,
the centralized ADMM `(AA1)` subproblem objective `p ↦ f p + (ρ / 2) * ‖z - p.2 + μ‖ ^ 2` is
convex on `relaxedSigma 𝒳 g`. -/
theorem convexOn_central_primal_subproblem {P E Q : Type*} [Fintype E]
    {f : EuclideanSpace ℝ P × EuclideanSpace ℝ E → ℝ}
    {g : EuclideanSpace ℝ P × EuclideanSpace ℝ E → Q → ℝ}
    {𝒳 : Set (EuclideanSpace ℝ P)} {ρ : ℝ}
    (h𝒳 : Convex ℝ 𝒳)
    (hf : ConvexOn ℝ (𝒳 ×ˢ unitCube E) f)
    (hg : ∀ j : Q, ConvexOn ℝ (𝒳 ×ˢ unitCube E) (fun p ↦ g p j))
    (hρ : 0 ≤ ρ) (z μ : EuclideanSpace ℝ E) :
    ConvexOn ℝ (relaxedSigma 𝒳 g) (fun p ↦ f p + (ρ / 2) * ‖z - p.2 + μ‖ ^ 2) := by
  have hSigma : Convex ℝ (relaxedSigma 𝒳 g) := convex_relaxedSigma h𝒳 hg
  have hsub : relaxedSigma 𝒳 g ⊆ 𝒳 ×ˢ unitCube E := fun p hp ↦ by
    rw [mem_relaxedSigma_iff] at hp
    exact ⟨hp.1, hp.2.1⟩
  have hf' : ConvexOn ℝ (relaxedSigma 𝒳 g) f := hf.subset hsub hSigma
  have hpen : ConvexOn ℝ (relaxedSigma 𝒳 g) (fun p ↦ (ρ / 2) * ‖z - p.2 + μ‖ ^ 2) :=
    ((convexOn_norm_sq_sub_add_snd (P := P) z μ).subset (Set.subset_univ _) hSigma).smul
      (by linarith)
  exact hf'.add hpen

/-- Completing the square relates `centralAugLagrangian f ρ x w z (ρ • μ)` to the scaled
`(AA1)` objective up to the `p`-independent constant `(ρ / 2) * ‖μ‖ ^ 2`. -/
theorem centralAugLagrangian_smul_add_eq {P E : Type*} [Fintype E]
    (f : EuclideanSpace ℝ P × EuclideanSpace ℝ E → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ P) (w z μ : EuclideanSpace ℝ E) :
    centralAugLagrangian f ρ x w z (ρ • μ) + (ρ / 2) * ‖μ‖ ^ 2 =
      f (x, w) + (ρ / 2) * ‖z - w + μ‖ ^ 2 := by
  rw [centralAugLagrangian_def, inner_smul_left, conj_trivial, norm_add_sq_real, real_inner_comm]
  ring

/-- Minimizing the unscaled augmented Lagrangian with multiplier `ρ • μ` over `relaxedSigma 𝒳 g`
is equivalent to minimizing the scaled `(AA1)` subproblem objective
`f p + (ρ / 2) * ‖z - p.2 + μ‖ ^ 2` over `relaxedSigma 𝒳 g`. -/
theorem isMinOn_centralAugLagrangian_iff_scaled {P E Q : Type*} [Fintype E]
    (f : EuclideanSpace ℝ P × EuclideanSpace ℝ E → ℝ)
    (g : EuclideanSpace ℝ P × EuclideanSpace ℝ E → Q → ℝ)
    (𝒳 : Set (EuclideanSpace ℝ P)) (ρ : ℝ) (z μ : EuclideanSpace ℝ E)
    (p₀ : EuclideanSpace ℝ P × EuclideanSpace ℝ E) :
    IsMinOn (fun p ↦ centralAugLagrangian f ρ p.1 p.2 z (ρ • μ)) (relaxedSigma 𝒳 g) p₀ ↔
      IsMinOn (fun p ↦ f p + (ρ / 2) * ‖z - p.2 + μ‖ ^ 2) (relaxedSigma 𝒳 g) p₀ := by
  simp only [isMinOn_iff, ← centralAugLagrangian_smul_add_eq]
  refine forall₂_congr fun p _ ↦ ?_
  exact ⟨fun h ↦ add_le_add_left h _, fun h ↦ le_of_add_le_add_right h⟩

/-- For `0 < ρ`, minimizing the unscaled augmented Lagrangian with multiplier `μ` over
`relaxedSigma 𝒳 g` is equivalent to minimizing the scaled `(AA1)` subproblem with scaled dual
variable `ρ⁻¹ • μ`. -/
theorem isMinOn_centralAugLagrangian_iff_inv_smul {P E Q : Type*} [Fintype E]
    (f : EuclideanSpace ℝ P × EuclideanSpace ℝ E → ℝ)
    (g : EuclideanSpace ℝ P × EuclideanSpace ℝ E → Q → ℝ)
    (𝒳 : Set (EuclideanSpace ℝ P)) {ρ : ℝ} (hρ : 0 < ρ) (z μ : EuclideanSpace ℝ E)
    (p₀ : EuclideanSpace ℝ P × EuclideanSpace ℝ E) :
    IsMinOn (fun p ↦ centralAugLagrangian f ρ p.1 p.2 z μ) (relaxedSigma 𝒳 g) p₀ ↔
      IsMinOn (fun p ↦ f p + (ρ / 2) * ‖z - p.2 + ρ⁻¹ • μ‖ ^ 2) (relaxedSigma 𝒳 g) p₀ := by
  rw [← isMinOn_centralAugLagrangian_iff_scaled f g 𝒳 ρ z (ρ⁻¹ • μ) p₀, smul_inv_smul₀ hρ.ne']

end ConvexityAndScaling

/-! ### Proposition 2.1: Combinatorial Reduction of `(AA2)` to MST and MWRA -/

section PropositionTwoOne

/-- Expansion of `‖z - w + μ‖ ^ 2` when `‖z‖ ^ 2 = c`. -/
theorem norm_sq_sub_add_eq_of_norm_sq_eq {E : Type*} [Fintype E]
    {z : EuclideanSpace ℝ E} {c : ℝ} (hz : ‖z‖ ^ 2 = c) (w μ : EuclideanSpace ℝ E) :
    ‖z - w + μ‖ ^ 2 = c + ‖μ - w‖ ^ 2 + 2 * ⟪z, μ - w⟫_ℝ := by
  have heq : z - w + μ = z + (μ - w) := by abel
  rw [heq, norm_add_sq_real, hz]
  ring

/-- Every `{0, 1}`-valued vector `z : EuclideanSpace ℝ E` whose coordinate sum equals `c` has
squared Euclidean norm `‖z‖ ^ 2 = c`. -/
theorem norm_sq_eq_card_sub_one_of_zero_one_sum {E : Type*} [Fintype E]
    {z : EuclideanSpace ℝ E} {c : ℝ} (h01 : ∀ e : E, z e = 0 ∨ z e = 1)
    (hsum : ∑ e : E, z e = c) : ‖z‖ ^ 2 = c := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hsq : ∑ e : E, z e ^ 2 = ∑ e : E, z e := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rcases h01 e with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num
  rw [hsq, hsum]

/-- Abstract Proposition 2.1: on any set `𝒵` where `‖z‖ ^ 2 = c` holds identically, minimizing
`z ↦ ‖z - w + μ‖ ^ 2` at `z₀ ∈ 𝒵` is equivalent to minimizing the linear inner product
`z ↦ ⟪z, μ - w⟫_ℝ` over `𝒵`. -/
theorem isMinOn_norm_sq_sub_add_iff_inner {E : Type*} [Fintype E]
    {𝒵 : Set (EuclideanSpace ℝ E)} {c : ℝ} (hnorm : ∀ z ∈ 𝒵, ‖z‖ ^ 2 = c)
    {z₀ : EuclideanSpace ℝ E} (hz₀ : z₀ ∈ 𝒵) (w μ : EuclideanSpace ℝ E) :
    IsMinOn (fun z ↦ ‖z - w + μ‖ ^ 2) 𝒵 z₀ ↔ IsMinOn (fun z ↦ ⟪z, μ - w⟫_ℝ) 𝒵 z₀ := by
  have hz₀_norm : ‖z₀‖ ^ 2 = c := hnorm z₀ hz₀
  rw [isMinOn_iff, isMinOn_iff]
  refine forall₂_congr fun z hz ↦ ?_
  rw [norm_sq_sub_add_eq_of_norm_sq_eq hz₀_norm w μ,
    norm_sq_sub_add_eq_of_norm_sq_eq (hnorm z hz) w μ]
  constructor <;> intro h <;> linarith

private lemma finite_of_isSpanningTree {V : Type*} {G : SimpleGraph V}
    {T : Finset (Sym2 V)} (hT : G.IsSpanningTree (T : Set (Sym2 V))) :
    Finite V := by
  classical
  have hconn := hT.2.connected
  let v₀ : V := hconn.nonempty.some
  have hcov : (Set.univ : Set V) ⊆ insert v₀ (⋃ e ∈ (T : Set (Sym2 V)), (e : Set V)) := by
    intro v _
    rcases eq_or_ne v v₀ with rfl | hne
    · exact Set.mem_insert v₀ _
    · refine Set.mem_insert_of_mem _ (Set.mem_iUnion₂.mpr ?_)
      obtain ⟨p⟩ := hconn v₀ v
      cases hp : p.reverse with
      | nil => exact (hne rfl).elim
      | @cons _ u _ hadj _ =>
        have hedge : s(v, u) ∈ (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).edgeSet := by
          simpa [SimpleGraph.mem_edgeSet] using hadj
        rw [SimpleGraph.edgeSet_fromEdgeSet] at hedge
        exact ⟨s(v, u), hedge.1, Sym2.mem_mk_left v u⟩
  have hunion : (insert v₀ (⋃ e ∈ (T : Set (Sym2 V)), (e : Set V))).Finite :=
    ((T.finite_toSet).biUnion fun e _ ↦ by
      induction e using Sym2.inductionOn with
      | _ a b => simp [Sym2.coe_mk]).insert v₀
  exact Set.finite_univ_iff.mp (hunion.subset hcov)

/-- MST specialization of Proposition 2.1: minimizing `z ↦ ‖z - w + μ‖ ^ 2` over
`spanningTreeIndicatorSet G` at `spanningTreeVec G T` is equivalent to solving the Minimum
Spanning Tree problem with edge weights `μ - w`. -/
theorem centralized_admm_z_update_iff_mst {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {T : Finset (Sym2 V)}
    (hT : G.IsSpanningTree (T : Set (Sym2 V))) (w μ : EuclideanSpace ℝ G.edgeFinset) :
    IsMinOn (fun z ↦ ‖z - w + μ‖ ^ 2) (spanningTreeIndicatorSet G) (spanningTreeVec G T) ↔
      ∀ T' : Finset (Sym2 V), G.IsSpanningTree T' →
        ∑ e ∈ T, (if he : e ∈ G.edgeFinset then (μ - w) ⟨e, he⟩ else 0) ≤
          ∑ e ∈ T', (if he : e ∈ G.edgeFinset then (μ - w) ⟨e, he⟩ else 0) := by
  have hfin : Finite V := finite_of_isSpanningTree hT
  let instV : Fintype V := Fintype.ofFinite V
  have hnorm : ∀ z ∈ spanningTreeIndicatorSet G, ‖z‖ ^ 2 = (Fintype.card V : ℝ) - 1 :=
    fun z hz ↦ @norm_sq_eq_card_sub_one_of_mem_spanningTreeIndicatorSet V instV _ G _ z hz
  rw [isMinOn_norm_sq_sub_add_iff_inner hnorm
    ((mem_spanningTreeIndicatorSet_iff).mpr ⟨T, hT, rfl⟩) w μ]
  exact isMinOn_inner_spanningTreeIndicatorSet_iff (μ - w) hT

/-- Kruskal realization for the centralized ADMM `(AA2)` step: when `G` is connected and `τ`
orders `μ - w` nondecreasingly, `spanningTreeVec G (G.kruskalFinset τ)` belongs to
`spanningTreeIndicatorSet G`, solves `(AA2)`, and realizes an optimal MST for weights `μ - w`. -/
theorem kruskal_solves_centralized_admm_z_update {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.Connected)
    (w μ : EuclideanSpace ℝ G.edgeFinset) {m : ℕ} {τ : Fin m ≃ ↥G.edgeFinset}
    (hτ : Monotone (fun i ↦ (μ - w) (τ i))) :
    spanningTreeVec G (G.kruskalFinset τ) ∈ spanningTreeIndicatorSet G ∧
      IsMinOn (fun z ↦ ‖z - w + μ‖ ^ 2) (spanningTreeIndicatorSet G)
        (spanningTreeVec G (G.kruskalFinset τ)) ∧
      ∀ T' : Finset (Sym2 V), G.IsSpanningTree T' →
        ∑ e ∈ G.kruskalFinset τ, (if he : e ∈ G.edgeFinset then (μ - w) ⟨e, he⟩ else 0) ≤
          ∑ e ∈ T', (if he : e ∈ G.edgeFinset then (μ - w) ⟨e, he⟩ else 0) := by
  obtain ⟨hmem, hmin⟩ := kruskal_isMinOn_spanningTreeIndicatorSet hG (μ - w) hτ
  have hT : G.IsSpanningTree (G.kruskalFinset τ : Set (Sym2 V)) :=
    hG.isSpanningTree_kruskalFinset τ
  have hmst : ∀ T' : Finset (Sym2 V), G.IsSpanningTree T' →
      ∑ e ∈ G.kruskalFinset τ, (if he : e ∈ G.edgeFinset then (μ - w) ⟨e, he⟩ else 0) ≤
        ∑ e ∈ T', (if he : e ∈ G.edgeFinset then (μ - w) ⟨e, he⟩ else 0) :=
    (isMinOn_inner_spanningTreeIndicatorSet_iff (μ - w) hT).mp hmin
  exact ⟨hmem, (centralized_admm_z_update_iff_mst hT w μ).mpr hmst, hmst⟩

/-- MWRA specialization of Proposition 2.1: minimizing `z ↦ ‖z - w + μ‖ ^ 2` over
`arborescenceIndicatorSet E r` at `arborescenceVec E B` (for a rooted arborescence `B ⊆ E`) is
equivalent to solving the Minimum Weight Rooted Arborescence problem with arc weights `μ - w`. -/
theorem centralized_admm_z_update_iff_mwra {V : Type*} [Finite V] {Q : V → V → Type*}
    {E B : Finset (Σ u v, Q u v)} {r : V} (hBE : B ⊆ E)
    (hB : TauCeti.IsRootedArborescence r B) (w μ : EuclideanSpace ℝ E) :
    IsMinOn (fun z ↦ ‖z - w + μ‖ ^ 2) (arborescenceIndicatorSet E r) (arborescenceVec E B) ↔
      ∀ B', ∀ hB'E : B' ⊆ E, TauCeti.IsRootedArborescence r B' →
        ∑ a : B, (μ - w) ⟨a.1, hBE a.2⟩ ≤ ∑ a : B', (μ - w) ⟨a.1, hB'E a.2⟩ := by
  classical
  let c : (Σ u v, Q u v) → ℝ := fun a ↦ if ha : a ∈ E then (μ - w) ⟨a, ha⟩ else 0
  have hc : arcWeightVec E c = μ - w := by
    ext a
    rw [arcWeightVec_apply]
    dsimp only [c]
    exact dite_eq_left a.2
  have hsum_eq : ∀ {A : Finset (Σ u v, Q u v)} (hAE : A ⊆ E),
      ∑ a : A, (μ - w) ⟨a.1, hAE a.2⟩ = ∑ a ∈ A, c a := fun {A} hAE ↦ by
    rw [← Finset.sum_coe_sort A c]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [c]
    rw [dite_eq_left (hAE a.2)]
  let instV : Fintype V := Fintype.ofFinite V
  have hnorm : ∀ z ∈ arborescenceIndicatorSet E r, ‖z‖ ^ 2 = (Fintype.card V : ℝ) - 1 :=
    fun z hz ↦ @norm_sq_eq_card_sub_one_of_mem_arborescenceIndicatorSet V Q instV E r z hz
  rw [isMinOn_norm_sq_sub_add_iff_inner hnorm
    (arborescenceVec_mem_arborescenceIndicatorSet hBE hB) w μ]
  have heq_iff :
      IsMinOn (fun z ↦ ⟪z, μ - w⟫_ℝ) (arborescenceIndicatorSet E r) (arborescenceVec E B) ↔
        ∀ B' ⊆ E, TauCeti.IsRootedArborescence r B' → ∑ a ∈ B, c a ≤ ∑ a ∈ B', c a := by
    rw [← hc]
    exact isMinOn_inner_arcWeightVec_iff hBE c
  rw [heq_iff]
  refine forall₂_congr fun B' hB'E ↦ forall_congr' fun _ ↦ ?_
  rw [hsum_eq hBE, hsum_eq hB'E]

end PropositionTwoOne

/-! ### Centralized ADMM Iterates, Stopping Residual, and Fixed-Point Feasibility -/

section IteratesAndResidual

/-- State of the centralized ADMM algorithm at a given iteration, carrying continuous primal
variable `x`, relaxed variable `w`, discrete variable `z`, and scaled dual multiplier `μ`. -/
@[ext] structure CentralAdmmState (P E : Type*) where
  /-- Continuous decision variable `x`. -/
  x : EuclideanSpace ℝ P
  /-- Continuous surrogate variable `w` relaxing `z`. -/
  w : EuclideanSpace ℝ E
  /-- Discrete tree/arborescence variable `z`. -/
  z : EuclideanSpace ℝ E
  /-- Scaled Lagrange multiplier `μ` for `w = z`. -/
  μ : EuclideanSpace ℝ E

/-- One centralized ADMM step `s ↦ s'` satisfying `(AA1)` (primal minimization on
`relaxedSigma 𝒳 g`), `(AA2)` (discrete projection minimization on `𝒵`), and `(AA3)` (dual
update `s'.μ = s.μ + s'.z - s'.w`). -/
def IsCentralAdmmStep {P E Q : Type*} [Fintype E]
    (f : EuclideanSpace ℝ P × EuclideanSpace ℝ E → ℝ)
    (g : EuclideanSpace ℝ P × EuclideanSpace ℝ E → Q → ℝ)
    (𝒳 : Set (EuclideanSpace ℝ P)) (𝒵 : Set (EuclideanSpace ℝ E))
    (ρ : ℝ) (s s' : CentralAdmmState P E) : Prop :=
  (s'.x, s'.w) ∈ relaxedSigma 𝒳 g ∧
    IsMinOn (fun p ↦ f p + (ρ / 2) * ‖s.z - p.2 + s.μ‖ ^ 2)
      (relaxedSigma 𝒳 g) (s'.x, s'.w) ∧
    s'.z ∈ 𝒵 ∧
    IsMinOn (fun z ↦ ‖z - s'.w + s.μ‖ ^ 2) 𝒵 s'.z ∧
    s'.μ = s.μ + s'.z - s'.w

/-- Definitional unfolding of `IsCentralAdmmStep`. -/
theorem isCentralAdmmStep_def {P E Q : Type*} [Fintype E]
    (f : EuclideanSpace ℝ P × EuclideanSpace ℝ E → ℝ)
    (g : EuclideanSpace ℝ P × EuclideanSpace ℝ E → Q → ℝ)
    (𝒳 : Set (EuclideanSpace ℝ P)) (𝒵 : Set (EuclideanSpace ℝ E))
    (ρ : ℝ) (s s' : CentralAdmmState P E) :
    IsCentralAdmmStep f g 𝒳 𝒵 ρ s s' =
      ((s'.x, s'.w) ∈ relaxedSigma 𝒳 g ∧
        IsMinOn (fun p ↦ f p + (ρ / 2) * ‖s.z - p.2 + s.μ‖ ^ 2)
          (relaxedSigma 𝒳 g) (s'.x, s'.w) ∧
        s'.z ∈ 𝒵 ∧
        IsMinOn (fun z ↦ ‖z - s'.w + s.μ‖ ^ 2) 𝒵 s'.z ∧
        s'.μ = s.μ + s'.z - s'.w) :=
  rfl

/-- Characterization of `IsCentralAdmmStep`. -/
@[simp, grind =] theorem isCentralAdmmStep_iff {P E Q : Type*} [Fintype E]
    (f : EuclideanSpace ℝ P × EuclideanSpace ℝ E → ℝ)
    (g : EuclideanSpace ℝ P × EuclideanSpace ℝ E → Q → ℝ)
    (𝒳 : Set (EuclideanSpace ℝ P)) (𝒵 : Set (EuclideanSpace ℝ E))
    (ρ : ℝ) (s s' : CentralAdmmState P E) :
    IsCentralAdmmStep f g 𝒳 𝒵 ρ s s' ↔
      (s'.x, s'.w) ∈ relaxedSigma 𝒳 g ∧
        IsMinOn (fun p ↦ f p + (ρ / 2) * ‖s.z - p.2 + s.μ‖ ^ 2)
          (relaxedSigma 𝒳 g) (s'.x, s'.w) ∧
        s'.z ∈ 𝒵 ∧
        IsMinOn (fun z ↦ ‖z - s'.w + s.μ‖ ^ 2) 𝒵 s'.z ∧
        s'.μ = s.μ + s'.z - s'.w :=
  Iff.rfl

/-- Centralized ADMM stopping residual `‖μ₁ - μ₀‖ + √(‖x₁ - x₀‖^2 + ‖w₁ - w₀‖^2)`. -/
noncomputable def centralResidual {P E : Type*} [Fintype P] [Fintype E]
    (s₀ s₁ : CentralAdmmState P E) : ℝ :=
  ‖s₁.μ - s₀.μ‖ + Real.sqrt (‖s₁.x - s₀.x‖ ^ 2 + ‖s₁.w - s₀.w‖ ^ 2)

/-- Definitional unfolding of `centralResidual`. -/
theorem centralResidual_def {P E : Type*} [Fintype P] [Fintype E]
    (s₀ s₁ : CentralAdmmState P E) :
    centralResidual s₀ s₁ =
      ‖s₁.μ - s₀.μ‖ + Real.sqrt (‖s₁.x - s₀.x‖ ^ 2 + ‖s₁.w - s₀.w‖ ^ 2) :=
  rfl

/-- The centralized stopping residual `centralResidual s₀ s₁` is nonnegative. -/
theorem centralResidual_nonneg {P E : Type*} [Fintype P] [Fintype E]
    (s₀ s₁ : CentralAdmmState P E) : 0 ≤ centralResidual s₀ s₁ := by
  rw [centralResidual_def]
  exact add_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

/-- The centralized stopping residual vanishes if and only if `μ`, `x`, and `w` coincide between
`s₀` and `s₁`. -/
@[simp, grind =] theorem centralResidual_eq_zero_iff {P E : Type*} [Fintype P] [Fintype E]
    (s₀ s₁ : CentralAdmmState P E) :
    centralResidual s₀ s₁ = 0 ↔ s₁.μ = s₀.μ ∧ s₁.x = s₀.x ∧ s₁.w = s₀.w := by
  rw [centralResidual_def]
  constructor
  · intro h
    have hμ_nonneg : 0 ≤ ‖s₁.μ - s₀.μ‖ := norm_nonneg _
    have hpw_nonneg : 0 ≤ Real.sqrt (‖s₁.x - s₀.x‖ ^ 2 + ‖s₁.w - s₀.w‖ ^ 2) :=
      Real.sqrt_nonneg _
    have hμ0 : ‖s₁.μ - s₀.μ‖ = 0 := by linarith
    have hpw0 : Real.sqrt (‖s₁.x - s₀.x‖ ^ 2 + ‖s₁.w - s₀.w‖ ^ 2) = 0 := by linarith
    have hsum_nonneg : 0 ≤ ‖s₁.x - s₀.x‖ ^ 2 + ‖s₁.w - s₀.w‖ ^ 2 := by positivity
    have hsum0 : ‖s₁.x - s₀.x‖ ^ 2 + ‖s₁.w - s₀.w‖ ^ 2 = 0 :=
      (Real.sqrt_eq_zero hsum_nonneg).mp hpw0
    have hx0 : ‖s₁.x - s₀.x‖ ^ 2 = 0 := by
      linarith [sq_nonneg ‖s₁.x - s₀.x‖, sq_nonneg ‖s₁.w - s₀.w‖]
    have hw0 : ‖s₁.w - s₀.w‖ ^ 2 = 0 := by
      linarith [sq_nonneg ‖s₁.x - s₀.x‖, sq_nonneg ‖s₁.w - s₀.w‖]
    exact ⟨sub_eq_zero.mp (norm_eq_zero.mp hμ0),
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx0)),
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hw0))⟩
  · rintro ⟨hμ, hx, hw⟩
    simp [hμ, hx, hw]

/-- Zero-residual feasibility and stationarity: if `s₀ ↦ s₁` is a centralized ADMM step,
`𝒵 ⊆ unitCube E`, and `centralResidual s₀ s₁ = 0`, then `s₁.z = s₁.w`, `(s₁.x, s₁.z)` lies in
`minlpFeasibleSet 𝒳 𝒵 g`, and `(s₁.x, s₁.z)` minimizes `p ↦ f p + (ρ / 2) * ‖s₀.z - p.2 + s₁.μ‖ ^ 2`
over `minlpFeasibleSet 𝒳 𝒵 g`. -/
theorem isFeasible_of_isCentralAdmmStep_of_centralResidual_eq_zero {P E Q : Type*}
    [Fintype P] [Fintype E]
    {f : EuclideanSpace ℝ P × EuclideanSpace ℝ E → ℝ}
    {g : EuclideanSpace ℝ P × EuclideanSpace ℝ E → Q → ℝ}
    {𝒳 : Set (EuclideanSpace ℝ P)} {𝒵 : Set (EuclideanSpace ℝ E)} {ρ : ℝ}
    {s₀ s₁ : CentralAdmmState P E}
    (hstep : IsCentralAdmmStep f g 𝒳 𝒵 ρ s₀ s₁)
    (h𝒵 : 𝒵 ⊆ unitCube E)
    (hres : centralResidual s₀ s₁ = 0) :
    s₁.z = s₁.w ∧ (s₁.x, s₁.z) ∈ minlpFeasibleSet 𝒳 𝒵 g ∧
      IsMinOn (fun p ↦ f p + (ρ / 2) * ‖s₀.z - p.2 + s₁.μ‖ ^ 2)
        (minlpFeasibleSet 𝒳 𝒵 g) (s₁.x, s₁.z) := by
  obtain ⟨hμ, -, -⟩ := (centralResidual_eq_zero_iff s₀ s₁).mp hres
  obtain ⟨hsigma, hmin, hz𝒵, -, hdual⟩ := (isCentralAdmmStep_iff f g 𝒳 𝒵 ρ s₀ s₁).mp hstep
  have hzw : s₁.z = s₁.w := by
    have h0 : s₁.z - s₁.w = 0 := by
      calc s₁.z - s₁.w = (s₀.μ + s₁.z - s₁.w) - s₀.μ := by abel
        _ = s₁.μ - s₀.μ := by rw [← hdual]
        _ = 0 := sub_eq_zero.mpr hμ
    exact sub_eq_zero.mp h0
  have hmem_minlp : (s₁.x, s₁.z) ∈ minlpFeasibleSet 𝒳 𝒵 g := by
    rw [minlpFeasibleSet_eq_relaxedSigma_inter h𝒵]
    exact ⟨hzw ▸ hsigma, hz𝒵⟩
  have hmin_minlp : IsMinOn (fun p ↦ f p + (ρ / 2) * ‖s₀.z - p.2 + s₁.μ‖ ^ 2)
      (minlpFeasibleSet 𝒳 𝒵 g) (s₁.x, s₁.z) := by
    have hmin' : IsMinOn (fun p ↦ f p + (ρ / 2) * ‖s₀.z - p.2 + s₁.μ‖ ^ 2)
        (relaxedSigma 𝒳 g) (s₁.x, s₁.z) := by
      simpa only [hμ, hzw] using hmin
    exact fun _ hp ↦ hmin' (minlpFeasibleSet_subset_relaxedSigma h𝒵 hp)
  exact ⟨hzw, hmem_minlp, hmin_minlp⟩

end IteratesAndResidual

/-! ### Non-Vacuity Witnesses on `K_3` (`⊤ : SimpleGraph (Fin 3)`) -/

section Witness

private noncomputable def k3CostVec :
    EuclideanSpace ℝ (⊤ : SimpleGraph (Fin 3)).edgeFinset :=
  edgeWeightVec (⊤ : SimpleGraph (Fin 3))
    (fun e ↦ 2 * (SimpleGraph.triangleEdgeCost e : ℝ))

private noncomputable def k3Objective
    (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (⊤ : SimpleGraph (Fin 3)).edgeFinset) :
    ℝ :=
  (p.1 0 - 1) ^ 2 + ⟪k3CostVec, p.2⟫_ℝ

private def k3Constraint
    (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (⊤ : SimpleGraph (Fin 3)).edgeFinset)
    (_ : Fin 1) : ℝ :=
  2 * p.1 0 - ∑ e : (⊤ : SimpleGraph (Fin 3)).edgeFinset, p.2 e

private lemma convexOn_k3Objective (𝒳 : Set (EuclideanSpace ℝ (Fin 1))) (h𝒳 : Convex ℝ 𝒳) :
    ConvexOn ℝ (𝒳 ×ˢ unitCube (⊤ : SimpleGraph (Fin 3)).edgeFinset) k3Objective := by
  refine ⟨h𝒳.prod (convex_unitCube _), fun p _ q _ a b ha hb hab ↦ ?_⟩
  simp only [k3Objective, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_add_right, inner_smul_right]
  have h1 : a * p.1 0 + b * q.1 0 - 1 = a * (p.1 0 - 1) + b * (q.1 0 - 1) := by
    calc a * p.1 0 + b * q.1 0 - 1 = a * p.1 0 + b * q.1 0 - (a + b) := by rw [hab]
      _ = a * (p.1 0 - 1) + b * (q.1 0 - 1) := by ring
  rw [h1]
  have hsq : (a * (p.1 0 - 1) + b * (q.1 0 - 1)) ^ 2 ≤
      a * (p.1 0 - 1) ^ 2 + b * (q.1 0 - 1) ^ 2 := by
    have hdiff : a * b * ((p.1 0 - 1) - (q.1 0 - 1)) ^ 2 ≥ 0 := by positivity
    have ha_id : a = a ^ 2 + a * b := by nlinarith
    have hb_id : b = a * b + b ^ 2 := by nlinarith
    nlinarith
  linarith

private lemma convexOn_k3Constraint (𝒳 : Set (EuclideanSpace ℝ (Fin 1))) (h𝒳 : Convex ℝ 𝒳)
    (j : Fin 1) :
    ConvexOn ℝ (𝒳 ×ˢ unitCube (⊤ : SimpleGraph (Fin 3)).edgeFinset) (fun p ↦ k3Constraint p j) := by
  refine ⟨h𝒳.prod (convex_unitCube _), fun p _ q _ a b _ _ _ ↦ ?_⟩
  simp only [k3Constraint, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

private lemma k3_primal_sq_completion
    (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (⊤ : SimpleGraph (Fin 3)).edgeFinset)
    (z₁ : EuclideanSpace ℝ (⊤ : SimpleGraph (Fin 3)).edgeFinset) :
    k3Objective p + ((2 : ℝ) / 2) * ‖z₁ - p.2 + (1 / 2 : ℝ) • k3CostVec‖ ^ 2 =
      (p.1 0 - 1) ^ 2 + ‖z₁ - p.2‖ ^ 2 + ⟪k3CostVec, z₁⟫_ℝ +
        ‖(1 / 2 : ℝ) • k3CostVec‖ ^ 2 := by
  have heq : k3Objective p = (p.1 0 - 1) ^ 2 + ⟪k3CostVec, p.2⟫_ℝ := rfl
  rw [heq, norm_add_sq_real, inner_smul_right, inner_sub_left,
    real_inner_comm z₁ k3CostVec, real_inner_comm p.2 k3CostVec]
  ring

private lemma k3_optSpanningTree_mem_edge (e : Sym2 (Fin 3))
    (he : e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset) (hne : e ≠ s(0, 2)) :
    e ∈ SimpleGraph.optSpanningTreeFinThree := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he
    rw [SimpleGraph.mem_optSpanningTreeFinThree_iff]
    fin_cases u <;> fin_cases v <;> simp_all

private lemma k3_nonneg_of_cost_sub (T : Finset (Sym2 (Fin 3)))
    (e : (⊤ : SimpleGraph (Fin 3)).edgeFinset) :
    0 ≤ ((1 / 2 : ℝ) • k3CostVec - spanningTreeVec (⊤ : SimpleGraph (Fin 3)) T) e := by
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, k3CostVec, edgeWeightVec_apply,
    spanningTreeVec_apply]
  rcases e with ⟨e_val, he_mem⟩
  induction e_val using Sym2.inductionOn with
  | _ u v =>
    have hadj : u ≠ v := by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he_mem
      exact he_mem
    have hcost : 1 ≤ SimpleGraph.triangleEdgeCost s(u, v) := by
      fin_cases u <;> fin_cases v <;>
        first | exact absurd rfl hadj | norm_num [SimpleGraph.triangleEdgeCost_apply]
    have hreal : (1 : ℝ) ≤ (SimpleGraph.triangleEdgeCost s(u, v) : ℝ) := by exact_mod_cast hcost
    split_ifs <;> linarith

private lemma k3_opt_min_of_nonneg_weights
    (h : EuclideanSpace ℝ (⊤ : SimpleGraph (Fin 3)).edgeFinset)
    (hnonneg : ∀ e : (⊤ : SimpleGraph (Fin 3)).edgeFinset, 0 ≤ h e)
    (hs02 : (⊤ : SimpleGraph (Fin 3)).Adj 0 2)
    (hmin_s02 :
      ∑ e ∈ SimpleGraph.optSpanningTreeFinThree,
          (if he : e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset then h ⟨e, he⟩ else 0) ≤
        h ⟨s(0, 2), SimpleGraph.mem_edgeFinset.mpr hs02⟩) :
    IsMinOn (fun z ↦ ‖z - spanningTreeVec (⊤ : SimpleGraph (Fin 3))
        SimpleGraph.optSpanningTreeFinThree + (h + spanningTreeVec (⊤ : SimpleGraph (Fin 3))
          SimpleGraph.optSpanningTreeFinThree)‖ ^ 2)
      (spanningTreeIndicatorSet (⊤ : SimpleGraph (Fin 3)))
      (spanningTreeVec (⊤ : SimpleGraph (Fin 3)) SimpleGraph.optSpanningTreeFinThree) := by
  have hdiff : (h + spanningTreeVec (⊤ : SimpleGraph (Fin 3)) SimpleGraph.optSpanningTreeFinThree) -
      spanningTreeVec (⊤ : SimpleGraph (Fin 3)) SimpleGraph.optSpanningTreeFinThree = h := by
    abel
  rw [centralized_admm_z_update_iff_mst SimpleGraph.isSpanningTree_optSpanningTreeFinThree, hdiff]
  intro T' hT'
  by_cases hmem : s(0, 2) ∈ T'
  · have hsingle : (if he : s(0, 2) ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset then h ⟨s(0, 2), he⟩
        else 0) ≤
        ∑ e ∈ T', (if he : e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset then h ⟨e, he⟩ else 0) :=
      Finset.single_le_sum (f := fun e ↦
        if he : e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset then h ⟨e, he⟩ else 0)
        (fun e _ ↦ by
          by_cases he : e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset
          · rw [dite_eq_left he]; exact hnonneg ⟨e, he⟩
          · rw [dite_eq_right he]) hmem
    rw [dite_eq_left (SimpleGraph.mem_edgeFinset.mpr hs02)] at hsingle
    exact hmin_s02.trans hsingle
  · have hsub : T' ⊆ SimpleGraph.optSpanningTreeFinThree := fun e heT' ↦
      k3_optSpanningTree_mem_edge e (SimpleGraph.mem_edgeFinset.mpr (hT'.1 heT'))
        (fun heq ↦ hmem (heq ▸ heT'))
    have hcard : SimpleGraph.optSpanningTreeFinThree.card ≤ T'.card := by
      rw [hT'.card_eq]
      decide
    rw [Finset.eq_of_subset_of_card_le hsub hcard]

/-- **Concrete Moving ADMM Step Witness on `K_3`**: exhibits a non-degenerate centralized ADMM
step `(s₀ ↦ s₁)` on the complete graph `⊤ : SimpleGraph (Fin 3)` with penalty `ρ = 2 > 0`, convex
box `𝒳 = unitCube (Fin 1)`, convex quadratic-linear objective `k3Objective`, active linear
constraint `k3Constraint`, `s₀.z ≠ s₁.z`, `0 < centralResidual s₀ s₁`, and `(AA2)` landing at
`spanningTreeVec (⊤ : SimpleGraph (Fin 3)) SimpleGraph.optSpanningTreeFinThree`. -/
theorem isCentralAdmmStep_mst_fin_three_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 1) ×
          EuclideanSpace ℝ (⊤ : SimpleGraph (Fin 3)).edgeFinset → ℝ)
      (g : EuclideanSpace ℝ (Fin 1) ×
          EuclideanSpace ℝ (⊤ : SimpleGraph (Fin 3)).edgeFinset → Fin 1 → ℝ)
      (𝒳 : Set (EuclideanSpace ℝ (Fin 1))) (ρ : ℝ)
      (s₀ s₁ : CentralAdmmState (Fin 1) (⊤ : SimpleGraph (Fin 3)).edgeFinset),
      0 < ρ ∧ Convex ℝ 𝒳 ∧
      ConvexOn ℝ (𝒳 ×ˢ unitCube (⊤ : SimpleGraph (Fin 3)).edgeFinset) f ∧
      (∀ j, ConvexOn ℝ (𝒳 ×ˢ unitCube (⊤ : SimpleGraph (Fin 3)).edgeFinset) (fun p ↦ g p j)) ∧
      IsCentralAdmmStep f g 𝒳 (spanningTreeIndicatorSet (⊤ : SimpleGraph (Fin 3))) ρ s₀ s₁ ∧
      s₁.z = spanningTreeVec (⊤ : SimpleGraph (Fin 3)) SimpleGraph.optSpanningTreeFinThree ∧
      s₀.z ≠ s₁.z ∧ 0 < centralResidual s₀ s₁ := by
  let K3 := (⊤ : SimpleGraph (Fin 3))
  let 𝒳 := unitCube (Fin 1)
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let z₀ : EuclideanSpace ℝ K3.edgeFinset :=
    spanningTreeVec K3 SimpleGraph.suboptSpanningTreeFinThree
  let z₁ : EuclideanSpace ℝ K3.edgeFinset :=
    spanningTreeVec K3 SimpleGraph.optSpanningTreeFinThree
  let μ₀ : EuclideanSpace ℝ K3.edgeFinset := (1 / 2 : ℝ) • k3CostVec + (z₁ - z₀)
  let s₀ : CentralAdmmState (Fin 1) K3.edgeFinset := ⟨0, 0, z₀, μ₀⟩
  let s₁ : CentralAdmmState (Fin 1) K3.edgeFinset := ⟨x₁, z₁, z₁, μ₀⟩
  have hx₁_mem : x₁ ∈ 𝒳 := one_mem_unitCube (Fin 1)
  have hz₁_mem : z₁ ∈ spanningTreeIndicatorSet K3 :=
    ⟨SimpleGraph.optSpanningTreeFinThree, SimpleGraph.isSpanningTree_optSpanningTreeFinThree, rfl⟩
  have hs₁_sigma : (s₁.x, s₁.w) ∈ relaxedSigma 𝒳 k3Constraint := by
    refine ⟨hx₁_mem, mem_unitCube_of_mem_spanningTreeIndicatorSet hz₁_mem, fun _ ↦ ?_⟩
    have hsum := sum_spanningTreeVec_of_isSpanningTree
      SimpleGraph.isSpanningTree_optSpanningTreeFinThree
    have hx10 : x₁ 0 = 1 := rfl
    simp only [k3Constraint, s₁, hx10]
    change 2 * (1 : ℝ) - ∑ e : K3.edgeFinset, z₁ e ≤ 0
    rw [hsum]
    norm_num
  have hs₁_aa1 : IsMinOn (fun p ↦ k3Objective p + ((2 : ℝ) / 2) * ‖s₀.z - p.2 + s₀.μ‖ ^ 2)
      (relaxedSigma 𝒳 k3Constraint) (s₁.x, s₁.w) := by
    intro p _
    have hzμ : s₀.z - p.2 + s₀.μ = z₁ - p.2 + (1 / 2 : ℝ) • k3CostVec := by
      simp only [s₀, μ₀]; abel
    have hzμ₁ : s₀.z - s₁.w + s₀.μ = z₁ - z₁ + (1 / 2 : ℝ) • k3CostVec := by
      simp only [s₀, s₁, μ₀]; abel
    change k3Objective (s₁.x, s₁.w) + ((2 : ℝ) / 2) * ‖s₀.z - s₁.w + s₀.μ‖ ^ 2 ≤
      k3Objective p + ((2 : ℝ) / 2) * ‖s₀.z - p.2 + s₀.μ‖ ^ 2
    rw [hzμ, hzμ₁, k3_primal_sq_completion (s₁.x, s₁.w) z₁, k3_primal_sq_completion p z₁]
    have hx₁_eq : (s₁.x 0 - 1) ^ 2 = 0 := by simp [s₁, x₁]
    have hz₁_eq : ‖z₁ - z₁‖ ^ 2 = 0 := by simp
    have hs₁w : s₁.w = z₁ := rfl
    rw [hs₁w, hx₁_eq, hz₁_eq]
    linarith [sq_nonneg (p.1 0 - 1), sq_nonneg ‖z₁ - p.2‖]
  have hs₁_aa2 : IsMinOn (fun z ↦ ‖z - s₁.w + s₀.μ‖ ^ 2) (spanningTreeIndicatorSet K3) s₁.z := by
    let h : EuclideanSpace ℝ K3.edgeFinset := (1 / 2 : ℝ) • k3CostVec - z₀
    have hμ₀_eq : s₀.μ = h + z₁ := by simp only [s₀, μ₀, h]; abel
    have hnonneg : ∀ e : K3.edgeFinset, 0 ≤ h e :=
      fun e ↦ k3_nonneg_of_cost_sub SimpleGraph.suboptSpanningTreeFinThree e
    have hs02 : K3.Adj 0 2 := by decide
    have hmin_s02 :
        ∑ e ∈ SimpleGraph.optSpanningTreeFinThree,
            (if he : e ∈ K3.edgeFinset then h ⟨e, he⟩ else 0) ≤
          h ⟨s(0, 2), SimpleGraph.mem_edgeFinset.mpr hs02⟩ := by
      have hne : (s(0, 1) : Sym2 (Fin 3)) ≠ s(1, 2) := by decide
      rw [SimpleGraph.optSpanningTreeFinThree_def, Finset.sum_pair hne]
      have h01 : s(0, 1) ∈ K3.edgeFinset := SimpleGraph.mem_edgeFinset.mpr (by decide : K3.Adj 0 1)
      have h12 : s(1, 2) ∈ K3.edgeFinset := SimpleGraph.mem_edgeFinset.mpr (by decide : K3.Adj 1 2)
      rw [dite_eq_left h01, dite_eq_left h12]
      simp only [h, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, k3CostVec, edgeWeightVec_apply,
        z₀, spanningTreeVec_apply, SimpleGraph.mem_suboptSpanningTreeFinThree_iff]
      norm_num [SimpleGraph.triangleEdgeCost_apply]
    change IsMinOn (fun z ↦ ‖z - z₁ + s₀.μ‖ ^ 2) (spanningTreeIndicatorSet K3) z₁
    rw [hμ₀_eq]
    exact k3_opt_min_of_nonneg_weights h hnonneg hs02 hmin_s02
  have hs₁_aa3 : s₁.μ = s₀.μ + s₁.z - s₁.w := by
    simp only [s₀, s₁]; abel
  have hstep : IsCentralAdmmStep k3Objective k3Constraint 𝒳 (spanningTreeIndicatorSet K3) 2 s₀ s₁ :=
    ⟨hs₁_sigma, hs₁_aa1, hz₁_mem, hs₁_aa2, hs₁_aa3⟩
  have hzne : s₀.z ≠ s₁.z := by
    intro heq
    have htree_eq : SimpleGraph.suboptSpanningTreeFinThree = SimpleGraph.optSpanningTreeFinThree :=
      spanningTreeVec_injOn_isSpanningTree K3
        SimpleGraph.isSpanningTree_suboptSpanningTreeFinThree
        SimpleGraph.isSpanningTree_optSpanningTreeFinThree heq
    have hs12 : s(1, 2) ∈ SimpleGraph.optSpanningTreeFinThree := by simp
    rw [← htree_eq, SimpleGraph.mem_suboptSpanningTreeFinThree_iff] at hs12
    rcases hs12 with h' | h' <;> exact absurd h' (by decide)
  have hres_pos : 0 < centralResidual s₀ s₁ := by
    refine lt_of_le_of_ne (centralResidual_nonneg s₀ s₁) fun hzero ↦ ?_
    have hx_eq := ((centralResidual_eq_zero_iff s₀ s₁).mp hzero.symm).2.1
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hx_eq
    simp only [s₀, s₁, x₁, PiLp.zero_apply] at h0
    norm_num at h0
  exact ⟨k3Objective, k3Constraint, 𝒳, 2, s₀, s₁, by norm_num, convex_unitCube (Fin 1),
    convexOn_k3Objective 𝒳 (convex_unitCube (Fin 1)),
    convexOn_k3Constraint 𝒳 (convex_unitCube (Fin 1)), hstep, rfl, hzne, hres_pos⟩

/-- **Non-Trivial Fixed-Point Witness on `K_3`**: exhibits a stationary centralized ADMM step
`s ↦ s` on `⊤ : SimpleGraph (Fin 3)` with `ρ = 2 > 0`, nonzero dual multiplier `s.μ ≠ 0`, and
`centralResidual s s = 0`, satisfying every hypothesis of
`isFeasible_of_isCentralAdmmStep_of_centralResidual_eq_zero`. -/
theorem isCentralAdmmStep_fixed_point_mst_fin_three_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 1) ×
          EuclideanSpace ℝ (⊤ : SimpleGraph (Fin 3)).edgeFinset → ℝ)
      (g : EuclideanSpace ℝ (Fin 1) ×
          EuclideanSpace ℝ (⊤ : SimpleGraph (Fin 3)).edgeFinset → Fin 1 → ℝ)
      (𝒳 : Set (EuclideanSpace ℝ (Fin 1))) (ρ : ℝ)
      (s : CentralAdmmState (Fin 1) (⊤ : SimpleGraph (Fin 3)).edgeFinset),
      0 < ρ ∧ s.μ ≠ 0 ∧
      IsCentralAdmmStep f g 𝒳 (spanningTreeIndicatorSet (⊤ : SimpleGraph (Fin 3))) ρ s s ∧
      centralResidual s s = 0 ∧
      (s.x, s.z) ∈ minlpFeasibleSet 𝒳 (spanningTreeIndicatorSet (⊤ : SimpleGraph (Fin 3))) g := by
  let K3 := (⊤ : SimpleGraph (Fin 3))
  let 𝒳 := unitCube (Fin 1)
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let z₁ : EuclideanSpace ℝ K3.edgeFinset :=
    spanningTreeVec K3 SimpleGraph.optSpanningTreeFinThree
  let μ : EuclideanSpace ℝ K3.edgeFinset := (1 / 2 : ℝ) • k3CostVec
  let s : CentralAdmmState (Fin 1) K3.edgeFinset := ⟨x₁, z₁, z₁, μ⟩
  have hx₁_mem : x₁ ∈ 𝒳 := one_mem_unitCube (Fin 1)
  have hz₁_mem : z₁ ∈ spanningTreeIndicatorSet K3 :=
    ⟨SimpleGraph.optSpanningTreeFinThree, SimpleGraph.isSpanningTree_optSpanningTreeFinThree, rfl⟩
  have hs_sigma : (s.x, s.w) ∈ relaxedSigma 𝒳 k3Constraint := by
    refine ⟨hx₁_mem, mem_unitCube_of_mem_spanningTreeIndicatorSet hz₁_mem, fun _ ↦ ?_⟩
    have hsum := sum_spanningTreeVec_of_isSpanningTree
      SimpleGraph.isSpanningTree_optSpanningTreeFinThree
    have hx10 : x₁ 0 = 1 := rfl
    simp only [k3Constraint, s, hx10]
    change 2 * (1 : ℝ) - ∑ e : K3.edgeFinset, z₁ e ≤ 0
    rw [hsum]
    norm_num
  have hs_aa1 : IsMinOn (fun p ↦ k3Objective p + ((2 : ℝ) / 2) * ‖s.z - p.2 + s.μ‖ ^ 2)
      (relaxedSigma 𝒳 k3Constraint) (s.x, s.w) := by
    intro p _
    change k3Objective (s.x, s.w) + ((2 : ℝ) / 2) * ‖z₁ - z₁ + (1 / 2 : ℝ) • k3CostVec‖ ^ 2 ≤
      k3Objective p + ((2 : ℝ) / 2) * ‖z₁ - p.2 + (1 / 2 : ℝ) • k3CostVec‖ ^ 2
    rw [k3_primal_sq_completion (s.x, s.w) z₁, k3_primal_sq_completion p z₁]
    have hx_eq : (s.x 0 - 1) ^ 2 = 0 := by simp [s, x₁]
    have hz_eq : ‖z₁ - s.w‖ ^ 2 = 0 := by simp [s]
    rw [hx_eq, hz_eq]
    linarith [sq_nonneg (p.1 0 - 1), sq_nonneg ‖z₁ - p.2‖]
  have hs_aa2 : IsMinOn (fun z ↦ ‖z - s.w + s.μ‖ ^ 2) (spanningTreeIndicatorSet K3) s.z := by
    let h : EuclideanSpace ℝ K3.edgeFinset := (1 / 2 : ℝ) • k3CostVec - z₁
    have hμ_eq : s.μ = h + z₁ := by simp only [s, μ, h]; abel
    have hnonneg : ∀ e : K3.edgeFinset, 0 ≤ h e :=
      fun e ↦ k3_nonneg_of_cost_sub SimpleGraph.optSpanningTreeFinThree e
    have hs02 : K3.Adj 0 2 := by decide
    have hmin_s02 :
        ∑ e ∈ SimpleGraph.optSpanningTreeFinThree,
            (if he : e ∈ K3.edgeFinset then h ⟨e, he⟩ else 0) ≤
          h ⟨s(0, 2), SimpleGraph.mem_edgeFinset.mpr hs02⟩ := by
      have hne : (s(0, 1) : Sym2 (Fin 3)) ≠ s(1, 2) := by decide
      rw [SimpleGraph.optSpanningTreeFinThree_def, Finset.sum_pair hne]
      have h01 : s(0, 1) ∈ K3.edgeFinset := SimpleGraph.mem_edgeFinset.mpr (by decide : K3.Adj 0 1)
      have h12 : s(1, 2) ∈ K3.edgeFinset := SimpleGraph.mem_edgeFinset.mpr (by decide : K3.Adj 1 2)
      rw [dite_eq_left h01, dite_eq_left h12]
      simp only [h, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, k3CostVec, edgeWeightVec_apply,
        z₁, spanningTreeVec_apply, SimpleGraph.mem_optSpanningTreeFinThree_iff]
      norm_num [SimpleGraph.triangleEdgeCost_apply]
    change IsMinOn (fun z ↦ ‖z - z₁ + s.μ‖ ^ 2) (spanningTreeIndicatorSet K3) z₁
    rw [hμ_eq]
    exact k3_opt_min_of_nonneg_weights h hnonneg hs02 hmin_s02
  have hs_aa3 : s.μ = s.μ + s.z - s.w := by
    simp only [s]; abel
  have hstep : IsCentralAdmmStep k3Objective k3Constraint 𝒳 (spanningTreeIndicatorSet K3) 2 s s :=
    ⟨hs_sigma, hs_aa1, hz₁_mem, hs_aa2, hs_aa3⟩
  have hμ_ne : s.μ ≠ 0 := by
    intro h0
    have hs01 : K3.Adj 0 1 := by decide
    have hval := congrArg (fun v : EuclideanSpace ℝ K3.edgeFinset ↦
      v ⟨s(0, 1), SimpleGraph.mem_edgeFinset.mpr hs01⟩) h0
    simp only [s, μ, PiLp.smul_apply, smul_eq_mul, k3CostVec, edgeWeightVec_apply,
      PiLp.zero_apply] at hval
    norm_num [SimpleGraph.triangleEdgeCost_apply] at hval
  have hres : centralResidual s s = 0 := (centralResidual_eq_zero_iff s s).mpr ⟨rfl, rfl, rfl⟩
  have hfeas := (isFeasible_of_isCentralAdmmStep_of_centralResidual_eq_zero hstep
    (fun _ hz ↦ mem_unitCube_of_mem_spanningTreeIndicatorSet hz) hres).2.1
  exact ⟨k3Objective, k3Constraint, 𝒳, 2, s, by norm_num, hμ_ne, hstep, hres, hfeas⟩

end Witness

end Papers.arxiv_2508_11078

end
