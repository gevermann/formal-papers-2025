module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyriakos Lotidis, Panayotis Mertikopoulos,
   Nicholas Bambos, Jose Blanchet, "Robust equilibria in continuous games: From strategic to
   dynamic robustness", arXiv:2512.08138 (v1), https://arxiv.org/abs/2512.08138. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Continuous Games, Equilibrium Hierarchy, and Uniform-Distance Instability

Formalization under standard Lean axioms of continuous $N$-player games, ensemble and tangential
payoff gradient fields, global and local Nash equilibria, Stampacchia variational inequalities,
canonical bridges to `GameTheory` and `Optimization` carriers, and equilibrium instability under
uniform payoff perturbations from Sections 2.1 and 3.1 of Kyriakos Lotidis, Panayotis
Mertikopoulos, Nicholas Bambos, and Jose Blanchet, *Robust equilibria in continuous games: From
strategic to dynamic robustness* (`arXiv:2512.08138v1`).

## Main declarations

- **Product profiles & tangential gradients**: `feasibleSet`, `updateProfile`,
  `gradient_updateProfile_eq`, `payFieldTangent`.
- **Continuous games & equilibria** (§2.1): `ContinuousGame`, `ContinuousGame.feasibleSet`,
  `ContinuousGame.payFieldCoord`, `ContinuousGame.payField`, `ContinuousGame.payFieldTangent`,
  `ContinuousGame.IsNashEquilibrium`, `ContinuousGame.IsStampacchiaVI`,
  `ContinuousGame.IsLocalNashEquilibrium`, `ContinuousGame.IsIndividuallyConcave`,
  `ContinuousGame.isNashEquilibrium_iff_isStampacchiaVI_of_concave`,
  `ContinuousGame.exists_isStampacchiaVI`,
  `ContinuousGame.exists_isNashEquilibrium_of_isIndividuallyConcave`.
- **Canonical `PaperLib` bridges**: `feasibleSet_eq_productSet`,
  `ContinuousGame.isNashEquilibrium_iff_isNashEquilibriumOn`,
  `ContinuousGame.isStampacchiaVI_iff_isVariationalInequalitySol`,
  `ContinuousGame.isStampacchiaVI_iff_mem_normalCone`.
- **Uniform payoff distance & instability** (§3.1): `ContinuousGame.uniformGameDist`,
  `collapseGameOne`, `collapseGameTwo`, `exists_uniformGameDist_lt_not_isLocalNashEquilibrium`.
-/

public section

namespace Papers.arxiv_2512_08138

open Filter Metric Set
open scoped BigOperators InnerProductSpace Topology

/-! ### Section 1: Product Strategy Profiles and Unilateral Deviations -/

section ProductProfiles

/-- Product feasible strategy set `{x : PiLp 2 E | ∀ i, x i ∈ X i}` inside `PiLp 2 E`. -/
def feasibleSet {ι : Type*} {E : ι → Type*} (X : ∀ i, Set (E i)) : Set (PiLp 2 E) :=
  {x | ∀ i, x i ∈ X i}
/-- Definitional unfolding of `feasibleSet`. -/
theorem feasibleSet_def {ι : Type*} {E : ι → Type*} (X : ∀ i, Set (E i)) :
    feasibleSet X = {x | ∀ i, x i ∈ X i} := by rfl
@[simp, grind =] theorem mem_feasibleSet_iff {ι : Type*} {E : ι → Type*} {X : ∀ i, Set (E i)}
    {x : PiLp 2 E} : x ∈ feasibleSet X ↔ ∀ i, x i ∈ X i := by rfl
/-- Equality between `feasibleSet` and `Optimization.productSet`. -/
theorem feasibleSet_eq_productSet {ι : Type*} {E : ι → Type*} (X : ∀ i, Set (E i)) :
    feasibleSet X = Optimization.productSet X := by ext x; simp
/-- Nonemptiness of `feasibleSet X` when every player's strategy set `X i` is nonempty. -/
theorem nonempty_feasibleSet {ι : Type*} {E : ι → Type*} {X : ∀ i, Set (E i)}
    (hX : ∀ i, (X i).Nonempty) : (feasibleSet X).Nonempty := by
  rw [feasibleSet_eq_productSet, Optimization.nonempty_productSet_iff]; exact hX
/-- Convexity of `feasibleSet X` when every factor `X i` is convex. -/
theorem convex_feasibleSet {ι : Type*} {E : ι → Type*} [∀ i, AddCommGroup (E i)]
    [∀ i, Module ℝ (E i)] {X : ∀ i, Set (E i)} (hX : ∀ i, Convex ℝ (X i)) :
    Convex ℝ (feasibleSet X) := by
  rw [feasibleSet_eq_productSet]; exact Optimization.convex_productSet hX
/-- Compactness of `feasibleSet X` for a finite player set when every factor `X i` is compact. -/
theorem isCompact_feasibleSet {ι : Type*} [Finite ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] {X : ∀ i, Set (E i)}
    (hX : ∀ i, IsCompact (X i)) : IsCompact (feasibleSet X) := by
  have := Fintype.ofFinite ι
  let e : PiLp 2 E ≃L[ℝ] (∀ i, E i) := PiLp.continuousLinearEquiv 2 ℝ E
  rw [show feasibleSet X = e.toHomeomorph ⁻¹' Set.pi Set.univ X from Set.ext fun x ↦ by simp [e]]
  exact e.toHomeomorph.isClosedEmbedding.isCompact_preimage (isCompact_univ_pi hX)
/-- Closedness of `feasibleSet X` when every factor `X i` is closed. -/
theorem isClosed_feasibleSet {ι : Type*} {E : ι → Type*} [∀ i, TopologicalSpace (E i)]
    {X : ∀ i, Set (E i)} (hX : ∀ i, IsClosed (X i)) : IsClosed (feasibleSet X) := by
  rw [feasibleSet_eq_productSet]; exact Optimization.isClosed_productSet hX

/-- Unilateral action profile `(z; x_{-i})` in `PiLp 2 E` replacing coordinate `i` of `x` by `z`. -/
def updateProfile {ι : Type*} [DecidableEq ι] {E : ι → Type*} (x : PiLp 2 E) (i : ι) (z : E i) :
    PiLp 2 E := WithLp.toLp 2 (Function.update x.ofLp i z)
/-- Definitional unfolding of `updateProfile`. -/
theorem updateProfile_def {ι : Type*} [DecidableEq ι] {E : ι → Type*} (x : PiLp 2 E) (i : ι)
    (z : E i) : updateProfile x i z = WithLp.toLp 2 (Function.update x.ofLp i z) := by rfl
@[simp, grind =] theorem updateProfile_apply_self {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    (x : PiLp 2 E) (i : ι) (z : E i) : updateProfile x i z i = z :=
  Function.update_self i z x.ofLp
@[simp, grind =] theorem updateProfile_apply_ne {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    (x : PiLp 2 E) {i j : ι} (hji : j ≠ i) (z : E i) : updateProfile x i z j = x j :=
  Function.update_of_ne hji z x.ofLp
@[simp, grind =] theorem updateProfile_self {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    (x : PiLp 2 E) (i : ι) : updateProfile x i (x i) = x :=
  PiLp.ext fun j ↦ by by_cases hji : j = i <;> [subst hji; skip] <;> simp [*]
@[simp] theorem updateProfile_updateProfile_self {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    (x : PiLp 2 E) (i : ι) (z w : E i) : updateProfile (updateProfile x i z) i w =
    updateProfile x i w :=
  PiLp.ext fun j ↦ by by_cases hji : j = i <;> [subst hji; skip] <;> simp [*]
/-- Replacing coordinate `i` of `x ∈ feasibleSet X` by `z ∈ X i` preserves joint feasibility. -/
theorem updateProfile_mem_feasibleSet {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    {X : ∀ i, Set (E i)} {x : PiLp 2 E} (hx : x ∈ feasibleSet X) {i : ι} {z : E i} (hz : z ∈ X i) :
    updateProfile x i z ∈ feasibleSet X := by
  rw [mem_feasibleSet_iff] at hx ⊢; intro j
  by_cases hji : j = i; · subst hji; simpa using hz
  · simpa [hji] using hx j
/-- Additive decomposition `updateProfile x i z = x + PiLp.single 2 i (z - x i)`. -/
theorem updateProfile_eq_add {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] (x : PiLp 2 E) (i : ι) (z : E i) :
    updateProfile x i z = x + PiLp.single 2 i (z - x i) := by
  ext j; rw [PiLp.add_apply, PiLp.ofLp_single]
  by_cases hji : j = i <;> [subst hji; skip] <;> simp [*]
/-- Subtraction identity `updateProfile x i z - x = PiLp.single 2 i (z - x i)`. -/
theorem updateProfile_sub_eq_single {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] (x : PiLp 2 E) (i : ι) (z : E i) :
    updateProfile x i z - x = PiLp.single 2 i (z - x i) := by
  rw [updateProfile_eq_add, add_sub_cancel_left]
/-- Euclidean norm of a unilateral deviation `(z; x_{-i}) - x` in `PiLp 2 E`. -/
theorem sub_updateProfile_norm {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] (x : PiLp 2 E) (i : ι) (z : E i) :
    ‖updateProfile x i z - x‖ = ‖z - x i‖ := by rw [updateProfile_sub_eq_single, PiLp.norm_single]
/-- Inner product with a single-coordinate embedding `PiLp.single 2 i z` in `PiLp 2 E`. -/
@[simp] theorem inner_piLp_single {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] (y : PiLp 2 E) (i : ι)
    (z : E i) : ⟪y, PiLp.single 2 i z⟫_ℝ = ⟪y i, z⟫_ℝ := by
  rw [PiLp.inner_apply]; change ∑ j : ι, ⟪y j, (PiLp.single 2 i z) j⟫_ℝ = ⟪y i, z⟫_ℝ
  rw [PiLp.ofLp_single, Finset.sum_eq_single i]
  · simp
  · intro b _ hbi; simp [Pi.single_eq_of_ne hbi]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Gradient of the unilateral slice `z ↦ f (updateProfile x i z)` at `x i`. -/
theorem gradient_updateProfile_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] {f : PiLp 2 E → ℝ} {x : PiLp 2 E}
    (hf : DifferentiableAt ℝ f x) (i : ι) :
    gradient (fun z ↦ f (updateProfile x i z)) (x i) = gradient f x i := by
  have : CompleteSpace (E i) := FiniteDimensional.completeSpace ℝ (E i)
  have : CompleteSpace (PiLp 2 E) := FiniteDimensional.completeSpace ℝ (PiLp 2 E)
  let L₀ : E i →ₗ[ℝ] PiLp 2 E :=
    { toFun := PiLp.single 2 i
      map_add' := fun a b ↦ by ext j; by_cases h : j = i <;> simp [h, Pi.single_add]
      map_smul' := fun c a ↦ by ext j; by_cases h : j = i <;> simp [h, Pi.single_smul] }
  let L : E i →L[ℝ] PiLp 2 E := L₀.mkContinuous 1 fun a ↦ by simp [L₀]
  have hline : HasFDerivAt (fun z ↦ updateProfile x i z) L (x i) := by
    rw [show (fun z ↦ updateProfile x i z) = fun z ↦ x + L (z - x i) from
      funext fun z ↦ updateProfile_eq_add x i z]
    simpa using (L.hasFDerivAt.comp (x i) ((hasFDerivAt_id (x i)).sub_const (x i))).const_add x
  have hf' : HasFDerivAt f (fderiv ℝ f x) (updateProfile x i (x i)) := by
    rw [updateProfile_self]; exact hf.hasFDerivAt
  have hgrad : HasGradientAt (fun z ↦ f (updateProfile x i z)) (gradient f x i) (x i) := by
    rw [hasGradientAt_iff_hasFDerivAt]; refine (hf'.comp (x i) hline).congr_fderiv ?_; ext v
    have hfd : fderiv ℝ f x = (InnerProductSpace.toDual ℝ (PiLp 2 E)) (gradient f x) :=
      ((InnerProductSpace.toDual ℝ (PiLp 2 E)).apply_symm_apply (fderiv ℝ f x)).symm
    simp only [ContinuousLinearMap.comp_apply, L, L₀, LinearMap.mkContinuous_apply,
      InnerProductSpace.toDual_apply_apply, hfd]
    change ⟪gradient f x, PiLp.single 2 i v⟫_ℝ = ⟪gradient f x i, v⟫_ℝ
    exact inner_piLp_single (gradient f x) i v
  exact hgrad.gradient

/-- Tangent-projected individual payoff gradient field on `PiLp 2 E`. -/
noncomputable def payFieldTangent {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] (X : ∀ i, Set (E i)) (u : ι → PiLp 2 E → ℝ)
    (x : PiLp 2 E) : PiLp 2 E :=
  WithLp.toLp 2 fun i ↦
    (vectorSpan ℝ (X i)).starProjection (gradient (fun z ↦ u i (updateProfile x i z)) (x i))
/-- Definitional unfolding of `payFieldTangent`. -/
theorem payFieldTangent_def {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] (X : ∀ i, Set (E i)) (u : ι → PiLp 2 E → ℝ) (x : PiLp 2 E) :
    payFieldTangent X u x = WithLp.toLp 2 fun i ↦ (vectorSpan ℝ (X i)).starProjection
      (gradient (fun z ↦ u i (updateProfile x i z)) (x i)) := by rfl
@[simp, grind =] theorem payFieldTangent_apply {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] (X : ∀ i, Set (E i)) (u : ι → PiLp 2 E → ℝ) (x : PiLp 2 E)
    (i : ι) : payFieldTangent X u x i = (vectorSpan ℝ (X i)).starProjection
      (gradient (fun z ↦ u i (updateProfile x i z)) (x i)) := by rfl

/-- Gradient of a scaled affine inner-product functional `z ↦ c * ⟪y, z - x₀⟫_ℝ`. -/
theorem hasGradientAt_linear_inner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (y x₀ x : F) (c : ℝ) :
    HasGradientAt (fun z : F ↦ c * ⟪y, z - x₀⟫_ℝ) (c • y) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert ((innerSL ℝ y).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀)).const_mul c
  · rfl
  · exact ContinuousLinearMap.ext fun w ↦ by simp [InnerProductSpace.toDual_apply_apply]
/-- Smoothness (`C^1`) of the `i`-th coordinate projection `PiLp 2 E → E i`. -/
theorem contDiff_coord_proj {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] (i : ι) :
    ContDiff ℝ 1 (fun x : PiLp 2 E ↦ x i) :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := E) i).comp
    (PiLp.continuousLinearEquiv 2 ℝ E).toContinuousLinearMap).contDiff
/-- Smoothness (`C^1`) of a scaled affine inner-product functional `z ↦ c * ⟪y, z - x₀⟫_ℝ`. -/
theorem contDiff_linear_inner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (y x₀ : F) (c : ℝ) : ContDiff ℝ 1 (fun z : F ↦ c * ⟪y, z - x₀⟫_ℝ) :=
  contDiff_const.mul ((innerSL ℝ y).contDiff.comp (contDiff_id.sub contDiff_const))

end ProductProfiles

/-! ### Section 2: Continuous Games, Payoff Gradient Fields, and Equilibrium Hierarchy -/

section ContinuousGameFramework

/-- A continuous `N`-player game with nonempty compact convex strategy sets `X i ⊆ E i` and `C^1`
payoff functions `u i : PiLp 2 E → ℝ`. -/
@[ext]
structure ContinuousGame (N : ℕ) (E : Fin N → Type*) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)] where
  /-- Individual feasible action set of each player. -/
  X : ∀ i : Fin N, Set (E i)
  /-- Nonemptiness of each player's action set. -/
  nonempty_X : ∀ i, (X i).Nonempty
  /-- Compactness of each player's action set. -/
  isCompact_X : ∀ i, IsCompact (X i)
  /-- Convexity of each player's action set. -/
  convex_X : ∀ i, Convex ℝ (X i)
  /-- Payoff function of each player on joint action profiles. -/
  u : Fin N → PiLp 2 E → ℝ
  /-- Continuous differentiability (`C^1`) of each player's payoff function. -/
  contDiff_u : ∀ i, ContDiff ℝ 1 (u i)

variable {N : ℕ} {E : Fin N → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]

/-- Joint feasible action set `feasibleSet G.X` of a continuous game `G` inside `PiLp 2 E`. -/
def ContinuousGame.feasibleSet (G : ContinuousGame N E) : Set (PiLp 2 E) :=
  Papers.arxiv_2512_08138.feasibleSet G.X
/-- Definitional unfolding of `ContinuousGame.feasibleSet`. -/
theorem ContinuousGame.feasibleSet_def (G : ContinuousGame N E) :
    G.feasibleSet = {x | ∀ i, x i ∈ G.X i} := by rfl
/-- Equality between `G.feasibleSet` and standalone `feasibleSet G.X`. -/
theorem ContinuousGame.feasibleSet_eq (G : ContinuousGame N E) :
    G.feasibleSet = Papers.arxiv_2512_08138.feasibleSet G.X := by rfl
/-- Equality between `G.feasibleSet` and `Optimization.productSet G.X`. -/
theorem ContinuousGame.feasibleSet_eq_productSet (G : ContinuousGame N E) :
    G.feasibleSet = Optimization.productSet G.X := by
  rw [ContinuousGame.feasibleSet_eq]; exact Papers.arxiv_2512_08138.feasibleSet_eq_productSet G.X
@[simp, grind =] theorem ContinuousGame.mem_feasibleSet_iff {G : ContinuousGame N E}
    {x : PiLp 2 E} : x ∈ G.feasibleSet ↔ ∀ i, x i ∈ G.X i := by rfl
/-- Replacing player `i`'s action by `z ∈ G.X i` preserves membership in `G.feasibleSet`. -/
theorem ContinuousGame.updateProfile_mem_feasibleSet {G : ContinuousGame N E} {x : PiLp 2 E}
    (hx : x ∈ G.feasibleSet) {i : Fin N} {z : E i} (hz : z ∈ G.X i) :
    updateProfile x i z ∈ G.feasibleSet := by
  rw [ContinuousGame.feasibleSet_eq] at hx ⊢
  exact Papers.arxiv_2512_08138.updateProfile_mem_feasibleSet hx hz
/-- Nonemptiness of `G.feasibleSet`. -/
theorem ContinuousGame.nonempty_feasibleSet (G : ContinuousGame N E) : G.feasibleSet.Nonempty := by
  rw [ContinuousGame.feasibleSet_eq]
  exact Papers.arxiv_2512_08138.nonempty_feasibleSet G.nonempty_X
/-- Compactness of `G.feasibleSet`. -/
theorem ContinuousGame.isCompact_feasibleSet (G : ContinuousGame N E) :
    IsCompact G.feasibleSet := by
  rw [ContinuousGame.feasibleSet_eq]
  exact Papers.arxiv_2512_08138.isCompact_feasibleSet G.isCompact_X
/-- Closedness of `G.feasibleSet`. -/
theorem ContinuousGame.isClosed_feasibleSet (G : ContinuousGame N E) : IsClosed G.feasibleSet :=
  G.isCompact_feasibleSet.isClosed
/-- Convexity of `G.feasibleSet`. -/
theorem ContinuousGame.convex_feasibleSet (G : ContinuousGame N E) : Convex ℝ G.feasibleSet := by
  rw [ContinuousGame.feasibleSet_eq]; exact Papers.arxiv_2512_08138.convex_feasibleSet G.convex_X

/-- Individual payoff gradient `∇_{x_i} u_i(x_i; x_{-i})` of player `i` at joint profile `x`. -/
noncomputable def ContinuousGame.payFieldCoord (G : ContinuousGame N E) (i : Fin N)
    (x : PiLp 2 E) : E i := gradient (fun z ↦ G.u i (updateProfile x i z)) (x i)
/-- Definitional unfolding of `ContinuousGame.payFieldCoord`. -/
theorem ContinuousGame.payFieldCoord_def (G : ContinuousGame N E) (i : Fin N) (x : PiLp 2 E) :
    G.payFieldCoord i x = gradient (fun z ↦ G.u i (updateProfile x i z)) (x i) := by rfl

private noncomputable def singleLpCLM (i : Fin N) : E i →L[ℝ] PiLp 2 E :=
  (PiLp.continuousLinearEquiv 2 ℝ E).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j ↦ if h : j = i then h ▸ ContinuousLinearMap.id ℝ (E j) else 0)
omit [∀ i, FiniteDimensional ℝ (E i)] in
private lemma singleLpCLM_apply (i : Fin N) (z : E i) :
    singleLpCLM (N := N) (E := E) i z = PiLp.single 2 i z :=
  PiLp.ext fun j ↦ by
    rw [PiLp.ofLp_single]; by_cases hji : j = i <;> [subst hji; skip] <;> simp [singleLpCLM, *]

/-- Differentiability of player `i`'s unilateral payoff slice `z ↦ G.u i (updateProfile x i z)`. -/
theorem ContinuousGame.hasGradientAt_comp_updateProfile (G : ContinuousGame N E) (i : Fin N)
    (x : PiLp 2 E) :
    HasGradientAt (fun z ↦ G.u i (updateProfile x i z)) (G.payFieldCoord i x) (x i) := by
  have hcd : ContDiff ℝ 1 (updateProfile x i) := by
    rw [show updateProfile x i = fun z ↦ updateProfile x i 0 + singleLpCLM i z from funext fun z ↦
      by
        rw [singleLpCLM_apply, updateProfile_eq_add x i z, updateProfile_eq_add x i 0]
        ext j; by_cases hji : j = i <;> [subst hji; skip] <;> simp [PiLp.add_apply, *]]
    exact contDiff_const.add ((singleLpCLM (N := N) (E := E) i).contDiff (𝕜 := ℝ) (n := 1))
  exact ((G.contDiff_u i).comp hcd).differentiable one_ne_zero (x i) |>.hasGradientAt
/-- Identification of `G.payFieldCoord i x` with `(gradient (G.u i) x) i`. -/
theorem ContinuousGame.payFieldCoord_eq_gradient_apply (G : ContinuousGame N E) (i : Fin N)
    (x : PiLp 2 E) : G.payFieldCoord i x = gradient (G.u i) x i :=
  gradient_updateProfile_eq ((G.contDiff_u i).differentiable one_ne_zero x) i
/-- Continuity of player `i`'s individual payoff gradient `x ↦ G.payFieldCoord i x`. -/
theorem ContinuousGame.continuous_payFieldCoord (G : ContinuousGame N E) (i : Fin N) :
    Continuous (G.payFieldCoord i) := by
  rw [show G.payFieldCoord i = fun x ↦ gradient (G.u i) x i from
    funext (G.payFieldCoord_eq_gradient_apply i)]
  exact (PiLp.continuous_apply 2 E i).comp
    ((InnerProductSpace.toDual ℝ (PiLp 2 E)).symm.continuous.comp
      ((G.contDiff_u i).continuous_fderiv one_ne_zero))

/-- Ensemble payoff gradient field `v(x) = (v_1(x), ..., v_N(x))` in `PiLp 2 E`. -/
noncomputable def ContinuousGame.payField (G : ContinuousGame N E) (x : PiLp 2 E) : PiLp 2 E :=
  WithLp.toLp 2 (fun i ↦ G.payFieldCoord i x)
/-- Definitional unfolding of `ContinuousGame.payField`. -/
theorem ContinuousGame.payField_def (G : ContinuousGame N E) (x : PiLp 2 E) :
    G.payField x = WithLp.toLp 2 (fun i ↦ G.payFieldCoord i x) := by rfl
@[simp, grind =] theorem ContinuousGame.payField_apply (G : ContinuousGame N E) (x : PiLp 2 E)
    (i : Fin N) : G.payField x i = G.payFieldCoord i x := by rfl
/-- Continuity of the ensemble payoff gradient field `G.payField`. -/
theorem ContinuousGame.continuous_payField (G : ContinuousGame N E) : Continuous G.payField := by
  rw [show G.payField = fun x ↦ WithLp.toLp 2 (fun i ↦ G.payFieldCoord i x) from
    funext G.payField_def]
  exact (PiLp.continuousLinearEquiv 2 ℝ E).symm.continuous.comp
    (continuous_pi G.continuous_payFieldCoord)
/-- Additive shift of `G.payField` under a `C^1` unilateral payoff perturbation on player `i`. -/
theorem ContinuousGame.payField_update (G G' : ContinuousGame N E) (i : Fin N) (φ : E i → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hu : G'.u = Function.update G.u i (fun x ↦ G.u i x + φ (x i)))
    (x : PiLp 2 E) : G'.payField x = G.payField x + PiLp.single 2 i (gradient φ (x i)) := by
  refine PiLp.ext fun j ↦ ?_
  rw [PiLp.add_apply, PiLp.ofLp_single, G'.payField_apply, G.payField_apply]
  by_cases hji : j = i
  · subst hji; rw [Pi.single_eq_same, ContinuousGame.payFieldCoord_def]
    rw [show (fun z ↦ G'.u j (updateProfile x j z)) = (fun z ↦ G.u j (updateProfile x j z) + φ z)
      from funext fun z ↦ by simp [hu, Function.update_self]]
    have hadd : HasGradientAt (fun z ↦ G.u j (updateProfile x j z) + φ z)
        (G.payFieldCoord j x + gradient φ (x j)) (x j) := by
      rw [hasGradientAt_iff_hasFDerivAt, map_add]
      exact (G.hasGradientAt_comp_updateProfile j x).hasFDerivAt.add
        (hφ.differentiable one_ne_zero (x j)).hasGradientAt.hasFDerivAt
    exact hadd.gradient
  · rw [Pi.single_eq_of_ne hji, add_zero, ContinuousGame.payFieldCoord_def,
      ContinuousGame.payFieldCoord_def]
    rw [show (fun z ↦ G'.u j (updateProfile x j z)) = (fun z ↦ G.u j (updateProfile x j z)) from
      funext fun z ↦ by simp [hu, Function.update_of_ne hji]]

/-- Orthogonal projection of player `i`'s payoff gradient onto `vectorSpan ℝ (G.X i)`. -/
noncomputable def ContinuousGame.payFieldTangentCoord (G : ContinuousGame N E) (i : Fin N)
    (x : PiLp 2 E) : E i := (vectorSpan ℝ (G.X i)).starProjection (G.payFieldCoord i x)
/-- Definitional unfolding of `ContinuousGame.payFieldTangentCoord`. -/
theorem ContinuousGame.payFieldTangentCoord_def (G : ContinuousGame N E) (i : Fin N)
    (x : PiLp 2 E) :
    G.payFieldTangentCoord i x = (vectorSpan ℝ (G.X i)).starProjection (G.payFieldCoord i x) := by
  rfl
/-- Ensemble tangential payoff gradient field of `G` in `PiLp 2 E`. -/
noncomputable def ContinuousGame.payFieldTangent (G : ContinuousGame N E) (x : PiLp 2 E) :
    PiLp 2 E := WithLp.toLp 2 (fun i ↦ G.payFieldTangentCoord i x)
/-- Definitional unfolding of `ContinuousGame.payFieldTangent`. -/
theorem ContinuousGame.payFieldTangent_def (G : ContinuousGame N E) (x : PiLp 2 E) :
    G.payFieldTangent x = WithLp.toLp 2 (fun i ↦ G.payFieldTangentCoord i x) := by rfl
@[simp, grind =] theorem ContinuousGame.payFieldTangent_apply (G : ContinuousGame N E)
    (x : PiLp 2 E) (i : Fin N) : G.payFieldTangent x i = G.payFieldTangentCoord i x := by rfl
/-- Bridge identifying standalone `payFieldTangent G.X G.u x` with `G.payFieldTangent x`. -/
theorem ContinuousGame.payFieldTangent_eq (G : ContinuousGame N E) (x : PiLp 2 E) :
    Papers.arxiv_2512_08138.payFieldTangent G.X G.u x = G.payFieldTangent x := by rfl
/-- Along any feasible chord `y - x`, `G.payFieldTangent x` and `G.payField x` have equal inner
product. -/
theorem ContinuousGame.inner_payFieldTangent_eq (G : ContinuousGame N E) {x y : PiLp 2 E}
    (hx : x ∈ G.feasibleSet) (hy : y ∈ G.feasibleSet) :
    ⟪G.payFieldTangent x, y - x⟫_ℝ = ⟪G.payField x, y - x⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [G.payFieldTangent_apply, G.payFieldTangentCoord_def, G.payField_apply]
  have horth := Submodule.starProjection_inner_eq_zero (G.payFieldCoord i x) ((y - x).ofLp i)
    (vsub_mem_vectorSpan ℝ (hy i) (hx i))
  rw [inner_sub_left, sub_eq_zero] at horth; exact horth.symm

/-- Global Nash equilibrium of a continuous game `G`. -/
def ContinuousGame.IsNashEquilibrium (G : ContinuousGame N E) (xStar : PiLp 2 E) : Prop :=
  xStar ∈ G.feasibleSet ∧ ∀ i, ∀ z ∈ G.X i, G.u i (updateProfile xStar i z) ≤ G.u i xStar
/-- Definitional unfolding of `ContinuousGame.IsNashEquilibrium`. -/
theorem ContinuousGame.isNashEquilibrium_def (G : ContinuousGame N E) (xStar : PiLp 2 E) :
    G.IsNashEquilibrium xStar ↔
      xStar ∈ G.feasibleSet ∧ ∀ i, ∀ z ∈ G.X i, G.u i (updateProfile xStar i z) ≤ G.u i xStar := by
  rfl
@[simp, grind =] theorem ContinuousGame.isNashEquilibrium_iff (G : ContinuousGame N E)
    (xStar : PiLp 2 E) : G.IsNashEquilibrium xStar ↔
      xStar ∈ G.feasibleSet ∧ ∀ i, ∀ z ∈ G.X i, G.u i (updateProfile xStar i z) ≤ G.u i xStar := by
  rfl
/-- Feasibility of a global Nash equilibrium. -/
theorem ContinuousGame.IsNashEquilibrium.mem_feasibleSet {G : ContinuousGame N E}
    {xStar : PiLp 2 E} (h : G.IsNashEquilibrium xStar) : xStar ∈ G.feasibleSet := h.1
/-- Bridge identifying `ContinuousGame.IsNashEquilibrium` with `GameTheory.IsNashEquilibriumOn`. -/
theorem ContinuousGame.isNashEquilibrium_iff_isNashEquilibriumOn (G : ContinuousGame N E)
    (xStar : PiLp 2 E) : G.IsNashEquilibrium xStar ↔
      GameTheory.IsNashEquilibriumOn G.X (fun i x ↦ G.u i (WithLp.toLp 2 x)) xStar.ofLp := by
  rw [ContinuousGame.isNashEquilibrium_iff, GameTheory.isNashEquilibriumOn_iff,
    ContinuousGame.mem_feasibleSet_iff]
  simp only [updateProfile_def]

/-- Stampacchia variational inequality solution for `G`. -/
def ContinuousGame.IsStampacchiaVI (G : ContinuousGame N E) (xStar : PiLp 2 E) : Prop :=
  xStar ∈ G.feasibleSet ∧ ∀ x ∈ G.feasibleSet, ⟪G.payField xStar, x - xStar⟫_ℝ ≤ 0
/-- Definitional unfolding of `ContinuousGame.IsStampacchiaVI`. -/
theorem ContinuousGame.isStampacchiaVI_def (G : ContinuousGame N E) (xStar : PiLp 2 E) :
    G.IsStampacchiaVI xStar ↔
      xStar ∈ G.feasibleSet ∧ ∀ x ∈ G.feasibleSet, ⟪G.payField xStar, x - xStar⟫_ℝ ≤ 0 := by rfl
@[simp, grind =] theorem ContinuousGame.isStampacchiaVI_iff (G : ContinuousGame N E)
    (xStar : PiLp 2 E) : G.IsStampacchiaVI xStar ↔
      xStar ∈ G.feasibleSet ∧ ∀ x ∈ G.feasibleSet, ⟪G.payField xStar, x - xStar⟫_ℝ ≤ 0 := by rfl
/-- Feasibility of a Stampacchia variational inequality point. -/
theorem ContinuousGame.IsStampacchiaVI.mem_feasibleSet {G : ContinuousGame N E}
    {xStar : PiLp 2 E} (h : G.IsStampacchiaVI xStar) : xStar ∈ G.feasibleSet := h.1
/-- Bridge identifying `ContinuousGame.IsStampacchiaVI` with
`GameTheory.IsVariationalInequalitySol` for `-G.payField` on `G.feasibleSet`. -/
theorem ContinuousGame.isStampacchiaVI_iff_isVariationalInequalitySol (G : ContinuousGame N E)
    (xStar : PiLp 2 E) : G.IsStampacchiaVI xStar ↔
      GameTheory.IsVariationalInequalitySol G.feasibleSet (fun x ↦ -G.payField x) xStar := by
  simp only [ContinuousGame.isStampacchiaVI_iff, GameTheory.isVariationalInequalitySol_iff,
    inner_neg_left, Left.nonneg_neg_iff]
/-- Bridge identifying `ContinuousGame.IsStampacchiaVI` with membership in
`Optimization.normalCone G.feasibleSet xStar`. -/
theorem ContinuousGame.isStampacchiaVI_iff_mem_normalCone (G : ContinuousGame N E)
    (xStar : PiLp 2 E) :
    G.IsStampacchiaVI xStar ↔ G.payField xStar ∈ Optimization.normalCone G.feasibleSet xStar := by
  rw [ContinuousGame.isStampacchiaVI_iff, Optimization.mem_normalCone_iff]
/-- Coordinatewise characterization of `ContinuousGame.IsStampacchiaVI`. -/
theorem ContinuousGame.isStampacchiaVI_iff_coord (G : ContinuousGame N E) (xStar : PiLp 2 E) :
    G.IsStampacchiaVI xStar ↔
      xStar ∈ G.feasibleSet ∧ ∀ i, ∀ z ∈ G.X i, ⟪G.payFieldCoord i xStar, z - xStar i⟫_ℝ ≤ 0 := by
  rw [ContinuousGame.isStampacchiaVI_iff]
  refine ⟨fun ⟨hx, hvi⟩ ↦ ⟨hx, fun i z hz ↦ ?_⟩, fun ⟨hx, hcoord⟩ ↦ ⟨hx, fun x hx' ↦ ?_⟩⟩
  · have hle := hvi (updateProfile xStar i z) (G.updateProfile_mem_feasibleSet hx hz)
    rwa [updateProfile_sub_eq_single, inner_piLp_single, G.payField_apply] at hle
  · rw [PiLp.inner_apply]; exact Finset.sum_nonpos fun i _ ↦ by
      rw [G.payField_apply]; exact hcoord i (x i) (hx' i)

/-- Local Nash equilibrium of `G`. -/
def ContinuousGame.IsLocalNashEquilibrium (G : ContinuousGame N E) (xStar : PiLp 2 E) : Prop :=
  xStar ∈ G.feasibleSet ∧
    ∃ U ∈ 𝓝 xStar, ∀ x ∈ G.feasibleSet ∩ U, ∀ i, G.u i (updateProfile xStar i (x i)) ≤ G.u i xStar
/-- Definitional unfolding of `ContinuousGame.IsLocalNashEquilibrium`. -/
theorem ContinuousGame.isLocalNashEquilibrium_def (G : ContinuousGame N E) (xStar : PiLp 2 E) :
    G.IsLocalNashEquilibrium xStar ↔ xStar ∈ G.feasibleSet ∧ ∃ U ∈ 𝓝 xStar,
      ∀ x ∈ G.feasibleSet ∩ U, ∀ i, G.u i (updateProfile xStar i (x i)) ≤ G.u i xStar := by rfl
@[simp, grind =] theorem ContinuousGame.isLocalNashEquilibrium_iff (G : ContinuousGame N E)
    (xStar : PiLp 2 E) : G.IsLocalNashEquilibrium xStar ↔ xStar ∈ G.feasibleSet ∧ ∃ U ∈ 𝓝 xStar,
      ∀ x ∈ G.feasibleSet ∩ U, ∀ i, G.u i (updateProfile xStar i (x i)) ≤ G.u i xStar := by rfl
/-- Feasibility of a local Nash equilibrium. -/
theorem ContinuousGame.IsLocalNashEquilibrium.mem_feasibleSet {G : ContinuousGame N E}
    {xStar : PiLp 2 E} (h : G.IsLocalNashEquilibrium xStar) : xStar ∈ G.feasibleSet := h.1
/-- Metric-ball characterization of `ContinuousGame.IsLocalNashEquilibrium`. -/
theorem ContinuousGame.isLocalNashEquilibrium_iff_exists_ball (G : ContinuousGame N E)
    (xStar : PiLp 2 E) : G.IsLocalNashEquilibrium xStar ↔ xStar ∈ G.feasibleSet ∧
      ∃ δ > 0, ∀ x ∈ G.feasibleSet, ‖x - xStar‖ < δ → ∀ i,
        G.u i (updateProfile xStar i (x i)) ≤ G.u i xStar := by
  rw [ContinuousGame.isLocalNashEquilibrium_iff]
  refine ⟨fun ⟨hx, U, hU, hle⟩ ↦ ?_, fun ⟨hx, δ, hδ, hle⟩ ↦ ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU
    exact ⟨hx, δ, hδ, fun x hx' hd i ↦
      hle x ⟨hx', hball (by rwa [Metric.mem_ball, dist_eq_norm])⟩ i⟩
  · refine ⟨hx, Metric.ball xStar δ, Metric.ball_mem_nhds xStar hδ, fun x ⟨hx', hball⟩ i ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hball; exact hle x hx' hball i
/-- Coordinatewise metric-ball characterization of `ContinuousGame.IsLocalNashEquilibrium`. -/
theorem ContinuousGame.isLocalNashEquilibrium_iff_coord (G : ContinuousGame N E)
    (xStar : PiLp 2 E) : G.IsLocalNashEquilibrium xStar ↔ xStar ∈ G.feasibleSet ∧
      ∃ δ > 0, ∀ i, ∀ z ∈ G.X i, ‖z - xStar i‖ < δ →
        G.u i (updateProfile xStar i z) ≤ G.u i xStar := by
  rw [G.isLocalNashEquilibrium_iff_exists_ball]
  refine ⟨fun ⟨hx, δ, hδ, hle⟩ ↦ ⟨hx, δ, hδ, fun i z hz hdist ↦ ?_⟩,
    fun ⟨hx, δ, hδ, hle⟩ ↦ ⟨hx, δ, hδ, fun x hx' hdist i ↦ ?_⟩⟩
  · simpa using hle (updateProfile xStar i z) (G.updateProfile_mem_feasibleSet hx hz)
      (by rwa [sub_updateProfile_norm]) i
  · exact hle i (x i) (hx' i) ((PiLp.norm_apply_le (x - xStar) i).trans_lt hdist)

/-- Individual concavity of unilateral payoff maps `z ↦ G.u i (updateProfile x i z)` on `G.X i`. -/
def ContinuousGame.IsIndividuallyConcave (G : ContinuousGame N E) : Prop :=
  ∀ (x : PiLp 2 E) (i : Fin N), ConcaveOn ℝ (G.X i) (fun z ↦ G.u i (updateProfile x i z))
/-- Definitional unfolding of `ContinuousGame.IsIndividuallyConcave`. -/
theorem ContinuousGame.isIndividuallyConcave_def (G : ContinuousGame N E) :
    G.IsIndividuallyConcave ↔
      ∀ (x : PiLp 2 E) (i : Fin N), ConcaveOn ℝ (G.X i) (fun z ↦ G.u i (updateProfile x i z)) := by
  rfl
@[simp, grind =] theorem ContinuousGame.isIndividuallyConcave_iff (G : ContinuousGame N E) :
    G.IsIndividuallyConcave ↔
      ∀ (x : PiLp 2 E) (i : Fin N), ConcaveOn ℝ (G.X i) (fun z ↦ G.u i (updateProfile x i z)) := by
  rfl

/-- Every global Nash equilibrium is a local Nash equilibrium. -/
theorem ContinuousGame.IsNashEquilibrium.isLocalNashEquilibrium {G : ContinuousGame N E}
    {xStar : PiLp 2 E} (hne : G.IsNashEquilibrium xStar) : G.IsLocalNashEquilibrium xStar :=
  ⟨hne.1, Set.univ, Filter.univ_mem, fun x ⟨hx, _⟩ i ↦ hne.2 i (x i) (hx i)⟩

private lemma tendsto_ray_slope {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {g : F → ℝ} {v x₀ z : F} (hg : HasGradientAt g v x₀) :
    Tendsto (fun t : ℝ ↦ (g (x₀ + t • (z - x₀)) - g x₀) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪v, z - x₀⟫_ℝ) := by
  have hline : HasDerivAt (fun t : ℝ ↦ x₀ + t • (z - x₀)) (z - x₀) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - x₀)).const_add x₀
  have hg0 : HasFDerivAt g (InnerProductSpace.toDual ℝ F v) (x₀ + (0 : ℝ) • (z - x₀)) := by
    simpa using hg.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ g (x₀ + t • (z - x₀))) ⟪v, z - x₀⟫_ℝ 0 := by
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hg0.comp_hasDerivAt 0 hline
  simpa [slope_def_field, div_eq_inv_mul, sub_zero, zero_smul, add_zero] using
    hcomp.tendsto_slope_zero_right

/-- First-order stationarity: every local Nash equilibrium satisfies `IsStampacchiaVI`. -/
theorem ContinuousGame.IsLocalNashEquilibrium.isStampacchiaVI {G : ContinuousGame N E}
    {xStar : PiLp 2 E} (hlne : G.IsLocalNashEquilibrium xStar) : G.IsStampacchiaVI xStar := by
  obtain ⟨hxStar, δ, hδ, hle⟩ := (G.isLocalNashEquilibrium_iff_coord xStar).1 hlne
  rw [G.isStampacchiaVI_iff_coord]; refine ⟨hxStar, fun i z hz ↦ ?_⟩
  refine le_of_tendsto (tendsto_ray_slope (G.hasGradientAt_comp_updateProfile i xStar) (z := z)) ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one
    (div_pos hδ (add_pos_of_nonneg_of_pos (norm_nonneg (z - xStar i)) zero_lt_one)))]
    with t ⟨ht0, htr⟩
  have hmem : xStar i + t • (z - xStar i) ∈ G.X i := by
    rw [show xStar i + t • (z - xStar i) = (1 - t) • xStar i + t • z from by module]
    exact G.convex_X i (hxStar i) hz
      (sub_nonneg.2 (htr.trans_le (min_le_left 1 (δ / (‖z - xStar i‖ + 1)))).le)
      ht0.le (sub_add_cancel 1 t)
  have hnorm : ‖(xStar i + t • (z - xStar i)) - xStar i‖ < δ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
    nlinarith [ht0, (lt_div_iff₀ (by positivity : 0 < ‖z - xStar i‖ + 1)).1
      (htr.trans_le (min_le_right 1 (δ / (‖z - xStar i‖ + 1))))]
  have hle' : G.u i (updateProfile xStar i (xStar i + t • (z - xStar i))) ≤
      G.u i (updateProfile xStar i (xStar i)) := by
    simpa [updateProfile_self] using hle i _ hmem hnorm
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hle') ht0.le

/-- Under unilateral concavity at `xStar`, global Nash equilibria equal `IsStampacchiaVI` points. -/
theorem ContinuousGame.isNashEquilibrium_iff_isStampacchiaVI_of_concave {G : ContinuousGame N E}
    {xStar : PiLp 2 E}
    (hconc : ∀ i, ConcaveOn ℝ (G.X i) (fun z ↦ G.u i (updateProfile xStar i z))) :
    G.IsNashEquilibrium xStar ↔ G.IsStampacchiaVI xStar := by
  refine ⟨fun hne ↦ hne.isLocalNashEquilibrium.isStampacchiaVI, fun hvi ↦ ?_⟩
  obtain ⟨hxStar, hcoord⟩ := (G.isStampacchiaVI_iff_coord xStar).1 hvi
  rw [ContinuousGame.isNashEquilibrium_iff]; refine ⟨hxStar, fun i z hz ↦ ?_⟩
  let g : E i → ℝ := fun w ↦ G.u i (updateProfile xStar i w)
  have hle_inner := ge_of_tendsto
    (tendsto_ray_slope (G.hasGradientAt_comp_updateProfile i xStar) (z := z)) (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
      have hcv := (hconc i).2 (hxStar i) hz (sub_nonneg.2 ht1.le) ht0.le (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at hcv
      rw [show (1 - t) • xStar i + t • z = xStar i + t • (z - xStar i) from by module,
        le_div_iff₀ ht0] at *
      change (g z - g (xStar i)) * t ≤ g (xStar i + t • (z - xStar i)) - g (xStar i); linarith)
  have hle_coord := hcoord i z hz
  have hgx : g (xStar i) = G.u i xStar := by dsimp only [g]; rw [updateProfile_self]
  change G.u i (updateProfile xStar i z) ≤ G.u i xStar; linarith

/-- Hartman–Stampacchia existence: every continuous game admits a Stampacchia VI solution. -/
theorem ContinuousGame.exists_isStampacchiaVI (G : ContinuousGame N E) :
    ∃ xStar : PiLp 2 E, G.IsStampacchiaVI xStar := by
  obtain ⟨xStar, hxStar⟩ := GameTheory.exists_isVariationalInequalitySol_of_compact_convex
    G.nonempty_feasibleSet G.isCompact_feasibleSet G.convex_feasibleSet
    G.continuous_payField.neg.continuousOn
  exact ⟨xStar, (G.isStampacchiaVI_iff_isVariationalInequalitySol xStar).2 hxStar⟩
/-- Rosen–Hartman–Stampacchia existence: every individually concave continuous game admits a global
Nash equilibrium. -/
theorem ContinuousGame.exists_isNashEquilibrium_of_isIndividuallyConcave
    {G : ContinuousGame N E} (hconc : G.IsIndividuallyConcave) :
    ∃ xStar : PiLp 2 E, G.IsNashEquilibrium xStar := by
  obtain ⟨xStar, hxStar⟩ := G.exists_isStampacchiaVI
  exact ⟨xStar, (G.isNashEquilibrium_iff_isStampacchiaVI_of_concave (hconc xStar)).2 hxStar⟩

end ContinuousGameFramework

/-! ### Section 3: Uniform Payoff Distance and Instability of Local Nash Equilibria -/

section UniformDistanceAndInstability

variable {N : ℕ} {E : Fin N → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]

private lemma contDiff_exp_inner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (v x₀ : F) (c : ℝ) : ContDiff ℝ 1 (fun z : F ↦ -(c * Real.exp (2 * c⁻¹ * ⟪v, z - x₀⟫_ℝ))) :=
  (contDiff_const.mul (contDiff_linear_inner v x₀ (2 * c⁻¹)).exp).neg

/-- Uniform payoff distance `max_i sup_{x ∈ G.feasibleSet} |G.u i x - G'.u i x|`. -/
noncomputable def ContinuousGame.uniformGameDist (G G' : ContinuousGame N E) : ℝ :=
  sSup (Set.range fun i : Fin N ↦ sSup ((fun x ↦ |G.u i x - G'.u i x|) '' G.feasibleSet))
/-- Definitional unfolding of `ContinuousGame.uniformGameDist`. -/
theorem ContinuousGame.uniformGameDist_def (G G' : ContinuousGame N E) :
    G.uniformGameDist G' =
      sSup (Set.range fun i : Fin N ↦ sSup ((fun x ↦ |G.u i x - G'.u i x|) '' G.feasibleSet)) := by
  rfl
private lemma ContinuousGame.bddAbove_abs_sub_image (G G' : ContinuousGame N E) (i : Fin N) :
    BddAbove ((fun x ↦ |G.u i x - G'.u i x|) '' G.feasibleSet) :=
  (G.isCompact_feasibleSet.image
    ((G.contDiff_u i).continuous.sub (G'.contDiff_u i).continuous).abs).bddAbove
/-- Nonnegativity of `ContinuousGame.uniformGameDist`. -/
theorem ContinuousGame.uniformGameDist_nonneg (G G' : ContinuousGame N E) :
    0 ≤ G.uniformGameDist G' := by
  by_cases hN : IsEmpty (Fin N)
  · simp [ContinuousGame.uniformGameDist, Set.range_eq_empty]
  · obtain ⟨i⟩ := not_isEmpty_iff.1 hN; obtain ⟨x, hx⟩ := G.nonempty_feasibleSet
    exact ((abs_nonneg _).trans (le_csSup (G.bddAbove_abs_sub_image G' i) ⟨x, hx, rfl⟩)).trans
      (le_csSup (Set.Finite.bddAbove (Set.finite_range _)) ⟨i, rfl⟩)
/-- Pointwise bound `|G.u i x - G'.u i x| ≤ G.uniformGameDist G'` on `G.feasibleSet`. -/
theorem ContinuousGame.abs_sub_le_uniformGameDist {G G' : ContinuousGame N E} {x : PiLp 2 E}
    (hx : x ∈ G.feasibleSet) (i : Fin N) : |G.u i x - G'.u i x| ≤ G.uniformGameDist G' :=
  (le_csSup (G.bddAbove_abs_sub_image G' i) ⟨x, hx, rfl⟩).trans
    (le_csSup (Set.Finite.bddAbove (Set.finite_range _)) ⟨i, rfl⟩)
/-- Upper bound on `ContinuousGame.uniformGameDist` from a uniform pointwise payoff bound. -/
theorem ContinuousGame.uniformGameDist_le_of_forall {G G' : ContinuousGame N E} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i, ∀ x ∈ G.feasibleSet, |G.u i x - G'.u i x| ≤ C) :
    G.uniformGameDist G' ≤ C := by
  rw [ContinuousGame.uniformGameDist_def]
  refine Real.sSup_le ?_ hC; rintro _ ⟨i, rfl⟩
  refine Real.sSup_le ?_ hC; rintro _ ⟨x, hx, rfl⟩; exact h i x hx

private lemma isIndividuallyConcave_update (G G' : ContinuousGame N E) (hX : G'.X = G.X)
    (i : Fin N) (φ : E i → ℝ) (hu : G'.u = Function.update G.u i (fun x ↦ G.u i x + φ (x i)))
    (hφ_conc : ConcaveOn ℝ (G.X i) φ) (hconc : G.IsIndividuallyConcave) :
    G'.IsIndividuallyConcave := by
  rw [ContinuousGame.isIndividuallyConcave_iff] at hconc ⊢; intro x j; rw [hX, hu]
  by_cases hji : j = i
  · subst hji; rw [show (fun z ↦ Function.update G.u j (fun y ↦ G.u j y + φ (y j)) j
        (updateProfile x j z)) = (fun z ↦ G.u j (updateProfile x j z) + φ z) from
      funext fun z ↦ by simp]; exact (hconc x j).add hφ_conc
  · rw [show (fun z ↦ Function.update G.u i (fun y ↦ G.u i y + φ (y i)) j
        (updateProfile x j z)) = (fun z ↦ G.u j (updateProfile x j z)) from
      funext fun z ↦ by simp [hji]]; exact hconc x j

/-- Exponential unilateral payoff perturbation of `G` at `xStar` along `G.payFieldCoord i xStar`. -/
noncomputable def collapseGameOne (G : ContinuousGame N E) (xStar : PiLp 2 E) (i : Fin N)
    (ε : ℝ) : ContinuousGame N E where
  X := G.X; nonempty_X := G.nonempty_X; isCompact_X := G.isCompact_X; convex_X := G.convex_X
  u := Function.update G.u i
    (fun x ↦ G.u i x + -(ε * Real.exp (2 * ε⁻¹ * ⟪G.payFieldCoord i xStar, x i - xStar i⟫_ℝ)))
  contDiff_u j := by
    by_cases hji : j = i
    · subst hji; simpa [Function.update_self] using (G.contDiff_u j).add
        ((contDiff_exp_inner (G.payFieldCoord j xStar) (xStar j) ε).comp (contDiff_coord_proj j))
    · simpa [Function.update_of_ne hji] using G.contDiff_u j
@[simp] theorem collapseGameOne_X (G : ContinuousGame N E) (xStar : PiLp 2 E) (i : Fin N)
    (ε : ℝ) : (collapseGameOne G xStar i ε).X = G.X := by rfl
@[simp] theorem collapseGameOne_u_self (G : ContinuousGame N E) (xStar : PiLp 2 E) (i : Fin N)
    (ε : ℝ) (x : PiLp 2 E) : (collapseGameOne G xStar i ε).u i x =
      G.u i x + -(ε * Real.exp (2 * ε⁻¹ * ⟪G.payFieldCoord i xStar, x i - xStar i⟫_ℝ)) := by
  simp [collapseGameOne]
@[simp] theorem collapseGameOne_u_ne (G : ContinuousGame N E) (xStar : PiLp 2 E) {i j : Fin N}
    (hji : j ≠ i) (ε : ℝ) (x : PiLp 2 E) :
    (collapseGameOne G xStar i ε).u j x = G.u j x := by simp [collapseGameOne, hji]

/-- At a Stampacchia VI point `xStar` and `ε > 0`, `collapseGameOne` has distance `ε` from `G`. -/
theorem uniformGameDist_collapseGameOne {G : ContinuousGame N E} {xStar : PiLp 2 E}
    (hvi : G.IsStampacchiaVI xStar) (i : Fin N) {ε : ℝ} (hε : 0 < ε) :
    G.uniformGameDist (collapseGameOne G xStar i ε) = ε := by
  refine le_antisymm (G.uniformGameDist_le_of_forall hε.le fun j x hx ↦ ?_) ?_
  · by_cases hji : j = i
    · subst hji; rw [show |G.u j x - (collapseGameOne G xStar j ε).u j x| =
        ε * Real.exp (2 * ε⁻¹ * ⟪G.payFieldCoord j xStar, x j - xStar j⟫_ℝ) from by
        simp [abs_of_pos hε]]
      calc ε * Real.exp (2 * ε⁻¹ * ⟪G.payFieldCoord j xStar, x j - xStar j⟫_ℝ) ≤ ε * 1 :=
            mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos
              (by positivity) ((G.isStampacchiaVI_iff_coord xStar).1 hvi |>.2 j (x j) (hx j))))
              hε.le
        _ = ε := mul_one ε
    · simp [hji, hε.le]
  · have hle := G.abs_sub_le_uniformGameDist (G' := collapseGameOne G xStar i ε) hvi.1 i
    rw [show |G.u i xStar - (collapseGameOne G xStar i ε).u i xStar| = ε from by
      simp [abs_of_pos hε]] at hle; linarith

/-- Whenever `⟪G.payFieldCoord i xStar, p_i - xStar i⟫_ℝ < 0` for some `p_i ∈ G.X i`, `xStar` is
not a local Nash equilibrium of `collapseGameOne G xStar i ε` for `ε > 0`. -/
theorem not_isLocalNashEquilibrium_collapseGameOne {G : ContinuousGame N E} {xStar : PiLp 2 E}
    {i : Fin N} {p_i : E i} (hp_mem : p_i ∈ G.X i)
    (hp : ⟪G.payFieldCoord i xStar, p_i - xStar i⟫_ℝ < 0) {ε : ℝ} (hε : 0 < ε) :
    ¬ (collapseGameOne G xStar i ε).IsLocalNashEquilibrium xStar := by
  intro hlne
  have hle := ((collapseGameOne G xStar i ε).isStampacchiaVI_iff_coord xStar).1
    hlne.isStampacchiaVI |>.2 i p_i hp_mem
  let v := G.payFieldCoord i xStar
  let φ : E i → ℝ := fun z ↦ -(ε * Real.exp (2 * ε⁻¹ * ⟪v, z - xStar i⟫_ℝ))
  have hgrad_φ : HasGradientAt φ ((-2 : ℝ) • v) (xStar i) := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert ((hasGradientAt_linear_inner v (xStar i) (xStar i)
      (2 * ε⁻¹)).hasFDerivAt.exp.const_mul ε).neg using 1
    simp only [sub_self, inner_zero_right, mul_zero, Real.exp_zero, one_smul]
    rw [← map_smul, ← map_neg]; congr 1; rw [smul_smul, ← neg_smul]; congr 1; field_simp
  have hpf_all := congrArg (fun f : PiLp 2 E ↦ f i) (G.payField_update
    (collapseGameOne G xStar i ε) i φ (contDiff_exp_inner v (xStar i) ε) rfl xStar)
  rw [PiLp.add_apply, (collapseGameOne G xStar i ε).payField_apply, G.payField_apply] at hpf_all
  change (collapseGameOne G xStar i ε).payFieldCoord i xStar =
    G.payFieldCoord i xStar + (PiLp.single 2 i (gradient φ (xStar i))) i at hpf_all
  rw [PiLp.ofLp_single, Pi.single_eq_same, hgrad_φ.gradient] at hpf_all
  rw [show (collapseGameOne G xStar i ε).payFieldCoord i xStar = -v from by
    rw [hpf_all]; change v + (-2 : ℝ) • v = -v; module, inner_neg_left] at hle; linarith

/-- `collapseGameOne` preserves `IsIndividuallyConcave` whenever `0 ≤ ε`. -/
theorem isIndividuallyConcave_collapseGameOne {G : ContinuousGame N E}
    (hconc : G.IsIndividuallyConcave) (xStar : PiLp 2 E) (i : Fin N) {ε : ℝ} (hε : 0 ≤ ε) :
    (collapseGameOne G xStar i ε).IsIndividuallyConcave := by
  let φ : E i → ℝ := fun z ↦ -(ε * Real.exp (2 * ε⁻¹ * ⟪G.payFieldCoord i xStar, z - xStar i⟫_ℝ))
  refine isIndividuallyConcave_update G (collapseGameOne G xStar i ε) rfl i φ rfl
    ⟨G.convex_X i, fun a _ b _ s t hs ht hst ↦ ?_⟩ hconc
  have hexp := convexOn_exp.2 (mem_univ (2 * ε⁻¹ * ⟪G.payFieldCoord i xStar, a - xStar i⟫_ℝ))
    (mem_univ (2 * ε⁻¹ * ⟪G.payFieldCoord i xStar, b - xStar i⟫_ℝ)) hs ht hst
  simp only [smul_eq_mul] at hexp ⊢
  rw [← show 2 * ε⁻¹ * ⟪G.payFieldCoord i xStar, (s • a + t • b) - xStar i⟫_ℝ =
      s * (2 * ε⁻¹ * ⟪G.payFieldCoord i xStar, a - xStar i⟫_ℝ) +
        t * (2 * ε⁻¹ * ⟪G.payFieldCoord i xStar, b - xStar i⟫_ℝ) from by
    rw [show (s • a + t • b) - xStar i = s • (a - xStar i) + t • (b - xStar i) from by
      calc (s • a + t • b) - xStar i = (s • a + t • b) - (s + t) • xStar i := by rw [hst, one_smul]
        _ = s • (a - xStar i) + t • (b - xStar i) := by module,
      inner_add_right, inner_smul_right, inner_smul_right]; ring] at hexp
  dsimp only [φ]; nlinarith

/-- Linear unilateral payoff perturbation of `G` at `xStar` along `y_i`. -/
noncomputable def collapseGameTwo (G : ContinuousGame N E) (xStar : PiLp 2 E) (i : Fin N)
    (y_i : E i) (ε : ℝ) : ContinuousGame N E where
  X := G.X; nonempty_X := G.nonempty_X; isCompact_X := G.isCompact_X; convex_X := G.convex_X
  u := Function.update G.u i
    (fun x ↦ G.u i x + ε * (Metric.diam (G.X i))⁻¹ * ‖y_i‖⁻¹ * ⟪y_i, x i - xStar i⟫_ℝ)
  contDiff_u j := by
    by_cases hji : j = i
    · subst hji; simpa [Function.update_self] using (G.contDiff_u j).add
        ((contDiff_linear_inner y_i (xStar j) (ε * (Metric.diam (G.X j))⁻¹ * ‖y_i‖⁻¹)).comp
          (contDiff_coord_proj j))
    · simpa [Function.update_of_ne hji] using G.contDiff_u j
@[simp] theorem collapseGameTwo_X (G : ContinuousGame N E) (xStar : PiLp 2 E) (i : Fin N)
    (y_i : E i) (ε : ℝ) : (collapseGameTwo G xStar i y_i ε).X = G.X := by rfl
@[simp] theorem collapseGameTwo_u_self (G : ContinuousGame N E) (xStar : PiLp 2 E) (i : Fin N)
    (y_i : E i) (ε : ℝ) (x : PiLp 2 E) : (collapseGameTwo G xStar i y_i ε).u i x =
      G.u i x + ε * (Metric.diam (G.X i))⁻¹ * ‖y_i‖⁻¹ * ⟪y_i, x i - xStar i⟫_ℝ := by
  simp [collapseGameTwo]
@[simp] theorem collapseGameTwo_u_ne (G : ContinuousGame N E) (xStar : PiLp 2 E) {i j : Fin N}
    (hji : j ≠ i) (y_i : E i) (ε : ℝ) (x : PiLp 2 E) :
    (collapseGameTwo G xStar i y_i ε).u j x = G.u j x := by simp [collapseGameTwo, hji]

private lemma pos_norm_and_diam_of_inner_pos {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {X : Set F} (hX : Bornology.IsBounded X) {p x y : F}
    (hp : p ∈ X) (hx : x ∈ X) (hy : 0 < ⟪y, p - x⟫_ℝ) : 0 < ‖y‖ ∧ 0 < Metric.diam X :=
  ⟨norm_pos_iff.2 (by rintro rfl; rw [inner_zero_left] at hy; exact lt_irrefl 0 hy),
    (dist_pos.2 (by
      intro h; rw [h, sub_self, inner_zero_right] at hy; exact lt_irrefl 0 hy)).trans_le
      (Metric.dist_le_diam_of_mem hX hp hx)⟩

/-- `collapseGameTwo` has uniform payoff distance at most `ε` when `0 < ⟪y_i, p_i - x*⟫`. -/
theorem uniformGameDist_collapseGameTwo {G : ContinuousGame N E} {xStar : PiLp 2 E}
    (hxStar : xStar ∈ G.feasibleSet) {i : Fin N} {p_i : E i} (hp_mem : p_i ∈ G.X i)
    {y_i : E i} (hy : 0 < ⟪y_i, p_i - xStar i⟫_ℝ) {ε : ℝ} (hε : 0 < ε) :
    G.uniformGameDist (collapseGameTwo G xStar i y_i ε) ≤ ε := by
  obtain ⟨hy_pos, hdiam_pos⟩ :=
    pos_norm_and_diam_of_inner_pos (G.isCompact_X i).isBounded hp_mem (hxStar i) hy
  refine G.uniformGameDist_le_of_forall hε.le fun j x hx ↦ ?_; by_cases hji : j = i
  · subst hji; let c : ℝ := ε * (Metric.diam (G.X j))⁻¹ * ‖y_i‖⁻¹
    have hc_pos : 0 < c := by positivity
    rw [show |G.u j x - (collapseGameTwo G xStar j y_i ε).u j x| = c * |⟪y_i, x j - xStar j⟫_ℝ|
      from by
        rw [show G.u j x - (collapseGameTwo G xStar j y_i ε).u j x = -(c * ⟪y_i, x j - xStar j⟫_ℝ)
          from by simp [c], abs_neg, abs_mul, abs_of_pos hc_pos]]
    have hle_diam : ‖x j - xStar j‖ ≤ Metric.diam (G.X j) := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem (G.isCompact_X j).isBounded (hx j) (hxStar j)
    calc c * |⟪y_i, x j - xStar j⟫_ℝ| ≤ c * (‖y_i‖ * Metric.diam (G.X j)) :=
          mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm y_i _).trans
            (mul_le_mul_of_nonneg_left hle_diam hy_pos.le)) hc_pos.le
      _ = ε := by dsimp only [c]; field_simp
  · rw [collapseGameTwo_u_ne G xStar hji, sub_self, abs_zero]; exact hε.le

/-- When `⟪G.payField xStar, x - xStar⟫_ℝ = 0` on `G.feasibleSet`, `xStar` is not a local Nash
equilibrium of `collapseGameTwo G xStar i y_i ε` whenever `0 < ⟪y_i, p_i - xStar i⟫_ℝ`. -/
theorem not_isLocalNashEquilibrium_collapseGameTwo {G : ContinuousGame N E} {xStar : PiLp 2 E}
    (hxStar : xStar ∈ G.feasibleSet)
    (hvi : ∀ x ∈ G.feasibleSet, ⟪G.payField xStar, x - xStar⟫_ℝ = 0) {i : Fin N} {p_i : E i}
    (hp_mem : p_i ∈ G.X i) {y_i : E i} (hy : 0 < ⟪y_i, p_i - xStar i⟫_ℝ) {ε : ℝ} (hε : 0 < ε) :
    ¬ (collapseGameTwo G xStar i y_i ε).IsLocalNashEquilibrium xStar := by
  obtain ⟨hy_pos, hdiam_pos⟩ :=
    pos_norm_and_diam_of_inner_pos (G.isCompact_X i).isBounded hp_mem (hxStar i) hy
  intro hlne
  have hle := ((collapseGameTwo G xStar i y_i ε).isStampacchiaVI_iff_coord xStar).1
    hlne.isStampacchiaVI |>.2 i p_i hp_mem
  let c : ℝ := ε * (Metric.diam (G.X i))⁻¹ * ‖y_i‖⁻¹; have hc_pos : 0 < c := by positivity
  let φ : E i → ℝ := fun z ↦ c * ⟪y_i, z - xStar i⟫_ℝ
  have hpf := congrArg (fun f : PiLp 2 E ↦ f i) (G.payField_update
    (collapseGameTwo G xStar i y_i ε) i φ (contDiff_linear_inner y_i (xStar i) c) rfl xStar)
  rw [PiLp.add_apply, (collapseGameTwo G xStar i y_i ε).payField_apply, G.payField_apply] at hpf
  change (collapseGameTwo G xStar i y_i ε).payFieldCoord i xStar =
    G.payFieldCoord i xStar + (PiLp.single 2 i (gradient φ (xStar i))) i at hpf
  rw [PiLp.ofLp_single, Pi.single_eq_same,
    (hasGradientAt_linear_inner y_i (xStar i) (xStar i) c).gradient] at hpf
  have horig : ⟪G.payFieldCoord i xStar, p_i - xStar i⟫_ℝ = 0 := by
    have hupd := hvi (updateProfile xStar i p_i) (G.updateProfile_mem_feasibleSet hxStar hp_mem)
    rwa [updateProfile_sub_eq_single, inner_piLp_single, G.payField_apply] at hupd
  rw [hpf, inner_add_left, inner_smul_left, horig, zero_add] at hle
  simp only [starRingEnd_apply, star_trivial] at hle; linarith [mul_pos hc_pos hy]

/-- `collapseGameTwo` preserves `IsIndividuallyConcave`. -/
theorem isIndividuallyConcave_collapseGameTwo {G : ContinuousGame N E}
    (hconc : G.IsIndividuallyConcave) (xStar : PiLp 2 E) (i : Fin N) (y_i : E i) (ε : ℝ) :
    (collapseGameTwo G xStar i y_i ε).IsIndividuallyConcave := by
  let φ : E i → ℝ := fun z ↦ ε * (Metric.diam (G.X i))⁻¹ * ‖y_i‖⁻¹ * ⟪y_i, z - xStar i⟫_ℝ
  refine isIndividuallyConcave_update G (collapseGameTwo G xStar i y_i ε) rfl i φ rfl
    ⟨G.convex_X i, fun a _ b _ s t hs ht hst ↦ ?_⟩ hconc
  simp only [φ, smul_eq_mul]
  rw [show (s • a + t • b) - xStar i = s • (a - xStar i) + t • (b - xStar i) from by
    calc (s • a + t • b) - xStar i = (s • a + t • b) - (s + t) • xStar i := by rw [hst, one_smul]
      _ = s • (a - xStar i) + t • (b - xStar i) := by module,
    inner_add_right, inner_smul_right, inner_smul_right]; linarith

/-- Instability of local Nash equilibria under uniform payoff perturbations. -/
theorem exists_uniformGameDist_lt_not_isLocalNashEquilibrium (G : ContinuousGame N E)
    {xStar : PiLp 2 E} (hlne : G.IsLocalNashEquilibrium xStar)
    (h_nontriv : ∃ i : Fin N, ∃ p_i ∈ G.X i, p_i ≠ xStar i) {ε : ℝ} (hε : 0 < ε) :
    ∃ G' : ContinuousGame N E, G'.X = G.X ∧ G.uniformGameDist G' < ε ∧
      (G.IsIndividuallyConcave → G'.IsIndividuallyConcave) ∧ ¬ G'.IsLocalNashEquilibrium xStar := by
  have hvi := hlne.isStampacchiaVI
  by_cases hstrict : ∃ x ∈ G.feasibleSet, ⟪G.payField xStar, x - xStar⟫_ℝ < 0
  · obtain ⟨x, hx, hlt⟩ := hstrict; rw [PiLp.inner_apply] at hlt
    obtain ⟨i, _, hi⟩ : ∃ i ∈ (Finset.univ : Finset (Fin N)),
        ⟪G.payFieldCoord i xStar, x i - xStar i⟫_ℝ < 0 := by
      by_contra hnot; push Not at hnot
      have hsum : 0 ≤ ∑ i : Fin N, ⟪(G.payField xStar).ofLp i, (x - xStar).ofLp i⟫_ℝ :=
        Finset.sum_nonneg fun i hi ↦ by
          change 0 ≤ ⟪G.payField xStar i, (x - xStar) i⟫_ℝ
          rw [G.payField_apply, PiLp.sub_apply]; exact hnot i hi
      linarith
    exact ⟨collapseGameOne G xStar i (ε / 2), collapseGameOne_X G xStar i (ε / 2),
      by rw [uniformGameDist_collapseGameOne hvi i (half_pos hε)]; exact half_lt_self hε,
      fun hconc ↦ isIndividuallyConcave_collapseGameOne hconc xStar i (half_pos hε).le,
      not_isLocalNashEquilibrium_collapseGameOne (hx i) hi (half_pos hε)⟩
  · push Not at hstrict; obtain ⟨i, p_i, hp_mem, hp_ne⟩ := h_nontriv; let y_i : E i := p_i - xStar i
    have hy_pos : 0 < ⟪y_i, p_i - xStar i⟫_ℝ := by
      rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hp_ne))
    exact ⟨collapseGameTwo G xStar i y_i (ε / 2), collapseGameTwo_X G xStar i y_i (ε / 2),
      (uniformGameDist_collapseGameTwo hlne.mem_feasibleSet hp_mem hy_pos
        (half_pos hε)).trans_lt (half_lt_self hε),
      fun hconc ↦ isIndividuallyConcave_collapseGameTwo hconc xStar i y_i (ε / 2),
      not_isLocalNashEquilibrium_collapseGameTwo hlne.mem_feasibleSet
        (fun x hx ↦ le_antisymm (hvi.2 x hx) (hstrict x hx)) hp_mem hy_pos (half_pos hε)⟩

end UniformDistanceAndInstability

end Papers.arxiv_2512_08138
