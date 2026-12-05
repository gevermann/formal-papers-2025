module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miha Rot, Žiga Vaupotič, Andrej
   Kolar-Požun, Gregor Kosec, "Adaptive hyperviscosity stabilisation for the RBF-FD method in
   solving advection-dominated transport equations", arXiv:2510.18772,
   https://arxiv.org/abs/2510.18772, DOI: https://doi.org/10.1016/j.jcp.2026.114828. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.ErrorBounds
public import Papers.arxiv_2510_18772.SpatialDiscretization

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# RBF-FD Trial Space, Global Voronoi PHS Error Bounds, and Proposition 1 Repair

Formalization under standard Lean axioms of the global Voronoi-blended RBF-FD trial space $V_h$,
the global interpolation operator $I_h$, and the full- and reduced-augmentation local Voronoi
$\Delta^\alpha(I_h u - u)$ error estimates and two-seminorm repair for Appendix A Proposition 1 of
Miha Rot, Žiga Vaupotič, Andrej Kolar-Požun, and Gregor Kosec, *Adaptive hyperviscosity
stabilisation for the RBF-FD method in solving advection-dominated transport equations*
(`arXiv:2510.18772`). Concrete genuine-carrier counterexamples for Voronoi-cell locality and
$u$-independent single-seminorm bounds live in
`Papers.«arxiv-2510.18772».PropositionOneCounterexamples`.

## Main declarations

- `rbffdTrialFunction`, `rbffdTrialSpace`, `mem_rbffdTrialSpace_iff_exists_rbffdTrialFunction`,
  `rbffdTrialFunction_node`, `globalPhsInterp_eq_self_of_mem_rbffdTrialSpace`.
- `nearestNode_eq_of_mem_openVoronoiCell`, `eventuallyEq_globalPhsInterp_of_mem_openVoronoiCell`,
  `contDiffAt_globalPhsInterp_of_mem_openVoronoiCell`,
  `iteratedLaplacian_globalPhsInterp_sub_eq_of_mem_openVoronoiCell`,
  `iteratedLaplacian_rbffdTrialFunction_node_eq_mulVec`,
  `iteratedLaplacian_globalPhsInterp_node_eq_mulVec`.
- `isUnit_phsSaddleMatrix_comp_equiv`, `phsNodalInterpolant_comp_equiv`,
  `polyharmonicInterpolant_comp_equiv`, `phsCardinalBasis_comp_equiv`.
- `abs_iteratedLaplacian_globalPhsInterp_sub_le_of_le`,
  `iteratedLaplacian_globalPhsInterp_splitting`,
  `abs_iteratedLaplacian_globalPhsInterp_sub_le_of_lt`,
  `exists_const_iteratedLaplacian_globalPhsInterp_sub_le_of_ne_zero`.

## Source correspondence

- `adaptiveHyperviscosity.tex` (`arXiv:2510.18772`):
  `\label{eq:lwu}` and global cardinal blending (lines 151–201); Subsection 3.2, $V_h$, $I_h$, and
  `\label{eq:errorEst}` (lines 398–406); Appendix A Proposition 1 (`\label{eq:invers_inequality}`,
  `\label{eq:splitting}`, lines 678–719).
-/

public section

namespace Papers.arxiv_2510_18772

open Set Filter Function MeasureTheory TopologicalSpace Laplacian InnerProductSpace RadialBasis
open scoped InnerProductSpace Topology ENNReal Matrix

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### RBF-FD Trial Space $V_h$, Projector Idempotence, and Open Voronoi $\Delta^\alpha$ Bridge -/

section TrialSpaceAndVoronoiBridge

/-- Global RBF-FD trial function $u_h(z) = \sum_{i \in \nu} \Psi_i(z) v_i$. -/
noncomputable def rbffdTrialFunction (d ℓ deg : ℕ) {ν : Type*} [Fintype ν] [DecidableEq ν]
    (X : ν → EuclideanSpace ℝ (Fin d)) (S : ν → Finset ν) (σ : EuclideanSpace ℝ (Fin d) → ν)
    (v : ν → ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : ν, globalPhsCardinal d ℓ deg X S σ i z * v i

theorem rbffdTrialFunction_def (d ℓ deg : ℕ) {ν : Type*} [Fintype ν] [DecidableEq ν]
    (X : ν → EuclideanSpace ℝ (Fin d)) (S : ν → Finset ν) (σ : EuclideanSpace ℝ (Fin d) → ν)
    (v : ν → ℝ) : rbffdTrialFunction d ℓ deg X S σ v =
      fun z ↦ ∑ i : ν, globalPhsCardinal d ℓ deg X S σ i z * v i := by rfl

@[simp, grind =]
theorem rbffdTrialFunction_apply (d ℓ deg : ℕ) {ν : Type*} [Fintype ν] [DecidableEq ν]
    (X : ν → EuclideanSpace ℝ (Fin d)) (S : ν → Finset ν) (σ : EuclideanSpace ℝ (Fin d) → ν)
    (v : ν → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    rbffdTrialFunction d ℓ deg X S σ v z = ∑ i : ν, globalPhsCardinal d ℓ deg X S σ i z * v i := by
  rfl

/-- Zero nodal degrees of freedom produce the identically zero trial function. -/
theorem rbffdTrialFunction_zero (d ℓ deg : ℕ) {ν : Type*} [Fintype ν] [DecidableEq ν]
    (X : ν → EuclideanSpace ℝ (Fin d)) (S : ν → Finset ν) (σ : EuclideanSpace ℝ (Fin d) → ν) :
    rbffdTrialFunction d ℓ deg X S σ 0 = 0 := by ext z; simp [rbffdTrialFunction_apply]

/-- Additivity of `rbffdTrialFunction` in the nodal degree-of-freedom vector. -/
theorem rbffdTrialFunction_add (d ℓ deg : ℕ) {ν : Type*} [Fintype ν] [DecidableEq ν]
    (X : ν → EuclideanSpace ℝ (Fin d)) (S : ν → Finset ν) (σ : EuclideanSpace ℝ (Fin d) → ν)
    (u v : ν → ℝ) : rbffdTrialFunction d ℓ deg X S σ (u + v) =
      rbffdTrialFunction d ℓ deg X S σ u + rbffdTrialFunction d ℓ deg X S σ v := by
  ext z; simp [rbffdTrialFunction_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `rbffdTrialFunction` in the nodal degree-of-freedom vector. -/
theorem rbffdTrialFunction_smul (d ℓ deg : ℕ) {ν : Type*} [Fintype ν] [DecidableEq ν]
    (X : ν → EuclideanSpace ℝ (Fin d)) (S : ν → Finset ν) (σ : EuclideanSpace ℝ (Fin d) → ν)
    (c : ℝ) (v : ν → ℝ) :
    rbffdTrialFunction d ℓ deg X S σ (c • v) = c • rbffdTrialFunction d ℓ deg X S σ v := by
  ext z; simp only [rbffdTrialFunction_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Global Voronoi-blended RBF-FD trial subspace $V_h = \mathrm{span}_{\mathbb{R}}\{\Psi_i\}$. -/
noncomputable def rbffdTrialSpace (d ℓ deg : ℕ) {ν : Type*} [DecidableEq ν]
    (X : ν → EuclideanSpace ℝ (Fin d)) (S : ν → Finset ν) (σ : EuclideanSpace ℝ (Fin d) → ν) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) :=
  Submodule.span ℝ (Set.range (globalPhsCardinal d ℓ deg X S σ))

theorem rbffdTrialSpace_def (d ℓ deg : ℕ) {ν : Type*} [DecidableEq ν]
    (X : ν → EuclideanSpace ℝ (Fin d)) (S : ν → Finset ν) (σ : EuclideanSpace ℝ (Fin d) → ν) :
    rbffdTrialSpace d ℓ deg X S σ =
      Submodule.span ℝ (Set.range (globalPhsCardinal d ℓ deg X S σ)) := by rfl

/-- Every global cardinal function $\Psi_i$ belongs to `rbffdTrialSpace`. -/
theorem globalPhsCardinal_mem_rbffdTrialSpace (d ℓ deg : ℕ) {ν : Type*} [DecidableEq ν]
    (X : ν → EuclideanSpace ℝ (Fin d)) (S : ν → Finset ν) (σ : EuclideanSpace ℝ (Fin d) → ν)
    (i : ν) : globalPhsCardinal d ℓ deg X S σ i ∈ rbffdTrialSpace d ℓ deg X S σ :=
  Submodule.subset_span ⟨i, rfl⟩

/-- Every nodal expansion `rbffdTrialFunction d ℓ deg X S σ v` belongs to `rbffdTrialSpace`. -/
theorem rbffdTrialFunction_mem_rbffdTrialSpace (d ℓ deg : ℕ) {ν : Type*} [Fintype ν]
    [DecidableEq ν] (X : ν → EuclideanSpace ℝ (Fin d)) (S : ν → Finset ν)
    (σ : EuclideanSpace ℝ (Fin d) → ν) (v : ν → ℝ) :
    rbffdTrialFunction d ℓ deg X S σ v ∈ rbffdTrialSpace d ℓ deg X S σ := by
  rw [show rbffdTrialFunction d ℓ deg X S σ v = ∑ i : ν, v i • globalPhsCardinal d ℓ deg X S σ i by
    ext z; simp [rbffdTrialFunction_apply, Finset.sum_apply, mul_comm]]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ (v i) (globalPhsCardinal_mem_rbffdTrialSpace d ℓ deg X S σ i)

/-- Characterization of `rbffdTrialSpace` on finite node sets via `rbffdTrialFunction`. -/
theorem mem_rbffdTrialSpace_iff_exists_rbffdTrialFunction (d ℓ deg : ℕ) {ν : Type*} [Fintype ν]
    [DecidableEq ν] (X : ν → EuclideanSpace ℝ (Fin d)) (S : ν → Finset ν)
    (σ : EuclideanSpace ℝ (Fin d) → ν) {w : EuclideanSpace ℝ (Fin d) → ℝ} :
    w ∈ rbffdTrialSpace d ℓ deg X S σ ↔ ∃ v : ν → ℝ, rbffdTrialFunction d ℓ deg X S σ v = w := by
  refine ⟨fun hw ↦ ?_, fun ⟨v, hv⟩ ↦ hv ▸ rbffdTrialFunction_mem_rbffdTrialSpace d ℓ deg X S σ v⟩
  rw [rbffdTrialSpace_def] at hw; induction hw using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨i, rfl⟩ := hu
    exact ⟨Pi.single i 1, funext fun z ↦ by simp [rbffdTrialFunction_apply, Pi.single_apply]⟩
  | zero => exact ⟨0, rbffdTrialFunction_zero d ℓ deg X S σ⟩
  | add _ _ _ _ h₁ h₂ =>
    rcases h₁ with ⟨v₁, rfl⟩; rcases h₂ with ⟨v₂, rfl⟩
    exact ⟨v₁ + v₂, rbffdTrialFunction_add d ℓ deg X S σ v₁ v₂⟩
  | smul c _ _ h₁ =>
    rcases h₁ with ⟨v, rfl⟩; exact ⟨c • v, rbffdTrialFunction_smul d ℓ deg X S σ c v⟩

/-- `globalPhsInterp` coincides with `rbffdTrialFunction` on sampled nodal values. -/
theorem globalPhsInterp_eq_rbffdTrialFunction (d ℓ deg : ℕ) {ν : Type*} [Fintype ν]
    [DecidableEq ν] (X : ν → EuclideanSpace ℝ (Fin d)) (S : ν → Finset ν)
    (σ : EuclideanSpace ℝ (Fin d) → ν) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    globalPhsInterp d ℓ deg X S σ f = rbffdTrialFunction d ℓ deg X S σ (fun i ↦ f (X i)) := by
  ext z; rw [globalPhsInterp_def, rbffdTrialFunction_apply]

/-- `globalPhsInterp` maps every function into `rbffdTrialSpace`. -/
theorem globalPhsInterp_mem_rbffdTrialSpace (d ℓ deg : ℕ) {ν : Type*} [Fintype ν] [DecidableEq ν]
    (X : ν → EuclideanSpace ℝ (Fin d)) (S : ν → Finset ν) (σ : EuclideanSpace ℝ (Fin d) → ν)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    globalPhsInterp d ℓ deg X S σ f ∈ rbffdTrialSpace d ℓ deg X S σ :=
  globalPhsInterp_eq_rbffdTrialFunction d ℓ deg X S σ f ▸
    rbffdTrialFunction_mem_rbffdTrialSpace d ℓ deg X S σ _

/-- Exact nodal evaluation $u_h(X_j) = v_j$ of `rbffdTrialFunction`. -/
theorem rbffdTrialFunction_node {d ℓ deg : ℕ} {ν : Type*} [Fintype ν] [DecidableEq ν]
    {X : ν → EuclideanSpace ℝ (Fin d)} {S : ν → Finset ν} {σ : EuclideanSpace ℝ (Fin d) → ν}
    {j : ν} (hσ : σ (X j) = j) (hj : j ∈ S j)
    (hunit : IsUnit (phsSaddleMatrix d ℓ deg (fun r : S j ↦ X r.1))) (v : ν → ℝ) :
    rbffdTrialFunction d ℓ deg X S σ v (X j) = v j := by
  rw [rbffdTrialFunction_apply]; simp [globalPhsCardinal_node hσ hj hunit]

/-- **Projector idempotence of $I_h$ on $V_h$**: every $w \in V_h$ satisfies $I_h w = w$. -/
theorem globalPhsInterp_eq_self_of_mem_rbffdTrialSpace {d ℓ deg : ℕ} {ν : Type*} [Fintype ν]
    [DecidableEq ν] {X : ν → EuclideanSpace ℝ (Fin d)} {S : ν → Finset ν}
    {σ : EuclideanSpace ℝ (Fin d) → ν} (hσ : ∀ j, σ (X j) = j) (hS : ∀ j, j ∈ S j)
    (hunit : ∀ j, IsUnit (phsSaddleMatrix d ℓ deg (fun r : S j ↦ X r.1)))
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : w ∈ rbffdTrialSpace d ℓ deg X S σ) :
    globalPhsInterp d ℓ deg X S σ w = w := by
  obtain ⟨v, rfl⟩ := (mem_rbffdTrialSpace_iff_exists_rbffdTrialFunction d ℓ deg X S σ).mp hw
  rw [globalPhsInterp_eq_rbffdTrialFunction]
  congr 1; ext j; exact rbffdTrialFunction_node (hσ j) (hS j) (hunit j) v

/-- On the open Voronoi cell of `X c`, `nearestNode X` uniquely selects `c`. -/
theorem nearestNode_eq_of_mem_openVoronoiCell {d : ℕ} {ν : Type*} [Fintype ν] [Nonempty ν]
    {X : ν → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X) {c : ν}
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ Metric.openVoronoiCell (Set.range X) (X c)) :
    nearestNode X z = c := by
  by_contra hne
  have hlt := Metric.mem_openVoronoiCell_iff.mp hz (X (nearestNode X z)) ⟨_, rfl⟩ (hX.ne hne)
  rw [dist_eq_norm, dist_eq_norm] at hlt
  exact lt_irrefl _ (hlt.trans_le (norm_sub_nearestNode_le X z c))

/-- Around any point `x` in `Metric.openVoronoiCell (Set.range X) (X c)`, `globalPhsInterp` agrees
in `𝓝 x` with the local stencil `polyharmonicInterpolant` on `S c`. -/
theorem eventuallyEq_globalPhsInterp_of_mem_openVoronoiCell (d ℓ deg : ℕ) {ν : Type*} [Fintype ν]
    [Nonempty ν] [DecidableEq ν] {X : ν → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (S : ν → Finset ν) (f : EuclideanSpace ℝ (Fin d) → ℝ) {c : ν}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.openVoronoiCell (Set.range X) (X c)) :
    globalPhsInterp d ℓ deg X S (nearestNode X) f =ᶠ[𝓝 x]
      polyharmonicInterpolant d ℓ deg (fun r : S c ↦ X r.1) f := by
  filter_upwards [(Metric.isOpen_openVoronoiCell_of_finite (Set.finite_range X) (X c)).mem_nhds hx]
    with z hz
  exact globalPhsInterp_eq_polyharmonicInterpolant_of_sigma_eq X S f
    (nearestNode_eq_of_mem_openVoronoiCell hX hz)

/-- **Interior Voronoi $C^{k-1}$ smoothness of $I_h f$** for odd PHS order `k`. -/
theorem contDiffAt_globalPhsInterp_of_mem_openVoronoiCell {d k deg : ℕ} {ν : Type*} [Fintype ν]
    [Nonempty ν] [DecidableEq ν] (hk : Odd k) {X : ν → EuclideanSpace ℝ (Fin d)}
    (hX : Function.Injective X) (S : ν → Finset ν) (f : EuclideanSpace ℝ (Fin d) → ℝ) {c : ν}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.openVoronoiCell (Set.range X) (X c)) :
    ContDiffAt ℝ (k - 1 : ℕ) (globalPhsInterp d k deg X S (nearestNode X) f) x :=
  (contDiff_polyharmonicInterpolant_of_odd hk (fun r : S c ↦ X r.1) f).contDiffAt
    |>.congr_of_eventuallyEq (eventuallyEq_globalPhsInterp_of_mem_openVoronoiCell d k deg hX S f hx)

/-- On `Metric.openVoronoiCell (Set.range X) (X c)`, $\Delta^\alpha(I_h f - f)$ coincides pointwise
with the local stencil PHS error on `S c`. -/
theorem iteratedLaplacian_globalPhsInterp_sub_eq_of_mem_openVoronoiCell (d ℓ deg α : ℕ)
    {ν : Type*} [Fintype ν] [Nonempty ν] [DecidableEq ν] {X : ν → EuclideanSpace ℝ (Fin d)}
    (hX : Function.Injective X) (S : ν → Finset ν) (f : EuclideanSpace ℝ (Fin d) → ℝ) {c : ν}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.openVoronoiCell (Set.range X) (X c)) :
    iteratedLaplacian α (globalPhsInterp d ℓ deg X S (nearestNode X) f - f) x =
      iteratedLaplacian α (polyharmonicInterpolant d ℓ deg (fun r : S c ↦ X r.1) f - f) x :=
  (iteratedLaplacian_congr_nhds α
    ((eventuallyEq_globalPhsInterp_of_mem_openVoronoiCell d ℓ deg hX S f hx).sub
      EventuallyEq.rfl)).eq_of_nhds

private lemma iterLap_finsetSum_mul {d α : ℕ} {ι : Type*} (s : Finset ι) {g : ι → Euc d → ℝ}
    (c : ι → ℝ) {x : Euc d} (hg : ∀ i ∈ s, ContDiffAt ℝ (2 * α : ℕ) (g i) x) :
    iteratedLaplacian α (fun z ↦ ∑ i ∈ s, g i z * c i) x =
      ∑ i ∈ s, iteratedLaplacian α (g i) x * c i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, show (fun z : Euc d ↦ ∑ i ∈ (∅ : Finset ι), g i z * c i) = 0 by ext; simp]
    simp [iteratedLaplacian_zero_fun]
  | insert a t ha ih =>
    have ha_cd := hg a (Finset.mem_insert_self a t)
    have ha_smul : ContDiffAt ℝ (2 * α : ℕ) (c a • g a) x := ha_cd.const_smul (c a)
    have ht_cd : ContDiffAt ℝ (2 * α : ℕ) (fun z ↦ ∑ i ∈ t, g i z * c i) x :=
      ContDiffAt.sum fun i hi ↦ (hg i (Finset.mem_insert_of_mem hi)).mul contDiffAt_const
    rw [show (fun z ↦ ∑ i ∈ insert a t, g i z * c i) =
        c a • g a + fun z ↦ ∑ i ∈ t, g i z * c i by ext z; simp [Finset.sum_insert ha, mul_comm],
      (iteratedLaplacian_add_nhds (m := α) ha_smul ht_cd).eq_of_nhds, Pi.add_apply,
      (iteratedLaplacian_smul_nhds (m := α) (c a) ha_cd).eq_of_nhds,
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi),
      Finset.sum_insert ha, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- **Nodal $\Delta^\alpha$ matrix-vector identity for trial functions** at node $X_j$. -/
theorem iteratedLaplacian_rbffdTrialFunction_node_eq_mulVec {d k deg α : ℕ} {ν : Type*} [Fintype ν]
    [Nonempty ν] [DecidableEq ν] (hk : Odd k) (hαk : 2 * α < k)
    {X : ν → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X) (S : ν → Finset ν)
    (v : ν → ℝ) (j : ν) :
    iteratedLaplacian α (rbffdTrialFunction d k deg X S (nearestNode X) v) (X j) =
      (rbffdMatrix d k deg X S (nearestNode X) (iteratedLaplacian α) *ᵥ v) j := by
  have h2α : 2 * α ≤ k - 1 := by omega
  have hcd : ∀ i : ν, ContDiffAt ℝ (2 * α : ℕ)
      (globalPhsCardinal d k deg X S (nearestNode X) i) (X j) := fun i ↦ by
    refine ContDiffAt.congr_of_eventuallyEq ?_ (eventuallyEq_globalPhsCardinal_nhds_node
      d k deg X S (eventuallyEq_nearestNode_of_injective hX j) i)
    split_ifs with hi
    · exact ((contDiff_phsCardinalBasis_of_odd hk (fun r : S j ↦ X r.1) ⟨i, hi⟩).of_le
        (m := (2 * α : ℕ)) (by exact_mod_cast h2α)).contDiffAt
    · exact contDiffAt_const
  rw [rbffdTrialFunction_def, iterLap_finsetSum_mul Finset.univ v (fun i _ ↦ hcd i)]
  simp [Matrix.mulVec, dotProduct]

/-- **Nodal $\Delta^\alpha$ matrix-vector identity for `globalPhsInterp`** at node $X_j$. -/
theorem iteratedLaplacian_globalPhsInterp_node_eq_mulVec {d k deg α : ℕ} {ν : Type*} [Fintype ν]
    [Nonempty ν] [DecidableEq ν] (hk : Odd k) (hαk : 2 * α < k)
    {X : ν → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X) (S : ν → Finset ν)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (j : ν) :
    iteratedLaplacian α (globalPhsInterp d k deg X S (nearestNode X) f) (X j) =
      (rbffdMatrix d k deg X S (nearestNode X) (iteratedLaplacian α) *ᵥ fun i ↦ f (X i)) j := by
  rw [globalPhsInterp_eq_rbffdTrialFunction]
  exact iteratedLaplacian_rbffdTrialFunction_node_eq_mulVec hk hαk hX S (fun i ↦ f (X i)) j

end TrialSpaceAndVoronoiBridge

/-! ### Local Voronoi $\Delta^\alpha(I_h u - u)$ Error Bounds under Full and Reduced Augmentation -/

section LocalVoronoiBounds

/-- Nonsingularity of `phsSaddleMatrix` is invariant under bijective stencil reindexing. -/
theorem isUnit_phsSaddleMatrix_comp_equiv {d ℓ deg : ℕ} {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι) (x : ι → EuclideanSpace ℝ (Fin d)) :
    IsUnit (phsSaddleMatrix d ℓ deg (x ∘ e)) ↔ IsUnit (phsSaddleMatrix d ℓ deg x) := by
  let σ := Equiv.sumCongr e (Equiv.refl (MvPolynomial.PrincipalLattice d deg))
  have hsub : phsSaddleMatrix d ℓ deg (x ∘ e) = (phsSaddleMatrix d ℓ deg x).submatrix σ σ := by
    ext s₁ s₂; cases s₁ <;> cases s₂ <;> rfl
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, hsub,
    Matrix.det_submatrix_equiv_self]

/-- Nodal PHS interpolation is invariant under bijective stencil reindexing. -/
theorem phsNodalInterpolant_comp_equiv {d ℓ deg : ℕ} {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι) {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (phsSaddleMatrix d ℓ deg x)) (u : ι → ℝ) :
    phsNodalInterpolant d ℓ deg (x ∘ e) (u ∘ e) = phsNodalInterpolant d ℓ deg x u := by
  have hunit' : IsUnit (phsSaddleMatrix d ℓ deg (x ∘ e)) :=
    (isUnit_phsSaddleMatrix_comp_equiv e x).mpr hunit
  let c : ι → ℝ := fun i ↦ phsNodalCoeffs d ℓ deg x u (Sum.inl i)
  let a : MvPolynomial.PrincipalLattice d deg → ℝ :=
    fun β ↦ phsNodalCoeffs d ℓ deg x u (Sum.inr β)
  have hsol := phsSaddleMatrix_mulVec_phsNodalCoeffs hunit u
  rw [show phsNodalCoeffs d ℓ deg x u = Sum.elim c a by ext s; cases s <;> rfl,
    phsSaddleMatrix_mulVec_iff] at hsol
  have hsol' : phsSaddleMatrix d ℓ deg (x ∘ e) *ᵥ Sum.elim (c ∘ e) a = Sum.elim (u ∘ e) 0 := by
    rw [phsSaddleMatrix_mulVec_iff]; refine ⟨fun r ↦ ?_, fun β ↦ ?_⟩
    · dsimp only [Function.comp_apply]
      rw [Equiv.sum_comp e (fun j ↦ c j * polyharmonicKernel ℓ (x (e r)) (x j))]; exact hsol.1 (e r)
    · dsimp only [Function.comp_apply]
      rw [Equiv.sum_comp e (fun j ↦ c j * euclideanMonomial d β.1 (x j))]; exact hsol.2 β
  ext z; rw [phsNodalInterpolant_def, phsNodalInterpolant_def,
    (phsNodalCoeffs_eq_of_mulVec_eq hunit' hsol').symm]
  simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, c, a]
  exact congrArg (· + _) (Equiv.sum_comp e fun i ↦
    phsNodalCoeffs d ℓ deg x u (Sum.inl i) * polyharmonicKernel ℓ z (x i))

/-- Pointwise PHS interpolation is invariant under bijective stencil reindexing. -/
theorem polyharmonicInterpolant_comp_equiv {d ℓ deg : ℕ} {ι ι' : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι) {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (phsSaddleMatrix d ℓ deg x)) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    polyharmonicInterpolant d ℓ deg (x ∘ e) f = polyharmonicInterpolant d ℓ deg x f := by
  ext z; rw [polyharmonicInterpolant_eq_phsNodalInterpolant,
    polyharmonicInterpolant_eq_phsNodalInterpolant]
  exact congrFun (phsNodalInterpolant_comp_equiv e hunit (fun i ↦ f (x i))) z

/-- Local PHS cardinal functions transform contravariantly under bijective stencil reindexing. -/
theorem phsCardinalBasis_comp_equiv {d ℓ deg : ℕ} {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι) {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (phsSaddleMatrix d ℓ deg x)) (r : ι') :
    phsCardinalBasis d ℓ deg (x ∘ e) r = phsCardinalBasis d ℓ deg x (e r) := by
  ext z; rw [phsCardinalBasis_eq_phsNodalInterpolant, phsCardinalBasis_eq_phsNodalInterpolant]
  have hsingle : (Pi.single r (1 : ℝ) : ι' → ℝ) = (Pi.single (e r) (1 : ℝ) : ι → ℝ) ∘ e := by
    ext s; simp [Pi.single_apply, e.apply_eq_iff_eq]
  rw [hsingle]; exact congrFun (phsNodalInterpolant_comp_equiv e hunit (Pi.single (e r) 1)) z

/-- **Full-augmentation global Voronoi $\Delta^\alpha$ error bound** ($2\alpha \le m$, $2\alpha < k$
odd) uniformly in $h$, $N$, and $u$. -/
theorem abs_iteratedLaplacian_globalPhsInterp_sub_le_of_le {d k m α : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hk : Odd k) (hαk : 2 * α < k) (hαm : 2 * α ≤ m)
    {xHat : ι → EuclideanSpace ℝ (Fin d)} (hunit : IsUnit (phsSaddleMatrix d k m xHat))
    {KHat : Set (EuclideanSpace ℝ (Fin d))} (hK_compact : IsCompact KHat) {R : ℝ} (hR : 0 < R)
    (hKR : ∀ y ∈ KHat, ‖y‖ < R) (hxR : ∀ i, ‖xHat i‖ < R) :
    ∃ C_high : ℝ, 0 ≤ C_high ∧ ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ν : Type*} [Fintype ν]
      [Nonempty ν] [DecidableEq ν] {X_h : ν → EuclideanSpace ℝ (Fin d)}, Function.Injective X_h →
      ∀ (S_h : ν → Finset ν) (c : ν) (e : S_h c ≃ ι) {h : ℝ}, 0 < h →
        (∀ r : S_h c, X_h r.1 = X_h c + h • xHat (e r)) →
        Metric.ball (X_h c) (h * R) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) →
        ∀ (u : TauCeti.Wkp volume Ω ⊤ (m + 1)) {f : EuclideanSpace ℝ (Fin d) → ℝ},
          ContDiffOn ℝ (m : ℕ) f Ω →
          (TauCeti.Wkp.value (m + 1) u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] f →
          ∀ x ∈ ((fun y ↦ X_h c + h • y) '' KHat) ∩ Metric.openVoronoiCell (Set.range X_h) (X_h c),
            |iteratedLaplacian α (globalPhsInterp d k m X_h S_h (nearestNode X_h) f - f) x| ≤
              C_high * h ^ (m + 1 - 2 * α) * ‖TauCeti.Wkp.iteratedGradient m u‖ := by
  obtain ⟨C_high, hC0, hC⟩ := abs_iteratedLaplacian_polyharmonicInterpolant_sub_le_of_le
    hk hαk hαm hunit hK_compact hR hKR hxR
  refine ⟨C_high, hC0, fun {Ω ν} _ _ _ {X_h} hX S_h c e {h} hh hsten hball u {f} hf hu x hx ↦ ?_⟩
  rw [iteratedLaplacian_globalPhsInterp_sub_eq_of_mem_openVoronoiCell d k m α hX S_h f hx.2,
    show (fun r : S_h c ↦ X_h r.1) = (fun i ↦ X_h c + h • xHat i) ∘ e from funext hsten,
    polyharmonicInterpolant_comp_equiv e
      ((isUnit_phsSaddleMatrix_homothety_iff hk hh.ne' (X_h c) xHat).mpr hunit) f]
  exact hC (X_h c) hh hball u hf hu x hx.1

/-- **Canonical higher-augmentation splitting for `globalPhsInterp`** on the open Voronoi cell of
`X c`. -/
theorem iteratedLaplacian_globalPhsInterp_splitting {d k m m' α : ℕ} {ν : Type*} [Fintype ν]
    [Nonempty ν] [DecidableEq ν] (hk : Odd k) (hαk : 2 * α < k)
    {X : ν → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X) (S S' : ν → Finset ν)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {c : ν} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.openVoronoiCell (Set.range X) (X c)) (hf : ContDiffAt ℝ (2 * α : ℕ) f x) :
    iteratedLaplacian α (globalPhsInterp d k m X S (nearestNode X) f - f) x =
      iteratedLaplacian α
        (globalPhsInterp d k m X S (nearestNode X) f -
          globalPhsInterp d k m' X S' (nearestNode X) f) x +
      iteratedLaplacian α (globalPhsInterp d k m' X S' (nearestNode X) f - f) x := by
  have hev₁ := eventuallyEq_globalPhsInterp_of_mem_openVoronoiCell d k m hX S f hx
  have hev₂ := eventuallyEq_globalPhsInterp_of_mem_openVoronoiCell d k m' hX S' f hx
  rw [iteratedLaplacian_globalPhsInterp_sub_eq_of_mem_openVoronoiCell d k m α hX S f hx,
    iteratedLaplacian_globalPhsInterp_sub_eq_of_mem_openVoronoiCell d k m' α hX S' f hx,
    (iteratedLaplacian_congr_nhds α (hev₁.sub hev₂)).eq_of_nhds]
  exact iteratedLaplacian_polyharmonicInterpolant_splitting hk hαk
    (fun r : S c ↦ X r.1) (fun r : S' c ↦ X r.1) hf

private lemma exists_aux_unisolvent_stencil_in_ball (d k degAux : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ xHatAux : MvPolynomial.PrincipalLattice d degAux → Euc d,
      IsUnit (phsSaddleMatrix d k degAux xHatAux) ∧ ∀ j, ‖xHatAux j‖ < R := by
  classical
  let ι' := MvPolynomial.PrincipalLattice d degAux
  let xHatAux : ι' → Euc d := fun β ↦
    (R / 2) • (EuclideanSpace.equiv (Fin d) ℝ).symm (MvPolynomial.refSimplexNode β)
  have hxR : ∀ β : ι', ‖xHatAux β‖ < R := fun β ↦ by
    let w := MvPolynomial.refSimplexNode β
    have hw0 := MvPolynomial.refSimplexNode_nonneg β
    have hw1 := MvPolynomial.sum_refSimplexNode_le_one β
    have hsq : ‖(EuclideanSpace.equiv (Fin d) ℝ).symm w‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ j : Fin d, ‖((EuclideanSpace.equiv (Fin d) ℝ).symm w) j‖ ^ 2
          = ∑ j : Fin d, (w j) ^ 2 := Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs]
        _ ≤ ∑ j : Fin d, w j := Finset.sum_le_sum fun j _ ↦ by
            nlinarith [hw0 j,
              (Finset.single_le_sum (fun i _ ↦ hw0 i) (Finset.mem_univ j)).trans hw1]
        _ ≤ 1 := hw1
    have hnorm1 : ‖(EuclideanSpace.equiv (Fin d) ℝ).symm w‖ ≤ 1 := by
      nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin d) ℝ).symm w)]
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ R / 2)]
    linarith [mul_le_of_le_one_right (by positivity : 0 ≤ R / 2) hnorm1]
  let Pmat : Matrix ι' ι' ℝ := polyEvalMatrix d degAux xHatAux
  have hP_unit : IsUnit Pmat := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    refine (LinearMap.ker_eq_bot (f := Matrix.mulVecLin Pmat)).mp ?_
    rw [Submodule.eq_bot_iff]; intro a ha; have ha0 : Pmat *ᵥ a = 0 := LinearMap.mem_ker.mp ha
    let as : ι' → ℝ := fun γ ↦ a γ * ∏ j : Fin d, (R / 2) ^ (γ.1 j)
    let Q : MvPolynomial (Fin d) ℝ :=
      ∑ γ : ι', MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm γ.1) (as γ)
    have hQ_mem : Q ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ degAux :=
      Submodule.sum_mem _ fun γ _ ↦ by
        rw [MvPolynomial.mem_restrictTotalDegree]
        refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; exact γ.2
    have hQ_eval : ∀ β : ι', MvPolynomial.eval (MvPolynomial.refSimplexNode β) Q = 0 := fun β ↦ by
      have hβ := congrFun ha0 β
      simp only [Matrix.mulVec, dotProduct, Pmat, polyEvalMatrix_apply, Pi.zero_apply] at hβ
      simp only [Q, map_sum, MvPolynomial.eval_monomial]; rw [← hβ]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      have hprod : (∏ j : Fin d, (R / 2) ^ (γ.1 j)) *
          (∏ j : Fin d, MvPolynomial.refSimplexNode β j ^ (Finsupp.equivFunOnFinite.symm γ.1) j) =
          euclideanMonomial d γ.1 (xHatAux β) := by
        rw [← Finset.prod_mul_distrib, euclideanMonomial_def]
        exact Finset.prod_congr rfl fun j _ ↦ by
          change (R / 2) ^ (γ.1 j) * MvPolynomial.refSimplexNode β j ^ (γ.1 j) =
            ((R / 2) * MvPolynomial.refSimplexNode β j) ^ (γ.1 j); rw [mul_pow]
      dsimp only [as]; rw [mul_assoc, hprod, mul_comm]
    have hQ0 : Q = 0 := by rw [MvPolynomial.eq_sum_simplicialRefLagrange hQ_mem]; simp [hQ_eval]
    ext γ₀; have hcoeff : Q.coeff (Finsupp.equivFunOnFinite.symm γ₀.1) = 0 := by rw [hQ0]; simp
    rw [MvPolynomial.coeff_sum] at hcoeff
    have hiff : ∀ γ : ι',
        (Finsupp.equivFunOnFinite.symm γ.1 = Finsupp.equivFunOnFinite.symm γ₀.1) ↔ γ = γ₀ :=
      fun γ ↦ by rw [Equiv.apply_eq_iff_eq, Subtype.ext_iff]
    have has0 : as γ₀ = 0 := by simpa [MvPolynomial.coeff_monomial, hiff] using hcoeff
    exact (mul_eq_zero.mp has0).resolve_right
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (by positivity))
  have hPt_unit : IsUnit Pmatᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hP_unit
  refine ⟨xHatAux, ?_, hxR⟩
  rw [← Matrix.mulVec_injective_iff_isUnit]
  refine (LinearMap.ker_eq_bot (f := Matrix.mulVecLin (phsSaddleMatrix d k degAux xHatAux))).mp ?_
  rw [Submodule.eq_bot_iff]; intro v hv
  have hv0 : phsSaddleMatrix d k degAux xHatAux *ᵥ v = 0 := LinearMap.mem_ker.mp hv
  let cv : ι' → ℝ := fun i ↦ v (Sum.inl i); let av : ι' → ℝ := fun α ↦ v (Sum.inr α)
  have hv_el : v = Sum.elim cv av := by ext s; cases s <;> rfl
  rw [hv_el, show (0 : ι' ⊕ ι' → ℝ) = Sum.elim (0 : ι' → ℝ) (0 : ι' → ℝ) by
      ext s; cases s <;> rfl, phsSaddleMatrix_mulVec_iff] at hv0
  have hcv0 : cv = 0 := Matrix.mulVec_injective_iff_isUnit.mpr hPt_unit (by
    rw [Matrix.mulVec_zero]; ext α
    simpa [Matrix.mulVec, dotProduct, Pmat, polyEvalMatrix_apply, mul_comm] using hv0.2 α)
  have hav0 : av = 0 := Matrix.mulVec_injective_iff_isUnit.mpr hP_unit (by
    rw [Matrix.mulVec_zero]; ext i
    simpa [hcv0, Matrix.mulVec, dotProduct, Pmat, polyEvalMatrix_apply, mul_comm] using hv0.1 i)
  rw [hv_el, hcv0, hav0]; ext s; cases s <;> rfl

/-- **Reduced-augmentation global Voronoi $\Delta^\alpha$ error bound** ($m < 2\alpha < k$ odd):
retains both $O(h^{m + 1 - 2\alpha}) |u|_{W^{m+1,\infty}(\Omega)}$ and the companion
$O(h) |u|_{W^{2\alpha+1,\infty}(\Omega)}$ term with $u$-independent constants $C_1, C_2 \ge 0$. -/
theorem abs_iteratedLaplacian_globalPhsInterp_sub_le_of_lt {d k m α : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hk : Odd k) (hαk : 2 * α < k) (hm : m < 2 * α)
    {KHat : Set (EuclideanSpace ℝ (Fin d))} (hK_compact : IsCompact KHat)
    (hK_nonempty : KHat.Nonempty) (hK_reg : KHat ⊆ closure (interior KHat))
    {xHat : ι → EuclideanSpace ℝ (Fin d)} (hunit : IsUnit (phsSaddleMatrix d k m xHat))
    {R : ℝ} (hR : 0 < R) (hKR : ∀ y ∈ KHat, ‖y‖ < R) (hxR : ∀ i, ‖xHat i‖ < R) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ν : Type*} [Fintype ν]
      [Nonempty ν] [DecidableEq ν] {X_h : ν → EuclideanSpace ℝ (Fin d)}, Function.Injective X_h →
      ∀ (S_h : ν → Finset ν) (c : ν) (e : S_h c ≃ ι) {h : ℝ}, 0 < h →
        (∀ r : S_h c, X_h r.1 = X_h c + h • xHat (e r)) →
        Metric.ball (X_h c) (h * R) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) →
        ∀ (u : TauCeti.Wkp volume Ω ⊤ (2 * α + 1)) {f : EuclideanSpace ℝ (Fin d) → ℝ},
          ContDiffOn ℝ (2 * α : ℕ) f Ω →
          (TauCeti.Wkp.value (2 * α + 1) u :
            EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] f →
          ∀ x ∈ ((fun y ↦ X_h c + h • y) '' KHat) ∩ Metric.openVoronoiCell (Set.range X_h) (X_h c),
            |iteratedLaplacian α (globalPhsInterp d k m X_h S_h (nearestNode X_h) f - f) x| ≤
              C₁ * h ^ ((m : ℤ) + 1 - (2 * α : ℤ)) *
                ‖TauCeti.Wkp.iteratedGradient m (wkpDropOrder (by omega : m + 1 ≤ 2 * α + 1) u)‖ +
              C₂ * h * ‖TauCeti.Wkp.iteratedGradient (2 * α) u‖ := by
  classical
  obtain ⟨xHatAux, hunitAux, hxAuxR⟩ := exists_aux_unisolvent_stencil_in_ball d k (2 * α) hR
  obtain ⟨C₁, C₂, hC₁, hC₂, hbound⟩ := abs_iteratedLaplacian_polyharmonicInterpolant_sub_le_of_lt
    hk hαk hm hK_compact hK_nonempty hK_reg hunit hunitAux hR hKR hxR hxAuxR
  refine ⟨C₁, C₂, hC₁, hC₂,
    fun {Ω ν} _ _ _ {X_h} hX S_h c e {h} hh hsten hball u {f} hf hu x hx ↦ ?_⟩
  rw [iteratedLaplacian_globalPhsInterp_sub_eq_of_mem_openVoronoiCell d k m α hX S_h f hx.2,
    show (fun r : S_h c ↦ X_h r.1) = (fun i ↦ X_h c + h • xHat i) ∘ e from funext hsten,
    polyharmonicInterpolant_comp_equiv e
      ((isUnit_phsSaddleMatrix_homothety_iff hk hh.ne' (X_h c) xHat).mpr hunit) f]
  exact hbound (X_h c) hh hball u hf hu x hx.1

/-- **Asymptotic single-seminorm form for fixed non-polynomial $u$** ($0 < h \le 1$) with a
$u$-dependent constant $C_u \ge 0$ when $\|\nabla^{m+1} u\|_{L^\infty(\Omega)} > 0$. -/
theorem exists_const_iteratedLaplacian_globalPhsInterp_sub_le_of_ne_zero {d k m α : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (hk : Odd k) (hαk : 2 * α < k) (hm : m < 2 * α)
    {KHat : Set (EuclideanSpace ℝ (Fin d))} (hK_compact : IsCompact KHat)
    (hK_nonempty : KHat.Nonempty) (hK_reg : KHat ⊆ closure (interior KHat))
    {xHat : ι → EuclideanSpace ℝ (Fin d)} (hunit : IsUnit (phsSaddleMatrix d k m xHat))
    {R : ℝ} (hR : 0 < R) (hKR : ∀ y ∈ KHat, ‖y‖ < R) (hxR : ∀ i, ‖xHat i‖ < R)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : TauCeti.Wkp volume Ω ⊤ (2 * α + 1))
    (hu_pos : 0 < ‖TauCeti.Wkp.iteratedGradient m
      (wkpDropOrder (by omega : m + 1 ≤ 2 * α + 1) u)‖) :
    ∃ C_u : ℝ, 0 ≤ C_u ∧ ∀ {ν : Type*} [Fintype ν] [Nonempty ν] [DecidableEq ν]
      {X_h : ν → EuclideanSpace ℝ (Fin d)}, Function.Injective X_h →
      ∀ (S_h : ν → Finset ν) (c : ν) (e : S_h c ≃ ι) {h : ℝ}, 0 < h → h ≤ 1 →
        (∀ r : S_h c, X_h r.1 = X_h c + h • xHat (e r)) →
        Metric.ball (X_h c) (h * R) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) →
        ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiffOn ℝ (2 * α : ℕ) f Ω →
          (TauCeti.Wkp.value (2 * α + 1) u :
            EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] f →
          ∀ x ∈ ((fun y ↦ X_h c + h • y) '' KHat) ∩ Metric.openVoronoiCell (Set.range X_h) (X_h c),
            |iteratedLaplacian α (globalPhsInterp d k m X_h S_h (nearestNode X_h) f - f) x| ≤
              C_u * h ^ ((m : ℤ) + 1 - (2 * α : ℤ)) *
                ‖TauCeti.Wkp.iteratedGradient m
                  (wkpDropOrder (by omega : m + 1 ≤ 2 * α + 1) u)‖ := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hbound⟩ := abs_iteratedLaplacian_globalPhsInterp_sub_le_of_lt
    hk hαk hm hK_compact hK_nonempty hK_reg hunit hR hKR hxR
  let Gm := ‖TauCeti.Wkp.iteratedGradient m (wkpDropOrder (by omega : m + 1 ≤ 2 * α + 1) u)‖
  let Ghigh := ‖TauCeti.Wkp.iteratedGradient (2 * α) u‖
  refine ⟨C₁ + C₂ * (Ghigh / Gm), by positivity,
    fun {ν} _ _ _ {X_h} hX S_h c e {h} hh hh1 hsten hball {f} hf hu x hx ↦ ?_⟩
  have hp_le : h ≤ h ^ ((m : ℤ) + 1 - (2 * α : ℤ)) := by
    simpa using zpow_le_zpow_right_of_le_one₀ hh hh1 (by omega : (m : ℤ) + 1 - (2 * α : ℤ) ≤ 1)
  refine (hbound hX S_h c e hh hsten hball u hf hu x hx).trans ?_
  have hdiv : (Ghigh / Gm) * Gm = Ghigh := div_mul_cancel₀ Ghigh hu_pos.ne'
  have hmul : C₂ * h * Ghigh ≤ C₂ * (Ghigh / Gm) * h ^ ((m : ℤ) + 1 - (2 * α : ℤ)) * Gm :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp_le hC₂) (norm_nonneg _)).trans_eq
      (by linear_combination C₂ * h ^ ((m : ℤ) + 1 - (2 * α : ℤ)) * hdiv.symm)
  dsimp only [Gm]; linarith

end LocalVoronoiBounds

end Papers.arxiv_2510_18772
