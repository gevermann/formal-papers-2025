module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan-Cristian Anghelina, Radu Miculescu,
   Alexandru Mihail, "The canonical projection associated with a mixed possibly infinite
   iterated function system", arXiv:2505.10688, https://arxiv.org/abs/2505.10688. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_10688.Preliminaries
public import PaperLib.Dynamics.IteratedFunctionSystem.MixedInfinite
public import PaperLib.Dynamics.IteratedFunctionSystem.InfiniteProjection
import PaperLib.Topology.FixedPoint.Ostrowski

/-!
# Mixed Possibly Infinite Iterated Function Systems and Symbolic Subspaces

This module formalizes the remaining preliminary theory in Section 2 (`Code_space_of_mIIFS.tex`,
lines 453–689) of Bogdan-Cristian Anghelina, Radu Miculescu, and Alexandru Mihail,
*"The canonical projection associated with a mixed possibly infinite iterated function system"*
(`arXiv:2505.10688`):

1. **Orbit operators**: set and point orbits `orbitSet` ($\mathcal{O}_{\mathcal{F}}(B)$) and
   `orbitPoint` ($\mathcal{O}_{\mathcal{F}}(x)$), together with the iterated fractal-operator
   union characterization `orbitSet_eq_iUnion_iterate`.
2. **Orbital and mixed possibly infinite iterated function systems**: `IsOIIFSWith`, `IsOIIFS`,
   `IsMIIFSWith`, and `IsMIIFS` on disjoint index sums `I ⊕ J`, including the real Lipschitz
   seminorm characterization `isMIIFS_iff_lipschitzSeminorm`.
3. **Weakly Picard attractors, subsystems, and orbit radii**: factor-independent pointwise and set
   attractors `pointAttractor` and `setAttractor`, Weakly Picard convergence `prop_2_12`, the
   hyperbolic and orbital subsystems (`isIIFS_subI`, `isHyperbolic_subI`, `isIIFS_sandwich`,
   `isHyperbolic_sandwich`, `isOIIFS_subJ`), right-orbit boundedness (`orbitJ`,
   `IsMIIFS.isBounded_orbitJ`, `orbitJ_isBounded`), and uniform orbit radii (`pointRadius`,
   `radiusNB`).
4. **Letter counting and hybrid code subspaces**: left-symbol counters `countI` ($n_I(\alpha)$)
   and `finiteCountI`, boundary-typed finite-word classes `Lambda1`, `Lambda2`, `Lambda3`, the
   alternating hybrid code space `Sigma0`, `Sigma1`, `Sigma1Code`, `SigmaCode`, and the
   shift-prepend action `prependCode`.
5. **Point-attractor map properties**: `gPointAttractor`, nonexpansiveness `lemma_2_13`
   ($\mathrm{lip}(g) \le 1$), and branch inclusion `lemma_2_14` ($A_{f_k(x)} \subseteq A_x$).

## Main declarations

- `Papers.arxiv_2505_10688.orbitSet`, `Papers.arxiv_2505_10688.orbitPoint`,
  `Papers.arxiv_2505_10688.orbitSet_eq_iUnion_iterate`
- `Papers.arxiv_2505_10688.IsOIIFSWith`, `Papers.arxiv_2505_10688.IsOIIFS`,
  `Papers.arxiv_2505_10688.isOIIFS_iff_real`
- `Papers.arxiv_2505_10688.IsMIIFSWith`, `Papers.arxiv_2505_10688.IsMIIFS`,
  `Papers.arxiv_2505_10688.isMIIFS_iff_lipschitzSeminorm`
- `Papers.arxiv_2505_10688.pointAttractor`, `Papers.arxiv_2505_10688.setAttractor`,
  `Papers.arxiv_2505_10688.setAttractor_singleton`, `Papers.arxiv_2505_10688.prop_2_12`,
  `Papers.arxiv_2505_10688.isIIFS_subI`, `Papers.arxiv_2505_10688.isHyperbolic_subI`,
  `Papers.arxiv_2505_10688.isIIFS_sandwich`, `Papers.arxiv_2505_10688.isHyperbolic_sandwich`,
  `Papers.arxiv_2505_10688.isOIIFS_subJ`, `Papers.arxiv_2505_10688.orbitJ`,
  `Papers.arxiv_2505_10688.IsMIIFS.isBounded_orbitJ`,
  `Papers.arxiv_2505_10688.orbitJ_isBounded`, `Papers.arxiv_2505_10688.pointRadius`,
  `Papers.arxiv_2505_10688.radiusNB`, `Papers.arxiv_2505_10688.bddAbove_pointRadius_image`,
  `Papers.arxiv_2505_10688.pointRadius_le_radiusNB`, `Papers.arxiv_2505_10688.radiusNB_nonneg`
- `Papers.arxiv_2505_10688.countI`, `Papers.arxiv_2505_10688.finiteCountI`,
  `Papers.arxiv_2505_10688.countI_eq_top_iff_infinite`,
  `Papers.arxiv_2505_10688.countI_tau_inl`, `Papers.arxiv_2505_10688.countI_tau_inr`,
  `Papers.arxiv_2505_10688.Lambda1`, `Papers.arxiv_2505_10688.Lambda2`,
  `Papers.arxiv_2505_10688.Lambda3`, `Papers.arxiv_2505_10688.Sigma0Tail`,
  `Papers.arxiv_2505_10688.Sigma0`, `Papers.arxiv_2505_10688.Sigma0.ofSingle`,
  `Papers.arxiv_2505_10688.Sigma1`, `Papers.arxiv_2505_10688.Sigma1Code`,
  `Papers.arxiv_2505_10688.SigmaCode`,
  `Papers.arxiv_2505_10688.prependCode`,
  `Papers.arxiv_2505_10688.prependCode_inr_of_head_eq_nil`,
  `Papers.arxiv_2505_10688.prependCode_of_head_ne_nil`
- `Papers.arxiv_2505_10688.gPointAttractor`,
  `Papers.arxiv_2505_10688.lipschitzWith_gPointAttractor`, `Papers.arxiv_2505_10688.lemma_2_13`,
  `Papers.arxiv_2505_10688.lemma_2_14`

## Source correspondence

- Orbit operators (`Code_space_of_mIIFS.tex`, lines 453–473): `orbitSet`, `orbitPoint`,
  `orbitSet_eq_iUnion_iterate`.
- Definition 2.10 (lines 477–494): `IsOIIFSWith`, `IsOIIFS`, `isOIIFS_iff_real`.
- Definition 2.11 (lines 497–523): `IsMIIFSWith`, `IsMIIFS`, `isMIIFS_iff_lipschitzSeminorm`.
- Proposition 2.12 and subsystems (lines 526–544): `pointAttractor`, `setAttractor`,
  `setAttractor_singleton`, `prop_2_12`, `isIIFS_subI`, `isHyperbolic_subI`, `isIIFS_sandwich`,
  `isHyperbolic_sandwich`, `isOIIFS_subJ`.
- Orbit boundedness, radius $N_B$, and symbolic subspaces (lines 548–616): `orbitJ`,
  `IsMIIFS.isBounded_orbitJ`, `orbitJ_isBounded`, `pointRadius`, `radiusNB`,
  `bddAbove_pointRadius_image`, `pointRadius_le_radiusNB`, `radiusNB_nonneg`, `countI`,
  `finiteCountI`, `Lambda1`, `Lambda2`, `Lambda3`, `Sigma0Tail`, `Sigma0`, `Sigma1`, `Sigma1Code`,
  `SigmaCode`, `prependCode`.
- Point-attractor map $g$, Lemma 2.13, and Lemma 2.14 (lines 618–688): `gPointAttractor`,
  `lipschitzWith_gPointAttractor`, `lemma_2_13`, `lemma_2_14`.

## Formalization Notes

In the normal-form representation `Sigma0 I J` ($\beta_0 \gamma_1 \beta_1 \dots \gamma_n \beta_n$
with $\beta_0 \in \{\lambda\} \cup \Lambda_1(I \cup J)$), when $\beta_0 = \lambda$ (`head = []`)
and a right-alphabet letter $j \in J$ is prepended (`prependCode (.inr j)`), the single-letter
word `[.inr j]` does not end in $I$ and thus does not lie in `Lambda1 I J`; instead, `prependCode`
absorbs $j$ into the first right code $\gamma_1$ via `tau j γ₁` (`prependCode_inr_of_head_eq_nil`),
preserving the canonical alternating structure and the equivariance identity of Proposition 4.3.
-/

public section

namespace Papers.arxiv_2505_10688

open Set Filter
open scoped NNReal Topology

/-! ### 1. Orbit Operators $\mathcal{O}_{\mathcal{F}}(B)$ and $\mathcal{O}_{\mathcal{F}}(x)$ -/

section OrbitOperators

/-- The IFS orbit $\mathcal{O}_{\mathcal{F}}(B)$ of a subset `B : Set X` under a map family
`f : Θ → X → X`, defined as the union over word lengths `n : ℕ` of the closures of all length-`n`
word images `wordMap f w '' B`. -/
@[expose] def orbitSet {Θ X : Type*} [TopologicalSpace X] (f : Θ → X → X) (B : Set X) : Set X :=
  Dynamics.ifsOrbit f B

/-- Definitional unfolding of `orbitSet`. -/
lemma orbitSet_def {Θ X : Type*} [TopologicalSpace X] (f : Θ → X → X) (B : Set X) :
    orbitSet f B = Dynamics.ifsOrbit f B := rfl

/-- Membership characterization for `orbitSet`. -/
@[grind =]
lemma mem_orbitSet_iff {Θ X : Type*} [TopologicalSpace X] {f : Θ → X → X} {B : Set X} {y : X} :
    y ∈ orbitSet f B ↔
      ∃ n : ℕ, y ∈ closure (⋃ w ∈ Dynamics.wordsOfLength Θ n, wordMap f w '' B) := by
  rw [orbitSet_def, Dynamics.mem_ifsOrbit_iff]

/-- The IFS point orbit $\mathcal{O}_{\mathcal{F}}(x)$ of a seed point `x : X` under a map family
`f : Θ → X → X`. -/
@[expose] def orbitPoint {Θ X : Type*} [TopologicalSpace X] (f : Θ → X → X) (x : X) : Set X :=
  Dynamics.ifsPointOrbit f x

/-- Definitional unfolding of `orbitPoint`. -/
lemma orbitPoint_def {Θ X : Type*} [TopologicalSpace X] (f : Θ → X → X) (x : X) :
    orbitPoint f x = Dynamics.ifsPointOrbit f x := rfl

/-- Point orbits coincide with set orbits of singletons. -/
@[simp, grind =]
lemma orbitPoint_eq {Θ X : Type*} [TopologicalSpace X] (f : Θ → X → X) (x : X) :
    orbitPoint f x = orbitSet f {x} := by
  rw [orbitPoint_def, orbitSet_def, Dynamics.ifsPointOrbit_eq]

/-- For an IIFS `f` over a nonempty index type `Θ`, `orbitSet f B` equals the countable union of
iterates `(fractalOp f hf)^[n] B`. -/
theorem orbitSet_eq_iUnion_iterate {Θ X : Type*} [MetricSpace X] [Nonempty Θ]
    {f : Θ → X → X} (hf : IsIIFS f) (B : Metric.ClosedBoundeds X) :
    orbitSet f (B : Set X) = ⋃ n : ℕ, ((fractalOp f hf)^[n] B : Set X) := by
  have hfun : fractalOp f hf = Dynamics.closedBoundedHutchinsonOp f hf :=
    funext (fractalOp_def f hf)
  rw [orbitSet_def, Dynamics.ifsOrbit_eq_iUnion_iterate_closedBoundedHutchinsonOp hf B, hfun]

end OrbitOperators

/-! ### 2. Orbital and Mixed Possibly Infinite Iterated Function Systems -/

section OIIFSAndMIIFS

/-- An orbital possibly infinite iterated function system (oIIFS) with contraction factor `r < 1`:
a bounded IIFS that is equi-uniformly continuous on bounded sets and satisfies `LipschitzOnWith r`
along every point orbit. -/
@[expose] def IsOIIFSWith {I X : Type*} [MetricSpace X] (r : ℝ≥0) (f : I → X → X) : Prop :=
  Dynamics.IsOrbitalIIFSWith r f

/-- Definitional unfolding of `IsOIIFSWith`. -/
lemma isOIIFSWith_def {I X : Type*} [MetricSpace X] (r : ℝ≥0) (f : I → X → X) :
    IsOIIFSWith r f = Dynamics.IsOrbitalIIFSWith r f := rfl

/-- Characterization of `IsOIIFSWith` in terms of `IsIIFS`, equi-uniform continuity on bounded
sets, and orbital Lipschitz contraction bounds. -/
@[grind =]
lemma isOIIFSWith_iff {I X : Type*} [MetricSpace X] {r : ℝ≥0} {f : I → X → X} :
    IsOIIFSWith r f ↔
      IsIIFS f ∧ Dynamics.IsEquiUniformlyContinuousOnBounded f ∧ r < 1 ∧
        ∀ x : X, ∀ i : I, LipschitzOnWith r (f i) (orbitPoint f x) := by
  rw [isOIIFSWith_def, Dynamics.isOrbitalIIFSWith_iff, isIIFS_def]
  simp only [orbitPoint_def]

/-- Factor-independent orbital possibly infinite iterated function system (oIIFS) predicate. -/
@[expose] def IsOIIFS {I X : Type*} [MetricSpace X] (f : I → X → X) : Prop :=
  Dynamics.IsOrbitalIIFS f

/-- Definitional unfolding of `IsOIIFS`. -/
lemma isOIIFS_def {I X : Type*} [MetricSpace X] (f : I → X → X) :
    IsOIIFS f = Dynamics.IsOrbitalIIFS f := rfl

/-- Characterization of `IsOIIFS` by existence of a contraction factor `r : ℝ≥0`. -/
@[grind =]
lemma isOIIFS_iff {I X : Type*} [MetricSpace X] {f : I → X → X} :
    IsOIIFS f ↔ ∃ r : ℝ≥0, IsOIIFSWith r f := by
  rw [isOIIFS_def, Dynamics.isOrbitalIIFS_iff]
  rfl

/-- Real-constant orbit-distance characterization of `IsOIIFS`: `f` is an IIFS, equi-uniformly
continuous on bounded sets, and there exists `a ∈ [0, 1)` such that `f i` contracts distances by
`a` on every point orbit `orbitPoint f x`. -/
theorem isOIIFS_iff_real {I X : Type*} [MetricSpace X] {f : I → X → X} :
    IsOIIFS f ↔
      IsIIFS f ∧ Dynamics.IsEquiUniformlyContinuousOnBounded f ∧
        ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧
          ∀ x : X, ∀ i : I, ∀ y ∈ orbitPoint f x, ∀ z ∈ orbitPoint f x,
            dist (f i y) (f i z) ≤ a * dist y z := by
  rw [isOIIFS_iff]
  constructor
  · rintro ⟨r, hr⟩
    rw [isOIIFSWith_iff] at hr
    rcases hr with ⟨hiifs, hequi, hr1, horb⟩
    refine ⟨hiifs, hequi, r, r.coe_nonneg, NNReal.coe_lt_one.mpr hr1, fun x i y hy z hz ↦ ?_⟩
    exact (horb x i).dist_le_mul y hy z hz
  · rintro ⟨hiifs, hequi, a, ha0, ha1, horb⟩
    refine ⟨⟨a, ha0⟩, isOIIFSWith_iff.mpr ⟨hiifs, hequi, NNReal.coe_lt_one.mp ha1, fun x i ↦ ?_⟩⟩
    exact LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ horb x i y hy z hz

/-- Every `IsOIIFSWith r f` system satisfies `IsOIIFS f`. -/
lemma IsOIIFSWith.isOIIFS {I X : Type*} [MetricSpace X] {r : ℝ≥0} {f : I → X → X}
    (hf : IsOIIFSWith r f) : IsOIIFS f :=
  ⟨r, hf⟩

/-- Every orbital IIFS is an IIFS. -/
lemma IsOIIFS.isIIFS {I X : Type*} [MetricSpace X] {f : I → X → X} (hf : IsOIIFS f) :
    IsIIFS f :=
  (isOIIFSWith_iff.mp hf.choose_spec).1

/-- A mixed possibly infinite iterated function system (mIIFS) with contraction factor `r < 1`
over disjoint index types `I` and `J`: a bounded IIFS of nonexpansive maps whose left branches
`f (.inl i)` are globally `r`-Lipschitz and whose right branches `f (.inr j)` are `r`-Lipschitz on
every closed right point orbit `closure (orbitPoint (f ∘ Sum.inr) x)`. -/
@[expose] def IsMIIFSWith {I J X : Type*} [MetricSpace X] (r : ℝ≥0) (f : I ⊕ J → X → X) : Prop :=
  Dynamics.IsMixedIIFSWith r f

/-- Definitional unfolding of `IsMIIFSWith`. -/
lemma isMIIFSWith_def {I J X : Type*} [MetricSpace X] (r : ℝ≥0) (f : I ⊕ J → X → X) :
    IsMIIFSWith r f = Dynamics.IsMixedIIFSWith r f := rfl

/-- Characterization of `IsMIIFSWith`. -/
@[grind =]
lemma isMIIFSWith_iff {I J X : Type*} [MetricSpace X] {r : ℝ≥0} {f : I ⊕ J → X → X} :
    IsMIIFSWith r f ↔
      IsIIFS f ∧ r < 1 ∧ (∀ k : I ⊕ J, LipschitzWith 1 (f k)) ∧
        (∀ i : I, LipschitzWith r (f (.inl i))) ∧
        (∀ x : X, ∀ j : J,
          LipschitzOnWith r (f (.inr j)) (closure (orbitPoint (f ∘ Sum.inr) x))) := by
  rw [isMIIFSWith_def, Dynamics.isMixedIIFSWith_iff, isIIFS_def]
  simp only [orbitPoint_def]

/-- Optimal Lipschitz-seminorm characterization of `IsMIIFSWith r f`. -/
theorem isMIIFSWith_iff_lipschitzSeminorm {I J X : Type*} [MetricSpace X] {r : ℝ≥0}
    {f : I ⊕ J → X → X} :
    IsMIIFSWith r f ↔
      IsIIFS f ∧ r < 1 ∧
        (∀ k : I ⊕ J, Metric.IsLipschitz (f k) ∧ Metric.lipschitzSeminorm (f k) ≤ 1) ∧
        (∀ i : I, Metric.lipschitzSeminorm (f (.inl i)) ≤ r) ∧
        (∀ x : X, ∀ j : J,
          Metric.lipschitzSeminorm
            (fun y : closure (orbitPoint (f ∘ Sum.inr) x) ↦ f (.inr j) y) ≤ r) := by
  rw [isMIIFSWith_def, Dynamics.isMixedIIFSWith_iff_lipschitzSeminorm, isIIFS_def]
  simp only [orbitPoint_def]
  exact Iff.rfl

/-- Factor-independent mixed possibly infinite iterated function system (mIIFS) predicate over
disjoint index types `I` and `J`. -/
@[expose] def IsMIIFS {I J X : Type*} [MetricSpace X] (f : I ⊕ J → X → X) : Prop :=
  Dynamics.IsMixedIIFS f

/-- Definitional unfolding of `IsMIIFS`. -/
lemma isMIIFS_def {I J X : Type*} [MetricSpace X] (f : I ⊕ J → X → X) :
    IsMIIFS f = Dynamics.IsMixedIIFS f := rfl

/-- Characterization of `IsMIIFS` by existence of a contraction factor `r : ℝ≥0`. -/
@[grind =]
lemma isMIIFS_iff {I J X : Type*} [MetricSpace X] {f : I ⊕ J → X → X} :
    IsMIIFS f ↔ ∃ r : ℝ≥0, IsMIIFSWith r f := by
  rw [isMIIFS_def, Dynamics.isMixedIIFS_iff]
  rfl

/-- Every `IsMIIFSWith r f` system satisfies `IsMIIFS f`. -/
lemma IsMIIFSWith.isMIIFS {I J X : Type*} [MetricSpace X] {r : ℝ≥0} {f : I ⊕ J → X → X}
    (hf : IsMIIFSWith r f) : IsMIIFS f :=
  ⟨r, hf⟩

/-- Every mixed IIFS is an IIFS (`IsIIFS f` / `Dynamics.IsBoundedIFS f`). -/
lemma IsMIIFS.isBoundedIFS {I J X : Type*} [MetricSpace X] {f : I ⊕ J → X → X} (hf : IsMIIFS f) :
    IsIIFS f :=
  (Dynamics.isMixedIIFS_iff.mp hf).choose_spec.isBoundedIFS

/-- Real Lipschitz-seminorm characterization of `IsMIIFS`: `f` is an IIFS, every branch `f k` is
globally Lipschitz with `lipschitzSeminorm (f k) ≤ 1`, and there exists `a ∈ [0, 1)` bounding
`lipschitzSeminorm (f (.inl i))` and `lipschitzSeminorm` of `f (.inr j)` restricted to every closed
right point orbit. -/
theorem isMIIFS_iff_lipschitzSeminorm {I J X : Type*} [MetricSpace X] {f : I ⊕ J → X → X} :
    IsMIIFS f ↔
      IsIIFS f ∧
        (∀ k : I ⊕ J, Metric.IsLipschitz (f k) ∧ Metric.lipschitzSeminorm (f k) ≤ 1) ∧
        ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧
          (∀ i : I, Metric.lipschitzSeminorm (f (.inl i)) ≤ a) ∧
          (∀ x : X, ∀ j : J,
            Metric.lipschitzSeminorm
              (fun y : closure (orbitPoint (f ∘ Sum.inr) x) ↦ f (.inr j) y) ≤ a) := by
  rw [isMIIFS_iff]
  constructor
  · rintro ⟨r, hr⟩
    rw [isMIIFSWith_iff_lipschitzSeminorm] at hr
    rcases hr with ⟨hiifs, hr1, h1, hinl, hinr⟩
    exact ⟨hiifs, h1, r, r.coe_nonneg, NNReal.coe_lt_one.mpr hr1, hinl, hinr⟩
  · rintro ⟨hiifs, h1, a, ha0, ha1, hinl, hinr⟩
    refine ⟨⟨a, ha0⟩, isMIIFSWith_iff_lipschitzSeminorm.mpr
      ⟨hiifs, NNReal.coe_lt_one.mp ha1, h1, hinl, hinr⟩⟩

end OIIFSAndMIIFS

/-! ### 3. Attractors, Weakly Picard Convergence, Subsystems, and Orbit Radii -/

section AttractorsAndSubsystems

section Attractors

variable {I J X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty (I ⊕ J)]

/-- The factor-independent pointwise attractor $A_x \in CB(X)$ of a mixed IIFS `f` at seed point
`x : X`. -/
@[expose] noncomputable def pointAttractor {f : I ⊕ J → X → X} (hf : IsMIIFS f) (x : X) :
    Metric.ClosedBoundeds X :=
  Dynamics.mixedPointAttractor (Dynamics.isMixedIIFS_iff.mp hf).choose_spec x

/-- Definitional unfolding of `pointAttractor`. -/
lemma pointAttractor_def {f : I ⊕ J → X → X} (hf : IsMIIFS f) (x : X) :
    pointAttractor hf x =
      Dynamics.mixedPointAttractor (Dynamics.isMixedIIFS_iff.mp hf).choose_spec x := rfl

/-- `pointAttractor hf x` agrees with `Dynamics.mixedPointAttractor` for any valid contraction
factor witness `hr : IsMIIFSWith r f`. -/
theorem pointAttractor_eq_mixedPointAttractor {r : ℝ≥0} {f : I ⊕ J → X → X} (hf : IsMIIFS f)
    (hr : IsMIIFSWith r f) (x : X) :
    pointAttractor hf x = Dynamics.mixedPointAttractor hr x :=
  Dynamics.mixedPointAttractor_eq _ hr x

/-- The factor-independent closed-bounded attractor $A_B \in CB(X)$ of a mixed IIFS `f` for an
initial closed-bounded set `B : Metric.ClosedBoundeds X`. -/
@[expose] noncomputable def setAttractor {f : I ⊕ J → X → X} (hf : IsMIIFS f)
    (B : Metric.ClosedBoundeds X) : Metric.ClosedBoundeds X :=
  Dynamics.mixedAttractor (Dynamics.isMixedIIFS_iff.mp hf).choose_spec B

/-- Definitional unfolding of `setAttractor`. -/
lemma setAttractor_def {f : I ⊕ J → X → X} (hf : IsMIIFS f) (B : Metric.ClosedBoundeds X) :
    setAttractor hf B =
      Dynamics.mixedAttractor (Dynamics.isMixedIIFS_iff.mp hf).choose_spec B := rfl

/-- `setAttractor hf B` agrees with `Dynamics.mixedAttractor` for any valid contraction factor
witness `hr : IsMIIFSWith r f`. -/
theorem setAttractor_eq_mixedAttractor {r : ℝ≥0} {f : I ⊕ J → X → X} (hf : IsMIIFS f)
    (hr : IsMIIFSWith r f) (B : Metric.ClosedBoundeds X) :
    setAttractor hf B = Dynamics.mixedAttractor hr B :=
  Dynamics.mixedAttractor_eq _ hr B

/-- For a singleton `{x}`, the set attractor `setAttractor hf {x}` coincides with
`pointAttractor hf x`. -/
@[grind =]
theorem setAttractor_singleton {f : I ⊕ J → X → X} (hf : IsMIIFS f) (x : X) :
    setAttractor hf ({x} : Metric.ClosedBoundeds X) = pointAttractor hf x :=
  Dynamics.mixedAttractor_singleton (Dynamics.isMixedIIFS_iff.mp hf).choose_spec x

/-- Every set attractor `setAttractor hf B` is a fixed point of the fractal operator
`fractalOp f hf.isBoundedIFS`. -/
@[simp, grind =]
theorem fractalOp_setAttractor {f : I ⊕ J → X → X} (hf : IsMIIFS f)
    (B : Metric.ClosedBoundeds X) :
    fractalOp f hf.isBoundedIFS (setAttractor hf B) = setAttractor hf B := by
  rw [fractalOp_def, setAttractor_def]
  exact Dynamics.closedBoundedHutchinsonOp_mixedAttractor _ B

/-- Every pointwise attractor `pointAttractor hf x` is a fixed point of `fractalOp`. -/
@[simp, grind =]
theorem fractalOp_pointAttractor {f : I ⊕ J → X → X} (hf : IsMIIFS f) (x : X) :
    fractalOp f hf.isBoundedIFS (pointAttractor hf x) = pointAttractor hf x := by
  rw [← setAttractor_singleton]
  exact fractalOp_setAttractor hf {x}

/-- Iterates of `fractalOp f hf.isBoundedIFS` starting from `B` converge in Hausdorff distance to
`setAttractor hf B`. -/
theorem tendsto_iterate_setAttractor {f : I ⊕ J → X → X} (hf : IsMIIFS f)
    (B : Metric.ClosedBoundeds X) :
    Tendsto (fun n ↦ (fractalOp f hf.isBoundedIFS)^[n] B) atTop (𝓝 (setAttractor hf B)) := by
  have hfun : fractalOp f hf.isBoundedIFS = Dynamics.closedBoundedHutchinsonOp f hf.isBoundedIFS :=
    funext (fractalOp_def f hf.isBoundedIFS)
  rw [hfun, setAttractor_def]
  exact Dynamics.tendsto_iterate_closedBoundedHutchinsonOp_mixedAttractor _ B

/-- Iterates of `fractalOp f hf.isBoundedIFS` starting from `{x}` converge in Hausdorff distance
to `pointAttractor hf x`. -/
theorem tendsto_iterate_singleton_pointAttractor {f : I ⊕ J → X → X} (hf : IsMIIFS f) (x : X) :
    Tendsto (fun n ↦ (fractalOp f hf.isBoundedIFS)^[n] ({x} : Metric.ClosedBoundeds X))
      atTop (𝓝 (pointAttractor hf x)) := by
  rw [← setAttractor_singleton hf x]
  exact tendsto_iterate_setAttractor hf {x}

/-- Explicit closure-of-union representation of `setAttractor hf B`. -/
theorem setAttractor_eq_closure_iUnion {f : I ⊕ J → X → X} (hf : IsMIIFS f)
    (B : Metric.ClosedBoundeds X) :
    (setAttractor hf B : Set X) =
      closure (⋃ x ∈ (B : Set X), (pointAttractor hf x : Set X)) :=
  Dynamics.mixedAttractor_eq_closure_iUnion _ B

/-- Weakly Picard property of the fractal operator of a mixed IIFS: for every
`B : Metric.ClosedBoundeds X`, `setAttractor hf B` is a fixed point of `fractalOp` and the iterates
`(fractalOp f hf.isBoundedIFS)^[n] B` converge to it in Hausdorff distance. -/
theorem prop_2_12 {f : I ⊕ J → X → X} (hf : IsMIIFS f) (B : Metric.ClosedBoundeds X) :
    fractalOp f hf.isBoundedIFS (setAttractor hf B) = setAttractor hf B ∧
      Tendsto (fun n ↦ (fractalOp f hf.isBoundedIFS)^[n] B) atTop (𝓝 (setAttractor hf B)) :=
  ⟨fractalOp_setAttractor hf B, tendsto_iterate_setAttractor hf B⟩

end Attractors

section SubsystemsAndOrbitJ

/-- The right-subsystem orbit $\mathcal{O}_J(B) = \mathcal{O}_{\mathcal{S}_J}(B)$ of a subset
`B : Set X`. -/
@[expose] def orbitJ {I J X : Type*} [TopologicalSpace X] (f : I ⊕ J → X → X) (B : Set X) : Set X :=
  orbitSet (f ∘ Sum.inr) B

/-- Definitional unfolding of `orbitJ`. -/
lemma orbitJ_def {I J X : Type*} [TopologicalSpace X] (f : I ⊕ J → X → X) (B : Set X) :
    orbitJ f B = orbitSet (f ∘ Sum.inr) B := rfl

section

variable {I J X : Type*} [MetricSpace X]

/-- The left subsystem `(f ∘ Sum.inl)` of a mixed IIFS is an IIFS. -/
theorem isIIFS_subI {f : I ⊕ J → X → X} (hf : IsMIIFS f) : IsIIFS (f ∘ Sum.inl) :=
  Dynamics.isBoundedIFS_left hf.isBoundedIFS

/-- The left subsystem `(f ∘ Sum.inl)` of a mixed IIFS is hyperbolic. -/
theorem isHyperbolic_subI {f : I ⊕ J → X → X} (hf : IsMIIFS f) :
    Dynamics.IsHyperbolicIFS (f ∘ Sum.inl) :=
  (Dynamics.isHyperbolicIFSWith_left
    (Dynamics.isMixedIIFS_iff.mp hf).choose_spec).isHyperbolicIFS

/-- The sandwich subsystem `Dynamics.mixedSandwichMap f` of a mixed IIFS is an IIFS. -/
theorem isIIFS_sandwich {f : I ⊕ J → X → X} (hf : IsMIIFS f) :
    IsIIFS (Dynamics.mixedSandwichMap f) :=
  Dynamics.isBoundedIFS_mixedSandwichMap (Dynamics.isMixedIIFS_iff.mp hf).choose_spec

/-- The sandwich subsystem `Dynamics.mixedSandwichMap f` of a mixed IIFS is hyperbolic. -/
theorem isHyperbolic_sandwich {f : I ⊕ J → X → X} (hf : IsMIIFS f) :
    Dynamics.IsHyperbolicIFS (Dynamics.mixedSandwichMap f) :=
  (Dynamics.isHyperbolicIFSWith_mixedSandwichMap
    (Dynamics.isMixedIIFS_iff.mp hf).choose_spec).isHyperbolicIFS

/-- The right subsystem `(f ∘ Sum.inr)` of a mixed IIFS is an orbital IIFS (`IsOIIFS`). -/
theorem isOIIFS_subJ {f : I ⊕ J → X → X} (hf : IsMIIFS f) : IsOIIFS (f ∘ Sum.inr) :=
  (Dynamics.isOrbitalIIFSWith_right
    (Dynamics.isMixedIIFS_iff.mp hf).choose_spec).isOrbitalIIFS

/-- Boundedness of the right-subsystem orbit `orbitJ f B` for any bounded set `B ⊆ X` under a
mixed IIFS `f`. -/
theorem IsMIIFS.isBounded_orbitJ {f : I ⊕ J → X → X} (hf : IsMIIFS f) {B : Set X}
    (hB : Bornology.IsBounded B) : Bornology.IsBounded (orbitJ f B) := by
  rw [orbitJ_def, orbitSet_def]
  exact (isOIIFS_subJ hf).isBounded_ifsOrbit hB

/-- For any nonempty bounded set `B`, `orbitJ f B` is nonempty and bounded ($\mathcal{O}_J(B) \in
P_b(X)$). -/
theorem orbitJ_isBounded {f : I ⊕ J → X → X} (hf : IsMIIFS f) {B : Set X} (hBne : B.Nonempty)
    (hB : Bornology.IsBounded B) :
    (orbitJ f B).Nonempty ∧ Bornology.IsBounded (orbitJ f B) :=
  ⟨hBne.mono (by rw [orbitJ_def, orbitSet_def]; exact Dynamics.subset_ifsOrbit _ _),
    hf.isBounded_orbitJ hB⟩

end

end SubsystemsAndOrbitJ

section OrbitRadius

/-- Pointwise orbit radius $N_x$ of a mixed system `f : I ⊕ J → X → X` at `x : X`. -/
@[expose] noncomputable def pointRadius {I J X : Type*} [PseudoMetricSpace X]
    (f : I ⊕ J → X → X) (x : X) : ℝ :=
  Dynamics.mixedPointRadius f x

/-- Definitional unfolding of `pointRadius`. -/
lemma pointRadius_def {I J X : Type*} [PseudoMetricSpace X] (f : I ⊕ J → X → X) (x : X) :
    pointRadius f x = Dynamics.mixedPointRadius f x := rfl

/-- `pointRadius f x` is always nonnegative. -/
lemma pointRadius_nonneg {I J X : Type*} [PseudoMetricSpace X] (f : I ⊕ J → X → X) (x : X) :
    0 ≤ pointRadius f x :=
  Dynamics.mixedPointRadius_nonneg f x

/-- Explicit formula for `pointRadius f x` in terms of `fractalOp`, `orbitPoint`, and `orbitJ`. -/
theorem pointRadius_eq_max {I J X : Type*} [MetricSpace X] [Nonempty (I ⊕ J)]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) (x : X) :
    pointRadius f x =
      max (Metric.diam (({x} : Set X) ∪ (fractalOp f hf.isBoundedIFS {x} : Set X)))
        (max (Metric.diam (orbitPoint (Dynamics.mixedSandwichMap f) x))
          (Metric.diam (orbitJ f {x}))) := by
  rw [pointRadius_def, Dynamics.mixedPointRadius_def, coe_fractalOp]
  simp only [Metric.ClosedBoundeds.singleton_eq, Metric.ClosedBoundeds.coe_singleton,
    orbitPoint_def, orbitJ_def, orbitSet_def, Dynamics.ifsPointOrbit_eq]

/-- Uniform orbit radius $N_B = \sup_{x \in B} N_x$ of a mixed system `f` on `B : Set X`. -/
@[expose] noncomputable def radiusNB {I J X : Type*} [PseudoMetricSpace X]
    (f : I ⊕ J → X → X) (B : Set X) : ℝ :=
  Dynamics.mixedSetRadius f B

/-- Definitional unfolding of `radiusNB`. -/
lemma radiusNB_def {I J X : Type*} [PseudoMetricSpace X] (f : I ⊕ J → X → X) (B : Set X) :
    radiusNB f B = Dynamics.mixedSetRadius f B := rfl

/-- Supremum characterization of `radiusNB f B`. -/
lemma radiusNB_eq_sSup {I J X : Type*} [PseudoMetricSpace X] (f : I ⊕ J → X → X) (B : Set X) :
    radiusNB f B = sSup (pointRadius f '' B) :=
  Dynamics.mixedSetRadius_def f B

/-- `radiusNB f B` is always nonnegative. -/
theorem radiusNB_nonneg {I J X : Type*} [PseudoMetricSpace X] (f : I ⊕ J → X → X) (B : Set X) :
    0 ≤ radiusNB f B :=
  Dynamics.mixedSetRadius_nonneg f B

/-- For any bounded set `B ⊆ X` and mixed IIFS `f`, the image `pointRadius f '' B` is bounded
above in `ℝ`. -/
theorem bddAbove_pointRadius_image {I J X : Type*} [MetricSpace X] {f : I ⊕ J → X → X}
    (hf : IsMIIFS f) {B : Set X} (hB : Bornology.IsBounded B) :
    BddAbove (pointRadius f '' B) :=
  Dynamics.bddAbove_mixedPointRadius_image (Dynamics.isMixedIIFS_iff.mp hf).choose_spec hB

/-- For any bounded set `B` and `x ∈ B`, `pointRadius f x ≤ radiusNB f B`. -/
theorem pointRadius_le_radiusNB {I J X : Type*} [MetricSpace X] {f : I ⊕ J → X → X}
    (hf : IsMIIFS f) {B : Set X} (hB : Bornology.IsBounded B) {x : X} (hx : x ∈ B) :
    pointRadius f x ≤ radiusNB f B :=
  Dynamics.mixedPointRadius_le_mixedSetRadius
    (Dynamics.isMixedIIFS_iff.mp hf).choose_spec hB hx

end OrbitRadius

end AttractorsAndSubsystems

/-! ### 4. Letter Counting $n_I(\alpha)$ and Symbolic Subspaces -/

section SymbolicSubspaces

/-- Coordinate `0` of `CodeSpace.toSeq (tau i α)` equals `i`. -/
@[simp, grind =]
lemma CodeSpace.toSeq_tau_zero {Θ : Type*} (i : Θ) (α : CodeSpace Θ) :
    (tau i α).toSeq 0 = i :=
  tau_zero i α

/-- Shifted coordinates of `CodeSpace.toSeq (tau i α)` recover `α.toSeq`. -/
@[simp, grind =]
lemma CodeSpace.toSeq_tau_succ {Θ : Type*} (i : Θ) (α : CodeSpace Θ) (n : ℕ) :
    (tau i α).toSeq (n + 1) = α.toSeq n :=
  tau_succ i α n

/-- Left-symbol count $n_I(\alpha) \in \mathbb{N} \cup \{\infty\}$ of an infinite code
`α : CodeSpace (I ⊕ J)`, equal to the cardinality of `{n : ℕ | (α.toSeq n).isLeft}`. -/
@[expose] noncomputable def countI {I J : Type*} (α : CodeSpace (I ⊕ J)) : ENat :=
  Set.encard {n : ℕ | (α.toSeq n).isLeft}

/-- Definitional unfolding of `countI`. -/
lemma countI_def {I J : Type*} (α : CodeSpace (I ⊕ J)) :
    countI α = Set.encard {n : ℕ | (α.toSeq n).isLeft} := rfl

/-- `countI α = ⊤` if and only if `{n : ℕ | (α.toSeq n).isLeft}` is infinite. -/
theorem countI_eq_top_iff_infinite {I J : Type*} (α : CodeSpace (I ⊕ J)) :
    countI α = ⊤ ↔ {n : ℕ | (α.toSeq n).isLeft}.Infinite := by
  rw [countI_def, Set.encard_eq_top_iff]

/-- `countI α = ⊤` if and only if left-symbol indices occur at arbitrarily large positions. -/
theorem countI_eq_top_iff_forall {I J : Type*} (α : CodeSpace (I ⊕ J)) :
    countI α = ⊤ ↔ ∀ N : ℕ, ∃ n ≥ N, (α.toSeq n).isLeft := by
  rw [countI_eq_top_iff_infinite]
  refine ⟨fun h N ↦ ?_, fun h ↦ Set.infinite_of_forall_exists_gt fun N ↦ ?_⟩
  · obtain ⟨n, hn, hlt⟩ := h.exists_gt N
    exact ⟨n, hlt.le, hn⟩
  · obtain ⟨n, hnN, hn⟩ := h (N + 1)
    exact ⟨n, hn, by omega⟩

/-- Prepending a left letter `i : I` increments `countI` by `1`. -/
theorem countI_tau_inl {I J : Type*} (i : I) (α : CodeSpace (I ⊕ J)) :
    countI (tau (.inl i) α) = countI α + 1 := by
  rw [countI_def, countI_def]
  have hset : {n : ℕ | ((tau (.inl i) α).toSeq n).isLeft} =
      insert 0 (Nat.succ '' {n : ℕ | (α.toSeq n).isLeft}) := by
    ext n
    cases n with
    | zero => simp
    | succ m => simp [Nat.succ_eq_add_one]
  rw [hset, Set.encard_insert_of_notMem (by simp),
    (Nat.succ_injective).encard_image]

/-- Prepending a right letter `j : J` preserves `countI`. -/
theorem countI_tau_inr {I J : Type*} (j : J) (α : CodeSpace (I ⊕ J)) :
    countI (tau (.inr j) α) = countI α := by
  rw [countI_def, countI_def]
  have hset : {n : ℕ | ((tau (.inr j) α).toSeq n).isLeft} =
      Nat.succ '' {n : ℕ | (α.toSeq n).isLeft} := by
    ext n
    cases n with
    | zero => simp
    | succ m => simp [Nat.succ_eq_add_one]
  rw [hset, (Nat.succ_injective).encard_image]

/-- Prepending any symbol `k : I ⊕ J` preserves the infiniteness condition `countI α = ⊤`. -/
@[simp, grind =]
theorem countI_tau_eq_top_iff {I J : Type*} (k : I ⊕ J) (α : CodeSpace (I ⊕ J)) :
    countI (tau k α) = ⊤ ↔ countI α = ⊤ := by
  cases k with
  | inl i => simp [countI_tau_inl]
  | inr j => simp [countI_tau_inr]

/-- Number of left letters from `I` occurring in a finite word `w : FiniteWord (I ⊕ J)`. -/
@[expose] def finiteCountI {I J : Type*} (w : FiniteWord (I ⊕ J)) : ℕ :=
  w.countP Sum.isLeft

/-- Definitional unfolding of `finiteCountI`. -/
lemma finiteCountI_def {I J : Type*} (w : FiniteWord (I ⊕ J)) :
    finiteCountI w = w.countP Sum.isLeft := rfl

@[simp, grind =]
lemma finiteCountI_nil {I J : Type*} :
    finiteCountI ([] : FiniteWord (I ⊕ J)) = 0 := rfl

@[simp, grind =]
lemma finiteCountI_cons_inl {I J : Type*} (i : I) (w : FiniteWord (I ⊕ J)) :
    finiteCountI (.inl i :: w) = finiteCountI w + 1 := by
  rw [finiteCountI_def, List.countP_cons_of_pos (by simp)]; rfl

@[simp, grind =]
lemma finiteCountI_cons_inr {I J : Type*} (j : J) (w : FiniteWord (I ⊕ J)) :
    finiteCountI (.inr j :: w) = finiteCountI w := by
  rw [finiteCountI_def, List.countP_cons_of_neg (by simp)]; rfl

@[simp, grind =]
lemma finiteCountI_append {I J : Type*} (w₁ w₂ : FiniteWord (I ⊕ J)) :
    finiteCountI (w₁ ++ w₂) = finiteCountI w₁ + finiteCountI w₂ := by
  simp [finiteCountI_def, List.countP_append]

@[simp, grind =]
lemma finiteCountI_map_inr {I J : Type*} (w : FiniteWord J) :
    finiteCountI (w.map (Sum.inr : J → I ⊕ J)) = 0 := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [ih]

@[simp, grind =]
lemma finiteCountI_map_inl {I J : Type*} (w : FiniteWord I) :
    finiteCountI (w.map (Sum.inl : I → I ⊕ J)) = w.length := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Step increment of `finiteCountI` along `codePrefix α`. -/
lemma finiteCountI_codePrefix_succ {I J : Type*} (α : CodeSpace (I ⊕ J)) (n : ℕ) :
    finiteCountI (codePrefix α (n + 1)) =
      finiteCountI (codePrefix α n) + if (α.toSeq n).isLeft then 1 else 0 := by
  rw [codePrefix_succ_append, finiteCountI_append]
  cases h : α.toSeq n with
  | inl i =>
    have ha : α n = .inl i := h
    simp [ha]
  | inr j =>
    have ha : α n = .inr j := h
    simp [ha]

/-- The set $\Lambda_1(I \cup J)$ of finite words over `I ⊕ J` ending with a letter from `I`. -/
@[expose] def Lambda1 (I J : Type*) : Set (FiniteWord (I ⊕ J)) :=
  {w | w.getLast?.elim false Sum.isLeft = true}

/-- Definitional unfolding of `Lambda1`. -/
lemma Lambda1_def (I J : Type*) :
    Lambda1 I J = {w : FiniteWord (I ⊕ J) | w.getLast?.elim false Sum.isLeft = true} := rfl

/-- The set $\Lambda_2(I \cup J)$ of finite words over `I ⊕ J` starting with a letter from `I`. -/
@[expose] def Lambda2 (I J : Type*) : Set (FiniteWord (I ⊕ J)) :=
  {w | w.head?.elim false Sum.isLeft = true}

/-- Definitional unfolding of `Lambda2`. -/
lemma Lambda2_def (I J : Type*) :
    Lambda2 I J = {w : FiniteWord (I ⊕ J) | w.head?.elim false Sum.isLeft = true} := rfl

/-- The set $\Lambda_3(I \cup J) = \Lambda_1(I \cup J) \cap \Lambda_2(I \cup J)$ of finite words
over `I ⊕ J` starting and ending with letters from `I`. -/
@[expose] def Lambda3 (I J : Type*) : Set (FiniteWord (I ⊕ J)) :=
  Lambda1 I J ∩ Lambda2 I J

/-- Definitional unfolding of `Lambda3`. -/
lemma Lambda3_def (I J : Type*) : Lambda3 I J = Lambda1 I J ∩ Lambda2 I J := rfl

instance instDecidablePredMemLambda1 (I J : Type*) :
    DecidablePred (· ∈ Lambda1 I J) :=
  fun w ↦ inferInstanceAs (Decidable (w.getLast?.elim false Sum.isLeft = true))

instance instDecidablePredMemLambda2 (I J : Type*) :
    DecidablePred (· ∈ Lambda2 I J) :=
  fun w ↦ inferInstanceAs (Decidable (w.head?.elim false Sum.isLeft = true))

instance instDecidablePredMemLambda3 (I J : Type*) :
    DecidablePred (· ∈ Lambda3 I J) :=
  fun w ↦ inferInstanceAs (Decidable (w ∈ Lambda1 I J ∧ w ∈ Lambda2 I J))

private lemma exists_append_singleton_of_getLast?_eq_some {α : Type*} {l : List α} {a : α}
    (h : l.getLast? = some a) : ∃ u, l = u ++ [a] := by
  induction l with
  | nil => simp at h
  | cons b t ih =>
    cases t with
    | nil => simp only [List.getLast?_singleton, Option.some.injEq] at h; exact ⟨[], by simp [h]⟩
    | cons c t' =>
      rw [List.getLast?_cons_cons] at h
      obtain ⟨u, hu⟩ := ih h
      exact ⟨b :: u, by rw [hu, List.cons_append]⟩

/-- Characterization of `Lambda1`: a word belongs to `Lambda1 I J` if and only if it ends with
some `.inl i`. -/
theorem mem_Lambda1_iff {I J : Type*} {w : FiniteWord (I ⊕ J)} :
    w ∈ Lambda1 I J ↔ ∃ (u : FiniteWord (I ⊕ J)) (i : I), w = u ++ [.inl i] := by
  rw [Lambda1_def, Set.mem_ofPred_eq]
  cases h : w.getLast? with
  | none =>
    simp only [Option.elim_none, Bool.false_eq_true, false_iff, not_exists]
    intro u i hw
    have hnone := List.getLast?_eq_none_iff.mp h
    rw [hnone] at hw
    simp at hw
  | some a =>
    obtain ⟨u, rfl⟩ := exists_append_singleton_of_getLast?_eq_some h
    cases a with
    | inl i =>
      simp only [Option.elim_some, Sum.isLeft_inl, true_iff]
      exact ⟨u, i, rfl⟩
    | inr j =>
      simp only [Option.elim_some, Sum.isLeft_inr, Bool.false_eq_true, false_iff, not_exists]
      rintro v i heq
      have hlast := congrArg List.getLast? heq
      simp only [List.getLast?_concat] at hlast
      cases hlast

@[simp]
lemma nil_notMem_Lambda1 {I J : Type*} : ([] : FiniteWord (I ⊕ J)) ∉ Lambda1 I J := by
  simp [Lambda1_def]

@[simp]
lemma singleton_inl_mem_Lambda1 {I J : Type*} (i : I) :
    ([.inl i] : FiniteWord (I ⊕ J)) ∈ Lambda1 I J := by
  simp [Lambda1_def]

@[simp]
lemma singleton_inr_notMem_Lambda1 {I J : Type*} (j : J) :
    ([.inr j] : FiniteWord (I ⊕ J)) ∉ Lambda1 I J := by
  simp [Lambda1_def]

/-- Every word in `Lambda1 I J` is nonempty. -/
lemma Lambda1.ne_nil {I J : Type*} {w : FiniteWord (I ⊕ J)} (hw : w ∈ Lambda1 I J) :
    w ≠ [] := fun h ↦ nil_notMem_Lambda1 (h ▸ hw)

/-- For any nonempty word `w`, prepending a letter `k` preserves membership in `Lambda1 I J`. -/
@[simp, grind =]
lemma cons_mem_Lambda1_iff {I J : Type*} (k : I ⊕ J) {w : FiniteWord (I ⊕ J)} (hw : w ≠ []) :
    k :: w ∈ Lambda1 I J ↔ w ∈ Lambda1 I J := by
  rw [Lambda1_def, Set.mem_ofPred_eq, Set.mem_ofPred_eq, List.getLast?_cons_of_ne_nil hw]

/-- Prepending any symbol to a word in `Lambda1 I J` yields a word in `Lambda1 I J`. -/
lemma cons_mem_Lambda1_of_mem {I J : Type*} (k : I ⊕ J) {w : FiniteWord (I ⊕ J)}
    (hw : w ∈ Lambda1 I J) : k :: w ∈ Lambda1 I J :=
  (cons_mem_Lambda1_iff k (Lambda1.ne_nil hw)).mpr hw

/-- Left-appending any finite word to a word in `Lambda1 I J` yields a word in `Lambda1 I J`. -/
lemma append_mem_Lambda1_of_mem {I J : Type*} (u : FiniteWord (I ⊕ J))
    {w : FiniteWord (I ⊕ J)} (hw : w ∈ Lambda1 I J) : u ++ w ∈ Lambda1 I J := by
  rw [Lambda1_def, Set.mem_ofPred_eq,
    List.getLast?_append_of_ne_nil _ (Lambda1.ne_nil hw)]
  exact hw

/-- Characterization of `Lambda2`: a word belongs to `Lambda2 I J` if and only if it starts with
some `.inl i`. -/
theorem mem_Lambda2_iff {I J : Type*} {w : FiniteWord (I ⊕ J)} :
    w ∈ Lambda2 I J ↔ ∃ (i : I) (u : FiniteWord (I ⊕ J)), w = .inl i :: u := by
  rw [Lambda2_def, Set.mem_ofPred_eq]
  cases w with
  | nil => simp
  | cons a u => cases a <;> simp

@[simp]
lemma nil_notMem_Lambda2 {I J : Type*} : ([] : FiniteWord (I ⊕ J)) ∉ Lambda2 I J := by
  simp [Lambda2_def]

@[simp]
lemma cons_inl_mem_Lambda2 {I J : Type*} (i : I) (w : FiniteWord (I ⊕ J)) :
    .inl i :: w ∈ Lambda2 I J := by
  simp [Lambda2_def]

@[simp]
lemma cons_inr_notMem_Lambda2 {I J : Type*} (j : J) (w : FiniteWord (I ⊕ J)) :
    .inr j :: w ∉ Lambda2 I J := by
  simp [Lambda2_def]

/-- Every word in `Lambda2 I J` is nonempty. -/
lemma Lambda2.ne_nil {I J : Type*} {w : FiniteWord (I ⊕ J)} (hw : w ∈ Lambda2 I J) :
    w ≠ [] := fun h ↦ nil_notMem_Lambda2 (h ▸ hw)

/-- Right-appending any finite word to a word in `Lambda2 I J` yields a word in `Lambda2 I J`. -/
lemma mem_Lambda2_append_of_mem {I J : Type*} {u : FiniteWord (I ⊕ J)}
    (hu : u ∈ Lambda2 I J) (w : FiniteWord (I ⊕ J)) : u ++ w ∈ Lambda2 I J := by
  obtain ⟨i, v, rfl⟩ := mem_Lambda2_iff.mp hu
  exact cons_inl_mem_Lambda2 i (v ++ w)

/-- Membership characterization for `Lambda3`. -/
@[grind =]
lemma mem_Lambda3_iff {I J : Type*} {w : FiniteWord (I ⊕ J)} :
    w ∈ Lambda3 I J ↔ w ∈ Lambda1 I J ∧ w ∈ Lambda2 I J := Iff.rfl

lemma nil_notMem_Lambda3 {I J : Type*} : ([] : FiniteWord (I ⊕ J)) ∉ Lambda3 I J := by
  simp [mem_Lambda3_iff]

lemma singleton_inl_mem_Lambda3 {I J : Type*} (i : I) :
    ([.inl i] : FiniteWord (I ⊕ J)) ∈ Lambda3 I J := by
  simp [mem_Lambda3_iff]

/-- Every word in `Lambda3 I J` is nonempty. -/
lemma Lambda3.ne_nil {I J : Type*} {w : FiniteWord (I ⊕ J)} (hw : w ∈ Lambda3 I J) :
    w ≠ [] := Lambda1.ne_nil hw.1

/-- Concatenating a word in `Lambda2 I J` with a word in `Lambda1 I J` yields a word in
`Lambda3 I J`. -/
lemma append_mem_Lambda3_of_mem {I J : Type*} {u v : FiniteWord (I ⊕ J)}
    (hu : u ∈ Lambda2 I J) (hv : v ∈ Lambda1 I J) : u ++ v ∈ Lambda3 I J :=
  ⟨append_mem_Lambda1_of_mem u hv, mem_Lambda2_append_of_mem hu v⟩

/-- The alternating tail of an element of $\Sigma_0(I, J)$ following $\beta_0 \gamma_1$: either
the final finite word $\beta_n \in \{\lambda\} \cup \Lambda_2(I \cup J)$ (`last`), or an internal
finite block $\beta_k \in \Lambda_3(I \cup J)$ followed by an infinite right code
$\gamma_{k+1} \in \Lambda(J)$ and a subsequent tail (`cons`). -/
inductive Sigma0Tail (I J : Type*) : Type _
  | last (β : FiniteWord (I ⊕ J)) (hβ : β = [] ∨ β ∈ Lambda2 I J) : Sigma0Tail I J
  | cons (β : FiniteWord (I ⊕ J)) (hβ : β ∈ Lambda3 I J) (γ : CodeSpace J)
      (tail : Sigma0Tail I J) : Sigma0Tail I J

/-- Elements of the hybrid symbolic space $\Sigma_0(I, J)$ of alternating words
$\beta_0 \gamma_1 \beta_1 \dots \gamma_n \beta_n$ ($n \ge 1$), where
$\beta_0 \in \{\lambda\} \cup \Lambda_1(I \cup J)$, $\gamma_k \in \Lambda(J)$,
$\beta_k \in \Lambda_3(I \cup J)$ for $1 \le k \le n - 1$, and
$\beta_n \in \{\lambda\} \cup \Lambda_2(I \cup J)$. -/
structure Sigma0 (I J : Type*) : Type _ where
  /-- Leading finite word $\beta_0 \in \{\lambda\} \cup \Lambda_1(I \cup J)$. -/
  head : FiniteWord (I ⊕ J)
  /-- Proof that `head = []` or `head ∈ Lambda1 I J`. -/
  head_mem : head = [] ∨ head ∈ Lambda1 I J
  /-- First infinite right-branch component $\gamma_1 \in \Lambda(J)$. -/
  γ₁ : CodeSpace J
  /-- Remaining alternating blocks $\beta_1 \gamma_2 \dots \gamma_n \beta_n$. -/
  tail : Sigma0Tail I J

/-- Extensionality for `Sigma0`, ignoring the proof field `head_mem`. -/
@[ext]
theorem Sigma0.ext {I J : Type*} {σ₁ σ₂ : Sigma0 I J}
    (hhead : σ₁.head = σ₂.head) (hγ : σ₁.γ₁ = σ₂.γ₁) (htail : σ₁.tail = σ₂.tail) :
    σ₁ = σ₂ := by
  rcases σ₁ with ⟨_, _, _, _⟩
  rcases σ₂ with ⟨_, _, _, _⟩
  dsimp only at hhead hγ htail
  subst hhead
  subst hγ
  subst htail
  rfl

/-- Single-block constructor for `Sigma0 I J` representing $\beta_0 \gamma \beta_1$ ($n = 1$). -/
@[expose] def Sigma0.ofSingle {I J : Type*} (β₀ : FiniteWord (I ⊕ J))
    (hβ₀ : β₀ = [] ∨ β₀ ∈ Lambda1 I J) (γ : CodeSpace J) (β₁ : FiniteWord (I ⊕ J))
    (hβ₁ : β₁ = [] ∨ β₁ ∈ Lambda2 I J) : Sigma0 I J :=
  ⟨β₀, hβ₀, γ, .last β₁ hβ₁⟩

/-- The set $\Sigma_1(I, J) = \{\alpha \in \Lambda(I \cup J) \mid n_I(\alpha) = \infty\}$ of
infinite codes containing infinitely many left letters from `I`. -/
@[expose] def Sigma1 (I J : Type*) : Set (CodeSpace (I ⊕ J)) :=
  {α : CodeSpace (I ⊕ J) | countI α = ⊤}

/-- Definitional unfolding of `Sigma1`. -/
lemma Sigma1_def (I J : Type*) :
    Sigma1 I J = {α : CodeSpace (I ⊕ J) | countI α = ⊤} := rfl

/-- Membership characterization for `Sigma1`. -/
@[simp, grind =]
lemma mem_Sigma1_iff {I J : Type*} {α : CodeSpace (I ⊕ J)} :
    α ∈ Sigma1 I J ↔ countI α = ⊤ := Iff.rfl

/-- Subtype of `CodeSpace (I ⊕ J)` consisting of infinite codes in `Sigma1 I J`. -/
abbrev Sigma1Code (I J : Type*) : Type _ := {α : CodeSpace (I ⊕ J) // α ∈ Sigma1 I J}

/-- The hybrid code space $\Sigma(I, J) = \Sigma_0(I, J) \cup \Sigma_1(I, J)$. -/
abbrev SigmaCode (I J : Type*) : Type _ := Sigma0 I J ⊕ Sigma1Code I J

/-- Shift-prepend map $\mathbf{\tau}_k$ on `SigmaCode I J` for `k : I ⊕ J`, extending `tau k` on
`Sigma1Code I J` and prepending `k` to the leading block of `Sigma0 I J`. -/
@[expose] def prependCode {I J : Type*} (k : I ⊕ J) (α : SigmaCode I J) : SigmaCode I J :=
  match α, k with
  | .inr β, k => .inr ⟨tau k β.1, (countI_tau_eq_top_iff k β.1).mpr β.2⟩
  | .inl σ, .inl i =>
    .inl ⟨.inl i :: σ.head,
      Or.inr (σ.head_mem.elim (fun h ↦ h ▸ singleton_inl_mem_Lambda1 i)
        (cons_mem_Lambda1_of_mem (.inl i))),
      σ.γ₁, σ.tail⟩
  | .inl ⟨[], _, γ₁, tail⟩, .inr j =>
    .inl ⟨[], Or.inl rfl, tau j γ₁, tail⟩
  | .inl ⟨a :: w, hmem, γ₁, tail⟩, .inr j =>
    .inl ⟨.inr j :: a :: w,
      Or.inr (cons_mem_Lambda1_of_mem (.inr j) (hmem.resolve_left (List.cons_ne_nil a w))),
      γ₁, tail⟩

/-- Action of `prependCode k` on `Sigma1Code` elements. -/
@[simp, grind =]
lemma prependCode_inr {I J : Type*} (k : I ⊕ J) (α : Sigma1Code I J) :
    prependCode k (.inr α) = .inr ⟨tau k α.1, (countI_tau_eq_top_iff k α.1).mpr α.2⟩ := rfl

/-- Action of `prependCode (.inl i)` on `Sigma0` elements. -/
@[simp, grind =]
lemma prependCode_inl_left {I J : Type*} (i : I) (σ : Sigma0 I J) :
    prependCode (.inl i) (.inl σ) =
      .inl ⟨.inl i :: σ.head,
        Or.inr (σ.head_mem.elim (fun h ↦ h ▸ singleton_inl_mem_Lambda1 i)
          (cons_mem_Lambda1_of_mem (.inl i))),
        σ.γ₁, σ.tail⟩ := rfl

/-- When `σ.head = []`, prepending `.inr j` shifts `σ.γ₁` via `tau j`. -/
lemma prependCode_inr_of_head_eq_nil {I J : Type*} (j : J) {σ : Sigma0 I J}
    (h : σ.head = []) :
    prependCode (.inr j) (.inl σ) = .inl ⟨[], Or.inl rfl, tau j σ.γ₁, σ.tail⟩ := by
  rcases σ with ⟨head, hmem, γ₁, tail⟩
  dsimp only at h
  subst h
  rfl

/-- When `σ.head ≠ []`, prepending any symbol `k : I ⊕ J` prepends `k` onto `σ.head` while
preserving `σ.γ₁` and `σ.tail`. -/
lemma prependCode_of_head_ne_nil {I J : Type*} (k : I ⊕ J) {σ : Sigma0 I J}
    (h : σ.head ≠ []) :
    prependCode k (.inl σ) =
      .inl ⟨k :: σ.head,
        Or.inr (cons_mem_Lambda1_of_mem k (σ.head_mem.resolve_left h)),
        σ.γ₁, σ.tail⟩ := by
  rcases σ with ⟨head, hmem, γ₁, tail⟩
  cases k with
  | inl i => rfl
  | inr j =>
    cases head with
    | nil => exact absurd rfl h
    | cons a w => rfl

end SymbolicSubspaces

/-! ### 5. The Point-Attractor Map $g$, Nonexpansiveness, and Branch Inclusion -/

section PointAttractorProperties

variable {I J X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty (I ⊕ J)]

/-- The point-attractor map $g : X \to CB(X)$ sending `x` to `pointAttractor hf x`. -/
@[expose] noncomputable def gPointAttractor {f : I ⊕ J → X → X} (hf : IsMIIFS f) (x : X) :
    Metric.ClosedBoundeds X :=
  pointAttractor hf x

/-- Definitional unfolding of `gPointAttractor`. -/
lemma gPointAttractor_def {f : I ⊕ J → X → X} (hf : IsMIIFS f) :
    gPointAttractor hf = pointAttractor hf := rfl

/-- Evaluation of `gPointAttractor`. -/
@[simp, grind =]
lemma gPointAttractor_eq {f : I ⊕ J → X → X} (hf : IsMIIFS f) (x : X) :
    gPointAttractor hf x = pointAttractor hf x := rfl

/-- Nonexpansiveness (`LipschitzWith 1`) of `gPointAttractor hf : X → Metric.ClosedBoundeds X`. -/
theorem lipschitzWith_gPointAttractor {f : I ⊕ J → X → X} (hf : IsMIIFS f) :
    LipschitzWith 1 (gPointAttractor hf) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, gPointAttractor_eq]
  have h1 := (isMIIFS_iff.mp hf).choose_spec
  rw [isMIIFSWith_iff] at h1
  have hF : LipschitzWith 1 (fractalOp f hf.isBoundedIFS) := by
    have hfun : fractalOp f hf.isBoundedIFS =
        Dynamics.closedBoundedHutchinsonOp f hf.isBoundedIFS :=
      funext (fractalOp_def f hf.isBoundedIFS)
    rw [hfun]
    exact Dynamics.lipschitzWith_closedBoundedHutchinsonOp hf.isBoundedIFS h1.2.2.1
  have hstep : ∀ n : ℕ,
      dist ((fractalOp f hf.isBoundedIFS)^[n] ({x} : Metric.ClosedBoundeds X))
          ((fractalOp f hf.isBoundedIFS)^[n] ({y} : Metric.ClosedBoundeds X)) ≤
        dist x y := fun n ↦ by
    have hiter : LipschitzWith (1 ^ n) ((fractalOp f hf.isBoundedIFS)^[n]) := hF.iterate n
    rw [one_pow] at hiter
    calc dist ((fractalOp f hf.isBoundedIFS)^[n] ({x} : Metric.ClosedBoundeds X))
            ((fractalOp f hf.isBoundedIFS)^[n] ({y} : Metric.ClosedBoundeds X))
        ≤ dist ({x} : Metric.ClosedBoundeds X) ({y} : Metric.ClosedBoundeds X) := by
          simpa using hiter.dist_le_mul {x} {y}
      _ = dist x y := Metric.ClosedBoundeds.dist_singleton_singleton x y
  have htend : Tendsto (fun n : ℕ ↦
      dist ((fractalOp f hf.isBoundedIFS)^[n] ({x} : Metric.ClosedBoundeds X))
        ((fractalOp f hf.isBoundedIFS)^[n] ({y} : Metric.ClosedBoundeds X)))
      atTop (𝓝 (dist (pointAttractor hf x) (pointAttractor hf y))) :=
    (tendsto_iterate_singleton_pointAttractor hf x).dist
      (tendsto_iterate_singleton_pointAttractor hf y)
  exact le_of_tendsto htend (Eventually.of_forall hstep)

/-- Optimal Lipschitz-seminorm bound `Metric.IsLipschitz (gPointAttractor hf)` and
`Metric.lipschitzSeminorm (gPointAttractor hf) ≤ 1`. -/
theorem lemma_2_13 {f : I ⊕ J → X → X} (hf : IsMIIFS f) :
    Metric.IsLipschitz (gPointAttractor hf) ∧
      Metric.lipschitzSeminorm (gPointAttractor hf) ≤ 1 :=
  ⟨(lipschitzWith_gPointAttractor hf).isLipschitz,
    Metric.lipschitzSeminorm_le_coe (lipschitzWith_gPointAttractor hf)⟩

/-- Monotonicity of pointwise attractors along branches: `pointAttractor hf (f k x)` is a subset
of `pointAttractor hf x` for every `x : X` and `k : I ⊕ J`. -/
theorem lemma_2_14 {f : I ⊕ J → X → X} (hf : IsMIIFS f) (x : X) (k : I ⊕ J) :
    (pointAttractor hf (f k x) : Set X) ⊆ (pointAttractor hf x : Set X) := by
  intro y hy
  obtain ⟨u, hu_mem, hu_tend⟩ := (Metric.ClosedBoundeds.mem_iff_exists_tendsto_of_tendsto
    (tendsto_iterate_singleton_pointAttractor hf (f k x))).mp hy
  have hsub : ∀ n : ℕ,
      ((fractalOp f hf.isBoundedIFS)^[n] ({f k x} : Metric.ClosedBoundeds X) : Set X) ⊆
        ((fractalOp f hf.isBoundedIFS)^[n + 1] ({x} : Metric.ClosedBoundeds X) : Set X) := by
    intro n
    conv_lhs => rw [prop_2_8]
    refine closure_minimal (iUnion₂_subset fun w hw ↦ ?_)
      ((fractalOp f hf.isBoundedIFS)^[n + 1] ({x} : Metric.ClosedBoundeds X)).isClosed
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z = f k x := by
      simpa [Metric.ClosedBoundeds.singleton_eq] using hz
    subst hz'
    rw [Dynamics.mem_wordsOfLength_iff] at hw
    have hfun : fractalOp f hf.isBoundedIFS =
        Dynamics.closedBoundedHutchinsonOp f hf.isBoundedIFS :=
      funext (fractalOp_def f hf.isBoundedIFS)
    rw [hfun]
    have hword : wordMap f w (f k x) = Dynamics.wordMap f (w ++ [k]) x := by
      change Dynamics.wordMap f w (f k x) = Dynamics.wordMap f (w ++ [k]) x
      rw [Dynamics.wordMap_append, Function.comp_apply, Dynamics.wordMap_singleton]
    rw [hword]
    exact Dynamics.wordMap_mem_iterate_closedBoundedHutchinsonOp hf.isBoundedIFS
      (by simp [hw]) (by simp [Metric.ClosedBoundeds.singleton_eq])
  exact (prop_2_4_limit_mem (tendsto_iterate_singleton_pointAttractor hf x) y).mpr
    ⟨fun n ↦ n + 1, u, fun _ _ h ↦ Nat.add_lt_add_right h 1,
      fun n ↦ hsub n (hu_mem n), hu_tend⟩

end PointAttractorProperties

end Papers.arxiv_2505_10688
