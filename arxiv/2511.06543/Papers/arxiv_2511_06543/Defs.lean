module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Maronikolakis, "Simultaneous
   Approximation by Finite Blaschke Products and Bounded Universal Functions", arXiv:2511.06543,
   https://arxiv.org/abs/2511.06543. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskAlgebra
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Analysis.Complex.Herglotz
public import TauCeti.Topology.ClusterSet

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.ContinuousMap
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.Montel.Precompact
import TauCeti.Analysis.Convex.ClusterSet
import TauCeti.MeasureTheory.Function.AreaFormula.Circle
import TauCeti.Topology.EMetricSpace.CurveLength

/-!
# Definitions and Infrastructure for Simultaneous Blaschke Approximation and Universal Functions

Foundational definitions, topological spaces, inner-function predicates, universal radial classes,
radial cluster sets, and arclength-zero unit-circle infrastructure for Konstantinos Maronikolakis,
*Simultaneous Approximation by Finite Blaschke Products and Bounded Universal Functions*
(`Blaschke.tex`).

## Main declarations

- **Unit-disc $H^\infty$ unit ball $\mathcal{B}$, zero-free subset $\mathcal{S}$, and Polish/Baire
  topologies**:
  - `Papers.arxiv_2511_06543.discExtendZero`, `Papers.arxiv_2511_06543.unitBallHInfty`,
    `Papers.arxiv_2511_06543.zeroFreeUnitBallHInfty`.
  - `Papers.arxiv_2511_06543.isClosed_unitBallHInfty`,
    `Papers.arxiv_2511_06543.isCompact_unitBallHInfty`,
    `Papers.arxiv_2511_06543.polishSpace_unitBallHInfty`,
    `Papers.arxiv_2511_06543.instPolishSpaceUnitBallHInfty`,
    `Papers.arxiv_2511_06543.instBaireSpaceUnitBallHInfty`.
  - `Papers.arxiv_2511_06543.isGDelta_zeroFreeUnitBallHInfty_subtype`,
    `Papers.arxiv_2511_06543.isGDelta_zeroFreeUnitBallHInfty`,
    `Papers.arxiv_2511_06543.polishSpace_zeroFreeUnitBallHInfty`,
    `Papers.arxiv_2511_06543.instPolishSpaceZeroFreeUnitBallHInfty`,
    `Papers.arxiv_2511_06543.instBaireSpaceZeroFreeUnitBallHInfty`.
- **Boundary continuous unit ball $BC(K)$**:
  - `Papers.arxiv_2511_06543.unitBallContinuousOn`,
    `Papers.arxiv_2511_06543.separableSpace_unitBallContinuousOn`.
- **Finite Blaschke products, infinite Blaschke products, and singular inner functions**:
  - `Papers.arxiv_2511_06543.IsFiniteBlaschkeProduct`,
    `Papers.arxiv_2511_06543.isFiniteBlaschkeProduct_iff_finProd`,
    `Papers.arxiv_2511_06543.finiteBlaschkeToContinuousMap`,
    `Papers.arxiv_2511_06543.finiteBlaschkeToContinuousMap_mem_unitBallHInfty`,
    `Papers.arxiv_2511_06543.finiteBlaschkeToDiskAlgebra`,
    `Papers.arxiv_2511_06543.IsFiniteBlaschkeProduct.mul`.
  - `Papers.arxiv_2511_06543.IsInfiniteBlaschkeProduct`,
    `Papers.arxiv_2511_06543.IsBlaschkeSeq.infinite_range`,
    `Papers.arxiv_2511_06543.IsInfiniteBlaschkeProduct.mem_unitBallHInfty`,
    `Papers.arxiv_2511_06543.IsInfiniteBlaschkeProduct.infinite_zeros`.
  - `Papers.arxiv_2511_06543.singularInnerFunc`,
    `Papers.arxiv_2511_06543.IsSingularInnerOnDisc`,
    `Papers.arxiv_2511_06543.IsSingularInnerOnDisc.mem_zeroFreeUnitBallHInfty`.
- **Universal radial classes and radial cluster sets**:
  - `Papers.arxiv_2511_06543.universalRadialClass`,
    `Papers.arxiv_2511_06543.mem_universalRadialClass_iff_forall_eps`,
    `Papers.arxiv_2511_06543.universalRadialSeqClass`,
    `Papers.arxiv_2511_06543.universalRadialSeqClass_subset_universalRadialClass`.
  - `Papers.arxiv_2511_06543.radialClusterSet`,
    `Papers.arxiv_2511_06543.radialClusterSet_eq_clusterSetOn`,
    `Papers.arxiv_2511_06543.isCompact_isConnected_radialClusterSet_of_mem_unitBallHInfty`.
- **Arclength-zero circle geometry and logarithms**:
  - `Papers.arxiv_2511_06543.exists_notMem_of_hausdorffMeasure_zero`,
    `Papers.arxiv_2511_06543.exists_disjoint_openArcs_of_hausdorffMeasure_zero`,
    `Papers.arxiv_2511_06543.exists_continuous_log_of_hausdorffMeasure_zero`,
    `Papers.arxiv_2511_06543.exists_holomorphic_log_of_mem_zeroFreeUnitBallHInfty`.

## Source correspondence

- `Blaschke.tex`:
  - Section 1 (`lines 117–128`, `134`, `166`): `discExtendZero`, `unitBallHInfty`,
    `unitBallContinuousOn`, `IsFiniteBlaschkeProduct`, `isFiniteBlaschkeProduct_iff_finProd`.
  - Section 2.4 (`lines 350–353`): `zeroFreeUnitBallHInfty`, `singularInnerFunc`,
    `IsSingularInnerOnDisc`, `exists_continuous_log_of_hausdorffMeasure_zero`,
    `exists_holomorphic_log_of_mem_zeroFreeUnitBallHInfty`.
  - Section 3 (`\label{univ}`, `lines 380–395`, `407`, `468–473`):
    `polishSpace_unitBallHInfty`, `polishSpace_zeroFreeUnitBallHInfty`,
    `separableSpace_unitBallContinuousOn`, `IsInfiniteBlaschkeProduct`,
    `universalRadialClass`, `universalRadialSeqClass`, `radialClusterSet`,
    `isCompact_isConnected_radialClusterSet_of_mem_unitBallHInfty`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_06543

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ENNReal NNReal Topology

/-! ### Unit-disc $H^\infty$ ball $\mathcal{B}$, zero-free class $\mathcal{S}$, and Polish spaces -/

section UnitBallHInfty

/-- Zero-extension to $\mathbb{C}$ of a continuous map on the open unit disc
`Metric.ball (0 : ℂ) 1`. -/
noncomputable def discExtendZero (f : C(ball (0 : ℂ) 1, ℂ)) (z : ℂ) : ℂ :=
  by classical exact if hz : z ∈ ball (0 : ℂ) 1 then f ⟨z, hz⟩ else 0

/-- Explicit formula for `discExtendZero`. -/
theorem discExtendZero_def (f : C(ball (0 : ℂ) 1, ℂ)) (z : ℂ) :
    discExtendZero f z = by classical exact if hz : z ∈ ball (0 : ℂ) 1 then f ⟨z, hz⟩ else 0 := rfl

/-- On `Metric.ball (0 : ℂ) 1`, `discExtendZero` agrees with evaluation of `f`. -/
@[simp, grind =]
theorem discExtendZero_of_mem (f : C(ball (0 : ℂ) 1, ℂ)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    discExtendZero f z = f ⟨z, hz⟩ := by classical simp [discExtendZero, hz]

/-- Outside `Metric.ball (0 : ℂ) 1`, `discExtendZero` vanishes. -/
@[simp, grind =]
theorem discExtendZero_of_notMem (f : C(ball (0 : ℂ) 1, ℂ)) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    discExtendZero f z = 0 := by classical simp [discExtendZero, hz]

/-- Evaluation of `discExtendZero f` at the coercion of `z : ball (0 : ℂ) 1`. -/
@[grind =]
theorem discExtendZero_coe (f : C(ball (0 : ℂ) 1, ℂ)) (z : ball (0 : ℂ) 1) :
    discExtendZero f z.1 = f z := discExtendZero_of_mem f z.2

/-- The zero-extension `Complex.discExtendZero f` is continuous on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn_discExtendZero (f : C(ball (0 : ℂ) 1, ℂ)) :
    ContinuousOn (discExtendZero f) (ball (0 : ℂ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (ball (0 : ℂ) 1).domRestrict (discExtendZero f) = f := by
    ext z; exact discExtendZero_coe f z
  exact heq ▸ f.continuous

/-- The closed unit ball $\mathcal{B} = \{f \in H^\infty(\mathbb{D}) : \|f\|_\infty \le 1\}$,
represented inside $C(B(0, 1), \mathbb{C})$ so that it directly inherits the topology of locally
uniform convergence on $B(0, 1)$. -/
def unitBallHInfty : Set C(ball (0 : ℂ) 1, ℂ) :=
  {f | DifferentiableOn ℂ (discExtendZero f) (ball (0 : ℂ) 1) ∧ ∀ z : ball (0 : ℂ) 1, ‖f z‖ ≤ 1}

/-- Explicit set-builder formula for `Complex.unitBallHInfty`. -/
theorem unitBallHInfty_def : unitBallHInfty = {f : C(ball (0 : ℂ) 1, ℂ) |
    DifferentiableOn ℂ (discExtendZero f) (ball (0 : ℂ) 1) ∧ ∀ z : ball (0 : ℂ) 1, ‖f z‖ ≤ 1} := rfl

/-- Membership characterization for `Complex.unitBallHInfty`. -/
@[simp, grind =]
theorem mem_unitBallHInfty_iff {f : C(ball (0 : ℂ) 1, ℂ)} : f ∈ unitBallHInfty ↔
    DifferentiableOn ℂ (discExtendZero f) (ball (0 : ℂ) 1) ∧ ∀ z : ball (0 : ℂ) 1, ‖f z‖ ≤ 1 :=
  Iff.rfl

/-- The subset $\mathcal{S} \subseteq \mathcal{B}$ of zero-free holomorphic functions on $B(0, 1)$
bounded in modulus by $1$. -/
def zeroFreeUnitBallHInfty : Set C(ball (0 : ℂ) 1, ℂ) :=
  {f | f ∈ unitBallHInfty ∧ ∀ z : ball (0 : ℂ) 1, f z ≠ 0}

/-- Explicit set-builder formula for `Complex.zeroFreeUnitBallHInfty`. -/
theorem zeroFreeUnitBallHInfty_def : zeroFreeUnitBallHInfty =
    {f : C(ball (0 : ℂ) 1, ℂ) | f ∈ unitBallHInfty ∧ ∀ z : ball (0 : ℂ) 1, f z ≠ 0} := rfl

/-- Membership characterization for `Complex.zeroFreeUnitBallHInfty`. -/
@[simp, grind =]
theorem mem_zeroFreeUnitBallHInfty_iff {f : C(ball (0 : ℂ) 1, ℂ)} :
    f ∈ zeroFreeUnitBallHInfty ↔ f ∈ unitBallHInfty ∧ ∀ z : ball (0 : ℂ) 1, f z ≠ 0 := Iff.rfl

/-- Every zero-free function in $\mathcal{S}$ belongs to $\mathcal{B}$. -/
theorem zeroFreeUnitBallHInfty_subset_unitBallHInfty :
    zeroFreeUnitBallHInfty ⊆ unitBallHInfty := fun _ hf ↦ hf.1

private lemma isCompact_preimage_ball {K : Set ℂ} (hK_comp : IsCompact K)
    (hK_sub : K ⊆ ball (0 : ℂ) 1) :
    IsCompact ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹' K) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have heq : (Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹' K =
      Set.range (fun x : K ↦ (⟨x.1, hK_sub x.2⟩ : ball (0 : ℂ) 1)) := by
    ext z; exact ⟨fun hz ↦ ⟨⟨z.1, hz⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.2⟩
  exact heq ▸ isCompact_range (continuous_subtype_val.subtype_mk _)

private lemma tendstoLocallyUniformlyOn_discExtendZero {ι : Type*} {l : Filter ι}
    {F : ι → C(ball (0 : ℂ) 1, ℂ)} {f : C(ball (0 : ℂ) 1, ℂ)} (h : Tendsto F l (𝓝 f)) :
    TendstoLocallyUniformlyOn (fun i ↦ discExtendZero (F i)) (discExtendZero f) l
      (ball (0 : ℂ) 1) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
  intro K hK_sub hK_comp
  have hunif := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp h) _
    (isCompact_preimage_ball hK_comp hK_sub)
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  filter_upwards [hunif ε hε] with i hi z hz
  simpa only [discExtendZero_of_mem _ (hK_sub hz)] using hi ⟨z, hK_sub hz⟩ hz

/-- The closed unit ball $\mathcal{B}$ of $H^\infty(\mathbb{D})$ is closed in
$C(B(0, 1), \mathbb{C})$ with respect to the locally uniform topology. -/
theorem isClosed_unitBallHInfty : IsClosed unitBallHInfty := by
  have : LocallyCompactSpace (ball (0 : ℂ) 1) := isOpen_ball.locallyCompactSpace
  rw [← isSeqClosed_iff_isClosed]
  intro F f hF hlim
  have hloc := tendstoLocallyUniformlyOn_discExtendZero hlim
  refine ⟨hloc.differentiableOn (Eventually.of_forall fun n ↦ (hF n).1) isOpen_ball, fun z ↦ ?_⟩
  have hpt : Tendsto (fun n ↦ F n z) atTop (𝓝 (f z)) := by
    simpa only [discExtendZero_coe] using hloc.tendsto_at z.2
  exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hpt)
    (Eventually.of_forall fun n ↦ (hF n).2 z)

/-- Montel compactness: the closed unit ball $\mathcal{B}$ of $H^\infty(\mathbb{D})$ is compact in
$C(B(0, 1), \mathbb{C})$ under the topology of locally uniform convergence. -/
theorem isCompact_unitBallHInfty : IsCompact unitBallHInfty := by
  let F : ↥unitBallHInfty → ℂ → ℂ := fun g ↦ discExtendZero g.1
  have hb : TauCeti.IsLocallyBoundedOn F (ball (0 : ℂ) 1) :=
    TauCeti.isLocallyBoundedOn_of_forall_norm_le fun g z hz ↦ by
      simpa only [F, discExtendZero_of_mem _ hz] using g.2.2 ⟨z, hz⟩
  have hcomp := TauCeti.isCompact_closure_range_of_isLocallyBoundedOn (f := Subtype.val) isOpen_ball
    (fun g ↦ g.2.1) hb (fun g ↦ funext fun z ↦ (discExtendZero_coe g.1 z).symm)
  simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq, isClosed_unitBallHInfty.closure_eq]
    using hcomp

private theorem polishSpace_continuousMap_ball : PolishSpace C(ball (0 : ℂ) 1, ℂ) := by
  have : LocallyCompactSpace (ball (0 : ℂ) 1) := isOpen_ball.locallyCompactSpace
  infer_instance

/-- Equipped with the locally uniform topology, $\mathcal{B}$ (`unitBallHInfty`) is a Polish
space. -/
theorem polishSpace_unitBallHInfty : PolishSpace ↥unitBallHInfty :=
  have := polishSpace_continuousMap_ball; isClosed_unitBallHInfty.polishSpace

/-- Polish space instance on $\mathcal{B}$ (`unitBallHInfty`). -/
scoped instance instPolishSpaceUnitBallHInfty : PolishSpace ↥unitBallHInfty :=
  polishSpace_unitBallHInfty

/-- Baire space instance on $\mathcal{B}$ (`unitBallHInfty`). -/
scoped instance instBaireSpaceUnitBallHInfty : BaireSpace ↥unitBallHInfty := inferInstance

private lemma isGDelta_forall_ne_zero_continuousMap_ball :
    IsGδ {f : C(ball (0 : ℂ) 1, ℂ) | ∀ z : ball (0 : ℂ) 1, f z ≠ 0} := by
  let K : ℕ → Set (ball (0 : ℂ) 1) :=
    fun n ↦ (Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹' closedBall (0 : ℂ) (1 - 1 / ((n : ℝ) + 2))
  have hK_sub : ∀ n : ℕ, closedBall (0 : ℂ) (1 - 1 / ((n : ℝ) + 2)) ⊆ ball (0 : ℂ) 1 :=
    fun n z hz ↦ by
      rw [mem_closedBall_zero_iff] at hz; rw [mem_ball_zero_iff]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) :=
        div_pos zero_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_two)
      linarith
  have hK_comp : ∀ n, IsCompact (K n) := fun n ↦
    isCompact_preimage_ball (isCompact_closedBall _ _) (hK_sub n)
  have heq : {f : C(ball (0 : ℂ) 1, ℂ) | ∀ z : ball (0 : ℂ) 1, f z ≠ 0} =
      ⋂ n : ℕ, {f : C(ball (0 : ℂ) 1, ℂ) | MapsTo f (K n) ({0}ᶜ)} := by
    ext f
    simp only [Set.mem_ofPred_eq, mem_iInter, MapsTo, mem_compl_iff, mem_singleton_iff, K,
      mem_preimage]
    refine ⟨fun hf n z _ ↦ hf z, fun hf z ↦ ?_⟩
    have hz : ‖z.1‖ < 1 := mem_ball_zero_iff.mp z.2
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - ‖z.1‖))
    have h1 : 1 < (n : ℝ) * (1 - ‖z.1‖) := (div_lt_iff₀ (sub_pos.mpr hz)).mp hn
    have h2 : 1 / ((n : ℝ) + 2) ≤ 1 - ‖z.1‖ := by
      rw [div_le_iff₀ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg (α := ℝ) n) zero_lt_two)]
      nlinarith [sub_pos.mpr hz]
    exact hf n (mem_closedBall_zero_iff.mpr (by linarith))
  exact heq ▸ IsGδ.iInter_of_isOpen fun n ↦
    ContinuousMap.isOpen_setOfPred_mapsTo (hK_comp n) isOpen_compl_singleton

/-- Viewed as a subset of $\mathcal{B}$ (`unitBallHInfty`), the zero-free class $\mathcal{S}$
(`zeroFreeUnitBallHInfty`) is a $G_\delta$ set. -/
theorem isGDelta_zeroFreeUnitBallHInfty_subtype :
    IsGδ {f : ↥unitBallHInfty | (f : C(ball (0 : ℂ) 1, ℂ)) ∈ zeroFreeUnitBallHInfty} := by
  have heq : {f : ↥unitBallHInfty | (f : C(ball (0 : ℂ) 1, ℂ)) ∈ zeroFreeUnitBallHInfty} =
      (Subtype.val : ↥unitBallHInfty → C(ball (0 : ℂ) 1, ℂ)) ⁻¹'
        {f : C(ball (0 : ℂ) 1, ℂ) | ∀ z : ball (0 : ℂ) 1, f z ≠ 0} := by ext f; simp
  exact heq ▸ isGDelta_forall_ne_zero_continuousMap_ball.preimage continuous_subtype_val

/-- The zero-free unit ball $\mathcal{S}$ (`zeroFreeUnitBallHInfty`) is a $G_\delta$ subset of
$C(B(0, 1), \mathbb{C})$. -/
theorem isGDelta_zeroFreeUnitBallHInfty : IsGδ zeroFreeUnitBallHInfty :=
  have : LocallyCompactSpace (ball (0 : ℂ) 1) := isOpen_ball.locallyCompactSpace
  isClosed_unitBallHInfty.isGδ.inter isGDelta_forall_ne_zero_continuousMap_ball

/-- Equipped with the locally uniform topology, the zero-free class $\mathcal{S}$
(`zeroFreeUnitBallHInfty`) is a Polish space. -/
theorem polishSpace_zeroFreeUnitBallHInfty : PolishSpace ↥zeroFreeUnitBallHInfty :=
  have := polishSpace_continuousMap_ball; isGDelta_zeroFreeUnitBallHInfty.polishSpace

/-- Polish space instance on $\mathcal{S}$ (`zeroFreeUnitBallHInfty`). -/
scoped instance instPolishSpaceZeroFreeUnitBallHInfty : PolishSpace ↥zeroFreeUnitBallHInfty :=
  polishSpace_zeroFreeUnitBallHInfty

/-- Baire space instance on $\mathcal{S}$ (`zeroFreeUnitBallHInfty`). -/
scoped instance instBaireSpaceZeroFreeUnitBallHInfty : BaireSpace ↥zeroFreeUnitBallHInfty :=
  inferInstance

end UnitBallHInfty

/-! ### Boundary continuous unit ball $BC(K)$ and separability -/

section BoundaryContinuousBall

/-- The closed unit ball $BC(K) = \{\varphi \in C(K, \mathbb{C}) : \|\varphi\|_K \le 1\}$ of
continuous complex-valued functions bounded in modulus by $1$ on $K \subseteq \mathbb{C}$. -/
def unitBallContinuousOn (K : Set ℂ) : Set C(K, ℂ) := {φ | ∀ z : K, ‖φ z‖ ≤ 1}

/-- Explicit set-builder formula for `Complex.unitBallContinuousOn`. -/
theorem unitBallContinuousOn_def (K : Set ℂ) :
    unitBallContinuousOn K = {φ : C(K, ℂ) | ∀ z : K, ‖φ z‖ ≤ 1} := rfl

/-- Membership characterization for `Complex.unitBallContinuousOn`. -/
@[simp, grind =]
theorem mem_unitBallContinuousOn_iff {K : Set ℂ} {φ : C(K, ℂ)} :
    φ ∈ unitBallContinuousOn K ↔ ∀ z : K, ‖φ z‖ ≤ 1 := Iff.rfl

/-- For every compact set $K \subseteq \mathbb{C}$, the closed unit ball $BC(K)$ is separable. -/
theorem separableSpace_unitBallContinuousOn {K : Set ℂ} (hK : IsCompact K) :
    SeparableSpace ↥(unitBallContinuousOn K) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK; infer_instance

end BoundaryContinuousBall

/-! ### Finite Blaschke products, infinite Blaschke products, and singular inner functions -/

section InnerFunctions

/-- A map $B : \mathbb{C} \to \mathbb{C}$ is a (nonconstant) *finite Blaschke product* if it has
the form $\zeta \prod_{a \in A} \frac{z - a}{1 - \overline{a} z}$ for a unimodular constant
$\zeta \in \mathbb{T}$ and a nonempty finite multiset $A$ of points in $B(0, 1)$. -/
def IsFiniteBlaschkeProduct (B : ℂ → ℂ) : Prop :=
  ∃ (u : Circle) (A : Multiset ℂ), IsUnitDiscBlaschkeZeros A ∧ A ≠ 0 ∧ B = blaschkeProduct u A

/-- Explicit propositional formula for `Complex.IsFiniteBlaschkeProduct`. -/
theorem isFiniteBlaschkeProduct_def (B : ℂ → ℂ) : IsFiniteBlaschkeProduct B =
    (∃ (u : Circle) (A : Multiset ℂ), IsUnitDiscBlaschkeZeros A ∧ A ≠ 0 ∧
      B = blaschkeProduct u A) := rfl

/-- Equivalence characterization for `Complex.IsFiniteBlaschkeProduct`. -/
@[simp, grind =]
theorem isFiniteBlaschkeProduct_iff {B : ℂ → ℂ} : IsFiniteBlaschkeProduct B ↔
    ∃ (u : Circle) (A : Multiset ℂ), IsUnitDiscBlaschkeZeros A ∧ A ≠ 0 ∧
      B = blaschkeProduct u A := Iff.rfl

/-- Equivalence between `Complex.IsFiniteBlaschkeProduct` and the indexed product representation
$z \mapsto \zeta \prod_{k = 0}^n \frac{z - w_k}{1 - \overline{w_k} z}$ with $w_k \in B(0, 1)$. -/
theorem isFiniteBlaschkeProduct_iff_finProd (B : ℂ → ℂ) :
    IsFiniteBlaschkeProduct B ↔
      ∃ (ζ : Circle) (n : ℕ) (w : Fin (n + 1) → ℂ),
        (∀ k, w k ∈ ball (0 : ℂ) 1) ∧
          B = fun z ↦ (ζ : ℂ) * ∏ k : Fin (n + 1), (z - w k) / (1 - starRingEnd ℂ (w k) * z) := by
  constructor
  · rintro ⟨u, A, hA, hne, rfl⟩
    induction A using Multiset.induction_on with
    | empty => exact absurd rfl hne
    | cons a s ih =>
      rw [isUnitDiscBlaschkeZeros_cons] at hA
      by_cases hs0 : s = 0
      · subst hs0
        refine ⟨u, 0, fun _ ↦ a, fun _ ↦ mem_ball_zero_iff.mpr hA.1, ?_⟩
        ext z; simp [blaschkeProduct_singleton, blaschkeFactor_def]
      · obtain ⟨ζ', n, w, hw, heq⟩ := ih hA.2 hs0
        refine ⟨ζ', n + 1, Fin.cons a w, fun k ↦ ?_, ?_⟩
        · refine Fin.cases ?_ (fun j ↦ ?_) k
          · simpa using mem_ball_zero_iff.mpr hA.1
          · simpa using hw j
        · ext z
          rw [blaschkeProduct_cons, heq, Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, blaschkeFactor_def]; ring
  · rintro ⟨ζ, n, w, hw, rfl⟩
    refine ⟨ζ, (Finset.univ : Finset (Fin (n + 1))).val.map w, ?_, ?_, ?_⟩
    · rw [isUnitDiscBlaschkeZeros_iff]
      intro a ha; obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp ha
      exact mem_ball_zero_iff.mp (hw k)
    · intro h0
      have hmem : w 0 ∈ (Finset.univ : Finset (Fin (n + 1))).val.map w :=
        Multiset.mem_map.mpr ⟨0, Finset.mem_val.mpr (Finset.mem_univ (0 : Fin (n + 1))), rfl⟩
      exact Multiset.notMem_zero _ (h0 ▸ hmem)
    · ext z
      simp [blaschkeProduct_def, Finset.prod_eq_multiset_prod, Function.comp_def,
        blaschkeFactor_def]

/-- Every finite Blaschke product is complex-differentiable on $\overline{B(0, 1)}$. -/
theorem IsFiniteBlaschkeProduct.differentiableOn_closedBall {B : ℂ → ℂ}
    (hB : IsFiniteBlaschkeProduct B) : DifferentiableOn ℂ B (closedBall (0 : ℂ) 1) := by
  rcases hB with ⟨u, A, hA, _, rfl⟩; exact differentiableOn_blaschkeProduct_closedBall u hA

/-- Every finite Blaschke product is holomorphic on $B(0, 1)$. -/
theorem IsFiniteBlaschkeProduct.differentiableOn_ball {B : ℂ → ℂ} (hB : IsFiniteBlaschkeProduct B) :
    DifferentiableOn ℂ B (ball (0 : ℂ) 1) :=
  hB.differentiableOn_closedBall.mono ball_subset_closedBall

/-- Every finite Blaschke product is continuous on $\overline{B(0, 1)}$. -/
theorem IsFiniteBlaschkeProduct.continuousOn_closedBall {B : ℂ → ℂ}
    (hB : IsFiniteBlaschkeProduct B) : ContinuousOn B (closedBall (0 : ℂ) 1) :=
  hB.differentiableOn_closedBall.continuousOn

/-- Every finite Blaschke product has modulus $1$ at every point of the unit circle. -/
theorem IsFiniteBlaschkeProduct.norm_eq_one_of_mem_sphere {B : ℂ → ℂ}
    (hB : IsFiniteBlaschkeProduct B) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) : ‖B z‖ = 1 := by
  rcases hB with ⟨u, A, hA, _, rfl⟩; exact norm_blaschkeProduct_eq_one u hA hz

/-- Every finite Blaschke product maps $B(0, 1)$ strictly inside $B(0, 1)$. -/
theorem IsFiniteBlaschkeProduct.norm_lt_one_of_mem_ball {B : ℂ → ℂ}
    (hB : IsFiniteBlaschkeProduct B) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : ‖B z‖ < 1 := by
  rcases hB with ⟨u, A, hA, hne, rfl⟩; exact norm_blaschkeProduct_lt_one u hA hne hz

/-- Every finite Blaschke product has modulus at most $1$ on $\overline{B(0, 1)}$. -/
theorem IsFiniteBlaschkeProduct.norm_le_one_of_mem_closedBall {B : ℂ → ℂ}
    (hB : IsFiniteBlaschkeProduct B) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : ‖B z‖ ≤ 1 := by
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz) with hlt | heq
  · exact (hB.norm_lt_one_of_mem_ball (mem_ball_zero_iff.mpr hlt)).le
  · exact (hB.norm_eq_one_of_mem_sphere (mem_sphere_zero_iff_norm.mpr heq)).le

/-- Continuous restriction of a finite Blaschke product to the open unit disc $B(0, 1)$. -/
noncomputable def finiteBlaschkeToContinuousMap (B : ℂ → ℂ) (hB : IsFiniteBlaschkeProduct B) :
    C(ball (0 : ℂ) 1, ℂ) :=
  ⟨(ball (0 : ℂ) 1).domRestrict B, hB.differentiableOn_ball.continuousOn.domRestrict⟩

/-- Explicit definition of `Complex.finiteBlaschkeToContinuousMap`. -/
theorem finiteBlaschkeToContinuousMap_def (B : ℂ → ℂ) (hB : IsFiniteBlaschkeProduct B) :
    finiteBlaschkeToContinuousMap B hB =
      ⟨(ball (0 : ℂ) 1).domRestrict B, hB.differentiableOn_ball.continuousOn.domRestrict⟩ := rfl

/-- Pointwise evaluation of `Complex.finiteBlaschkeToContinuousMap`. -/
@[simp, grind =]
theorem finiteBlaschkeToContinuousMap_apply (B : ℂ → ℂ) (hB : IsFiniteBlaschkeProduct B)
    (z : ball (0 : ℂ) 1) : finiteBlaschkeToContinuousMap B hB z = B z.1 := rfl

/-- The restriction of any finite Blaschke product to $B(0, 1)$ belongs to $\mathcal{B}$
(`unitBallHInfty`). -/
theorem finiteBlaschkeToContinuousMap_mem_unitBallHInfty (B : ℂ → ℂ)
    (hB : IsFiniteBlaschkeProduct B) : finiteBlaschkeToContinuousMap B hB ∈ unitBallHInfty :=
  ⟨hB.differentiableOn_ball.congr fun _ hz ↦ by simp [hz],
    fun z ↦ (hB.norm_lt_one_of_mem_ball z.2).le⟩

/-- Bundled element of the disc algebra `Complex.DiskAlgebra` induced by a finite Blaschke
product. -/
noncomputable def finiteBlaschkeToDiskAlgebra (B : ℂ → ℂ) (hB : IsFiniteBlaschkeProduct B) :
    DiskAlgebra :=
  ⟨⟨(closedBall (0 : ℂ) 1).domRestrict B, hB.continuousOn_closedBall.domRestrict⟩, by
    rw [mem_diskAlgebra_iff]
    exact hB.differentiableOn_ball.congr fun z hz ↦ by
      rw [diskZeroExtend_of_mem _ (ball_subset_closedBall hz)]; rfl⟩

/-- Explicit formula for `Complex.finiteBlaschkeToDiskAlgebra`. -/
theorem finiteBlaschkeToDiskAlgebra_def (B : ℂ → ℂ) (hB : IsFiniteBlaschkeProduct B) :
    (finiteBlaschkeToDiskAlgebra B hB).1 =
      ⟨(closedBall (0 : ℂ) 1).domRestrict B, hB.continuousOn_closedBall.domRestrict⟩ := rfl

/-- Pointwise evaluation of `Complex.finiteBlaschkeToDiskAlgebra`. -/
@[simp, grind =]
theorem coe_finiteBlaschkeToDiskAlgebra_apply (B : ℂ → ℂ) (hB : IsFiniteBlaschkeProduct B)
    (z : closedBall (0 : ℂ) 1) : (finiteBlaschkeToDiskAlgebra B hB).1 z = B z.1 := rfl

/-- Every finite Blaschke product has supremum norm $1$ in `Complex.DiskAlgebra`. -/
theorem norm_finiteBlaschkeToDiskAlgebra_eq_one (B : ℂ → ℂ) (hB : IsFiniteBlaschkeProduct B) :
    ‖finiteBlaschkeToDiskAlgebra B hB‖ = 1 := by
  apply le_antisymm
  · exact (ContinuousMap.norm_le _ zero_le_one).mpr fun z ↦ hB.norm_le_one_of_mem_closedBall z.2
  · have h1c : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    have h1s : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    calc (1 : ℝ) = ‖B 1‖ := (hB.norm_eq_one_of_mem_sphere h1s).symm
      _ = ‖(finiteBlaschkeToDiskAlgebra B hB).1 ⟨1, h1c⟩‖ := rfl
      _ ≤ ‖finiteBlaschkeToDiskAlgebra B hB‖ :=
        ContinuousMap.norm_coe_le_norm (finiteBlaschkeToDiskAlgebra B hB).1 ⟨1, h1c⟩

/-- The pointwise product of two finite Blaschke products is a finite Blaschke product. -/
theorem IsFiniteBlaschkeProduct.mul {B₁ B₂ : ℂ → ℂ} (h₁ : IsFiniteBlaschkeProduct B₁)
    (h₂ : IsFiniteBlaschkeProduct B₂) : IsFiniteBlaschkeProduct (B₁ * B₂) := by
  rcases h₁ with ⟨u₁, A₁, hA₁, hne₁, rfl⟩; rcases h₂ with ⟨u₂, A₂, hA₂, _, rfl⟩
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne₁
  refine ⟨u₁ * u₂, A₁ + A₂, isUnitDiscBlaschkeZeros_add.mpr ⟨hA₁, hA₂⟩,
    fun h0 ↦ Multiset.notMem_zero a (h0 ▸ Multiset.mem_add.mpr (Or.inl ha)), ?_⟩
  ext z; exact blaschkeProduct_mul_blaschkeProduct u₁ u₂ A₁ A₂ z

/-- A continuous map $B \in C(B(0, 1), \mathbb{C})$ is an *infinite Blaschke product* if it arises
from a unimodular phase $u \in \mathbb{T}$ and a $\mathbb{N}$-indexed Blaschke sequence
$z : \mathbb{N} \to B(0, 1)$. -/
def IsInfiniteBlaschkeProduct (B : C(ball (0 : ℂ) 1, ℂ)) : Prop :=
  ∃ (u : Circle) (z : ℕ → ℂ), IsBlaschkeSeq z ∧ ∀ w : ball (0 : ℂ) 1, B w = blaschkeSeqMap u z w.1

/-- Explicit propositional formula for `Complex.IsInfiniteBlaschkeProduct`. -/
theorem isInfiniteBlaschkeProduct_def (B : C(ball (0 : ℂ) 1, ℂ)) : IsInfiniteBlaschkeProduct B =
    (∃ (u : Circle) (z : ℕ → ℂ), IsBlaschkeSeq z ∧
      ∀ w : ball (0 : ℂ) 1, B w = blaschkeSeqMap u z w.1) := rfl

/-- Equivalence characterization for `Complex.IsInfiniteBlaschkeProduct`. -/
@[simp, grind =]
theorem isInfiniteBlaschkeProduct_iff {B : C(ball (0 : ℂ) 1, ℂ)} : IsInfiniteBlaschkeProduct B ↔
    ∃ (u : Circle) (z : ℕ → ℂ), IsBlaschkeSeq z ∧
      ∀ w : ball (0 : ℂ) 1, B w = blaschkeSeqMap u z w.1 := Iff.rfl

/-- Every $\mathbb{N}$-indexed Blaschke sequence $z : \mathbb{N} \to B(0, 1)$ has infinite range,
since $\sum_{n=0}^\infty (1 - \|z_n\|) < \infty$ forces $\|z_n\| \to 1$. -/
theorem IsBlaschkeSeq.infinite_range {z : ℕ → ℂ} (hz : IsBlaschkeSeq z) :
    (Set.range z).Infinite := by
  obtain ⟨hz_ball, hz_sum⟩ := isBlaschkeSeq_iff.mp hz
  intro hfin
  have hne : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr (Set.range_nonempty z)
  obtain ⟨w₀, hw₀_mem, hw₀_max⟩ := hfin.toFinset.exists_max_image (fun w : ℂ ↦ ‖w‖) hne
  obtain ⟨n₀, rfl⟩ := hfin.mem_toFinset.mp hw₀_mem
  have hpos : 0 < 1 - ‖z n₀‖ := sub_pos.mpr (mem_ball_zero_iff.mp (hz_ball n₀))
  obtain ⟨N, hN⟩ :=
    (tendsto_order.mp hz_sum.tendsto_atTop_zero).2 (1 - ‖z n₀‖) hpos |>.exists_forall_of_atTop
  linarith [hN N le_rfl, hw₀_max (z N) (hfin.mem_toFinset.mpr ⟨N, rfl⟩)]

/-- Every infinite Blaschke product belongs to $\mathcal{B}$ (`unitBallHInfty`). -/
theorem IsInfiniteBlaschkeProduct.mem_unitBallHInfty {B : C(ball (0 : ℂ) 1, ℂ)}
    (hB : IsInfiniteBlaschkeProduct B) : B ∈ unitBallHInfty := by
  rcases hB with ⟨u, z, hz, hBw⟩
  refine ⟨(isBoundedHolomorphicOn_blaschkeSeqMap u hz).differentiableOn.congr fun w hw ↦ ?_,
    fun w ↦ ?_⟩
  · rw [discExtendZero_of_mem _ hw, hBw ⟨w, hw⟩]
  · rw [hBw w, ← coe_blaschkeSeqHInfty_apply u hz w]
    exact (BoundedContinuousFunction.norm_coe_le_norm (blaschkeSeqHInfty u hz).1 w).trans
      (norm_blaschkeSeqHInfty_le_one u hz)

/-- Every infinite Blaschke product has infinitely many distinct zeros in $B(0, 1)$. -/
theorem IsInfiniteBlaschkeProduct.infinite_zeros {B : C(ball (0 : ℂ) 1, ℂ)}
    (hB : IsInfiniteBlaschkeProduct B) : {w : ball (0 : ℂ) 1 | B w = 0}.Infinite := by
  rcases hB with ⟨u, z, hz, hBw⟩
  have hz_ball := (isBlaschkeSeq_iff.mp hz).1
  have hsub : Set.range z ⊆ (Subtype.val : ball (0 : ℂ) 1 → ℂ) '' {w | B w = 0} := by
    rintro _ ⟨n, rfl⟩
    let wn : ball (0 : ℂ) 1 := ⟨z n, hz_ball n⟩
    refine ⟨wn, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, hBw wn, ← coe_blaschkeSeqHInfty_apply u hz wn]
    exact (coe_blaschkeSeqHInfty_eq_zero_iff u hz wn).mpr ⟨n, rfl⟩
  exact (IsBlaschkeSeq.infinite_range hz |>.mono hsub).of_image Subtype.val

/-- The planar singular inner function
$S_{u, \mu}(z) := u \exp\left(-\int_{\mathbb{T}} \frac{w + z}{w - z}\, d\mu(w)\right)$ associated to
a unimodular phase $u \in \mathbb{T}$ and a measure $\mu$ on `Circle`. -/
noncomputable def singularInnerFunc (u : Circle) (μ : Measure Circle) (z : ℂ) : ℂ :=
  (u : ℂ) * exp (-μ.herglotzTransform z)

/-- Explicit formula for `Complex.singularInnerFunc`. -/
theorem singularInnerFunc_def (u : Circle) (μ : Measure Circle) (z : ℂ) :
    singularInnerFunc u μ z = (u : ℂ) * exp (-μ.herglotzTransform z) := rfl

/-- A continuous map $S \in C(B(0, 1), \mathbb{C})$ is a *singular inner function on the unit disc*
if it has the form `singularInnerFunc u μ` on $B(0, 1)$ for a unimodular phase $u \in \mathbb{T}$
and a finite positive measure $\mu$ on `Circle` that is mutually singular with respect to normalized
arclength measure. -/
def IsSingularInnerOnDisc (S : C(ball (0 : ℂ) 1, ℂ)) : Prop :=
  ∃ (u : Circle) (μ : Measure Circle),
    IsFiniteMeasure μ ∧ μ ⟂ₘ TauCeti.circleDensityMeasure 1 ∧
      ∀ z : ball (0 : ℂ) 1, S z = singularInnerFunc u μ z.1

/-- Explicit propositional formula for `Complex.IsSingularInnerOnDisc`. -/
theorem isSingularInnerOnDisc_def (S : C(ball (0 : ℂ) 1, ℂ)) : IsSingularInnerOnDisc S =
    (∃ (u : Circle) (μ : Measure Circle), IsFiniteMeasure μ ∧
      μ ⟂ₘ TauCeti.circleDensityMeasure 1 ∧
      ∀ z : ball (0 : ℂ) 1, S z = singularInnerFunc u μ z.1) := rfl

/-- Equivalence characterization for `Complex.IsSingularInnerOnDisc`. -/
@[simp, grind =]
theorem isSingularInnerOnDisc_iff {S : C(ball (0 : ℂ) 1, ℂ)} : IsSingularInnerOnDisc S ↔
    ∃ (u : Circle) (μ : Measure Circle), IsFiniteMeasure μ ∧
      μ ⟂ₘ TauCeti.circleDensityMeasure 1 ∧
      ∀ z : ball (0 : ℂ) 1, S z = singularInnerFunc u μ z.1 := Iff.rfl

/-- Every singular inner function on $B(0, 1)$ belongs to the zero-free unit ball $\mathcal{S}$
(`zeroFreeUnitBallHInfty`). -/
theorem IsSingularInnerOnDisc.mem_zeroFreeUnitBallHInfty {S : C(ball (0 : ℂ) 1, ℂ)}
    (hS : IsSingularInnerOnDisc S) : S ∈ zeroFreeUnitBallHInfty := by
  rcases hS with ⟨u, μ, hfin, _, hSz⟩
  have hdiff : DifferentiableOn ℂ (singularInnerFunc u μ) (ball (0 : ℂ) 1) :=
    (differentiableOn_const (u : ℂ)).mul (μ.differentiableOn_herglotzTransform.neg.cexp)
  refine ⟨⟨hdiff.congr fun w hw ↦ ?_, fun z ↦ ?_⟩, fun z ↦ ?_⟩
  · rw [discExtendZero_of_mem _ hw, hSz ⟨w, hw⟩]
  · rw [hSz z, singularInnerFunc_def, norm_mul, Circle.norm_coe, one_mul, Complex.norm_exp, neg_re]
    exact Real.exp_le_one_iff.mpr (by linarith [μ.re_herglotzTransform_nonneg z.2])
  · rw [hSz z, singularInnerFunc_def]
    exact mul_ne_zero (Circle.coe_ne_zero u) (Complex.exp_ne_zero _)

end InnerFunctions

/-! ### Universal radial classes $\mathcal{U}_K$, $\mathcal{U}_K(\rho)$, and radial cluster sets -/

section UniversalRadialAndClusterSets

/-- The universal radial approximation class $\mathcal{U}_K \subseteq \mathcal{B}$ of functions
$f \in \mathcal{B}$ whose radial dilates $z \mapsto f(r_n z)$ ($r_n \in (0, 1)$, $r_n \to 1$) can
approximate every $\varphi \in BC(K)$ uniformly on $K$. -/
def universalRadialClass (K : Set ℂ) : Set C(ball (0 : ℂ) 1, ℂ) :=
  {f | f ∈ unitBallHInfty ∧ ∀ φ ∈ unitBallContinuousOn K,
    ∃ r : ℕ → ℝ, (∀ n, r n ∈ Ioo (0 : ℝ) 1) ∧ Tendsto r atTop (𝓝 1) ∧
      TendstoUniformly (fun n (z : K) ↦ discExtendZero f ((r n : ℂ) * z.1)) φ atTop}

/-- Explicit set-builder formula for `Complex.universalRadialClass`. -/
theorem universalRadialClass_def (K : Set ℂ) : universalRadialClass K =
    {f : C(ball (0 : ℂ) 1, ℂ) | f ∈ unitBallHInfty ∧ ∀ φ ∈ unitBallContinuousOn K,
      ∃ r : ℕ → ℝ, (∀ n, r n ∈ Ioo (0 : ℝ) 1) ∧ Tendsto r atTop (𝓝 1) ∧
        TendstoUniformly (fun n (z : K) ↦ discExtendZero f ((r n : ℂ) * z.1)) φ atTop} := rfl

/-- Membership characterization for `Complex.universalRadialClass`. -/
@[simp, grind =]
theorem mem_universalRadialClass_iff {K : Set ℂ} {f : C(ball (0 : ℂ) 1, ℂ)} :
    f ∈ universalRadialClass K ↔ f ∈ unitBallHInfty ∧ ∀ φ ∈ unitBallContinuousOn K,
      ∃ r : ℕ → ℝ, (∀ n, r n ∈ Ioo (0 : ℝ) 1) ∧ Tendsto r atTop (𝓝 1) ∧
        TendstoUniformly (fun n (z : K) ↦ discExtendZero f ((r n : ℂ) * z.1)) φ atTop := Iff.rfl

/-- Quantitative $\varepsilon$-characterization of membership in `Complex.universalRadialClass`. -/
theorem mem_universalRadialClass_iff_forall_eps {K : Set ℂ} {f : C(ball (0 : ℂ) 1, ℂ)} :
    f ∈ universalRadialClass K ↔ f ∈ unitBallHInfty ∧ ∀ φ ∈ unitBallContinuousOn K,
      ∃ r : ℕ → ℝ, (∀ n, r n ∈ Ioo (0 : ℝ) 1) ∧ Tendsto r atTop (𝓝 1) ∧
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ z : K, ‖discExtendZero f ((r n : ℂ) * z.1) - φ z‖ < ε := by
  rw [mem_universalRadialClass_iff]
  refine and_congr_right' (forall₂_congr fun φ _ ↦ exists_congr fun r ↦
    and_congr_right' (and_congr_right' ?_))
  rw [Metric.tendstoUniformly_iff]
  exact forall₂_congr fun ε _ ↦ Filter.eventually_congr (Eventually.of_forall fun _ ↦
    forall_congr' fun _ ↦ by rw [dist_comm, dist_eq_norm])

/-- The prescribed-sequence universal radial class $\mathcal{U}_K(\rho) \subseteq \mathcal{B}$
associated to $K \subseteq \mathbb{C}$ and a radial sequence $\rho : \mathbb{N} \to \mathbb{R}$. -/
def universalRadialSeqClass (K : Set ℂ) (ρ : ℕ → ℝ) : Set C(ball (0 : ℂ) 1, ℂ) :=
  {f | f ∈ unitBallHInfty ∧ ∀ φ ∈ unitBallContinuousOn K,
    ∃ lam : ℕ → ℕ, StrictMono lam ∧
      TendstoUniformly (fun n (z : K) ↦ discExtendZero f ((ρ (lam n) : ℂ) * z.1)) φ atTop}

/-- Explicit set-builder formula for `Complex.universalRadialSeqClass`. -/
theorem universalRadialSeqClass_def (K : Set ℂ) (ρ : ℕ → ℝ) : universalRadialSeqClass K ρ =
    {f : C(ball (0 : ℂ) 1, ℂ) | f ∈ unitBallHInfty ∧ ∀ φ ∈ unitBallContinuousOn K,
      ∃ lam : ℕ → ℕ, StrictMono lam ∧
        TendstoUniformly (fun n (z : K) ↦ discExtendZero f ((ρ (lam n) : ℂ) * z.1)) φ atTop} := rfl

/-- Membership characterization for `Complex.universalRadialSeqClass`. -/
@[simp, grind =]
theorem mem_universalRadialSeqClass_iff {K : Set ℂ} {ρ : ℕ → ℝ} {f : C(ball (0 : ℂ) 1, ℂ)} :
    f ∈ universalRadialSeqClass K ρ ↔ f ∈ unitBallHInfty ∧ ∀ φ ∈ unitBallContinuousOn K,
      ∃ lam : ℕ → ℕ, StrictMono lam ∧
        TendstoUniformly (fun n (z : K) ↦ discExtendZero f ((ρ (lam n) : ℂ) * z.1)) φ atTop :=
  Iff.rfl

/-- Quantitative $\varepsilon$-characterization of membership in
`Complex.universalRadialSeqClass`. -/
theorem mem_universalRadialSeqClass_iff_forall_eps {K : Set ℂ} {ρ : ℕ → ℝ}
    {f : C(ball (0 : ℂ) 1, ℂ)} :
    f ∈ universalRadialSeqClass K ρ ↔ f ∈ unitBallHInfty ∧ ∀ φ ∈ unitBallContinuousOn K,
      ∃ lam : ℕ → ℕ, StrictMono lam ∧
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ z : K, ‖discExtendZero f ((ρ (lam n) : ℂ) * z.1) - φ z‖ < ε := by
  rw [mem_universalRadialSeqClass_iff]
  refine and_congr_right' (forall₂_congr fun φ _ ↦ exists_congr fun lam ↦ and_congr_right' ?_)
  rw [Metric.tendstoUniformly_iff]
  exact forall₂_congr fun ε _ ↦ Filter.eventually_congr (Eventually.of_forall fun _ ↦
    forall_congr' fun _ ↦ by rw [dist_comm, dist_eq_norm])

/-- Whenever $\rho_n \in (0, 1)$ for all $n$ and $\rho_n \to 1$, the prescribed-sequence universal
class $\mathcal{U}_K(\rho)$ is contained in $\mathcal{U}_K$. -/
theorem universalRadialSeqClass_subset_universalRadialClass {K : Set ℂ} {ρ : ℕ → ℝ}
    (hρ_mem : ∀ n, ρ n ∈ Ioo (0 : ℝ) 1) (hρ_lim : Tendsto ρ atTop (𝓝 1)) :
    universalRadialSeqClass K ρ ⊆ universalRadialClass K := by
  rintro f ⟨hf, huniv⟩
  refine ⟨hf, fun φ hφ ↦ ?_⟩
  obtain ⟨lam, hlam, hlim⟩ := huniv φ hφ
  exact ⟨fun n ↦ ρ (lam n), fun n ↦ hρ_mem (lam n), hρ_lim.comp hlam.tendsto_atTop, hlim⟩

/-- The *radial cluster set* of $f : \mathbb{C} \to \mathbb{C}$ at $\zeta \in \mathbb{C}$,
consisting of all sequential limits $\lim_{n \to \infty} f(r_n \zeta)$ along $r_n \in (0, 1)$ with
$r_n \to 1$. -/
def radialClusterSet (f : ℂ → ℂ) (ζ : ℂ) : Set ℂ :=
  {w | ∃ r : ℕ → ℝ, (∀ n, r n ∈ Ioo (0 : ℝ) 1) ∧ Tendsto r atTop (𝓝 1) ∧
    Tendsto (fun n ↦ f ((r n : ℂ) * ζ)) atTop (𝓝 w)}

/-- Explicit set-builder formula for `Complex.radialClusterSet`. -/
theorem radialClusterSet_def (f : ℂ → ℂ) (ζ : ℂ) : radialClusterSet f ζ =
    {w : ℂ | ∃ r : ℕ → ℝ, (∀ n, r n ∈ Ioo (0 : ℝ) 1) ∧ Tendsto r atTop (𝓝 1) ∧
      Tendsto (fun n ↦ f ((r n : ℂ) * ζ)) atTop (𝓝 w)} := rfl

/-- Membership characterization for `Complex.radialClusterSet`. -/
@[simp, grind =]
theorem mem_radialClusterSet_iff {f : ℂ → ℂ} {ζ w : ℂ} : w ∈ radialClusterSet f ζ ↔
    ∃ r : ℕ → ℝ, (∀ n, r n ∈ Ioo (0 : ℝ) 1) ∧ Tendsto r atTop (𝓝 1) ∧
      Tendsto (fun n ↦ f ((r n : ℂ) * ζ)) atTop (𝓝 w) := Iff.rfl

/-- At every unit-circle point $\zeta \in S^1$, `Complex.radialClusterSet f ζ` coincides with
`TauCeti.clusterSetOn` along the open radial segment $\{r \zeta : r \in (0, 1)\}$. -/
theorem radialClusterSet_eq_clusterSetOn (f : ℂ → ℂ) {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    radialClusterSet f ζ =
      TauCeti.clusterSetOn f ((fun r : ℝ ↦ (r : ℂ) * ζ) '' Ioo (0 : ℝ) 1) ζ := by
  have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  ext w; rw [mem_radialClusterSet_iff, TauCeti.mem_clusterSetOn_iff_forall_exists]; constructor
  · rintro ⟨r, hr_mem, hr_lim, hfw⟩ ε hε δ hδ
    have hz_lim : Tendsto (fun n ↦ (r n : ℂ) * ζ) atTop (𝓝 ζ) := by
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hr_lim).mul_const ζ
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hz_lim δ hδ
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hfw ε hε
    exact ⟨(r (max N₁ N₂) : ℂ) * ζ, ⟨r (max N₁ N₂), hr_mem _, rfl⟩,
      hN₁ _ (le_max_left _ _), hN₂ _ (le_max_right _ _)⟩
  · intro h
    have hex : ∀ n : ℕ, ∃ r ∈ Ioo (0 : ℝ) 1, dist ((r : ℂ) * ζ) ζ < 1 / ((n : ℝ) + 1) ∧
        dist (f ((r : ℂ) * ζ)) w < 1 / ((n : ℝ) + 1) := fun n ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) :=
        div_pos zero_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)
      obtain ⟨_, ⟨r, hr, rfl⟩, hdz, hdf⟩ := h _ hpos _ hpos
      exact ⟨r, hr, hdz, hdf⟩
    choose r hr_mem hdz hdf using hex
    have h1_lim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hz_lim : Tendsto (fun n ↦ (r n : ℂ) * ζ) atTop (𝓝 ζ) :=
      tendsto_iff_dist_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hdz n).le) h1_lim
    have hr_lim : Tendsto r atTop (𝓝 1) := by
      have hnorm := hζ_norm ▸ continuous_norm.continuousAt.tendsto.comp hz_lim
      refine hnorm.congr fun n ↦ ?_
      rw [Function.comp_apply, norm_mul, hζ_norm, mul_one, Complex.norm_of_nonneg (hr_mem n).1.le]
    exact ⟨r, hr_mem, hr_lim, tendsto_iff_dist_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hdf n).le) h1_lim⟩

/-- For every $f \in \mathcal{B}$ and $\zeta \in S^1$, the radial cluster set of $f$ at $\zeta$ is a
nonempty, compact, connected subset of $\overline{B(0, 1)}$. -/
theorem isCompact_isConnected_radialClusterSet_of_mem_unitBallHInfty
    {f : C(ball (0 : ℂ) 1, ℂ)} (hf : f ∈ unitBallHInfty) {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    (radialClusterSet (discExtendZero f) ζ).Nonempty ∧
      IsCompact (radialClusterSet (discExtendZero f) ζ) ∧
      IsConnected (radialClusterSet (discExtendZero f) ζ) ∧
      radialClusterSet (discExtendZero f) ζ ⊆ closedBall (0 : ℂ) 1 := by
  have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  let U : Set ℂ := (fun r : ℝ ↦ (r : ℂ) * ζ) '' Ioo (0 : ℝ) 1
  rw [radialClusterSet_eq_clusterSetOn (discExtendZero f) hζ]
  have hU_ball : U ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨r, hr, rfl⟩
    rw [mem_ball_zero_iff, norm_mul, hζ_norm, mul_one, Complex.norm_of_nonneg hr.1.le]; exact hr.2
  have hMaps : MapsTo (discExtendZero f) U (closedBall (0 : ℂ) 1) := fun z hz ↦ by
    rw [mem_closedBall_zero_iff, discExtendZero_of_mem f (hU_ball hz)]; exact hf.2 ⟨z, hU_ball hz⟩
  let L : ℝ →ₗ[ℝ] ℂ :=
    { toFun := fun r ↦ (r : ℂ) * ζ
      map_add' := fun x y ↦ by push_cast; ring
      map_smul' := fun c x ↦ by simp [Algebra.smul_def, mul_assoc] }
  have hζ_cl : ζ ∈ closure U := by
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n : ℕ ↦ ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * ζ, fun n ↦ ⟨1 - 1 / ((n : ℝ) + 2),
      ⟨?_, sub_lt_self 1 (div_pos zero_lt_one
        (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_two))⟩, rfl⟩, ?_⟩
    · linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
        (by linarith [Nat.cast_nonneg (α := ℝ) n] : (2 : ℝ) ≤ (n : ℝ) + 2)]
    · have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)).congr fun n ↦ by
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
      have hr : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).mul_const ζ
  have hK : IsCompact (closedBall (0 : ℂ) 1) := isCompact_closedBall (0 : ℂ) 1
  have hConn : IsConnected (TauCeti.clusterSetOn (discExtendZero f) U ζ) :=
    ((convex_Ioo (0 : ℝ) 1).linear_image L).isConnected_clusterSetOn hK hMaps
      ((continuousOn_discExtendZero f).mono hU_ball) hζ_cl
  exact ⟨hConn.nonempty, TauCeti.isCompact_clusterSetOn hK hMaps, hConn,
    TauCeti.clusterSetOn_subset_closure_image.trans
      (isClosed_closedBall.closure_subset_iff.mpr hMaps.image_subset)⟩

end UniversalRadialAndClusterSets

/-! ### Arclength-zero unit-circle infrastructure and holomorphic/continuous logarithms -/

section ArclengthZeroAndLogarithms

/-- Every subset $K \subseteq S^1$ of one-dimensional Hausdorff (arclength) measure $0$ omits at
least one point of the unit circle $S^1$. -/
theorem exists_notMem_of_hausdorffMeasure_zero {K : Set ℂ} (hK_sub : K ⊆ sphere (0 : ℂ) 1)
    (hK_null : μH[1] K = 0) : ∃ ζ ∈ sphere (0 : ℂ) 1, ζ ∉ K := by
  by_contra! hall
  have hK_eq : K = sphere (0 : ℂ) 1 := Subset.antisymm hK_sub hall
  have hsph : μH[1] (sphere (0 : ℂ) 1) = ENNReal.ofReal (2 * Real.pi * 1) := by
    rw [← Measure.euclideanHausdorffMeasure_one]; exact Complex.euclideanHausdorffMeasure_sphere 0
  rw [hK_eq, hsph, mul_one, ENNReal.ofReal_eq_zero] at hK_null
  linarith [Real.pi_pos]

private lemma volume_preimage_exp_mul_I_eq_zero {K : Set ℂ} (hK_comp : IsCompact K)
    (hK_null : μH[1] K = 0) :
    volume (Icc 0 (2 * Real.pi) ∩ (fun θ : ℝ ↦ exp ((θ : ℂ) * I)) ⁻¹' K) = 0 := by
  set γ : ℝ → ℂ := circleMap 0 1
  have hγ_eq : (fun θ : ℝ ↦ exp ((θ : ℂ) * I)) = γ := by ext θ; simp [γ, circleMap]
  rw [hγ_eq]
  let E : Set ℝ := Icc 0 (2 * Real.pi) ∩ γ ⁻¹' K
  have hE_meas : MeasurableSet E := measurableSet_Icc.inter
    (hK_comp.isClosed.measurableSet.preimage (continuous_circleMap 0 1).measurable)
  have hderiv : ∀ t : ℝ, ‖deriv γ t‖ = 1 := fun t ↦ by
    simp [γ, deriv_circleMap, norm_circleMap_zero]
  have hlip : LipschitzWith 1 γ :=
    lipschitzWith_of_nnNorm_deriv_le (differentiable_circleMap 0 1) fun t ↦ by
      rw [← norm_toNNReal, hderiv t, Real.toNNReal_one]
  let g : ℝ → ℝ≥0∞ := E.indicator fun _ ↦ 1
  have harea := (hlip.lipschitzOnWith (s := Icc 0 (2 * Real.pi)))
    |>.lintegral_enorm_deriv_mul_eq_lintegral_tsum (measurable_const.indicator hE_meas) (g := g)
  have hlhs : (∫⁻ t in Icc 0 (2 * Real.pi), ‖deriv γ t‖ₑ * g t) = volume E := by
    have h1 : ∀ t, ‖deriv γ t‖ₑ * g t = g t := fun t ↦ by
      rw [eNorm_eq_nnNorm, ← norm_toNNReal, hderiv t, Real.toNNReal_one, ENNReal.coe_one, one_mul]
    simp_rw [h1]
    rw [lintegral_indicator hE_meas, Measure.restrict_restrict hE_meas,
      inter_eq_self_of_subset_left inter_subset_left, setLIntegral_one]
  have hrhs : (∫⁻ y, ∑' t : ↥(Icc 0 (2 * Real.pi) ∩ γ ⁻¹' {y}), g t ∂μHE[1]) = 0 := by
    rw [Measure.euclideanHausdorffMeasure_one]
    have hae : (fun y ↦ ∑' t : ↥(Icc 0 (2 * Real.pi) ∩ γ ⁻¹' {y}), g t) =ᵐ[μH[1]]
        fun _ ↦ (0 : ℝ≥0∞) := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hK_null] with y hyK
      have hz : ∀ t : ↥(Icc 0 (2 * Real.pi) ∩ γ ⁻¹' {y}), g t = 0 := by
        rintro ⟨t, _, hty⟩
        have hγt : γ t = y := hty
        have htE : t ∉ E := fun ht ↦ hyK (hγt ▸ ht.2)
        exact indicator_of_notMem htE _
      simp [hz]
    rw [lintegral_congr_ae hae, lintegral_zero]
  exact hlhs.symm.trans (harea.trans hrhs)

private lemma merge_intervals_in_open (U : Set ℝ) :
    ∀ (n : ℕ) (L : List (ℝ × ℝ)), L.length ≤ n → (∀ p ∈ L, p.1 < p.2 ∧ Icc p.1 p.2 ⊆ U) →
      ∃ L' : List (ℝ × ℝ), (∀ p ∈ L', p.1 < p.2 ∧ Icc p.1 p.2 ⊆ U) ∧
        (⋃ p ∈ L, Ioo p.1 p.2) ⊆ (⋃ p ∈ L', Ioo p.1 p.2) ∧
        (⋃ p ∈ L', Icc p.1 p.2) = (⋃ p ∈ L, Icc p.1 p.2) ∧
        L'.Pairwise (fun p q ↦ p.2 < q.1 ∨ q.2 < p.1) := by
  intro n; induction n with
  | zero =>
    intro L hlen _
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    exact ⟨[], by simp, Subset.rfl, rfl, List.Pairwise.nil⟩
  | succ n ih =>
    intro L hlen hL
    rcases L with _ | ⟨p, ps⟩
    · exact ⟨[], by simp, Subset.rfl, rfl, List.Pairwise.nil⟩
    · simp only [List.length_cons, Nat.add_le_add_iff_right] at hlen
      have hp := hL p List.mem_cons_self
      have hps : ∀ q ∈ ps, q.1 < q.2 ∧ Icc q.1 q.2 ⊆ U :=
        fun q hq ↦ hL q (List.mem_cons_of_mem p hq)
      by_cases hex : ∃ q ∈ ps, ¬ (p.2 < q.1 ∨ q.2 < p.1)
      · classical
        obtain ⟨q, hq_mem, hq_ov⟩ := hex; push Not at hq_ov
        have hq := hps q hq_mem
        let m : ℝ × ℝ := (min p.1 q.1, max p.2 q.2)
        have hm_lt : m.1 < m.2 :=
          lt_of_le_of_lt (min_le_left _ _) (hp.1.trans_le (le_max_left _ _))
        have hm_Icc : Icc m.1 m.2 = Icc p.1 p.2 ∪ Icc q.1 q.2 := by
          ext x; simp only [m, mem_Icc, mem_union, min_le_iff, le_max_iff]
          refine ⟨?_, fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨Or.inl h1, Or.inl h2⟩)
            (fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, Or.inr h2⟩)⟩
          rintro ⟨h1 | h1, h2 | h2⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact if hxp : x ≤ p.2 then Or.inl ⟨h1, hxp⟩
              else Or.inr ⟨hq_ov.1.trans (lt_of_not_ge hxp).le, h2⟩
          · exact if hxq : x ≤ q.2 then Or.inr ⟨h1, hxq⟩
              else Or.inl ⟨hq_ov.2.trans (lt_of_not_ge hxq).le, h2⟩
          · exact Or.inr ⟨h1, h2⟩
        let L_next := m :: ps.erase q
        have hlen_next : L_next.length ≤ n := by
          simp only [L_next, List.length_cons, List.length_erase_of_mem hq_mem]
          have := List.length_pos_of_mem hq_mem; omega
        have hL_next : ∀ r ∈ L_next, r.1 < r.2 ∧ Icc r.1 r.2 ⊆ U := fun r hr ↦
          (List.mem_cons.mp hr).elim (fun h ↦ h ▸ ⟨hm_lt, hm_Icc ▸ union_subset hp.2 hq.2⟩)
            fun hr_er ↦ hps r (List.mem_of_mem_erase hr_er)
        obtain ⟨L', hL'1, hL'2, hL'3, hL'4⟩ := ih L_next hlen_next hL_next
        have hperm := List.perm_cons_erase hq_mem
        refine ⟨L', hL'1, Subset.trans ?_ hL'2, hL'3.trans ?_, hL'4⟩
        · intro x hx; obtain ⟨r, hr_mem, hxr⟩ := mem_iUnion₂.mp hx
          rcases List.mem_cons.mp hr_mem with rfl | hr_ps
          · exact mem_iUnion₂.mpr ⟨m, List.mem_cons_self,
              Ioo_subset_Ioo (min_le_left _ _) (le_max_left _ _) hxr⟩
          · rcases List.mem_cons.mp (hperm.subset hr_ps) with rfl | hr_er
            · exact mem_iUnion₂.mpr ⟨m, List.mem_cons_self,
                Ioo_subset_Ioo (min_le_right _ _) (le_max_right _ _) hxr⟩
            · exact mem_iUnion₂.mpr ⟨r, List.mem_cons_of_mem m hr_er, hxr⟩
        · ext x; constructor <;> intro hx <;> obtain ⟨r, hr_mem, hxr⟩ := mem_iUnion₂.mp hx
          · rcases List.mem_cons.mp hr_mem with rfl | hr_er
            · exact (hm_Icc ▸ hxr).elim (fun hxp ↦ mem_iUnion₂.mpr ⟨p, List.mem_cons_self, hxp⟩)
                fun hxq ↦ mem_iUnion₂.mpr ⟨q, List.mem_cons_of_mem p hq_mem, hxq⟩
            · exact mem_iUnion₂.mpr ⟨r, List.mem_cons_of_mem p (List.mem_of_mem_erase hr_er), hxr⟩
          · rcases List.mem_cons.mp hr_mem with rfl | hr_ps
            · exact mem_iUnion₂.mpr ⟨m, List.mem_cons_self, hm_Icc ▸ Or.inl hxr⟩
            · rcases List.mem_cons.mp (hperm.subset hr_ps) with rfl | hr_er
              · exact mem_iUnion₂.mpr ⟨m, List.mem_cons_self, hm_Icc ▸ Or.inr hxr⟩
              · exact mem_iUnion₂.mpr ⟨r, List.mem_cons_of_mem m hr_er, hxr⟩
      · push Not at hex
        obtain ⟨ps', hps'1, hps'2, hps'3, hps'4⟩ := ih ps hlen hps
        refine ⟨p :: ps', fun r hr ↦ (List.mem_cons.mp hr).elim (· ▸ hp) (hps'1 r), ?_, ?_, ?_⟩
        · simp only [List.mem_cons, iUnion_iUnion_eq_or_left]
          exact union_subset_union_right _ hps'2
        · simp only [List.mem_cons, iUnion_iUnion_eq_or_left, hps'3]
        · refine List.Pairwise.cons (fun q' hq' ↦ ?_) hps'4
          by_contra! hcon
          let x₀ := max p.1 q'.1
          have hx₀_p : x₀ ∈ Icc p.1 p.2 := ⟨le_max_left _ _, max_le hp.1.le hcon.1⟩
          have hx₀_q' : x₀ ∈ Icc q'.1 q'.2 :=
            ⟨le_max_right _ _, max_le hcon.2 (hps'1 q' hq').1.le⟩
          obtain ⟨q, hq_ps, hxq⟩ :=
            mem_iUnion₂.mp (hps'3 ▸ mem_iUnion₂.mpr ⟨q', hq', hx₀_q'⟩)
          rcases hex q hq_ps with hlt | hlt <;> linarith [hx₀_p.1, hx₀_p.2, hxq.1, hxq.2]

/-- Any compact subset $K \subseteq S^1 \setminus \{1\}$ of one-dimensional Hausdorff measure $0$
can be covered, for any $\delta > 0$, by finitely many strictly ordered open arcs
$\{\exp(i \theta) : \theta \in (a_i, b_i)\}$ inside $(0, 2\pi)$ of total angular length
$\sum_i (b_i - a_i) < \delta$. -/
theorem exists_disjoint_openArcs_of_hausdorffMeasure_zero {K : Set ℂ}
    (hK_sub : K ⊆ sphere (0 : ℂ) 1) (hK_comp : IsCompact K) (hK_null : μH[1] K = 0)
    (h1 : (1 : ℂ) ∉ K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (M : ℕ) (a b : Fin M → ℝ),
      (∀ i, 0 < a i ∧ a i < b i ∧ b i < 2 * Real.pi) ∧
      (∀ i j, i < j → b i < a j) ∧
      ∑ i, (b i - a i) < δ ∧
      K ⊆ ⋃ i : Fin M, (fun θ : ℝ ↦ exp ((θ : ℂ) * I)) '' Ioo (a i) (b i) := by
  classical
  let γ : ℝ → ℂ := fun θ ↦ exp ((θ : ℂ) * I)
  let E : Set ℝ := Icc 0 (2 * Real.pi) ∩ γ ⁻¹' K
  have hE_comp : IsCompact E := isCompact_Icc.inter_right (hK_comp.isClosed.preimage (by fun_prop))
  have hE_sub : E ⊆ Ioo 0 (2 * Real.pi) := by
    rintro θ ⟨⟨h0, h2π⟩, hθK⟩
    refine ⟨lt_of_le_of_ne h0 fun h ↦ h1 ?_, lt_of_le_of_ne h2π fun h ↦ h1 ?_⟩
    · subst h; simpa [γ] using hθK
    · subst h; simpa [γ, Complex.exp_two_pi_mul_I] using hθK
  have hK_img : K ⊆ γ '' E := fun z hz ↦ by
    obtain ⟨θ, hθ, rfl⟩ := (image_circleMap_Ioc 0 1).symm.subset (by simpa using hK_sub hz)
    exact ⟨θ, ⟨Ioc_subset_Icc_self hθ, by simpa [γ, circleMap] using hz⟩, by simp [γ, circleMap]⟩
  have hlt_vol : volume E < ENNReal.ofReal δ := by
    rw [volume_preimage_exp_mul_I_eq_zero hK_comp hK_null]; exact ENNReal.ofReal_pos.mpr hδ
  obtain ⟨U₀, hEU₀, hU₀_open, hU₀_vol⟩ := Set.exists_isOpen_lt_of_lt E (ENNReal.ofReal δ) hlt_vol
  let U : Set ℝ := U₀ ∩ Ioo 0 (2 * Real.pi)
  have hU_open : IsOpen U := hU₀_open.inter isOpen_Ioo
  have hEU : E ⊆ U := subset_inter hEU₀ hE_sub
  have hU_vol : volume U < ENNReal.ofReal δ := (measure_mono inter_subset_left).trans_lt hU₀_vol
  have hcov : ∀ x : ℝ, ∃ r > 0, x ∈ E → Icc (x - r) (x + r) ⊆ U := fun x ↦ by
    by_cases hx : x ∈ E
    · obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU_open.mem_nhds (hEU hx))
      exact ⟨r, hr, fun _ ↦ Real.closedBall_eq_Icc.symm ▸ hsub⟩
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hx⟩
  choose rad hrad_pos hrad_sub using hcov
  obtain ⟨s, hs_sub, hs_cov⟩ :=
    hE_comp.elim_nhds_subcover (fun x ↦ Ioo (x - rad x) (x + rad x)) fun x _ ↦
      Ioo_mem_nhds (by linarith [hrad_pos x]) (by linarith [hrad_pos x])
  let L₀ : List (ℝ × ℝ) := s.toList.map fun x ↦ (x - rad x, x + rad x)
  have hL₀_prop : ∀ p ∈ L₀, p.1 < p.2 ∧ Icc p.1 p.2 ⊆ U := fun p hp ↦ by
    obtain ⟨x, hx_mem, rfl⟩ := List.mem_map.mp hp
    exact ⟨by linarith [hrad_pos x], hrad_sub x (hs_sub x (Finset.mem_toList.mp hx_mem))⟩
  obtain ⟨L₁, hL₁_prop, hL₁_cov, _, hL₁_pw⟩ :=
    merge_intervals_in_open U L₀.length L₀ le_rfl hL₀_prop
  let L₂ : List (ℝ × ℝ) := L₁.mergeSort (fun p q ↦ decide (p.1 ≤ q.1))
  have hperm : L₂.Perm L₁ := List.mergeSort_perm L₁ _
  have hsorted : L₂.Pairwise (fun p q ↦ p.1 ≤ q.1) := by
    simpa only [decide_eq_true_eq] using
      (List.pairwise_mergeSort (le := fun p q : ℝ × ℝ ↦ decide (p.1 ≤ q.1))
        (fun a b c hab hbc ↦ decide_eq_true (le_trans (of_decide_eq_true hab)
          (of_decide_eq_true hbc)))
        (fun a b ↦ by rcases le_total a.1 b.1 with h | h <;> simp [h]) L₁)
  have hpw_disj : L₂.Pairwise (fun p q ↦ p.2 < q.1 ∨ q.2 < p.1) :=
    hL₁_pw.perm hperm.symm fun {_ _} h ↦ h.symm
  let M := L₂.length
  let a : Fin M → ℝ := fun i ↦ (L₂.get i).1
  let b : Fin M → ℝ := fun i ↦ (L₂.get i).2
  have hab_bounds : ∀ i : Fin M, 0 < a i ∧ a i < b i ∧ b i < 2 * Real.pi := fun i ↦ by
    obtain ⟨hlt, hsub⟩ := hL₁_prop _ (hperm.subset (List.get_mem L₂ i))
    exact ⟨(hsub ⟨le_rfl, hlt.le⟩).2.1, hlt, (hsub ⟨hlt.le, le_rfl⟩).2.2⟩
  have hab_ord : ∀ i j : Fin M, i < j → b i < a j := fun i j hij ↦ by
    have hle : a i ≤ a j := List.pairwise_iff_get.mp hsorted i j hij
    exact (List.pairwise_iff_get.mp hpw_disj i j hij).resolve_right
      fun h ↦ by linarith [(hab_bounds j).2.1]
  have hsum : ∑ i : Fin M, (b i - a i) < δ := by
    have hdisj : Pairwise (Disjoint on fun i : Fin M ↦ Ioo (a i) (b i)) := fun i j hij ↦ by
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by linarith [hx₁.2, hx₂.1, hab_ord i j hlt]
      · exact absurd rfl hij
      · exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by linarith [hx₂.2, hx₁.1, hab_ord j i hgt]
    have hunion_sub : (⋃ i : Fin M, Ioo (a i) (b i)) ⊆ U :=
      iUnion_subset fun i ↦ Ioo_subset_Icc_self.trans
        (hL₁_prop _ (hperm.subset (List.get_mem L₂ i))).2
    have hvol_union : volume (⋃ i : Fin M, Ioo (a i) (b i)) =
        ENNReal.ofReal (∑ i : Fin M, (b i - a i)) := by
      rw [measure_iUnion hdisj fun _ ↦ measurableSet_Ioo, tsum_fintype]
      simp_rw [Real.volume_Ioo]
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sub_nonneg.mpr (hab_bounds i).2.1.le]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).mp
      (hvol_union ▸ (measure_mono hunion_sub).trans_lt hU_vol)
  have hE_cov : E ⊆ ⋃ i : Fin M, Ioo (a i) (b i) := fun x hx ↦ by
    obtain ⟨y, hy_s, hxy⟩ := mem_iUnion₂.mp (hs_cov hx)
    have hp_L₀ : (y - rad y, y + rad y) ∈ L₀ :=
      List.mem_map.mpr ⟨y, Finset.mem_toList.mpr hy_s, rfl⟩
    obtain ⟨p, hp_L₁, hxp⟩ := mem_iUnion₂.mp (hL₁_cov (mem_iUnion₂.mpr ⟨_, hp_L₀, hxy⟩))
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (hperm.symm.subset hp_L₁)
    exact mem_iUnion.mpr ⟨i, hxp⟩
  refine ⟨M, a, b, hab_bounds, hab_ord, hsum, fun z hz ↦ ?_⟩
  obtain ⟨θ, hθE, rfl⟩ := hK_img hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hE_cov hθE)
  exact mem_iUnion.mpr ⟨i, θ, hi, rfl⟩

private lemma norm_exp_ofReal_mul_I_sub_le (x y : ℝ) :
    ‖exp ((x : ℂ) * I) - exp ((y : ℂ) * I)‖ ≤ |x - y| := by
  have hlip : LipschitzWith 1 (circleMap 0 1) :=
    lipschitzWith_of_nnNorm_deriv_le (differentiable_circleMap 0 1) fun t ↦ by
      simp [deriv_circleMap, ← norm_toNNReal, norm_circleMap_zero]
  simpa [circleMap, dist_eq_norm, Real.dist_eq] using hlip.dist_le_mul x y

/-- Partition of a compact arclength-zero subset $K \subseteq S^1$ into finitely many pairwise
disjoint clopen subsets of diameter strictly less than $\eta$. -/
lemma exists_clopen_small_diam_partition {K : Set ℂ}
    (hK_sub : K ⊆ sphere (0 : ℂ) 1) (hK_comp : IsCompact K) (hK_null : μH[1] K = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ (M : ℕ) (V : Fin M → Set K), (∀ i, IsOpen (V i)) ∧
      (∀ {i j}, i ≠ j → Disjoint (V i) (V j)) ∧ (∀ z : K, ∃ i, z ∈ V i) ∧
      ∀ {i} {z w : K}, z ∈ V i → w ∈ V i → dist z w < η := by
  obtain ⟨ζ₀, hζ₀_sph, hζ₀_notMem⟩ := exists_notMem_of_hausdorffMeasure_zero hK_sub hK_null
  have hζ₀_norm : ‖ζ₀‖ = 1 := mem_sphere_zero_iff_norm.mp hζ₀_sph
  have hζ₀_ne : ζ₀ ≠ 0 := norm_ne_zero_iff.mp (hζ₀_norm ▸ one_ne_zero)
  let rot : ℂ → ℂ := fun z ↦ ζ₀⁻¹ * z
  have hrot_isom : Isometry rot := fun z₁ z₂ ↦ by
    simp [rot, edist_dist, dist_eq_norm, ← mul_sub, norm_inv, hζ₀_norm]
  let K' : Set ℂ := rot '' K
  have hK'_sub : K' ⊆ sphere (0 : ℂ) 1 := by
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm, norm_mul, norm_inv, hζ₀_norm, inv_one, one_mul]
    exact mem_sphere_zero_iff_norm.mp (hK_sub hz)
  have hK'_comp : IsCompact K' := hK_comp.image hrot_isom.continuous
  have hK'_null : μH[1] K' = 0 := by
    rw [hrot_isom.hausdorffMeasure_image (Or.inl zero_le_one), hK_null]
  have h1_notMem : (1 : ℂ) ∉ K' := by
    rintro ⟨z, hz, hrot_eq⟩; dsimp only [rot] at hrot_eq
    have hzeq : z = ζ₀ := by
      calc z = ζ₀ * (ζ₀⁻¹ * z) := by rw [← mul_assoc, mul_inv_cancel₀ hζ₀_ne, one_mul]
        _ = ζ₀ := by rw [hrot_eq, mul_one]
    exact hζ₀_notMem (hzeq ▸ hz)
  obtain ⟨M, a, b, hab_bounds, hab_ord, hsum, hK'_cov⟩ :=
    exists_disjoint_openArcs_of_hausdorffMeasure_zero hK'_sub hK'_comp hK'_null h1_notMem hη
  let V : Fin M → Set K :=
    fun i ↦ Subtype.val ⁻¹' ((fun θ : ℝ ↦ ζ₀ * exp ((θ : ℂ) * I)) '' Ioo (a i) (b i))
  have hU_inj : ∀ {θ₁ θ₂ : ℝ}, θ₁ ∈ Icc 0 (2 * Real.pi) → θ₂ ∈ Ioo 0 (2 * Real.pi) →
      ζ₀ * exp ((θ₁ : ℂ) * I) = ζ₀ * exp ((θ₂ : ℂ) * I) → θ₁ = θ₂ := by
    intro θ₁ θ₂ h₁ h₂ heq
    have hexp : circleMap 0 1 θ₁ = circleMap 0 1 θ₂ := by
      simpa [circleMap] using mul_left_cancel₀ hζ₀_ne heq
    obtain ⟨n, hn⟩ := (circleMap_eq_circleMap_iff 0 one_ne_zero).mp hexp
    replace hn : θ₁ = θ₂ + n * (2 * Real.pi) := by simpa using congrArg Complex.im hn
    have hn0 : n = 0 := by
      have hlo : (-1 : ℝ) < n := lt_of_not_ge fun h ↦ by nlinarith [Real.pi_pos, h₁.1, h₂.2]
      have hhi : (n : ℝ) < 1 := lt_of_not_ge fun h ↦ by nlinarith [Real.pi_pos, h₁.2, h₂.1]
      have : -1 < n := by exact_mod_cast hlo
      have : n < 1 := by exact_mod_cast hhi
      omega
    subst hn0; simpa using hn
  refine ⟨M, V, fun i ↦ ?_, fun {i j} hij ↦ ?_, fun z ↦ ?_, fun {i z w} hz hw ↦ ?_⟩
  · let C_i : Set ℂ :=
      (fun θ : ℝ ↦ ζ₀ * exp ((θ : ℂ) * I)) '' (Icc 0 (a i) ∪ Icc (b i) (2 * Real.pi))
    have hC_comp : IsCompact C_i := (isCompact_Icc.union isCompact_Icc).image (by fun_prop)
    have heq : V i = Subtype.val ⁻¹' C_iᶜ := by
      ext z; simp only [V, mem_preimage, mem_compl_iff]; constructor
      · rintro ⟨θ, hθ, hθz⟩ ⟨θ', hθ', hθ'z⟩
        have hθ'_Icc : θ' ∈ Icc 0 (2 * Real.pi) := hθ'.elim
          (fun h ↦ ⟨h.1, (h.2.trans (hab_bounds i).2.1.le).trans (hab_bounds i).2.2.le⟩)
          (fun h ↦ ⟨((hab_bounds i).1.le.trans (hab_bounds i).2.1.le).trans h.1, h.2⟩)
        have heq_θ := hU_inj hθ'_Icc ⟨(hab_bounds i).1.trans hθ.1, hθ.2.trans (hab_bounds i).2.2⟩
          (hθ'z.trans hθz.symm)
        subst heq_θ; rcases hθ' with h | h <;> linarith [hθ.1, hθ.2, h.1, h.2]
      · intro hnotC
        have hz_sph : ζ₀⁻¹ * z.1 ∈ sphere (0 : ℂ) |(1 : ℝ)| := by
          rw [abs_one]; exact hK'_sub ⟨z.1, z.2, rfl⟩
        obtain ⟨θ, hθ_Ioc, hθ_eq⟩ := (image_circleMap_Ioc 0 1).symm.subset hz_sph
        have hz_eq : ζ₀ * exp ((θ : ℂ) * I) = z.1 := by
          have h1 : exp ((θ : ℂ) * I) = ζ₀⁻¹ * z.1 := by simpa [circleMap] using hθ_eq
          rw [h1, ← mul_assoc, mul_inv_cancel₀ hζ₀_ne, one_mul]
        refine ⟨θ, ?_, hz_eq⟩
        by_contra hnot
        refine hnotC ⟨θ, ?_, hz_eq⟩
        exact if hle : θ ≤ a i then Or.inl ⟨hθ_Ioc.1.le, hle⟩
          else Or.inr ⟨le_of_not_gt fun hlt ↦ hnot ⟨lt_of_not_ge hle, hlt⟩, hθ_Ioc.2⟩
    exact heq ▸ hC_comp.isClosed.isOpen_compl.preimage continuous_subtype_val
  · refine Set.disjoint_left.mpr fun z ⟨θ₁, hθ₁, h₁⟩ ⟨θ₂, hθ₂, h₂⟩ ↦ ?_
    have heq_θ := hU_inj ⟨((hab_bounds i).1.trans hθ₁.1).le, (hθ₁.2.trans (hab_bounds i).2.2).le⟩
      ⟨(hab_bounds j).1.trans hθ₂.1, hθ₂.2.trans (hab_bounds j).2.2⟩ (h₁.trans h₂.symm)
    subst heq_θ
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · linarith [hθ₁.2, hθ₂.1, hab_ord i j hlt]
    · exact hij rfl
    · linarith [hθ₂.2, hθ₁.1, hab_ord j i hgt]
  · obtain ⟨i, θ, hθ, hθ_eq⟩ := mem_iUnion.mp (hK'_cov ⟨z.1, z.2, rfl⟩)
    dsimp only [rot] at hθ_eq
    refine ⟨i, θ, hθ, ?_⟩
    dsimp only
    rw [hθ_eq, ← mul_assoc, mul_inv_cancel₀ hζ₀_ne, one_mul]
  · rcases hz with ⟨θ₁, hθ₁, h₁⟩; rcases hw with ⟨θ₂, hθ₂, h₂⟩
    change dist z.1 w.1 < η
    rw [← h₁, ← h₂, dist_eq_norm, ← mul_sub, norm_mul, hζ₀_norm, one_mul]
    have habs : |θ₁ - θ₂| < b i - a i := abs_sub_lt_iff.mpr
      ⟨by linarith [hθ₁.2, hθ₂.1], by linarith [hθ₂.2, hθ₁.1]⟩
    have hbi : b i - a i ≤ ∑ j : Fin M, (b j - a j) :=
      Finset.single_le_sum (fun j _ ↦ sub_nonneg.mpr (hab_bounds j).2.1.le) (Finset.mem_univ i)
    exact ((norm_exp_ofReal_mul_I_sub_le θ₁ θ₂).trans_lt habs).trans (hbi.trans_lt hsum)

/-- Every nowhere-vanishing continuous function $\varphi \in C(K, \mathbb{C})$ on a compact subset
$K \subseteq S^1$ of one-dimensional Hausdorff measure $0$ admits a continuous logarithm
$\varphi_0 \in C(K, \mathbb{C})$ with $\exp(\varphi_0(z)) = \varphi(z)$, satisfying
$\mathrm{Re}(\varphi_0(z)) \le 0$ wherever $\|\varphi(z)\| \le 1$ and
$\mathrm{Re}(\varphi_0(z)) = 0$ wherever $\|\varphi(z)\| = 1$. -/
theorem exists_continuous_log_of_hausdorffMeasure_zero {K : Set ℂ}
    (hK_sub : K ⊆ sphere (0 : ℂ) 1) (hK_comp : IsCompact K) (hK_null : μH[1] K = 0)
    (φ : C(K, ℂ)) (hφ : ∀ z : K, φ z ≠ 0) :
    ∃ φ₀ : C(K, ℂ), (∀ z : K, exp (φ₀ z) = φ z) ∧
      (∀ z : K, ‖φ z‖ ≤ 1 → (φ₀ z).re ≤ 0) ∧
      (∀ z : K, ‖φ z‖ = 1 → (φ₀ z).re = 0) := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  rcases isEmpty_or_nonempty K with _ | _
  · exact ⟨⟨fun z ↦ isEmptyElim z, continuous_iff_continuousAt.mpr fun z ↦ isEmptyElim z⟩,
      fun z ↦ isEmptyElim z, fun z ↦ isEmptyElim z, fun z ↦ isEmptyElim z⟩
  obtain ⟨z_min, _, hz_min⟩ :=
    isCompact_univ.exists_isMinOn univ_nonempty (continuous_norm.comp φ.continuous).continuousOn
  set m : ℝ := ‖φ z_min‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (hφ z_min)
  have hm_le : ∀ z : K, m ≤ ‖φ z‖ := fun z ↦ hz_min (mem_univ z)
  obtain ⟨η, hη_pos, hη⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous φ.continuous)
      m hm_pos
  obtain ⟨M, V, hV_open, hV_disj, hV_cov, hV_diam⟩ :=
    exists_clopen_small_diam_partition hK_sub hK_comp hK_null hη_pos
  let basePt : Fin M → K := fun i ↦ if h : (V i).Nonempty then h.some else z_min
  have hbasePt_mem : ∀ {i : Fin M}, (V i).Nonempty → basePt i ∈ V i := fun {i} hne ↦ by
    dsimp only [basePt]; split_ifs; exact hne.some_mem
  let locLog : Fin M → K → ℂ :=
    fun i z ↦ Complex.log (φ (basePt i)) + Complex.log (φ z / φ (basePt i))
  have hdiv_slit : ∀ {i : Fin M} {z : K}, z ∈ V i → φ z / φ (basePt i) ∈ Complex.slitPlane := by
    intro i z hz
    have hdiff_lt : ‖φ z - φ (basePt i)‖ < m := by
      simpa [dist_eq_norm] using hη (hV_diam hz (hbasePt_mem ⟨z, hz⟩))
    have hnorm_lt : ‖φ z / φ (basePt i) - 1‖ < 1 := by
      rw [div_sub_one (hφ _), norm_div, div_lt_one (norm_pos_iff.mpr (hφ _))]
      exact hdiff_lt.trans_le (hm_le _)
    have habs : |(φ z / φ (basePt i) - 1).re| < 1 :=
      (Complex.abs_re_le_norm _).trans_lt hnorm_lt
    rw [sub_re, one_re] at habs
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [abs_lt.mp habs]))
  let idx : K → Fin M := fun z ↦ (hV_cov z).choose
  have hidx_mem : ∀ z : K, z ∈ V (idx z) := fun z ↦ (hV_cov z).choose_spec
  have hidx_eq : ∀ {z : K} {i : Fin M}, z ∈ V i → idx z = i := fun hzi ↦ by
    by_contra hne; exact Set.disjoint_left.mp (hV_disj hne) (hidx_mem _) hzi
  let φ₀_fun : K → ℂ := fun z ↦ locLog (idx z) z
  have hφ₀_cont : Continuous φ₀_fun := by
    rw [continuous_iff_continuousAt]
    intro z₀
    have hloc_cont : ContinuousAt (locLog (idx z₀)) z₀ :=
      continuousAt_const.add ((φ.continuous.continuousAt.div_const _).clog
        (hdiv_slit (hidx_mem z₀)))
    exact hloc_cont.congr_of_eventuallyEq <|
      Filter.eventually_of_mem ((hV_open (idx z₀)).mem_nhds (hidx_mem z₀)) fun z hz ↦ by
        dsimp only [φ₀_fun]; rw [hidx_eq hz]
  have hφ₀_exp : ∀ z : K, exp (φ₀_fun z) = φ z := fun z ↦ by
    dsimp only [φ₀_fun, locLog]
    rw [Complex.exp_add, Complex.exp_log (hφ _), Complex.exp_log (div_ne_zero (hφ z) (hφ _)),
      mul_div_cancel₀ _ (hφ _)]
  refine ⟨⟨φ₀_fun, hφ₀_cont⟩, hφ₀_exp, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hexp : Real.exp (φ₀_fun z).re = ‖φ z‖ := by rw [← Complex.norm_exp, hφ₀_exp z]
    exact Real.exp_le_one_iff.mp (hexp ▸ hz)
  · have hexp : Real.exp (φ₀_fun z).re = Real.exp 0 := by
      rw [Real.exp_zero, ← hz, ← Complex.norm_exp, hφ₀_exp z]
    exact Real.exp_injective hexp

/-- Every zero-free bounded holomorphic function $f \in \mathcal{S}$ (`zeroFreeUnitBallHInfty`)
admits a holomorphic logarithm $g \in C(B(0, 1), \mathbb{C})$ on $B(0, 1)$ satisfying
$\mathrm{Re}(g(z)) \le 0$ and $\exp(g(z)) = f(z)$ for all $z \in B(0, 1)$. -/
theorem exists_holomorphic_log_of_mem_zeroFreeUnitBallHInfty
    {f : C(ball (0 : ℂ) 1, ℂ)} (hf : f ∈ zeroFreeUnitBallHInfty) :
    ∃ g : C(ball (0 : ℂ) 1, ℂ),
      DifferentiableOn ℂ (discExtendZero g) (ball (0 : ℂ) 1) ∧
        (∀ z : ball (0 : ℂ) 1, (g z).re ≤ 0) ∧
        ∀ z : ball (0 : ℂ) 1, exp (g z) = f z := by
  have hsc : IsSimplyConnected (ball (0 : ℂ) 1) := by
    have : ContractibleSpace (ball (0 : ℂ) 1) :=
      Convex.contractibleSpace (convex_ball (0 : ℂ) 1) (Metric.nonempty_ball.mpr zero_lt_one)
    exact SimplyConnectedSpace.ofContractible _
  have h0_notMem : (0 : ℂ) ∉ discExtendZero f '' ball (0 : ℂ) 1 := by
    rintro ⟨z, hz, hz0⟩; rw [discExtendZero_of_mem f hz] at hz0; exact hf.2 ⟨z, hz⟩ hz0
  obtain ⟨G, hG_diff, hG_exp⟩ :=
    TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball hf.1.1 h0_notMem
  let g : C(ball (0 : ℂ) 1, ℂ) :=
    ⟨(ball (0 : ℂ) 1).domRestrict G, hG_diff.continuousOn.domRestrict⟩
  have hg_exp : ∀ z : ball (0 : ℂ) 1, exp (g z) = f z :=
    fun z ↦ (hG_exp z.2).trans (discExtendZero_coe f z)
  refine ⟨g, hG_diff.congr fun z hz ↦ by simp [g, hz], fun z ↦ ?_, hg_exp⟩
  have hnorm : Real.exp (g z).re ≤ 1 := by rw [← Complex.norm_exp, hg_exp z]; exact hf.1.2 z
  exact Real.exp_le_one_iff.mp hnorm

end ArclengthZeroAndLogarithms

end Papers.arxiv_2511_06543
