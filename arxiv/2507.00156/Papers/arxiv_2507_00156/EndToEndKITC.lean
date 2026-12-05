module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Siebor and Svetlana Tlupova,
   "Localized evaluation and fast summation in the extrapolated regularization method for
   integrals in Stokes flow", arXiv:2507.00156 (v1), https://arxiv.org/abs/2507.00156v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2507_00156.ExtrapolatedRegularization
public import Papers.arxiv_2507_00156.KernelTreecode
public import Papers.arxiv_2507_00156.SphereGaussLaw
public import Papers.arxiv_2507_00156.SurfaceQuadrature

/-!
# End-to-End Localized Extrapolated and On-Surface KITC Evaluators

This module formalizes the end-to-end localized extrapolated kernel-independent treecode (KITC)
evaluators for nearly singular Stokes single-layer and double-layer potentials together with the
localized fifth-order on-surface KITC evaluators for self-surface integrals, establishes exact
equivalence with recursive octree MAC traversal, proves unit-gain and exact far-field perturbation
identities and Chebyshev interpolation error bounds, derives unconditional sphere error
decompositions across all targets in $\mathbb{R}^3$, and formalizes OpenMP target-loop partitioning
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_00156.kitcFarSingleLayerSum`,
  `Papers.arxiv_2507_00156.nearLeafSingleLayerSum`,
  `Papers.arxiv_2507_00156.locExtrapKitcSingleLayer`,
  `Papers.arxiv_2507_00156.kitcFarDoubleLayerSum`,
  `Papers.arxiv_2507_00156.nearLeafDoubleLayerSum`,
  `Papers.arxiv_2507_00156.locExtrapKitcDoubleLayer`: end-to-end localized extrapolated KITC
  evaluators with far-field reuse across the three smoothing scales.
* `Papers.arxiv_2507_00156.locSharpRegSingleLayerSum`,
  `Papers.arxiv_2507_00156.locSharpRegDoubleLayerSum`,
  `Papers.arxiv_2507_00156.nearLeafSharpSingleLayerSum`,
  `Papers.arxiv_2507_00156.nearLeafSharpDoubleLayerSum`,
  `Papers.arxiv_2507_00156.locSharpKitcSingleLayer`,
  `Papers.arxiv_2507_00156.locSharpKitcDoubleLayer`: localized fifth-order on-surface
  discretized sums and KITC evaluators for self-surface Stokeslet and stresslet integrals.
* `Papers.arxiv_2507_00156.locExtrapKitcSingleLayer_eq_extrapolate3_evalTreecode`,
  `Papers.arxiv_2507_00156.locExtrapKitcDoubleLayer_eq_extrapolate3_evalTreecode`,
  `Papers.arxiv_2507_00156.locSharpKitcSingleLayer_eq_evalTreecode`,
  `Papers.arxiv_2507_00156.locSharpKitcDoubleLayer_eq_evalTreecode`: exact algebraic equivalence
  to recursive octree MAC traversal.
* `Papers.arxiv_2507_00156.locExtrapKitcSingleLayer_sub_extrapolate3_exact`,
  `Papers.arxiv_2507_00156.locExtrapKitcDoubleLayer_sub_extrapolate3_exact`,
  `Papers.arxiv_2507_00156.locSharpKitcSingleLayer_sub_locSharpRegSingleLayerSum`,
  `Papers.arxiv_2507_00156.locSharpKitcDoubleLayer_sub_locSharpRegDoubleLayerSum`,
  `Papers.arxiv_2507_00156.norm_kitcFarSingleLayerSum_sub_exactFar_le`,
  `Papers.arxiv_2507_00156.norm_kitcFarDoubleLayerSum_sub_exactFar_le`,
  `Papers.arxiv_2507_00156.norm_locExtrapKitcSingleLayer_sub_sphere_le`,
  `Papers.arxiv_2507_00156.norm_locExtrapKitcDoubleLayer_sub_sphere_le`,
  `Papers.arxiv_2507_00156.norm_locSharpKitcSingleLayer_sub_sphere_le`,
  `Papers.arxiv_2507_00156.norm_locSharpKitcDoubleLayer_sub_sphere_le`: far-field perturbation
  identities, Chebyshev error bounds, and unconditional sphere error decompositions on
  $\mathbb{R}^3$.
* `Papers.arxiv_2507_00156.sum_locExtrapKitcSingleLayer_partition`,
  `Papers.arxiv_2507_00156.exists_balanced_targetPartition`: OpenMP target-loop partition
  invariance and balanced `n`-thread work distribution.

## Source correspondence

* Sec. 3.1, Sec. 3.4 (`\label{subsec:treecode}`, line 268) — `kitcFarSingleLayerSum`,
  `nearLeafSingleLayerSum`, `locExtrapKitcSingleLayer`, `kitcFarDoubleLayerSum`,
  `nearLeafDoubleLayerSum`, `locExtrapKitcDoubleLayer`, `exists_balanced_targetPartition`.
* Sec. 2.1, Sec. 3.4, Sec. 4.3 (line 645)
  — `locSharpRegSingleLayerSum`, `locSharpRegDoubleLayerSum`, `nearLeafSharpSingleLayerSum`,
  `nearLeafSharpDoubleLayerSum`, `locSharpKitcSingleLayer`, `locSharpKitcDoubleLayer`,
  `locSharpKitcSingleLayer_eq_evalTreecode`, `locSharpKitcDoubleLayer_eq_evalTreecode`,
  `norm_locSharpKitcSingleLayer_sub_sphere_le`, `norm_locSharpKitcDoubleLayer_sub_sphere_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2507_00156

open InnerProductSpace
open scoped RealInnerProductSpace

private abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ### End-to-End Localized Extrapolated KITC Evaluators -/

/-- Far-field 6-weight KITC single-layer sum over `T.farClusters θ y`, reusing the precomputed
modified weights `stokesletModWeightF` and `stokesletModWeightN`. -/
def kitcFarSingleLayerSum (θ : ℝ) (p : ℕ) (T : OctreeCluster)
    (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦
    (1 / (8 * Real.pi)) *
      ((T.farClusters θ y).map fun bc ↦
        ∑ k : Fin 3 → Fin (p + 1), ∑ j : Fin 3,
          stokesletKernel y (boxChebyshevPoint bc.1 p k) i j *
            (stokesletModWeightF bc.1 p bc.2 f w j k -
              inner ℝ (f x₀) (n x₀) * stokesletModWeightN bc.1 p bc.2 n w j k)).sum

theorem kitcFarSingleLayerSum_def (θ : ℝ) (p : ℕ) (T : OctreeCluster)
    (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) :
    kitcFarSingleLayerSum θ p T w n f x₀ y = WithLp.toLp 2 fun i ↦
      (1 / (8 * Real.pi)) *
        ((T.farClusters θ y).map fun bc ↦
          ∑ k : Fin 3 → Fin (p + 1), ∑ j : Fin 3,
            stokesletKernel y (boxChebyshevPoint bc.1 p k) i j *
              (stokesletModWeightF bc.1 p bc.2 f w j k -
                inner ℝ (f x₀) (n x₀) * stokesletModWeightN bc.1 p bc.2 n w j k)).sum := rfl

@[simp, grind =]
theorem kitcFarSingleLayerSum_apply (θ : ℝ) (p : ℕ) (T : OctreeCluster)
    (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    kitcFarSingleLayerSum θ p T w n f x₀ y i =
      (1 / (8 * Real.pi)) *
        ((T.farClusters θ y).map fun bc ↦
          ∑ k : Fin 3 → Fin (p + 1), ∑ j : Fin 3,
            stokesletKernel y (boxChebyshevPoint bc.1 p k) i j *
              (stokesletModWeightF bc.1 p bc.2 f w j k -
                inner ℝ (f x₀) (n x₀) * stokesletModWeightN bc.1 p bc.2 n w j k)).sum := rfl

/-- Near-leaf localized regularized single-layer sum over `T.nearLeaves θ y`. -/
def nearLeafSingleLayerSum (θ δ : ℝ) (T : OctreeCluster)
    (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦
    (1 / (8 * Real.pi)) *
      ((T.nearLeaves θ y).map fun bc ↦
        ∑ x ∈ bc.2, w x * ∑ j : Fin 3,
          locRegStokesletKernel δ y x i j * (f x j - inner ℝ (f x₀) (n x₀) * n x j)).sum

theorem nearLeafSingleLayerSum_def (θ δ : ℝ) (T : OctreeCluster)
    (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) :
    nearLeafSingleLayerSum θ δ T w n f x₀ y = WithLp.toLp 2 fun i ↦
      (1 / (8 * Real.pi)) *
        ((T.nearLeaves θ y).map fun bc ↦
          ∑ x ∈ bc.2, w x * ∑ j : Fin 3,
            locRegStokesletKernel δ y x i j * (f x j - inner ℝ (f x₀) (n x₀) * n x j)).sum := rfl

@[simp, grind =]
theorem nearLeafSingleLayerSum_apply (θ δ : ℝ) (T : OctreeCluster)
    (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    nearLeafSingleLayerSum θ δ T w n f x₀ y i =
      (1 / (8 * Real.pi)) *
        ((T.nearLeaves θ y).map fun bc ↦
          ∑ x ∈ bc.2, w x * ∑ j : Fin 3,
            locRegStokesletKernel δ y x i j * (f x j - inner ℝ (f x₀) (n x₀) * n x j)).sum := rfl

/-- End-to-end localized extrapolated KITC single-layer evaluator reusing the KITC far-field sum
across all three smoothing parameters $\delta_m = \rho_m h$. -/
def locExtrapKitcSingleLayer (θ : ℝ) (p : ℕ) (b h : ℝ) (ρ : Fin 3 → ℝ) (T : OctreeCluster)
    (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  extrapolate3 b h ρ (fun m ↦ nearLeafSingleLayerSum θ (ρ m * h) T w n f x₀ y) +
    kitcFarSingleLayerSum θ p T w n f x₀ y

theorem locExtrapKitcSingleLayer_def (θ : ℝ) (p : ℕ) (b h : ℝ) (ρ : Fin 3 → ℝ)
    (T : OctreeCluster) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) :
    locExtrapKitcSingleLayer θ p b h ρ T w n f x₀ y =
      extrapolate3 b h ρ (fun m ↦ nearLeafSingleLayerSum θ (ρ m * h) T w n f x₀ y) +
        kitcFarSingleLayerSum θ p T w n f x₀ y := rfl

/-- Far-field 12-weight KITC double-layer sum over `T.farClusters θ y`, including the domain jump
term `domainJumpChi Ω y * q x₀ i`. -/
def kitcFarDoubleLayerSum (θ : ℝ) (p : ℕ) (T : OctreeCluster)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦
    (1 / (8 * Real.pi)) *
      ((T.farClusters θ y).map fun bc ↦
        ∑ k : Fin 3 → Fin (p + 1), ∑ j : Fin 3, ∑ m : Fin 3,
          stressletKernel y (boxChebyshevPoint bc.1 p k) i j m *
            (stressletModWeightQN bc.1 p bc.2 q n w j m k -
              q x₀ j * stressletModWeightN bc.1 p bc.2 n w m k)).sum +
      domainJumpChi Ω y * q x₀ i

theorem kitcFarDoubleLayerSum_def (θ : ℝ) (p : ℕ) (T : OctreeCluster)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) :
    kitcFarDoubleLayerSum θ p T Ω w n q x₀ y = WithLp.toLp 2 fun i ↦
      (1 / (8 * Real.pi)) *
        ((T.farClusters θ y).map fun bc ↦
          ∑ k : Fin 3 → Fin (p + 1), ∑ j : Fin 3, ∑ m : Fin 3,
            stressletKernel y (boxChebyshevPoint bc.1 p k) i j m *
              (stressletModWeightQN bc.1 p bc.2 q n w j m k -
                q x₀ j * stressletModWeightN bc.1 p bc.2 n w m k)).sum +
        domainJumpChi Ω y * q x₀ i := rfl

@[simp, grind =]
theorem kitcFarDoubleLayerSum_apply (θ : ℝ) (p : ℕ) (T : OctreeCluster)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    kitcFarDoubleLayerSum θ p T Ω w n q x₀ y i =
      (1 / (8 * Real.pi)) *
        ((T.farClusters θ y).map fun bc ↦
          ∑ k : Fin 3 → Fin (p + 1), ∑ j : Fin 3, ∑ m : Fin 3,
            stressletKernel y (boxChebyshevPoint bc.1 p k) i j m *
              (stressletModWeightQN bc.1 p bc.2 q n w j m k -
                q x₀ j * stressletModWeightN bc.1 p bc.2 n w m k)).sum +
        domainJumpChi Ω y * q x₀ i := rfl

/-- Near-leaf localized regularized double-layer sum over `T.nearLeaves θ y`. -/
def nearLeafDoubleLayerSum (θ δ : ℝ) (T : OctreeCluster)
    (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦
    (1 / (8 * Real.pi)) *
      ((T.nearLeaves θ y).map fun bc ↦
        ∑ x ∈ bc.2, w x * ∑ j : Fin 3, ∑ k : Fin 3,
          locRegStressletKernel δ y x (n x₀) x₀ b i j k * (q x j - q x₀ j) * n x k).sum

theorem nearLeafDoubleLayerSum_def (θ δ : ℝ) (T : OctreeCluster)
    (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    nearLeafDoubleLayerSum θ δ T w n q x₀ b y = WithLp.toLp 2 fun i ↦
      (1 / (8 * Real.pi)) *
        ((T.nearLeaves θ y).map fun bc ↦
          ∑ x ∈ bc.2, w x * ∑ j : Fin 3, ∑ k : Fin 3,
            locRegStressletKernel δ y x (n x₀) x₀ b i j k * (q x j - q x₀ j) * n x k).sum := rfl

@[simp, grind =]
theorem nearLeafDoubleLayerSum_apply (θ δ : ℝ) (T : OctreeCluster)
    (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ) (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    nearLeafDoubleLayerSum θ δ T w n q x₀ b y i =
      (1 / (8 * Real.pi)) *
        ((T.nearLeaves θ y).map fun bc ↦
          ∑ x ∈ bc.2, w x * ∑ j : Fin 3, ∑ k : Fin 3,
            locRegStressletKernel δ y x (n x₀) x₀ b i j k * (q x j - q x₀ j) * n x k).sum := rfl

/-- End-to-end localized extrapolated KITC double-layer evaluator reusing the 12-weight KITC far
field and jump term across all three smoothing parameters $\delta_m = \rho_m h$. -/
def locExtrapKitcDoubleLayer (θ : ℝ) (p : ℕ) (b h : ℝ) (ρ : Fin 3 → ℝ) (T : OctreeCluster)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  extrapolate3 b h ρ (fun m ↦ nearLeafDoubleLayerSum θ (ρ m * h) T w n q x₀ b y) +
    kitcFarDoubleLayerSum θ p T Ω w n q x₀ y

theorem locExtrapKitcDoubleLayer_def (θ : ℝ) (p : ℕ) (b h : ℝ) (ρ : Fin 3 → ℝ)
    (T : OctreeCluster) (Ω : Set (EuclideanSpace ℝ (Fin 3))) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) :
    locExtrapKitcDoubleLayer θ p b h ρ T Ω w n q x₀ y =
      extrapolate3 b h ρ (fun m ↦ nearLeafDoubleLayerSum θ (ρ m * h) T w n q x₀ b y) +
        kitcFarDoubleLayerSum θ p T Ω w n q x₀ y := rfl

/-- Exact unregularized far-cluster single-layer sum over `T.farClusters θ y`. -/
def exactFarClusterSingleLayerSum (θ : ℝ) (T : OctreeCluster)
    (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦
    (1 / (8 * Real.pi)) *
      ((T.farClusters θ y).map fun bc ↦
        ∑ x ∈ bc.2, w x * ∑ j : Fin 3,
          stokesletKernel y x i j * (f x j - inner ℝ (f x₀) (n x₀) * n x j)).sum

theorem exactFarClusterSingleLayerSum_def (θ : ℝ) (T : OctreeCluster)
    (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) :
    exactFarClusterSingleLayerSum θ T w n f x₀ y = WithLp.toLp 2 fun i ↦
      (1 / (8 * Real.pi)) *
        ((T.farClusters θ y).map fun bc ↦
          ∑ x ∈ bc.2, w x * ∑ j : Fin 3,
            stokesletKernel y x i j * (f x j - inner ℝ (f x₀) (n x₀) * n x j)).sum := rfl

@[simp, grind =]
theorem exactFarClusterSingleLayerSum_apply (θ : ℝ) (T : OctreeCluster)
    (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    exactFarClusterSingleLayerSum θ T w n f x₀ y i =
      (1 / (8 * Real.pi)) *
        ((T.farClusters θ y).map fun bc ↦
          ∑ x ∈ bc.2, w x * ∑ j : Fin 3,
            stokesletKernel y x i j * (f x j - inner ℝ (f x₀) (n x₀) * n x j)).sum := rfl

/-- Exact unregularized far-cluster double-layer sum over `T.farClusters θ y` including the jump
term `domainJumpChi Ω y * q x₀ i`. -/
def exactFarClusterDoubleLayerSum (θ : ℝ) (T : OctreeCluster)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦
    (1 / (8 * Real.pi)) *
      ((T.farClusters θ y).map fun bc ↦
        ∑ x ∈ bc.2, w x * ∑ j : Fin 3, ∑ k : Fin 3,
          stressletKernel y x i j k * (q x j - q x₀ j) * n x k).sum +
      domainJumpChi Ω y * q x₀ i

theorem exactFarClusterDoubleLayerSum_def (θ : ℝ) (T : OctreeCluster)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) :
    exactFarClusterDoubleLayerSum θ T Ω w n q x₀ y = WithLp.toLp 2 fun i ↦
      (1 / (8 * Real.pi)) *
        ((T.farClusters θ y).map fun bc ↦
          ∑ x ∈ bc.2, w x * ∑ j : Fin 3, ∑ k : Fin 3,
            stressletKernel y x i j k * (q x j - q x₀ j) * n x k).sum +
        domainJumpChi Ω y * q x₀ i := rfl

@[simp, grind =]
theorem exactFarClusterDoubleLayerSum_apply (θ : ℝ) (T : OctreeCluster)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    exactFarClusterDoubleLayerSum θ T Ω w n q x₀ y i =
      (1 / (8 * Real.pi)) *
        ((T.farClusters θ y).map fun bc ↦
          ∑ x ∈ bc.2, w x * ∑ j : Fin 3, ∑ k : Fin 3,
            stressletKernel y x i j k * (q x j - q x₀ j) * n x k).sum +
        domainJumpChi Ω y * q x₀ i := rfl

/-! ### Localized Fifth-Order On-Surface KITC Evaluators -/

/-- Discretized localized fifth-order on-surface regularized Stokes single-layer sum over $Q$. -/
def locSharpRegSingleLayerSum (δ : ℝ) (Q : Finset (EuclideanSpace ℝ (Fin 3)))
    (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ (1 / (8 * Real.pi)) * ∑ x ∈ Q, w x *
    ∑ j : Fin 3, locSharpRegStokesletKernel δ y x i j * (f x j - inner ℝ (f x₀) (n x₀) * n x j)

theorem locSharpRegSingleLayerSum_def (δ : ℝ) (Q : Finset (EuclideanSpace ℝ (Fin 3)))
    (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) :
    locSharpRegSingleLayerSum δ Q w n f x₀ y =
      WithLp.toLp 2 fun i ↦ (1 / (8 * Real.pi)) * ∑ x ∈ Q, w x *
        ∑ j : Fin 3,
          locSharpRegStokesletKernel δ y x i j * (f x j - inner ℝ (f x₀) (n x₀) * n x j) := rfl

@[simp, grind =]
theorem locSharpRegSingleLayerSum_apply (δ : ℝ) (Q : Finset (EuclideanSpace ℝ (Fin 3)))
    (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    locSharpRegSingleLayerSum δ Q w n f x₀ y i =
      (1 / (8 * Real.pi)) * ∑ x ∈ Q, w x *
        ∑ j : Fin 3,
          locSharpRegStokesletKernel δ y x i j * (f x j - inner ℝ (f x₀) (n x₀) * n x j) := rfl

/-- Discretized localized fifth-order on-surface regularized Stokes double-layer sum over $Q$,
including the domain jump term `domainJumpChi Ω y * q x₀ i`. -/
def locSharpRegDoubleLayerSum (δ : ℝ) (Q : Finset (EuclideanSpace ℝ (Fin 3)))
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ (1 / (8 * Real.pi)) * (∑ x ∈ Q, w x * ∑ j : Fin 3, ∑ k : Fin 3,
    locSharpRegStressletKernel δ y x (n x₀) x₀ b i j k * (q x j - q x₀ j) * n x k) +
    domainJumpChi Ω y * q x₀ i

theorem locSharpRegDoubleLayerSum_def (δ : ℝ) (Q : Finset (EuclideanSpace ℝ (Fin 3)))
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    locSharpRegDoubleLayerSum δ Q Ω w n q x₀ b y = WithLp.toLp 2 fun i ↦
      (1 / (8 * Real.pi)) * (∑ x ∈ Q, w x * ∑ j : Fin 3, ∑ k : Fin 3,
        locSharpRegStressletKernel δ y x (n x₀) x₀ b i j k * (q x j - q x₀ j) * n x k) +
      domainJumpChi Ω y * q x₀ i := rfl

@[simp, grind =]
theorem locSharpRegDoubleLayerSum_apply (δ : ℝ) (Q : Finset (EuclideanSpace ℝ (Fin 3)))
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ) (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    locSharpRegDoubleLayerSum δ Q Ω w n q x₀ b y i =
      (1 / (8 * Real.pi)) * (∑ x ∈ Q, w x * ∑ j : Fin 3, ∑ k : Fin 3,
        locSharpRegStressletKernel δ y x (n x₀) x₀ b i j k * (q x j - q x₀ j) * n x k) +
      domainJumpChi Ω y * q x₀ i := rfl

/-- Near-leaf localized fifth-order regularized single-layer sum over `T.nearLeaves θ y`. -/
def nearLeafSharpSingleLayerSum (θ δ : ℝ) (T : OctreeCluster)
    (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦
    (1 / (8 * Real.pi)) *
      ((T.nearLeaves θ y).map fun bc ↦
        ∑ x ∈ bc.2, w x * ∑ j : Fin 3,
          locSharpRegStokesletKernel δ y x i j * (f x j - inner ℝ (f x₀) (n x₀) * n x j)).sum

theorem nearLeafSharpSingleLayerSum_def (θ δ : ℝ) (T : OctreeCluster)
    (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) :
    nearLeafSharpSingleLayerSum θ δ T w n f x₀ y = WithLp.toLp 2 fun i ↦
      (1 / (8 * Real.pi)) *
        ((T.nearLeaves θ y).map fun bc ↦
          ∑ x ∈ bc.2, w x * ∑ j : Fin 3,
            locSharpRegStokesletKernel δ y x i j *
              (f x j - inner ℝ (f x₀) (n x₀) * n x j)).sum := rfl

@[simp, grind =]
theorem nearLeafSharpSingleLayerSum_apply (θ δ : ℝ) (T : OctreeCluster)
    (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    nearLeafSharpSingleLayerSum θ δ T w n f x₀ y i =
      (1 / (8 * Real.pi)) *
        ((T.nearLeaves θ y).map fun bc ↦
          ∑ x ∈ bc.2, w x * ∑ j : Fin 3,
            locSharpRegStokesletKernel δ y x i j *
              (f x j - inner ℝ (f x₀) (n x₀) * n x j)).sum := rfl

/-- Near-leaf localized fifth-order regularized double-layer sum over `T.nearLeaves θ y`. -/
def nearLeafSharpDoubleLayerSum (θ δ : ℝ) (T : OctreeCluster)
    (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦
    (1 / (8 * Real.pi)) *
      ((T.nearLeaves θ y).map fun bc ↦
        ∑ x ∈ bc.2, w x * ∑ j : Fin 3, ∑ k : Fin 3,
          locSharpRegStressletKernel δ y x (n x₀) x₀ b i j k * (q x j - q x₀ j) * n x k).sum

theorem nearLeafSharpDoubleLayerSum_def (θ δ : ℝ) (T : OctreeCluster)
    (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    nearLeafSharpDoubleLayerSum θ δ T w n q x₀ b y = WithLp.toLp 2 fun i ↦
      (1 / (8 * Real.pi)) *
        ((T.nearLeaves θ y).map fun bc ↦
          ∑ x ∈ bc.2, w x * ∑ j : Fin 3, ∑ k : Fin 3,
            locSharpRegStressletKernel δ y x (n x₀) x₀ b i j k *
              (q x j - q x₀ j) * n x k).sum := rfl

@[simp, grind =]
theorem nearLeafSharpDoubleLayerSum_apply (θ δ : ℝ) (T : OctreeCluster)
    (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ) (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    nearLeafSharpDoubleLayerSum θ δ T w n q x₀ b y i =
      (1 / (8 * Real.pi)) *
        ((T.nearLeaves θ y).map fun bc ↦
          ∑ x ∈ bc.2, w x * ∑ j : Fin 3, ∑ k : Fin 3,
            locSharpRegStressletKernel δ y x (n x₀) x₀ b i j k *
              (q x j - q x₀ j) * n x k).sum := rfl

/-- End-to-end localized fifth-order on-surface KITC single-layer evaluator combining
`nearLeafSharpSingleLayerSum` on near leaves with the 6-weight `kitcFarSingleLayerSum` on
MAC-accepted far clusters. -/
def locSharpKitcSingleLayer (θ : ℝ) (p : ℕ) (δ : ℝ) (T : OctreeCluster)
    (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  nearLeafSharpSingleLayerSum θ δ T w n f x₀ y + kitcFarSingleLayerSum θ p T w n f x₀ y

theorem locSharpKitcSingleLayer_def (θ : ℝ) (p : ℕ) (δ : ℝ) (T : OctreeCluster)
    (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) :
    locSharpKitcSingleLayer θ p δ T w n f x₀ y =
      nearLeafSharpSingleLayerSum θ δ T w n f x₀ y + kitcFarSingleLayerSum θ p T w n f x₀ y := rfl

/-- End-to-end localized fifth-order on-surface KITC double-layer evaluator combining
`nearLeafSharpDoubleLayerSum` on near leaves with the 12-weight `kitcFarDoubleLayerSum` (including
the domain jump term) on MAC-accepted far clusters. -/
def locSharpKitcDoubleLayer (θ : ℝ) (p : ℕ) (δ : ℝ) (T : OctreeCluster)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  nearLeafSharpDoubleLayerSum θ δ T w n q x₀ b y + kitcFarDoubleLayerSum θ p T Ω w n q x₀ y

theorem locSharpKitcDoubleLayer_def (θ : ℝ) (p : ℕ) (δ : ℝ) (T : OctreeCluster)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    locSharpKitcDoubleLayer θ p δ T Ω w n q x₀ b y =
      nearLeafSharpDoubleLayerSum θ δ T w n q x₀ b y +
        kitcFarDoubleLayerSum θ p T Ω w n q x₀ y := rfl

/-! ### Octree Traversal & Near-Far Splitting -/

private lemma list_map_sum_sub {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun a ↦ f a - g a).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [ih]; ring

private lemma list_map_sum_mul_left {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map fun a ↦ c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [ih, mul_add]

private lemma abs_list_map_sum_le {α : Type*} (l : List α) (f : α → ℝ) :
    |(l.map f).sum| ≤ (l.map fun a ↦ |f a|).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add_right ih _)

private lemma list_map_sum_le_sum {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun b hb ↦ h b (by simp [hb]))

private lemma list_map_sum_congr {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ a ∈ l, f a = g a) : (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h a (by simp), ih fun b hb ↦ h b (by simp [hb])]

private lemma sum_list_map_sum_comm {α β : Type*} [Fintype β] (l : List α) (f : α → β → ℝ) :
    ∑ b : β, (l.map fun a ↦ f a b).sum = (l.map fun a ↦ ∑ b : β, f a b).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

private lemma norm_toLp_le_sum_abs (v : Fin 3 → ℝ) :
    ‖WithLp.toLp 2 v‖ ≤ ∑ i : Fin 3, |v i| := by
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq]
  calc ∑ i : Fin 3, v i ^ 2 = ∑ i : Fin 3, |v i| ^ 2 := by simp [sq_abs]
    _ ≤ (∑ i : Fin 3, |v i|) ^ 2 := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      nlinarith [abs_nonneg (v 0), abs_nonneg (v 1), abs_nonneg (v 2)]

private lemma singleLayer_evalTreecode_eq_nearLeaf_add_kitcFar (θ : ℝ) (p : ℕ)
    (T : OctreeCluster) (K_near : Vec3 → Vec3 → Fin 3 → Fin 3 → ℝ)
    (w : Vec3 → ℝ) (n f : Vec3 → Vec3) (x₀ y : Vec3) :
    (WithLp.toLp 2 fun i ↦
      (1 / (8 * Real.pi)) *
        (∑ j : Fin 3,
          (T.evalTreecode θ p (fun y' x' ↦ stokesletKernel y' x' i j)
            (fun y' x' ↦ K_near y' x' i j) (fun x ↦ f x j * w x) y -
            inner ℝ (f x₀) (n x₀) *
              T.evalTreecode θ p (fun y' x' ↦ stokesletKernel y' x' i j)
                (fun y' x' ↦ K_near y' x' i j) (fun x ↦ n x j * w x) y))) =
      (WithLp.toLp 2 fun i ↦
        (1 / (8 * Real.pi)) *
          ((T.nearLeaves θ y).map fun bc ↦
            ∑ x ∈ bc.2, w x * ∑ j : Fin 3,
              K_near y x i j * (f x j - inner ℝ (f x₀) (n x₀) * n x j)).sum) +
        kitcFarSingleLayerSum θ p T w n f x₀ y := by
  ext i
  simp only [kitcFarSingleLayerSum_apply, PiLp.add_apply]
  simp_rw [OctreeCluster.evalTreecode_eq_sum_farClusters_add_nearLeaves]
  let farF (j : Fin 3) : ℝ := ((T.farClusters θ y).map fun bc ↦
    kitcClusterApprox bc.1 p bc.2 (fun y' x' ↦ stokesletKernel y' x' i j)
      (fun x ↦ f x j * w x) y).sum
  let farN (j : Fin 3) : ℝ := ((T.farClusters θ y).map fun bc ↦
    kitcClusterApprox bc.1 p bc.2 (fun y' x' ↦ stokesletKernel y' x' i j)
      (fun x ↦ n x j * w x) y).sum
  let nearF (j : Fin 3) : ℝ := ((T.nearLeaves θ y).map fun bc ↦
    particleClusterSum bc.2 (fun y' x' ↦ K_near y' x' i j) (fun x ↦ f x j * w x) y).sum
  let nearN (j : Fin 3) : ℝ := ((T.nearLeaves θ y).map fun bc ↦
    particleClusterSum bc.2 (fun y' x' ↦ K_near y' x' i j) (fun x ↦ n x j * w x) y).sum
  have hfar_i : ∑ j : Fin 3, (farF j - inner ℝ (f x₀) (n x₀) * farN j) =
      ((T.farClusters θ y).map fun bc ↦
        ∑ k : Fin 3 → Fin (p + 1), ∑ j : Fin 3,
          stokesletKernel y (boxChebyshevPoint bc.1 p k) i j *
            (stokesletModWeightF bc.1 p bc.2 f w j k -
              inner ℝ (f x₀) (n x₀) * stokesletModWeightN bc.1 p bc.2 n w j k)).sum := by
    have hcluster : ∀ j : Fin 3, farF j - inner ℝ (f x₀) (n x₀) * farN j =
        ((T.farClusters θ y).map fun bc ↦
          ∑ k : Fin 3 → Fin (p + 1),
            stokesletKernel y (boxChebyshevPoint bc.1 p k) i j *
              (stokesletModWeightF bc.1 p bc.2 f w j k -
                inner ℝ (f x₀) (n x₀) * stokesletModWeightN bc.1 p bc.2 n w j k)).sum := by
      intro j
      dsimp only [farF, farN]
      rw [← list_map_sum_mul_left, ← list_map_sum_sub]
      refine congrArg List.sum (List.map_congr_left fun bc _ ↦ ?_)
      simp only [kitcClusterApprox_def, stokesletModWeightF_def, stokesletModWeightN_def,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hcluster, sum_list_map_sum_comm]
    exact list_map_sum_congr _ _ _ fun _ _ ↦ Finset.sum_comm
  have hnear_i : ∑ j : Fin 3, (nearF j - inner ℝ (f x₀) (n x₀) * nearN j) =
      ((T.nearLeaves θ y).map fun bc ↦
        ∑ x ∈ bc.2, w x * ∑ j : Fin 3,
          K_near y x i j * (f x j - inner ℝ (f x₀) (n x₀) * n x j)).sum := by
    have hcluster : ∀ j : Fin 3, nearF j - inner ℝ (f x₀) (n x₀) * nearN j =
        ((T.nearLeaves θ y).map fun bc ↦
          ∑ x ∈ bc.2, w x * (K_near y x i j * (f x j - inner ℝ (f x₀) (n x₀) * n x j))).sum := by
      intro j
      dsimp only [nearF, nearN]
      rw [← list_map_sum_mul_left, ← list_map_sum_sub]
      refine congrArg List.sum (List.map_congr_left fun bc _ ↦ ?_)
      rw [particleClusterSum_def, particleClusterSum_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hcluster, sum_list_map_sum_comm]
    refine list_map_sum_congr _ _ _ fun _ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  have hsplit : ∑ j : Fin 3, ((farF j + nearF j) - inner ℝ (f x₀) (n x₀) * (farN j + nearN j)) =
      (∑ j : Fin 3, (nearF j - inner ℝ (f x₀) (n x₀) * nearN j)) +
        (∑ j : Fin 3, (farF j - inner ℝ (f x₀) (n x₀) * farN j)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change (1 / (8 * Real.pi)) *
      ∑ j : Fin 3, ((farF j + nearF j) - inner ℝ (f x₀) (n x₀) * (farN j + nearN j)) = _
  rw [hsplit, hnear_i, hfar_i, mul_add]

private lemma doubleLayer_evalTreecode_eq_nearLeaf_add_kitcFar (θ : ℝ) (p : ℕ)
    (T : OctreeCluster) (Ω : Set Vec3) (K_near : Vec3 → Vec3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (w : Vec3 → ℝ) (n q : Vec3 → Vec3) (x₀ y : Vec3) :
    (WithLp.toLp 2 fun i ↦
      (1 / (8 * Real.pi)) *
        (∑ j : Fin 3, ∑ k : Fin 3,
          (T.evalTreecode θ p (fun y' x' ↦ stressletKernel y' x' i j k)
            (fun y' x' ↦ K_near y' x' i j k) (fun x ↦ q x j * n x k * w x) y -
            q x₀ j *
              T.evalTreecode θ p (fun y' x' ↦ stressletKernel y' x' i j k)
                (fun y' x' ↦ K_near y' x' i j k) (fun x ↦ n x k * w x) y)) +
        domainJumpChi Ω y * q x₀ i) =
      (WithLp.toLp 2 fun i ↦
        (1 / (8 * Real.pi)) *
          ((T.nearLeaves θ y).map fun bc ↦
            ∑ x ∈ bc.2, w x * ∑ j : Fin 3, ∑ k : Fin 3,
              K_near y x i j k * (q x j - q x₀ j) * n x k).sum) +
        kitcFarDoubleLayerSum θ p T Ω w n q x₀ y := by
  ext i
  simp only [kitcFarDoubleLayerSum_apply, PiLp.add_apply]
  simp_rw [OctreeCluster.evalTreecode_eq_sum_farClusters_add_nearLeaves]
  let farQ (j k : Fin 3) : ℝ := ((T.farClusters θ y).map fun bc ↦
    kitcClusterApprox bc.1 p bc.2 (fun y' x' ↦ stressletKernel y' x' i j k)
      (fun x ↦ q x j * n x k * w x) y).sum
  let farN (j k : Fin 3) : ℝ := ((T.farClusters θ y).map fun bc ↦
    kitcClusterApprox bc.1 p bc.2 (fun y' x' ↦ stressletKernel y' x' i j k)
      (fun x ↦ n x k * w x) y).sum
  let nearQ (j k : Fin 3) : ℝ := ((T.nearLeaves θ y).map fun bc ↦
    particleClusterSum bc.2 (fun y' x' ↦ K_near y' x' i j k) (fun x ↦ q x j * n x k * w x) y).sum
  let nearN (j k : Fin 3) : ℝ := ((T.nearLeaves θ y).map fun bc ↦
    particleClusterSum bc.2 (fun y' x' ↦ K_near y' x' i j k) (fun x ↦ n x k * w x) y).sum
  have hfar_i : ∑ j : Fin 3, ∑ k : Fin 3, (farQ j k - q x₀ j * farN j k) =
      ((T.farClusters θ y).map fun bc ↦
        ∑ idx : Fin 3 → Fin (p + 1), ∑ j : Fin 3, ∑ k : Fin 3,
          stressletKernel y (boxChebyshevPoint bc.1 p idx) i j k *
            (stressletModWeightQN bc.1 p bc.2 q n w j k idx -
              q x₀ j * stressletModWeightN bc.1 p bc.2 n w k idx)).sum := by
    have hcluster : ∀ j k : Fin 3, farQ j k - q x₀ j * farN j k =
        ((T.farClusters θ y).map fun bc ↦
          ∑ idx : Fin 3 → Fin (p + 1),
            stressletKernel y (boxChebyshevPoint bc.1 p idx) i j k *
              (stressletModWeightQN bc.1 p bc.2 q n w j k idx -
                q x₀ j * stressletModWeightN bc.1 p bc.2 n w k idx)).sum := by
      intro j k
      dsimp only [farQ, farN]
      rw [← list_map_sum_mul_left, ← list_map_sum_sub]
      refine congrArg List.sum (List.map_congr_left fun bc _ ↦ ?_)
      simp only [kitcClusterApprox_def, stressletModWeightQN_def, stressletModWeightN_def,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hcluster, sum_list_map_sum_comm]
    refine list_map_sum_congr _ _ _ fun bc _ ↦ ?_
    exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  have hnear_i : ∑ j : Fin 3, ∑ k : Fin 3, (nearQ j k - q x₀ j * nearN j k) =
      ((T.nearLeaves θ y).map fun bc ↦
        ∑ x ∈ bc.2, w x * ∑ j : Fin 3, ∑ k : Fin 3,
          K_near y x i j k * (q x j - q x₀ j) * n x k).sum := by
    have hcluster : ∀ j k : Fin 3, nearQ j k - q x₀ j * nearN j k =
        ((T.nearLeaves θ y).map fun bc ↦
          ∑ x ∈ bc.2, w x * (K_near y x i j k * (q x j - q x₀ j) * n x k)).sum := by
      intro j k
      dsimp only [nearQ, nearN]
      rw [← list_map_sum_mul_left, ← list_map_sum_sub]
      refine congrArg List.sum (List.map_congr_left fun bc _ ↦ ?_)
      rw [particleClusterSum_def, particleClusterSum_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hcluster, sum_list_map_sum_comm]
    refine list_map_sum_congr _ _ _ fun bc _ ↦ ?_
    refine ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm).trans ?_
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  have hsplit : ∑ j : Fin 3, ∑ k : Fin 3,
      ((farQ j k + nearQ j k) - q x₀ j * (farN j k + nearN j k)) =
      (∑ j : Fin 3, ∑ k : Fin 3, (nearQ j k - q x₀ j * nearN j k)) +
        (∑ j : Fin 3, ∑ k : Fin 3, (farQ j k - q x₀ j * farN j k)) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  change (1 / (8 * Real.pi)) *
      (∑ j : Fin 3, ∑ k : Fin 3, ((farQ j k + nearQ j k) - q x₀ j * (farN j k + nearN j k))) +
      domainJumpChi Ω y * q x₀ i = _
  rw [hsplit, hnear_i, hfar_i]; ring

private lemma singleLayer_allPoints_eq_nearLeaf_add_exactFar (θ : ℝ)
    {T : OctreeCluster} (hT : T.IsOctreePartition)
    (K_near : Vec3 → Vec3 → Fin 3 → Fin 3 → ℝ)
    (w : Vec3 → ℝ) (n f : Vec3 → Vec3) (x₀ y : Vec3)
    (hfar : ∀ bc ∈ T.farClusters θ y, ∀ x ∈ bc.2, ∀ i j : Fin 3,
      K_near y x i j = stokesletKernel y x i j) :
    (WithLp.toLp 2 fun i ↦ (1 / (8 * Real.pi)) * ∑ x ∈ T.allPoints, w x *
      ∑ j : Fin 3, K_near y x i j * (f x j - inner ℝ (f x₀) (n x₀) * n x j)) =
      (WithLp.toLp 2 fun i ↦ (1 / (8 * Real.pi)) *
        ((T.nearLeaves θ y).map fun bc ↦ ∑ x ∈ bc.2, w x *
          ∑ j : Fin 3, K_near y x i j * (f x j - inner ℝ (f x₀) (n x₀) * n x j)).sum) +
        exactFarClusterSingleLayerSum θ T w n f x₀ y := by
  ext i
  simp only [exactFarClusterSingleLayerSum_apply, PiLp.add_apply]
  let φ : Vec3 → ℝ := fun x ↦ w x * ∑ j : Fin 3,
    K_near y x i j * (f x j - inner ℝ (f x₀) (n x₀) * n x j)
  have hpart := OctreeCluster.sum_allPoints_eq_farClusters_add_nearLeaves θ y φ hT
  have hfar_eq : ((T.farClusters θ y).map fun bc ↦ ∑ x ∈ bc.2, φ x).sum =
      ((T.farClusters θ y).map fun bc ↦ ∑ x ∈ bc.2, w x * ∑ j : Fin 3,
        stokesletKernel y x i j * (f x j - inner ℝ (f x₀) (n x₀) * n x j)).sum := by
    refine list_map_sum_congr _ _ _ fun bc hbc ↦ Finset.sum_congr rfl fun x hx ↦ ?_
    refine congrArg (w x * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [hfar bc hbc x hx i j]
  change (1 / (8 * Real.pi)) * ∑ x ∈ T.allPoints, φ x =
    (1 / (8 * Real.pi)) * ((T.nearLeaves θ y).map fun bc ↦ ∑ x ∈ bc.2, φ x).sum +
      (1 / (8 * Real.pi)) * ((T.farClusters θ y).map fun bc ↦ ∑ x ∈ bc.2, w x * ∑ j : Fin 3,
        stokesletKernel y x i j * (f x j - inner ℝ (f x₀) (n x₀) * n x j)).sum
  rw [hpart, hfar_eq]; ring

private lemma doubleLayer_allPoints_eq_nearLeaf_add_exactFar (θ : ℝ)
    {T : OctreeCluster} (hT : T.IsOctreePartition) (Ω : Set Vec3)
    (K_near : Vec3 → Vec3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (w : Vec3 → ℝ) (n q : Vec3 → Vec3) (x₀ y : Vec3)
    (hfar : ∀ bc ∈ T.farClusters θ y, ∀ x ∈ bc.2, ∀ i j k : Fin 3,
      K_near y x i j k = stressletKernel y x i j k) :
    (WithLp.toLp 2 fun i ↦ (1 / (8 * Real.pi)) * (∑ x ∈ T.allPoints, w x *
      ∑ j : Fin 3, ∑ k : Fin 3, K_near y x i j k * (q x j - q x₀ j) * n x k) +
      domainJumpChi Ω y * q x₀ i) =
      (WithLp.toLp 2 fun i ↦ (1 / (8 * Real.pi)) *
        ((T.nearLeaves θ y).map fun bc ↦ ∑ x ∈ bc.2, w x *
          ∑ j : Fin 3, ∑ k : Fin 3, K_near y x i j k * (q x j - q x₀ j) * n x k).sum) +
        exactFarClusterDoubleLayerSum θ T Ω w n q x₀ y := by
  ext i
  simp only [exactFarClusterDoubleLayerSum_apply, PiLp.add_apply]
  let φ : Vec3 → ℝ := fun x ↦ w x * ∑ j : Fin 3, ∑ k : Fin 3,
    K_near y x i j k * (q x j - q x₀ j) * n x k
  have hpart := OctreeCluster.sum_allPoints_eq_farClusters_add_nearLeaves θ y φ hT
  have hfar_eq : ((T.farClusters θ y).map fun bc ↦ ∑ x ∈ bc.2, φ x).sum =
      ((T.farClusters θ y).map fun bc ↦ ∑ x ∈ bc.2, w x * ∑ j : Fin 3, ∑ k : Fin 3,
        stressletKernel y x i j k * (q x j - q x₀ j) * n x k).sum := by
    refine list_map_sum_congr _ _ _ fun bc hbc ↦ Finset.sum_congr rfl fun x hx ↦ ?_
    refine congrArg (w x * ·) (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [hfar bc hbc x hx i j k]
  change (1 / (8 * Real.pi)) * (∑ x ∈ T.allPoints, φ x) + domainJumpChi Ω y * q x₀ i =
    (1 / (8 * Real.pi)) * ((T.nearLeaves θ y).map fun bc ↦ ∑ x ∈ bc.2, φ x).sum +
      ((1 / (8 * Real.pi)) * ((T.farClusters θ y).map fun bc ↦ ∑ x ∈ bc.2, w x *
        ∑ j : Fin 3, ∑ k : Fin 3, stressletKernel y x i j k * (q x j - q x₀ j) * n x k).sum +
        domainJumpChi Ω y * q x₀ i)
  rw [hpart, hfar_eq]; ring

/-- **Exact equivalence to recursive octree MAC traversal (single layer).**
Under `0 < h` and `0 < ρ 0 < ρ 1 < ρ 2`, `locExtrapKitcSingleLayer` equals `extrapolate3 b h ρ`
applied to the recursive octree traversal built from `OctreeCluster.evalTreecode`. -/
theorem locExtrapKitcSingleLayer_eq_extrapolate3_evalTreecode (θ : ℝ) (p : ℕ) (b : ℝ)
    {h : ℝ} (hh : 0 < h) {ρ : Fin 3 → ℝ} (hρ0 : 0 < ρ 0) (hρ01 : ρ 0 < ρ 1) (hρ12 : ρ 1 < ρ 2)
    (T : OctreeCluster) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) :
    locExtrapKitcSingleLayer θ p b h ρ T w n f x₀ y =
      extrapolate3 b h ρ (fun m ↦ WithLp.toLp 2 fun i ↦
        (1 / (8 * Real.pi)) *
          (∑ j : Fin 3,
            (T.evalTreecode θ p (fun y' x' ↦ stokesletKernel y' x' i j)
              (fun y' x' ↦ locRegStokesletKernel (ρ m * h) y' x' i j)
              (fun x ↦ f x j * w x) y -
              inner ℝ (f x₀) (n x₀) *
                T.evalTreecode θ p (fun y' x' ↦ stokesletKernel y' x' i j)
                  (fun y' x' ↦ locRegStokesletKernel (ρ m * h) y' x' i j)
                  (fun x ↦ n x j * w x) y))) := by
  have hterm : ∀ m : Fin 3, (WithLp.toLp 2 fun i ↦
      (1 / (8 * Real.pi)) *
        (∑ j : Fin 3,
          (T.evalTreecode θ p (fun y' x' ↦ stokesletKernel y' x' i j)
            (fun y' x' ↦ locRegStokesletKernel (ρ m * h) y' x' i j)
            (fun x ↦ f x j * w x) y -
            inner ℝ (f x₀) (n x₀) *
              T.evalTreecode θ p (fun y' x' ↦ stokesletKernel y' x' i j)
                (fun y' x' ↦ locRegStokesletKernel (ρ m * h) y' x' i j)
                (fun x ↦ n x j * w x) y))) =
      nearLeafSingleLayerSum θ (ρ m * h) T w n f x₀ y +
        kitcFarSingleLayerSum θ p T w n f x₀ y := fun m ↦
    singleLayer_evalTreecode_eq_nearLeaf_add_kitcFar θ p T
      (locRegStokesletKernel (ρ m * h)) w n f x₀ y
  rw [funext hterm, extrapolate3_add_far b hh hρ0 hρ01 hρ12 _ _, locExtrapKitcSingleLayer_def]

/-- **Exact equivalence to recursive octree MAC traversal (double layer).**
Under `0 < h` and `0 < ρ 0 < ρ 1 < ρ 2`, `locExtrapKitcDoubleLayer` equals `extrapolate3 b h ρ`
applied to the recursive octree traversal built from `OctreeCluster.evalTreecode` plus the domain
jump term. -/
theorem locExtrapKitcDoubleLayer_eq_extrapolate3_evalTreecode (θ : ℝ) (p : ℕ) (b : ℝ)
    {h : ℝ} (hh : 0 < h) {ρ : Fin 3 → ℝ} (hρ0 : 0 < ρ 0) (hρ01 : ρ 0 < ρ 1) (hρ12 : ρ 1 < ρ 2)
    (T : OctreeCluster) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) :
    locExtrapKitcDoubleLayer θ p b h ρ T Ω w n q x₀ y =
      extrapolate3 b h ρ (fun m ↦ WithLp.toLp 2 fun i ↦
        (1 / (8 * Real.pi)) *
          (∑ j : Fin 3, ∑ k : Fin 3,
            (T.evalTreecode θ p (fun y' x' ↦ stressletKernel y' x' i j k)
              (fun y' x' ↦ locRegStressletKernel (ρ m * h) y' x' (n x₀) x₀ b i j k)
              (fun x ↦ q x j * n x k * w x) y -
              q x₀ j *
                T.evalTreecode θ p (fun y' x' ↦ stressletKernel y' x' i j k)
                  (fun y' x' ↦ locRegStressletKernel (ρ m * h) y' x' (n x₀) x₀ b i j k)
                  (fun x ↦ n x k * w x) y)) +
          domainJumpChi Ω y * q x₀ i) := by
  have hterm : ∀ m : Fin 3, (WithLp.toLp 2 fun i ↦
      (1 / (8 * Real.pi)) *
        (∑ j : Fin 3, ∑ k : Fin 3,
          (T.evalTreecode θ p (fun y' x' ↦ stressletKernel y' x' i j k)
            (fun y' x' ↦ locRegStressletKernel (ρ m * h) y' x' (n x₀) x₀ b i j k)
            (fun x ↦ q x j * n x k * w x) y -
            q x₀ j *
              T.evalTreecode θ p (fun y' x' ↦ stressletKernel y' x' i j k)
                (fun y' x' ↦ locRegStressletKernel (ρ m * h) y' x' (n x₀) x₀ b i j k)
                (fun x ↦ n x k * w x) y)) +
        domainJumpChi Ω y * q x₀ i) =
      nearLeafDoubleLayerSum θ (ρ m * h) T w n q x₀ b y +
        kitcFarDoubleLayerSum θ p T Ω w n q x₀ y := fun m ↦
    doubleLayer_evalTreecode_eq_nearLeaf_add_kitcFar θ p T Ω
      (fun y' x' ↦ locRegStressletKernel (ρ m * h) y' x' (n x₀) x₀ b) w n q x₀ y
  rw [funext hterm, extrapolate3_add_far b hh hρ0 hρ01 hρ12 _ _, locExtrapKitcDoubleLayer_def]

/-- **Exact equivalence to recursive octree MAC traversal (fifth-order single layer).**
`locSharpKitcSingleLayer` equals the recursive octree traversal built from
`OctreeCluster.evalTreecode` with near-field kernel `locSharpRegStokesletKernel δ`. -/
theorem locSharpKitcSingleLayer_eq_evalTreecode (θ : ℝ) (p : ℕ) (δ : ℝ)
    (T : OctreeCluster) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) :
    locSharpKitcSingleLayer θ p δ T w n f x₀ y =
      WithLp.toLp 2 fun i ↦
        (1 / (8 * Real.pi)) *
          (∑ j : Fin 3,
            (T.evalTreecode θ p (fun y' x' ↦ stokesletKernel y' x' i j)
              (fun y' x' ↦ locSharpRegStokesletKernel δ y' x' i j)
              (fun x ↦ f x j * w x) y -
              inner ℝ (f x₀) (n x₀) *
                T.evalTreecode θ p (fun y' x' ↦ stokesletKernel y' x' i j)
                  (fun y' x' ↦ locSharpRegStokesletKernel δ y' x' i j)
                  (fun x ↦ n x j * w x) y)) :=
  (singleLayer_evalTreecode_eq_nearLeaf_add_kitcFar θ p T
    (locSharpRegStokesletKernel δ) w n f x₀ y).symm

/-- **Exact equivalence to recursive octree MAC traversal (fifth-order double layer).**
`locSharpKitcDoubleLayer` equals the recursive octree traversal built from
`OctreeCluster.evalTreecode` with near-field kernel `locSharpRegStressletKernel δ` plus the domain
jump term. -/
theorem locSharpKitcDoubleLayer_eq_evalTreecode (θ : ℝ) (p : ℕ) (δ : ℝ)
    (T : OctreeCluster) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    locSharpKitcDoubleLayer θ p δ T Ω w n q x₀ b y =
      WithLp.toLp 2 fun i ↦
        (1 / (8 * Real.pi)) *
          (∑ j : Fin 3, ∑ k : Fin 3,
            (T.evalTreecode θ p (fun y' x' ↦ stressletKernel y' x' i j k)
              (fun y' x' ↦ locSharpRegStressletKernel δ y' x' (n x₀) x₀ b i j k)
              (fun x ↦ q x j * n x k * w x) y -
              q x₀ j *
                T.evalTreecode θ p (fun y' x' ↦ stressletKernel y' x' i j k)
                  (fun y' x' ↦ locSharpRegStressletKernel δ y' x' (n x₀) x₀ b i j k)
                  (fun x ↦ n x k * w x) y)) +
          domainJumpChi Ω y * q x₀ i :=
  (doubleLayer_evalTreecode_eq_nearLeaf_add_kitcFar θ p T Ω
    (fun y' x' ↦ locSharpRegStressletKernel δ y' x' (n x₀) x₀ b) w n q x₀ y).symm

private lemma rho_pos_and_le_two' {ρ : Fin 3 → ℝ} (hρ0 : 0 < ρ 0) (hρ01 : ρ 0 < ρ 1)
    (hρ12 : ρ 1 < ρ 2) (m : Fin 3) : 0 < ρ m ∧ ρ m ≤ ρ 2 := by
  fin_cases m
  · exact ⟨hρ0, (hρ01.trans hρ12).le⟩
  · exact ⟨hρ0.trans hρ01, hρ12.le⟩
  · exact ⟨(hρ0.trans hρ01).trans hρ12, le_rfl⟩

/-- **Exact single-layer octree near-plus-exact-far splitting** when every MAC-accepted far
cluster lies strictly beyond `6 * δ` from `y`. -/
theorem locRegSingleLayerSum_eq_nearLeaf_add_exactFar {θ δ : ℝ} (hδ : 0 < δ)
    {T : OctreeCluster} (hT : T.IsOctreePartition) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3))
    (hfar : ∀ bc ∈ T.farClusters θ y, ∀ x ∈ bc.2, 6 * δ < ‖y - x‖) :
    locRegSingleLayerSum δ T.allPoints w n f x₀ y =
      nearLeafSingleLayerSum θ δ T w n f x₀ y + exactFarClusterSingleLayerSum θ T w n f x₀ y := by
  rw [locRegSingleLayerSum_def, nearLeafSingleLayerSum_def]
  exact singleLayer_allPoints_eq_nearLeaf_add_exactFar θ hT (locRegStokesletKernel δ) w n f x₀ y
    fun bc hbc x hx ↦ locRegStokesletKernel_eq_stokesletKernel hδ (hfar bc hbc x hx)

/-- **Exact double-layer octree near-plus-exact-far splitting** when `y = x₀ + b • n x₀` and every
MAC-accepted far cluster lies strictly beyond `6 * δ` from `y`. -/
theorem locRegDoubleLayerSum_eq_nearLeaf_add_exactFar {θ δ b : ℝ} (hδ : 0 < δ)
    {T : OctreeCluster} (hT : T.IsOctreePartition) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (w : EuclideanSpace ℝ (Fin 3) → ℝ) (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {x₀ y : EuclideanSpace ℝ (Fin 3)} (hy : y = x₀ + b • n x₀)
    (hfar : ∀ bc ∈ T.farClusters θ y, ∀ x ∈ bc.2, 6 * δ < ‖y - x‖) :
    locRegDoubleLayerSum δ T.allPoints Ω w n q x₀ b y =
      nearLeafDoubleLayerSum θ δ T w n q x₀ b y +
        exactFarClusterDoubleLayerSum θ T Ω w n q x₀ y := by
  rw [locRegDoubleLayerSum_def, nearLeafDoubleLayerSum_def]
  exact doubleLayer_allPoints_eq_nearLeaf_add_exactFar θ hT Ω
    (fun y' x' ↦ locRegStressletKernel δ y' x' (n x₀) x₀ b) w n q x₀ y
    fun bc hbc x hx ↦ locRegStressletKernel_eq_stressletKernel hδ hy (hfar bc hbc x hx)

/-- **Exact fifth-order single-layer octree near-plus-exact-far splitting** when every
MAC-accepted far cluster lies strictly beyond `6 * δ` from `y`. -/
theorem locSharpRegSingleLayerSum_eq_nearLeaf_add_exactFar {θ δ : ℝ} (hδ : 0 < δ)
    {T : OctreeCluster} (hT : T.IsOctreePartition) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3))
    (hfar : ∀ bc ∈ T.farClusters θ y, ∀ x ∈ bc.2, 6 * δ < ‖y - x‖) :
    locSharpRegSingleLayerSum δ T.allPoints w n f x₀ y =
      nearLeafSharpSingleLayerSum θ δ T w n f x₀ y +
        exactFarClusterSingleLayerSum θ T w n f x₀ y := by
  rw [locSharpRegSingleLayerSum_def, nearLeafSharpSingleLayerSum_def]
  exact singleLayer_allPoints_eq_nearLeaf_add_exactFar θ hT (locSharpRegStokesletKernel δ) w n f
    x₀ y fun bc hbc x hx ↦ locSharpRegStokesletKernel_eq_stokesletKernel hδ (hfar bc hbc x hx)

/-- **Exact fifth-order double-layer octree near-plus-exact-far splitting** when
`y = x₀ + b • n x₀` and every MAC-accepted far cluster lies strictly beyond `6 * δ` from `y`. -/
theorem locSharpRegDoubleLayerSum_eq_nearLeaf_add_exactFar {θ δ b : ℝ} (hδ : 0 < δ)
    {T : OctreeCluster} (hT : T.IsOctreePartition) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (w : EuclideanSpace ℝ (Fin 3) → ℝ) (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {x₀ y : EuclideanSpace ℝ (Fin 3)} (hy : y = x₀ + b • n x₀)
    (hfar : ∀ bc ∈ T.farClusters θ y, ∀ x ∈ bc.2, 6 * δ < ‖y - x‖) :
    locSharpRegDoubleLayerSum δ T.allPoints Ω w n q x₀ b y =
      nearLeafSharpDoubleLayerSum θ δ T w n q x₀ b y +
        exactFarClusterDoubleLayerSum θ T Ω w n q x₀ y := by
  rw [locSharpRegDoubleLayerSum_def, nearLeafSharpDoubleLayerSum_def]
  exact doubleLayer_allPoints_eq_nearLeaf_add_exactFar θ hT Ω
    (fun y' x' ↦ locSharpRegStressletKernel δ y' x' (n x₀) x₀ b) w n q x₀ y
    fun bc hbc x hx ↦ locSharpRegStressletKernel_eq_stressletKernel hδ hy (hfar bc hbc x hx)

/-- **Unit-gain single-layer far-field perturbation identity.**
Reusing `kitcFarSingleLayerSum` across all three $\delta_m = \rho_m h$ causes the KITC far-field
approximation error to propagate with gain factor `1` rather than $\sum_m |w_m| = 21$. -/
theorem locExtrapKitcSingleLayer_sub_extrapolate3_exact (θ : ℝ) (p : ℕ) (b : ℝ) {h : ℝ}
    (hh : 0 < h) {ρ : Fin 3 → ℝ} (hρ0 : 0 < ρ 0) (hρ01 : ρ 0 < ρ 1) (hρ12 : ρ 1 < ρ 2)
    {T : OctreeCluster} (hT : T.IsOctreePartition) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3))
    (hfar : ∀ bc ∈ T.farClusters θ y, ∀ x ∈ bc.2, 6 * (ρ 2 * h) < ‖y - x‖) :
    locExtrapKitcSingleLayer θ p b h ρ T w n f x₀ y -
        extrapolate3 b h ρ (fun m ↦ locRegSingleLayerSum (ρ m * h) T.allPoints w n f x₀ y) =
      kitcFarSingleLayerSum θ p T w n f x₀ y - exactFarClusterSingleLayerSum θ T w n f x₀ y := by
  have hsplit : (fun m : Fin 3 ↦ locRegSingleLayerSum (ρ m * h) T.allPoints w n f x₀ y) =
      fun m ↦ nearLeafSingleLayerSum θ (ρ m * h) T w n f x₀ y +
        exactFarClusterSingleLayerSum θ T w n f x₀ y := funext fun m ↦ by
    have hρm := rho_pos_and_le_two' hρ0 hρ01 hρ12 m
    exact locRegSingleLayerSum_eq_nearLeaf_add_exactFar (mul_pos hρm.1 hh) hT w n f x₀ y
      fun bc hbc x hx ↦ lt_of_le_of_lt (by nlinarith) (hfar bc hbc x hx)
  rw [locExtrapKitcSingleLayer_def, hsplit, extrapolate3_add_far b hh hρ0 hρ01 hρ12 _ _]
  abel

/-- **Unit-gain double-layer far-field perturbation identity.** -/
theorem locExtrapKitcDoubleLayer_sub_extrapolate3_exact (θ : ℝ) (p : ℕ) (b : ℝ) {h : ℝ}
    (hh : 0 < h) {ρ : Fin 3 → ℝ} (hρ0 : 0 < ρ 0) (hρ01 : ρ 0 < ρ 1) (hρ12 : ρ 1 < ρ 2)
    {T : OctreeCluster} (hT : T.IsOctreePartition) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (w : EuclideanSpace ℝ (Fin 3) → ℝ) (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {x₀ y : EuclideanSpace ℝ (Fin 3)} (hy : y = x₀ + b • n x₀)
    (hfar : ∀ bc ∈ T.farClusters θ y, ∀ x ∈ bc.2, 6 * (ρ 2 * h) < ‖y - x‖) :
    locExtrapKitcDoubleLayer θ p b h ρ T Ω w n q x₀ y -
        extrapolate3 b h ρ (fun m ↦ locRegDoubleLayerSum (ρ m * h) T.allPoints Ω w n q x₀ b y) =
      kitcFarDoubleLayerSum θ p T Ω w n q x₀ y -
        exactFarClusterDoubleLayerSum θ T Ω w n q x₀ y := by
  have hsplit : (fun m : Fin 3 ↦ locRegDoubleLayerSum (ρ m * h) T.allPoints Ω w n q x₀ b y) =
      fun m ↦ nearLeafDoubleLayerSum θ (ρ m * h) T w n q x₀ b y +
        exactFarClusterDoubleLayerSum θ T Ω w n q x₀ y := funext fun m ↦ by
    have hρm := rho_pos_and_le_two' hρ0 hρ01 hρ12 m
    exact locRegDoubleLayerSum_eq_nearLeaf_add_exactFar (mul_pos hρm.1 hh) hT Ω w n q hy
      fun bc hbc x hx ↦ lt_of_le_of_lt (by nlinarith) (hfar bc hbc x hx)
  rw [locExtrapKitcDoubleLayer_def, hsplit, extrapolate3_add_far b hh hρ0 hρ01 hρ12 _ _]
  abel

/-- **Fifth-order single-layer KITC far-field perturbation identity.**
When every MAC-accepted far cluster lies strictly beyond `6 * δ` from `y`, the near-leaf sums
cancel and `locSharpKitcSingleLayer - locSharpRegSingleLayerSum` equals
`kitcFarSingleLayerSum - exactFarClusterSingleLayerSum`. -/
theorem locSharpKitcSingleLayer_sub_locSharpRegSingleLayerSum (θ : ℝ) (p : ℕ) {δ : ℝ}
    (hδ : 0 < δ) {T : OctreeCluster} (hT : T.IsOctreePartition)
    (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3))
    (hfar : ∀ bc ∈ T.farClusters θ y, ∀ x ∈ bc.2, 6 * δ < ‖y - x‖) :
    locSharpKitcSingleLayer θ p δ T w n f x₀ y -
        locSharpRegSingleLayerSum δ T.allPoints w n f x₀ y =
      kitcFarSingleLayerSum θ p T w n f x₀ y - exactFarClusterSingleLayerSum θ T w n f x₀ y := by
  rw [locSharpKitcSingleLayer_def,
    locSharpRegSingleLayerSum_eq_nearLeaf_add_exactFar hδ hT w n f x₀ y hfar]
  abel

/-- **Fifth-order double-layer KITC far-field perturbation identity.**
When `y = x₀ + b • n x₀` and every MAC-accepted far cluster lies strictly beyond `6 * δ` from `y`,
the near-leaf sums cancel and `locSharpKitcDoubleLayer - locSharpRegDoubleLayerSum` equals
`kitcFarDoubleLayerSum - exactFarClusterDoubleLayerSum`. -/
theorem locSharpKitcDoubleLayer_sub_locSharpRegDoubleLayerSum (θ : ℝ) (p : ℕ) (b : ℝ) {δ : ℝ}
    (hδ : 0 < δ) {T : OctreeCluster} (hT : T.IsOctreePartition)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {x₀ y : EuclideanSpace ℝ (Fin 3)} (hy : y = x₀ + b • n x₀)
    (hfar : ∀ bc ∈ T.farClusters θ y, ∀ x ∈ bc.2, 6 * δ < ‖y - x‖) :
    locSharpKitcDoubleLayer θ p δ T Ω w n q x₀ b y -
        locSharpRegDoubleLayerSum δ T.allPoints Ω w n q x₀ b y =
      kitcFarDoubleLayerSum θ p T Ω w n q x₀ y -
        exactFarClusterDoubleLayerSum θ T Ω w n q x₀ y := by
  rw [locSharpKitcDoubleLayer_def,
    locSharpRegDoubleLayerSum_eq_nearLeaf_add_exactFar hδ hT Ω w n q hy hfar]
  abel

/-- **Chebyshev kernel-interpolation error bound for `kitcFarSingleLayerSum`.** -/
theorem norm_kitcFarSingleLayerSum_sub_exactFar_le (θ : ℝ) (p : ℕ) (T : OctreeCluster)
    (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) {ε : ℝ}
    (hε : ∀ bc ∈ T.farClusters θ y, ∀ x ∈ bc.2, ∀ i j : Fin 3,
      |stokesletKernel y x i j -
        kitcKernelInterp bc.1 p (fun y' x' ↦ stokesletKernel y' x' i j) y x| ≤ ε) :
    ‖kitcFarSingleLayerSum θ p T w n f x₀ y -
        exactFarClusterSingleLayerSum θ T w n f x₀ y‖ ≤
      (3 / (8 * Real.pi)) * ε * ((T.farClusters θ y).map fun bc ↦
        ∑ x ∈ bc.2, |w x| * ∑ j : Fin 3, |f x j - inner ℝ (f x₀) (n x₀) * n x j|).sum := by
  have hdiff : kitcFarSingleLayerSum θ p T w n f x₀ y -
      exactFarClusterSingleLayerSum θ T w n f x₀ y =
      WithLp.toLp 2 fun i ↦
        kitcFarSingleLayerSum θ p T w n f x₀ y i -
          exactFarClusterSingleLayerSum θ T w n f x₀ y i := by ext i; simp
  rw [hdiff]
  refine (norm_toLp_le_sum_abs _).trans ?_
  have hcomp : ∀ i : Fin 3,
      |kitcFarSingleLayerSum θ p T w n f x₀ y i -
          exactFarClusterSingleLayerSum θ T w n f x₀ y i| ≤
        (1 / (8 * Real.pi)) * ε * ((T.farClusters θ y).map fun bc ↦
          ∑ x ∈ bc.2, |w x| * ∑ j : Fin 3, |f x j - inner ℝ (f x₀) (n x₀) * n x j|).sum := by
    intro i
    simp only [kitcFarSingleLayerSum_apply, exactFarClusterSingleLayerSum_apply, ← mul_sub,
      abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (8 * Real.pi)), ← list_map_sum_sub]
    have hbc_eq : ∀ bc ∈ T.farClusters θ y,
        (∑ k : Fin 3 → Fin (p + 1), ∑ j : Fin 3,
          stokesletKernel y (boxChebyshevPoint bc.1 p k) i j *
            (stokesletModWeightF bc.1 p bc.2 f w j k -
              inner ℝ (f x₀) (n x₀) * stokesletModWeightN bc.1 p bc.2 n w j k)) -
          (∑ x ∈ bc.2, w x * ∑ j : Fin 3,
            stokesletKernel y x i j * (f x j - inner ℝ (f x₀) (n x₀) * n x j)) =
        ∑ x ∈ bc.2, w x * ∑ j : Fin 3,
          (kitcKernelInterp bc.1 p (fun y' x' ↦ stokesletKernel y' x' i j) y x -
            stokesletKernel y x i j) * (f x j - inner ℝ (f x₀) (n x₀) * n x j) := by
      intro bc _
      have hid := stokesletSubtracted_kitc_eq_six_weights bc.1 p bc.2 f n w x₀ y i
      have hid' : ∑ x ∈ bc.2, ∑ j : Fin 3,
          kitcKernelInterp bc.1 p (fun y' x' ↦ stokesletKernel y' x' i j) y x *
            (f x j - inner ℝ (f x₀) (n x₀) * n x j) * w x =
          ∑ k : Fin 3 → Fin (p + 1), ∑ j : Fin 3,
            stokesletKernel y (boxChebyshevPoint bc.1 p k) i j *
              (stokesletModWeightF bc.1 p bc.2 f w j k -
                inner ℝ (f x₀) (n x₀) * stokesletModWeightN bc.1 p bc.2 n w j k) :=
        mul_left_cancel₀ (by positivity : (1 / (8 * Real.pi)) ≠ 0) hid
      rw [← hid']
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hbc_le : ∀ bc ∈ T.farClusters θ y,
        |(∑ k : Fin 3 → Fin (p + 1), ∑ j : Fin 3,
            stokesletKernel y (boxChebyshevPoint bc.1 p k) i j *
              (stokesletModWeightF bc.1 p bc.2 f w j k -
                inner ℝ (f x₀) (n x₀) * stokesletModWeightN bc.1 p bc.2 n w j k)) -
            (∑ x ∈ bc.2, w x * ∑ j : Fin 3,
              stokesletKernel y x i j * (f x j - inner ℝ (f x₀) (n x₀) * n x j))| ≤
          ε * ∑ x ∈ bc.2, |w x| * ∑ j : Fin 3, |f x j - inner ℝ (f x₀) (n x₀) * n x j| := by
      intro bc hbc
      rw [hbc_eq bc hbc, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx ↦ ?_)
      rw [abs_mul, mul_left_comm, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)) (abs_nonneg _)
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (hε bc hbc x hx i j) (abs_nonneg _)
    calc (1 / (8 * Real.pi)) *
          |((T.farClusters θ y).map fun bc ↦
            (∑ k : Fin 3 → Fin (p + 1), ∑ j : Fin 3,
              stokesletKernel y (boxChebyshevPoint bc.1 p k) i j *
                (stokesletModWeightF bc.1 p bc.2 f w j k -
                  inner ℝ (f x₀) (n x₀) * stokesletModWeightN bc.1 p bc.2 n w j k)) -
            (∑ x ∈ bc.2, w x * ∑ j : Fin 3,
              stokesletKernel y x i j * (f x j - inner ℝ (f x₀) (n x₀) * n x j))).sum|
        ≤ (1 / (8 * Real.pi)) *
            ((T.farClusters θ y).map fun bc ↦
              |(∑ k : Fin 3 → Fin (p + 1), ∑ j : Fin 3,
                stokesletKernel y (boxChebyshevPoint bc.1 p k) i j *
                  (stokesletModWeightF bc.1 p bc.2 f w j k -
                    inner ℝ (f x₀) (n x₀) * stokesletModWeightN bc.1 p bc.2 n w j k)) -
              (∑ x ∈ bc.2, w x * ∑ j : Fin 3,
                stokesletKernel y x i j *
                  (f x j - inner ℝ (f x₀) (n x₀) * n x j))|).sum := by
          gcongr; exact abs_list_map_sum_le _ _
      _ ≤ (1 / (8 * Real.pi)) *
            ((T.farClusters θ y).map fun bc ↦
              ε * ∑ x ∈ bc.2, |w x| *
                ∑ j : Fin 3, |f x j - inner ℝ (f x₀) (n x₀) * n x j|).sum := by
          gcongr; exact list_map_sum_le_sum _ _ _ hbc_le
      _ = (1 / (8 * Real.pi)) * ε * ((T.farClusters θ y).map fun bc ↦
            ∑ x ∈ bc.2, |w x| * ∑ j : Fin 3, |f x j - inner ℝ (f x₀) (n x₀) * n x j|).sum := by
          rw [list_map_sum_mul_left]; ring
  refine (Finset.sum_le_sum fun i _ ↦ hcomp i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- **Chebyshev kernel-interpolation error bound for `kitcFarDoubleLayerSum`.** -/
theorem norm_kitcFarDoubleLayerSum_sub_exactFar_le (θ : ℝ) (p : ℕ) (T : OctreeCluster)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) {ε : ℝ}
    (hε : ∀ bc ∈ T.farClusters θ y, ∀ x ∈ bc.2, ∀ i j k : Fin 3,
      |stressletKernel y x i j k -
        kitcKernelInterp bc.1 p (fun y' x' ↦ stressletKernel y' x' i j k) y x| ≤ ε) :
    ‖kitcFarDoubleLayerSum θ p T Ω w n q x₀ y -
        exactFarClusterDoubleLayerSum θ T Ω w n q x₀ y‖ ≤
      (3 / (8 * Real.pi)) * ε * ((T.farClusters θ y).map fun bc ↦
        ∑ x ∈ bc.2, |w x| * ∑ j : Fin 3, ∑ k : Fin 3, |(q x j - q x₀ j) * n x k|).sum := by
  have hdiff : kitcFarDoubleLayerSum θ p T Ω w n q x₀ y -
      exactFarClusterDoubleLayerSum θ T Ω w n q x₀ y =
      WithLp.toLp 2 fun i ↦
        kitcFarDoubleLayerSum θ p T Ω w n q x₀ y i -
          exactFarClusterDoubleLayerSum θ T Ω w n q x₀ y i := by ext i; simp
  rw [hdiff]
  refine (norm_toLp_le_sum_abs _).trans ?_
  have hcomp : ∀ i : Fin 3,
      |kitcFarDoubleLayerSum θ p T Ω w n q x₀ y i -
          exactFarClusterDoubleLayerSum θ T Ω w n q x₀ y i| ≤
        (1 / (8 * Real.pi)) * ε * ((T.farClusters θ y).map fun bc ↦
          ∑ x ∈ bc.2, |w x| * ∑ j : Fin 3, ∑ k : Fin 3, |(q x j - q x₀ j) * n x k|).sum := by
    intro i
    simp only [kitcFarDoubleLayerSum_apply, exactFarClusterDoubleLayerSum_apply,
      add_sub_add_right_eq_sub]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (8 * Real.pi)),
      ← list_map_sum_sub]
    have hbc_eq : ∀ bc ∈ T.farClusters θ y,
        (∑ idx : Fin 3 → Fin (p + 1), ∑ j : Fin 3, ∑ m : Fin 3,
          stressletKernel y (boxChebyshevPoint bc.1 p idx) i j m *
            (stressletModWeightQN bc.1 p bc.2 q n w j m idx -
              q x₀ j * stressletModWeightN bc.1 p bc.2 n w m idx)) -
          (∑ x ∈ bc.2, w x * ∑ j : Fin 3, ∑ m : Fin 3,
            stressletKernel y x i j m * (q x j - q x₀ j) * n x m) =
        ∑ x ∈ bc.2, w x * ∑ j : Fin 3, ∑ m : Fin 3,
          (kitcKernelInterp bc.1 p (fun y' x' ↦ stressletKernel y' x' i j m) y x -
            stressletKernel y x i j m) * ((q x j - q x₀ j) * n x m) := by
      intro bc _
      have hid := stressletSubtracted_kitc_eq_twelve_weights bc.1 p bc.2 q n w x₀ y i
      have hid' : ∑ x ∈ bc.2, ∑ j : Fin 3, ∑ m : Fin 3,
          kitcKernelInterp bc.1 p (fun y' x' ↦ stressletKernel y' x' i j m) y x *
            (q x j - q x₀ j) * n x m * w x =
          ∑ idx : Fin 3 → Fin (p + 1), ∑ j : Fin 3, ∑ m : Fin 3,
            stressletKernel y (boxChebyshevPoint bc.1 p idx) i j m *
              (stressletModWeightQN bc.1 p bc.2 q n w j m idx -
                q x₀ j * stressletModWeightN bc.1 p bc.2 n w m idx) :=
        mul_left_cancel₀ (by positivity : (1 / (8 * Real.pi)) ≠ 0) hid
      rw [← hid']
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    have hbc_le : ∀ bc ∈ T.farClusters θ y,
        |(∑ idx : Fin 3 → Fin (p + 1), ∑ j : Fin 3, ∑ m : Fin 3,
            stressletKernel y (boxChebyshevPoint bc.1 p idx) i j m *
              (stressletModWeightQN bc.1 p bc.2 q n w j m idx -
                q x₀ j * stressletModWeightN bc.1 p bc.2 n w m idx)) -
            (∑ x ∈ bc.2, w x * ∑ j : Fin 3, ∑ m : Fin 3,
              stressletKernel y x i j m * (q x j - q x₀ j) * n x m)| ≤
          ε * ∑ x ∈ bc.2, |w x| * ∑ j : Fin 3, ∑ m : Fin 3, |(q x j - q x₀ j) * n x m| := by
      intro bc hbc
      rw [hbc_eq bc hbc, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx ↦ ?_)
      rw [abs_mul, mul_left_comm, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)) (abs_nonneg _)
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (hε bc hbc x hx i j m) (abs_nonneg _)
    calc (1 / (8 * Real.pi)) *
          |((T.farClusters θ y).map fun bc ↦
            (∑ idx : Fin 3 → Fin (p + 1), ∑ j : Fin 3, ∑ m : Fin 3,
              stressletKernel y (boxChebyshevPoint bc.1 p idx) i j m *
                (stressletModWeightQN bc.1 p bc.2 q n w j m idx -
                  q x₀ j * stressletModWeightN bc.1 p bc.2 n w m idx)) -
            (∑ x ∈ bc.2, w x * ∑ j : Fin 3, ∑ m : Fin 3,
              stressletKernel y x i j m * (q x j - q x₀ j) * n x m)).sum|
        ≤ (1 / (8 * Real.pi)) *
            ((T.farClusters θ y).map fun bc ↦
              |(∑ idx : Fin 3 → Fin (p + 1), ∑ j : Fin 3, ∑ m : Fin 3,
                stressletKernel y (boxChebyshevPoint bc.1 p idx) i j m *
                  (stressletModWeightQN bc.1 p bc.2 q n w j m idx -
                    q x₀ j * stressletModWeightN bc.1 p bc.2 n w m idx)) -
              (∑ x ∈ bc.2, w x * ∑ j : Fin 3, ∑ m : Fin 3,
                stressletKernel y x i j m * (q x j - q x₀ j) * n x m)|).sum := by
          gcongr; exact abs_list_map_sum_le _ _
      _ ≤ (1 / (8 * Real.pi)) *
            ((T.farClusters θ y).map fun bc ↦
              ε * ∑ x ∈ bc.2, |w x| *
                ∑ j : Fin 3, ∑ m : Fin 3, |(q x j - q x₀ j) * n x m|).sum := by
          gcongr; exact list_map_sum_le_sum _ _ _ hbc_le
      _ = (1 / (8 * Real.pi)) * ε * ((T.farClusters θ y).map fun bc ↦
            ∑ x ∈ bc.2, |w x| * ∑ j : Fin 3, ∑ m : Fin 3, |(q x j - q x₀ j) * n x m|).sum := by
          rw [list_map_sum_mul_left]; ring
  refine (Finset.sum_le_sum fun i _ ↦ hcomp i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

private lemma norm_sub_le_of_sub_eq {u v c d : Vec3} (h : u - v = d) :
    ‖u - c‖ ≤ ‖d‖ + ‖v - c‖ := by
  calc ‖u - c‖ = ‖(u - v) + (v - c)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖u - v‖ + ‖v - c‖ := norm_add_le _ _
    _ = ‖d‖ + ‖v - c‖ := by rw [h]

/-- **Unconditional sphere end-to-end single-layer error decomposition.**
Connects `locExtrapKitcSingleLayer` directly to the continuous sphere layer potential
`stokesSingleLayer (sphereSurfaceMeasure x_c a) f y` across all $y \in \mathbb{R}^3$ via
`stokesSingleLayerSubtracted_sphere_eq` for `0 < a`, with zero callback error binders. -/
theorem norm_locExtrapKitcSingleLayer_sub_sphere_le (θ : ℝ) (p : ℕ) (b : ℝ) {h : ℝ}
    (hh : 0 < h) {ρ : Fin 3 → ℝ} (hρ0 : 0 < ρ 0) (hρ01 : ρ 0 < ρ 1) (hρ12 : ρ 1 < ρ 2)
    {T : OctreeCluster} (hT : T.IsOctreePartition) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    {x_c : EuclideanSpace ℝ (Fin 3)} {a : ℝ} (ha : 0 < a)
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : ContinuousOn f (Metric.sphere x_c a)) (x₀ y : EuclideanSpace ℝ (Fin 3))
    (hfar : ∀ bc ∈ T.farClusters θ y, ∀ x ∈ bc.2, 6 * (ρ 2 * h) < ‖y - x‖) :
    ‖locExtrapKitcSingleLayer θ p b h ρ T w (sphereOutwardNormal x_c a) f x₀ y -
        stokesSingleLayer (sphereSurfaceMeasure x_c a) f y‖ ≤
      ‖kitcFarSingleLayerSum θ p T w (sphereOutwardNormal x_c a) f x₀ y -
          exactFarClusterSingleLayerSum θ T w (sphereOutwardNormal x_c a) f x₀ y‖ +
        ‖extrapolate3 b h ρ
            (fun m ↦ locRegSingleLayerSum (ρ m * h) T.allPoints w
              (sphereOutwardNormal x_c a) f x₀ y) -
          stokesSingleLayerSubtracted (sphereSurfaceMeasure x_c a)
            (sphereOutwardNormal x_c a) f x₀ y‖ := by
  rw [← stokesSingleLayerSubtracted_sphere_eq x_c ha hf x₀ y]
  exact norm_sub_le_of_sub_eq (locExtrapKitcSingleLayer_sub_extrapolate3_exact θ p b hh hρ0 hρ01
    hρ12 hT w (sphereOutwardNormal x_c a) f x₀ y hfar)

/-- **Unconditional sphere end-to-end double-layer error decomposition.**
Connects `locExtrapKitcDoubleLayer` directly to `stokesDoubleLayer (sphereSurfaceMeasure x_c a)
(sphereOutwardNormal x_c a) q y` across all $y \in \mathbb{R}^3$ satisfying
`y = x₀ + b • sphereOutwardNormal x_c a x₀` via `stokesDoubleLayerSubtracted_sphere_eq` for
`0 < a`. -/
theorem norm_locExtrapKitcDoubleLayer_sub_sphere_le (θ : ℝ) (p : ℕ) (b : ℝ) {h : ℝ}
    (hh : 0 < h) {ρ : Fin 3 → ℝ} (hρ0 : 0 < ρ 0) (hρ01 : ρ 0 < ρ 1) (hρ12 : ρ 1 < ρ 2)
    {T : OctreeCluster} (hT : T.IsOctreePartition) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    {x_c : EuclideanSpace ℝ (Fin 3)} {a : ℝ} (ha : 0 < a)
    {q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hq : ContinuousOn q (Metric.sphere x_c a)) (x₀ : EuclideanSpace ℝ (Fin 3))
    {y : EuclideanSpace ℝ (Fin 3)} (hyb : y = x₀ + b • sphereOutwardNormal x_c a x₀)
    (hfar : ∀ bc ∈ T.farClusters θ y, ∀ x ∈ bc.2, 6 * (ρ 2 * h) < ‖y - x‖) :
    ‖locExtrapKitcDoubleLayer θ p b h ρ T (Metric.ball x_c a) w
          (sphereOutwardNormal x_c a) q x₀ y -
        stokesDoubleLayer (sphereSurfaceMeasure x_c a) (sphereOutwardNormal x_c a) q y‖ ≤
      ‖kitcFarDoubleLayerSum θ p T (Metric.ball x_c a) w (sphereOutwardNormal x_c a) q x₀ y -
          exactFarClusterDoubleLayerSum θ T (Metric.ball x_c a) w
            (sphereOutwardNormal x_c a) q x₀ y‖ +
        ‖extrapolate3 b h ρ
            (fun m ↦ locRegDoubleLayerSum (ρ m * h) T.allPoints (Metric.ball x_c a) w
              (sphereOutwardNormal x_c a) q x₀ b y) -
          stokesDoubleLayerSubtracted (sphereSurfaceMeasure x_c a) (Metric.ball x_c a)
            (sphereOutwardNormal x_c a) q x₀ y‖ := by
  rw [← stokesDoubleLayerSubtracted_sphere_eq x_c ha hq x₀ y]
  exact norm_sub_le_of_sub_eq (locExtrapKitcDoubleLayer_sub_extrapolate3_exact θ p b hh hρ0 hρ01
    hρ12 hT (Metric.ball x_c a) w (sphereOutwardNormal x_c a) q hyb hfar)

/-- **Unconditional sphere end-to-end fifth-order single-layer error decomposition.**
Connects `locSharpKitcSingleLayer` directly to the continuous sphere layer potential
`stokesSingleLayer (sphereSurfaceMeasure x_c a) f y` across all $y \in \mathbb{R}^3$ (including
on-surface targets $y = x_0$) via `stokesSingleLayerSubtracted_sphere_eq` for `0 < a`. -/
theorem norm_locSharpKitcSingleLayer_sub_sphere_le (θ : ℝ) (p : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {T : OctreeCluster} (hT : T.IsOctreePartition) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    {x_c : EuclideanSpace ℝ (Fin 3)} {a : ℝ} (ha : 0 < a)
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : ContinuousOn f (Metric.sphere x_c a)) (x₀ y : EuclideanSpace ℝ (Fin 3))
    (hfar : ∀ bc ∈ T.farClusters θ y, ∀ x ∈ bc.2, 6 * δ < ‖y - x‖) :
    ‖locSharpKitcSingleLayer θ p δ T w (sphereOutwardNormal x_c a) f x₀ y -
        stokesSingleLayer (sphereSurfaceMeasure x_c a) f y‖ ≤
      ‖kitcFarSingleLayerSum θ p T w (sphereOutwardNormal x_c a) f x₀ y -
          exactFarClusterSingleLayerSum θ T w (sphereOutwardNormal x_c a) f x₀ y‖ +
        ‖locSharpRegSingleLayerSum δ T.allPoints w (sphereOutwardNormal x_c a) f x₀ y -
          stokesSingleLayerSubtracted (sphereSurfaceMeasure x_c a)
            (sphereOutwardNormal x_c a) f x₀ y‖ := by
  rw [← stokesSingleLayerSubtracted_sphere_eq x_c ha hf x₀ y]
  exact norm_sub_le_of_sub_eq (locSharpKitcSingleLayer_sub_locSharpRegSingleLayerSum θ p hδ hT w
    (sphereOutwardNormal x_c a) f x₀ y hfar)

/-- **Unconditional sphere end-to-end fifth-order double-layer error decomposition.**
Connects `locSharpKitcDoubleLayer` directly to `stokesDoubleLayer (sphereSurfaceMeasure x_c a)
(sphereOutwardNormal x_c a) q y` across all $y \in \mathbb{R}^3$ satisfying
`y = x₀ + b • sphereOutwardNormal x_c a x₀` (including on-surface self-evaluation at $y = x_0$ with
$b = 0$) via `stokesDoubleLayerSubtracted_sphere_eq` for `0 < a`. -/
theorem norm_locSharpKitcDoubleLayer_sub_sphere_le (θ : ℝ) (p : ℕ) (b : ℝ) {δ : ℝ}
    (hδ : 0 < δ) {T : OctreeCluster} (hT : T.IsOctreePartition)
    (w : EuclideanSpace ℝ (Fin 3) → ℝ) {x_c : EuclideanSpace ℝ (Fin 3)} {a : ℝ} (ha : 0 < a)
    {q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hq : ContinuousOn q (Metric.sphere x_c a)) (x₀ : EuclideanSpace ℝ (Fin 3))
    {y : EuclideanSpace ℝ (Fin 3)} (hyb : y = x₀ + b • sphereOutwardNormal x_c a x₀)
    (hfar : ∀ bc ∈ T.farClusters θ y, ∀ x ∈ bc.2, 6 * δ < ‖y - x‖) :
    ‖locSharpKitcDoubleLayer θ p δ T (Metric.ball x_c a) w
          (sphereOutwardNormal x_c a) q x₀ b y -
        stokesDoubleLayer (sphereSurfaceMeasure x_c a) (sphereOutwardNormal x_c a) q y‖ ≤
      ‖kitcFarDoubleLayerSum θ p T (Metric.ball x_c a) w (sphereOutwardNormal x_c a) q x₀ y -
          exactFarClusterDoubleLayerSum θ T (Metric.ball x_c a) w
            (sphereOutwardNormal x_c a) q x₀ y‖ +
        ‖locSharpRegDoubleLayerSum δ T.allPoints (Metric.ball x_c a) w
            (sphereOutwardNormal x_c a) q x₀ b y -
          stokesDoubleLayerSubtracted (sphereSurfaceMeasure x_c a) (Metric.ball x_c a)
            (sphereOutwardNormal x_c a) q x₀ y‖ := by
  rw [← stokesDoubleLayerSubtracted_sphere_eq x_c ha hq x₀ y]
  exact norm_sub_le_of_sub_eq (locSharpKitcDoubleLayer_sub_locSharpRegDoubleLayerSum θ p b hδ hT
    (Metric.ball x_c a) w (sphereOutwardNormal x_c a) q hyb hfar)

/-- **OpenMP target-loop partition invariance**: summing any target-loop reduction of
`locExtrapKitcSingleLayer` over `Y` agrees identically with reducing over pairwise-disjoint thread
blocks covering `Y`. -/
theorem sum_locExtrapKitcSingleLayer_partition {nThreads : ℕ} {V : Type*} [AddCommMonoid V]
    (θ : ℝ) (p : ℕ) (b h : ℝ) (ρ : Fin 3 → ℝ) (T : OctreeCluster)
    (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → V)
    (Y : Finset (EuclideanSpace ℝ (Fin 3)))
    (part : Fin nThreads → Finset (EuclideanSpace ℝ (Fin 3)))
    (hdisj : Pairwise fun s t ↦ Disjoint (part s) (part t))
    (hcover : Finset.univ.biUnion part = Y) :
    ∑ y ∈ Y, g y (locExtrapKitcSingleLayer θ p b h ρ T w n f (x₀ y) y) =
      ∑ t : Fin nThreads,
        ∑ y ∈ part t, g y (locExtrapKitcSingleLayer θ p b h ρ T w n f (x₀ y) y) := by
  rw [← hcover]
  exact Finset.sum_biUnion fun _ _ _ _ hst ↦ hdisj hst

/-- **Existence of a balanced `n`-thread OpenMP target partition.**
For any `0 < n` and target set `Y`, there exists a partition of `Y` into `n` pairwise-disjoint
thread blocks covering `Y`, summing in cardinality to `Y.card`, with each block having at most
`(Y.card + n - 1) / n` target points. -/
theorem exists_balanced_targetPartition {n : ℕ} (hn : 0 < n)
    (Y : Finset (EuclideanSpace ℝ (Fin 3))) :
    ∃ part : Fin n → Finset (EuclideanSpace ℝ (Fin 3)),
      Pairwise (fun s t ↦ Disjoint (part s) (part t)) ∧
        Finset.univ.biUnion part = Y ∧
        ∑ t : Fin n, (part t).card = Y.card ∧
        ∀ t : Fin n, (part t).card ≤ (Y.card + n - 1) / n := by
  classical
  let e : Y ≃ Fin Y.card := Y.equivFin
  let part : Fin n → Finset (EuclideanSpace ℝ (Fin 3)) := fun t ↦
    Y.filter fun y ↦ ∃ hy : y ∈ Y, (e ⟨y, hy⟩).val % n = t.val
  have hdisj : Pairwise fun s t ↦ Disjoint (part s) (part t) := fun s t hst ↦ by
    dsimp only; rw [Finset.disjoint_left]
    intro y hys hyt
    obtain ⟨_, hy₁, he₁⟩ := Finset.mem_filter.mp hys
    obtain ⟨_, hy₂, he₂⟩ := Finset.mem_filter.mp hyt
    exact hst (Fin.ext (by rw [← he₁, ← he₂]))
  have hcover : Finset.univ.biUnion part = Y := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, part]
    constructor
    · rintro ⟨_, hy, _⟩; exact hy
    · intro hy
      exact ⟨⟨(e ⟨y, hy⟩).val % n, Nat.mod_lt _ hn⟩, hy, hy, rfl⟩
  have hcard_sum : ∑ t : Fin n, (part t).card = Y.card := by
    rw [← Finset.card_biUnion (fun _ _ _ _ hst ↦ hdisj hst), hcover]
  refine ⟨part, hdisj, hcover, hcard_sum, fun t ↦ ?_⟩
  let q := (Y.card + n - 1) / n
  let injFin : part t → Fin q := fun y ↦
    ⟨(e ⟨y.1, (Finset.mem_filter.mp y.2).1⟩).val / n, by
      have hy_lt : (e ⟨y.1, (Finset.mem_filter.mp y.2).1⟩).val < Y.card := (e _).isLt
      have h1 := Nat.div_mul_le_self (e ⟨y.1, (Finset.mem_filter.mp y.2).1⟩).val n
      have hq : Y.card ≤ q * n := by
        have hlt := Nat.lt_div_mul_add hn (a := Y.card + n - 1)
        change Y.card ≤ ((Y.card + n - 1) / n) * n
        omega
      exact (Nat.div_lt_iff_lt_mul hn).mpr (by omega)⟩
  have hinj : Function.Injective injFin := fun a b hab ↦ by
    obtain ⟨haY, haY', ha_mod⟩ := Finset.mem_filter.mp a.2
    obtain ⟨hbY, hbY', hb_mod⟩ := Finset.mem_filter.mp b.2
    have hdiv : (e ⟨a.1, haY'⟩).val / n = (e ⟨b.1, hbY'⟩).val / n :=
      Fin.mk.inj hab
    have hval : (e ⟨a.1, haY'⟩).val = (e ⟨b.1, hbY'⟩).val := by
      rw [← Nat.div_add_mod (e ⟨a.1, haY'⟩).val n, hdiv, ha_mod, ← hb_mod,
        Nat.div_add_mod (e ⟨b.1, hbY'⟩).val n]
    have hsub : (⟨a.1, haY'⟩ : Y) = ⟨b.1, hbY'⟩ := e.injective (Fin.ext hval)
    exact Subtype.ext (congrArg (Subtype.val : Y → Vec3) hsub)
  simpa using Fintype.card_le_of_injective injFin hinj

end Papers.arxiv_2507_00156

end
