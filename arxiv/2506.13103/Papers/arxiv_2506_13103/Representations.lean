module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Soltanifar, "Descriptions of Cantor
   Sets: A Set-Theoretic Survey and Open Problems", arXiv:2506.13103v4,
   https://arxiv.org/abs/2506.13103v4, DOI: https://doi.org/10.69882/adba.chf.2026071. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.BorelHierarchy
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Borel Hierarchy and General, Nested, and IFS Representations of Cantor Sets

This module formalizes Sections 2.1–2.4 of Mohsen Soltanifar, *Descriptions of Cantor Sets: A
Set-Theoretic Survey and Open Problems* (`arXiv:2506.13103v4`):

1. **The Borel hierarchy on $[0, 1]$ (Section 2.1)**:
   Finite boldface classes $\boldsymbol{\Sigma}^0_n$ and $\boldsymbol{\Pi}^0_n$ restricted to
   $[0, 1]$ (evaluated in the ambient topology of $\mathbb{R}$, so level-1 openness is ambient
   while closedness and level-2 $F_\sigma = \boldsymbol{\Sigma}^0_2$,
   $G_\delta = \boldsymbol{\Pi}^0_2$ agree with the subspace topology of $[0, 1]$), verifying that
   every closed subset of $[0, 1]$ is simultaneously $F_\sigma$ and $G_\delta$ and every open
   subset of $[0, 1]$ is $G_\delta$.
2. **General representation (Section 2.2)**:
   Subsets $\Gamma = [0, 1] \setminus \bigcup_{n=0}^\infty I_n^*$ obtained by excising a countable
   pairwise-disjoint family of open subintervals of $[0, 1]$, their equivalent intersection
   representation $\Gamma = \bigcap_{n=0}^\infty ([0, 1] \setminus I_n^*)$, and proofs that every
   such $\Gamma$ is closed, $F_\sigma$, and $G_\delta$ via its $1/(n + 1)$-neighborhoods.
3. **Nested representation (Section 2.3)**:
   Staged nested interval constructions $I_n = \bigcup_{k < s_n} I_{n, k}$ with $s_0 = 1$,
   strictly increasing $s_n$, pairwise-disjoint closed intervals, parent-child refinement, and
   maximum interval diameter tending to $0$.
4. **Iterated Function System (IFS) representation (Section 2.4)**:
   Finite families $\mathcal{T} = \{T_k\}_{k \in \mathrm{Fin}\,K}$ ($K \ge 2$) of affine
   contractions $T_k(x) = r_k x + c_k$ on $[0, 1]$ with separated images, the Hutchinson set
   operator $T(I) = \bigcup_k T_k(I)$, its Hausdorff-metric contraction bound, and uniqueness and
   invariance $\Gamma = T(\Gamma)$ of its compact attractor.

## Main declarations

- `IsSigma0OnIcc`, `IsPi0OnIcc`, `IsFSigmaOnIcc`, `IsGDeltaOnIcc`: Borel hierarchy levels on
  `[0, 1]`.
- `IsGeneralCantorSet`, `IsGeneralCantorSet.isClosed`, `IsGeneralCantorSet.isFSigma`,
  `IsGeneralCantorSet.isGDelta`, `IsGeneralCantorSet.eq_iInter_metricThickening`:
  general excised-open-interval representation and its $F_\sigma$ / $G_\delta$ properties.
- `NestedCantorData`, `IsNestedCantorSet`: staged nested closed-interval representation.
- `AffineContraction`, `AffineIFS`, `AffineIFS.hutchinson`, `AffineIFS.attractor`,
  `AffineIFS.hausdorffDist_hutchinson_le`, `AffineIFS.attractor_invariant`,
  `AffineIFS.eq_attractor_of_invariant`: affine IFS representation and Hutchinson contraction.

## Source correspondence

- `preprintarticle.tex`:
  - Section 2.1: `IsSigma0OnIcc`, `IsPi0OnIcc`, `IsFSigmaOnIcc`,
    `IsGDeltaOnIcc`, `isClosed_Icc_isFSigma`, `isClosed_Icc_isGDelta`, `isOpen_Icc_isGDelta`.
  - Section 2.2 (Equations (1)–(2)): `IsGeneralCantorSet`,
    `isGeneralCantorSet_iff_iInter_sdiff`, `IsGeneralCantorSet.subset_Icc`,
    `IsGeneralCantorSet.nonempty`, `IsGeneralCantorSet.isClosed`, `IsGeneralCantorSet.isFSigma`,
    `IsGeneralCantorSet.isGDelta`, `IsGeneralCantorSet.eq_iInter_metricThickening`.
  - Section 2.3 (Equation (4)): `NestedCantorData`, `NestedCantorData.stageSet`,
    `NestedCantorData.limitSet`, `IsNestedCantorSet`.
  - Section 2.4: `AffineContraction`, `AffineIFS`, `AffineIFS.maxRatio`,
    `AffineIFS.hutchinson`, `AffineIFS.stageSet`, `AffineIFS.attractor`,
    `AffineIFS.hausdorffDist_hutchinson_le`, `AffineIFS.attractor_invariant`,
    `AffineIFS.eq_attractor_of_invariant`, `IsIFSCantorSet`.
-/

@[expose] public section

namespace Papers.arxiv_2506_13103

open Set Filter Topology Metric PaperLib.Descriptive
open scoped ENNReal NNReal

/-! ### Section 2.1: The Borel Hierarchy on `[0, 1]` -/

section BorelHierarchyIcc

/-- A subset `E ⊆ [0, 1]` lies at level `n` of the boldface additive Borel hierarchy in the
ambient topology of `ℝ` (so `n = 1` corresponds to subsets of `[0, 1]` that are open in `ℝ`,
while `n = 2` corresponds to $F_\sigma = \Sigma^0_2$ and agrees with the subspace topology on
`[0, 1]`). -/
def IsSigma0OnIcc (n : ℕ) (E : Set ℝ) : Prop :=
  E ⊆ Icc (0 : ℝ) 1 ∧ IsBoldfaceSigma0 n E

@[simp]
lemma isSigma0OnIcc_iff (n : ℕ) (E : Set ℝ) :
    IsSigma0OnIcc n E ↔ E ⊆ Icc (0 : ℝ) 1 ∧ IsBoldfaceSigma0 n E :=
  Iff.rfl

/-- A subset `E ⊆ [0, 1]` lies at level `n` of the boldface multiplicative Borel hierarchy in
the ambient topology of `ℝ` (`n = 1` gives $\Pi^0_1$ closed subsets of `[0, 1]`, and `n = 2`
gives $G_\delta = \Pi^0_2$, both agreeing with the subspace topology on `[0, 1]`). -/
def IsPi0OnIcc (n : ℕ) (E : Set ℝ) : Prop :=
  E ⊆ Icc (0 : ℝ) 1 ∧ IsBoldfacePi0 n E

@[simp]
lemma isPi0OnIcc_iff (n : ℕ) (E : Set ℝ) :
    IsPi0OnIcc n E ↔ E ⊆ Icc (0 : ℝ) 1 ∧ IsBoldfacePi0 n E :=
  Iff.rfl

/-- The class $F_\sigma = \Sigma^0_2$ of countable unions of closed subsets of `[0, 1]`. -/
def IsFSigmaOnIcc (E : Set ℝ) : Prop :=
  IsSigma0OnIcc 2 E

@[simp]
lemma isFSigmaOnIcc_iff (E : Set ℝ) : IsFSigmaOnIcc E ↔ IsSigma0OnIcc 2 E :=
  Iff.rfl

/-- The class $G_\delta = \Pi^0_2$ of countable intersections of open subsets of `[0, 1]`. -/
def IsGDeltaOnIcc (E : Set ℝ) : Prop :=
  IsPi0OnIcc 2 E

@[simp]
lemma isGDeltaOnIcc_iff (E : Set ℝ) : IsGDeltaOnIcc E ↔ IsPi0OnIcc 2 E :=
  Iff.rfl

/-- Every closed subset of `[0, 1]` is $F_\sigma$ ($\Sigma^0_2$). -/
theorem isClosed_Icc_isFSigma {E : Set ℝ} (hsub : E ⊆ Icc (0 : ℝ) 1) (hcl : IsClosed E) :
    IsFSigmaOnIcc E := by
  refine ⟨hsub, ?_⟩
  rw [isBoldfaceSigma0_two_iff_exists_isClosed]
  exact ⟨fun _ ↦ E, fun _ ↦ hcl, (iUnion_const E).symm⟩

/-- Every closed subset of `[0, 1]` is $G_\delta$ ($\Pi^0_2$). -/
theorem isClosed_Icc_isGDelta {E : Set ℝ} (hsub : E ⊆ Icc (0 : ℝ) 1) (hcl : IsClosed E) :
    IsGDeltaOnIcc E := by
  refine ⟨hsub, ?_⟩
  rw [isBoldfacePi0_two_iff_isGδ]
  exact hcl.isGδ

/-- Every open subset of `[0, 1]` is $G_\delta$ ($\Pi^0_2$). -/
theorem isOpen_Icc_isGDelta {E : Set ℝ} (hsub : E ⊆ Icc (0 : ℝ) 1) (hop : IsOpen E) :
    IsGDeltaOnIcc E := by
  refine ⟨hsub, ?_⟩
  rw [isBoldfacePi0_two_iff_isGδ]
  exact hop.isGδ

end BorelHierarchyIcc

/-! ### Section 2.2: General Representation -/

section GeneralRepresentation

/-- A subset `Γ ⊆ [0, 1]` admits a **general representation** if `Γ = [0, 1] \ ⋃ n, (a n, b n)`
for a countable family of pairwise disjoint open subintervals `(a n, b n) ⊆ [0, 1]` (allowing
degenerate intervals `a n = b n` so finite excised families are covered uniformly). -/
def IsGeneralCantorSet (Γ : Set ℝ) : Prop :=
  ∃ a b : ℕ → ℝ,
    (∀ n, a n ≤ b n) ∧
    (∀ n, Ioo (a n) (b n) ⊆ Icc (0 : ℝ) 1) ∧
    Pairwise (fun m n ↦ Disjoint (Ioo (a m) (b m)) (Ioo (a n) (b n))) ∧
    Γ = Icc (0 : ℝ) 1 \ ⋃ n : ℕ, Ioo (a n) (b n)

lemma isGeneralCantorSet_def (Γ : Set ℝ) :
    IsGeneralCantorSet Γ =
      ∃ a b : ℕ → ℝ,
        (∀ n, a n ≤ b n) ∧
        (∀ n, Ioo (a n) (b n) ⊆ Icc (0 : ℝ) 1) ∧
        Pairwise (fun m n ↦ Disjoint (Ioo (a m) (b m)) (Ioo (a n) (b n))) ∧
        Γ = Icc (0 : ℝ) 1 \ ⋃ n : ℕ, Ioo (a n) (b n) :=
  rfl

/-- Equivalent countable-intersection form $\Gamma = \bigcap_{n=0}^\infty ([0, 1] \setminus I_n^*)$
of the general representation (Equation (2) of Section 2.2). -/
theorem isGeneralCantorSet_iff_iInter_sdiff {Γ : Set ℝ} :
    IsGeneralCantorSet Γ ↔
      ∃ a b : ℕ → ℝ,
        (∀ n, a n ≤ b n) ∧
        (∀ n, Ioo (a n) (b n) ⊆ Icc (0 : ℝ) 1) ∧
        Pairwise (fun m n ↦ Disjoint (Ioo (a m) (b m)) (Ioo (a n) (b n))) ∧
        Γ = ⋂ n : ℕ, (Icc (0 : ℝ) 1 \ Ioo (a n) (b n)) := by
  simp only [IsGeneralCantorSet, sdiff_iUnion]

/-- Every general Cantor set is a subset of `[0, 1]`. -/
theorem IsGeneralCantorSet.subset_Icc {Γ : Set ℝ} (hΓ : IsGeneralCantorSet Γ) :
    Γ ⊆ Icc (0 : ℝ) 1 := by
  rcases hΓ with ⟨_, _, _, _, _, rfl⟩
  exact sdiff_subset

/-- Every general Cantor set is nonempty (it always contains `0` and `1`). -/
theorem IsGeneralCantorSet.nonempty {Γ : Set ℝ} (hΓ : IsGeneralCantorSet Γ) : Γ.Nonempty := by
  rcases hΓ with ⟨a, b, _, hsub, _, rfl⟩
  refine ⟨0, ⟨left_mem_Icc.mpr zero_le_one, ?_⟩⟩
  simp only [mem_iUnion, mem_Ioo, not_exists, not_and_or, not_lt]
  intro n
  by_cases ha0 : a n < 0
  · right
    by_contra! hb0
    have hmem : a n / 2 ∈ Ioo (a n) (b n) := ⟨by linarith, by linarith⟩
    linarith [(hsub n hmem).1]
  · left
    linarith

/-- Every general Cantor set is closed in `ℝ`. -/
theorem IsGeneralCantorSet.isClosed {Γ : Set ℝ} (hΓ : IsGeneralCantorSet Γ) : IsClosed Γ := by
  rcases hΓ with ⟨a, b, _, _, _, rfl⟩
  exact isClosed_Icc.sdiff (isOpen_iUnion fun _ ↦ isOpen_Ioo)

/-- Every general Cantor set is $F_\sigma$ ($\Sigma^0_2$) in `[0, 1]`. -/
theorem IsGeneralCantorSet.isFSigma {Γ : Set ℝ} (hΓ : IsGeneralCantorSet Γ) : IsFSigmaOnIcc Γ :=
  isClosed_Icc_isFSigma hΓ.subset_Icc hΓ.isClosed

/-- Every general Cantor set is $G_\delta$ ($\Pi^0_2$) in `[0, 1]`. -/
theorem IsGeneralCantorSet.isGDelta {Γ : Set ℝ} (hΓ : IsGeneralCantorSet Γ) : IsGDeltaOnIcc Γ :=
  isClosed_Icc_isGDelta hΓ.subset_Icc hΓ.isClosed

/-- Explicit $1/(n + 1)$-neighborhood intersection $\Gamma = \bigcap_{n=0}^\infty \{x \in [0, 1]
\mid \mathrm{infDist}\,x\,\Gamma < \frac{1}{n + 1}\}$ witnessing that $\Gamma$ is $G_\delta$ in
`[0, 1]` (Section 2.2). -/
theorem IsGeneralCantorSet.eq_iInter_metricThickening {Γ : Set ℝ} (hΓ : IsGeneralCantorSet Γ) :
    Γ = ⋂ n : ℕ, {x ∈ Icc (0 : ℝ) 1 | infDist x Γ < 1 / ((n : ℝ) + 1)} := by
  ext x
  simp only [mem_iInter, mem_ofPred_eq]
  constructor
  · intro hx n
    refine ⟨hΓ.subset_Icc hx, ?_⟩
    rw [infDist_zero_of_mem hx]
    positivity
  · intro hx
    have hzero : infDist x Γ = 0 := by
      refine le_antisymm ?_ infDist_nonneg
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hlt : 1 / ((n : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ hpos]
        have h1 : 1 < ε * (n : ℝ) := (div_lt_iff₀' hε).mp hn
        linarith
      linarith [(hx n).2]
    exact (hΓ.isClosed.mem_iff_infDist_zero hΓ.nonempty).mpr hzero

end GeneralRepresentation

/-! ### Section 2.3: Nested Representation -/

section NestedRepresentation

/-- Staged data for a **nested representation** of a Cantor set on `[0, 1]`: a strictly
increasing count `s : ℕ → ℕ` with `s 0 = 1`, closed intervals `[left n k, right n k] ⊆ [0, 1]`
(`k < s n`) that are pairwise disjoint at each stage, refine parent intervals with every parent
having at least one child, and have maximum stage diameter tending to `0`. -/
structure NestedCantorData where
  /-- Number of retained closed intervals at stage `n`. -/
  s : ℕ → ℕ
  /-- Base stage has a single interval. -/
  s_zero : s 0 = 1
  /-- The number of intervals grows strictly with `n`. -/
  s_strictMono : StrictMono s
  /-- Left endpoints of stage-`n` intervals (`k < s n`). -/
  left : ℕ → ℕ → ℝ
  /-- Right endpoints of stage-`n` intervals (`k < s n`). -/
  right : ℕ → ℕ → ℝ
  /-- Base interval is `[0, 1]`. -/
  left_zero : left 0 0 = 0
  /-- Base interval is `[0, 1]`. -/
  right_zero : right 0 0 = 1
  /-- Each stage-`n` interval is non-degenerate (`left n k ≤ right n k`). -/
  le_endpoint : ∀ n k, k < s n → left n k ≤ right n k
  /-- Each stage-`n` interval lies in `[0, 1]`. -/
  mem_Icc : ∀ n k, k < s n → Icc (left n k) (right n k) ⊆ Icc (0 : ℝ) 1
  /-- Stage-`n` intervals are ordered left-to-right and pairwise disjoint. -/
  strictOrder : ∀ n j k, j < k → k < s n → right n j < left n k
  /-- Every stage-`(n + 1)` interval is contained in a stage-`n` parent interval. -/
  child_subset_parent : ∀ n k, k < s (n + 1) →
    ∃ j < s n, Icc (left (n + 1) k) (right (n + 1) k) ⊆ Icc (left n j) (right n j)
  /-- Every stage-`n` interval contains at least one stage-`(n + 1)` child interval. -/
  parent_has_child : ∀ n j, j < s n →
    ∃ k < s (n + 1), Icc (left (n + 1) k) (right (n + 1) k) ⊆ Icc (left n j) (right n j)
  /-- Stage diameters tend uniformly to `0`. -/
  diam_tendsto : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ k < s n, right n k - left n k < ε

/-- The stage-`n` union $I_n = \bigcup_{k < s_n} [l_{n, k}, r_{n, k}]$ of a nested Cantor
construction. -/
def NestedCantorData.stageSet (D : NestedCantorData) (n : ℕ) : Set ℝ :=
  ⋃ k ∈ Finset.range (D.s n), Icc (D.left n k) (D.right n k)

lemma NestedCantorData.stageSet_def (D : NestedCantorData) (n : ℕ) :
    D.stageSet n = ⋃ k ∈ Finset.range (D.s n), Icc (D.left n k) (D.right n k) :=
  rfl

@[simp]
lemma NestedCantorData.stageSet_zero (D : NestedCantorData) :
    D.stageSet 0 = Icc (0 : ℝ) 1 := by
  simp [NestedCantorData.stageSet, D.s_zero, D.left_zero, D.right_zero]

/-- The limit Cantor set $\Gamma = \bigcap_{n=0}^\infty I_n$ of a nested construction. -/
def NestedCantorData.limitSet (D : NestedCantorData) : Set ℝ :=
  ⋂ n : ℕ, D.stageSet n

lemma NestedCantorData.limitSet_def (D : NestedCantorData) :
    D.limitSet = ⋂ n : ℕ, D.stageSet n :=
  rfl

/-- Stage sets of a nested construction are descending (`I_{n+1} ⊆ I_n`). -/
theorem NestedCantorData.stageSet_antitone (D : NestedCantorData) : Antitone D.stageSet := by
  refine antitone_nat_of_succ_le fun n x hx ↦ ?_
  simp only [NestedCantorData.stageSet, Finset.mem_range, mem_iUnion, exists_prop] at hx ⊢
  rcases hx with ⟨k, hk, hxk⟩
  obtain ⟨j, hj, hsub⟩ := D.child_subset_parent n k hk
  exact ⟨j, hj, hsub hxk⟩

/-- A subset `Γ ⊆ [0, 1]` admits a **nested representation** if `Γ = D.limitSet` for some
`D : NestedCantorData`. -/
def IsNestedCantorSet (Γ : Set ℝ) : Prop :=
  ∃ D : NestedCantorData, Γ = D.limitSet

lemma isNestedCantorSet_def (Γ : Set ℝ) :
    IsNestedCantorSet Γ = ∃ D : NestedCantorData, Γ = D.limitSet :=
  rfl

end NestedRepresentation

/-! ### Section 2.4: Iterated Function System (IFS) Representation -/

section IFSRepresentation

/-- An **affine contraction** $T(x) = r x + c$ mapping `[0, 1]` into `[0, 1]` with contraction
coefficient $r \in [0, 1)$. -/
@[ext]
structure AffineContraction where
  /-- Contraction coefficient (slope) $r \in [0, 1)$. -/
  ratio : ℝ
  /-- Translation intercept $c \in [0, 1]$. -/
  shift : ℝ
  /-- Nonnegativity of contraction coefficient. -/
  ratio_nonneg : 0 ≤ ratio
  /-- Strict contraction condition $r < 1$. -/
  ratio_lt_one : ratio < 1
  /-- Lower endpoint $T(0) = c \ge 0$. -/
  shift_nonneg : 0 ≤ shift
  /-- Upper endpoint $T(1) = r + c \le 1$. -/
  ratio_add_shift_le_one : ratio + shift ≤ 1

/-- Evaluation of an affine contraction $T(x) = r x + c$. -/
def AffineContraction.apply (T : AffineContraction) (x : ℝ) : ℝ :=
  T.ratio * x + T.shift

@[simp]
lemma AffineContraction.apply_eq (T : AffineContraction) (x : ℝ) :
    T.apply x = T.ratio * x + T.shift :=
  rfl

/-- Every affine contraction is `ratio`-Lipschitz on `ℝ`. -/
theorem AffineContraction.lipschitzWith (T : AffineContraction) :
    LipschitzWith (Real.toNNReal T.ratio) T.apply := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ T.ratio_nonneg]
  have heq : T.apply x - T.apply y = T.ratio * (x - y) := by
    simp only [AffineContraction.apply_eq]
    ring
  rw [heq, abs_mul, abs_of_nonneg T.ratio_nonneg]

/-- Every affine contraction maps `[0, 1]` into `[0, 1]`. -/
theorem AffineContraction.mapsTo_Icc (T : AffineContraction) :
    MapsTo T.apply (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
  intro x hx
  simp only [AffineContraction.apply_eq]
  refine ⟨?_, ?_⟩
  · nlinarith [T.ratio_nonneg, T.shift_nonneg, hx.1]
  · nlinarith [T.ratio_nonneg, T.ratio_add_shift_le_one, hx.2]

/-- A finite **affine iterated function system (IFS)**
$\mathcal{T} = \{T_k\}_{k \in \mathrm{Fin}\,K}$ ($K \ge 2$) on `[0, 1]` with pairwise-separated
component intervals. -/
structure AffineIFS where
  /-- Number of maps $K \ge 2$. -/
  numMaps : ℕ
  /-- At least two contractions. -/
  two_le_numMaps : 2 ≤ numMaps
  /-- The family of affine contractions. -/
  maps : Fin numMaps → AffineContraction
  /-- Non-overlapping component intervals $T_i([0, 1])$ and $T_j([0, 1])$. -/
  separated : ∀ i j : Fin numMaps, i ≠ j →
    (maps i).apply 1 ≤ (maps j).apply 0 ∨ (maps j).apply 1 ≤ (maps i).apply 0

/-- Strict separation of the component intervals $T_i([0, 1])$ and $T_j([0, 1])$, ensuring
that $T^{\circ n}([0, 1])$ consists of $K^n$ pairwise-disjoint closed intervals. -/
def AffineIFS.IsStrictlySeparated (F : AffineIFS) : Prop :=
  ∀ i j : Fin F.numMaps, i ≠ j →
    (F.maps i).apply 1 < (F.maps j).apply 0 ∨ (F.maps j).apply 1 < (F.maps i).apply 0

lemma AffineIFS.fin_nonempty (F : AffineIFS) :
    (Finset.univ : Finset (Fin F.numMaps)).Nonempty := by
  have h2 := F.two_le_numMaps
  exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

/-- Maximum contraction ratio $r = \max_{k} \mathrm{cont.coeff}(T_k) \in [0, 1)$. -/
noncomputable def AffineIFS.maxRatio (F : AffineIFS) : ℝ :=
  Finset.univ.sup' F.fin_nonempty (fun k ↦ (F.maps k).ratio)

lemma AffineIFS.le_maxRatio (F : AffineIFS) (k : Fin F.numMaps) :
    (F.maps k).ratio ≤ F.maxRatio :=
  Finset.le_sup' (fun j ↦ (F.maps j).ratio) (Finset.mem_univ k)

/-- The maximum contraction ratio of an affine IFS is nonnegative. -/
theorem AffineIFS.maxRatio_nonneg (F : AffineIFS) : 0 ≤ F.maxRatio := by
  obtain ⟨k, _⟩ := F.fin_nonempty
  exact le_trans (F.maps k).ratio_nonneg (F.le_maxRatio k)

/-- The maximum contraction ratio of an affine IFS is strictly less than `1`. -/
theorem AffineIFS.maxRatio_lt_one (F : AffineIFS) : F.maxRatio < 1 := by
  rw [AffineIFS.maxRatio, Finset.sup'_lt_iff]
  intro k _
  exact (F.maps k).ratio_lt_one

/-- The Hutchinson set operator $T(I) = \bigcup_{k=1}^K T_k(I)$ of an affine IFS. -/
def AffineIFS.hutchinson (F : AffineIFS) (I : Set ℝ) : Set ℝ :=
  ⋃ k : Fin F.numMaps, (F.maps k).apply '' I

lemma AffineIFS.hutchinson_def (F : AffineIFS) (I : Set ℝ) :
    F.hutchinson I = ⋃ k : Fin F.numMaps, (F.maps k).apply '' I :=
  rfl

/-- The $n$-th iterate $T^{\circ n}([0, 1])$ of the Hutchinson operator. -/
def AffineIFS.stageSet (F : AffineIFS) (n : ℕ) : Set ℝ :=
  F.hutchinson^[n] (Icc (0 : ℝ) 1)

@[simp]
lemma AffineIFS.stageSet_zero (F : AffineIFS) : F.stageSet 0 = Icc (0 : ℝ) 1 :=
  rfl

@[simp]
lemma AffineIFS.stageSet_succ (F : AffineIFS) (n : ℕ) :
    F.stageSet (n + 1) = F.hutchinson (F.stageSet n) :=
  Function.iterate_succ_apply' F.hutchinson n (Icc (0 : ℝ) 1)

/-- The attractor $\Gamma = \bigcap_{n=0}^\infty T^{\circ n}([0, 1])$ of an affine IFS. -/
def AffineIFS.attractor (F : AffineIFS) : Set ℝ :=
  ⋂ n : ℕ, F.stageSet n

lemma AffineIFS.attractor_def (F : AffineIFS) :
    F.attractor = ⋂ n : ℕ, F.stageSet n :=
  rfl

/-- The Hutchinson operator preserves subsets of `[0, 1]`. -/
theorem AffineIFS.hutchinson_subset_Icc (F : AffineIFS) {I : Set ℝ} (hI : I ⊆ Icc (0 : ℝ) 1) :
    F.hutchinson I ⊆ Icc (0 : ℝ) 1 := by
  refine iUnion_subset fun _ ↦ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (F.maps _).mapsTo_Icc (hI hx)

/-- The Hutchinson operator is monotone under set inclusion. -/
theorem AffineIFS.hutchinson_mono (F : AffineIFS) {A B : Set ℝ} (hAB : A ⊆ B) :
    F.hutchinson A ⊆ F.hutchinson B :=
  iUnion_mono fun _ ↦ image_mono hAB

/-- The Hutchinson operator preserves nonemptiness. -/
theorem AffineIFS.hutchinson_nonempty (F : AffineIFS) {I : Set ℝ} (hI : I.Nonempty) :
    (F.hutchinson I).Nonempty := by
  obtain ⟨k, _⟩ := F.fin_nonempty
  exact (hI.image _).mono (subset_iUnion (fun j ↦ (F.maps j).apply '' I) k)

/-- The Hutchinson operator preserves compactness. -/
theorem AffineIFS.hutchinson_isCompact (F : AffineIFS) {I : Set ℝ} (hI : IsCompact I) :
    IsCompact (F.hutchinson I) :=
  isCompact_iUnion fun k ↦ hI.image (F.maps k).lipschitzWith.continuous

/-- Every stage set `F.stageSet n` is a nonempty compact subset of `[0, 1]`. -/
theorem AffineIFS.stageSet_props (F : AffineIFS) (n : ℕ) :
    F.stageSet n ⊆ Icc (0 : ℝ) 1 ∧ (F.stageSet n).Nonempty ∧ IsCompact (F.stageSet n) := by
  induction n with
  | zero =>
    exact ⟨Subset.rfl, nonempty_Icc.mpr zero_le_one, isCompact_Icc⟩
  | succ n ih =>
    rw [AffineIFS.stageSet_succ]
    exact ⟨F.hutchinson_subset_Icc ih.1, F.hutchinson_nonempty ih.2.1,
      F.hutchinson_isCompact ih.2.2⟩

/-- Stage sets of an affine IFS are descending (`stageSet (n + 1) ⊆ stageSet n`). -/
theorem AffineIFS.stageSet_antitone (F : AffineIFS) : Antitone F.stageSet := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  induction n with
  | zero =>
    simpa using F.hutchinson_subset_Icc Subset.rfl
  | succ n ih =>
    simpa only [AffineIFS.stageSet_succ] using F.hutchinson_mono ih

/-- **Hausdorff-metric contraction property (Section 2.4)**: for any two nonempty compact sets
$A, B \subseteq \mathbb{R}$, $d_H(T(A), T(B)) \le r \cdot d_H(A, B)$ where
$r = \max_k \mathrm{cont.coeff}(T_k)$. -/
theorem AffineIFS.hausdorffDist_hutchinson_le (F : AffineIFS) {A B : Set ℝ}
    (hA_ne : A.Nonempty) (hA_cp : IsCompact A) (hB_ne : B.Nonempty) (hB_cp : IsCompact B) :
    hausdorffDist (F.hutchinson A) (F.hutchinson B) ≤ F.maxRatio * hausdorffDist A B := by
  have hfin : hausdorffEDist A B ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hA_ne hB_ne hA_cp.isBounded hB_cp.isBounded
  refine hausdorffDist_le_of_mem_dist
    (mul_nonneg F.maxRatio_nonneg hausdorffDist_nonneg) ?_ ?_
  · intro x hx
    simp only [AffineIFS.hutchinson_def, mem_iUnion, mem_image] at hx
    rcases hx with ⟨k, a, ha, rfl⟩
    obtain ⟨b, hb, hab⟩ := hB_cp.exists_infDist_eq_dist hB_ne a
    refine ⟨(F.maps k).apply b, mem_iUnion.mpr ⟨k, mem_image_of_mem _ hb⟩, ?_⟩
    have hlip := (F.maps k).lipschitzWith.dist_le_mul a b
    rw [Real.coe_toNNReal _ (F.maps k).ratio_nonneg] at hlip
    have hinf : dist a b ≤ hausdorffDist A B := by
      rw [← hab]
      exact infDist_le_hausdorffDist_of_mem ha hfin
    calc
      dist ((F.maps k).apply a) ((F.maps k).apply b)
        ≤ (F.maps k).ratio * dist a b := hlip
      _ ≤ F.maxRatio * hausdorffDist A B :=
        mul_le_mul (F.le_maxRatio k) hinf dist_nonneg F.maxRatio_nonneg
  · intro y hy
    simp only [AffineIFS.hutchinson_def, mem_iUnion, mem_image] at hy
    rcases hy with ⟨k, b, hb, rfl⟩
    obtain ⟨a, ha, hab⟩ := hA_cp.exists_infDist_eq_dist hA_ne b
    refine ⟨(F.maps k).apply a, mem_iUnion.mpr ⟨k, mem_image_of_mem _ ha⟩, ?_⟩
    have hlip := (F.maps k).lipschitzWith.dist_le_mul b a
    rw [Real.coe_toNNReal _ (F.maps k).ratio_nonneg] at hlip
    have hinf : dist b a ≤ hausdorffDist A B := by
      rw [← hab]
      rw [hausdorffEDist_comm] at hfin
      rw [hausdorffDist_comm]
      exact infDist_le_hausdorffDist_of_mem hb hfin
    calc
      dist ((F.maps k).apply b) ((F.maps k).apply a)
        ≤ (F.maps k).ratio * dist b a := hlip
      _ ≤ F.maxRatio * hausdorffDist A B :=
        mul_le_mul (F.le_maxRatio k) hinf dist_nonneg F.maxRatio_nonneg

/-- The attractor of an affine IFS is nonempty and compact. -/
theorem AffineIFS.attractor_nonempty_isCompact (F : AffineIFS) :
    F.attractor.Nonempty ∧ IsCompact F.attractor := by
  have hcomp : IsCompact F.attractor :=
    (F.stageSet_props 0).2.2.of_isClosed_subset
      (isClosed_iInter fun n ↦ (F.stageSet_props n).2.2.isClosed)
      (iInter_subset _ 0)
  have hne : F.attractor.Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      F.stageSet (fun n ↦ F.stageSet_antitone (Nat.le_succ n))
      (fun n ↦ (F.stageSet_props n).2.1)
      (F.stageSet_props 0).2.2 (fun n ↦ (F.stageSet_props n).2.2.isClosed)
  exact ⟨hne, hcomp⟩

/-- **Invariance relation (Section 2.4)**: $\Gamma = T(\Gamma) = \bigcup_{k=1}^K T_k(\Gamma)$. -/
theorem AffineIFS.attractor_invariant (F : AffineIFS) :
    F.hutchinson F.attractor = F.attractor := by
  ext x
  simp only [AffineIFS.hutchinson_def, AffineIFS.attractor_def, mem_iUnion, mem_image, mem_iInter]
  constructor
  · rintro ⟨k, y, hy, rfl⟩ n
    cases n with
    | zero =>
      exact (F.maps k).mapsTo_Icc ((F.stageSet_props 0).1 (hy 0))
    | succ n =>
      rw [AffineIFS.stageSet_succ]
      exact mem_iUnion.mpr ⟨k, mem_image_of_mem _ (hy n)⟩
  · intro hx
    have hnonempty : ∀ n : ℕ, ({k : Fin F.numMaps |
        x ∈ (F.maps k).apply '' F.stageSet n}).Nonempty := by
      intro n
      have hxn := hx (n + 1)
      rw [AffineIFS.stageSet_succ, AffineIFS.hutchinson_def, mem_iUnion] at hxn
      exact hxn
    have hex : ∃ k : Fin F.numMaps, ∀ n : ℕ, x ∈ (F.maps k).apply '' F.stageSet n := by
      by_contra! hall
      choose N hN using hall
      let M := Finset.univ.sup' F.fin_nonempty N
      obtain ⟨k, hk⟩ := hnonempty M
      have hle : N k ≤ M := Finset.le_sup' N (Finset.mem_univ k)
      have hsub : F.stageSet M ⊆ F.stageSet (N k) := F.stageSet_antitone hle
      exact hN k (image_mono hsub hk)
    obtain ⟨k, hk⟩ := hex
    refine ⟨k, ?_⟩
    have hcomp : IsCompact (F.stageSet 0 ∩ ((F.maps k).apply ⁻¹' {x})) :=
      (F.stageSet_props 0).2.2.inter_right
        (isClosed_singleton.preimage (F.maps k).lipschitzWith.continuous)
    have hseq : ∀ n : ℕ, (F.stageSet n ∩ ((F.maps k).apply ⁻¹' {x})).Nonempty := by
      intro n
      obtain ⟨y, hy, hyx⟩ := hk n
      exact ⟨y, hy, hyx⟩
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ F.stageSet n ∩ ((F.maps k).apply ⁻¹' {x}))
      (fun n ↦ inter_subset_inter_left _ (F.stageSet_antitone (Nat.le_succ n)))
      hseq hcomp (fun n ↦ ((F.stageSet_props n).2.2.inter_right
        (isClosed_singleton.preimage (F.maps k).lipschitzWith.continuous)).isClosed)
    refine ⟨y, fun n ↦ ?_, ?_⟩
    · exact (mem_iInter.mp hy n).1
    · exact (mem_iInter.mp hy 0).2

/-- **Uniqueness of the attractor (Section 2.4)**: any nonempty compact subset
$K \subseteq \mathbb{R}$ satisfying $T(K) = K$ coincides with `F.attractor`. -/
theorem AffineIFS.eq_attractor_of_invariant (F : AffineIFS) {K : Set ℝ}
    (hK_ne : K.Nonempty) (hK_cp : IsCompact K) (hK_inv : F.hutchinson K = K) :
    K = F.attractor := by
  obtain ⟨hA_ne, hA_cp⟩ := F.attractor_nonempty_isCompact
  have hfin : hausdorffEDist K F.attractor ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hK_ne hA_ne hK_cp.isBounded hA_cp.isBounded
  have hd_le : hausdorffDist K F.attractor ≤ F.maxRatio * hausdorffDist K F.attractor := by
    calc
      hausdorffDist K F.attractor
        = hausdorffDist (F.hutchinson K) (F.hutchinson F.attractor) := by
          rw [hK_inv, F.attractor_invariant]
      _ ≤ F.maxRatio * hausdorffDist K F.attractor :=
          F.hausdorffDist_hutchinson_le hK_ne hK_cp hA_ne hA_cp
  have hd_zero : hausdorffDist K F.attractor = 0 := by
    nlinarith [F.maxRatio_lt_one, hausdorffDist_nonneg (s := K) (t := F.attractor)]
  exact (hK_cp.isClosed.hausdorffDist_zero_iff_eq hA_cp.isClosed hfin).mp hd_zero

/-- A subset `Γ ⊆ [0, 1]` admits an **IFS representation** if `Γ = F.attractor` for some
`F : AffineIFS`. -/
def IsIFSCantorSet (Γ : Set ℝ) : Prop :=
  ∃ F : AffineIFS, Γ = F.attractor

lemma isIFSCantorSet_def (Γ : Set ℝ) :
    IsIFSCantorSet Γ = ∃ F : AffineIFS, Γ = F.attractor :=
  rfl

end IFSRepresentation

end Papers.arxiv_2506_13103
