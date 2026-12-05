module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Bělík, Jesse Chan, Akil Narayan,
   "Efficient and Robust Carathéodory-Steinitz Pruning of Positive Discrete Measures",
   arXiv:2510.14916 (v3), https://arxiv.org/abs/2510.14916v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2510_14916.CaratheodorySteinitz
public import Papers.arxiv_2510_14916.DiscreteMeasures
public import Papers.arxiv_2510_14916.GivensStreamingPruning
public import Papers.arxiv_2510_14916.StreamingPruning

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Fast-Carathéodory Cluster Pruning and GSCSP v3 Loop-Guard Equivalence

This module formalizes the Fast-Carathéodory-set cluster-partition reduction from Section 2.3 of
`arXiv:2510.14916` (v3, `contents.tex:179-184`, citing Feldman et al.), including single-round
weighted-mean compression, iterated logarithmic-depth compression, explicit $O(M N + t(k, N)\log M)$
work bounds (specializing to $O(M N + N^4 \log M)$ with `cspAlgorithm` and $O(M N + N^3 \log M)$
with `gscspAlgorithm` at $k \approx e N$), and a concrete non-vacuity witness, together with the
v3 `\While{$|S| > N$}` loop-guard equivalence for `gscspAlgorithm` under standard Lean axioms.

## Main declarations

* `clusterFiber`, `clusterWeightMatrix`, `clusterWeightMatrix_transpose_mulVec`,
  `clusterWeightMatrix_transpose_mulVec_ones`: cluster fibers $P_i$, weighted-mean matrix
  $\widetilde{\mathbf{V}}$, and exact moment identity $\widetilde{\mathbf{V}}^T \mathbf{1} =
  \mathbf{V}^T \mathbf{w}$.
* `fastCaratheodoryExpand`, `fastCaratheodoryRound`, `fastCaratheodoryRound_spec`,
  `fastCaratheodoryRound_support_card_le`: single-round cluster pruning and expansion preserving
  moments and nonnegativity while shrinking support size to $\sum_{i \in S_{\mathrm{clus}}} |P_i|$.
* `balancedPartition`, `card_clusterFiber_balancedPartition_le`: balanced mod-`k` partition with
  fiber sizes at most $\lceil M / k \rceil$.
* `fastCaratheodoryCompress`, `fastCaratheodorySteps`, `fastCaratheodoryWork`,
  `fastCaratheodoryCompress_spec`, `fastCaratheodorySteps_le_log`, `fastCaratheodory_work_le`:
  iterated cluster-pruning reduction reaching $|S| \le N$ in $O(\log M)$ rounds with total work
  $O(M N + t(k, N)\log M)$.
* `fastCaratheodory_euler_cluster_bounds`, `fastCaratheodory_csp_euler_work_le`,
  `fastCaratheodory_gscsp_euler_work_le`, `fastCaratheodory_non_vacuity_witness`: $k = \lceil e N
  \rceil$ complexity specializations ($O(N^4 \log M)$ vs. $O(N^3 \log M)$) and explicit $M = 5,
  N = 2, k = 4$ non-vacuity witness.
* `gscspLoopCond_iff_dim_gt`, `gscspV3StateAt`, `gscspV3Run`, `gscspV3Algorithm`,
  `gscspV3StateAt_eq_gscspStateAt`, `gscspV3Algorithm_eq_gscspAlgorithm`,
  `gscspV3Algorithm_spec`: exact equivalence between the pure `|S| > N` loop guard and
  `gscspAlgorithm` under `GSCSPInvariant` and $k \ge 1$.

## Source correspondence

* `contents.tex` (`arXiv:2510.14916`, v3):
  - Section `\label{ssec:alternatives}` (`contents.tex:179-184`): `clusterWeightMatrix`,
    `clusterWeightMatrix_transpose_mulVec_ones`, `fastCaratheodoryRound`,
    `fastCaratheodoryRound_spec`, `fastCaratheodoryRound_support_card_le`,
    `fastCaratheodoryCompress`, `fastCaratheodorySteps_le_log`, `fastCaratheodory_work_le`,
    `fastCaratheodory_csp_euler_work_le`, `fastCaratheodory_gscsp_euler_work_le`.
  - Section `\label{sec:csp-algorithms}`, Algorithm `\label{alg:scsp}` (`contents.tex:209, 292`):
    `gscspLoopCond_iff_dim_gt`, `gscspV3StateAt`, `gscspV3Run`, `gscspV3Algorithm`,
    `gscspV3StateAt_eq_gscspStateAt`, `gscspV3Algorithm_eq_gscspAlgorithm`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2510_14916

/-! ### 1. Cluster-Weighted Matrix and Single-Round Fast-Carathéodory Reduction -/

section ClusterReduction

/-- Cluster fiber $P_i = \{j \in [M] \mid \mathrm{part}(j) = i\}$ induced by a partition map
`part : Fin M → Fin k` (`contents.tex:180`). -/
def clusterFiber {M k : ℕ} (part : Fin M → Fin k) (i : Fin k) : Finset (Fin M) :=
  Finset.univ.filter (fun j ↦ part j = i)

/-- Definitional unfolding of `clusterFiber`. -/
theorem clusterFiber_def {M k : ℕ} (part : Fin M → Fin k) (i : Fin k) :
    clusterFiber part i = Finset.univ.filter (fun j ↦ part j = i) := by
  rfl

@[simp, grind =]
theorem mem_clusterFiber {M k : ℕ} {part : Fin M → Fin k} {i : Fin k} {j : Fin M} :
    j ∈ clusterFiber part i ↔ part j = i := by
  simp [clusterFiber]

/-- Distinct cluster indices yield disjoint fibers. -/
theorem disjoint_clusterFiber {M k : ℕ} (part : Fin M → Fin k) {i₁ i₂ : Fin k} (hne : i₁ ≠ i₂) :
    Disjoint (clusterFiber part i₁) (clusterFiber part i₂) := by
  rw [Finset.disjoint_left]
  intro j h1 h2
  exact hne ((mem_clusterFiber.mp h1).symm.trans (mem_clusterFiber.mp h2))

/-- Pairwise disjointness of the cluster family $\{P_i\}_{i \in [k]}$. -/
theorem pairwiseDisjoint_clusterFiber {M k : ℕ} (part : Fin M → Fin k) :
    ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint (clusterFiber part) :=
  fun _ _ _ _ hne ↦ disjoint_clusterFiber part hne

/-- The cluster fibers partition `[M]`, so their sizes sum to `M`. -/
theorem sum_card_clusterFiber {M k : ℕ} (part : Fin M → Fin k) :
    ∑ i : Fin k, (clusterFiber part i).card = M := by
  have huniv : Finset.univ.biUnion (clusterFiber part) = (Finset.univ : Finset (Fin M)) := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, mem_clusterFiber, true_and, iff_true]
    exact ⟨part j, rfl⟩
  rw [← Finset.card_biUnion (pairwiseDisjoint_clusterFiber part), huniv, Finset.card_fin]

/-- Cluster-weighted matrix $\widetilde{\mathbf{V}} \in \mathbb{R}^{k \times N}$ whose row `i`
equals $\widetilde{\mathbf{v}}_i = \sum_{j \in P_i} w_j \mathbf{v}_j$ (`contents.tex:181-183`). -/
def clusterWeightMatrix {M N k : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (w : Fin M → ℝ) (part : Fin M → Fin k) : Matrix (Fin k) (Fin N) ℝ :=
  Matrix.of fun i n ↦ ∑ j ∈ clusterFiber part i, w j * V j n

/-- Definitional unfolding of `clusterWeightMatrix`. -/
theorem clusterWeightMatrix_def {M N k : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (w : Fin M → ℝ) (part : Fin M → Fin k) :
    clusterWeightMatrix V w part =
      Matrix.of fun i n ↦ ∑ j ∈ clusterFiber part i, w j * V j n := by
  rfl

@[simp, grind =]
theorem clusterWeightMatrix_apply {M N k : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (w : Fin M → ℝ) (part : Fin M → Fin k) (i : Fin k) (n : Fin N) :
    clusterWeightMatrix V w part i n = ∑ j ∈ clusterFiber part i, w j * V j n := by
  rfl

/-- Row `i` of `clusterWeightMatrix V w part` equals $\sum_{j \in P_i} w_j \mathbf{V}_{j\ast}$. -/
theorem clusterWeightMatrix_row {M N k : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (w : Fin M → ℝ) (part : Fin M → Fin k) (i : Fin k) :
    clusterWeightMatrix V w part i = ∑ j ∈ clusterFiber part i, w j • V j := by
  ext n
  simp only [clusterWeightMatrix_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- General weighted-moment pullback identity: for any cluster weights $\mathbf{u} \in
\mathbb{R}^k$, $\widetilde{\mathbf{V}}^T \mathbf{u} = \mathbf{V}^T (j \mapsto u_{\mathrm{part}(j)}
w_j)$. -/
theorem clusterWeightMatrix_transpose_mulVec {M N k : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (w : Fin M → ℝ) (part : Fin M → Fin k) (u : Fin k → ℝ) :
    (clusterWeightMatrix V w part)ᵀ *ᵥ u = Vᵀ *ᵥ (fun j ↦ u (part j) * w j) := by
  ext n
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, clusterWeightMatrix_apply,
    clusterFiber, Finset.sum_filter, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : ∀ i : Fin k, (if part j = i then w j * V j n else 0) * u i =
      if part j = i then V j n * (u i * w j) else 0 := fun i ↦ by split_ifs <;> ring
  simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Moment identity (`contents.tex:181-183`):
$\widetilde{\mathbf{V}}^T \mathbf{1} = \sum_{i=1}^k 1 \cdot \widetilde{\mathbf{v}}_i =
\mathbf{V}^T \mathbf{w}$. -/
@[simp]
theorem clusterWeightMatrix_transpose_mulVec_ones {M N k : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (w : Fin M → ℝ) (part : Fin M → Fin k) :
    (clusterWeightMatrix V w part)ᵀ *ᵥ (fun _ ↦ 1) = Vᵀ *ᵥ w := by
  simpa using clusterWeightMatrix_transpose_mulVec V w part (fun _ ↦ 1)

/-- Expansion of compressed cluster support `S_clus` and cluster weights `u` back to the original
index set $\bigcup_{i \in S_{\mathrm{clus}}} P_i$ with weights $u_{\mathrm{part}(j)} w_j$. -/
def fastCaratheodoryExpand {M k : ℕ} (part : Fin M → Fin k) (w : Fin M → ℝ)
    (S_clus : Finset (Fin k)) (u : Fin k → ℝ) : Finset (Fin M) × (Fin M → ℝ) :=
  (Finset.univ.filter (fun j ↦ part j ∈ S_clus),
    fun j ↦ if part j ∈ S_clus then u (part j) * w j else 0)

/-- Definitional unfolding of `fastCaratheodoryExpand`. -/
theorem fastCaratheodoryExpand_def {M k : ℕ} (part : Fin M → Fin k) (w : Fin M → ℝ)
    (S_clus : Finset (Fin k)) (u : Fin k → ℝ) :
    fastCaratheodoryExpand part w S_clus u =
      (Finset.univ.filter (fun j ↦ part j ∈ S_clus),
        fun j ↦ if part j ∈ S_clus then u (part j) * w j else 0) := by
  rfl

/-- Expanded support equals the disjoint union of surviving cluster fibers. -/
theorem fastCaratheodoryExpand_fst_eq_biUnion {M k : ℕ} (part : Fin M → Fin k) (w : Fin M → ℝ)
    (S_clus : Finset (Fin k)) (u : Fin k → ℝ) :
    (fastCaratheodoryExpand part w S_clus u).1 = S_clus.biUnion (clusterFiber part) := by
  ext j
  simp only [fastCaratheodoryExpand_def, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_biUnion, mem_clusterFiber]
  exact ⟨fun h ↦ ⟨part j, h, rfl⟩, fun ⟨i, hi, hji⟩ ↦ hji ▸ hi⟩

/-- Cardinality of the expanded support equals $\sum_{i \in S_{\mathrm{clus}}} |P_i|$. -/
theorem fastCaratheodoryExpand_fst_card_eq {M k : ℕ} (part : Fin M → Fin k) (w : Fin M → ℝ)
    (S_clus : Finset (Fin k)) (u : Fin k → ℝ) :
    (fastCaratheodoryExpand part w S_clus u).1.card =
      ∑ i ∈ S_clus, (clusterFiber part i).card := by
  rw [fastCaratheodoryExpand_fst_eq_biUnion]
  exact Finset.card_biUnion fun i₁ _ i₂ _ hne ↦ disjoint_clusterFiber part hne

/-- Single-round Fast-Carathéodory cluster pruning (`contents.tex:179-184`): compresses the size
`(k, N)` cluster-weighted problem `(clusterWeightMatrix V w part, 1)` via `prune` and expands the
surviving clusters back to original indices. -/
def fastCaratheodoryRound {M N k : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (prune : Matrix (Fin k) (Fin N) ℝ → (Fin k → ℝ) → Finset (Fin k) × (Fin k → ℝ))
    (w : Fin M → ℝ) (part : Fin M → Fin k) : Finset (Fin M) × (Fin M → ℝ) :=
  let res := prune (clusterWeightMatrix V w part) (fun _ ↦ 1)
  fastCaratheodoryExpand part w res.1 res.2

/-- Definitional unfolding of `fastCaratheodoryRound`. -/
theorem fastCaratheodoryRound_def {M N k : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (prune : Matrix (Fin k) (Fin N) ℝ → (Fin k → ℝ) → Finset (Fin k) × (Fin k → ℝ))
    (w : Fin M → ℝ) (part : Fin M → Fin k) :
    fastCaratheodoryRound V prune w part =
      let res := prune (clusterWeightMatrix V w part) (fun _ ↦ 1)
      fastCaratheodoryExpand part w res.1 res.2 := by
  rfl

/-- Correctness of `fastCaratheodoryRound` (`contents.tex:181-184`): for any nonnegative conic
compression on `(clusterWeightMatrix V w part, 1)`, expanding the surviving clusters preserves
nonnegativity, vanishes off the expanded support, matches all moments `Vᵀ *ᵥ w' = Vᵀ *ᵥ w`, and
has support size $\sum_{i \in S_{\mathrm{clus}}} |P_i|$. -/
theorem fastCaratheodoryRound_spec {M N k : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (prune : Matrix (Fin k) (Fin N) ℝ → (Fin k → ℝ) → Finset (Fin k) × (Fin k → ℝ))
    {w : Fin M → ℝ} (hw : ∀ m, 0 ≤ w m) (part : Fin M → Fin k)
    (hprune : let res := prune (clusterWeightMatrix V w part) (fun _ ↦ 1)
      res.1.card ≤ N ∧ (∀ i ∈ res.1, 0 ≤ res.2 i) ∧ (∀ i ∉ res.1, res.2 i = 0) ∧
        (clusterWeightMatrix V w part)ᵀ *ᵥ res.2 =
          (clusterWeightMatrix V w part)ᵀ *ᵥ (fun _ ↦ 1)) :
    let res := prune (clusterWeightMatrix V w part) (fun _ ↦ 1)
    let out := fastCaratheodoryRound V prune w part
    out.1 = res.1.biUnion (clusterFiber part) ∧
      (∀ m, 0 ≤ out.2 m) ∧ (∀ m ∉ out.1, out.2 m = 0) ∧
      Vᵀ *ᵥ out.2 = Vᵀ *ᵥ w ∧
      out.1.card = ∑ i ∈ res.1, (clusterFiber part i).card := by
  rcases hprune with ⟨_, hu_nn, hu_zero, hu_mom⟩
  set res := prune (clusterWeightMatrix V w part) (fun _ ↦ 1)
  have hweq : (fastCaratheodoryRound V prune w part).2 = fun j ↦ res.2 (part j) * w j := by
    ext j
    simp only [fastCaratheodoryRound_def, fastCaratheodoryExpand_def]
    split_ifs with hj
    · rfl
    · rw [hu_zero (part j) hj, zero_mul]
  refine ⟨fastCaratheodoryExpand_fst_eq_biUnion part w res.1 res.2, fun m ↦ ?_, fun m hm ↦ ?_, ?_,
    fastCaratheodoryExpand_fst_card_eq part w res.1 res.2⟩
  · dsimp only [fastCaratheodoryRound, fastCaratheodoryExpand]
    split_ifs with hm
    · exact mul_nonneg (hu_nn _ hm) (hw m)
    · exact le_rfl
  · simp only [fastCaratheodoryRound_def, fastCaratheodoryExpand_def, Finset.mem_filter,
      Finset.mem_univ, true_and] at hm ⊢
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hm
  · rw [hweq, ← clusterWeightMatrix_transpose_mulVec, hu_mom,
      clusterWeightMatrix_transpose_mulVec_ones]

/-- Strict-positivity refinement of `fastCaratheodoryRound_spec` when both original weights `w` and
compressed cluster weights `res.2` on `res.1` are strictly positive. -/
theorem fastCaratheodoryRound_spec_pos {M N k : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (prune : Matrix (Fin k) (Fin N) ℝ → (Fin k → ℝ) → Finset (Fin k) × (Fin k → ℝ))
    {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) (part : Fin M → Fin k)
    (hprune : let res := prune (clusterWeightMatrix V w part) (fun _ ↦ 1)
      res.1.card ≤ N ∧ (∀ i ∈ res.1, 0 < res.2 i) ∧ (∀ i ∉ res.1, res.2 i = 0) ∧
        (clusterWeightMatrix V w part)ᵀ *ᵥ res.2 =
          (clusterWeightMatrix V w part)ᵀ *ᵥ (fun _ ↦ 1)) :
    let out := fastCaratheodoryRound V prune w part
    (∀ m ∈ out.1, 0 < out.2 m) ∧ (∀ m ∉ out.1, out.2 m = 0) ∧ Vᵀ *ᵥ out.2 = Vᵀ *ᵥ w := by
  rcases hprune with ⟨hc, hu_pos, hu_zero, hu_mom⟩
  have hspec := fastCaratheodoryRound_spec V prune (fun m ↦ (hw m).le) part
    ⟨hc, fun i hi ↦ (hu_pos i hi).le, hu_zero, hu_mom⟩
  refine ⟨fun m hm ↦ ?_, hspec.2.2.1, hspec.2.2.2.1⟩
  simp only [fastCaratheodoryRound_def, fastCaratheodoryExpand_def, Finset.mem_filter,
    Finset.mem_univ, true_and] at hm ⊢
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
  exact mul_pos (hu_pos _ hm) (hw m)

/-- Support-size reduction bounds for `fastCaratheodoryRound` (`contents.tex:183-184`):
- exact sum $\sum_{i \in S_{\mathrm{clus}}} |P_i|$;
- uniform cluster-cap bound $\le N \cdot C$;
- balanced partition bound $\le N \lceil M / k \rceil$;
- strict reduction `< M` whenever $N \lceil M / k \rceil < M$, and in particular whenever
  $M > k \ge 2 N$. -/
theorem fastCaratheodoryRound_support_card_le {M N k : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (prune : Matrix (Fin k) (Fin N) ℝ → (Fin k → ℝ) → Finset (Fin k) × (Fin k → ℝ))
    (w : Fin M → ℝ) (part : Fin M → Fin k)
    (hcard : (prune (clusterWeightMatrix V w part) (fun _ ↦ 1)).1.card ≤ N) :
    let res := prune (clusterWeightMatrix V w part) (fun _ ↦ 1)
    let out := fastCaratheodoryRound V prune w part
    out.1.card = ∑ i ∈ res.1, (clusterFiber part i).card ∧
      (∀ C : ℕ, (∀ i ∈ res.1, (clusterFiber part i).card ≤ C) → out.1.card ≤ N * C) ∧
      (1 ≤ k → (∀ i : Fin k, (clusterFiber part i).card ≤ (M + k - 1) / k) →
        out.1.card ≤ N * ((M + k - 1) / k)) ∧
      (1 ≤ k → 2 * N ≤ k → k < M →
        (∀ i : Fin k, (clusterFiber part i).card ≤ (M + k - 1) / k) → out.1.card < M) ∧
      (N * ((M + k - 1) / k) < M →
        (∀ i : Fin k, (clusterFiber part i).card ≤ (M + k - 1) / k) → out.1.card < M) := by
  set res := prune (clusterWeightMatrix V w part) (fun _ ↦ 1)
  have heq : (fastCaratheodoryRound V prune w part).1.card =
      ∑ i ∈ res.1, (clusterFiber part i).card :=
    fastCaratheodoryExpand_fst_card_eq part w res.1 res.2
  have hcap : ∀ C : ℕ, (∀ i ∈ res.1, (clusterFiber part i).card ≤ C) →
      (fastCaratheodoryRound V prune w part).1.card ≤ N * C := fun C hC ↦ by
    rw [heq]
    calc ∑ i ∈ res.1, (clusterFiber part i).card
        ≤ ∑ _i ∈ res.1, C := Finset.sum_le_sum hC
      _ = res.1.card * C := by simp [Finset.sum_const]
      _ ≤ N * C := Nat.mul_le_mul_right C hcard
  have hbal : ∀ (hk : 1 ≤ k),
      (∀ i : Fin k, (clusterFiber part i).card ≤ (M + k - 1) / k) →
      (fastCaratheodoryRound V prune w part).1.card ≤ N * ((M + k - 1) / k) :=
    fun _ hC ↦ hcap ((M + k - 1) / k) fun i _ ↦ hC i
  refine ⟨heq, hcap, hbal, ?_, fun hlt hC ↦ lt_of_le_of_lt (hcap _ fun i _ ↦ hC i) hlt⟩
  intro hk hkN hMk hC
  have h1 := hbal hk hC
  set q := (M + k - 1) / k
  have hdm : k * q + (M + k - 1) % k = M + k - 1 := by
    simpa [Nat.mul_comm] using Nat.div_add_mod (M + k - 1) k
  have hmod : (M + k - 1) % k < k := Nat.mod_lt (M + k - 1) hk
  have hkq_ge : M ≤ k * q := by omega
  have hkq_le : k * q ≤ M + k - 1 := by omega
  have hq2 : 2 ≤ q := by
    by_contra hq1
    have hq_le : q ≤ 1 := by omega
    have hkq1 : k * q ≤ k := (Nat.mul_le_mul_left k hq_le).trans_eq (mul_one k)
    omega
  have hkq_pred : k * (q - 1) < M := by
    have hmul : k * (q - 1) + k = k * q := by
      calc k * (q - 1) + k = k * ((q - 1) + 1) := by ring
        _ = k * q := by rw [Nat.sub_add_cancel (by omega)]
    omega
  have hNq : N * q ≤ k * (q - 1) := by
    have hq_le : q ≤ 2 * (q - 1) := by omega
    calc N * q ≤ N * (2 * (q - 1)) := Nat.mul_le_mul_left N hq_le
      _ = (2 * N) * (q - 1) := by ring
      _ ≤ k * (q - 1) := Nat.mul_le_mul_right (q - 1) hkN
  omega

/-- Single-round instantiation of `fastCaratheodoryRound` using `cspAlgorithm` as the cluster
pruning subroutine (`contents.tex:179-184`). -/
theorem fastCaratheodoryRound_csp_spec {M N k : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) (part : Fin M → Fin k) :
    let prune := fun A u ↦ cspAlgorithm A sigSelect u
    let res := prune (clusterWeightMatrix V w part) (fun _ ↦ 1)
    let out := fastCaratheodoryRound V prune w part
    res.1.card ≤ N ∧
      (∀ m ∈ out.1, 0 < out.2 m) ∧ (∀ m ∉ out.1, out.2 m = 0) ∧
      Vᵀ *ᵥ out.2 = Vᵀ *ᵥ w ∧
      out.1.card = ∑ i ∈ res.1, (clusterFiber part i).card := by
  have hcsp := cspAlgorithm_spec (clusterWeightMatrix V w part) sigSelect
    (w := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
  have hpos := fastCaratheodoryRound_spec_pos V (fun A u ↦ cspAlgorithm A sigSelect u) hw part
    ⟨hcsp.1, hcsp.2.1, hcsp.2.2.1, hcsp.2.2.2.1⟩
  have hcard := fastCaratheodoryExpand_fst_card_eq part w
    (cspAlgorithm (clusterWeightMatrix V w part) sigSelect (fun _ ↦ 1)).1
    (cspAlgorithm (clusterWeightMatrix V w part) sigSelect (fun _ ↦ 1)).2
  exact ⟨hcsp.1, hpos.1, hpos.2.1, hpos.2.2, hcard⟩

/-- Single-round instantiation of `fastCaratheodoryRound` using `gscspAlgorithm` (`k_stream = 1`) as
the cluster pruning subroutine (`contents.tex:179-184`). -/
theorem fastCaratheodoryRound_gscsp_spec {M N k : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (perm : Equiv.Perm (Fin k)) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) (part : Fin M → Fin k) :
    let prune := fun A u ↦ gscspAlgorithm A sigSelect (le_refl 1) perm u
    let res := prune (clusterWeightMatrix V w part) (fun _ ↦ 1)
    let out := fastCaratheodoryRound V prune w part
    res.1.card ≤ N ∧
      (∀ m ∈ out.1, 0 < out.2 m) ∧ (∀ m ∉ out.1, out.2 m = 0) ∧
      Vᵀ *ᵥ out.2 = Vᵀ *ᵥ w ∧
      out.1.card = ∑ i ∈ res.1, (clusterFiber part i).card := by
  have hg := gscspAlgorithm_spec (clusterWeightMatrix V w part) sigSelect (le_refl 1) perm
    (w := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
  have hpos := fastCaratheodoryRound_spec_pos V
    (fun A u ↦ gscspAlgorithm A sigSelect (le_refl 1) perm u) hw part
    ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1⟩
  have hcard := fastCaratheodoryExpand_fst_card_eq part w
    (gscspAlgorithm (clusterWeightMatrix V w part) sigSelect (le_refl 1) perm (fun _ ↦ 1)).1
    (gscspAlgorithm (clusterWeightMatrix V w part) sigSelect (le_refl 1) perm (fun _ ↦ 1)).2
  exact ⟨hg.1, hpos.1, hpos.2.1, hpos.2.2, hcard⟩

end ClusterReduction

/-! ### 2. Balanced Partition, Iterated Logarithmic-Depth Compression, and Work Bounds -/

section IteratedFastCaratheodory

/-- Balanced round-robin partition of `Fin M` into `k` clusters (`0 < k`), ensuring every cluster
fiber has size at most $\lceil M / k \rceil$. -/
def balancedPartition (M k : ℕ) (hk : 0 < k) (j : Fin M) : Fin k :=
  ⟨j.1 % k, Nat.mod_lt j.1 hk⟩

/-- Definitional unfolding of `balancedPartition`. -/
theorem balancedPartition_def (M k : ℕ) (hk : 0 < k) (j : Fin M) :
    balancedPartition M k hk j = ⟨j.1 % k, Nat.mod_lt j.1 hk⟩ := by
  rfl

@[simp]
theorem balancedPartition_apply (M k : ℕ) (hk : 0 < k) (j : Fin M) :
    (balancedPartition M k hk j).1 = j.1 % k := by
  rfl

/-- Every cluster fiber of `balancedPartition M k hk` has cardinality at most
$\lceil M / k \rceil = (M + k - 1) / k$. -/
theorem card_clusterFiber_balancedPartition_le (M k : ℕ) (hk : 0 < k) (i : Fin k) :
    (clusterFiber (balancedPartition M k hk) i).card ≤ (M + k - 1) / k := by
  set q := (M + k - 1) / k
  have hdm : k * q + (M + k - 1) % k = M + k - 1 := by
    simpa [Nat.mul_comm] using Nat.div_add_mod (M + k - 1) k
  have hmod : (M + k - 1) % k < k := Nat.mod_lt (M + k - 1) hk
  have hMq : M ≤ k * q := by omega
  calc (clusterFiber (balancedPartition M k hk) i).card
      ≤ (Finset.range q).card := by
        refine Finset.card_le_card_of_injOn (fun j ↦ j.1 / k) ?_ ?_
        · intro j hj
          rw [Finset.mem_coe, mem_clusterFiber] at hj
          rw [Finset.mem_coe, Finset.mem_range, Nat.div_lt_iff_lt_mul hk]
          exact lt_of_lt_of_le j.isLt (by rw [Nat.mul_comm]; exact hMq)
        · intro j₁ hj₁ j₂ hj₂ hdiv
          simp only [Finset.mem_coe, mem_clusterFiber, Fin.ext_iff,
            balancedPartition_apply] at hj₁ hj₂
          dsimp only at hdiv
          ext
          calc j₁.1 = k * (j₁.1 / k) + j₁.1 % k := (Nat.div_add_mod j₁.1 k).symm
            _ = k * (j₂.1 / k) + j₂.1 % k := by rw [hdiv, hj₁, hj₂]
            _ = j₂.1 := Nat.div_add_mod j₂.1 k
    _ = q := Finset.card_range q

private lemma ceil_div_le_one_of_le {m k : ℕ} (hk : 0 < k) (hmk : m ≤ k) :
    (m + k - 1) / k ≤ 1 :=
  Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hk).mpr (by omega))

private lemma mul_ceil_div_lt_of_two_mul_le {m N k : ℕ} (hk : 0 < k) (hkN : 2 * N ≤ k)
    (hmk : k < m) : N * ((m + k - 1) / k) < m := by
  set q := (m + k - 1) / k
  have hdm : k * q + (m + k - 1) % k = m + k - 1 := by
    simpa [Nat.mul_comm] using Nat.div_add_mod (m + k - 1) k
  have hmod : (m + k - 1) % k < k := Nat.mod_lt (m + k - 1) hk
  have hkq_ge : m ≤ k * q := by omega
  have hkq_le : k * q ≤ m + k - 1 := by omega
  have hq2 : 2 ≤ q := by
    by_contra hq1
    have hq_le : q ≤ 1 := by omega
    have hkq1 : k * q ≤ k := (Nat.mul_le_mul_left k hq_le).trans_eq (mul_one k)
    omega
  have hkq_pred : k * (q - 1) < m := by
    have hmul : k * (q - 1) + k = k * q := by
      calc k * (q - 1) + k = k * ((q - 1) + 1) := by ring
        _ = k * q := by rw [Nat.sub_add_cancel (by omega)]
    omega
  have hNq : N * q ≤ k * (q - 1) := by
    have hq_le : q ≤ 2 * (q - 1) := by omega
    calc N * q ≤ N * (2 * (q - 1)) := Nat.mul_le_mul_left N hq_le
      _ = (2 * N) * (q - 1) := by ring
      _ ≤ k * (q - 1) := Nat.mul_le_mul_right (q - 1) hkN
  omega

private lemma mul_ceil_div_le_k_of_le_two_k {m N k : ℕ} (hk : 0 < k) (hkN : 2 * N ≤ k)
    (hmk : m ≤ 2 * k) : N * ((m + k - 1) / k) ≤ k := by
  set q := (m + k - 1) / k
  have hq2 : q ≤ 2 := Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hk).mpr (by omega))
  calc N * q ≤ N * 2 := Nat.mul_le_mul_left N hq2
    _ = 2 * N := Nat.mul_comm N 2
    _ ≤ k := hkN

private lemma four_mul_ceil_div_le_three_mul {m N k : ℕ} (_ : 0 < k) (hkN : 2 * N ≤ k)
    (hm : 2 * k < m) : 4 * (N * ((m + k - 1) / k)) ≤ 3 * m := by
  set q := (m + k - 1) / k
  have hdm : k * q + (m + k - 1) % k = m + k - 1 := by
    simpa [Nat.mul_comm] using Nat.div_add_mod (m + k - 1) k
  have hkq_le : k * q ≤ m + k - 1 := by omega
  calc 4 * (N * q) = 2 * ((2 * N) * q) := by ring
    _ ≤ 2 * (k * q) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right q hkN)
    _ ≤ 2 * (m + k - 1) := Nat.mul_le_mul_left 2 hkq_le
    _ ≤ 3 * m := by omega

private lemma k_mul_ceil_div_le_two_N_mul {m N k : ℕ} (hk : 0 < k) (hmk : k < m) :
    k * (N * ((m + k - 1) / k)) ≤ 2 * N * m := by
  set q := (m + k - 1) / k
  have hdm : k * q + (m + k - 1) % k = m + k - 1 := by
    simpa [Nat.mul_comm] using Nat.div_add_mod (m + k - 1) k
  have hkq_le : k * q ≤ m + k - 1 := by omega
  calc k * (N * q) = N * (k * q) := by ring
    _ ≤ N * (m + k - 1) := Nat.mul_le_mul_left N hkq_le
    _ ≤ N * (2 * m) := Nat.mul_le_mul_left N (by omega)
    _ = 2 * N * m := by ring

/-- Validity predicate for a `(k, N)` cluster-pruning subroutine applied to unit weights
`1 : Fin k → ℝ` (`contents.tex:181-183`). -/
def IsValidClusterPrune {N k : ℕ}
    (prune : Matrix (Fin k) (Fin N) ℝ → (Fin k → ℝ) → Finset (Fin k) × (Fin k → ℝ)) : Prop :=
  ∀ (A : Matrix (Fin k) (Fin N) ℝ),
    let res := prune A (fun _ ↦ 1)
    res.1.card ≤ N ∧ (∀ i ∈ res.1, 0 ≤ res.2 i) ∧ (∀ i ∉ res.1, res.2 i = 0) ∧
      Aᵀ *ᵥ res.2 = Aᵀ *ᵥ (fun _ ↦ 1)

/-- Definitional unfolding of `IsValidClusterPrune`. -/
theorem isValidClusterPrune_def {N k : ℕ}
    (prune : Matrix (Fin k) (Fin N) ℝ → (Fin k → ℝ) → Finset (Fin k) × (Fin k → ℝ)) :
    IsValidClusterPrune prune ↔
      ∀ (A : Matrix (Fin k) (Fin N) ℝ),
        let res := prune A (fun _ ↦ 1)
        res.1.card ≤ N ∧ (∀ i ∈ res.1, 0 ≤ res.2 i) ∧ (∀ i ∉ res.1, res.2 i = 0) ∧
          Aᵀ *ᵥ res.2 = Aᵀ *ᵥ (fun _ ↦ 1) := by
  rfl

/-- `cspAlgorithm · sigSelect` is a valid cluster-pruning subroutine. -/
theorem isValidClusterPrune_cspAlgorithm (N k : ℕ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign) :
    IsValidClusterPrune (fun A : Matrix (Fin k) (Fin N) ℝ ↦ cspAlgorithm A sigSelect) := by
  intro A
  have h := cspAlgorithm_spec A sigSelect (w := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
  exact ⟨h.1, fun i hi ↦ (h.2.1 i hi).le, h.2.2.1, h.2.2.2.1⟩

/-- `scspAlgorithm · sigSelect (le_refl 1) perm` is a valid cluster-pruning subroutine. -/
theorem isValidClusterPrune_scspAlgorithm (N k : ℕ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (perm : Equiv.Perm (Fin k)) :
    IsValidClusterPrune
      (fun (A : Matrix (Fin k) (Fin N) ℝ) u ↦ scspAlgorithm A sigSelect (le_refl 1) perm u) := by
  intro A
  have h := scspAlgorithm_spec A sigSelect (le_refl 1) perm
    (w := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
  exact ⟨h.1, fun i hi ↦ (h.2.1 i hi).le, h.2.2.1, h.2.2.2.1⟩

/-- `gscspAlgorithm · sigSelect (le_refl 1) perm` is a valid cluster-pruning subroutine. -/
theorem isValidClusterPrune_gscspAlgorithm (N k : ℕ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (perm : Equiv.Perm (Fin k)) :
    IsValidClusterPrune
      (fun (A : Matrix (Fin k) (Fin N) ℝ) u ↦
        gscspAlgorithm A sigSelect (le_refl 1) perm u) := by
  intro A
  have h := gscspAlgorithm_spec A sigSelect (le_refl 1) perm
    (w := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
  exact ⟨h.1, fun i hi ↦ (h.2.1 i hi).le, h.2.2.1, h.2.2.2.1⟩

private noncomputable def fastCaratheodoryStep {M N k : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (hk : 0 < k)
    (prune : Matrix (Fin k) (Fin N) ℝ → (Fin k → ℝ) → Finset (Fin k) × (Fin k → ℝ))
    (S : Finset (Fin M)) (w : Fin M → ℝ) : Finset (Fin M) × (Fin M → ℝ) := by
  classical
  let emb := S.orderEmbOfFin rfl
  let V_S : Matrix (Fin S.card) (Fin N) ℝ := V.submatrix emb id
  let w_S : Fin S.card → ℝ := w ∘ emb
  let roundRes := fastCaratheodoryRound V_S prune w_S (balancedPartition S.card k hk)
  let kept := roundRes.1.filter (fun i ↦ roundRes.2 i ≠ 0)
  let S' := kept.map emb.toEmbedding
  let w' : Fin M → ℝ := fun j ↦ ∑ i : Fin S.card, if emb i = j then roundRes.2 i else 0
  exact (S', w')

private lemma transpose_mulVec_embedFinset {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (S : Finset (Fin M)) (u : Fin S.card → ℝ) :
    Vᵀ *ᵥ (fun j ↦ ∑ i : Fin S.card, if S.orderEmbOfFin rfl i = j then u i else 0) =
      (V.submatrix (S.orderEmbOfFin rfl) id)ᵀ *ᵥ u := by
  ext n
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hterm : ∀ j : Fin M,
      V j n * (if S.orderEmbOfFin rfl i = j then u i else 0) =
        if S.orderEmbOfFin rfl i = j then V j n * u i else 0 := fun j ↦ by
    split_ifs <;> simp
  simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma fastCaratheodoryStep_spec {M N k : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (hk : 0 < k) (hkN : 2 * N ≤ k)
    (prune : Matrix (Fin k) (Fin N) ℝ → (Fin k → ℝ) → Finset (Fin k) × (Fin k → ℝ))
    (hprune : IsValidClusterPrune prune) {S : Finset (Fin M)} {w : Fin M → ℝ}
    (hw_nn : ∀ j ∈ S, 0 ≤ w j) (hw_zero : ∀ j ∉ S, w j = 0) (hNS : N < S.card) :
    let next := fastCaratheodoryStep V hk prune S w
    next.1 ⊆ S ∧ next.1.card ≤ N * ((S.card + k - 1) / k) ∧ next.1.card < S.card ∧
      (∀ j ∈ next.1, 0 < next.2 j) ∧ (∀ j ∉ next.1, next.2 j = 0) ∧
      Vᵀ *ᵥ next.2 = Vᵀ *ᵥ w := by
  classical
  set emb := S.orderEmbOfFin rfl
  set V_S : Matrix (Fin S.card) (Fin N) ℝ := V.submatrix emb id
  set w_S : Fin S.card → ℝ := w ∘ emb
  set part := balancedPartition S.card k hk
  set roundRes := fastCaratheodoryRound V_S prune w_S part
  have hw_S : ∀ i : Fin S.card, 0 ≤ w_S i := fun i ↦ hw_nn _ (S.orderEmbOfFin_mem rfl i)
  have hp := hprune (clusterWeightMatrix V_S w_S part)
  have hr_spec := fastCaratheodoryRound_spec V_S prune hw_S part hp
  have hr_card := fastCaratheodoryRound_support_card_le V_S prune w_S part hp.1
  have hle_bal : roundRes.1.card ≤ N * ((S.card + k - 1) / k) :=
    hr_card.2.2.1 hk (card_clusterFiber_balancedPartition_le S.card k hk)
  have hlt_S : N * ((S.card + k - 1) / k) < S.card := by
    by_cases hSk : S.card ≤ k
    · have hceil : (S.card + k - 1) / k ≤ 1 := ceil_div_le_one_of_le hk hSk
      exact (Nat.mul_le_mul_left N hceil).trans_lt (by simpa using hNS)
    · exact mul_ceil_div_lt_of_two_mul_le hk hkN (not_le.mp hSk)
  set kept := roundRes.1.filter (fun i ↦ roundRes.2 i ≠ 0)
  have hkept_le : kept.card ≤ N * ((S.card + k - 1) / k) :=
    (Finset.card_filter_le _ _).trans hle_bal
  have hw_eq : (fun j ↦ ∑ i : Fin S.card, if emb i = j then w_S i else 0) = w := by
    ext j
    by_cases hj : j ∈ S
    · have hj_r : j ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hj
      rcases hj_r with ⟨i, rfl⟩
      simp [w_S, emb.injective.eq_iff]
    · rw [hw_zero j hj]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [ite_eq_right_iff]
      intro h
      exact False.elim (hj (h ▸ S.orderEmbOfFin_mem rfl i))
  have hVmom : Vᵀ *ᵥ (fun j ↦ ∑ i : Fin S.card, if emb i = j then roundRes.2 i else 0) =
      Vᵀ *ᵥ w := by
    rw [transpose_mulVec_embedFinset, hr_spec.2.2.2.1, ← transpose_mulVec_embedFinset, hw_eq]
  refine ⟨fun j hj ↦ ?_, ?_, ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, hVmom⟩
  · simp only [fastCaratheodoryStep, Finset.mem_map, RelEmbedding.coe_toEmbedding] at hj
    rcases hj with ⟨i, _, rfl⟩
    exact S.orderEmbOfFin_mem rfl i
  · simpa [fastCaratheodoryStep, kept, emb] using hkept_le
  · calc (fastCaratheodoryStep V hk prune S w).1.card
        ≤ N * ((S.card + k - 1) / k) := by simpa [fastCaratheodoryStep, kept, emb] using hkept_le
      _ < S.card := hlt_S
  · simp only [fastCaratheodoryStep, Finset.mem_map, RelEmbedding.coe_toEmbedding] at hj ⊢
    rcases hj with ⟨i, hi, rfl⟩
    have hi_ne : roundRes.2 i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hi_nn : 0 ≤ roundRes.2 i := hr_spec.2.1 i
    rw [Finset.sum_eq_single i (fun i' _ hne ↦
        ite_eq_right_iff.mpr fun h ↦ absurd ((S.orderEmbOfFin rfl).injective h) hne)
        (fun h ↦ absurd (Finset.mem_univ i) h),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact lt_of_le_of_ne hi_nn hi_ne.symm
  · dsimp only [fastCaratheodoryStep]
    by_cases hjS : j ∈ S
    · have hj_r : j ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hjS
      rcases hj_r with ⟨i, rfl⟩
      have hi_not : i ∉ kept := fun hi ↦
        hj (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
      rw [Finset.sum_eq_single i (fun i' _ hne ↦
          ite_eq_right_iff.mpr fun h ↦ absurd ((S.orderEmbOfFin rfl).injective h) hne)
          (fun h ↦ absurd (Finset.mem_univ i) h),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      by_cases hi_r : i ∈ roundRes.1
      · by_contra hne
        exact hi_not (Finset.mem_filter.mpr ⟨hi_r, hne⟩)
      · exact hr_spec.2.2.1 i hi_r
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [ite_eq_right_iff]
      intro h
      exact False.elim (hjS (h ▸ S.orderEmbOfFin_mem rfl i))

private noncomputable def fastCaratheodoryLoop {M N k : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (hk : 0 < k)
    (prune : Matrix (Fin k) (Fin N) ℝ → (Fin k → ℝ) → Finset (Fin k) × (Fin k → ℝ))
    (tCost : ℕ) (S : Finset (Fin M)) (w : Fin M → ℝ) :
    (Finset (Fin M) × (Fin M → ℝ)) × (ℕ × ℕ) :=
  if _ : N < S.card then
    let next := fastCaratheodoryStep V hk prune S w
    if _ : next.1.card < S.card then
      let recRes := fastCaratheodoryLoop V hk prune tCost next.1 next.2
      (recRes.1, (recRes.2.1 + 1, recRes.2.2 + (S.card * N + tCost)))
    else ((S, w), (0, 0))
  else ((S, w), (0, 0))
termination_by S.card

/-- Iterated Fast-Carathéodory-set cluster pruning (`contents.tex:179-184`), repeatedly
partitioning the active support into `k` balanced clusters, compressing via `prune`, and
expanding surviving clusters until $|S| \le N$. -/
noncomputable def fastCaratheodoryCompress {M N k : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (hk : 0 < k)
    (prune : Matrix (Fin k) (Fin N) ℝ → (Fin k → ℝ) → Finset (Fin k) × (Fin k → ℝ))
    (w : Fin M → ℝ) : Finset (Fin M) × (Fin M → ℝ) :=
  (fastCaratheodoryLoop V hk prune 0 Finset.univ w).1

/-- Number of cluster-pruning iterations executed by `fastCaratheodoryCompress`. -/
noncomputable def fastCaratheodorySteps {M N k : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (hk : 0 < k)
    (prune : Matrix (Fin k) (Fin N) ℝ → (Fin k → ℝ) → Finset (Fin k) × (Fin k → ℝ))
    (w : Fin M → ℝ) : ℕ :=
  (fastCaratheodoryLoop V hk prune 0 Finset.univ w).2.1

/-- Explicit cumulative work counter for `fastCaratheodoryCompress` (`contents.tex:183-184`),
charging $|S| \cdot N$ per round for forming weighted cluster means plus `tCost` for each
$(k, N)$ pruning call. -/
noncomputable def fastCaratheodoryWork {M N k : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (hk : 0 < k)
    (prune : Matrix (Fin k) (Fin N) ℝ → (Fin k → ℝ) → Finset (Fin k) × (Fin k → ℝ))
    (tCost : ℕ) (w : Fin M → ℝ) : ℕ :=
  (fastCaratheodoryLoop V hk prune tCost Finset.univ w).2.2

private lemma fastCaratheodoryLoop_indep {M N k : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (hk : 0 < k)
    (prune : Matrix (Fin k) (Fin N) ℝ → (Fin k → ℝ) → Finset (Fin k) × (Fin k → ℝ))
    (t₁ t₂ : ℕ) (S : Finset (Fin M)) (w : Fin M → ℝ) :
    (fastCaratheodoryLoop V hk prune t₁ S w).1 = (fastCaratheodoryLoop V hk prune t₂ S w).1 ∧
      (fastCaratheodoryLoop V hk prune t₁ S w).2.1 =
        (fastCaratheodoryLoop V hk prune t₂ S w).2.1 := by
  induction hm : S.card using Nat.strong_induction_on generalizing S w with
  | _ m ih =>
    rw [fastCaratheodoryLoop.eq_def, fastCaratheodoryLoop.eq_def]
    by_cases hN : N < S.card
    · by_cases hdec : (fastCaratheodoryStep V hk prune S w).1.card < S.card
      · simp only [hN, ↓reduceDIte, hdec]
        have hih := ih _ (hm ▸ hdec) (fastCaratheodoryStep V hk prune S w).1
          (fastCaratheodoryStep V hk prune S w).2 rfl
        exact ⟨hih.1, congrArg (· + 1) hih.2⟩
      · simp [hN, hdec]
    · simp [hN]

private lemma fastCaratheodoryLoop_spec_aux {M N k : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (hk : 0 < k) (hkN : 2 * N ≤ k)
    (prune : Matrix (Fin k) (Fin N) ℝ → (Fin k → ℝ) → Finset (Fin k) × (Fin k → ℝ))
    (hprune : IsValidClusterPrune prune) (tCost : ℕ) :
    ∀ (S : Finset (Fin M)) (w : Fin M → ℝ),
      (∀ j ∈ S, 0 ≤ w j) → (∀ j ∉ S, w j = 0) →
      let out := fastCaratheodoryLoop V hk prune tCost S w
      out.1.1 ⊆ S ∧ out.1.1.card ≤ N ∧
        (∀ j, 0 ≤ out.1.2 j) ∧ (∀ j ∉ out.1.1, out.1.2 j = 0) ∧
        Vᵀ *ᵥ out.1.2 = Vᵀ *ᵥ w ∧
        (S.card ≤ k → out.2.1 ≤ 1 ∧ out.2.2 ≤ S.card * N + tCost * out.2.1) ∧
        (S.card ≤ 2 * k → out.2.1 ≤ 2) ∧
        out.2.2 ≤ 4 * S.card * N + tCost * out.2.1 ∧
        (1 ≤ S.card → (4 / 3 : ℝ) ^ (out.2.1 - 2) ≤ (S.card : ℝ)) ∧
        (1 ≤ N → 2 * N < k → 1 ≤ S.card →
          ((k : ℝ) / (2 * N)) ^ (out.2.1 - 1) ≤ (S.card : ℝ)) := by
  intro S
  induction hm : S.card using Nat.strong_induction_on generalizing S with
  | _ m ih =>
    intro w hw_nn hw_zero
    rw [fastCaratheodoryLoop.eq_def]
    split_ifs with hN
    · have hstep := fastCaratheodoryStep_spec V hk hkN prune hprune hw_nn hw_zero hN
      set next := fastCaratheodoryStep V hk prune S w
      have hdec : next.1.card < S.card := hstep.2.2.1
      rw [dite_eq_left_iff.mpr fun h ↦ absurd hdec h]
      obtain ⟨hsub2, hcard2, hnn2, hzero2, hmom2, hlek2, hle2k2, hwork2, hpow43_2, hpowk2⟩ :=
        ih next.1.card (hm ▸ hdec) next.1 rfl next.2
          (fun j hj ↦ (hstep.2.2.2.1 j hj).le) hstep.2.2.2.2.1
      set recRes := fastCaratheodoryLoop V hk prune tCost next.1 next.2
      have hlek : S.card ≤ k → recRes.2.1 + 1 ≤ 1 ∧
          recRes.2.2 + (S.card * N + tCost) ≤ S.card * N + tCost * (recRes.2.1 + 1) := by
        intro hSk
        have hceil : (S.card + k - 1) / k ≤ 1 := ceil_div_le_one_of_le hk hSk
        have hnext_le_N : next.1.card ≤ N :=
          hstep.2.1.trans (by simpa using Nat.mul_le_mul_left N hceil)
        have hrec0 : recRes.2.1 = 0 ∧ recRes.2.2 = 0 := by
          dsimp [recRes]
          rw [fastCaratheodoryLoop.eq_def]
          simp [not_lt.mpr hnext_le_N]
        rw [hrec0.1, hrec0.2]
        exact ⟨le_rfl, by simp⟩
      have hle2k : S.card ≤ 2 * k → recRes.2.1 + 1 ≤ 2 := by
        intro hS2k
        have hnext_le_k : next.1.card ≤ k :=
          hstep.2.1.trans (mul_ceil_div_le_k_of_le_two_k hk hkN hS2k)
        exact Nat.succ_le_succ (hlek2 hnext_le_k).1
      have hwork : recRes.2.2 + (S.card * N + tCost) ≤
          4 * S.card * N + tCost * (recRes.2.1 + 1) := by
        by_cases h2k : S.card ≤ 2 * k
        · have hnext_le_k : next.1.card ≤ k :=
            hstep.2.1.trans (mul_ceil_div_le_k_of_le_two_k hk hkN h2k)
          have hrec_le := (hlek2 hnext_le_k).2
          have hmul : next.1.card * N ≤ S.card * N := Nat.mul_le_mul_right N hdec.le
          have h24 : S.card * N + S.card * N ≤ 4 * S.card * N := by
            calc S.card * N + S.card * N = 2 * (S.card * N) := by ring
              _ ≤ 4 * (S.card * N) := Nat.mul_le_mul_right _ (by decide)
              _ = 4 * S.card * N := by ring
          calc recRes.2.2 + (S.card * N + tCost)
              ≤ (next.1.card * N + tCost * recRes.2.1) + (S.card * N + tCost) :=
                Nat.add_le_add_right hrec_le _
            _ ≤ (S.card * N + tCost * recRes.2.1) + (S.card * N + tCost) :=
                Nat.add_le_add_right (Nat.add_le_add_right hmul _) _
            _ = (S.card * N + S.card * N) + tCost * (recRes.2.1 + 1) := by ring
            _ ≤ 4 * S.card * N + tCost * (recRes.2.1 + 1) :=
                Nat.add_le_add_right h24 _
        · have hnext_43 : 4 * next.1.card ≤ 3 * S.card :=
            (Nat.mul_le_mul_left 4 hstep.2.1).trans
              (four_mul_ceil_div_le_three_mul hk hkN (not_le.mp h2k))
          have hnext_mul : 4 * next.1.card * N ≤ 3 * S.card * N := by
            simpa [Nat.mul_assoc] using Nat.mul_le_mul_right N hnext_43
          calc recRes.2.2 + (S.card * N + tCost)
              ≤ (4 * next.1.card * N + tCost * recRes.2.1) + (S.card * N + tCost) :=
                Nat.add_le_add_right hwork2 _
            _ ≤ (3 * S.card * N + tCost * recRes.2.1) + (S.card * N + tCost) :=
                Nat.add_le_add_right (Nat.add_le_add_right hnext_mul _) _
            _ = 4 * S.card * N + tCost * (recRes.2.1 + 1) := by ring
      have hpow43 : 1 ≤ S.card → (4 / 3 : ℝ) ^ (recRes.2.1 + 1 - 2) ≤ (S.card : ℝ) := by
        intro hS1
        by_cases h2k : S.card ≤ 2 * k
        · have hst2 := hle2k h2k
          have hzero_exp : recRes.2.1 + 1 - 2 = 0 := by omega
          rw [hzero_exp, pow_zero]
          exact_mod_cast hS1
        · cases hc : recRes.2.1 with
          | zero =>
            simp only [zero_add, Nat.reduceSub, pow_zero]
            exact_mod_cast hS1
          | succ r =>
            rcases r with _ | r'
            · simp only [Nat.reduceAdd, Nat.sub_self, pow_zero]
              exact_mod_cast hS1
            · have hnext_pos : 1 ≤ next.1.card := by
                by_contra h0
                have h0' : next.1.card = 0 := by omega
                have hrec0 : recRes.2.1 = 0 := by
                  dsimp [recRes]
                  rw [fastCaratheodoryLoop.eq_def]
                  simp [h0']
                omega
              have hexp : r' + 2 + 1 - 2 = (r' + 2 - 2) + 1 := by omega
              rw [hexp, pow_succ]
              have hih_pow := hpow43_2 hnext_pos
              rw [hc] at hih_pow
              have h43 : 4 * next.1.card ≤ 3 * S.card :=
                (Nat.mul_le_mul_left 4 hstep.2.1).trans
                  (four_mul_ceil_div_le_three_mul hk hkN (not_le.mp h2k))
              have h43r : (next.1.card : ℝ) * (4 / 3 : ℝ) ≤ (S.card : ℝ) := by
                have hcast : (4 : ℝ) * (next.1.card : ℝ) ≤ 3 * (S.card : ℝ) := by exact_mod_cast h43
                linarith
              exact (mul_le_mul_of_nonneg_right hih_pow (by positivity)).trans h43r
      have hpowk : 1 ≤ N → 2 * N < k → 1 ≤ S.card →
          ((k : ℝ) / (2 * N)) ^ (recRes.2.1 + 1 - 1) ≤ (S.card : ℝ) := by
        intro hN1 hk2N hS1
        by_cases hSk : S.card ≤ k
        · have hst1 := (hlek hSk).1
          have hzero_exp : recRes.2.1 + 1 - 1 = 0 := by omega
          rw [hzero_exp, pow_zero]
          exact_mod_cast hS1
        · cases hc : recRes.2.1 with
          | zero =>
            simp only [zero_add, Nat.sub_self, pow_zero]
            exact_mod_cast hS1
          | succ r =>
            have hnext_pos : 1 ≤ next.1.card := by
              by_contra h0
              have h0' : next.1.card = 0 := by omega
              have hrec0 : recRes.2.1 = 0 := by
                dsimp [recRes]
                rw [fastCaratheodoryLoop.eq_def]
                simp [h0']
              omega
            have hexp : r + 1 + 1 - 1 = (r + 1 - 1) + 1 := by omega
            rw [hexp, pow_succ]
            have hih_pow := hpowk2 hN1 hk2N hnext_pos
            rw [hc] at hih_pow
            have hk_le : k * next.1.card ≤ 2 * N * S.card :=
              (Nat.mul_le_mul_left k hstep.2.1).trans
                (k_mul_ceil_div_le_two_N_mul hk (not_le.mp hSk))
            have hN_pos : (0 : ℝ) < (2 * N : ℝ) := by exact_mod_cast (by omega : 0 < 2 * N)
            have hk_pos : (0 : ℝ) ≤ (k : ℝ) / (2 * N : ℝ) := by positivity
            have hkr : (next.1.card : ℝ) * ((k : ℝ) / (2 * N : ℝ)) ≤ (S.card : ℝ) := by
              have hcast : (k : ℝ) * (next.1.card : ℝ) ≤ (2 * N : ℝ) * (S.card : ℝ) := by
                exact_mod_cast hk_le
              rw [mul_div_assoc', div_le_iff₀ hN_pos]
              linarith
            exact (mul_le_mul_of_nonneg_right hih_pow hk_pos).trans hkr
      dsimp only
      rw [← hm]
      refine ⟨hsub2.trans hstep.1, hcard2, hnn2, hzero2, hmom2.trans hstep.2.2.2.2.2,
        hlek, hle2k, hwork, hpow43, hpowk⟩
    · refine ⟨Finset.Subset.rfl, not_lt.mp hN, fun j ↦ ?_, hw_zero, rfl,
        fun _ ↦ ⟨Nat.zero_le _, Nat.zero_le _⟩, fun _ ↦ Nat.zero_le _, Nat.zero_le _,
        fun hS1 ↦ ?_, fun _ _ hS1 ↦ ?_⟩
      · dsimp only
        by_cases hj : j ∈ S
        · exact hw_nn j hj
        · rw [hw_zero j hj]
      · simp only [Nat.zero_sub, pow_zero]
        exact_mod_cast hS1
      · simp only [Nat.zero_sub, pow_zero]
        exact_mod_cast hS1

/-- Correctness of `fastCaratheodoryCompress` (`contents.tex:179-184`): for $k \ge 2 N$ ($k \ge 1$),
nonnegative weights $\mathbf{w} \ge \mathbf{0}$, and any valid cluster compression `prune`, the
iterated Fast-Carathéodory procedure outputs $(S, \mathbf{w}_{\mathrm{out}})$ with
$\lvert S \rvert \le N$, nonnegativity, zeros off $S$, and $\mathbf{V}^T \mathbf{w}_{\mathrm{out}} =
\mathbf{V}^T \mathbf{w}$ (and strict positivity on $S$ when $\mathbf{w} > \mathbf{0}$). -/
theorem fastCaratheodoryCompress_spec {M N k : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (hk : 0 < k) (hkN : 2 * N ≤ k)
    (prune : Matrix (Fin k) (Fin N) ℝ → (Fin k → ℝ) → Finset (Fin k) × (Fin k → ℝ))
    (hprune : IsValidClusterPrune prune) {w : Fin M → ℝ} (hw : ∀ m, 0 ≤ w m) :
    let res := fastCaratheodoryCompress V hk prune w
    res.1.card ≤ N ∧ (∀ m, 0 ≤ res.2 m) ∧ (∀ m ∉ res.1, res.2 m = 0) ∧
      Vᵀ *ᵥ res.2 = Vᵀ *ᵥ w := by
  have h := fastCaratheodoryLoop_spec_aux V hk hkN prune hprune 0 Finset.univ w
    (fun m _ ↦ hw m) (fun m hm ↦ False.elim (hm (Finset.mem_univ m)))
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- Strict-positivity version of `fastCaratheodoryCompress_spec` when $\mathbf{w} > \mathbf{0}$. -/
theorem fastCaratheodoryCompress_spec_pos {M N k : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (hk : 0 < k) (hkN : 2 * N ≤ k)
    (prune : Matrix (Fin k) (Fin N) ℝ → (Fin k → ℝ) → Finset (Fin k) × (Fin k → ℝ))
    (hprune : IsValidClusterPrune prune) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) :
    let res := fastCaratheodoryCompress V hk prune w
    res.1.card ≤ N ∧ (∀ m ∈ res.1, 0 < res.2 m) ∧ (∀ m ∉ res.1, res.2 m = 0) ∧
      Vᵀ *ᵥ res.2 = Vᵀ *ᵥ w := by
  have h := fastCaratheodoryCompress_spec V hk hkN prune hprune (fun m ↦ (hw m).le)
  refine ⟨h.1, fun m hm ↦ ?_, h.2.2.1, h.2.2.2⟩
  by_cases hN : N < M
  · rw [fastCaratheodoryCompress, fastCaratheodoryLoop.eq_def] at hm ⊢
    have hM_card : (Finset.univ : Finset (Fin M)).card = M := Finset.card_fin M
    have hstep := fastCaratheodoryStep_spec V hk hkN prune hprune
      (fun j _ ↦ (hw j).le) (fun j hj ↦ False.elim (hj (Finset.mem_univ j)))
      (by simpa [Finset.card_fin] using hN)
    have hdec' : (fastCaratheodoryStep V hk prune Finset.univ w).1.card < M := by
      simpa only [hM_card] using hstep.2.2.1
    simp only [hM_card, hN, ↓reduceDIte] at hm ⊢
    rw [dite_eq_left_iff.mpr fun h ↦ absurd hdec' h] at hm ⊢
    dsimp only at hm ⊢
    clear h
    have aux : ∀ (S : Finset (Fin M)) (w' : Fin M → ℝ),
        (∀ j ∈ S, 0 < w' j) → (∀ j ∉ S, w' j = 0) →
        ∀ m ∈ (fastCaratheodoryLoop V hk prune 0 S w').1.1,
          0 < (fastCaratheodoryLoop V hk prune 0 S w').1.2 m := by
      intro S
      induction hm_s : S.card using Nat.strong_induction_on generalizing S with
      | _ s ih =>
        intro w' hw' hw'0 m' hm'
        rw [fastCaratheodoryLoop.eq_def] at hm' ⊢
        by_cases hNs : N < S.card
        · have hs' := fastCaratheodoryStep_spec V hk hkN prune hprune
            (fun j hj ↦ (hw' j hj).le) hw'0 hNs
          have hdecs := hs'.2.2.1
          simp only [hNs, ↓reduceDIte] at hm' ⊢
          rw [dite_eq_left_iff.mpr (fun h ↦ absurd hdecs h)] at hm' ⊢
          dsimp only at hm' ⊢
          exact ih _ (hm_s ▸ hdecs) _ rfl _ hs'.2.2.2.1 hs'.2.2.2.2.1 m' hm'
        · simp only [hNs, ↓reduceDIte] at hm' ⊢
          exact hw' m' hm'
    exact aux _ _ hstep.2.2.2.1 hstep.2.2.2.2.1 m hm
  · rw [fastCaratheodoryCompress, fastCaratheodoryLoop.eq_def] at hm ⊢
    simp only [Finset.card_fin, hN, ↓reduceDIte]
    exact hw m

/-- When `M ≤ 2 * k`, `fastCaratheodorySteps` is at most `2` (and at most `1` when `M ≤ k`). -/
theorem fastCaratheodorySteps_le_two_of_le_two_mul {M N k : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (hk : 0 < k) (hkN : 2 * N ≤ k)
    (prune : Matrix (Fin k) (Fin N) ℝ → (Fin k → ℝ) → Finset (Fin k) × (Fin k → ℝ))
    (hprune : IsValidClusterPrune prune) {w : Fin M → ℝ} (hw : ∀ m, 0 ≤ w m)
    (hM : M ≤ 2 * k) :
    fastCaratheodorySteps V hk prune w ≤ 2 := by
  have h := fastCaratheodoryLoop_spec_aux V hk hkN prune hprune 0 Finset.univ w
    (fun m _ ↦ hw m) (fun m hm ↦ False.elim (hm (Finset.mem_univ m)))
  exact h.2.2.2.2.2.2.1 (by simpa using hM)

/-- Logarithmic iteration bound (`contents.tex:183-184`): for $1 \le M$ and $k \ge 2 N$ ($k \ge 1$),
`fastCaratheodoryCompress` terminates in at most $\log M / \log(4/3) + 2$ cluster-pruning
rounds. -/
theorem fastCaratheodorySteps_le_log {M N k : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (hM : 1 ≤ M) (hk : 0 < k) (hkN : 2 * N ≤ k)
    (prune : Matrix (Fin k) (Fin N) ℝ → (Fin k → ℝ) → Finset (Fin k) × (Fin k → ℝ))
    (hprune : IsValidClusterPrune prune) {w : Fin M → ℝ} (hw : ∀ m, 0 ≤ w m) :
    (fastCaratheodorySteps V hk prune w : ℝ) ≤ Real.log M / Real.log (4 / 3) + 2 := by
  have h := fastCaratheodoryLoop_spec_aux V hk hkN prune hprune 0 Finset.univ w
    (fun m _ ↦ hw m) (fun m hm ↦ False.elim (hm (Finset.mem_univ m)))
  have hpow : (4 / 3 : ℝ) ^ (fastCaratheodorySteps V hk prune w - 2) ≤ (M : ℝ) := by
    simpa [fastCaratheodorySteps, Finset.card_fin] using h.2.2.2.2.2.2.2.2.1 (by simpa using hM)
  have hlog_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hpow_pos : 0 < (4 / 3 : ℝ) ^ (fastCaratheodorySteps V hk prune w - 2) := by positivity
  have hlog_le : ((fastCaratheodorySteps V hk prune w - 2 : ℕ) : ℝ) * Real.log (4 / 3 : ℝ) ≤
      Real.log (M : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log hpow_pos hpow
  have hdiv : ((fastCaratheodorySteps V hk prune w - 2 : ℕ) : ℝ) ≤
      Real.log (M : ℝ) / Real.log (4 / 3 : ℝ) :=
    (le_div_iff₀ hlog_pos).mpr hlog_le
  have hcast : (fastCaratheodorySteps V hk prune w : ℝ) ≤
      ((fastCaratheodorySteps V hk prune w - 2 : ℕ) : ℝ) + 2 := by
    by_cases h2 : 2 ≤ fastCaratheodorySteps V hk prune w
    · have hsub : ((fastCaratheodorySteps V hk prune w - 2 : ℕ) : ℝ) =
          (fastCaratheodorySteps V hk prune w : ℝ) - 2 := by
        rw [Nat.cast_sub h2]; norm_num
      linarith
    · have hlt : fastCaratheodorySteps V hk prune w < 2 := not_le.mp h2
      have hcast_lt : (fastCaratheodorySteps V hk prune w : ℝ) ≤ 2 := by
        exact_mod_cast hlt.le
      linarith [Nat.cast_nonneg (α := ℝ) (fastCaratheodorySteps V hk prune w - 2)]
  linarith

/-- Sharp logarithmic iteration bound $\log_{k / (2N)}(M) + 1 = \log(M) / \log(k / (2N)) + 1$
when $1 \le N$ and $k > 2 N$ (`contents.tex:183-184`). -/
theorem fastCaratheodorySteps_le_log_div {M N k : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hk2N : 2 * N < k)
    (prune : Matrix (Fin k) (Fin N) ℝ → (Fin k → ℝ) → Finset (Fin k) × (Fin k → ℝ))
    (hprune : IsValidClusterPrune prune) {w : Fin M → ℝ} (hw : ∀ m, 0 ≤ w m) :
    (fastCaratheodorySteps V (by omega : 0 < k) prune w : ℝ) ≤
      Real.log M / Real.log ((k : ℝ) / (2 * N)) + 1 := by
  have hk : 0 < k := by omega
  have hkN : 2 * N ≤ k := hk2N.le
  have h := fastCaratheodoryLoop_spec_aux V hk hkN prune hprune 0 Finset.univ w
    (fun m _ ↦ hw m) (fun m hm ↦ False.elim (hm (Finset.mem_univ m)))
  have hpow : ((k : ℝ) / (2 * N)) ^ (fastCaratheodorySteps V hk prune w - 1) ≤ (M : ℝ) := by
    simpa [fastCaratheodorySteps, Finset.card_fin] using
      h.2.2.2.2.2.2.2.2.2 hN hk2N (by simpa using hM)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by exact_mod_cast (by omega : 0 < 2 * N)
  have hratio_gt : 1 < (k : ℝ) / (2 * N) := by
    rw [one_lt_div h2N_pos]
    exact_mod_cast hk2N
  have hlog_pos : 0 < Real.log ((k : ℝ) / (2 * N)) := Real.log_pos hratio_gt
  have hpow_pos : 0 < ((k : ℝ) / (2 * N)) ^ (fastCaratheodorySteps V hk prune w - 1) := by
    positivity
  have hlog_le : ((fastCaratheodorySteps V hk prune w - 1 : ℕ) : ℝ) *
      Real.log ((k : ℝ) / (2 * N)) ≤ Real.log (M : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log hpow_pos hpow
  have hdiv : ((fastCaratheodorySteps V hk prune w - 1 : ℕ) : ℝ) ≤
      Real.log (M : ℝ) / Real.log ((k : ℝ) / (2 * N)) :=
    (le_div_iff₀ hlog_pos).mpr hlog_le
  have hcast : (fastCaratheodorySteps V hk prune w : ℝ) ≤
      ((fastCaratheodorySteps V hk prune w - 1 : ℕ) : ℝ) + 1 := by
    by_cases h1 : 1 ≤ fastCaratheodorySteps V hk prune w
    · have hsub : ((fastCaratheodorySteps V hk prune w - 1 : ℕ) : ℝ) =
          (fastCaratheodorySteps V hk prune w : ℝ) - 1 := by
        rw [Nat.cast_sub h1]; norm_num
      linarith
    · have h0 : fastCaratheodorySteps V hk prune w = 0 := by omega
      simp [h0]
  linarith

/-- Exact natural-number runtime recurrence bound `work ≤ 4 * M * N + tCost * steps`
(`contents.tex:183-184`). -/
theorem fastCaratheodoryWork_le {M N k : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (hk : 0 < k) (hkN : 2 * N ≤ k)
    (prune : Matrix (Fin k) (Fin N) ℝ → (Fin k → ℝ) → Finset (Fin k) × (Fin k → ℝ))
    (hprune : IsValidClusterPrune prune) (tCost : ℕ) {w : Fin M → ℝ} (hw : ∀ m, 0 ≤ w m) :
    fastCaratheodoryWork V hk prune tCost w ≤
      4 * M * N + tCost * fastCaratheodorySteps V hk prune w := by
  have h := fastCaratheodoryLoop_spec_aux V hk hkN prune hprune tCost Finset.univ w
    (fun m _ ↦ hw m) (fun m hm ↦ False.elim (hm (Finset.mem_univ m)))
  have hind := (fastCaratheodoryLoop_indep V hk prune tCost 0 Finset.univ w).2
  simpa [fastCaratheodoryWork, fastCaratheodorySteps, Finset.card_fin, hind] using h.2.2.2.2.2.2.2.1

/-- Asymptotic complexity bound $\mathcal{O}(M N + t(k, N)\log M)$ for
`fastCaratheodoryCompress` (`contents.tex:184`): total work is bounded by
$4 M N + t(k, N)(\log M / \log(4/3) + 2)$. -/
theorem fastCaratheodory_work_le {M N k : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (hM : 1 ≤ M) (hk : 0 < k) (hkN : 2 * N ≤ k)
    (prune : Matrix (Fin k) (Fin N) ℝ → (Fin k → ℝ) → Finset (Fin k) × (Fin k → ℝ))
    (hprune : IsValidClusterPrune prune) (tCost : ℕ) {w : Fin M → ℝ} (hw : ∀ m, 0 ≤ w m) :
    (fastCaratheodoryWork V hk prune tCost w : ℝ) ≤
      4 * (M : ℝ) * N + (tCost : ℝ) * (Real.log M / Real.log (4 / 3) + 2) := by
  have hnat : (fastCaratheodoryWork V hk prune tCost w : ℝ) ≤
      4 * (M : ℝ) * N + (tCost : ℝ) * (fastCaratheodorySteps V hk prune w : ℝ) := by
    exact_mod_cast fastCaratheodoryWork_le V hk hkN prune hprune tCost hw
  have hlog := fastCaratheodorySteps_le_log V hM hk hkN prune hprune hw
  have ht : (0 : ℝ) ≤ (tCost : ℝ) := Nat.cast_nonneg tCost
  exact hnat.trans (add_le_add_right (mul_le_mul_of_nonneg_left hlog ht) _)

/-- Euler-number cluster count bounds (`contents.tex:179, 184`): for $N \ge 1$ and
$k = \lceil e N \rceil$, we have $2 N < k \le 3 N$. -/
theorem fastCaratheodory_euler_cluster_bounds {N : ℕ} (hN : 1 ≤ N) :
    let k := Nat.ceil (Real.exp 1 * N)
    2 * N < k ∧ k ≤ 3 * N := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hgt : 2 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  refine ⟨?_, ?_⟩
  · have hlt_cast : ((2 * N : ℕ) : ℝ) < (Nat.ceil (Real.exp 1 * N) : ℝ) := by
      have h1 : ((2 * N : ℕ) : ℝ) < Real.exp 1 * (N : ℝ) := by
        push_cast; nlinarith
      exact lt_of_lt_of_le h1 (Nat.le_ceil _)
    exact_mod_cast hlt_cast
  · rw [Nat.ceil_le]
    push_cast
    nlinarith

/-- Naive CSP cluster-pruning complexity specialization (`contents.tex:184`): taking
$k = \lceil e N \rceil$ with per-call QR work bounded by $(k - N) k N^2$ (as in
`csp_total_qr_work_le`) yields total work $\le 4 M N + 6 N^4 (\log M / \log(4/3) + 2) =
\mathcal{O}(M N + N^4 \log M)$. -/
theorem fastCaratheodory_csp_euler_work_le {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (hM : 1 ≤ M) (hN : 1 ≤ N) {w : Fin M → ℝ} (hw : ∀ m, 0 ≤ w m) :
    let k := Nat.ceil (Real.exp 1 * N)
    let hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) (fastCaratheodory_euler_cluster_bounds hN).1
    let tCost := (k - N) * k * N ^ 2
    (∀ A : Matrix (Fin k) (Fin N) ℝ,
      cspAlgorithmSteps A sigSelect (fun _ ↦ (1 : ℝ)) * k * N ^ 2 ≤ tCost) ∧
      (fastCaratheodoryWork V hk (cspAlgorithm · sigSelect) tCost w : ℝ) ≤
        4 * (M : ℝ) * N + 6 * (N : ℝ) ^ 4 * (Real.log M / Real.log (4 / 3) + 2) := by
  obtain ⟨hk2N, hk3N⟩ := fastCaratheodory_euler_cluster_bounds hN
  set k := Nat.ceil (Real.exp 1 * N)
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) hk2N
  have hwork := fastCaratheodory_work_le V hM hk hk2N.le
    (fun A u ↦ cspAlgorithm A sigSelect u) (isValidClusterPrune_cspAlgorithm N k sigSelect)
    ((k - N) * k * N ^ 2) hw
  have ht_le : (k - N) * k * N ^ 2 ≤ 6 * N ^ 4 := by
    have hkN_sub : k - N ≤ 2 * N := by omega
    calc (k - N) * k * N ^ 2 ≤ (2 * N) * (3 * N) * N ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hkN_sub hk3N)
      _ = 6 * N ^ 4 := by ring
  have ht_real : (((k - N) * k * N ^ 2 : ℕ) : ℝ) ≤ 6 * (N : ℝ) ^ 4 := by
    exact_mod_cast ht_le
  have hlog_nn : 0 ≤ Real.log M / Real.log (4 / 3) + 2 := by
    have hlogM : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
    have hlog43 : 0 ≤ Real.log (4 / 3 : ℝ) := (Real.log_pos (by norm_num)).le
    exact add_nonneg (div_nonneg hlogM hlog43) (by norm_num)
  refine ⟨fun A ↦ (csp_total_qr_work_le A sigSelect (w := fun _ ↦ (1 : ℝ))
    (fun _ ↦ zero_lt_one)).1, hwork.trans ?_⟩
  exact add_le_add_right (mul_le_mul_of_nonneg_right ht_real hlog_nn) _

/-- Givens-QR GSCSP cluster-pruning complexity specialization (`contents.tex:184`): taking
$k = \lceil e N \rceil$ with per-call Givens work bounded by $k (2 N)(N + 1) + (N + 1) N^2$
(bounding `gscspGivensRotationCount * (N + 1) + (N + 1) * N ^ 2` via
`gscsp_total_givens_rotations_le`) yields total work
$\le 4 M N + 14 N^3 (\log M / \log(4/3) + 2) = \mathcal{O}(M N + N^3 \log M)$. -/
theorem fastCaratheodory_gscsp_euler_work_le {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (hM : 1 ≤ M) (hN : 1 ≤ N)
    (perm : Equiv.Perm (Fin (Nat.ceil (Real.exp 1 * N))))
    {w : Fin M → ℝ} (hw : ∀ m, 0 ≤ w m) :
    let k := Nat.ceil (Real.exp 1 * N)
    let hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) (fastCaratheodory_euler_cluster_bounds hN).1
    let tCost := k * (2 * N) * (N + 1) + (N + 1) * N ^ 2
    (∀ A : Matrix (Fin k) (Fin N) ℝ,
      gscspGivensRotationCount A sigSelect (le_refl 1) perm (fun _ ↦ (1 : ℝ)) * (N + 1) +
        (N + 1) * N ^ 2 ≤ tCost) ∧
      (fastCaratheodoryWork V hk
        (fun A u ↦ gscspAlgorithm A sigSelect (le_refl 1) perm u) tCost w : ℝ) ≤
        4 * (M : ℝ) * N + 14 * (N : ℝ) ^ 3 * (Real.log M / Real.log (4 / 3) + 2) := by
  dsimp only
  obtain ⟨hk2N, hk3N⟩ := fastCaratheodory_euler_cluster_bounds hN
  let k := Nat.ceil (Real.exp 1 * N)
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) hk2N
  let tCost := k * (2 * N) * (N + 1) + (N + 1) * N ^ 2
  have hwork := fastCaratheodory_work_le V hM hk hk2N.le
    (fun A u ↦ gscspAlgorithm A sigSelect (le_refl 1) perm u)
    (isValidClusterPrune_gscspAlgorithm N k sigSelect perm) tCost hw
  have ht_le : tCost ≤ 14 * N ^ 3 := by
    have hN1 : N + 1 ≤ 2 * N := by omega
    calc k * (2 * N) * (N + 1) + (N + 1) * N ^ 2
        ≤ (3 * N) * (2 * N) * (2 * N) + (2 * N) * N ^ 2 := by gcongr
      _ = 14 * N ^ 3 := by ring
  have ht_real : (tCost : ℝ) ≤ 14 * (N : ℝ) ^ 3 := by exact_mod_cast ht_le
  have hlog_nn : 0 ≤ Real.log M / Real.log (4 / 3) + 2 := by
    have hlogM : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
    have hlog43 : 0 ≤ Real.log (4 / 3 : ℝ) := (Real.log_pos (by norm_num)).le
    exact add_nonneg (div_nonneg hlogM hlog43) (by norm_num)
  refine ⟨fun A ↦ ?_, hwork.trans ?_⟩
  · have hrot := (gscsp_total_givens_rotations_le A sigSelect (le_refl 1) perm
      (w := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)).2.2
    have hrot' : gscspGivensRotationCount A sigSelect (le_refl 1) perm (fun _ ↦ (1 : ℝ)) ≤
        k * (2 * N) := by
      simpa using hrot
    exact Nat.add_le_add_right (Nat.mul_le_mul_right (N + 1) hrot') _
  · exact add_le_add_right (mul_le_mul_of_nonneg_right ht_real hlog_nn) _

end IteratedFastCaratheodory

/-! ### 3. Concrete Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete non-vacuity witness for Fast-Carathéodory cluster pruning (`M = 5 > N = 2 > 1`,
`k = 4 ≥ 2 * N`, strictly positive weights on a Vandermonde moment system): a single round
strictly shrinks support below `M` while preserving moments and positivity, and iterated
compression terminates in at most `2` rounds with nonempty support of size at most `N = 2`. -/
theorem fastCaratheodory_non_vacuity_witness :
    ∃ (M N k : ℕ) (hk : 0 < k) (V : Matrix (Fin M) (Fin N) ℝ) (w : Fin M → ℝ)
      (part : Fin M → Fin k),
      1 < N ∧ N < M ∧ 2 * N ≤ k ∧ k < M ∧ (∀ m, 0 < w m) ∧ Vᵀ *ᵥ w ≠ 0 ∧
      (let r := fastCaratheodoryRound V (cspAlgorithm · minNormSigSelect) w part
       r.1.card < M ∧ (∀ m ∈ r.1, 0 < r.2 m) ∧ (∀ m ∉ r.1, r.2 m = 0) ∧
         Vᵀ *ᵥ r.2 = Vᵀ *ᵥ w) ∧
      (let res := fastCaratheodoryCompress V hk (cspAlgorithm · minNormSigSelect) w
       res.1.Nonempty ∧ res.1.card ≤ N ∧ (∀ m ∈ res.1, 0 < res.2 m) ∧
         (∀ m ∉ res.1, res.2 m = 0) ∧ Vᵀ *ᵥ res.2 = Vᵀ *ᵥ w ∧
         fastCaratheodorySteps V hk (cspAlgorithm · minNormSigSelect) w ≤ 2) := by
  let x : Fin 5 → ℝ := ![0, 1, 2, 3, 4]
  let v : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun z ↦ z]
  let V : Matrix (Fin 5) (Fin 2) ℝ := vandermondeMatrix v x
  let w : Fin 5 → ℝ := fun _ ↦ 1
  let hk : 0 < (4 : ℕ) := by decide
  let part : Fin 5 → Fin 4 := balancedPartition 5 4 hk
  have hw : ∀ m : Fin 5, 0 < w m := fun _ ↦ zero_lt_one
  have hv0 : v 0 = fun _ ↦ 1 := rfl
  have hmom0 : (Vᵀ *ᵥ w) 0 = 5 := by
    simp only [V, vandermondeMatrix_transpose_mulVec_eq_momentVec, momentVec_apply,
      Fin.sum_univ_five, w, hv0, mul_one]
    norm_num
  have hmom_ne : Vᵀ *ᵥ w ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    rw [hmom0, Pi.zero_apply] at h0
    norm_num at h0
  have hround := fastCaratheodoryRound_csp_spec V minNormSigSelect hw part
  have hround_card := fastCaratheodoryRound_support_card_le V
    (fun A u ↦ cspAlgorithm A minNormSigSelect u) w part hround.1
  have hround_lt : (fastCaratheodoryRound V (cspAlgorithm · minNormSigSelect) w part).1.card < 5 :=
    hround_card.2.2.2.1 hk (by decide) (by decide)
      (card_clusterFiber_balancedPartition_le 5 4 hk)
  have hcomp := fastCaratheodoryCompress_spec_pos V hk (by decide : 2 * 2 ≤ 4)
    (fun A u ↦ cspAlgorithm A minNormSigSelect u) (isValidClusterPrune_cspAlgorithm 2 4 _) hw
  have hsteps := fastCaratheodorySteps_le_two_of_le_two_mul V hk (by decide : 2 * 2 ≤ 4)
    (fun A u ↦ cspAlgorithm A minNormSigSelect u) (isValidClusterPrune_cspAlgorithm 2 4 _)
    (fun m ↦ (hw m).le) (by decide : 5 ≤ 2 * 4)
  have hne : (fastCaratheodoryCompress V hk (cspAlgorithm · minNormSigSelect) w).1.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero_all : (fastCaratheodoryCompress V hk
        (fun A u ↦ cspAlgorithm A minNormSigSelect u) w).2 = 0 := by
      ext m
      exact hcomp.2.2.1 m (by simp [hemp])
    have h0 : (Vᵀ *ᵥ w) 0 = 0 := by
      rw [← hcomp.2.2.2, hzero_all, Matrix.mulVec_zero, Pi.zero_apply]
    rw [hmom0] at h0
    norm_num at h0
  exact ⟨5, 2, 4, hk, V, w, part, by decide, by decide, by decide, by decide, hw, hmom_ne,
    ⟨hround_lt, hround.2.1, hround.2.2.1, hround.2.2.2.1⟩,
    ⟨hne, hcomp.1, hcomp.2.1, hcomp.2.2.1, hcomp.2.2.2, hsteps⟩⟩

end NonVacuityWitness

/-! ### 4. GSCSP v3 `\While{$|S| > N$}` Loop-Guard Equivalence -/

section GSCSPV3Equivalence

/-- Under `GSCSPInvariant` with $k \ge 1$, the termination guard
`!st.stream.isEmpty ∨ N < st.dim` reduces identically to the v3 `\While{$|S| > N$}` loop guard
(`contents.tex:209, 292`). -/
theorem gscspLoopCond_iff_dim_gt {M N k : ℕ} {V : Matrix (Fin M) (Fin N) ℝ}
    {w : Fin M → ℝ} {st : GSCSPState M N} (hk : 1 ≤ k) (hinv : GSCSPInvariant V k w st) :
    (!st.stream.isEmpty ∨ N < st.dim) ↔ N < st.dim := by
  refine ⟨fun h ↦ h.elim (fun hne ↦ ?_) id, Or.inr⟩
  rw [(gscspInvariant_iff.mp hinv).2.2.2.2.1 hne]
  omega

/-- Pure cardinality-guard iterate for v3 `gscspAlgorithm` (`\While{$|S| > N$}`,
`contents.tex:209, 292`), advancing whenever `N < st.dim`. -/
noncomputable def gscspV3StateAt {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (k : ℕ) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) : ℕ → GSCSPState M N
  | 0 => gscspInit V k perm w
  | j + 1 =>
    let st := gscspV3StateAt V sigSelect k perm w j
    if N < st.dim then gscspStep V sigSelect st else st

@[simp]
theorem gscspV3StateAt_zero {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (k : ℕ) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) :
    gscspV3StateAt V sigSelect k perm w 0 = gscspInit V k perm w := by
  rfl

/-- One-step recurrence of `gscspV3StateAt`. -/
theorem gscspV3StateAt_succ {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (k : ℕ) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) (j : ℕ) :
    gscspV3StateAt V sigSelect k perm w (j + 1) =
      let st := gscspV3StateAt V sigSelect k perm w j
      if N < st.dim then gscspStep V sigSelect st else st := by
  rfl

/-- Step-for-step equivalence between `gscspV3StateAt` (guarded solely by `N < st.dim`) and
`gscspStateAt` for `k ≥ 1` and positive weights (`contents.tex:209, 292`). -/
theorem gscspV3StateAt_eq_gscspStateAt {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (hk : 1 ≤ k) (perm : Equiv.Perm (Fin M)) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m)
    (j : ℕ) :
    gscspV3StateAt V sigSelect k perm w j = gscspStateAt V sigSelect k perm w j := by
  induction j with
  | zero =>
    exact (gscspV3StateAt_zero V sigSelect k perm w).trans
      (gscspStateAt_zero V sigSelect k perm w).symm
  | succ j ih =>
    rw [gscspV3StateAt_succ, gscspStateAt_succ, ih]
    dsimp only
    have hcond := gscspLoopCond_iff_dim_gt hk (gscspLoop_invariant V sigSelect hk perm hw j)
    by_cases hN : N < (gscspStateAt V sigSelect k perm w j).dim
    · simp only [hN, or_true, ↓reduceIte]
    · have hstop : ¬(!(gscspStateAt V sigSelect k perm w j).stream.isEmpty ∨
          N < (gscspStateAt V sigSelect k perm w j).dim) := mt hcond.mp hN
      rw [ite_eq_right hN, ite_eq_right hstop]

/-- Pure cardinality-guard recursive driver for v3 `gscspAlgorithm` (`\While{$|S| > N$}`,
`contents.tex:209, 292`). -/
noncomputable def gscspV3Run {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (st : GSCSPState M N) : GSCSPState M N × ℕ :=
  if _ : N < st.dim then
    let next := gscspStep V sigSelect st
    if _ : next.dim + next.stream.length < st.dim + st.stream.length then
      let recRes := gscspV3Run V sigSelect next
      (recRes.1, recRes.2 + 1)
    else (st, 0)
  else (st, 0)
termination_by st.dim + st.stream.length

/-- Givens-QR streaming pruning using strictly the v3 `\While{$|S| > N$}` loop guard
(`contents.tex:209, 292`). -/
noncomputable def gscspV3Algorithm {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (_ : 1 ≤ k) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) :
    Finset (Fin M) × (Fin M → ℝ) :=
  let res := (gscspV3Run V sigSelect (gscspInit V k perm w)).1
  (Finset.univ.image res.activeIdx,
    fun m ↦ if m ∈ Finset.univ.image res.activeIdx then res.wCurr m else 0)

/-- Number of while-loop iterations executed by `gscspV3Algorithm` (`contents.tex:209, 292`). -/
noncomputable def gscspV3AlgorithmSteps {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (_ : 1 ≤ k) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) : ℕ :=
  (gscspV3Run V sigSelect (gscspInit V k perm w)).2

/-- Cumulative planar Givens rotation count of `gscspV3Algorithm`. -/
noncomputable def gscspV3GivensRotationCount {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (_ : 1 ≤ k) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) : ℕ :=
  (gscspV3Run V sigSelect (gscspInit V k perm w)).1.rotCount

private lemma gscspV3StateAt_eq_iterate {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (k : ℕ) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) (t : ℕ) :
    gscspV3StateAt V sigSelect k perm w t =
      (fun s : GSCSPState M N ↦
        if N < s.dim then gscspStep V sigSelect s else s)^[t] (gscspInit V k perm w) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [gscspV3StateAt_succ, Function.iterate_succ_apply', ← ih]

private lemma gscspV3Run_spec_aux {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (hk : 1 ≤ k) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) :
    ∀ (st : GSCSPState M N), GSCSPInvariant V k w st →
      let out := gscspV3Run V sigSelect st
      let iter := fun s : GSCSPState M N ↦ if N < s.dim then gscspStep V sigSelect s else s
      out.1 = iter^[out.2] st ∧ (∀ t < out.2, N < (iter^[t] st).dim) ∧
        out.1.stream = [] ∧ out.1.dim ≤ N := by
  intro st
  induction hm : st.dim + st.stream.length using Nat.strong_induction_on generalizing st with
  | _ m ih =>
    intro hinv
    rw [gscspV3Run.eq_def]
    dsimp only
    by_cases hN : N < st.dim
    · have hstep : !st.stream.isEmpty ∨ N < st.dim := Or.inr hN
      obtain ⟨hinv', hdec'⟩ := gscspStep_invariant V sigSelect hk hw hinv hstep
      have hiter : (if N < st.dim then gscspStep V sigSelect st else st) =
          gscspStep V sigSelect st := ite_eq_left_iff.mpr fun h ↦ absurd hN h
      obtain ⟨heq_it, hpre, hstr0, hdim0⟩ :=
        ih _ (hm ▸ hdec') (gscspStep V sigSelect st) rfl hinv'
      simp only [hN, ↓reduceDIte, hdec']
      refine ⟨?_, ?_, hstr0, hdim0⟩
      · rw [Function.iterate_succ_apply, hiter]; exact heq_it
      · intro t ht
        cases t with
        | zero => simpa using hN
        | succ t =>
          rw [Function.iterate_succ_apply, hiter]
          exact hpre t (Nat.lt_of_succ_lt_succ ht)
    · have hstr0 : st.stream = [] := by
        by_contra hne_nil
        have hne : !st.stream.isEmpty := by simp [hne_nil]
        have hdim_eq := (gscspInvariant_iff.mp hinv).2.2.2.2.1 hne
        omega
      simp only [hN, ↓reduceDIte]
      exact ⟨rfl, fun _ ht ↦ absurd ht (Nat.not_lt_zero _), hstr0, not_lt.mp hN⟩

/-- Exact equivalence between `gscspV3AlgorithmSteps` and `gscspAlgorithmSteps`
(`contents.tex:209, 292`). -/
theorem gscspV3AlgorithmSteps_eq_gscspAlgorithmSteps {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (hk : 1 ≤ k) (perm : Equiv.Perm (Fin M)) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) :
    gscspV3AlgorithmSteps V sigSelect hk perm w = gscspAlgorithmSteps V sigSelect hk perm w := by
  obtain ⟨heq_it, hpre, hstr0, hdim0⟩ :=
    gscspV3Run_spec_aux V sigSelect hk hw (gscspInit V k perm w) (gscspInit_invariant V k perm hw)
  set T := gscspV3AlgorithmSteps V sigSelect hk perm w
  have hst_eq : (gscspV3Run V sigSelect (gscspInit V k perm w)).1 =
      gscspStateAt V sigSelect k perm w T := by
    rw [heq_it, ← gscspV3StateAt_eq_iterate, gscspV3StateAt_eq_gscspStateAt V sigSelect hk perm hw]
    rfl
  symm
  refine gscspAlgorithmSteps_eq_of_done V sigSelect hk perm hw (fun t ht ↦ ?_)
    (hst_eq ▸ hstr0) (hst_eq ▸ hdim0)
  rw [← gscspV3StateAt_eq_gscspStateAt V sigSelect hk perm hw t, gscspV3StateAt_eq_iterate]
  exact Or.inr (hpre t ht)

/-- Exact equivalence between `gscspV3Algorithm` and `gscspAlgorithm` (`contents.tex:209, 292`),
along with identical Givens rotation counts. -/
theorem gscspV3Algorithm_eq_gscspAlgorithm {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (hk : 1 ≤ k) (perm : Equiv.Perm (Fin M)) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) :
    gscspV3Algorithm V sigSelect hk perm w = gscspAlgorithm V sigSelect hk perm w ∧
      gscspV3GivensRotationCount V sigSelect hk perm w =
        gscspGivensRotationCount V sigSelect hk perm w := by
  obtain ⟨heq_it, _, _, _⟩ :=
    gscspV3Run_spec_aux V sigSelect hk hw (gscspInit V k perm w) (gscspInit_invariant V k perm hw)
  have hsteps := gscspV3AlgorithmSteps_eq_gscspAlgorithmSteps V sigSelect hk perm hw
  have hst_v3 : (gscspV3Run V sigSelect (gscspInit V k perm w)).1 =
      gscspStateAt V sigSelect k perm w (gscspAlgorithmSteps V sigSelect hk perm w) := by
    rw [heq_it, ← gscspV3StateAt_eq_iterate,
      gscspV3StateAt_eq_gscspStateAt V sigSelect hk perm hw, ← hsteps]
    rfl
  obtain ⟨halg, hrot, _⟩ := gscspAlgorithm_eq_gscspStateAt V sigSelect hk perm hw
  exact ⟨by dsimp only [gscspV3Algorithm]; rw [hst_v3, halg],
    by dsimp only [gscspV3GivensRotationCount]; rw [hst_v3, hrot]⟩

/-- Correctness and $M - N$ iteration bound of `gscspV3Algorithm` (`contents.tex:209, 292`). -/
theorem gscspV3Algorithm_spec {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (hk : 1 ≤ k) (perm : Equiv.Perm (Fin M)) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) :
    let res := gscspV3Algorithm V sigSelect hk perm w
    res.1.card ≤ N ∧ (∀ s ∈ res.1, 0 < res.2 s) ∧ (∀ s ∉ res.1, res.2 s = 0) ∧
      Vᵀ *ᵥ res.2 = Vᵀ *ᵥ w ∧ gscspV3AlgorithmSteps V sigSelect hk perm w ≤ M - N := by
  obtain ⟨halg, _⟩ := gscspV3Algorithm_eq_gscspAlgorithm V sigSelect hk perm hw
  have hsteps := gscspV3AlgorithmSteps_eq_gscspAlgorithmSteps V sigSelect hk perm hw
  have hspec := gscspAlgorithm_spec V sigSelect hk perm hw
  exact ⟨halg ▸ hspec.1, halg ▸ hspec.2.1, halg ▸ hspec.2.2.1, halg ▸ hspec.2.2.2.1,
    hsteps ▸ hspec.2.2.2.2.1⟩

end GSCSPV3Equivalence

end Papers.arxiv_2510_14916
