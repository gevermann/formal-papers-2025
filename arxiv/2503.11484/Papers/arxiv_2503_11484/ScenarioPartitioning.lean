module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin-Martin Aigner, Sebastian Denzler,
   Frauke Liers, Sebastian Pokutta, Kartikey Sharma, "Scenario Reduction for Distributionally
   Robust Optimization", arXiv:2503.11484, https://arxiv.org/abs/2503.11484. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2503_11484.RepresentativeGeometry
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Optimal Scenario Partitioning, Hyperrectangle Tradeoff Bounds, and Clustering MIP

This module formalizes Sections 3.2 and 3.3 of Kevin-Martin Aigner, Sebastian Denzler, Frauke
Liers, Sebastian Pokutta, and Kartikey Sharma, *Scenario Reduction for Distributionally Robust
Optimization* (`arXiv:2503.11484`), under standard Lean axioms:

1. **Partition approximation guarantee**: `IsPartitionScalingBound`, `partitionRatio`, equivalence
   with $\inf_{\tilde{s}} (\max_u \alpha(\tilde{s}_u, \mathcal{S}_u))
   (\max_v \beta(\tilde{s}_v, \mathcal{S}_v))$ and $\max_j t_1(\mathcal{S}_j)$, `optPartitionRatio`,
   and $t_K(\mathcal{S}) = t_1(\mathcal{S})$ recovery at $K = 1$.
2. **One-dimensional interval partitioning (Lemma 3.4)**: ordered breakpoint subintervals,
   logarithmic minimax lower bound $(b / a)^{1/K} \le \max_u (w_u / w_{u-1})$, geometric
   breakpoints $w_u = a (b / a)^{u/K}$, and exact equality $t_K([a, b]) = (b / a)^{1/K}$.
3. **Multi-dimensional hyperrectangle grid bound (Theorem 3.3)**: `hyperrectGridPartition` into
   $K = \prod_i r_i$ clusters, bound $t_K(\mathcal{S}) \le \max_i (\overline{s}_i /
   \underline{s}_i)^{1/r_i}$ on `IsBoundedPosScenarioSet` and compact sets with connected
   projections, and exact attainment on full hyperrectangles $[\underline{s}, \overline{s}]$.
4. **Discrete clustering MINLP, linearized MIP, and Big-M exactness (Section 3.3)**:
   `IsBinaryClusterAssignment` and `binaryClusterAssignmentEquiv`, `IsClusteringMINLPFeasible`,
   rescaling equivalence (`rescaled_cluster_bounds_iff`), `IsClusteringMIPFeasible`, and exactness
   of `mipBigM1` and `mipBigM2` (`isClusteringMIPFeasible_bigM_iff`).

## Main declarations

- `Papers.arxiv_2503_11484.IsPartitionScalingBound`, `Papers.arxiv_2503_11484.partitionRatio`,
  `Papers.arxiv_2503_11484.partitionRatio_eq_sInf_sup'`,
  `Papers.arxiv_2503_11484.optPartitionRatio`,
  `Papers.arxiv_2503_11484.optPartitionRatio_one_eq_optSingleRatio`.
- `Papers.arxiv_2503_11484.box1D`, `Papers.arxiv_2503_11484.rpow_le_sup'_breakpoint_ratio`,
  `Papers.arxiv_2503_11484.geomBreakpoint`, `Papers.arxiv_2503_11484.geomPartition1D`,
  `Papers.arxiv_2503_11484.optPartitionRatio_box1D_le`,
  `Papers.arxiv_2503_11484.optPartitionRatio_box1D_eq`.
- `Papers.arxiv_2503_11484.hyperrectGridPartition`,
  `Papers.arxiv_2503_11484.optPartitionRatio_le_sup'_rpow`,
  `Papers.arxiv_2503_11484.optPartitionRatio_le_sup'_rpow_of_isConnected_proj`,
  `Papers.arxiv_2503_11484.partitionRatio_hyperrectGridPartition_eq_of_hyperrect`.
- `Papers.arxiv_2503_11484.IsBinaryClusterAssignment`,
  `Papers.arxiv_2503_11484.binaryClusterAssignmentEquiv`,
  `Papers.arxiv_2503_11484.IsClusteringMINLPFeasible`,
  `Papers.arxiv_2503_11484.IsClusteringMIPFeasible`,
  `Papers.arxiv_2503_11484.rescaled_cluster_bounds_iff`,
  `Papers.arxiv_2503_11484.isClusteringMIPFeasible_bigM_iff`.

## Source correspondence

- `3_Partitioning.tex`: `\label{prob:opt_partition}` (lines 116–129); Theorem 3.3,
  `\label{thm:approx_bound}` (lines 134–148, 272–363); Lemma 3.4, `\label{lem:one_dim_approx_bound}`
  and `\label{prob:max_single}` (lines 151–238); Section 3.3, `\label{Eq:Clustering_MINLP}` and
  `\label{Eq:Clustering_MIP}` (lines 368–422).

## Formalization Notes

None.
-/

@[expose] public section

open Function Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2503_11484

/-! ### 1. Partition Scaling Bounds and Optimal Partition Ratio -/

section PartitionGuarantee

/-- Positive scaling bounds $\alpha, \beta > 0$ and strictly positive representatives
$(\tilde{s}_j)_{j \in J}$ for an indexed family $(\mathcal{S}_j)_{j \in J}$. -/
def IsPartitionScalingBound {m J : Type*} (part : J → Set (m → ℝ))
    (sTilde : J → m → ℝ) (α β : ℝ) : Prop :=
  0 < α ∧ 0 < β ∧ (∀ j, IsStrictlyPosVec (sTilde j)) ∧
    (∀ j, ∀ s ∈ part j, s ≤ α • sTilde j) ∧ (∀ j, ∀ s ∈ part j, sTilde j ≤ β • s)

lemma isPartitionScalingBound_def {m J : Type*} (part : J → Set (m → ℝ))
    (sTilde : J → m → ℝ) (α β : ℝ) :
    IsPartitionScalingBound part sTilde α β = (0 < α ∧ 0 < β ∧ (∀ j, IsStrictlyPosVec (sTilde j)) ∧
      (∀ j, ∀ s ∈ part j, s ≤ α • sTilde j) ∧ (∀ j, ∀ s ∈ part j, sTilde j ≤ β • s)) := rfl

@[simp, grind =]
lemma isPartitionScalingBound_iff {m J : Type*} {part : J → Set (m → ℝ)}
    {sTilde : J → m → ℝ} {α β : ℝ} :
    IsPartitionScalingBound part sTilde α β ↔ 0 < α ∧ 0 < β ∧ (∀ j, IsStrictlyPosVec (sTilde j)) ∧
      (∀ j, ∀ s ∈ part j, s ≤ α • sTilde j) ∧ (∀ j, ∀ s ∈ part j, sTilde j ≤ β • s) := Iff.rfl

/-- Subset monotonicity of `IsPartitionScalingBound` in the scenario family. -/
theorem IsPartitionScalingBound.mono_set {m J : Type*} {part₁ part₂ : J → Set (m → ℝ)}
    (hsub : ∀ j, part₁ j ⊆ part₂ j) {sTilde : J → m → ℝ} {α β : ℝ}
    (hb : IsPartitionScalingBound part₂ sTilde α β) :
    IsPartitionScalingBound part₁ sTilde α β :=
  ⟨hb.1, hb.2.1, hb.2.2.1, fun j s hs ↦ hb.2.2.2.1 j s (hsub j hs),
    fun j s hs ↦ hb.2.2.2.2 j s (hsub j hs)⟩

/-- Optimal approximation guarantee $t(\mathcal{S}_1, \dots, \mathcal{S}_K)$ of `part`. -/
noncomputable def partitionRatio {m J : Type*} (part : J → Set (m → ℝ)) : ℝ :=
  sInf {v : ℝ | ∃ (sTilde : J → m → ℝ) (α β : ℝ),
    IsPartitionScalingBound part sTilde α β ∧ v = α * β}

lemma partitionRatio_def {m J : Type*} (part : J → Set (m → ℝ)) :
    partitionRatio part = sInf {v : ℝ | ∃ (sTilde : J → m → ℝ) (α β : ℝ),
      IsPartitionScalingBound part sTilde α β ∧ v = α * β} := rfl

/-- Optimal $K$-partition approximation guarantee $t_K(\mathcal{S})$. -/
noncomputable def optPartitionRatio {m : Type*} (S : Set (m → ℝ)) (K : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ part : Fin K → Set (m → ℝ), IsIndexedPartition S part ∧ v = partitionRatio part}

lemma optPartitionRatio_def {m : Type*} (S : Set (m → ℝ)) (K : ℕ) :
    optPartitionRatio S K = sInf {v : ℝ | ∃ part : Fin K → Set (m → ℝ),
      IsIndexedPartition S part ∧ v = partitionRatio part} := rfl

private lemma bddBelow_partitionScalingSet {m J : Type*} (part : J → Set (m → ℝ)) :
    BddBelow {v : ℝ | ∃ (sTilde : J → m → ℝ) (α β : ℝ),
      IsPartitionScalingBound part sTilde α β ∧ v = α * β} :=
  ⟨0, by rintro _ ⟨_, α, β, hb, rfl⟩; exact mul_nonneg hb.1.le hb.2.1.le⟩

/-- Any valid scaling bound `(sTilde, α, β)` upper-bounds `partitionRatio part ≤ α * β`. -/
theorem partitionRatio_le_of_isPartitionScalingBound {m J : Type*} {part : J → Set (m → ℝ)}
    {sTilde : J → m → ℝ} {α β : ℝ} (hb : IsPartitionScalingBound part sTilde α β) :
    partitionRatio part ≤ α * β :=
  csInf_le (bddBelow_partitionScalingSet part) ⟨sTilde, α, β, hb, rfl⟩

/-- Any valid scaling bound on a family with a nonempty piece satisfies $1 \le \alpha \beta$. -/
theorem one_le_mul_of_isPartitionScalingBound {m J : Type*} [Nonempty m]
    {part : J → Set (m → ℝ)} (hne : ∃ j, (part j).Nonempty)
    {sTilde : J → m → ℝ} {α β : ℝ} (hb : IsPartitionScalingBound part sTilde α β) :
    1 ≤ α * β := by
  obtain ⟨i₀⟩ := ‹Nonempty m›; rcases hne with ⟨j₀, s₀, hs₀⟩
  have hlo : sTilde j₀ i₀ ≤ β * s₀ i₀ := hb.2.2.2.2 j₀ s₀ hs₀ i₀
  have hs_pos : 0 < s₀ i₀ := pos_of_mul_pos_right ((hb.2.2.1 j₀ i₀).trans_le hlo) hb.2.1.le
  have hcomb : 1 * s₀ i₀ ≤ (α * β) * s₀ i₀ := by
    calc 1 * s₀ i₀ = s₀ i₀ := one_mul _
      _ ≤ α * sTilde j₀ i₀ := hb.2.2.2.1 j₀ s₀ hs₀ i₀
      _ ≤ α * (β * s₀ i₀) := mul_le_mul_of_nonneg_left hlo hb.1.le
      _ = (α * β) * s₀ i₀ := (mul_assoc _ _ _).symm
  exact le_of_mul_le_mul_right hcomb hs_pos

/-- Every family of subsets of an `IsBoundedPosScenarioSet` admits a valid scaling bound. -/
theorem exists_isPartitionScalingBound_of_subset {m J : Type*} [Finite m] [Nonempty m]
    {S : Set (m → ℝ)} (hS : IsBoundedPosScenarioSet S)
    {part : J → Set (m → ℝ)} (hsub : ∀ j, part j ⊆ S) :
    ∃ (sTilde : J → m → ℝ) (α β : ℝ), IsPartitionScalingBound part sTilde α β := by
  let _ : Fintype m := Fintype.ofFinite m
  exact ⟨fun _ ↦ scenLower S, optSingleRatio S, 1, zero_lt_one.trans_le (one_le_optSingleRatio hS),
    zero_lt_one, fun _ ↦ hS.isStrictlyPosVec_scenLower,
    fun j s hs ↦ (clusterAlpha_le_iff hS hS.isStrictlyPosVec_scenLower).mpr le_rfl s (hsub j hs),
    fun j s hs i ↦ by simpa using hS.scenLower_le (hsub j hs) i⟩

/-- Single-cluster lower bound `optSingleRatio (part j₀) ≤ partitionRatio part`. -/
theorem optSingleRatio_le_partitionRatio {m J : Type*} [Fintype m] [Nonempty m]
    {part : J → Set (m → ℝ)} {j₀ : J} (hj₀ : IsBoundedPosScenarioSet (part j₀))
    (hex : ∃ (sTilde : J → m → ℝ) (α β : ℝ), IsPartitionScalingBound part sTilde α β) :
    optSingleRatio (part j₀) ≤ partitionRatio part := by
  rcases hex with ⟨sTilde₀, α₀, β₀, hb₀⟩
  exact le_csInf ⟨α₀ * β₀, sTilde₀, α₀, β₀, hb₀, rfl⟩ fun _ ⟨_, _, _, hb, hv⟩ ↦
    hv ▸ optSingleRatio_le_mul_of_bounds hj₀ hb.1.le (hb.2.2.2.1 j₀) (hb.2.2.2.2 j₀)

/-- Equivalence of `partitionRatio` with
$\inf_{\tilde{s} > 0} (\max_u \alpha(\tilde{s}_u, \mathcal{S}_u))
(\max_v \beta(\tilde{s}_v, \mathcal{S}_v))$. -/
theorem partitionRatio_eq_sInf_sup' {m J : Type*} [Fintype m] [Nonempty m]
    [Fintype J] [Nonempty J] {part : J → Set (m → ℝ)}
    (hpart : ∀ j, IsBoundedPosScenarioSet (part j)) :
    partitionRatio part =
      sInf ((fun sTilde : J → m → ℝ ↦
        (Finset.univ.sup' Finset.univ_nonempty fun u ↦ clusterAlpha (sTilde u) (part u)) *
        (Finset.univ.sup' Finset.univ_nonempty fun v ↦ clusterBeta (sTilde v) (part v))) ''
        {sTilde | ∀ j, IsStrictlyPosVec (sTilde j)}) := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  let g : (J → m → ℝ) → ℝ := fun sTilde ↦
    (Finset.univ.sup' Finset.univ_nonempty fun u ↦ clusterAlpha (sTilde u) (part u)) *
    (Finset.univ.sup' Finset.univ_nonempty fun v ↦ clusterBeta (sTilde v) (part v))
  have hg_bd : ∀ sTilde : J → m → ℝ, (∀ j, IsStrictlyPosVec (sTilde j)) →
      IsPartitionScalingBound part sTilde
        (Finset.univ.sup' Finset.univ_nonempty fun u ↦ clusterAlpha (sTilde u) (part u))
        (Finset.univ.sup' Finset.univ_nonempty fun v ↦ clusterBeta (sTilde v) (part v)) :=
    fun sTilde hsTilde ↦
      ⟨(clusterAlpha_pos (hpart j₀) (hsTilde j₀)).trans_le
          (Finset.le_sup' (fun u ↦ clusterAlpha (sTilde u) (part u)) (Finset.mem_univ j₀)),
       (clusterBeta_pos (hpart j₀) (hsTilde j₀)).trans_le
          (Finset.le_sup' (fun v ↦ clusterBeta (sTilde v) (part v)) (Finset.mem_univ j₀)),
       hsTilde,
       fun j ↦ (clusterAlpha_le_iff (hpart j) (hsTilde j)).mpr
          (Finset.le_sup' (fun u ↦ clusterAlpha (sTilde u) (part u)) (Finset.mem_univ j)),
       fun j ↦ (clusterBeta_le_iff (hpart j) (hsTilde j)).mpr
          (Finset.le_sup' (fun v ↦ clusterBeta (sTilde v) (part v)) (Finset.mem_univ j))⟩
  have hs₀ : ∀ j, IsStrictlyPosVec (scenLower (part j)) :=
    fun j ↦ (hpart j).isStrictlyPosVec_scenLower
  have hbd_img : BddBelow (g '' {sTilde | ∀ j, IsStrictlyPosVec (sTilde j)}) :=
    ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact mul_nonneg (hg_bd s hs).1.le (hg_bd s hs).2.1.le⟩
  refine le_antisymm (le_csInf ⟨g (fun j ↦ scenLower (part j)), _, hs₀, rfl⟩ ?_)
    (le_csInf ⟨_, _, _, _, hg_bd (fun j ↦ scenLower (part j)) hs₀, rfl⟩ ?_)
  · rintro _ ⟨sTilde, hsTilde, rfl⟩
    exact partitionRatio_le_of_isPartitionScalingBound (hg_bd sTilde hsTilde)
  · rintro _ ⟨sTilde, α, β, hb, rfl⟩
    have hα_ge := Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦
      (clusterAlpha_le_iff (hpart u) (hb.2.2.1 u)).mp (hb.2.2.2.1 u)
    have hβ_ge := Finset.sup'_le Finset.univ_nonempty _ fun v _ ↦
      (clusterBeta_le_iff (hpart v) (hb.2.2.1 v)).mp (hb.2.2.2.2 v)
    exact (csInf_le hbd_img ⟨sTilde, hb.2.2.1, rfl⟩).trans
      (mul_le_mul hα_ge hβ_ge (hg_bd sTilde hb.2.2.1).2.1.le hb.1.le)

/-- Closed-form evaluation `partitionRatio part = max_j optSingleRatio (part j)` on bounded
positive clusters. -/
theorem partitionRatio_eq_sup'_optSingleRatio {m J : Type*} [Fintype m] [Nonempty m]
    [Fintype J] [Nonempty J] {part : J → Set (m → ℝ)}
    (hpart : ∀ j, IsBoundedPosScenarioSet (part j)) :
    partitionRatio part =
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ optSingleRatio (part j)) := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  let M := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ optSingleRatio (part j))
  have hM_pos : 0 < M := (zero_lt_one.trans_le (one_le_optSingleRatio (hpart j₀))).trans_le
    (Finset.le_sup' (fun j ↦ optSingleRatio (part j)) (Finset.mem_univ j₀))
  have hb₀ : IsPartitionScalingBound part (fun j ↦ scenLower (part j)) M 1 :=
    ⟨hM_pos, zero_lt_one, fun j ↦ (hpart j).isStrictlyPosVec_scenLower,
      fun j ↦ (clusterAlpha_le_iff (hpart j) (hpart j).isStrictlyPosVec_scenLower).mpr
        (clusterAlpha_scenLower (part j) ▸
          Finset.le_sup' (fun u ↦ optSingleRatio (part u)) (Finset.mem_univ j)),
      fun j s hs i ↦ by simpa using (hpart j).scenLower_le hs i⟩
  exact le_antisymm ((partitionRatio_le_of_isPartitionScalingBound hb₀).trans_eq (mul_one M))
    (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦
      optSingleRatio_le_partitionRatio (hpart j) ⟨_, _, _, hb₀⟩)

/-- Every indexed $K$-partition `part` of `S` upper-bounds `optPartitionRatio S K`. -/
theorem optPartitionRatio_le_of_isIndexedPartition {m : Type*} {S : Set (m → ℝ)} {K : ℕ}
    {part : Fin K → Set (m → ℝ)} (hpart : IsIndexedPartition S part) :
    optPartitionRatio S K ≤ partitionRatio part :=
  csInf_le ⟨0, fun _ ⟨_, _, hv⟩ ↦ hv ▸ Real.sInf_nonneg fun _ ⟨_, _, _, hb, h⟩ ↦
    h ▸ mul_nonneg hb.1.le hb.2.1.le⟩ ⟨part, hpart, rfl⟩

/-- For any `IsBoundedPosScenarioSet S` and `1 ≤ K`, `1 ≤ optPartitionRatio S K`. -/
theorem one_le_optPartitionRatio {m : Type*} [Finite m] [Nonempty m]
    {S : Set (m → ℝ)} (hS : IsBoundedPosScenarioSet S) {K : ℕ} (hK : 1 ≤ K) :
    1 ≤ optPartitionRatio S K := by
  classical
  let j₀ : Fin K := ⟨0, hK⟩
  let part₀ : Fin K → Set (m → ℝ) := fun j ↦ if j = j₀ then S else ∅
  have hpart₀ : IsIndexedPartition S part₀ := by
    refine ⟨Set.Subset.antisymm (fun s hs ↦ ?_)
      (fun s hs ↦ Set.mem_iUnion.mpr ⟨j₀, by simp [part₀, hs]⟩), fun j₁ j₂ hne ↦ ?_⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hs
      rcases eq_or_ne j j₀ with rfl | h; · simpa [part₀] using hj
      simp [part₀, h] at hj
    · simp only [Function.onFun, part₀]
      by_cases h1 : j₁ = j₀ <;> by_cases h2 : j₂ = j₀
      · exact absurd (h1.trans h2.symm) hne
      all_goals simp [h1, h2]
  refine le_csInf ⟨partitionRatio part₀, part₀, hpart₀, rfl⟩ fun _ ⟨part, hpart, hv⟩ ↦ ?_
  rcases hS.1 with ⟨s₀, hs₀⟩
  have hs₀_mem : s₀ ∈ ⋃ j, part j := by rw [hpart.1]; exact hs₀
  obtain ⟨j₁, hj₁⟩ := Set.mem_iUnion.mp hs₀_mem
  obtain ⟨sTilde₀, α₀, β₀, hb₀⟩ := exists_isPartitionScalingBound_of_subset hS hpart.subset
  exact hv ▸ le_csInf ⟨α₀ * β₀, sTilde₀, α₀, β₀, hb₀, rfl⟩ fun _ ⟨_, _, _, hb, hw⟩ ↦
    hw ▸ one_le_mul_of_isPartitionScalingBound ⟨j₁, s₀, hj₁⟩ hb

/-- For $K = 1$, `optPartitionRatio S 1 = optSingleRatio S`. -/
theorem optPartitionRatio_one_eq_optSingleRatio {m : Type*} [Fintype m] [Nonempty m]
    {S : Set (m → ℝ)} (hS : IsBoundedPosScenarioSet S) :
    optPartitionRatio S 1 = optSingleRatio S := by
  let part₀ : Fin 1 → Set (m → ℝ) := fun _ ↦ S
  have hpart₀ : IsIndexedPartition S part₀ :=
    ⟨by ext s; simp [part₀], fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  have hrat₀ : partitionRatio part₀ = optSingleRatio S :=
    (partitionRatio_eq_sup'_optSingleRatio (fun _ ↦ hS)).trans
      (Finset.sup'_const Finset.univ_nonempty (optSingleRatio S))
  refine le_antisymm (hrat₀ ▸ optPartitionRatio_le_of_isIndexedPartition hpart₀)
    (le_csInf ⟨partitionRatio part₀, part₀, hpart₀, rfl⟩ fun _ ⟨part, hpart, hv⟩ ↦ ?_)
  have heq : part = part₀ := by
    ext j s; fin_cases j; change s ∈ part 0 ↔ s ∈ S; rw [← hpart.1]
    exact ⟨fun hs ↦ Set.mem_iUnion.mpr ⟨0, hs⟩,
      fun hs ↦ by rcases Set.mem_iUnion.mp hs with ⟨k, hk⟩; fin_cases k; exact hk⟩
  rw [hv, heq, hrat₀]

end PartitionGuarantee

/-! ### 2. One-Dimensional Interval Partitioning (Lemma 3.4) -/

section OneDimensionalPartition

/-- One-dimensional closed scenario interval $[a, b] \subseteq \mathbb{R}^1$ on `Fin 1 → ℝ`. -/
def box1D (a b : ℝ) : Set (Fin 1 → ℝ) := {s : Fin 1 → ℝ | a ≤ s 0 ∧ s 0 ≤ b}

@[simp, grind =]
lemma mem_box1D_iff {a b : ℝ} {s : Fin 1 → ℝ} : s ∈ box1D a b ↔ a ≤ s 0 ∧ s 0 ≤ b := Iff.rfl

lemma box1D_eq_Icc (a b : ℝ) :
    box1D a b = Set.Icc (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) := by
  ext s; simp [Set.mem_Icc, Pi.le_def]

/-- `box1D a b` satisfies `IsBoundedPosScenarioSet` whenever `0 < a` and `a ≤ b`. -/
theorem isBoundedPosScenarioSet_box1D {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IsBoundedPosScenarioSet (box1D a b) :=
  box1D_eq_Icc a b ▸ isBoundedPosScenarioSet_Icc (fun _ ↦ ha) (fun _ ↦ hab)

/-- Subinterval family $\{[w_0, w_1), \dots, [w_{K-2}, w_{K-1}), [w_{K-1}, w_K]\}$. -/
def subInterval1D (w : ℕ → ℝ) (K : ℕ) (j : Fin K) : Set ℝ :=
  if (j : ℕ) + 1 < K then Set.Ico (w j) (w ((j : ℕ) + 1)) else Set.Icc (w j) (w ((j : ℕ) + 1))

lemma subInterval1D_def (w : ℕ → ℝ) (K : ℕ) (j : Fin K) :
    subInterval1D w K j = if (j : ℕ) + 1 < K then Set.Ico (w j) (w ((j : ℕ) + 1))
      else Set.Icc (w j) (w ((j : ℕ) + 1)) := rfl

lemma mem_Icc_of_mem_subInterval1D {w : ℕ → ℝ} {K : ℕ} {j : Fin K} {x : ℝ}
    (hx : x ∈ subInterval1D w K j) : w j ≤ x ∧ x ≤ w ((j : ℕ) + 1) := by
  rw [subInterval1D_def] at hx; split_ifs at hx with hlt; exacts [⟨hx.1, hx.2.le⟩, hx]

private lemma mono_on_breakpoints {w : ℕ → ℝ} {K : ℕ} (hmono : ∀ u < K, w u ≤ w (u + 1))
    {u v : ℕ} (huv : u ≤ v) (hv : v ≤ K) : w u ≤ w v := by
  induction v with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero huv; exact le_rfl
  | succ n ih =>
    rcases huv.eq_or_lt with rfl | hlt; · exact le_rfl
    exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hv)).trans
      (hmono n (Nat.lt_of_succ_le hv))

/-- Any nondecreasing sequence `a = w 0 ≤ ... ≤ w K = b` (`1 ≤ K`) partitions `Set.Icc a b`. -/
theorem isIndexedPartition_subInterval1D {a b : ℝ} {w : ℕ → ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hw0 : w 0 = a) (hwK : w K = b) (hmono : ∀ u < K, w u ≤ w (u + 1)) :
    IsIndexedPartition (Set.Icc a b) (subInterval1D w K) := by
  classical
  have hlt_disj : ∀ j₁ j₂ : Fin K, j₁ < j₂ →
      Disjoint (subInterval1D w K j₁) (subInterval1D w K j₂) := fun j₁ j₂ hlt ↦ by
    rw [Set.disjoint_left]; intro x hx₁ hx₂
    have h1lt : (j₁ : ℕ) + 1 < K := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) j₂.isLt
    simp only [subInterval1D_def, h1lt, ↓reduceIte, Set.mem_Ico] at hx₁
    linarith [hx₁.2, (mem_Icc_of_mem_subInterval1D hx₂).1,
      mono_on_breakpoints hmono (Nat.succ_le_of_lt hlt) j₂.isLt.le]
  refine ⟨Set.Subset.antisymm (fun x hx ↦ ?_) (fun x ⟨hax, hxb⟩ ↦ ?_), fun j₁ j₂ hne ↦
    (lt_or_gt_of_ne hne).elim (hlt_disj j₁ j₂) fun hgt ↦ (hlt_disj j₂ j₁ hgt).symm⟩
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx; obtain ⟨hlo, hhi⟩ := mem_Icc_of_mem_subInterval1D hj
    exact ⟨hw0 ▸ (mono_on_breakpoints hmono (Nat.zero_le _) j.isLt.le).trans hlo,
      hhi.trans (hwK ▸ mono_on_breakpoints hmono j.isLt K.le_refl)⟩
  · let Sx : Finset (Fin K) := Finset.univ.filter fun j : Fin K ↦ w j ≤ x
    have hSx_ne : Sx.Nonempty := ⟨⟨0, hK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0 ▸ hax⟩⟩
    let jMax : Fin K := Sx.max' hSx_ne
    have hjMax_le : w jMax ≤ x := (Finset.mem_filter.mp (Finset.max'_mem Sx hSx_ne)).2
    refine Set.mem_iUnion.mpr ⟨jMax, ?_⟩; rw [subInterval1D_def]; split_ifs with hlt
    · refine ⟨hjMax_le, ?_⟩; by_contra hge; push Not at hge
      exact Nat.not_succ_le_self jMax
        (Finset.le_max' Sx ⟨(jMax : ℕ) + 1, hlt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩))
    · have heq : (jMax : ℕ) + 1 = K := Nat.le_antisymm jMax.isLt (Nat.not_lt.mp hlt)
      exact ⟨hjMax_le, by rw [heq, hwK]; exact hxb⟩

/-- Partition of `box1D a b` lifted from `subInterval1D w K`. -/
def breakpointPartition1D (w : ℕ → ℝ) (K : ℕ) : Fin K → Set (Fin 1 → ℝ) :=
  fun j ↦ {s : Fin 1 → ℝ | s 0 ∈ subInterval1D w K j}

/-- Any nondecreasing breakpoint sequence `a = w 0 ≤ ... ≤ w K = b` (`1 ≤ K`) induces an indexed
partition of `box1D a b`. -/
theorem isIndexedPartition_breakpointPartition1D {a b : ℝ} {w : ℕ → ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hw0 : w 0 = a) (hwK : w K = b) (hmono : ∀ u < K, w u ≤ w (u + 1)) :
    IsIndexedPartition (box1D a b) (breakpointPartition1D w K) := by
  obtain ⟨hunion, hdisj⟩ := isIndexedPartition_subInterval1D hK hw0 hwK hmono
  refine ⟨?_, fun j₁ j₂ hne ↦ Set.disjoint_left.mpr fun s hs₁ hs₂ ↦
    Set.disjoint_left.mp (hdisj hne) hs₁ hs₂⟩
  ext s; simp only [Set.mem_iUnion, breakpointPartition1D, Set.mem_ofPred_eq, mem_box1D_iff,
    ← Set.mem_Icc, ← hunion]

/-- Upper bound $t(\mathcal{S}_1, \dots, \mathcal{S}_K) \le \max_u (w_u / w_{u-1})$ for
`breakpointPartition1D w K`. -/
theorem partitionRatio_breakpointPartition1D_le {a : ℝ} (ha : 0 < a) {w : ℕ → ℝ} {K : ℕ}
    [Nonempty (Fin K)] (hw0 : w 0 = a) (hmono : ∀ u < K, w u ≤ w (u + 1)) :
    partitionRatio (breakpointPartition1D w K) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin K ↦ w ((j : ℕ) + 1) / w j) := by
  obtain ⟨j₀⟩ := ‹Nonempty (Fin K)›
  let M := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin K ↦ w ((j : ℕ) + 1) / w j)
  have hw_pos : ∀ j : Fin K, 0 < w j := fun j ↦
    ha.trans_le (hw0 ▸ mono_on_breakpoints hmono (Nat.zero_le _) j.isLt.le)
  have hM_pos : 0 < M :=
    (zero_lt_one.trans_le ((one_le_div (hw_pos j₀)).mpr (hmono j₀ j₀.isLt))).trans_le
      (Finset.le_sup' (fun j : Fin K ↦ w ((j : ℕ) + 1) / w j) (Finset.mem_univ j₀))
  have hb : IsPartitionScalingBound (breakpointPartition1D w K) (fun j _ ↦ w j) M 1 :=
    ⟨hM_pos, zero_lt_one, fun j _ ↦ hw_pos j, fun j s hs i ↦ by
      fin_cases i
      exact (mem_Icc_of_mem_subInterval1D hs).2.trans ((div_le_iff₀ (hw_pos j)).mp
        (Finset.le_sup' (fun u : Fin K ↦ w ((u : ℕ) + 1) / w u) (Finset.mem_univ j))),
     fun j s hs i ↦ by fin_cases i; simpa using (mem_Icc_of_mem_subInterval1D hs).1⟩
  exact (partitionRatio_le_of_isPartitionScalingBound hb).trans_eq (mul_one M)

/-- Logarithmic minimax lower bound $(b / a)^{1 / K} \le \max_{u=1,\dots,K} (w_u / w_{u-1})$ for
any nondecreasing breakpoint sequence from `a > 0` to `b ≥ a`. -/
theorem rpow_le_sup'_breakpoint_ratio {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {K : ℕ} [Nonempty (Fin K)] {w : ℕ → ℝ} (hw0 : w 0 = a) (hwK : w K = b)
    (hmono : ∀ u < K, w u ≤ w (u + 1)) :
    (b / a) ^ ((1 : ℝ) / (K : ℝ)) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin K ↦ w ((j : ℕ) + 1) / w j) := by
  obtain ⟨j₀⟩ := ‹Nonempty (Fin K)›
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j₀.isLt)
  have hw_pos : ∀ u ≤ K, 0 < w u := fun u hu ↦
    ha.trans_le (hw0 ▸ mono_on_breakpoints hmono (Nat.zero_le _) hu)
  let M := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin K ↦ w ((j : ℕ) + 1) / w j)
  have hM_pos : 0 < M :=
    (div_pos (hw_pos ((j₀ : ℕ) + 1) j₀.isLt) (hw_pos j₀ j₀.isLt.le)).trans_le
      (Finset.le_sup' (fun j : Fin K ↦ w ((j : ℕ) + 1) / w j) (Finset.mem_univ j₀))
  have hsum_le : Real.log (b / a) ≤ (K : ℝ) * Real.log M := by
    calc Real.log (b / a)
      _ = ∑ j : Fin K, (Real.log (w ((j : ℕ) + 1)) - Real.log (w j)) := by
          rw [Fin.sum_univ_eq_sum_range (fun u ↦ Real.log (w (u + 1)) - Real.log (w u)) K,
            Finset.sum_range_sub (fun u ↦ Real.log (w u)) K, hwK, hw0,
            Real.log_div (ha.trans_le hab).ne' ha.ne']
      _ = ∑ j : Fin K, Real.log (w ((j : ℕ) + 1) / w j) := Finset.sum_congr rfl fun j _ ↦
            (Real.log_div (hw_pos _ j.isLt).ne' (hw_pos _ j.isLt.le).ne').symm
      _ ≤ ∑ _ : Fin K, Real.log M := Finset.sum_le_sum fun j _ ↦
          Real.log_le_log (div_pos (hw_pos _ j.isLt) (hw_pos _ j.isLt.le))
            (Finset.le_sup' (fun u : Fin K ↦ w ((u : ℕ) + 1) / w u) (Finset.mem_univ j))
      _ = (K : ℝ) * Real.log M := by simp
  change (b / a) ^ ((1 : ℝ) / (K : ℝ)) ≤ M
  rw [Real.rpow_def_of_pos (div_pos (ha.trans_le hab) ha), ← Real.exp_log hM_pos]
  exact Real.exp_le_exp.mpr (by rw [mul_one_div, div_le_iff₀ hK_pos]; linarith)

/-- Geometric breakpoint $w_u = a (b / a)^{u / K}$. -/
noncomputable def geomBreakpoint (a b : ℝ) (K u : ℕ) : ℝ := a * (b / a) ^ ((u : ℝ) / (K : ℝ))

@[simp]
lemma geomBreakpoint_zero (a b : ℝ) (K : ℕ) : geomBreakpoint a b K 0 = a := by simp [geomBreakpoint]

lemma geomBreakpoint_self {a b : ℝ} (ha : 0 < a) {K : ℕ} (hK : 1 ≤ K) :
    geomBreakpoint a b K K = b := by
  rw [geomBreakpoint, div_self (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hK)),
    Real.rpow_one, mul_div_cancel₀ b ha.ne']

lemma geomBreakpoint_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (K u : ℕ) :
    0 < geomBreakpoint a b K u :=
  mul_pos ha (Real.rpow_pos_of_pos (div_pos (ha.trans_le hab) ha) _)

lemma geomBreakpoint_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (K : ℕ) {u v : ℕ} (huv : u ≤ v) :
    geomBreakpoint a b K u ≤ geomBreakpoint a b K v :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ((one_le_div ha).mpr hab)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr huv) (Nat.cast_nonneg K))) ha.le

lemma geomBreakpoint_succ_div {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (K u : ℕ) :
    geomBreakpoint a b K (u + 1) / geomBreakpoint a b K u = (b / a) ^ ((1 : ℝ) / (K : ℝ)) := by
  have hba : 0 < b / a := div_pos (ha.trans_le hab) ha
  have hexp : ((u + 1 : ℕ) : ℝ) / (K : ℝ) = (u : ℝ) / (K : ℝ) + (1 : ℝ) / (K : ℝ) := by
    push_cast; ring
  rw [geomBreakpoint, geomBreakpoint, hexp, Real.rpow_add hba, ← mul_assoc,
    mul_div_cancel_left₀ _ (mul_pos ha (Real.rpow_pos_of_pos hba _)).ne']

/-- Geometric $K$-subinterval partition of `box1D a b`. -/
noncomputable def geomPartition1D (a b : ℝ) (K : ℕ) : Fin K → Set (Fin 1 → ℝ) :=
  breakpointPartition1D (geomBreakpoint a b K) K

/-- `geomPartition1D a b K` is an indexed $K$-partition of `box1D a b`. -/
theorem isIndexedPartition_geomPartition1D {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {K : ℕ} (hK : 1 ≤ K) : IsIndexedPartition (box1D a b) (geomPartition1D a b K) :=
  isIndexedPartition_breakpointPartition1D hK (geomBreakpoint_zero a b K)
    (geomBreakpoint_self ha hK) fun u _ ↦ geomBreakpoint_mono ha hab K (Nat.le_succ u)

/-- Geometric breakpoint partition upper bound
`partitionRatio (geomPartition1D a b K) ≤ (b / a) ^ (1 / K)`. -/
theorem partitionRatio_geomPartition1D_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {K : ℕ} (hK : 1 ≤ K) :
    partitionRatio (geomPartition1D a b K) ≤ (b / a) ^ ((1 : ℝ) / (K : ℝ)) := by
  let _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  exact (partitionRatio_breakpointPartition1D_le ha (geomBreakpoint_zero a b K)
    fun u _ ↦ geomBreakpoint_mono ha hab K (Nat.le_succ u)).trans
    (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ (geomBreakpoint_succ_div ha hab K j).le)

/-- One-dimensional partition approximation upper bound $t_K([a, b]) \le (b / a)^{1 / K}$. -/
theorem optPartitionRatio_box1D_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {K : ℕ} (hK : 1 ≤ K) :
    optPartitionRatio (box1D a b) K ≤ (b / a) ^ ((1 : ℝ) / (K : ℝ)) :=
  (optPartitionRatio_le_of_isIndexedPartition (isIndexedPartition_geomPartition1D ha hab hK)).trans
    (partitionRatio_geomPartition1D_le ha hab hK)

private lemma sub_le_card_mul_of_Icc_subset_biUnion_Icc {ι : Type*}
    (x : ι → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ∀ (n : ℕ) (s : Finset ι), s.card = n → ∀ {A B : ℝ}, A ≤ B →
      Set.Icc A B ⊆ (⋃ j ∈ s, Set.Icc (x j) (x j + L)) → B - A ≤ (n : ℝ) * L := by
  classical
  intro n; induction n with
  | zero =>
    intro s hs A B hAB hsub
    rw [Finset.card_eq_zero.mp hs] at hsub; exact False.elim (by simpa using hsub ⟨le_rfl, hAB⟩)
  | succ m ih =>
    intro s hs A B hAB hsub
    obtain ⟨j₁, hj₁_mem, hj₁_Icc⟩ := Set.mem_iUnion₂.mp (hsub ⟨le_rfl, hAB⟩)
    rcases le_or_gt B (x j₁ + L) with hBA' | hlt
    · calc B - A ≤ (x j₁ + L) - A := by linarith
        _ ≤ 1 * L := by linarith [hj₁_Icc.1]
        _ ≤ ((m + 1 : ℕ) : ℝ) * L :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_pos m) hL
    · have hIoc : Set.Ioc (x j₁ + L) B ⊆ ⋃ j ∈ s.erase j₁, Set.Icc (x j) (x j + L) := fun t ht ↦ by
        obtain ⟨j, hj_mem, hj_Icc⟩ := Set.mem_iUnion₂.mp (hsub ⟨hj₁_Icc.2.trans ht.1.le, ht.2⟩)
        exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr
          ⟨fun heq ↦ by subst heq; linarith [ht.1, hj_Icc.2], hj_mem⟩, hj_Icc⟩
      have hIcc : Set.Icc (x j₁ + L) B ⊆ ⋃ j ∈ s.erase j₁, Set.Icc (x j) (x j + L) :=
        closure_Ioc hlt.ne ▸ ((s.erase j₁).finite_toSet.isClosed_biUnion
          fun _ _ ↦ isClosed_Icc).closure_subset_iff.mpr hIoc
      have hcard : (s.erase j₁).card = m := by
        rw [Finset.card_erase_of_mem hj₁_mem, hs, Nat.add_sub_cancel]
      have hrem := ih (s.erase j₁) hcard hlt.le hIcc
      push_cast; linarith [hj₁_Icc.1]

/-- Universal lower bound $(b / a)^{1 / K} \le t(\mathcal{S}_1, \dots, \mathcal{S}_K)$ for every
indexed $K$-partition of `box1D a b`. -/
theorem rpow_le_partitionRatio_of_box1D {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {K : ℕ} (hK : 1 ≤ K) {part : Fin K → Set (Fin 1 → ℝ)}
    (hpart : IsIndexedPartition (box1D a b) part) :
    (b / a) ^ ((1 : ℝ) / (K : ℝ)) ≤ partitionRatio part := by
  obtain ⟨sTilde₀, α₀, β₀, hb₀⟩ :=
    exists_isPartitionScalingBound_of_subset (isBoundedPosScenarioSet_box1D ha hab) hpart.subset
  refine le_csInf ⟨α₀ * β₀, sTilde₀, α₀, β₀, hb₀, rfl⟩ fun _ ⟨sTilde, α, β, hb, hv⟩ ↦ ?_
  subst hv
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hK))
  have ha_mem : (fun _ : Fin 1 ↦ a) ∈ ⋃ j, part j := by rw [hpart.1]; exact ⟨le_rfl, hab⟩
  obtain ⟨j₁, hj₁⟩ := Set.mem_iUnion.mp ha_mem
  have hr_ge : 1 ≤ α * β := one_le_mul_of_isPartitionScalingBound ⟨j₁, _, hj₁⟩ hb
  have hr_pos : 0 < α * β := zero_lt_one.trans_le hr_ge
  let L := Real.log (α * β); let x : Fin K → ℝ := fun j ↦ Real.log (sTilde j 0 / β)
  have hcov : Set.Icc (Real.log a) (Real.log b) ⊆
      ⋃ j ∈ (Finset.univ : Finset (Fin K)), Set.Icc (x j) (x j + L) := fun y hy ↦ by
    let sy : Fin 1 → ℝ := fun _ ↦ Real.exp y
    have hsy : sy ∈ ⋃ j, part j := by
      rw [hpart.1]
      exact ⟨(Real.exp_log ha) ▸ Real.exp_le_exp.mpr hy.1,
        (Real.exp_log (ha.trans_le hab)) ▸ Real.exp_le_exp.mpr hy.2⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hsy
    have hc_pos : 0 < sTilde j 0 / β := div_pos (hb.2.2.1 j 0) hb.2.1
    have hlo_raw : sTilde j 0 ≤ β * Real.exp y := hb.2.2.2.2 j sy hj 0
    have hhi_raw : Real.exp y ≤ α * sTilde j 0 := hb.2.2.2.1 j sy hj 0
    have hhi_t : Real.exp y ≤ (sTilde j 0 / β) * (α * β) := by
      have heq : (sTilde j 0 / β) * (α * β) = α * sTilde j 0 := by field_simp [hb.2.1.ne']
      linarith
    have hlo_t : sTilde j 0 / β ≤ Real.exp y := (div_le_iff₀ hb.2.1).mpr (by linarith)
    refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, ?_, ?_⟩
    · simpa [x, Real.log_exp] using Real.log_le_log hc_pos hlo_t
    · have hlp := Real.log_mul hc_pos.ne' hr_pos.ne'
      simpa [hlp, Real.log_exp] using Real.log_le_log (Real.exp_pos y) hhi_t
  have hlen := sub_le_card_mul_of_Icc_subset_biUnion_Icc x (Real.log_nonneg hr_ge) K Finset.univ
    (Fintype.card_fin K) (Real.log_le_log ha hab) hcov
  rw [← Real.log_div (ha.trans_le hab).ne' ha.ne'] at hlen
  rw [Real.rpow_def_of_pos (div_pos (ha.trans_le hab) ha), ← Real.exp_log hr_pos]
  exact Real.exp_le_exp.mpr (by rw [mul_one_div, div_le_iff₀ hK_pos]; linarith)

/-- Exact optimal one-dimensional partition ratio $t_K([a, b]) = (b / a)^{1 / K}$. -/
theorem optPartitionRatio_box1D_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {K : ℕ} (hK : 1 ≤ K) :
    optPartitionRatio (box1D a b) K = (b / a) ^ ((1 : ℝ) / (K : ℝ)) :=
  le_antisymm (optPartitionRatio_box1D_le ha hab hK)
    (le_csInf ⟨partitionRatio (geomPartition1D a b K), geomPartition1D a b K,
      isIndexedPartition_geomPartition1D ha hab hK, rfl⟩
      fun _ ⟨_, hpart, hv⟩ ↦ hv ▸ rpow_le_partitionRatio_of_box1D ha hab hK hpart)

/-- Exact evaluation `partitionRatio (geomPartition1D a b K) = (b / a) ^ (1 / K)`. -/
theorem partitionRatio_geomPartition1D_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {K : ℕ} (hK : 1 ≤ K) :
    partitionRatio (geomPartition1D a b K) = (b / a) ^ ((1 : ℝ) / (K : ℝ)) :=
  le_antisymm (partitionRatio_geomPartition1D_le ha hab hK)
    (rpow_le_partitionRatio_of_box1D ha hab hK (isIndexedPartition_geomPartition1D ha hab hK))

end OneDimensionalPartition

/-! ### 3. Multi-Dimensional Hyperrectangle Grid Bound (Theorem 3.3) -/

section HyperrectGrid

/-- Hyperrectangle grid cell indexed by `g : ∀ i : m, Fin (r i)`. -/
noncomputable def hyperrectCell {m : Type*} (S : Set (m → ℝ)) (r : m → ℕ)
    (g : ∀ i : m, Fin (r i)) : Set (m → ℝ) :=
  {s : m → ℝ | ∀ i : m,
    s i ∈ subInterval1D (geomBreakpoint (scenLower S i) (scenUpper S i) (r i)) (r i) (g i)}

lemma hyperrectCell_def {m : Type*} (S : Set (m → ℝ)) (r : m → ℕ) (g : ∀ i : m, Fin (r i)) :
    hyperrectCell S r g = {s : m → ℝ | ∀ i : m,
      s i ∈ subInterval1D (geomBreakpoint (scenLower S i) (scenUpper S i) (r i)) (r i) (g i)} :=
  rfl

/-- Equivalence between product grid indices `∀ i : m, Fin (r i)` and `Fin K` (`K = ∏ i, r i`). -/
noncomputable def gridIndexEquiv {m : Type*} [Fintype m] (r : m → ℕ)
    {K : ℕ} (hK : K = ∏ i, r i) : (∀ i : m, Fin (r i)) ≃ Fin K :=
  Finite.equivFinOfCardEq (by simp [Nat.card_pi, hK])

/-- Explicit $K$-element hyperrectangle grid partition of `S` (`K = ∏ i, r i`). -/
noncomputable def hyperrectGridPartition {m : Type*} [Fintype m]
    (S : Set (m → ℝ)) (r : m → ℕ) {K : ℕ} (hK : K = ∏ i, r i) : Fin K → Set (m → ℝ) :=
  fun k ↦ S ∩ hyperrectCell S r ((gridIndexEquiv r hK).symm k)

lemma hyperrectGridPartition_apply {m : Type*} [Fintype m]
    (S : Set (m → ℝ)) (r : m → ℕ) {K : ℕ} (hK : K = ∏ i, r i) (k : Fin K) :
    hyperrectGridPartition S r hK k =
      (S ∩ hyperrectCell S r ((gridIndexEquiv r hK).symm k)) := rfl

/-- `hyperrectGridPartition S r hK` is an indexed $K$-partition of `S`. -/
theorem isIndexedPartition_hyperrectGridPartition {m : Type*} [Fintype m]
    {S : Set (m → ℝ)} (hS : IsBoundedPosScenarioSet S)
    {r : m → ℕ} (hr : ∀ i, 1 ≤ r i) {K : ℕ} (hK : K = ∏ i, r i) :
    IsIndexedPartition S (hyperrectGridPartition S r hK) := by
  classical
  let e := gridIndexEquiv r hK
  have h1d : ∀ i : m, IsIndexedPartition (Set.Icc (scenLower S i) (scenUpper S i))
      (subInterval1D (geomBreakpoint (scenLower S i) (scenUpper S i) (r i)) (r i)) := fun i ↦
    isIndexedPartition_subInterval1D (hr i) (geomBreakpoint_zero _ _ _)
      (geomBreakpoint_self (hS.scenLower_pos i) (hr i))
      fun u _ ↦ geomBreakpoint_mono (hS.scenLower_pos i) (hS.scenLower_le_scenUpper i) (r i)
        (Nat.le_succ u)
  refine ⟨Set.Subset.antisymm ?_ ?_, fun k₁ k₂ hne ↦ ?_⟩
  · rintro s hs; obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hs
    rw [hyperrectGridPartition_apply] at hk; exact hk.1
  · intro s hs
    choose g hg using fun i : m ↦ Set.mem_iUnion.mp
      (by rw [(h1d i).1]; exact ⟨hS.scenLower_le hs i, hS.le_scenUpper hs i⟩)
    refine Set.mem_iUnion.mpr ⟨e g, ?_⟩
    rw [hyperrectGridPartition_apply]; change s ∈ S ∩ hyperrectCell S r (e.symm (e g))
    rw [e.symm_apply_apply]; exact ⟨hs, hg⟩
  · rw [Function.onFun, Set.disjoint_left]; intro s hs₁ hs₂
    rw [hyperrectGridPartition_apply] at hs₁ hs₂
    have hex_i : ∃ i : m, e.symm k₁ i ≠ e.symm k₂ i := by
      by_contra hall; push Not at hall; exact e.symm.injective.ne hne (funext hall)
    rcases hex_i with ⟨i, hi_ne⟩
    exact Set.disjoint_left.mp ((h1d i).2 hi_ne) (hs₁.2 i) (hs₂.2 i)

/-- Upper bound on `partitionRatio` of `hyperrectGridPartition` in terms of coordinate bound
ratios. -/
theorem partitionRatio_hyperrectGridPartition_le {m : Type*} [Fintype m] [Nonempty m]
    {S : Set (m → ℝ)} (hS : IsBoundedPosScenarioSet S)
    {r : m → ℕ} {K : ℕ} (hK : K = ∏ i, r i) :
    partitionRatio (hyperrectGridPartition S r hK) ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ (scenUpper S i / scenLower S i) ^ ((1 : ℝ) / (r i : ℝ))) := by
  obtain ⟨i₀⟩ := ‹Nonempty m›; let e := gridIndexEquiv r hK
  let M := Finset.univ.sup' Finset.univ_nonempty
    (fun i ↦ (scenUpper S i / scenLower S i) ^ ((1 : ℝ) / (r i : ℝ)))
  have hM_pos : 0 < M :=
    (Real.rpow_pos_of_pos (div_pos (hS.scenUpper_pos i₀) (hS.scenLower_pos i₀)) _).trans_le
      (Finset.le_sup' (fun i ↦ (scenUpper S i / scenLower S i) ^ ((1 : ℝ) / (r i : ℝ)))
        (Finset.mem_univ i₀))
  let sTilde : Fin K → m → ℝ := fun k i ↦
    geomBreakpoint (scenLower S i) (scenUpper S i) (r i) (e.symm k i)
  have hb : IsPartitionScalingBound (hyperrectGridPartition S r hK) sTilde M 1 := by
    refine ⟨hM_pos, zero_lt_one, fun k i ↦
      geomBreakpoint_pos (hS.scenLower_pos i) (hS.scenLower_le_scenUpper i) (r i) _,
      fun k s hs i ↦ ?_, fun k s hs i ↦ ?_⟩ <;> rw [hyperrectGridPartition_apply] at hs
    · have hdiv := geomBreakpoint_succ_div (hS.scenLower_pos i) (hS.scenLower_le_scenUpper i)
        (r i) (e.symm k i)
      have hst_pos : 0 < sTilde k i :=
        geomBreakpoint_pos (hS.scenLower_pos i) (hS.scenLower_le_scenUpper i) (r i) _
      have hi_le := Finset.le_sup'
        (fun l ↦ (scenUpper S l / scenLower S l) ^ ((1 : ℝ) / (r l : ℝ))) (Finset.mem_univ i)
      exact (mem_Icc_of_mem_subInterval1D (hs.2 i)).2.trans
        (((div_eq_iff hst_pos.ne').mp hdiv) ▸ mul_le_mul_of_nonneg_right hi_le hst_pos.le)
    · simpa [sTilde, e] using (mem_Icc_of_mem_subInterval1D (hs.2 i)).1
  exact (partitionRatio_le_of_isPartitionScalingBound hb).trans_eq (mul_one M)

/-- Multi-dimensional partition tradeoff bound
$t_K(\mathcal{S}) \le \max_i (\overline{s}_i / \underline{s}_i)^{1 / r_i}$
when $K = \prod_i r_i$. -/
theorem optPartitionRatio_le_sup'_rpow {m : Type*} [Fintype m] [Nonempty m]
    {S : Set (m → ℝ)} (hS : IsBoundedPosScenarioSet S)
    {r : m → ℕ} (hr : ∀ i, 1 ≤ r i) {K : ℕ} (hK : K = ∏ i, r i) :
    optPartitionRatio S K ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ (scenUpper S i / scenLower S i) ^ ((1 : ℝ) / (r i : ℝ))) :=
  (optPartitionRatio_le_of_isIndexedPartition
    (isIndexedPartition_hyperrectGridPartition hS hr hK)).trans
    (partitionRatio_hyperrectGridPartition_le hS hK)

/-- Connectedness of coordinate projections implies that `(scenLower S i, scenUpper S i)` is
contained in the $i$-th coordinate projection of `S`. -/
theorem Ioo_scenLower_scenUpper_subset_proj_of_isConnected {m : Type*}
    {S : Set (m → ℝ)} (hS : IsBoundedPosScenarioSet S)
    (hconn : ∀ i : m, IsConnected ((fun s ↦ s i) '' S)) (i : m) :
    Set.Ioo (scenLower S i) (scenUpper S i) ⊆ (fun s ↦ s i) '' S :=
  (hconn i).Ioo_csInf_csSup_subset (hS.bddBelow_proj i) (hS.bddAbove_proj i)

/-- For a compact strictly positive scenario set `S` whose coordinate projections are connected,
each coordinate projection equals `[scenLower S i, scenUpper S i]` and
$t_K(\mathcal{S}) \le \max_i (\overline{s}_i / \underline{s}_i)^{1 / r_i}$ for $K = \prod_i r_i$. -/
theorem optPartitionRatio_le_sup'_rpow_of_isConnected_proj {m : Type*} [Fintype m] [Nonempty m]
    {S : Set (m → ℝ)} (hS_comp : IsCompact S) (hS_pos : IsStrictlyPosScenarioSet S)
    (hconn : ∀ i : m, IsConnected ((fun s ↦ s i) '' S))
    {r : m → ℕ} (hr : ∀ i, 1 ≤ r i) {K : ℕ} (hK : K = ∏ i, r i) :
    (∀ i : m, (fun s ↦ s i) '' S = Set.Icc (scenLower S i) (scenUpper S i)) ∧
      optPartitionRatio S K ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ (scenUpper S i / scenLower S i) ^ ((1 : ℝ) / (r i : ℝ))) := by
  obtain ⟨i₀⟩ := ‹Nonempty m›; have hS_ne : S.Nonempty := (hconn i₀).nonempty.of_image
  have hS := isBoundedPosScenarioSet_of_isCompact hS_ne hS_comp hS_pos
  refine ⟨fun i ↦ Set.Subset.antisymm (by rintro _ ⟨s, hs, rfl⟩; exact ⟨hS.scenLower_le hs i,
    hS.le_scenUpper hs i⟩) ?_, optPartitionRatio_le_sup'_rpow hS hr hK⟩
  obtain ⟨xMin, hxMin_mem, hxMin_le⟩ :=
    (hS_comp.image (continuous_apply i)).exists_isLeast (hS_ne.image _)
  obtain ⟨xMax, hxMax_mem, hxMax_ge⟩ :=
    (hS_comp.image (continuous_apply i)).exists_isGreatest (hS_ne.image _)
  rw [show scenLower S i = xMin from IsLeast.csInf_eq ⟨hxMin_mem, hxMin_le⟩,
    show scenUpper S i = xMax from IsGreatest.csSup_eq ⟨hxMax_mem, hxMax_ge⟩]
  exact (hconn i).Icc_subset hxMin_mem hxMax_mem

/-- Exact attainment of the coordinate-grid ratio bound on full hyperrectangles
`S = {s | scenLower S ≤ s ∧ s ≤ scenUpper S}`. -/
theorem partitionRatio_hyperrectGridPartition_eq_of_hyperrect {m : Type*} [Fintype m] [Nonempty m]
    {S : Set (m → ℝ)} (hS : IsBoundedPosScenarioSet S)
    (hrect : S = {s : m → ℝ | scenLower S ≤ s ∧ s ≤ scenUpper S})
    {r : m → ℕ} (hr : ∀ i, 1 ≤ r i) {K : ℕ} (hK : K = ∏ i, r i) :
    partitionRatio (hyperrectGridPartition S r hK) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ (scenUpper S i / scenLower S i) ^ ((1 : ℝ) / (r i : ℝ))) := by
  apply le_antisymm (partitionRatio_hyperrectGridPartition_le hS hK)
  let e := gridIndexEquiv r hK
  let gLast : ∀ i : m, Fin (r i) := fun i ↦ ⟨r i - 1, Nat.sub_lt (hr i) zero_lt_one⟩
  let lLast : m → ℝ := fun i ↦ geomBreakpoint (scenLower S i) (scenUpper S i) (r i) (r i - 1)
  have hl_ge : scenLower S ≤ lLast := fun i ↦ by
    simpa [lLast] using geomBreakpoint_mono (hS.scenLower_pos i) (hS.scenLower_le_scenUpper i)
      (r i) (Nat.zero_le (r i - 1))
  have hl_le : lLast ≤ scenUpper S := fun i ↦
    (geomBreakpoint_mono (hS.scenLower_pos i) (hS.scenLower_le_scenUpper i) (r i)
      (Nat.sub_le (r i) 1)).trans_eq (geomBreakpoint_self (hS.scenLower_pos i) (hr i))
  have hcell_eq : hyperrectGridPartition S r hK (e gLast) = Set.Icc lLast (scenUpper S) := by
    rw [hyperrectGridPartition_apply]
    change S ∩ hyperrectCell S r (e.symm (e gLast)) = Set.Icc lLast (scenUpper S)
    rw [e.symm_apply_apply]; ext s
    have hcell_i : ∀ i : m,
        subInterval1D (geomBreakpoint (scenLower S i) (scenUpper S i) (r i)) (r i) (gLast i) =
          Set.Icc (lLast i) (scenUpper S i) := fun i ↦ by
      have hnot : ¬ ((gLast i : ℕ) + 1 < r i) := by simp [gLast, Nat.sub_add_cancel (hr i)]
      simp only [subInterval1D_def, hnot, ↓reduceIte]; dsimp only [gLast, lLast]
      rw [Nat.sub_add_cancel (hr i), geomBreakpoint_self (hS.scenLower_pos i) (hr i)]
    have hsub_iff : s ∈ hyperrectCell S r gLast ↔ s ∈ Set.Icc lLast (scenUpper S) := by
      simp only [hyperrectCell_def, hcell_i, Set.mem_ofPred_eq, Set.mem_Icc, Pi.le_def]
      exact forall_and
    rw [Set.mem_inter_iff, hsub_iff]
    exact ⟨fun hs ↦ hs.2, fun hs ↦ ⟨hrect ▸ ⟨hl_ge.trans hs.1, hs.2⟩, hs⟩⟩
  have hbps_last : IsBoundedPosScenarioSet (hyperrectGridPartition S r hK (e gLast)) :=
    hcell_eq ▸ isBoundedPosScenarioSet_Icc
      (fun i ↦ (hS.scenLower_pos i).trans_le (hl_ge i)) hl_le
  have hopt_eq : optSingleRatio (hyperrectGridPartition S r hK (e gLast)) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ (scenUpper S i / scenLower S i) ^ ((1 : ℝ) / (r i : ℝ))) := by
    rw [hcell_eq, optSingleRatio_def, scenLower_Icc hl_le, scenUpper_Icc hl_le]
    congr 1; ext i
    calc scenUpper S i / lLast i
      _ = geomBreakpoint (scenLower S i) (scenUpper S i) (r i) (r i - 1 + 1) / lLast i := by
          rw [Nat.sub_add_cancel (hr i), geomBreakpoint_self (hS.scenLower_pos i) (hr i)]
      _ = (scenUpper S i / scenLower S i) ^ ((1 : ℝ) / (r i : ℝ)) :=
          geomBreakpoint_succ_div (hS.scenLower_pos i) (hS.scenLower_le_scenUpper i)
            (r i) (r i - 1)
  exact hopt_eq ▸ optSingleRatio_le_partitionRatio hbps_last
    (exists_isPartitionScalingBound_of_subset hS
      (isIndexedPartition_hyperrectGridPartition hS hr hK).subset)

/-- Specialization of `partitionRatio_hyperrectGridPartition_eq_of_hyperrect` to `Set.Icc l u`. -/
theorem partitionRatio_hyperrectGridPartition_Icc {m : Type*} [Fintype m] [Nonempty m]
    {l u : m → ℝ} (hl : IsStrictlyPosVec l) (hlu : l ≤ u)
    {r : m → ℕ} (hr : ∀ i, 1 ≤ r i) {K : ℕ} (hK : K = ∏ i, r i) :
    partitionRatio (hyperrectGridPartition (Set.Icc l u) r hK) =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (u i / l i) ^ ((1 : ℝ) / (r i : ℝ))) := by
  have hrect : Set.Icc l u =
      {s : m → ℝ | scenLower (Set.Icc l u) ≤ s ∧ s ≤ scenUpper (Set.Icc l u)} := by
    rw [scenLower_Icc hlu, scenUpper_Icc hlu]; rfl
  rw [partitionRatio_hyperrectGridPartition_eq_of_hyperrect (isBoundedPosScenarioSet_Icc hl hlu)
    hrect hr hK, scenLower_Icc hlu, scenUpper_Icc hlu]

end HyperrectGrid

/-! ### 4. Discrete Clustering MINLP, Linearized MIP, and Big-M Exactness -/

section DiscreteClusteringMIP

/-- Binary cluster-assignment matrix `z : κ → J → ℝ` assigning each scenario to a unique cluster
with every cluster nonempty. -/
def IsBinaryClusterAssignment {κ J : Type*} [Fintype κ] [Fintype J] (z : κ → J → ℝ) : Prop :=
  (∀ i j, z i j = 0 ∨ z i j = 1) ∧ (∀ i, ∑ j, z i j = 1) ∧ (∀ j, 1 ≤ ∑ i, z i j)

@[simp, grind =]
lemma isBinaryClusterAssignment_iff {κ J : Type*} [Fintype κ] [Fintype J] {z : κ → J → ℝ} :
    IsBinaryClusterAssignment z ↔
      (∀ i j, z i j = 0 ∨ z i j = 1) ∧ (∀ i, ∑ j, z i j = 1) ∧ (∀ j, 1 ≤ ∑ i, z i j) := Iff.rfl

/-- Cluster family `part j = {i | z i j = 1}` induced by `z : κ → J → ℝ`. -/
def assignedCluster {κ J : Type*} (z : κ → J → ℝ) : J → Set κ := fun j ↦ {i | z i j = 1}

@[simp, grind =]
lemma mem_assignedCluster_iff {κ J : Type*} {z : κ → J → ℝ} {j : J} {i : κ} :
    i ∈ assignedCluster z j ↔ z i j = 1 := Iff.rfl

/-- Binary indicator matrix `z i j = 1_{i ∈ part j}` associated with `part`. -/
noncomputable def partitionIndicator {κ J : Type*} (part : J → Set κ) : κ → J → ℝ :=
  fun i j ↦ (part j).indicator 1 i

@[simp, grind =]
lemma partitionIndicator_apply {κ J : Type*} (part : J → Set κ) (i : κ) (j : J) :
    partitionIndicator part i j = (part j).indicator 1 i := rfl

lemma IsBinaryClusterAssignment.nonneg {κ J : Type*} [Fintype κ] [Fintype J]
    {z : κ → J → ℝ} (hz : IsBinaryClusterAssignment z) (i : κ) (j : J) : 0 ≤ z i j := by
  rcases hz.1 i j with h0 | h1 <;> linarith

/-- Every `IsBinaryClusterAssignment z` induces an indexed partition `assignedCluster z` of
`Set.univ` into nonempty clusters. -/
theorem isIndexedPartition_assignedCluster {κ J : Type*} [Fintype κ] [Fintype J]
    {z : κ → J → ℝ} (hz : IsBinaryClusterAssignment z) :
    IsIndexedPartition Set.univ (assignedCluster z) ∧ ∀ j, (assignedCluster z j).Nonempty := by
  classical
  refine ⟨⟨Set.eq_univ_of_forall fun i ↦ ?_, fun j₁ j₂ hne ↦ ?_⟩, fun j ↦ ?_⟩
  · refine Set.mem_iUnion.mpr ?_; by_contra hnone; push Not at hnone
    have hsum0 : ∑ j, z i j = 0 := Finset.sum_eq_zero fun j _ ↦ (hz.1 i j).resolve_right (hnone j)
    linarith [hz.2.1 i]
  · rw [Function.onFun, Set.disjoint_left]; intro i hi₁ hi₂
    have hpair := Finset.add_le_sum (fun j _ ↦ hz.nonneg i j)
      (Finset.mem_univ j₁) (Finset.mem_univ j₂) hne
    linarith [hz.2.1 i, show z i j₁ = 1 from hi₁, show z i j₂ = 1 from hi₂]
  · by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsum0 : ∑ i, z i j = 0 := Finset.sum_eq_zero fun i _ ↦
      (hz.1 i j).resolve_right fun h1 ↦ (Set.ext_iff.mp hempty i).mp h1
    linarith [hz.2.2 j]

/-- Every indexed partition of `Set.univ` into nonempty clusters induces a valid
`IsBinaryClusterAssignment` via `partitionIndicator`. -/
theorem isBinaryClusterAssignment_partitionIndicator {κ J : Type*} [Fintype κ] [Fintype J]
    {part : J → Set κ} (hpart : IsIndexedPartition Set.univ part)
    (hne : ∀ j, (part j).Nonempty) :
    IsBinaryClusterAssignment (partitionIndicator part) := by
  classical
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · by_cases hi : i ∈ part j <;> [exact Or.inr (by simp [hi]); exact Or.inl (by simp [hi])]
  · obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp (hpart.1.symm ▸ Set.mem_univ i)
    rw [Finset.sum_eq_single j₀]
    · simp [hj₀]
    · intro j _ hjne
      simp [show i ∉ part j from fun hij ↦ Set.disjoint_left.mp (hpart.2 hjne.symm) hj₀ hij]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  · rcases hne j with ⟨i₀, hi₀⟩
    calc (1 : ℝ) = partitionIndicator part i₀ j := by simp [hi₀]
      _ ≤ ∑ i, partitionIndicator part i j :=
          Finset.single_le_sum (fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) i)
            (Finset.mem_univ i₀)

/-- Bijection between `IsBinaryClusterAssignment` and partitions of `Set.univ` into nonempty
clusters. -/
noncomputable def binaryClusterAssignmentEquiv (κ J : Type*) [Fintype κ] [Fintype J] :
    {z : κ → J → ℝ // IsBinaryClusterAssignment z} ≃
      {part : J → Set κ // IsIndexedPartition Set.univ part ∧ ∀ j, (part j).Nonempty} where
  toFun z := ⟨assignedCluster z.1, isIndexedPartition_assignedCluster z.2⟩
  invFun p := ⟨partitionIndicator p.1, isBinaryClusterAssignment_partitionIndicator p.2.1 p.2.2⟩
  left_inv z := by
    ext i j; rcases z.2.1 i j with h0 | h1
    · simp [show i ∉ assignedCluster z.1 j by simp [h0], h0]
    · simp [show i ∈ assignedCluster z.1 j from h1, h1]
  right_inv p := by ext j i; by_cases hi : i ∈ p.1 j <;> simp [hi]

/-- Feasibility predicate for the bilinear discrete scenario-clustering mixed-integer nonlinear
program. -/
def IsClusteringMINLPFeasible {κ m J : Type*} [Fintype κ] [Fintype J]
    (s : κ → m → ℝ) (M α β : ℝ) (sTilde : J → m → ℝ) (z : κ → J → ℝ) : Prop :=
  0 ≤ α ∧ 0 ≤ β ∧ IsBinaryClusterAssignment z ∧
    (∀ i j k, s i k ≤ α * sTilde j k + M * (1 - z i j)) ∧
    (∀ i j k, sTilde j k ≤ β * s i k + M * (1 - z i j))

@[simp, grind =]
lemma isClusteringMINLPFeasible_iff {κ m J : Type*} [Fintype κ] [Fintype J]
    {s : κ → m → ℝ} {M α β : ℝ} {sTilde : J → m → ℝ} {z : κ → J → ℝ} :
    IsClusteringMINLPFeasible s M α β sTilde z ↔
      0 ≤ α ∧ 0 ≤ β ∧ IsBinaryClusterAssignment z ∧
        (∀ i j k, s i k ≤ α * sTilde j k + M * (1 - z i j)) ∧
        (∀ i j k, sTilde j k ≤ β * s i k + M * (1 - z i j)) := Iff.rfl

/-- Exactness of scalar Big-M in `IsClusteringMINLPFeasible` when $M$ upper-bounds all scenario
and representative coordinates and $s, \tilde{s} \ge 0$. -/
theorem isClusteringMINLPFeasible_iff_of_ge_bigM {κ m J : Type*} [Fintype κ] [Fintype J]
    {s : κ → m → ℝ} (hs0 : ∀ i, 0 ≤ s i) {sTilde : J → m → ℝ} (hst0 : ∀ j, 0 ≤ sTilde j)
    {M : ℝ} (hMs : ∀ i k, s i k ≤ M) (hMst : ∀ j k, sTilde j k ≤ M)
    {α β : ℝ} {z : κ → J → ℝ} :
    IsClusteringMINLPFeasible s M α β sTilde z ↔
      0 ≤ α ∧ 0 ≤ β ∧ IsBinaryClusterAssignment z ∧
        ∀ i j, z i j = 1 → s i ≤ α • sTilde j ∧ sTilde j ≤ β • s i := by
  constructor
  · rintro ⟨hα, hβ, hz, hb1, hb2⟩
    refine ⟨hα, hβ, hz, fun i j hz1 ↦ ⟨fun k ↦ ?_, fun k ↦ ?_⟩⟩ <;>
      simp only [Pi.smul_apply, smul_eq_mul]
    · have h := hb1 i j k; rw [hz1] at h; linarith
    · have h := hb2 i j k; rw [hz1] at h; linarith
  · rintro ⟨hα, hβ, hz, hexact⟩
    refine ⟨hα, hβ, hz, fun i j k ↦ ?_, fun i j k ↦ ?_⟩ <;> rcases hz.1 i j with hz0 | hz1
    · rw [hz0]; linarith [hMs i k, mul_nonneg hα (hst0 j k)]
    · have h : s i k ≤ α * sTilde j k := (hexact i j hz1).1 k; rw [hz1]; linarith
    · rw [hz0]; linarith [hMst j k, mul_nonneg hβ (hs0 i k)]
    · have h : sTilde j k ≤ β * s i k := (hexact i j hz1).2 k; rw [hz1]; linarith

/-- Every feasible MINLP solution yields a valid `IsPartitionScalingBound` on the assigned
scenario clusters. -/
theorem isPartitionScalingBound_of_isClusteringMINLPFeasible {κ m J : Type*}
    [Fintype κ] [Nonempty κ] [Nonempty m] [Fintype J]
    {s : κ → m → ℝ} (hs : ∀ i, IsStrictlyPosVec (s i))
    {M α β : ℝ} {sTilde : J → m → ℝ} {z : κ → J → ℝ}
    (hf : IsClusteringMINLPFeasible s M α β sTilde z) :
    IsPartitionScalingBound (fun j ↦ s '' assignedCluster z j) sTilde α β := by
  obtain ⟨i₀⟩ := ‹Nonempty κ›; obtain ⟨k₀⟩ := ‹Nonempty m›
  obtain ⟨hpart, hne⟩ := isIndexedPartition_assignedCluster hf.2.2.1
  have hexact : ∀ i j, z i j = 1 → s i ≤ α • sTilde j ∧ sTilde j ≤ β • s i := fun i j hz1 ↦ by
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul]
    · have h := hf.2.2.2.1 i j k; rw [hz1] at h; linarith
    · have h := hf.2.2.2.2 i j k; rw [hz1] at h; linarith
  have hi₀_mem : i₀ ∈ ⋃ j, assignedCluster z j := by rw [hpart.1]; exact Set.mem_univ i₀
  obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp hi₀_mem
  have hα_pos : 0 < α := hf.1.eq_or_lt.resolve_left fun h0 ↦ by
    have h := (hexact i₀ j₀ hj₀).1 k₀; simp only [ ← h0, Pi.smul_apply, zero_smul] at h
    linarith [hs i₀ k₀]
  have hsTilde_pos : ∀ j, IsStrictlyPosVec (sTilde j) := fun j k ↦ by
    rcases hne j with ⟨i₁, hi₁⟩
    exact pos_of_mul_pos_right ((hs i₁ k).trans_le ((hexact i₁ j hi₁).1 k)) hα_pos.le
  have hβ_pos : 0 < β := hf.2.1.eq_or_lt.resolve_left fun h0 ↦ by
    have h := (hexact i₀ j₀ hj₀).2 k₀; simp only [← h0, Pi.smul_apply, zero_smul] at h
    linarith [hsTilde_pos j₀ k₀]
  refine ⟨hα_pos, hβ_pos, hsTilde_pos, ?_, ?_⟩
  · rintro j _ ⟨i, hi, rfl⟩; exact (hexact i j hi).1
  · rintro j _ ⟨i, hi, rfl⟩; exact (hexact i j hi).2

/-- Feasibility predicate for the linearized discrete scenario-clustering mixed-integer linear
program. -/
def IsClusteringMIPFeasible {κ m J : Type*} [Fintype κ] [Fintype J]
    (s M₁ M₂ : κ → m → ℝ) (t : ℝ) (sTilde : J → m → ℝ) (z : κ → J → ℝ) : Prop :=
  0 ≤ t ∧ IsBinaryClusterAssignment z ∧
    (∀ i j k, t * s i k ≤ sTilde j k + M₁ i k * (1 - z i j)) ∧
    (∀ i j k, sTilde j k ≤ s i k + M₂ i k * (1 - z i j))

@[simp, grind =]
lemma isClusteringMIPFeasible_iff {κ m J : Type*} [Fintype κ] [Fintype J]
    {s M₁ M₂ : κ → m → ℝ} {t : ℝ} {sTilde : J → m → ℝ} {z : κ → J → ℝ} :
    IsClusteringMIPFeasible s M₁ M₂ t sTilde z ↔
      0 ≤ t ∧ IsBinaryClusterAssignment z ∧
        (∀ i j k, t * s i k ≤ sTilde j k + M₁ i k * (1 - z i j)) ∧
        (∀ i j k, sTilde j k ≤ s i k + M₂ i k * (1 - z i j)) := Iff.rfl

/-- First componentwise Big-M matrix $M_{1,ik} = s_{ik}$. -/
def mipBigM1 {κ m : Type*} (s : κ → m → ℝ) : κ → m → ℝ := s

@[simp, grind =]
lemma mipBigM1_apply {κ m : Type*} (s : κ → m → ℝ) (i : κ) (k : m) : mipBigM1 s i k = s i k := rfl

/-- Second componentwise Big-M matrix $M_{2,ik} = \max_{i'} s_{i'k} - s_{ik}$. -/
noncomputable def mipBigM2 {κ m : Type*} [Fintype κ] [Nonempty κ]
    (s : κ → m → ℝ) : κ → m → ℝ :=
  fun i k ↦ Finset.univ.sup' Finset.univ_nonempty (fun i' ↦ s i' k) - s i k

@[simp, grind =]
lemma mipBigM2_apply {κ m : Type*} [Fintype κ] [Nonempty κ]
    (s : κ → m → ℝ) (i : κ) (k : m) :
    mipBigM2 s i k = Finset.univ.sup' Finset.univ_nonempty (fun i' ↦ s i' k) - s i k := rfl

/-- Rescaling equivalence: $(\alpha, \beta, \tilde{s}, z)$ with
$\alpha, \beta > 0$ satisfies $s_i \le \alpha \tilde{s}_j \wedge \tilde{s}_j \le \beta s_i$ on
$z_{ij} = 1$ iff $t := 1 / (\alpha \beta)$ and $\hat{s}_j := (1 / \beta) \tilde{s}_j$ satisfy
$t s_i \le \hat{s}_j \le s_i$ with $1 / t = \alpha \beta$. -/
theorem rescaled_cluster_bounds_iff {κ m J : Type*}
    (s : κ → m → ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (sTilde : J → m → ℝ) (z : κ → J → ℝ) :
    (∀ i j, z i j = 1 → s i ≤ α • sTilde j ∧ sTilde j ≤ β • s i) ↔
      (let t := 1 / (α * β)
       let sHat : J → m → ℝ := fun j ↦ (1 / β) • sTilde j
       0 < t ∧ 1 / t = α * β ∧ ∀ i j, z i j = 1 → t • s i ≤ sHat j ∧ sHat j ≤ s i) := by
  dsimp only; have hαβ : 0 < α * β := mul_pos hα hβ
  constructor
  · intro hexact
    refine ⟨one_div_pos.mpr hαβ, one_div_one_div (α * β), fun i j hz1 ↦ ?_⟩
    obtain ⟨hup, hlo⟩ := hexact i j hz1
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul, one_div_mul_eq_div]
    · rw [div_le_div_iff₀ hαβ hβ]
      have hk : s i k ≤ α * sTilde j k := hup k
      linarith [mul_le_mul_of_nonneg_right hk hβ.le]
    · exact (div_le_iff₀' hβ).mpr (hlo k)
  · rintro ⟨_, _, hhat⟩ i j hz1
    obtain ⟨hlo, hup⟩ := hhat i j hz1
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul]
    · have hk := hlo k; simp only [Pi.smul_apply, smul_eq_mul, one_div_mul_eq_div] at hk
      have hmul := (div_le_div_iff₀ hαβ hβ).mp hk
      have heq : sTilde j k * (α * β) = β * (α * sTilde j k) := by ring
      exact le_of_mul_le_mul_left (by linarith) hβ
    · have hk := hup k; simp only [Pi.smul_apply, smul_eq_mul, one_div_mul_eq_div] at hk
      exact (div_le_iff₀' hβ).mp hk

/-- Exactness of the componentwise Big-M constants `mipBigM1 s` and `mipBigM2 s` in
`IsClusteringMIPFeasible`. -/
theorem isClusteringMIPFeasible_bigM_iff {κ m J : Type*} [Fintype κ] [Nonempty κ] [Fintype J]
    {s : κ → m → ℝ} (hs : ∀ i, IsStrictlyPosVec (s i))
    {t : ℝ} {sHat : J → m → ℝ} {z : κ → J → ℝ} :
    IsClusteringMIPFeasible s (mipBigM1 s) (mipBigM2 s) t sHat z ↔
      0 ≤ t ∧ IsBinaryClusterAssignment z ∧
        ∀ i j, z i j = 1 → t • s i ≤ sHat j ∧ sHat j ≤ s i := by
  constructor
  · rintro ⟨ht0, hz, hb1, hb2⟩
    refine ⟨ht0, hz, fun i j hz1 ↦ ⟨fun k ↦ ?_, fun k ↦ ?_⟩⟩ <;>
      simp only [Pi.smul_apply, smul_eq_mul]
    · have h := hb1 i j k; rw [hz1] at h; linarith
    · have h := hb2 i j k; rw [hz1] at h; linarith
  · rintro ⟨ht0, hz, hexact⟩
    obtain ⟨_, hne⟩ := isIndexedPartition_assignedCluster hz
    refine ⟨ht0, hz, fun i j k ↦ ?_, fun i j k ↦ ?_⟩ <;> rcases hz.1 i j with hz0 | hz1
    · rcases hne j with ⟨i', hi'⟩; obtain ⟨hlo', hhi'⟩ := hexact i' j hi'
      have hsHat_nn : 0 ≤ sHat j k := (mul_nonneg ht0 (hs i' k).le).trans (hlo' k)
      have ht_le_one : t ≤ 1 :=
        le_of_mul_le_mul_right (by simpa using (hlo' k).trans (hhi' k)) (hs i' k)
      have hts_le : t * s i k ≤ s i k := by
        simpa using mul_le_mul_of_nonneg_right ht_le_one (hs i k).le
      rw [hz0, mipBigM1_apply]; linarith
    · have h : t * s i k ≤ sHat j k := (hexact i j hz1).1 k; rw [hz1]; linarith
    · rcases hne j with ⟨i', hi'⟩
      have hhi' : sHat j k ≤ s i' k := (hexact i' j hi').2 k
      rw [hz0, mipBigM2_apply]; linarith [Finset.le_sup' (fun i'' ↦ s i'' k) (Finset.mem_univ i')]
    · have h : sHat j k ≤ s i k := (hexact i j hz1).2 k; rw [hz1]; linarith

/-- Bridge from linearized MIP feasibility (`t > 0`) to `IsPartitionScalingBound` with ratio
$1 / t$. -/
theorem isPartitionScalingBound_of_isClusteringMIPFeasible {κ m J : Type*}
    [Fintype κ] [Nonempty κ] [Fintype J]
    {s : κ → m → ℝ} (hs : ∀ i, IsStrictlyPosVec (s i))
    {t : ℝ} (ht : 0 < t) {sHat : J → m → ℝ} {z : κ → J → ℝ}
    (hf : IsClusteringMIPFeasible s (mipBigM1 s) (mipBigM2 s) t sHat z) :
    IsPartitionScalingBound (fun j ↦ s '' assignedCluster z j) sHat (1 / t) 1 := by
  obtain ⟨_, hz, hexact⟩ := (isClusteringMIPFeasible_bigM_iff hs).mp hf
  obtain ⟨_, hne⟩ := isIndexedPartition_assignedCluster hz
  refine ⟨one_div_pos.mpr ht, zero_lt_one, fun j k ↦ ?_, ?_, ?_⟩
  · rcases hne j with ⟨i', hi'⟩; exact (mul_pos ht (hs i' k)).trans_le ((hexact i' j hi').1 k)
  · rintro j _ ⟨i, hi, rfl⟩ k; simp only [Pi.smul_apply, smul_eq_mul, one_div_mul_eq_div]
    exact (le_div_iff₀' ht).mpr ((hexact i j hi).1 k)
  · rintro j _ ⟨i, hi, rfl⟩ k; simpa using (hexact i j hi).2 k

/-- Joint intended-domain non-vacuity check on $[1, 4] \times [1, 9]$ ($K = 4$, exact ratio $3$)
and a 4-scenario discrete set partitioned into $K = 2$ clusters via the MIP at $t = 1 / 2$. -/
theorem exists_two_dim_partition_and_mip_solution :
    (let l : Fin 2 → ℝ := ![1, 1]
     let u : Fin 2 → ℝ := ![4, 9]
     let r : Fin 2 → ℕ := ![2, 2]
     ∃ hK : 4 = ∏ i, r i,
       IsIndexedPartition (Set.Icc l u) (hyperrectGridPartition (Set.Icc l u) r hK) ∧
       partitionRatio (hyperrectGridPartition (Set.Icc l u) r hK) = 3 ∧
       optPartitionRatio (Set.Icc l u) 4 ≤ 3) ∧
    (let s : Fin 4 → Fin 2 → ℝ := ![![1, 1], ![2, 2], ![4, 3], ![4, 6]]
     let sHat : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![4, 3]]
     let z : Fin 4 → Fin 2 → ℝ := ![![1, 0], ![1, 0], ![0, 1], ![0, 1]]
     (∀ i, IsStrictlyPosVec (s i)) ∧
       IsClusteringMIPFeasible s (mipBigM1 s) (mipBigM2 s) (1 / 2) sHat z) := by
  constructor
  · dsimp only
    have hl : IsStrictlyPosVec (![1, 1] : Fin 2 → ℝ) := fun i ↦ by fin_cases i <;> norm_num
    have hlu : (![1, 1] : Fin 2 → ℝ) ≤ ![4, 9] := fun i ↦ by fin_cases i <;> norm_num
    have hr : ∀ i : Fin 2, 1 ≤ (![2, 2] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> decide
    have hK : 4 = ∏ i : Fin 2, (![2, 2] : Fin 2 → ℕ) i := by rw [Fin.prod_univ_two]; rfl
    have h0 : ((4 : ℝ) / 1) ^ ((1 : ℝ) / (2 : ℕ)) = 2 := by
      rw [div_one, Nat.cast_ofNat, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num)]; norm_num
    have h1 : ((9 : ℝ) / 1) ^ ((1 : ℝ) / (2 : ℕ)) = 3 := by
      rw [div_one, Nat.cast_ofNat, show (9 : ℝ) = 3 ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num)]; norm_num
    have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin 2 ↦ ((![4, 9] : Fin 2 → ℝ) i / (![1, 1] : Fin 2 → ℝ) i) ^
          ((1 : ℝ) / ((![2, 2] : Fin 2 → ℕ) i : ℝ))) = 3 := by
      refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_) ?_
      · fin_cases i <;> dsimp <;> [linarith [h0]; linarith [h1]]
      · have hle := Finset.le_sup'
          (fun i : Fin 2 ↦ ((![4, 9] : Fin 2 → ℝ) i / (![1, 1] : Fin 2 → ℝ) i) ^
            ((1 : ℝ) / ((![2, 2] : Fin 2 → ℕ) i : ℝ))) (Finset.mem_univ 1)
        dsimp at hle; linarith [h1]
    have hbps := isBoundedPosScenarioSet_Icc hl hlu
    exact ⟨hK, isIndexedPartition_hyperrectGridPartition hbps hr hK,
      (partitionRatio_hyperrectGridPartition_Icc hl hlu hr hK).trans hsup,
      (optPartitionRatio_le_sup'_rpow hbps hr hK).trans_eq
        (by rw [scenLower_Icc hlu, scenUpper_Icc hlu]; exact hsup)⟩
  · dsimp only
    let s : Fin 4 → Fin 2 → ℝ := ![![1, 1], ![2, 2], ![4, 3], ![4, 6]]
    let sHat : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![4, 3]]
    let z : Fin 4 → Fin 2 → ℝ := ![![1, 0], ![1, 0], ![0, 1], ![0, 1]]
    have hs : ∀ i, IsStrictlyPosVec (s i) := fun i k ↦ by
      fin_cases i <;> fin_cases k <;> norm_num [s]
    refine ⟨hs, (isClusteringMIPFeasible_bigM_iff hs).mpr ⟨by norm_num,
      ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> dsimp [z] <;> norm_num,
       fun i ↦ by fin_cases i <;> norm_num [Fin.sum_univ_two, z],
       fun j ↦ by fin_cases j <;> norm_num [Fin.sum_univ_four, z]⟩, fun i j hzij ↦ ?_⟩⟩
    fin_cases i <;> fin_cases j <;> norm_num [z] at hzij
    all_goals refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;> fin_cases k <;> norm_num [s, sHat]

end DiscreteClusteringMIP

end Papers.arxiv_2503_11484
