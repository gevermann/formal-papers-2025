module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Manuilov, "Paths in graphs: bounded
   geometry and property A", arXiv:2511.15855, https://arxiv.org/abs/2511.15855. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15855.Defs
public import Papers.arxiv_2511_15855.CoarseGeometry
public import Papers.arxiv_2511_15855.GraphPaths
public import PaperLib.Topology.Coarse.Maps
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Finset.Max

/-!
# Section 4: Path Metric, Hamming Embedding, Hilbert Coarse Embeddability, and Path Tree

This module formalizes Section 4 of V. Manuilov, *Paths in graphs: bounded geometry and
property A* (`arXiv:2511.15855`), under standard Lean axioms:

1. **Hamming space $(\mathbb{Z}/2\mathbb{Z})^E$**: `HammingFinsupp` equipped with the Hamming
   metric `hammingFinsuppDist`.
2. **Symmetric-difference metric on simple paths**: `pathSymmDiffDist`,
   `RootedSimplePath.metricSpace` on $S(\Gamma)$, and `EndpointSimplePath.metricSpace` on
   $P_v(\Gamma)$.
3. **Path coarse union $P(\Gamma) = \bigsqcup_{v \in V(\Gamma)} P_v(\Gamma)$**:
   `PathCoarseUnionData`, `PathSpace`, `PathSpace.metricSpace`, and existence
   `exists_pathCoarseUnionData` for countable connected rooted graphs.
4. **Lemma 6**: `pathIndicator`, `pathIndicator_injective`, `pathIndicator_dist_eq`, and
   `pathIndicator_isometry` embedding $S(\Gamma)$ isometrically into $(\mathbb{Z}/2\mathbb{Z})^E$.
5. **Uniform discreteness**: `isUniformlyDiscrete_rootedSimplePath` and
   `isUniformlyDiscrete_pathSpace`.
6. **Corollary 7**: coarse embeddability of $S(\Gamma)$
   (`rootedSimplePath_coarselyEmbeddable_hilbert`) and $P(\Gamma)$
   (`pathSpace_coarselyEmbeddable_hilbert`) into $\ell_2$ Hilbert spaces.
7. **Remark 9**: the natural tree structure `rootedSimplePathTree` on $S(\Gamma)$
   (`rootedSimplePathTree_isTree`) and unboundedness of its graph metric on pairs at
   symmetric-difference distance $2$ (`rootedSimplePathTree_dist_unbounded_of_symmDiffDist_two`).
-/

public section

namespace Papers.arxiv_2511_15855

open scoped symmDiff ENNReal BigOperators

/-! ## Section 1: Hamming Space $(\mathbb{Z}/2\mathbb{Z})^E$ -/

section HammingFinsuppSection

/-- The space $(\mathbb{Z}/2\mathbb{Z})^E$ of finitely supported functions
$E \to \mathbb{Z}/2\mathbb{Z}$ (Section 4, p. 9). -/
@[ext]
structure HammingFinsupp (E : Type*) where
  /-- Underlying finitely supported map $E \to_0 \mathbb{Z}/2\mathbb{Z}$. -/
  toFinsupp : E →₀ ZMod 2

private lemma zmod2_ne_iff_xor_ne_zero (x y : ZMod 2) :
    x ≠ y ↔ (x ≠ 0 ∧ y = 0) ∨ (x = 0 ∧ y ≠ 0) := by
  revert x y
  decide

private lemma mem_symmDiff_support_iff {E : Type*} [DecidableEq E]
    (a b : HammingFinsupp E) (e : E) :
    e ∈ a.toFinsupp.support ∆ b.toFinsupp.support ↔ a.toFinsupp e ≠ b.toFinsupp e := by
  rw [Finset.mem_symmDiff, Finsupp.mem_support_iff, Finsupp.mem_support_iff,
    zmod2_ne_iff_xor_ne_zero (a.toFinsupp e) (b.toFinsupp e)]
  tauto

/-- The Hamming metric $\rho(a, b) = \sum_{e \in E} |a(e) - b(e)|$ on
$(\mathbb{Z}/2\mathbb{Z})^E$, expressed via the symmetric difference of supports
(Section 4, p. 9). -/
noncomputable def hammingFinsuppDist {E : Type*} (a b : HammingFinsupp E) : ℝ := by
  classical
  exact ((a.toFinsupp.support ∆ b.toFinsupp.support).card : ℝ)

theorem hammingFinsuppDist_def {E : Type*} [DecidableEq E] (a b : HammingFinsupp E) :
    hammingFinsuppDist a b = ((a.toFinsupp.support ∆ b.toFinsupp.support).card : ℝ) := by
  unfold hammingFinsuppDist
  congr 1
  congr 1
  convert rfl

/-- The Hamming distance on $(\mathbb{Z}/2\mathbb{Z})^E$ equals the finite coordinatewise sum
$\sum_{e \in \mathrm{supp}(a) \cup \mathrm{supp}(b)} \mathbf{1}_{a(e) \neq b(e)}$. -/
theorem hammingFinsuppDist_eq_sum {E : Type*} [DecidableEq E] (a b : HammingFinsupp E) :
    hammingFinsuppDist a b =
      ∑ e ∈ a.toFinsupp.support ∪ b.toFinsupp.support,
        if a.toFinsupp e = b.toFinsupp e then (0 : ℝ) else 1 := by
  rw [hammingFinsuppDist_def]
  have hfilter : a.toFinsupp.support ∆ b.toFinsupp.support =
      (a.toFinsupp.support ∪ b.toFinsupp.support).filter
        (fun e ↦ a.toFinsupp e ≠ b.toFinsupp e) := by
    ext e
    rw [mem_symmDiff_support_iff, Finset.mem_filter, Finset.mem_union,
      Finsupp.mem_support_iff, Finsupp.mem_support_iff]
    constructor
    · intro hne
      refine ⟨?_, hne⟩
      by_contra hboth
      push Not at hboth
      exact hne (hboth.1.trans hboth.2.symm)
    · exact fun h ↦ h.2
  rw [hfilter, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases h : a.toFinsupp e = b.toFinsupp e <;> simp [h]

private lemma symmDiff_subset_union_symmDiff {E : Type*} [DecidableEq E]
    (A B C : Finset E) :
    A ∆ C ⊆ (A ∆ B) ∪ (B ∆ C) := by
  intro e he
  rw [Finset.mem_symmDiff] at he
  rw [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_symmDiff]
  by_cases hB : e ∈ B
  · rcases he with ⟨_, hC⟩ | ⟨hC, hA⟩
    · exact Or.inr (Or.inl ⟨hB, hC⟩)
    · exact Or.inl (Or.inr ⟨hB, hA⟩)
  · rcases he with ⟨hA, _⟩ | ⟨hC, _⟩
    · exact Or.inl (Or.inl ⟨hA, hB⟩)
    · exact Or.inr (Or.inr ⟨hC, hB⟩)

/-- Metric space structure on `HammingFinsupp E` given by the Hamming distance `hammingFinsuppDist`
(Section 4, p. 9). -/
noncomputable instance HammingFinsupp.instMetricSpace {E : Type*} :
    MetricSpace (HammingFinsupp E) where
  dist := hammingFinsuppDist
  dist_self a := by
    classical
    simp [hammingFinsuppDist_def]
  dist_comm a b := by
    classical
    rw [hammingFinsuppDist_def, hammingFinsuppDist_def, symmDiff_comm]
  dist_triangle a b c := by
    classical
    rw [hammingFinsuppDist_def, hammingFinsuppDist_def, hammingFinsuppDist_def]
    have hsub := symmDiff_subset_union_symmDiff a.toFinsupp.support b.toFinsupp.support
      c.toFinsupp.support
    have hcard : (a.toFinsupp.support ∆ c.toFinsupp.support).card ≤
        (a.toFinsupp.support ∆ b.toFinsupp.support).card +
          (b.toFinsupp.support ∆ c.toFinsupp.support).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    exact_mod_cast hcard
  eq_of_dist_eq_zero := fun {a b} h ↦ by
    classical
    rw [hammingFinsuppDist_def, Nat.cast_eq_zero, Finset.card_eq_zero] at h
    ext e
    by_contra hne
    have hmem : e ∈ a.toFinsupp.support ∆ b.toFinsupp.support :=
      (mem_symmDiff_support_iff a b e).mpr hne
    rw [h] at hmem
    exact Finset.notMem_empty e hmem

@[simp]
theorem HammingFinsupp.dist_eq {E : Type*} (a b : HammingFinsupp E) :
    dist a b = hammingFinsuppDist a b := by
  rfl

end HammingFinsuppSection

/-! ## Section 2: Symmetric-Difference Metric on $S(\Gamma)$ and $P_v(\Gamma)$ -/

section PathSymmDiffMetric

variable {V E : Type*}

/-- Symmetric-difference cardinality distance $d(A, B) = |A \Delta B|$ on finite edge sets
(Section 4, p. 9). -/
def pathSymmDiffDist [DecidableEq E] (A B : Finset E) : ℝ :=
  ((A ∆ B).card : ℝ)

theorem pathSymmDiffDist_def [DecidableEq E] (A B : Finset E) :
    pathSymmDiffDist A B = ((A ∆ B).card : ℝ) := by
  rfl

@[simp]
theorem pathSymmDiffDist_self [DecidableEq E] (A : Finset E) :
    pathSymmDiffDist A A = 0 := by
  simp [pathSymmDiffDist]

theorem pathSymmDiffDist_comm [DecidableEq E] (A B : Finset E) :
    pathSymmDiffDist A B = pathSymmDiffDist B A := by
  simp [pathSymmDiffDist, symmDiff_comm]

theorem pathSymmDiffDist_nonneg [DecidableEq E] (A B : Finset E) :
    0 ≤ pathSymmDiffDist A B := by
  exact Nat.cast_nonneg _

theorem pathSymmDiffDist_triangle [DecidableEq E] (A B C : Finset E) :
    pathSymmDiffDist A C ≤ pathSymmDiffDist A B + pathSymmDiffDist B C := by
  simp only [pathSymmDiffDist]
  have hcard : (A ∆ C).card ≤ (A ∆ B).card + (B ∆ C).card :=
    (Finset.card_le_card (symmDiff_subset_union_symmDiff A B C)).trans (Finset.card_union_le _ _)
  exact_mod_cast hcard

/-- Symmetric-difference metric $d(\gamma, \delta) = |\gamma \Delta \delta|$ on the space
$S(\Gamma)$ of rooted simple paths (Section 4, p. 9). Defined as an `@[instance_reducible]`
definition rather than a global instance to avoid orphan instances on `Subtype`. -/
@[instance_reducible]
noncomputable def RootedSimplePath.metricSpace [DecidableEq E] (G : Graph V E) (v₀ : V) :
    MetricSpace (RootedSimplePath G v₀) where
  dist γ δ := pathSymmDiffDist γ.edgeFinset δ.edgeFinset
  dist_self γ := pathSymmDiffDist_self γ.edgeFinset
  dist_comm γ δ := pathSymmDiffDist_comm γ.edgeFinset δ.edgeFinset
  dist_triangle γ δ η := pathSymmDiffDist_triangle γ.edgeFinset δ.edgeFinset η.edgeFinset
  eq_of_dist_eq_zero := fun {γ δ} h ↦ by
    rw [pathSymmDiffDist_def, Nat.cast_eq_zero, Finset.card_eq_zero,
      ← Finset.bot_eq_empty, symmDiff_eq_bot] at h
    exact RootedSimplePath.ext_edgeFinset h

@[simp]
theorem RootedSimplePath.dist_eq [DecidableEq E] (G : Graph V E) (v₀ : V)
    (γ δ : RootedSimplePath G v₀) :
    @dist _ (RootedSimplePath.metricSpace G v₀).toDist γ δ =
      ((γ.edgeFinset ∆ δ.edgeFinset).card : ℝ) := by
  rfl

/-- Symmetric-difference metric $d(\gamma, \delta) = |\gamma \Delta \delta|$ on the space
$P_v(\Gamma)$ of simple paths from $v_0$ to $v$ (Section 4, p. 9). Defined as an
`@[instance_reducible]` definition rather than a global instance on `Subtype`. -/
@[instance_reducible]
noncomputable def EndpointSimplePath.metricSpace [DecidableEq E] (G : Graph V E) (v₀ v : V) :
    MetricSpace (EndpointSimplePath G v₀ v) where
  dist γ δ := pathSymmDiffDist γ.edgeFinset δ.edgeFinset
  dist_self γ := pathSymmDiffDist_self γ.edgeFinset
  dist_comm γ δ := pathSymmDiffDist_comm γ.edgeFinset δ.edgeFinset
  dist_triangle γ δ η := pathSymmDiffDist_triangle γ.edgeFinset δ.edgeFinset η.edgeFinset
  eq_of_dist_eq_zero := fun {γ δ} h ↦ by
    rw [pathSymmDiffDist_def, Nat.cast_eq_zero, Finset.card_eq_zero,
      ← Finset.bot_eq_empty, symmDiff_eq_bot] at h
    exact EndpointSimplePath.ext_edgeFinset h

@[simp]
theorem EndpointSimplePath.dist_eq [DecidableEq E] (G : Graph V E) (v₀ v : V)
    (γ δ : EndpointSimplePath G v₀ v) :
    @dist _ (EndpointSimplePath.metricSpace G v₀ v).toDist γ δ =
      ((γ.edgeFinset ∆ δ.edgeFinset).card : ℝ) := by
  rfl

end PathSymmDiffMetric

/-! ## Section 3: Path Coarse Union $P(\Gamma) = \bigsqcup_{v \in V(\Gamma)} P_v(\Gamma)$ -/

section PathCoarseUnion

variable {V E : Type*}

/-- Coarse disjoint union data for the family $\{P_v(\Gamma) : v \in V(\Gamma)\}$
(Section 4, p. 9). -/
abbrev PathCoarseUnionData [DecidableEq E] (G : Graph V E) (v₀ : V) : Type _ :=
  @CoarseDisjointUnionData G.vertexSet
    (fun v ↦ EndpointSimplePath G v₀ v.1)
    (fun v ↦ (EndpointSimplePath.metricSpace G v₀ v.1).toPseudoMetricSpace)

/-- Carrier type of the path coarse union $P(\Gamma) = \bigsqcup_{v \in V(\Gamma)} P_v(\Gamma)$
associated to `D : PathCoarseUnionData G v₀` (Section 4, p. 9). -/
abbrev PathSpace [DecidableEq E] {G : Graph V E} {v₀ : V}
    (D : PathCoarseUnionData G v₀) : Type _ :=
  @CoarseDisjointUnion G.vertexSet
    (fun v ↦ EndpointSimplePath G v₀ v.1)
    (fun v ↦ (EndpointSimplePath.metricSpace G v₀ v.1).toPseudoMetricSpace) D

/-- Metric space structure on the path coarse union $P(\Gamma)$ (Section 4, p. 9). -/
@[instance_reducible]
noncomputable def PathSpace.metricSpace [DecidableEq E] {G : Graph V E} {v₀ : V}
    (D : PathCoarseUnionData G v₀) : MetricSpace (PathSpace D) :=
  @CoarseDisjointUnion.metricSpace G.vertexSet
    (fun v ↦ EndpointSimplePath G v₀ v.1)
    (fun v ↦ EndpointSimplePath.metricSpace G v₀ v.1) D

theorem PathSpace.dist_same [DecidableEq E] {G : Graph V E} {v₀ : V}
    (D : PathCoarseUnionData G v₀) (v : G.vertexSet)
    (γ δ : EndpointSimplePath G v₀ v.1) :
    @dist (PathSpace D) (PathSpace.metricSpace D).toDist ⟨v, γ⟩ ⟨v, δ⟩ =
      ((γ.edgeFinset ∆ δ.edgeFinset).card : ℝ) := by
  let _ : ∀ w : G.vertexSet, MetricSpace (EndpointSimplePath G v₀ w.1) :=
    fun w ↦ EndpointSimplePath.metricSpace G v₀ w.1
  rw [CoarseDisjointUnion.metric_dist_eq D ⟨v, γ⟩ ⟨v, δ⟩,
    coarseDisjointUnionDist_same D v γ δ]
  exact EndpointSimplePath.dist_eq G v₀ v.1 γ δ

theorem PathSpace.dist_ne [DecidableEq E] {G : Graph V E} {v₀ : V}
    (D : PathCoarseUnionData G v₀) {u w : G.vertexSet} (huw : u ≠ w)
    (γ : EndpointSimplePath G v₀ u.1) (δ : EndpointSimplePath G v₀ w.1) :
    @dist (PathSpace D) (PathSpace.metricSpace D).toDist ⟨u, γ⟩ ⟨w, δ⟩ =
      ((γ.edgeFinset ∆ (@CoarseDisjointUnionData.basepoint G.vertexSet
          (fun v ↦ EndpointSimplePath G v₀ v.1)
          (fun v ↦ (EndpointSimplePath.metricSpace G v₀ v.1).toPseudoMetricSpace)
          D u).edgeFinset).card : ℝ) +
        ((δ.edgeFinset ∆ (@CoarseDisjointUnionData.basepoint G.vertexSet
          (fun v ↦ EndpointSimplePath G v₀ v.1)
          (fun v ↦ (EndpointSimplePath.metricSpace G v₀ v.1).toPseudoMetricSpace)
          D w).edgeFinset).card : ℝ) +
        @CoarseDisjointUnionData.sep G.vertexSet
          (fun v ↦ EndpointSimplePath G v₀ v.1)
          (fun v ↦ (EndpointSimplePath.metricSpace G v₀ v.1).toPseudoMetricSpace) D u w := by
  let _ : ∀ v : G.vertexSet, MetricSpace (EndpointSimplePath G v₀ v.1) :=
    fun v ↦ EndpointSimplePath.metricSpace G v₀ v.1
  rw [CoarseDisjointUnion.metric_dist_eq D ⟨u, γ⟩ ⟨w, δ⟩,
    coarseDisjointUnionDist_ne D huw γ δ]
  rfl

/-- Any connected graph with a countable vertex set and root $v_0 \in V(\Gamma)$ admits
coarse disjoint union data for $P(\Gamma) = \bigsqcup_{v \in V(\Gamma)} P_v(\Gamma)$. -/
theorem exists_pathCoarseUnionData [DecidableEq E] {G : Graph V E} {v₀ : V}
    (hconn : G.Connected) (hv₀ : v₀ ∈ G.vertexSet) [Countable G.vertexSet] :
    Nonempty (PathCoarseUnionData G v₀) := by
  classical
  let _ : ∀ v : G.vertexSet, PseudoMetricSpace (EndpointSimplePath G v₀ v.1) :=
    fun v ↦ (EndpointSimplePath.metricSpace G v₀ v.1).toPseudoMetricSpace
  have hbase : ∀ v : G.vertexSet, Nonempty (EndpointSimplePath G v₀ v.1) := by
    intro v
    obtain ⟨p, hp⟩ := (hconn.reachable hv₀ v.2).exists_isPath
    exact ⟨⟨p, hp⟩⟩
  obtain ⟨e, he_inj⟩ := Countable.exists_injective_nat G.vertexSet
  let sep : G.vertexSet → G.vertexSet → ℝ :=
    fun u w ↦ if u = w then 0 else ((e u + e w + 1 : ℕ) : ℝ)
  refine ⟨⟨fun v ↦ Classical.choice (hbase v), sep, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro u
    simp [sep]
  · intro u w
    by_cases h : u = w
    · subst h; simp [sep]
    · have h' : w ≠ u := Ne.symm h
      simp only [sep, h, h', ↓reduceIte]
      push_cast
      ring
  · intro u w
    dsimp only [sep]
    split_ifs
    · exact le_rfl
    · exact Nat.cast_nonneg _
  · intro u w huw
    simp only [sep, huw, ↓reduceIte]
    exact_mod_cast Nat.succ_pos (e u + e w)
  · intro u v w
    by_cases huw : u = w
    · subst huw
      simp only [sep, ↓reduceIte]
      have h1 : (0 : ℝ) ≤ if u = v then 0 else ((e u + e v + 1 : ℕ) : ℝ) := by
        split_ifs <;> positivity
      have h2 : (0 : ℝ) ≤ if v = u then 0 else ((e v + e u + 1 : ℕ) : ℝ) := by
        split_ifs <;> positivity
      linarith
    · by_cases huv : u = v
      · subst huv
        simp [sep, huw]
      · by_cases hvw : v = w
        · subst hvw
          simp [sep, huw]
        · simp only [sep, huw, huv, hvw, ↓reduceIte]
          have hnat : e u + e w + 1 ≤ (e u + e v + 1) + (e v + e w + 1) := by omega
          exact_mod_cast hnat
  · intro M
    let N : ℕ := Nat.floor (max M 0) + 1
    let box : Set (ℕ × ℕ) := ((Finset.range N ×ˢ Finset.range N : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))
    have hbox : box.Finite := Finset.finite_toSet _
    have hinj : Function.Injective (Prod.map e e) := he_inj.prodMap he_inj
    refine (hbox.preimage hinj.injOn).subset ?_
    rintro ⟨u, w⟩ ⟨huw, hle⟩
    simp only [sep, huw, ↓reduceIte] at hle
    have hM0 : ((e u + e w + 1 : ℕ) : ℝ) ≤ max M 0 := hle.trans (le_max_left M 0)
    have hfl : e u + e w + 1 ≤ Nat.floor (max M 0) :=
      Nat.le_floor (by exact_mod_cast hM0)
    simp only [Set.mem_preimage, Prod.map_apply, box, Finset.mem_coe, Finset.mem_product,
      Finset.mem_range, N]
    omega

end PathCoarseUnion

/-! ## Section 4: Lemma 6 — Isometric Embedding into $(\mathbb{Z}/2\mathbb{Z})^E$ -/

section Lemma6

variable {V E : Type*}

/-- The indicator map $f : S(\Gamma) \to (\mathbb{Z}/2\mathbb{Z})^E$ sending a rooted simple path
$\gamma$ to the indicator function of its edge set (Section 4, p. 9). -/
noncomputable def pathIndicator [DecidableEq E] {G : Graph V E} {v₀ : V}
    (γ : RootedSimplePath G v₀) : HammingFinsupp E :=
  ⟨Finsupp.onFinset γ.edgeFinset
    (fun e ↦ if e ∈ γ.edgeFinset then (1 : ZMod 2) else 0)
    (fun e he ↦ by
      by_contra hnot
      exact he (by simp [hnot]))⟩

@[simp]
theorem pathIndicator_apply [DecidableEq E] {G : Graph V E} {v₀ : V}
    (γ : RootedSimplePath G v₀) (e : E) :
    (pathIndicator γ).toFinsupp e = if e ∈ γ.edgeFinset then (1 : ZMod 2) else 0 := by
  rfl

@[simp]
theorem pathIndicator_support [DecidableEq E] {G : Graph V E} {v₀ : V}
    (γ : RootedSimplePath G v₀) :
    (pathIndicator γ).toFinsupp.support = γ.edgeFinset := by
  ext e
  rw [Finsupp.mem_support_iff, pathIndicator_apply]
  by_cases h : e ∈ γ.edgeFinset
  · simp [h]
  · simp [h]

/-- The indicator map $f : S(\Gamma) \to (\mathbb{Z}/2\mathbb{Z})^E$ is injective
(Section 4, p. 9, citing Lemma 2). -/
theorem pathIndicator_injective [DecidableEq E] (G : Graph V E) (v₀ : V) :
    Function.Injective (@pathIndicator V E _ G v₀) := by
  intro γ δ h
  apply RootedSimplePath.ext_edgeFinset
  have hsupp := congrArg (fun x : HammingFinsupp E ↦ x.toFinsupp.support) h
  simpa only [pathIndicator_support] using hsupp

/-- **Lemma 6** (`\label{lem0}`, Section 4, p. 9): the indicator map
$f : S(\Gamma) \to (\mathbb{Z}/2\mathbb{Z})^E$ satisfies
$d(\gamma, \delta) = \rho(f(\gamma), f(\delta))$ for all $\gamma, \delta \in S(\Gamma)$. -/
theorem pathIndicator_dist_eq [DecidableEq E] {G : Graph V E} {v₀ : V}
    (γ δ : RootedSimplePath G v₀) :
    @dist _ (RootedSimplePath.metricSpace G v₀).toDist γ δ =
      dist (pathIndicator γ) (pathIndicator δ) := by
  rw [RootedSimplePath.dist_eq, HammingFinsupp.dist_eq, hammingFinsuppDist_def,
    pathIndicator_support, pathIndicator_support]

/-- **Lemma 6** (`\label{lem0}`, Section 4, p. 9): the indicator map
$f : S(\Gamma) \to (\mathbb{Z}/2\mathbb{Z})^E$ is an isometry. -/
theorem pathIndicator_isometry [DecidableEq E] (G : Graph V E) (v₀ : V) :
    @Isometry _ _ (RootedSimplePath.metricSpace G v₀).toPseudoEMetricSpace
      (inferInstance : PseudoEMetricSpace (HammingFinsupp E)) pathIndicator := by
  let _ : MetricSpace (RootedSimplePath G v₀) := RootedSimplePath.metricSpace G v₀
  exact Isometry.of_dist_eq fun γ δ ↦ (pathIndicator_dist_eq γ δ).symm

end Lemma6

/-! ## Section 5: Uniform Discreteness of $S(\Gamma)$ and $P(\Gamma)$ -/

section UniformDiscreteness

variable {V E : Type*}

/-- The metric space $S(\Gamma)$ is uniformly discrete (Section 4, p. 9). -/
theorem isUniformlyDiscrete_rootedSimplePath [DecidableEq E] (G : Graph V E) (v₀ : V) :
    @IsUniformlyDiscrete (RootedSimplePath G v₀)
      (RootedSimplePath.metricSpace G v₀).toPseudoMetricSpace := by
  let _ : MetricSpace (RootedSimplePath G v₀) := RootedSimplePath.metricSpace G v₀
  refine isUniformlyDiscrete_of_one_le fun γ δ hne ↦ ?_
  change ((γ.edgeFinset ∆ δ.edgeFinset).card : ℝ) ≥ 1
  have hne_fin : γ.edgeFinset ≠ δ.edgeFinset := fun h ↦ hne (RootedSimplePath.ext_edgeFinset h)
  have hcard : 0 < (γ.edgeFinset ∆ δ.edgeFinset).card := by
    rw [Finset.card_pos, Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hne_fin (symmDiff_eq_bot.mp (by rwa [Finset.bot_eq_empty]))
  exact_mod_cast hcard

/-- The path coarse union $P(\Gamma)$ is uniformly discrete (Section 4, p. 9). -/
theorem isUniformlyDiscrete_pathSpace [DecidableEq E] {G : Graph V E} {v₀ : V}
    (D : PathCoarseUnionData G v₀) :
    @IsUniformlyDiscrete (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace := by
  classical
  let _ : ∀ v : G.vertexSet, PseudoMetricSpace (EndpointSimplePath G v₀ v.1) :=
    fun v ↦ (EndpointSimplePath.metricSpace G v₀ v.1).toPseudoMetricSpace
  let _ : MetricSpace (PathSpace D) := PathSpace.metricSpace D
  let S₁ : Set (G.vertexSet × G.vertexSet) :=
    {p : G.vertexSet × G.vertexSet | p.1 ≠ p.2 ∧ D.sep p.1 p.2 ≤ 1}
  have hS₁ : S₁.Finite := D.finite_le 1
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ u w : G.vertexSet, u ≠ w → δ ≤ D.sep u w := by
    by_cases hne : hS₁.toFinset.Nonempty
    · let m := hS₁.toFinset.inf' hne (fun p ↦ D.sep p.1 p.2)
      have hm_pos : 0 < m := by
        rw [Finset.lt_inf'_iff]
        intro p hp
        exact D.sep_pos p.1 p.2 (hS₁.mem_toFinset.mp hp).1
      refine ⟨min 1 m, lt_min zero_lt_one hm_pos, min_le_left _ _, fun u w huw ↦ ?_⟩
      by_cases hle : D.sep u w ≤ 1
      · have hmem : (u, w) ∈ hS₁.toFinset := hS₁.mem_toFinset.mpr ⟨huw, hle⟩
        exact (min_le_right _ _).trans (Finset.inf'_le (fun p ↦ D.sep p.1 p.2) hmem)
      · exact (min_le_left _ _).trans (le_of_not_ge hle)
    · refine ⟨1, zero_lt_one, le_rfl, fun u w huw ↦ ?_⟩
      by_contra hlt
      exact hne ⟨(u, w), hS₁.mem_toFinset.mpr ⟨huw, (lt_of_not_ge hlt).le⟩⟩
  obtain ⟨δ, hδ_pos, hδ_le, hδ_sep⟩ := hδ_ex
  rw [isUniformlyDiscrete_iff]
  refine ⟨δ, hδ_pos, fun a b hab ↦ ?_⟩
  rcases a with ⟨u, γ⟩
  rcases b with ⟨w, η⟩
  by_cases huw : u = w
  · subst huw
    have hne_path : γ ≠ η := fun h ↦ hab (by rw [h])
    have hne_fin : γ.edgeFinset ≠ η.edgeFinset :=
      fun h ↦ hne_path (EndpointSimplePath.ext_edgeFinset h)
    have hcard : 0 < (γ.edgeFinset ∆ η.edgeFinset).card := by
      rw [Finset.card_pos, Finset.nonempty_iff_ne_empty]
      intro hemp
      exact hne_fin (symmDiff_eq_bot.mp (by rwa [Finset.bot_eq_empty]))
    have hone : (1 : ℝ) ≤ ((γ.edgeFinset ∆ η.edgeFinset).card : ℝ) := by exact_mod_cast hcard
    calc
      δ ≤ 1 := hδ_le
      _ ≤ ((γ.edgeFinset ∆ η.edgeFinset).card : ℝ) := hone
      _ = dist (⟨u, γ⟩ : PathSpace D) ⟨u, η⟩ := (PathSpace.dist_same D u γ η).symm
  · have hdist := PathSpace.dist_ne D huw γ η
    have hsep := hδ_sep u w huw
    have h1 : (0 : ℝ) ≤ ((γ.edgeFinset ∆ (D.basepoint u).edgeFinset).card : ℝ) :=
      Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ ((η.edgeFinset ∆ (D.basepoint w).edgeFinset).card : ℝ) :=
      Nat.cast_nonneg _
    change δ ≤ @dist (PathSpace D) (PathSpace.metricSpace D).toDist ⟨u, γ⟩ ⟨w, η⟩
    linarith

end UniformDiscreteness

/-! ## Section 6: Corollary 7 — Coarse Embeddability into a Hilbert Space -/

section Corollary7

variable {V E : Type*}

private lemma memℓp_of_finite_support_real {ι : Type*} {f : ι → ℝ} (hfin : f.support.Finite) :
    Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  exact summable_of_ne_finset_zero (s := hfin.toFinset) fun x hx ↦ by
    have hfx : f x = 0 := by
      by_contra hne
      exact hx (hfin.mem_toFinset.mpr hne)
    simp [hfx]

private lemma lp_norm_sq_eq_finset_sum {ι : Type*} (u : lp (fun _ : ι ↦ ℝ) 2) (F : Finset ι)
    (hsupp : Function.support (fun i : ι ↦ (u : ι → ℝ) i) ⊆ (F : Set ι)) :
    ‖u‖ ^ 2 = ∑ i ∈ F, ((u : ι → ℝ) i) ^ 2 := by
  have hnorm : ‖u‖ = Real.sqrt (∑ i ∈ F, ((u : ι → ℝ) i) ^ 2) := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have htsum : ∑' i : ι, ‖(u : ι → ℝ) i‖ ^ (2 : ℝ≥0∞).toReal =
        ∑ i ∈ F, ((u : ι → ℝ) i) ^ 2 := by
      rw [tsum_eq_sum (s := F)]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Real.norm_eq_abs]
      · intro i hi
        have hui : (u : ι → ℝ) i = 0 := by
          by_contra hne
          exact hi (hsupp hne)
        simp [hui]
    rw [htsum, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]
  rw [hnorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

private lemma lp_dist_sq_eq_finset_sum {ι : Type*} (u v : lp (fun _ : ι ↦ ℝ) 2) (F : Finset ι)
    (hu : Function.support (fun i : ι ↦ (u : ι → ℝ) i) ⊆ (F : Set ι))
    (hv : Function.support (fun i : ι ↦ (v : ι → ℝ) i) ⊆ (F : Set ι)) :
    dist u v ^ 2 = ∑ i ∈ F, ((u : ι → ℝ) i - (v : ι → ℝ) i) ^ 2 := by
  rw [dist_eq_norm]
  have hsub : Function.support (fun i : ι ↦ ((u - v : lp (fun _ : ι ↦ ℝ) 2) : ι → ℝ) i) ⊆
      (F : Set ι) := by
    intro i hi
    have hne : (u : ι → ℝ) i - (v : ι → ℝ) i ≠ 0 := by
      simpa using hi
    by_cases hui : (u : ι → ℝ) i = 0
    · apply hv
      intro hvi
      exact hne (by simp [hui, hvi])
    · exact hu hui
  rw [lp_norm_sq_eq_finset_sum (u - v) F hsub]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Map $S(\Gamma) \to \ell_2(E)$ sending a rooted simple path $\gamma$ to the real indicator
vector of its edge finset (Section 4, Corollary 7, p. 10). -/
noncomputable def rootedSimplePathToL2 [DecidableEq E] {G : Graph V E} {v₀ : V}
    (γ : RootedSimplePath G v₀) : lp (fun _ : E ↦ ℝ) 2 :=
  ⟨fun e ↦ if e ∈ γ.edgeFinset then (1 : ℝ) else 0,
    memℓp_of_finite_support_real <| γ.edgeFinset.finite_toSet.subset fun e he ↦ by
      by_contra hnot
      rw [Finset.mem_coe] at hnot
      exact he (by simp [hnot])⟩

@[simp]
theorem rootedSimplePathToL2_apply [DecidableEq E] {G : Graph V E} {v₀ : V}
    (γ : RootedSimplePath G v₀) (e : E) :
    (rootedSimplePathToL2 γ : E → ℝ) e = if e ∈ γ.edgeFinset then (1 : ℝ) else 0 := by
  rfl

/-- The $\ell_2(E)$ distance between `rootedSimplePathToL2 γ` and `rootedSimplePathToL2 δ` equals
$\sqrt{d(\gamma, \delta)}$ (Section 4, Corollary 7, p. 10). -/
theorem dist_rootedSimplePathToL2 [DecidableEq E] {G : Graph V E} {v₀ : V}
    (γ δ : RootedSimplePath G v₀) :
    dist (rootedSimplePathToL2 γ) (rootedSimplePathToL2 δ) =
      Real.sqrt (@dist _ (RootedSimplePath.metricSpace G v₀).toDist γ δ) := by
  have hsupp_γ : Function.support (fun e ↦ (rootedSimplePathToL2 γ : E → ℝ) e) ⊆
      ((γ.edgeFinset ∪ δ.edgeFinset : Finset E) : Set E) := by
    intro e he
    simp only [Function.mem_support, rootedSimplePathToL2_apply, ne_eq, ite_eq_right_iff,
      one_ne_zero, imp_false, not_not] at he
    exact Finset.mem_coe.mpr (Finset.mem_union_left _ he)
  have hsupp_δ : Function.support (fun e ↦ (rootedSimplePathToL2 δ : E → ℝ) e) ⊆
      ((γ.edgeFinset ∪ δ.edgeFinset : Finset E) : Set E) := by
    intro e he
    simp only [Function.mem_support, rootedSimplePathToL2_apply, ne_eq, ite_eq_right_iff,
      one_ne_zero, imp_false, not_not] at he
    exact Finset.mem_coe.mpr (Finset.mem_union_right _ he)
  have hsq : dist (rootedSimplePathToL2 γ) (rootedSimplePathToL2 δ) ^ 2 =
      ((γ.edgeFinset ∆ δ.edgeFinset).card : ℝ) := by
    rw [lp_dist_sq_eq_finset_sum _ _ (γ.edgeFinset ∪ δ.edgeFinset) hsupp_γ hsupp_δ]
    have hfilter : γ.edgeFinset ∆ δ.edgeFinset =
        (γ.edgeFinset ∪ δ.edgeFinset).filter
          (fun e ↦ (e ∈ γ.edgeFinset) ≠ (e ∈ δ.edgeFinset)) := by
      ext e
      rw [Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_union]
      by_cases h1 : e ∈ γ.edgeFinset <;> by_cases h2 : e ∈ δ.edgeFinset <;> simp [h1, h2]
    rw [hfilter, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [rootedSimplePathToL2_apply]
    by_cases h1 : e ∈ γ.edgeFinset <;> by_cases h2 : e ∈ δ.edgeFinset <;> simp [h1, h2]
  rw [RootedSimplePath.dist_eq, ← hsq, Real.sqrt_sq dist_nonneg]

private lemma isCoarseEmbedding_of_bounds {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y}
    (hupper : ∀ R : ℝ, 0 ≤ R → ∃ S : ℝ, 0 ≤ S ∧
      ∀ x₁ x₂ : X, dist x₁ x₂ ≤ R → dist (f x₁) (f x₂) ≤ S)
    (hlower : ∀ S : ℝ, 0 ≤ S → ∃ R : ℝ, 0 ≤ R ∧
      ∀ x₁ x₂ : X, dist (f x₁) (f x₂) ≤ S → dist x₁ x₂ ≤ R) :
    @CoarseSpace.IsCoarseEmbedding X Y
      (CoarseSpace.ofPseudoMetricSpace X) (CoarseSpace.ofPseudoMetricSpace Y) f := by
  let _ : CoarseSpace X := CoarseSpace.ofPseudoMetricSpace X
  let _ : CoarseSpace Y := CoarseSpace.ofPseudoMetricSpace Y
  rw [CoarseSpace.isCoarseEmbedding_iff]
  refine ⟨CoarseSpace.isBornologous_ofPseudoMetricSpace_iff.mpr hupper, fun F hF ↦ ?_⟩
  rcases CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mp hF with ⟨S, hS, hbd⟩
  obtain ⟨R, hR, hpre⟩ := hlower S hS
  exact CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mpr
    ⟨R, hR, fun p hp ↦ hpre p.1 p.2 (hbd (f p.1, f p.2) hp)⟩

/-- **Corollary 7 (first part)** (Section 4, p. 10): the rooted path space $S(\Gamma)$ coarsely
embeds into the real Hilbert space $\ell_2(E)$. -/
theorem rootedSimplePath_coarselyEmbeddable_hilbert [DecidableEq E] (G : Graph V E) (v₀ : V) :
    @CoarseSpace.IsCoarseEmbedding (RootedSimplePath G v₀) (lp (fun _ : E ↦ ℝ) 2)
      (@CoarseSpace.ofPseudoMetricSpace (RootedSimplePath G v₀)
        (RootedSimplePath.metricSpace G v₀).toPseudoMetricSpace)
      (CoarseSpace.ofPseudoMetricSpace (lp (fun _ : E ↦ ℝ) 2))
      rootedSimplePathToL2 := by
  let _ : MetricSpace (RootedSimplePath G v₀) := RootedSimplePath.metricSpace G v₀
  refine isCoarseEmbedding_of_bounds ?_ ?_
  · intro R hR
    refine ⟨Real.sqrt R, Real.sqrt_nonneg R, fun γ δ hle ↦ ?_⟩
    rw [dist_rootedSimplePathToL2]
    exact Real.sqrt_le_sqrt hle
  · intro S hS
    refine ⟨S ^ 2, sq_nonneg S, fun γ δ hle ↦ ?_⟩
    rw [dist_rootedSimplePathToL2] at hle
    have hsq : Real.sqrt (dist γ δ) ^ 2 ≤ S ^ 2 :=
      sq_le_sq' (by linarith [Real.sqrt_nonneg (dist γ δ)]) hle
    rwa [Real.sq_sqrt dist_nonneg] at hsq

private lemma symmDiff_cancel_right_finset {E : Type*} [DecidableEq E] (A B C : Finset E) :
    (A ∆ C) ∆ (B ∆ C) = A ∆ B := by
  ext e
  simp only [Finset.mem_symmDiff]
  by_cases hA : e ∈ A <;> by_cases hB : e ∈ B <;> by_cases hC : e ∈ C <;> simp [hA, hB, hC]

/-- **Corollary 7 (second part)** (Section 4, p. 10): the path coarse union
$P(\Gamma) = \bigsqcup_{v \in V(\Gamma)} P_v(\Gamma)$ coarsely embeds into a real Hilbert space
(explicitly $\ell_2((V(\Gamma) \times E) \sqcup V(\Gamma))$). -/
theorem pathSpace_coarselyEmbeddable_hilbert [DecidableEq E] {G : Graph V E} {v₀ : V}
    (D : PathCoarseUnionData G v₀) :
    ∃ Φ : PathSpace D → lp (fun _ : (G.vertexSet × E) ⊕ G.vertexSet ↦ ℝ) 2,
      @CoarseSpace.IsCoarseEmbedding (PathSpace D)
        (lp (fun _ : (G.vertexSet × E) ⊕ G.vertexSet ↦ ℝ) 2)
        (@CoarseSpace.ofPseudoMetricSpace (PathSpace D)
          (PathSpace.metricSpace D).toPseudoMetricSpace)
        (CoarseSpace.ofPseudoMetricSpace
          (lp (fun _ : (G.vertexSet × E) ⊕ G.vertexSet ↦ ℝ) 2)) Φ := by
  classical
  let _ : ∀ v : G.vertexSet, PseudoMetricSpace (EndpointSimplePath G v₀ v.1) :=
    fun v ↦ (EndpointSimplePath.metricSpace G v₀ v.1).toPseudoMetricSpace
  let _ : MetricSpace (PathSpace D) := PathSpace.metricSpace D
  by_cases hneV : Nonempty G.vertexSet
  · let u₀ : G.vertexSet := Classical.choice hneV
    let ι := (G.vertexSet × E) ⊕ G.vertexSet
    let suppOf : PathSpace D → Finset ι := fun ⟨v, γ⟩ ↦
      insert (Sum.inr v)
        ((γ.edgeFinset ∆ (D.basepoint v).edgeFinset).image fun e ↦ Sum.inl (v, e))
    let coord : PathSpace D → ι → ℝ := fun ⟨v, γ⟩ idx ↦
      match idx with
      | Sum.inl (u, e) =>
        if u = v ∧ e ∈ γ.edgeFinset ∆ (D.basepoint v).edgeFinset then (1 : ℝ) else 0
      | Sum.inr u =>
        if u = v then Real.sqrt (D.sep v u₀) else 0
    have hsupp_sub : ∀ a : PathSpace D,
        Function.support (coord a) ⊆ (suppOf a : Set ι) := by
      rintro ⟨v, γ⟩ idx hidx
      rw [Function.mem_support] at hidx
      cases idx with
      | inl ue =>
        rcases ue with ⟨u, e⟩
        dsimp only [coord] at hidx
        have hcond : u = v ∧ e ∈ γ.edgeFinset ∆ (D.basepoint v).edgeFinset := by
          by_contra hnot
          exact hidx (by simp [hnot])
        obtain ⟨rfl, hmem⟩ := hcond
        exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hmem))
      | inr u =>
        dsimp only [coord] at hidx
        have huv : u = v := by
          by_contra hnot
          exact hidx (by simp [hnot])
        subst huv
        exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
    let Φ : PathSpace D → lp (fun _ : ι ↦ ℝ) 2 := fun a ↦
      ⟨coord a, memℓp_of_finite_support_real ((suppOf a).finite_toSet.subset (hsupp_sub a))⟩
    have hnorm_sq : ∀ (v : G.vertexSet) (γ : EndpointSimplePath G v₀ v.1),
        ‖Φ ⟨v, γ⟩‖ ^ 2 =
          ((γ.edgeFinset ∆ (D.basepoint v).edgeFinset).card : ℝ) + D.sep v u₀ := by
      intro v γ
      rw [lp_norm_sq_eq_finset_sum (Φ ⟨v, γ⟩) (suppOf ⟨v, γ⟩) (hsupp_sub ⟨v, γ⟩)]
      have hnotmem : Sum.inr v ∉
          ((γ.edgeFinset ∆ (D.basepoint v).edgeFinset).image fun e ↦ Sum.inl (v, e)) := by
        simp
      rw [Finset.sum_insert hnotmem]
      have hinr : (coord ⟨v, γ⟩ (Sum.inr v)) ^ 2 = D.sep v u₀ := by
        simp only [coord, ↓reduceIte, Real.sq_sqrt (D.sep_nonneg v u₀)]
      have hinj : Set.InjOn (fun e : E ↦ (Sum.inl (v, e) : ι))
          ↑(γ.edgeFinset ∆ (D.basepoint v).edgeFinset) :=
        fun _ _ _ _ h ↦ by cases h; rfl
      have hinl : ∑ x ∈ (γ.edgeFinset ∆ (D.basepoint v).edgeFinset).image
            (fun e ↦ (Sum.inl (v, e) : ι)), (coord ⟨v, γ⟩ x) ^ 2 =
          ((γ.edgeFinset ∆ (D.basepoint v).edgeFinset).card : ℝ) := by
        rw [Finset.sum_image hinj]
        have h1 : ∀ e ∈ γ.edgeFinset ∆ (D.basepoint v).edgeFinset,
            (coord ⟨v, γ⟩ (Sum.inl (v, e))) ^ 2 = (1 : ℝ) := fun e he ↦ by
          simp [coord, he]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      change (coord ⟨v, γ⟩ (Sum.inr v)) ^ 2 +
          ∑ x ∈ (γ.edgeFinset ∆ (D.basepoint v).edgeFinset).image
            (fun e ↦ (Sum.inl (v, e) : ι)), (coord ⟨v, γ⟩ x) ^ 2 = _
      linarith
    have hdist_same : ∀ (v : G.vertexSet) (γ δ : EndpointSimplePath G v₀ v.1),
        dist (Φ ⟨v, γ⟩) (Φ ⟨v, δ⟩) ^ 2 = ((γ.edgeFinset ∆ δ.edgeFinset).card : ℝ) := by
      intro v γ δ
      let A := γ.edgeFinset ∆ (D.basepoint v).edgeFinset
      let B := δ.edgeFinset ∆ (D.basepoint v).edgeFinset
      let F : Finset ι := insert (Sum.inr v) ((A ∪ B).image fun e ↦ Sum.inl (v, e))
      have hsubA : Function.support (fun i ↦ (Φ ⟨v, γ⟩ : ι → ℝ) i) ⊆ (F : Set ι) := by
        refine (hsupp_sub ⟨v, γ⟩).trans ?_
        intro x hx
        simp only [suppOf, F, Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hx ⊢
        rcases hx with rfl | ⟨e, he, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨e, Finset.mem_union_left B he, rfl⟩
      have hsubB : Function.support (fun i ↦ (Φ ⟨v, δ⟩ : ι → ℝ) i) ⊆ (F : Set ι) := by
        refine (hsupp_sub ⟨v, δ⟩).trans ?_
        intro x hx
        simp only [suppOf, F, Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hx ⊢
        rcases hx with rfl | ⟨e, he, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨e, Finset.mem_union_right A he, rfl⟩
      rw [lp_dist_sq_eq_finset_sum (Φ ⟨v, γ⟩) (Φ ⟨v, δ⟩) F hsubA hsubB]
      have hnotmem : Sum.inr v ∉ (A ∪ B).image (fun e ↦ (Sum.inl (v, e) : ι)) := by simp
      rw [Finset.sum_insert hnotmem]
      have hzero : ((Φ ⟨v, γ⟩ : ι → ℝ) (Sum.inr v) - (Φ ⟨v, δ⟩ : ι → ℝ) (Sum.inr v)) ^ 2 = 0 := by
        simp [Φ, coord]
      rw [hzero, zero_add]
      have hinj : Set.InjOn (fun e : E ↦ (Sum.inl (v, e) : ι)) ↑(A ∪ B) :=
        fun _ _ _ _ h ↦ by cases h; rfl
      rw [Finset.sum_image hinj]
      have hAB : A ∆ B = γ.edgeFinset ∆ δ.edgeFinset :=
        symmDiff_cancel_right_finset γ.edgeFinset δ.edgeFinset (D.basepoint v).edgeFinset
      have hfilter : A ∆ B = (A ∪ B).filter (fun e ↦ (e ∈ A) ≠ (e ∈ B)) := by
        ext e
        rw [Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_union]
        by_cases h1 : e ∈ A <;> by_cases h2 : e ∈ B <;> simp [h1, h2]
      rw [← hAB, hfilter, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      change (coord ⟨v, γ⟩ (Sum.inl (v, e)) - coord ⟨v, δ⟩ (Sum.inl (v, e))) ^ 2 = _
      simp only [coord, true_and]
      by_cases h1 : e ∈ A <;> by_cases h2 : e ∈ B <;> simp [A, B, h1, h2]
    have hdist_ne : ∀ {v w : G.vertexSet} (_hvw : v ≠ w)
        (γ : EndpointSimplePath G v₀ v.1) (δ : EndpointSimplePath G v₀ w.1),
        dist (Φ ⟨v, γ⟩) (Φ ⟨w, δ⟩) ^ 2 =
          ((γ.edgeFinset ∆ (D.basepoint v).edgeFinset).card : ℝ) +
            ((δ.edgeFinset ∆ (D.basepoint w).edgeFinset).card : ℝ) +
            D.sep v u₀ + D.sep w u₀ := by
      intro v w hvw γ δ
      have hdisj : Disjoint (suppOf ⟨v, γ⟩) (suppOf ⟨w, δ⟩) := by
        rw [Finset.disjoint_left]
        intro x hxv hxw
        simp only [suppOf, Finset.mem_insert, Finset.mem_image] at hxv hxw
        rcases hxv with rfl | ⟨e₁, _, rfl⟩
        · rcases hxw with h | ⟨_, _, h⟩
          · exact hvw (Sum.inr.inj h)
          · cases h
        · rcases hxw with h | ⟨_, _, h⟩
          · cases h
          · exact hvw (Prod.mk.inj (Sum.inl.inj h)).1.symm
      have hsub1 : Function.support (fun i ↦ (Φ ⟨v, γ⟩ : ι → ℝ) i) ⊆
          ((suppOf ⟨v, γ⟩ ∪ suppOf ⟨w, δ⟩ : Finset ι) : Set ι) :=
        (hsupp_sub ⟨v, γ⟩).trans (by exact_mod_cast Finset.subset_union_left)
      have hsub2 : Function.support (fun i ↦ (Φ ⟨w, δ⟩ : ι → ℝ) i) ⊆
          ((suppOf ⟨v, γ⟩ ∪ suppOf ⟨w, δ⟩ : Finset ι) : Set ι) :=
        (hsupp_sub ⟨w, δ⟩).trans (by exact_mod_cast Finset.subset_union_right)
      rw [lp_dist_sq_eq_finset_sum _ _ _ hsub1 hsub2, Finset.sum_union hdisj]
      have hsum1 : ∑ i ∈ suppOf ⟨v, γ⟩, ((Φ ⟨v, γ⟩ : ι → ℝ) i - (Φ ⟨w, δ⟩ : ι → ℝ) i) ^ 2 =
          ‖Φ ⟨v, γ⟩‖ ^ 2 := by
        rw [lp_norm_sq_eq_finset_sum (Φ ⟨v, γ⟩) (suppOf ⟨v, γ⟩) (hsupp_sub ⟨v, γ⟩)]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hzero : (Φ ⟨w, δ⟩ : ι → ℝ) i = 0 := by
          by_contra hne
          exact Finset.disjoint_left.mp hdisj hi (hsupp_sub ⟨w, δ⟩ hne)
        simp [hzero]
      have hsum2 : ∑ i ∈ suppOf ⟨w, δ⟩, ((Φ ⟨v, γ⟩ : ι → ℝ) i - (Φ ⟨w, δ⟩ : ι → ℝ) i) ^ 2 =
          ‖Φ ⟨w, δ⟩‖ ^ 2 := by
        rw [lp_norm_sq_eq_finset_sum (Φ ⟨w, δ⟩) (suppOf ⟨w, δ⟩) (hsupp_sub ⟨w, δ⟩)]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hzero : (Φ ⟨v, γ⟩ : ι → ℝ) i = 0 := by
          by_contra hne
          exact Finset.disjoint_right.mp hdisj hi (hsupp_sub ⟨v, γ⟩ hne)
        simp [hzero]
      rw [hsum1, hsum2, hnorm_sq v γ, hnorm_sq w δ]
      ring
    refine ⟨Φ, isCoarseEmbedding_of_bounds ?_ ?_⟩
    · intro R hR
      let F_R : Set (G.vertexSet × G.vertexSet) :=
        {p : G.vertexSet × G.vertexSet | p.1 ≠ p.2 ∧ D.sep p.1 p.2 ≤ R}
      have hFR : F_R.Finite := D.finite_le R
      let M_R : ℝ :=
        if hne : hFR.toFinset.Nonempty then
          hFR.toFinset.sup' hne (fun p ↦ D.sep p.1 u₀ + D.sep p.2 u₀)
        else 0
      have hMR_nn : 0 ≤ M_R := by
        dsimp only [M_R]
        split_ifs with hne
        · obtain ⟨p, hp⟩ := hne
          have hnn : 0 ≤ D.sep p.1 u₀ + D.sep p.2 u₀ :=
            add_nonneg (D.sep_nonneg p.1 u₀) (D.sep_nonneg p.2 u₀)
          exact hnn.trans (Finset.le_sup' (fun q : G.vertexSet × G.vertexSet ↦
            D.sep q.1 u₀ + D.sep q.2 u₀) hp)
        · exact le_rfl
      refine ⟨Real.sqrt (R + M_R), Real.sqrt_nonneg _, fun a b hab ↦ ?_⟩
      rcases a with ⟨v, γ⟩
      rcases b with ⟨w, δ⟩
      have hsq_le : dist (Φ ⟨v, γ⟩) (Φ ⟨w, δ⟩) ^ 2 ≤ R + M_R := by
        by_cases hvw : v = w
        · subst hvw
          rw [hdist_same v γ δ]
          have hd : ((γ.edgeFinset ∆ δ.edgeFinset).card : ℝ) ≤ R := by
            simpa [PathSpace.dist_same] using hab
          linarith
        · rw [hdist_ne hvw γ δ]
          have hd : ((γ.edgeFinset ∆ (D.basepoint v).edgeFinset).card : ℝ) +
              ((δ.edgeFinset ∆ (D.basepoint w).edgeFinset).card : ℝ) +
              D.sep v w ≤ R := by
            simpa [PathSpace.dist_ne D hvw] using hab
          have hsep_le : D.sep v w ≤ R := by
            have h1 : (0 : ℝ) ≤ ((γ.edgeFinset ∆ (D.basepoint v).edgeFinset).card : ℝ) :=
              Nat.cast_nonneg _
            have h2 : (0 : ℝ) ≤ ((δ.edgeFinset ∆ (D.basepoint w).edgeFinset).card : ℝ) :=
              Nat.cast_nonneg _
            linarith
          have hmem : (v, w) ∈ hFR.toFinset := hFR.mem_toFinset.mpr ⟨hvw, hsep_le⟩
          have hne_fin : hFR.toFinset.Nonempty := ⟨(v, w), hmem⟩
          have hbound : D.sep v u₀ + D.sep w u₀ ≤ M_R := by
            simp only [M_R, hne_fin, ↓reduceDIte]
            exact Finset.le_sup' (fun q : G.vertexSet × G.vertexSet ↦
              D.sep q.1 u₀ + D.sep q.2 u₀) hmem
          linarith [D.sep_nonneg v w]
      exact Real.le_sqrt_of_sq_le hsq_le
    · intro S hS
      refine ⟨S ^ 2, sq_nonneg S, fun a b hle ↦ ?_⟩
      have hsq : dist (Φ a) (Φ b) ^ 2 ≤ S ^ 2 :=
        sq_le_sq' (by linarith [dist_nonneg (x := Φ a) (y := Φ b)]) hle
      rcases a with ⟨v, γ⟩
      rcases b with ⟨w, δ⟩
      by_cases hvw : v = w
      · subst hvw
        rw [hdist_same v γ δ] at hsq
        simpa [PathSpace.dist_same] using hsq
      · rw [hdist_ne hvw γ δ] at hsq
        have htri : D.sep v w ≤ D.sep v u₀ + D.sep w u₀ := by
          rw [D.sep_comm w u₀]
          exact D.sep_triangle v u₀ w
        change @dist (PathSpace D) (PathSpace.metricSpace D).toDist ⟨v, γ⟩ ⟨w, δ⟩ ≤ S ^ 2
        rw [PathSpace.dist_ne D hvw]
        linarith
  · rw [not_nonempty_iff] at hneV
    refine ⟨fun a ↦ (hneV.false a.1).elim, isCoarseEmbedding_of_bounds ?_ ?_⟩
    · intro R _
      exact ⟨0, le_rfl, fun a ↦ (hneV.false a.1).elim⟩
    · intro S _
      exact ⟨0, le_rfl, fun a ↦ (hneV.false a.1).elim⟩

end Corollary7

/-! ## Section 7: Remark 9 — Natural Tree Structure on $S(\Gamma)$ -/

section Remark9

variable {V E : Type*}

/-- Natural graph structure on $S(\Gamma)$ in which two rooted simple paths are adjacent iff
they differ by a single edge of $\Gamma$ (Remark 9, Section 4, p. 10). -/
def rootedSimplePathTree [DecidableEq E] (G : Graph V E) (v₀ : V) :
    SimpleGraph (RootedSimplePath G v₀) where
  Adj γ δ := (γ.edgeFinset ∆ δ.edgeFinset).card = 1
  symm := ⟨fun _ _ h ↦ by rwa [symmDiff_comm]⟩
  loopless := ⟨fun γ h ↦ by simp at h⟩

@[simp]
theorem rootedSimplePathTree_adj [DecidableEq E] (G : Graph V E) (v₀ : V)
    (γ δ : RootedSimplePath G v₀) :
    (rootedSimplePathTree G v₀).Adj γ δ ↔ (γ.edgeFinset ∆ δ.edgeFinset).card = 1 := by
  rfl

private lemma rootedSimplePath_edgeFinset_eq [DecidableEq E] {G : Graph V E} {v₀ : V}
    (γ : RootedSimplePath G v₀) :
    γ.edgeFinset = walkEdgeFinset γ.1.2 := by
  ext e
  simp

private lemma rootedSimplePath_card_edgeFinset [DecidableEq E] {G : Graph V E} {v₀ : V}
    (γ : RootedSimplePath G v₀) :
    γ.edgeFinset.card = γ.1.2.length := by
  rw [rootedSimplePath_edgeFinset_eq, card_walkEdgeFinset_of_isPath γ.2]

private lemma graphWalk_isPath_nil {G : Graph V E} {u : V} :
    (Graph.Walk.nil : G.Walk u u).IsPath :=
  Graph.Walk.isPath_iff_nil.mpr Graph.Walk.nil_nil

/-- The trivial (length-0) rooted simple path at `v₀`. -/
private def rootPath (G : Graph V E) (v₀ : V) : RootedSimplePath G v₀ :=
  ⟨⟨v₀, Graph.Walk.nil⟩, graphWalk_isPath_nil⟩

/-- Drop the last edge from any walk `p : G.Walk u v`, returning a walk from `u` to the
penultimate vertex (or `nil` if `p = nil`). -/
private def walkDropLast {G : Graph V E} :
    ∀ {u v : V}, G.Walk u v → Σ w : V, G.Walk u w
  | u, _, Graph.Walk.nil => ⟨u, Graph.Walk.nil⟩
  | u, _, Graph.Walk.cons _ _ Graph.Walk.nil => ⟨u, Graph.Walk.nil⟩
  | _, _, Graph.Walk.cons e h (Graph.Walk.cons e' h' p) =>
    let r := walkDropLast (Graph.Walk.cons e' h' p)
    ⟨r.1, Graph.Walk.cons e h r.2⟩

private lemma walkDropLast_support_subset {G : Graph V E} {u v : V} (p : G.Walk u v) :
    (walkDropLast p).2.support ⊆ p.support := by
  induction p with
  | nil => exact fun _ hx ↦ hx
  | cons e h p ih =>
    cases p with
    | nil =>
      intro x hx
      simp only [walkDropLast, Graph.Walk.support_cons, Graph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hx ⊢
      exact Or.inl hx
    | cons e' h' q =>
      intro x hx
      rw [walkDropLast, Graph.Walk.support_cons, List.mem_cons] at hx
      rw [Graph.Walk.support_cons, List.mem_cons]
      rcases hx with rfl | hx'
      · exact Or.inl rfl
      · exact Or.inr (ih hx')

private lemma walkDropLast_isPath {G : Graph V E} {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    (walkDropLast p).2.IsPath := by
  induction p with
  | nil => exact graphWalk_isPath_nil
  | cons e h p ih =>
    cases p with
    | nil => exact graphWalk_isPath_nil
    | cons e' h' q =>
      have hp' := (Graph.Walk.isPath_cons e h (Graph.Walk.cons e' h' q)).mp hp
      rw [walkDropLast, Graph.Walk.isPath_cons]
      exact ⟨ih hp'.1, fun hmem ↦ hp'.2 (walkDropLast_support_subset _ hmem)⟩

private lemma walkDropLast_length {G : Graph V E} {u v : V} (p : G.Walk u v) :
    (walkDropLast p).2.length = p.length - 1 := by
  induction p with
  | nil => simp [walkDropLast]
  | cons e h p ih =>
    cases p with
    | nil => simp [walkDropLast]
    | cons e' h' q =>
      simp only [walkDropLast, Graph.Walk.length_cons] at ih ⊢
      omega

private lemma walkDropLast_edges_sublist {G : Graph V E} {u v : V} (p : G.Walk u v) :
    List.Sublist (walkDropLast p).2.edges p.edges := by
  induction p with
  | nil => simp [walkDropLast]
  | cons e h p ih =>
    cases p with
    | nil => simp [walkDropLast]
    | cons e' h' q =>
      simpa [walkDropLast] using List.Sublist.cons_cons e ih

private lemma walkDropLast_edgeFinset_subset [DecidableEq E] {G : Graph V E} {u v : V}
    (p : G.Walk u v) :
    walkEdgeFinset (walkDropLast p).2 ⊆ walkEdgeFinset p := by
  intro e he
  rw [mem_walkEdgeFinset_iff] at he ⊢
  exact (walkDropLast_edges_sublist p).subset he

private lemma card_sdiff_walkDropLast [DecidableEq E] {G : Graph V E} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (hpos : 0 < p.length) :
    (walkEdgeFinset p ∆ walkEdgeFinset (walkDropLast p).2).card = 1 := by
  have hsub : walkEdgeFinset (walkDropLast p).2 ⊆ walkEdgeFinset p :=
    walkDropLast_edgeFinset_subset p
  have hsd : walkEdgeFinset p ∆ walkEdgeFinset (walkDropLast p).2 =
      walkEdgeFinset p \ walkEdgeFinset (walkDropLast p).2 := by
    rw [Finset.symmDiff_def, Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.union_empty]
  rw [hsd, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_walkEdgeFinset_of_isPath hp,
    card_walkEdgeFinset_of_isPath (walkDropLast_isPath hp), walkDropLast_length p]
  omega

/-- Parent of a rooted simple path in $S(\Gamma)$ obtained by deleting its last edge. -/
private def pathParent {G : Graph V E} {v₀ : V} (γ : RootedSimplePath G v₀) :
    RootedSimplePath G v₀ :=
  ⟨walkDropLast γ.1.2, walkDropLast_isPath γ.2⟩

private lemma walk_eq_walkDropLast_of_subset_card_add_one [DecidableEq E] {G : Graph V E}
    {u v₁ v₂ : V} {p : G.Walk u v₁} {q : G.Walk u v₂}
    (hp : p.IsPath) (hq : q.IsPath)
    (hsub : walkEdgeFinset p ⊆ walkEdgeFinset q) (hcard : q.length = p.length + 1) :
    v₁ = (walkDropLast q).1 ∧ p.edges = (walkDropLast q).2.edges := by
  induction p generalizing v₂ with
  | nil =>
    cases q with
    | nil => simp at hcard
    | cons e h q' =>
      cases q' with
      | nil => exact ⟨rfl, rfl⟩
      | cons e' h' q'' => simp at hcard
  | @cons x y z e h p' ih =>
    cases q with
    | nil => simp at hcard
    | @cons _ y' _ e' h' q' =>
      have hp_cons := (Graph.Walk.isPath_cons e h p').mp hp
      have hq_cons := (Graph.Walk.isPath_cons e' h' q').mp hq
      have he_eq : e = e' := by
        by_contra hne
        have hmem : e ∈ walkEdgeFinset (Graph.Walk.cons e' h' q') :=
          hsub (by simp)
        rw [mem_walkEdgeFinset_iff, Graph.Walk.edges_cons, List.mem_cons] at hmem
        have heq' : e ∈ q'.edges := hmem.resolve_left hne
        have hx_mem : x ∈ q'.support := q'.mem_support_of_isLink_of_mem_edges h heq'
        exact hq_cons.2 hx_mem
      subst he_eq
      have hy_eq : y = y' := h.right_unique h'
      subst hy_eq
      have he_not_p' : e ∉ p'.edges := ((Graph.Walk.isTrail_cons e h p').mp hp.isTrail).2
      have hsub' : walkEdgeFinset p' ⊆ walkEdgeFinset q' := by
        intro a ha
        have ha_mem : a ∈ walkEdgeFinset (Graph.Walk.cons e h p') := by
          rw [mem_walkEdgeFinset_iff, Graph.Walk.edges_cons, List.mem_cons]
          exact Or.inr (mem_walkEdgeFinset_iff.mp ha)
        have ha_q := hsub ha_mem
        rw [mem_walkEdgeFinset_iff, Graph.Walk.edges_cons, List.mem_cons] at ha_q
        have hne_a : a ≠ e := fun hEq ↦ he_not_p' (hEq ▸ mem_walkEdgeFinset_iff.mp ha)
        exact mem_walkEdgeFinset_iff.mpr (ha_q.resolve_left hne_a)
      have hcard' : q'.length = p'.length + 1 := by
        simp only [Graph.Walk.length_cons] at hcard
        omega
      cases q' with
      | nil => simp at hcard'
      | cons e'' h'' q'' =>
        obtain ⟨hz, hed⟩ := ih hp_cons.1 hq_cons.1 hsub' hcard'
        exact ⟨hz, by simp [walkDropLast, hed]⟩

private lemma symmDiff_card_eq_one_cases [DecidableEq E] {A B : Finset E}
    (h : (A ∆ B).card = 1) :
    (A ⊆ B ∧ B.card = A.card + 1) ∨ (B ⊆ A ∧ A.card = B.card + 1) := by
  have hsum : (A \ B).card + (B \ A).card = 1 := by
    have hdisj : Disjoint (A \ B) (B \ A) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      exact (Finset.mem_sdiff.mp he1).2 (Finset.mem_sdiff.mp he2).1
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.symmDiff_def]
    exact h
  by_cases h1 : (A \ B).card = 0
  · left
    have hsub : A ⊆ B := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h1)
    have h2 : (B \ A).card = 1 := by omega
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub] at h2
    have hle : A.card ≤ B.card := Finset.card_le_card hsub
    exact ⟨hsub, by omega⟩
  · right
    have h2 : (B \ A).card = 0 := by omega
    have hsub : B ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h2)
    have h3 : (A \ B).card = 1 := by omega
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub] at h3
    have hle : B.card ≤ A.card := Finset.card_le_card hsub
    exact ⟨hsub, by omega⟩

private lemma eq_pathParent_of_adj_of_length_le [DecidableEq E] {G : Graph V E} {v₀ : V}
    {γ δ : RootedSimplePath G v₀}
    (hadj : (rootedSimplePathTree G v₀).Adj γ δ) (hle : γ.1.2.length ≤ δ.1.2.length) :
    γ = pathParent δ := by
  rw [rootedSimplePathTree_adj] at hadj
  rcases symmDiff_card_eq_one_cases hadj with ⟨hsub, hcard⟩ | ⟨hsub, hcard⟩
  · rw [rootedSimplePath_card_edgeFinset δ, rootedSimplePath_card_edgeFinset γ] at hcard
    rw [rootedSimplePath_edgeFinset_eq γ, rootedSimplePath_edgeFinset_eq δ] at hsub
    rcases γ with ⟨⟨v₁, p⟩, hp⟩
    rcases δ with ⟨⟨v₂, q⟩, hq⟩
    obtain ⟨_, hed⟩ := walk_eq_walkDropLast_of_subset_card_add_one hp hq hsub hcard
    apply RootedSimplePath.ext_edgeFinset
    ext e
    simp [RootedSimplePath.mem_edgeFinset_iff, pathParent, hed]
  · rw [rootedSimplePath_card_edgeFinset γ, rootedSimplePath_card_edgeFinset δ] at hcard
    omega

private lemma reachable_rootPath [DecidableEq E] {G : Graph V E} (v₀ : V)
    (γ : RootedSimplePath G v₀) :
    (rootedSimplePathTree G v₀).Reachable γ (rootPath G v₀) := by
  suffices ∀ n : ℕ, ∀ η : RootedSimplePath G v₀, η.1.2.length = n →
      (rootedSimplePathTree G v₀).Reachable η (rootPath G v₀) from
    this γ.1.2.length γ rfl
  intro n
  induction n with
  | zero =>
    intro η hlen
    have hEq : η = rootPath G v₀ := by
      apply RootedSimplePath.ext_edgeFinset
      have hcard : η.edgeFinset.card = 0 := by
        rw [rootedSimplePath_card_edgeFinset η, hlen]
      rw [Finset.card_eq_zero.mp hcard]
      ext e
      simp [rootPath]
    rw [hEq]
  | succ k ih =>
    intro η hlen
    have hpos : 0 < η.1.2.length := by omega
    have hadj : (rootedSimplePathTree G v₀).Adj η (pathParent η) := by
      rw [rootedSimplePathTree_adj, rootedSimplePath_edgeFinset_eq η,
        rootedSimplePath_edgeFinset_eq (pathParent η)]
      exact card_sdiff_walkDropLast η.2 hpos
    have hplen : (pathParent η).1.2.length = k := by
      change (walkDropLast η.1.2).2.length = k
      rw [walkDropLast_length, hlen]
      omega
    exact hadj.reachable.trans (ih (pathParent η) hplen)

private lemma walk_first_ne_last_of_isCycle {W : Type*} {H : SimpleGraph W} {u : W}
    {c : H.Walk u u} (hc : c.IsCycle) :
    ∃ x y : W, x ≠ y ∧ x ∈ c.support ∧ y ∈ c.support ∧ H.Adj u x ∧ H.Adj u y := by
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | @cons _ x _ h₁ p =>
    have hrev_cyc : (SimpleGraph.Walk.cons h₁ p).reverse.IsCycle := hc.reverse
    generalize hrev_eq : (SimpleGraph.Walk.cons h₁ p).reverse = c_rev at hrev_cyc
    cases c_rev with
    | nil => exact absurd rfl hrev_cyc.ne_nil
    | @cons _ y _ h₂ q =>
      have hx_mem : x ∈ (SimpleGraph.Walk.cons h₁ p).support := by simp
      have hy_mem : y ∈ (SimpleGraph.Walk.cons h₁ p).support := by
        have h1 : y ∈ (SimpleGraph.Walk.cons h₂ q).support := by simp
        rw [← hrev_eq, SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
        exact h1
      have hxy : x ≠ y := by
        intro hEq
        have hlen : 3 ≤ (SimpleGraph.Walk.cons h₁ p).length := hc.three_le_length
        have hnodup : (SimpleGraph.Walk.cons h₁ p).edges.Nodup := hc.edges_nodup
        have hedges_rev : (SimpleGraph.Walk.cons h₁ p).edges.reverse =
            s(u, y) :: q.edges := by
          rw [← SimpleGraph.Walk.edges_reverse, hrev_eq, SimpleGraph.Walk.edges_cons]
        have hlast : s(u, y) ∈ (SimpleGraph.Walk.cons h₁ p).edges.reverse := by
          rw [hedges_rev]
          exact List.mem_cons_self
        have hne_nil : p.edges ≠ [] := by
          intro hp0
          have : p.length = 0 := by rw [← SimpleGraph.Walk.length_edges, hp0]; rfl
          simp only [SimpleGraph.Walk.length_cons] at hlen
          omega
        have hmem_p : s(u, y) ∈ p.edges := by
          rw [SimpleGraph.Walk.edges_cons, List.reverse_cons] at hedges_rev
          have hhead := congrArg List.head? hedges_rev
          rw [List.head?_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr hne_nil)] at hhead
          simp only [List.head?_cons] at hhead
          have hmem_rev : s(u, y) ∈ p.edges.reverse := List.mem_of_head? hhead
          exact List.mem_reverse.mp hmem_rev
        rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
        exact hnodup.1 (hEq ▸ hmem_p)
      exact ⟨x, y, hxy, hx_mem, hy_mem, h₁, h₂⟩

/-- **Remark 9 (first part)** (Section 4, p. 10): the natural adjacency relation on $S(\Gamma)$
(two rooted simple paths are adjacent iff their edge sets differ by one edge) makes $S(\Gamma)$
into a tree. -/
theorem rootedSimplePathTree_isTree [DecidableEq E] (G : Graph V E) (v₀ : V) :
    (rootedSimplePathTree G v₀).IsTree := by
  classical
  have _ : Nonempty (RootedSimplePath G v₀) := ⟨rootPath G v₀⟩
  refine ⟨⟨fun γ δ ↦ (reachable_rootPath v₀ γ).trans (reachable_rootPath v₀ δ).symm⟩, ?_⟩
  intro γ c hc
  have hne : c.support.toFinset.Nonempty := ⟨γ, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨δ, hδ_mem, hδ_max⟩ :=
    Finset.exists_max_image c.support.toFinset (fun η : RootedSimplePath G v₀ ↦ η.1.2.length) hne
  have hδ_supp : δ ∈ c.support := List.mem_toFinset.mp hδ_mem
  let c' := c.rotate δ hδ_supp
  have hc' : c'.IsCycle := hc.rotate hδ_supp
  obtain ⟨x, y, hxy, hx_supp, hy_supp, hx_adj, hy_adj⟩ := walk_first_ne_last_of_isCycle hc'
  have hx_c : x ∈ c.support := (c.mem_support_rotate_iff δ hδ_supp).mp hx_supp
  have hy_c : y ∈ c.support := (c.mem_support_rotate_iff δ hδ_supp).mp hy_supp
  have hx_le : x.1.2.length ≤ δ.1.2.length := hδ_max x (List.mem_toFinset.mpr hx_c)
  have hy_le : y.1.2.length ≤ δ.1.2.length := hδ_max y (List.mem_toFinset.mpr hy_c)
  have hx_par : x = pathParent δ := eq_pathParent_of_adj_of_length_le hx_adj.symm hx_le
  have hy_par : y = pathParent δ := eq_pathParent_of_adj_of_length_le hy_adj.symm hy_le
  exact hxy (hx_par.trans hy_par.symm)

private lemma path_firstEdge_eq_of_eq_pathParent {G : Graph V E} {v₀ : V}
    {γ δ : RootedSimplePath G v₀} (h : γ = pathParent δ) (hγ : γ ≠ rootPath G v₀) :
    γ.1.2.edges.head? = δ.1.2.edges.head? := by
  subst h
  rcases δ with ⟨⟨v, p⟩, hp⟩
  cases p with
  | nil => exact absurd rfl hγ
  | cons e h' p' =>
    cases p' with
    | nil =>
      exfalso
      apply hγ
      rfl
    | cons e'' h'' q =>
      simp [pathParent, walkDropLast]

private lemma adj_firstEdge_or_root [DecidableEq E] {G : Graph V E} {v₀ : V}
    {γ δ : RootedSimplePath G v₀} (hadj : (rootedSimplePathTree G v₀).Adj γ δ)
    (hne : γ.1.2.edges.head? ≠ δ.1.2.edges.head?) :
    γ = rootPath G v₀ ∨ δ = rootPath G v₀ := by
  by_cases hle : γ.1.2.length ≤ δ.1.2.length
  · have hpar := eq_pathParent_of_adj_of_length_le hadj hle
    by_cases hγ : γ = rootPath G v₀
    · exact Or.inl hγ
    · exact absurd (path_firstEdge_eq_of_eq_pathParent hpar hγ) hne
  · have hpar := eq_pathParent_of_adj_of_length_le hadj.symm (Nat.le_of_not_ge hle)
    by_cases hδ : δ = rootPath G v₀
    · exact Or.inr hδ
    · exact absurd (path_firstEdge_eq_of_eq_pathParent hpar hδ).symm hne

private lemma rootPath_mem_support_of_firstEdge_ne [DecidableEq E] {G : Graph V E} {v₀ : V}
    {γ δ : RootedSimplePath G v₀} (p : (rootedSimplePathTree G v₀).Walk γ δ)
    (hne : γ.1.2.edges.head? ≠ δ.1.2.edges.head?) :
    rootPath G v₀ ∈ p.support := by
  induction p with
  | nil => exact absurd rfl hne
  | @cons a b c hab q ih =>
    by_cases heq : a.1.2.edges.head? = b.1.2.edges.head?
    · exact List.mem_cons_of_mem a (ih (heq ▸ hne))
    · rcases adj_firstEdge_or_root hab heq with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a q.start_mem_support

private lemma length_le_add_walk_length [DecidableEq E] {G : Graph V E} {v₀ : V}
    {γ δ : RootedSimplePath G v₀} (p : (rootedSimplePathTree G v₀).Walk γ δ) :
    γ.1.2.length ≤ δ.1.2.length + p.length ∧ δ.1.2.length ≤ γ.1.2.length + p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    have hstep : a.1.2.length ≤ b.1.2.length + 1 ∧ b.1.2.length ≤ a.1.2.length + 1 := by
      rw [rootedSimplePathTree_adj] at hab
      rcases symmDiff_card_eq_one_cases hab with ⟨_, hcard⟩ | ⟨_, hcard⟩
      · rw [rootedSimplePath_card_edgeFinset b, rootedSimplePath_card_edgeFinset a] at hcard
        omega
      · rw [rootedSimplePath_card_edgeFinset a, rootedSimplePath_card_edgeFinset b] at hcard
        omega
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- Incidence relation for `doubleEdgeTailGraph k`. -/
private def doubleEdgeTailLink (k : ℕ) (e : Option (Fin (k + 1))) (x y : Fin (k + 2)) : Prop :=
  match e with
  | none => (x = ⟨0, by omega⟩ ∧ y = ⟨1, by omega⟩) ∨
      (x = ⟨1, by omega⟩ ∧ y = ⟨0, by omega⟩)
  | some i => (x = ⟨i.1, by omega⟩ ∧ y = ⟨i.1 + 1, by omega⟩) ∨
      (x = ⟨i.1 + 1, by omega⟩ ∧ y = ⟨i.1, by omega⟩)

/-- The finite loopless connected graph on `Fin (k + 2)` consisting of a double edge (`none` and
`some 0`) between `0` and `1` followed by a path of length `k` (`some 1, ..., some k`). -/
private def doubleEdgeTailGraph (k : ℕ) : Graph (Fin (k + 2)) (Option (Fin (k + 1))) where
  vertexSet := Set.univ
  IsLink := doubleEdgeTailLink k
  edgeSet := Set.univ
  isLink_symm := fun {e} _ ↦ ⟨fun x y h ↦ by
    cases e with
    | none =>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    | some i =>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩⟩
  eq_or_eq_of_isLink_of_isLink := fun {e x y v w} h1 h2 ↦ by
    cases e with
    | none =>
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp
    | some i =>
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp
  edge_mem_iff_exists_isLink := fun e ↦ by
    simp only [Set.mem_univ, true_iff]
    cases e with
    | none => exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩
    | some i => exact ⟨⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩
  left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _

private lemma doubleEdgeTailGraph_isLink_step (k d : ℕ) (hd : d + 1 ≤ k + 1) :
    (doubleEdgeTailGraph k).IsLink (some ⟨k + 1 - (d + 1), by omega⟩)
      ⟨k + 1 - (d + 1), by omega⟩ ⟨k + 1 - d, by omega⟩ :=
  Or.inl ⟨rfl, Fin.ext (by dsimp; omega)⟩

private lemma doubleEdgeTailGraph_loopless (k : ℕ) : (doubleEdgeTailGraph k).Loopless := by
  refine ⟨fun e x h ↦ ?_⟩
  change doubleEdgeTailLink k e x x at h
  cases e with
  | none =>
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [Fin.ext_iff] at h1 h2 <;> omega
  | some i =>
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [Fin.ext_iff] at h1 h2 <;> omega

/-- Structural walk from vertex `k + 1 - d` to vertex `k + 1` along edges
`some (k + 1 - d), ..., some k`. -/
private def tailWalkRev (k : ℕ) :
    ∀ (d : ℕ) (_hd : d ≤ k + 1),
      (doubleEdgeTailGraph k).Walk ⟨k + 1 - d, by omega⟩ ⟨k + 1, by omega⟩
  | 0, _ => Graph.Walk.nil
  | d + 1, hd =>
    Graph.Walk.cons (some ⟨k + 1 - (d + 1), by omega⟩)
      (doubleEdgeTailGraph_isLink_step k d hd) (tailWalkRev k d (by omega))

private lemma tailWalkRev_support_ge (k : ℕ) :
    ∀ (d : ℕ) (hd : d ≤ k + 1) (x : Fin (k + 2)),
      x ∈ (tailWalkRev k d hd).support → k + 1 - d ≤ x.1
  | 0, _, x, hx => by
    simp only [tailWalkRev, Graph.Walk.support_nil, List.mem_singleton] at hx
    subst hx; simp
  | d + 1, hd, x, hx => by
    rw [tailWalkRev, Graph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact le_rfl
    · have := tailWalkRev_support_ge k d (by omega) x hx'; omega

private lemma tailWalkRev_isPath (k : ℕ) :
    ∀ (d : ℕ) (hd : d ≤ k + 1), (tailWalkRev k d hd).IsPath
  | 0, _ => graphWalk_isPath_nil
  | d + 1, hd => by
    rw [tailWalkRev, Graph.Walk.isPath_cons]
    refine ⟨tailWalkRev_isPath k d (by omega), fun hmem ↦ ?_⟩
    have hge := tailWalkRev_support_ge k d (by omega) ⟨k + 1 - (d + 1), by omega⟩ hmem
    dsimp only at hge
    omega

private lemma tailWalkRev_length (k : ℕ) :
    ∀ (d : ℕ) (hd : d ≤ k + 1), (tailWalkRev k d hd).length = d
  | 0, _ => by simp [tailWalkRev]
  | d + 1, hd => by
    rw [tailWalkRev, Graph.Walk.length_cons, tailWalkRev_length k d (by omega)]

private lemma tailWalkRev_edges_mem (k : ℕ) :
    ∀ (d : ℕ) (hd : d ≤ k + 1) (e : Option (Fin (k + 1))),
      e ∈ (tailWalkRev k d hd).edges → ∃ i : Fin (k + 1), e = some i ∧ k + 1 - d ≤ i.1
  | 0, _, _, hmem => by simp [tailWalkRev] at hmem
  | d + 1, hd, e, hmem => by
    rw [tailWalkRev, Graph.Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with rfl | hmem'
    · exact ⟨⟨k + 1 - (d + 1), by omega⟩, rfl, le_rfl⟩
    · obtain ⟨i, rfl, hi⟩ := tailWalkRev_edges_mem k d (by omega) e hmem'
      exact ⟨i, rfl, by omega⟩

private lemma doubleEdgeTailGraph_connected (k : ℕ) : (doubleEdgeTailGraph k).Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨⟨0, by omega⟩, Set.mem_univ _⟩, fun x y _ _ ↦ ?_⟩
  have hreach_top : ∀ z : Fin (k + 2),
      (doubleEdgeTailGraph k).Reachable z ⟨k + 1, by omega⟩ := fun z ↦ by
    have hz : (⟨k + 1 - (k + 1 - z.1), by omega⟩ : Fin (k + 2)) = z :=
      Fin.ext (by dsimp; omega)
    exact ((tailWalkRev k (k + 1 - z.1) (by omega)).copy hz rfl).reachable (Set.mem_univ _)
  exact (hreach_top x).trans (hreach_top y).symm

/-- **Remark 9 (second part)** (Section 4, p. 10): the graph metric of the path tree
`rootedSimplePathTree G v₀` can be arbitrarily large on pairs of paths at symmetric-difference
distance $2$. -/
theorem rootedSimplePathTree_dist_unbounded_of_symmDiffDist_two (k : ℕ) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (G : Graph V E) (_ : G.Loopless) (v₀ : V)
      (γ δ : RootedSimplePath G v₀),
      G.Connected ∧ v₀ ∈ G.vertexSet ∧
      @dist _ (RootedSimplePath.metricSpace G v₀).toDist γ δ = 2 ∧
      2 * (k + 1) ≤ (rootedSimplePathTree G v₀).dist γ δ := by
  let G := doubleEdgeTailGraph k
  have hloop : G.Loopless := doubleEdgeTailGraph_loopless k
  let v₀ : Fin (k + 2) := ⟨0, by omega⟩
  let v₁ : Fin (k + 2) := ⟨1, by omega⟩
  have hv1_eq : (⟨k + 1 - k, by omega⟩ : Fin (k + 2)) = v₁ :=
    Fin.ext (show k + 1 - k = 1 by omega)
  let tail : G.Walk v₁ ⟨k + 1, by omega⟩ := (tailWalkRev k k (by omega)).copy hv1_eq rfl
  have htail_path : tail.IsPath := by simpa [tail] using tailWalkRev_isPath k k (by omega)
  have hv₀_not_tail : v₀ ∉ tail.support := fun hmem ↦ by
    rw [Graph.Walk.support_copy] at hmem
    have := tailWalkRev_support_ge k k (by omega) v₀ hmem; simp [v₀] at this
  have hlink_some : G.IsLink (some ⟨0, by omega⟩) v₀ v₁ := Or.inl ⟨rfl, rfl⟩
  have hlink_none : G.IsLink none v₀ v₁ := Or.inl ⟨rfl, rfl⟩
  let p₁ : G.Walk v₀ ⟨k + 1, by omega⟩ := Graph.Walk.cons (some ⟨0, by omega⟩) hlink_some tail
  let p₂ : G.Walk v₀ ⟨k + 1, by omega⟩ := Graph.Walk.cons none hlink_none tail
  let γ : RootedSimplePath G v₀ :=
    ⟨⟨⟨k + 1, by omega⟩, p₁⟩,
      (Graph.Walk.isPath_cons _ hlink_some tail).mpr ⟨htail_path, hv₀_not_tail⟩⟩
  let δ : RootedSimplePath G v₀ :=
    ⟨⟨⟨k + 1, by omega⟩, p₂⟩,
      (Graph.Walk.isPath_cons _ hlink_none tail).mpr ⟨htail_path, hv₀_not_tail⟩⟩
  have hsome_not_tail : some ⟨0, by omega⟩ ∉ tail.edges := fun hmem ↦ by
    rw [Graph.Walk.edges_copy] at hmem
    obtain ⟨i, hi, hge⟩ := tailWalkRev_edges_mem k k (by omega) _ hmem
    have hi0 : i.1 = 0 := congrArg Fin.val (Option.some.inj hi).symm; omega
  have hnone_not_tail : (none : Option (Fin (k + 1))) ∉ tail.edges := fun hmem ↦ by
    rw [Graph.Walk.edges_copy] at hmem
    obtain ⟨_, hi, _⟩ := tailWalkRev_edges_mem k k (by omega) _ hmem; cases hi
  have hsd : γ.edgeFinset ∆ δ.edgeFinset = {some ⟨0, by omega⟩, none} := by
    ext e
    rw [Finset.mem_symmDiff, RootedSimplePath.mem_edgeFinset_iff,
      RootedSimplePath.mem_edgeFinset_iff, Finset.mem_insert, Finset.mem_singleton]
    simp only [γ, δ, p₁, p₂, Graph.Walk.edges_cons, List.mem_cons]
    constructor
    · rintro (⟨rfl | h, hnot⟩ | ⟨rfl | h, hnot⟩)
      · exact Or.inl rfl
      · exact absurd (Or.inr h) hnot
      · exact Or.inr rfl
      · exact absurd (Or.inr h) hnot
    · rintro (rfl | rfl)
      · exact Or.inl ⟨Or.inl rfl, fun h ↦ h.elim (fun h ↦ by cases h) hsome_not_tail⟩
      · exact Or.inr ⟨Or.inl rfl, fun h ↦ h.elim (fun h ↦ by cases h) hnone_not_tail⟩
  have hdist2 : @dist _ (RootedSimplePath.metricSpace G v₀).toDist γ δ = 2 := by
    rw [RootedSimplePath.dist_eq, hsd, Finset.card_pair (by simp)]; norm_num
  have htree : (rootedSimplePathTree G v₀).IsTree := rootedSimplePathTree_isTree G v₀
  obtain ⟨w, hw_len⟩ := (htree.connected γ δ).exists_walk_length_eq_dist
  have hroot_mem : rootPath G v₀ ∈ w.support :=
    rootPath_mem_support_of_firstEdge_ne w (by simp [γ, δ, p₁, p₂])
  classical
  let w₁ := w.takeUntil (rootPath G v₀) hroot_mem
  let w₂ := w.dropUntil (rootPath G v₀) hroot_mem
  have hw_eq : w₁.length + w₂.length = w.length := by
    rw [← SimpleGraph.Walk.length_append, w.take_spec hroot_mem]
  have hw₁_ge : γ.1.2.length ≤ w₁.length := by
    simpa [rootPath] using (length_le_add_walk_length w₁).1
  have hw₂_ge : δ.1.2.length ≤ w₂.length := by
    simpa [rootPath] using (length_le_add_walk_length w₂).2
  have hγ_len : γ.1.2.length = k + 1 := by
    change (Graph.Walk.cons _ hlink_some tail).length = k + 1
    rw [Graph.Walk.length_cons, Graph.Walk.length_copy, tailWalkRev_length k k (by omega)]
  have hδ_len : δ.1.2.length = k + 1 := by
    change (Graph.Walk.cons _ hlink_none tail).length = k + 1
    rw [Graph.Walk.length_cons, Graph.Walk.length_copy, tailWalkRev_length k k (by omega)]
  exact ⟨Fin (k + 2), Option (Fin (k + 1)), inferInstance, inferInstance, inferInstance,
    G, hloop, v₀, γ, δ, doubleEdgeTailGraph_connected k, Set.mem_univ _, hdist2, by omega⟩

end Remark9

end Papers.arxiv_2511_15855
