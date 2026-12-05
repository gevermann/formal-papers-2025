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

public import Papers.arxiv_2511_15855.CoarseGeometry
public import Papers.arxiv_2511_15855.CycleExtraction
public import Papers.arxiv_2511_15855.CycleSplicing
public import Papers.arxiv_2511_15855.Defs
public import Papers.arxiv_2511_15855.GraphPaths
public import Papers.arxiv_2511_15855.HammingObstacles
public import Papers.arxiv_2511_15855.PathMetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bounded Geometry of Path Spaces and Hamming Cube Extraction (`arXiv:2511.15855`)

Formalization of Section 5 (Theorem 10) and the unbounded-geometry Hamming cube extraction
corollaries supporting Sections 6 and 7 of V. Manuilov, *Paths in graphs: bounded geometry and
property A* (`arXiv:2511.15855`), proved under standard Lean axioms:

1. **Intersecting short cycles**:
   * `cyclesLeIntersecting`: the set of cycles of length at most $n$ intersecting a simple path
     $\gamma \in P_v(\Gamma)$.
2. **Bounded geometry characterization (Theorem 10, degree-free)**:
   * `card_endpointOpenBall_le`: within-component symmetric-difference ball cardinality bound
     $|B_n(\gamma)| \le 2^{mn}$ from at most $m$ intersecting cycles of length at most $n$.
   * `hasBoundedGeometry_pathSpace_of_cyclesLeIntersecting_bounded`: direction $(2) \Rightarrow (1)$
     for any loopless graph.
   * `cyclesLeIntersecting_bounded_of_hasBoundedGeometry`: direction $(1) \Rightarrow (2)$ for any
     loopless graph with controlled cycles (without any vertex-degree bound).
   * `hasBoundedGeometry_pathSpace_iff`: the full equivalence of Theorem 10.
3. **Hamming cube extraction from unbounded geometry**:
   * `card_cycles_through_vertex_le_of_boundedDegree`: explicit bound $(B + 1)^n$ on the number of
     cycles of length at most $n$ passing through a vertex in a loopless graph of maximum degree
     at most $B$.
   * `exists_hammingCube_embeddings_of_not_hasBoundedGeometry_of_boundedDegree`: failure of bounded
     geometry on a uniformly bounded-degree graph with controlled cycles yields uniform
     $(2, n)$-bilipschitz embeddings of all Hamming cubes $(\mathbb{Z}/2\mathbb{Z})^m$ into
     $P(\Gamma)$.
   * `exists_hammingCube_embeddings_of_not_hasBoundedGeometry_of_cactus`: the same Hamming cube
     extraction on any loopless cactus graph without any vertex-degree bound.
-/

public section

namespace Papers.arxiv_2511_15855

open scoped symmDiff ENNReal Graph

variable {V E : Type*}

/-! ## Section 1: Cycles of Length `≤ n` Intersecting a Path -/

section CyclesLeIntersecting

/-- The set of cycles of length at most $n$ in $\Gamma$ that intersect a simple path
$\gamma \in P_v(\Gamma)$ in at least one edge. -/
def cyclesLeIntersecting [DecidableEq E] {G : Graph V E} {v₀ v : V}
    (γ : EndpointSimplePath G v₀ v) (n : ℕ) : Set (Finset E) :=
  {C : Finset E | IsCycleEdgeFinset G C ∧ C.card ≤ n ∧ PathIntersectsCycle γ.edgeFinset C}

/-- Definitional unfolding lemma for `cyclesLeIntersecting`. -/
theorem cyclesLeIntersecting_def [DecidableEq E] {G : Graph V E} {v₀ v : V}
    (γ : EndpointSimplePath G v₀ v) (n : ℕ) :
    cyclesLeIntersecting γ n =
      {C : Finset E | IsCycleEdgeFinset G C ∧ C.card ≤ n ∧ PathIntersectsCycle γ.edgeFinset C} := by
  rfl

/-- Membership characterization for `cyclesLeIntersecting`. -/
@[simp]
theorem mem_cyclesLeIntersecting_iff [DecidableEq E] {G : Graph V E} {v₀ v : V}
    {γ : EndpointSimplePath G v₀ v} {n : ℕ} {C : Finset E} :
    C ∈ cyclesLeIntersecting γ n ↔
      IsCycleEdgeFinset G C ∧ C.card ≤ n ∧ PathIntersectsCycle γ.edgeFinset C := by
  rfl

end CyclesLeIntersecting

/-! ## Section 2: General Cardinality Helpers for Finite Unions -/

section FiniteUnionHelpers

private lemma finite_and_ncard_le_of_subset_biUnion {α β : Type*}
    {S : Set α} {I : Set β} {F : β → Set α} {M : ℕ}
    (hI : I.Finite) (hsub : S ⊆ ⋃ i ∈ I, F i)
    (hF : ∀ i ∈ I, (F i).Finite ∧ (F i).ncard ≤ M) :
    S.Finite ∧ S.ncard ≤ I.ncard * M := by
  classical
  have hU_fin : (⋃ i ∈ I, F i).Finite := hI.biUnion (fun i hi ↦ (hF i hi).1)
  refine ⟨hU_fin.subset hsub, ?_⟩
  have hncard_sub : S.ncard ≤ (⋃ i ∈ I, F i).ncard := Set.ncard_le_ncard hsub hU_fin
  have hU_eq : (⋃ i ∈ I, F i) = (hI.toFinset.biUnion (fun i ↦
      if hi : i ∈ I then (hF i hi).1.toFinset else ∅) : Set α) := by
    ext x
    simp only [Set.mem_iUnion, Finset.coe_biUnion, Finset.mem_coe, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨i, hi, hx⟩
      refine ⟨i, hi, ?_⟩
      simp only [dite_eq_left hi, Set.Finite.mem_toFinset]
      exact hx
    · rintro ⟨i, hi, hx⟩
      simp only [dite_eq_left hi, Set.Finite.mem_toFinset] at hx
      exact ⟨i, hi, hx⟩
  have hU_card : (⋃ i ∈ I, F i).ncard ≤ I.ncard * M := by
    rw [hU_eq, Set.ncard_coe_finset]
    calc
      (hI.toFinset.biUnion (fun i ↦
          if hi : i ∈ I then (hF i hi).1.toFinset else ∅)).card
        ≤ ∑ i ∈ hI.toFinset, (if hi : i ∈ I then (hF i hi).1.toFinset else ∅).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ hI.toFinset, M := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi' : i ∈ I := hI.mem_toFinset.mp hi
          rw [dite_eq_left hi', ← Set.ncard_eq_toFinset_card (F i) (hF i hi').1]
          exact (hF i hi').2
      _ = hI.toFinset.card * M := by simp
      _ = I.ncard * M := by rw [← Set.ncard_eq_toFinset_card I hI]
  exact hncard_sub.trans hU_card

private lemma ncard_image_eq_of_injOn {α β : Type*} {s : Set α} {f : α → β}
    (hs : s.Finite) (hinj : Set.InjOn f s) :
    (f '' s).ncard = s.ncard := by
  classical
  have hfin_im : (f '' s).Finite := hs.image f
  have him_eq : (f '' s) = ((hs.toFinset.image f : Finset β) : Set β) := by
    ext y
    simp only [Set.mem_image, Finset.coe_image, Finset.mem_coe, Set.Finite.mem_toFinset]
  rw [him_eq, Set.ncard_coe_finset, Finset.card_image_of_injOn,
    ← Set.ncard_eq_toFinset_card s hs]
  intro a ha b hb hab
  exact hinj (hs.mem_toFinset.mp (Finset.mem_coe.mp ha))
    (hs.mem_toFinset.mp (Finset.mem_coe.mp hb)) hab

private lemma exists_finset_distinct_endpoints_of_ncard_ge [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {v₀ v : V} (γ : EndpointSimplePath G v₀ v) (n K : ℕ)
    (hP_fin : ((fun C ↦ (cycleFirstVert γ C, cycleLastVert γ C)) ''
      cyclesLeIntersecting γ n).Finite)
    (hP_ge : K ≤ ((fun C ↦ (cycleFirstVert γ C, cycleLastVert γ C)) ''
      cyclesLeIntersecting γ n).ncard) :
    ∃ ℱ : Finset (Finset E),
      (∀ C ∈ ℱ, IsCycleEdgeFinset G C ∧ C.card ≤ n ∧ PathIntersectsCycle γ.edgeFinset C) ∧
      Set.InjOn (fun C ↦ (cycleFirstVert γ C, cycleLastVert γ C)) (ℱ : Set (Finset E)) ∧
      K ≤ ℱ.card := by
  classical
  let Pset : Set (V × V) :=
    (fun C ↦ (cycleFirstVert γ C, cycleLastVert γ C)) '' cyclesLeIntersecting γ n
  let pick : V × V → Finset E := fun p ↦
    if hp : p ∈ Pset then Classical.choose hp else ∅
  have hpick_spec : ∀ {p : V × V} (hp : p ∈ Pset),
      pick p ∈ cyclesLeIntersecting γ n ∧
        (cycleFirstVert γ (pick p), cycleLastVert γ (pick p)) = p := by
    intro p hp
    simp only [pick, dite_eq_left hp]
    exact Classical.choose_spec hp
  let ℱ : Finset (Finset E) := hP_fin.toFinset.image pick
  refine ⟨ℱ, ?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hC
    exact (mem_cyclesLeIntersecting_iff).mp (hpick_spec (hP_fin.mem_toFinset.mp hp)).1
  · intro C₁ hC₁ C₂ hC₂ heq
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC₁)
    obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC₂)
    have hp₁' := hpick_spec (hP_fin.mem_toFinset.mp hp₁)
    have hp₂' := hpick_spec (hP_fin.mem_toFinset.mp hp₂)
    dsimp only at heq
    have hpeq : p₁ = p₂ := by rw [← hp₁'.2, ← hp₂'.2, heq]
    rw [hpeq]
  · have hinj_pick : Set.InjOn pick (hP_fin.toFinset : Set (V × V)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hp₁' := hpick_spec (hP_fin.mem_toFinset.mp (Finset.mem_coe.mp hp₁))
      have hp₂' := hpick_spec (hP_fin.mem_toFinset.mp (Finset.mem_coe.mp hp₂))
      rw [← hp₁'.2, ← hp₂'.2, heq]
    have hcard_eq : ℱ.card = hP_fin.toFinset.card :=
      Finset.card_image_of_injOn hinj_pick
    rw [hcard_eq, ← Set.ncard_eq_toFinset_card _ hP_fin]
    exact hP_ge

private lemma finite_endpoint_image_cyclesLeIntersecting [DecidableEq V] [DecidableEq E]
    {G : Graph V E} [G.Loopless] {v₀ v : V} (γ : EndpointSimplePath G v₀ v) (n : ℕ) :
    ((fun C ↦ (cycleFirstVert γ C, cycleLastVert γ C)) '' cyclesLeIntersecting γ n).Finite := by
  refine ((γ.1.support.toFinset ×ˢ γ.1.support.toFinset : Finset (V × V)).finite_toSet).subset ?_
  rintro p ⟨C, hC, rfl⟩
  obtain ⟨hCcyc, _, hint⟩ := mem_cyclesLeIntersecting_iff.mp hC
  rw [Finset.mem_coe, Finset.mem_product, List.mem_toFinset, List.mem_toFinset]
  exact ⟨(cycleFirstVert_spec γ hCcyc hint).2.1, (cycleLastVert_spec γ hCcyc hint).2.1⟩

end FiniteUnionHelpers

/-! ## Section 3: Theorem 10 — Bounded Geometry Characterization -/

section Theorem10

/-- Within-component ball cardinality bound: if at most $m$ cycles of length at most $n$ intersect
a simple path $\gamma \in P_v(\Gamma)$, then at most $2^{mn}$ simple paths $\delta \in P_v(\Gamma)$
lie within symmetric-difference distance $n$ of $\gamma$. -/
theorem card_endpointOpenBall_le [DecidableEq E] {G : Graph V E} [G.Loopless] {v₀ v : V}
    (γ : EndpointSimplePath G v₀ v) (n m : ℕ)
    (hfin : (cyclesLeIntersecting γ n).Finite)
    (hcard : (cyclesLeIntersecting γ n).ncard ≤ m) :
    let S := {δ : EndpointSimplePath G v₀ v | (γ.edgeFinset ∆ δ.edgeFinset).card ≤ n}
    S.Finite ∧ S.ncard ≤ 2 ^ (m * n) := by
  classical
  intro S
  let ℱ : Finset (Finset E) := hfin.toFinset
  let U : Finset E := ℱ.biUnion id
  have hU_card : U.card ≤ m * n := by
    calc
      U.card ≤ ∑ C ∈ ℱ, C.card := Finset.card_biUnion_le
      _ ≤ ∑ _C ∈ ℱ, n := by
          refine Finset.sum_le_sum fun C hC ↦ ?_
          exact (mem_cyclesLeIntersecting_iff.mp (hfin.mem_toFinset.mp hC)).2.1
      _ = ℱ.card * n := by simp
      _ = (cyclesLeIntersecting γ n).ncard * n := by
          rw [← Set.ncard_eq_toFinset_card (cyclesLeIntersecting γ n) hfin]
      _ ≤ m * n := Nat.mul_le_mul_right n hcard
  let φ : EndpointSimplePath G v₀ v → Finset E := fun δ ↦ γ.edgeFinset ∆ δ.edgeFinset
  have hφ_inj : Function.Injective φ := by
    intro δ₁ δ₂ heq
    have hedge : δ₁.edgeFinset = δ₂.edgeFinset := by
      have h1 : γ.edgeFinset ∆ (γ.edgeFinset ∆ δ₁.edgeFinset) =
          γ.edgeFinset ∆ (γ.edgeFinset ∆ δ₂.edgeFinset) := congrArg (γ.edgeFinset ∆ ·) heq
      simpa [symmDiff_symmDiff_cancel_left] using h1
    exact EndpointSimplePath.ext_edgeFinset hedge
  have hφ_maps : φ '' S ⊆ (U.powerset : Set (Finset E)) := by
    rintro _ ⟨δ, hδ, rfl⟩
    rw [Finset.mem_coe, Finset.mem_powerset]
    dsimp only [φ]
    obtain ⟨𝒞, h𝒞_cyc, _, h𝒞_uni⟩ := endpoint_symmDiff_decomp_cycles γ δ
    rw [← h𝒞_uni]
    intro e he
    obtain ⟨C, hCmem, heC⟩ := Finset.mem_biUnion.mp he
    have hCsub : C ⊆ γ.edgeFinset ∆ δ.edgeFinset := by
      rw [← h𝒞_uni]
      intro a ha
      exact Finset.mem_biUnion.mpr ⟨C, hCmem, ha⟩
    have hCcard : C.card ≤ n := (Finset.card_le_card hCsub).trans hδ
    have hCdiv : PathsDivergeOnCycle γ.edgeFinset δ.edgeFinset C :=
      (pathsDivergeOnCycle_iff_subset_symmDiff γ δ (h𝒞_cyc C hCmem)).mpr hCsub
    have hCint : PathIntersectsCycle γ.edgeFinset C := (pathsDivergeOnCycle_iff.mp hCdiv).1
    have hC_in_ℱ : C ∈ ℱ :=
      hfin.mem_toFinset.mpr (mem_cyclesLeIntersecting_iff.mpr ⟨h𝒞_cyc C hCmem, hCcard, hCint⟩)
    exact Finset.mem_biUnion.mpr ⟨C, hC_in_ℱ, heC⟩
  have hS_fin : S.Finite :=
    (U.powerset.finite_toSet.subset hφ_maps).of_finite_image hφ_inj.injOn
  refine ⟨hS_fin, ?_⟩
  calc
    S.ncard = (φ '' S).ncard := (Set.ncard_image_of_injective S hφ_inj).symm
    _ ≤ (U.powerset : Set (Finset E)).ncard := Set.ncard_le_ncard hφ_maps U.powerset.finite_toSet
    _ = U.powerset.card := Set.ncard_coe_finset U.powerset
    _ = 2 ^ U.card := Finset.card_powerset U
    _ ≤ 2 ^ (m * n) := Nat.pow_le_pow_right (by omega) hU_card

/-- Theorem 10, direction $(2) \Rightarrow (1)$: if for every $n \in \mathbb{N}$ there is a uniform
bound $m$ on the number of cycles of length at most $n$ intersecting any simple path
$\gamma \in P_v(\Gamma)$, then the path space $P(\Gamma)$ has bounded geometry. -/
theorem hasBoundedGeometry_pathSpace_of_cyclesLeIntersecting_bounded [DecidableEq E]
    {G : Graph V E} [G.Loopless] {v₀ : V} (D : PathCoarseUnionData G v₀)
    (hbd : ∀ n : ℕ, ∃ m : ℕ, ∀ (v : G.vertexSet) (γ : EndpointSimplePath G v₀ v.1),
      (cyclesLeIntersecting γ n).Finite ∧ (cyclesLeIntersecting γ n).ncard ≤ m) :
    @HasBoundedGeometry (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace := by
  classical
  let _ : ∀ w : G.vertexSet, PseudoMetricSpace (EndpointSimplePath G v₀ w.1) :=
    fun w ↦ (EndpointSimplePath.metricSpace G v₀ w.1).toPseudoMetricSpace
  let _ : PseudoMetricSpace (PathSpace D) := (PathSpace.metricSpace D).toPseudoMetricSpace
  rw [hasBoundedGeometry_iff]
  intro r hr
  let n : ℕ := Nat.ceil r
  obtain ⟨m, hm⟩ := hbd n
  let Fr : Set (G.vertexSet × G.vertexSet) :=
    {p : G.vertexSet × G.vertexSet | p.1 ≠ p.2 ∧ D.sep p.1 p.2 ≤ r}
  have hFr_fin : Fr.Finite := D.finite_le r
  let K : ℕ := Fr.ncard
  refine ⟨(K + 1) * 2 ^ (m * n), ?_⟩
  rintro ⟨v, γ⟩
  let Ssame : Set (PathSpace D) :=
    (fun δ ↦ (⟨v, δ⟩ : PathSpace D)) ''
      {δ : EndpointSimplePath G v₀ v.1 | (γ.edgeFinset ∆ δ.edgeFinset).card ≤ n}
  let Sother : G.vertexSet × G.vertexSet → Set (PathSpace D) := fun p ↦
    (fun δ ↦ (⟨p.2, δ⟩ : PathSpace D)) ''
      {δ : EndpointSimplePath G v₀ p.2.1 |
        ((D.basepoint p.2).edgeFinset ∆ δ.edgeFinset).card ≤ n}
  have hsame_bd : Ssame.Finite ∧ Ssame.ncard ≤ 2 ^ (m * n) := by
    obtain ⟨hfin, hnc⟩ := card_endpointOpenBall_le γ n m (hm v γ).1 (hm v γ).2
    refine ⟨hfin.image _, ?_⟩
    exact (Set.ncard_image_le hfin).trans hnc
  have hother_bd : ∀ p ∈ Fr, (Sother p).Finite ∧ (Sother p).ncard ≤ 2 ^ (m * n) := by
    intro p _
    obtain ⟨hfin, hnc⟩ := card_endpointOpenBall_le (D.basepoint p.2) n m
      (hm p.2 (D.basepoint p.2)).1 (hm p.2 (D.basepoint p.2)).2
    refine ⟨hfin.image _, ?_⟩
    exact (Set.ncard_image_le hfin).trans hnc
  have hU_bd : (⋃ p ∈ Fr, Sother p).Finite ∧ (⋃ p ∈ Fr, Sother p).ncard ≤ K * 2 ^ (m * n) :=
    finite_and_ncard_le_of_subset_biUnion hFr_fin Set.Subset.rfl hother_bd
  have hball_sub : openBall r (⟨v, γ⟩ : PathSpace D) ⊆ Ssame ∪ ⋃ p ∈ Fr, Sother p := by
    rintro ⟨w, δ⟩ hmem
    rw [mem_openBall_iff] at hmem
    by_cases hvw : v = w
    · subst hvw
      left
      refine ⟨δ, ?_, rfl⟩
      have hdist : ((γ.edgeFinset ∆ δ.edgeFinset).card : ℝ) < r := by
        simpa [PathSpace.dist_same D v γ δ] using hmem
      have hle_real : ((γ.edgeFinset ∆ δ.edgeFinset).card : ℝ) ≤ (n : ℝ) :=
        (le_of_lt hdist).trans (Nat.le_ceil r)
      exact Nat.cast_le.mp hle_real
    · right
      have hdist : ((γ.edgeFinset ∆ (D.basepoint v).edgeFinset).card : ℝ) +
          ((δ.edgeFinset ∆ (D.basepoint w).edgeFinset).card : ℝ) + D.sep v w < r := by
        simpa [PathSpace.dist_ne D hvw γ δ] using hmem
      have hsep_nn : 0 ≤ D.sep v w := D.sep_nonneg v w
      have hc1_nn : (0 : ℝ) ≤ ((γ.edgeFinset ∆ (D.basepoint v).edgeFinset).card : ℝ) :=
        Nat.cast_nonneg _
      have hc2_nn : (0 : ℝ) ≤ ((δ.edgeFinset ∆ (D.basepoint w).edgeFinset).card : ℝ) :=
        Nat.cast_nonneg _
      have hsep_le : D.sep v w ≤ r := by linarith
      have hcard_lt : ((δ.edgeFinset ∆ (D.basepoint w).edgeFinset).card : ℝ) < r := by linarith
      have hcard_le : ((D.basepoint w).edgeFinset ∆ δ.edgeFinset).card ≤ n := by
        rw [symmDiff_comm]
        exact Nat.cast_le.mp ((le_of_lt hcard_lt).trans (Nat.le_ceil r))
      exact Set.mem_biUnion (show (v, w) ∈ Fr from ⟨hvw, hsep_le⟩) ⟨δ, hcard_le, rfl⟩
  have htot_fin : (Ssame ∪ ⋃ p ∈ Fr, Sother p).Finite := hsame_bd.1.union hU_bd.1
  refine ⟨htot_fin.subset hball_sub, ?_⟩
  calc
    (openBall r (⟨v, γ⟩ : PathSpace D)).ncard
      ≤ (Ssame ∪ ⋃ p ∈ Fr, Sother p).ncard := Set.ncard_le_ncard hball_sub htot_fin
    _ ≤ Ssame.ncard + (⋃ p ∈ Fr, Sother p).ncard := Set.ncard_union_le _ _
    _ ≤ 2 ^ (m * n) + K * 2 ^ (m * n) := Nat.add_le_add hsame_bd.2 hU_bd.2
    _ = (K + 1) * 2 ^ (m * n) := by ring

private lemma fiber_bound_of_openBall_bound [DecidableEq V] [DecidableEq E]
    {G : Graph V E} [G.Loopless] {v₀ : V} (D : PathCoarseUnionData G v₀)
    {n C₁ : ℕ}
    (hball₁ : ∀ x : PathSpace D,
      (@openBall (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace
        (2 * (n : ℝ) + 1) x).Finite ∧
      (@openBall (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace
        (2 * (n : ℝ) + 1) x).ncard ≤ C₁)
    (v : G.vertexSet) (γ : EndpointSimplePath G v₀ v.1) (p : V × V) :
    let fib := {C ∈ cyclesLeIntersecting γ n |
      cycleFirstVert γ C = p.1 ∧ cycleLastVert γ C = p.2}
    fib.Finite ∧ fib.ncard ≤ C₁ ^ 2 := by
  classical
  let _ : PseudoMetricSpace (PathSpace D) := (PathSpace.metricSpace D).toPseudoMetricSpace
  intro fib
  by_cases hne : fib.Nonempty
  · obtain ⟨C₀, hC₀mem⟩ := hne
    obtain ⟨hC₀in, hs₀, ht₀⟩ := hC₀mem
    obtain ⟨hC₀cyc, hC₀le, hint₀⟩ := mem_cyclesLeIntersecting_iff.mp hC₀in
    obtain ⟨δ₀, hδ₀⟩ := exists_splice_fiber_bound γ n hC₀cyc hC₀le hint₀
    let B₁ : Set (PathSpace D) := openBall (2 * (n : ℝ) + 1) ⟨v, δ₀⟩
    have hB₁_fin : B₁.Finite := (hball₁ ⟨v, δ₀⟩).1
    have hB₁_card : B₁.ncard ≤ C₁ := (hball₁ ⟨v, δ₀⟩).2
    have hex : ∀ C ∈ fib, ∃ q : PathSpace D × PathSpace D,
        q ∈ B₁ ×ˢ B₁ ∧
        ∃ δ₁ δ₂ : EndpointSimplePath G v₀ v.1,
          q = (⟨v, δ₁⟩, ⟨v, δ₂⟩) ∧ δ₁.edgeFinset ∆ δ₂.edgeFinset = C := by
      intro C hC
      obtain ⟨hCin, hsC, htC⟩ := hC
      obtain ⟨hCcyc, hCle, hintC⟩ := mem_cyclesLeIntersecting_iff.mp hCin
      obtain ⟨δ₁, δ₂, hsd, hd₁, hd₂⟩ :=
        hδ₀ C hCcyc hCle hintC (hsC.trans hs₀.symm) (htC.trans ht₀.symm)
      refine ⟨(⟨v, δ₁⟩, ⟨v, δ₂⟩), ⟨?_, ?_⟩, δ₁, δ₂, rfl, hsd⟩
      · rw [mem_openBall_iff]
        have h1 : @dist (PathSpace D) (PathSpace.metricSpace D).toDist ⟨v, δ₀⟩ ⟨v, δ₁⟩ =
            ((δ₀.edgeFinset ∆ δ₁.edgeFinset).card : ℝ) := PathSpace.dist_same D v δ₀ δ₁
        have hle : ((δ₀.edgeFinset ∆ δ₁.edgeFinset).card : ℝ) ≤ 2 * (n : ℝ) := by
          exact_mod_cast hd₁
        change @dist (PathSpace D) (PathSpace.metricSpace D).toDist ⟨v, δ₀⟩ ⟨v, δ₁⟩ <
          2 * (n : ℝ) + 1
        linarith
      · rw [mem_openBall_iff]
        have h2 : @dist (PathSpace D) (PathSpace.metricSpace D).toDist ⟨v, δ₀⟩ ⟨v, δ₂⟩ =
            ((δ₀.edgeFinset ∆ δ₂.edgeFinset).card : ℝ) := PathSpace.dist_same D v δ₀ δ₂
        have hle : ((δ₀.edgeFinset ∆ δ₂.edgeFinset).card : ℝ) ≤ 2 * (n : ℝ) := by
          exact_mod_cast hd₂
        change @dist (PathSpace D) (PathSpace.metricSpace D).toDist ⟨v, δ₀⟩ ⟨v, δ₂⟩ <
          2 * (n : ℝ) + 1
        linarith
    let ψ : Finset E → PathSpace D × PathSpace D := fun C ↦
      if hC : C ∈ fib then Classical.choose (hex C hC) else (⟨v, δ₀⟩, ⟨v, δ₀⟩)
    have hψ_maps : ψ '' fib ⊆ B₁ ×ˢ B₁ := by
      rintro _ ⟨C, hC, rfl⟩
      simp only [ψ, dite_eq_left hC]
      exact (Classical.choose_spec (hex C hC)).1
    have hψ_inj : Set.InjOn ψ fib := by
      intro C₁ hC₁ C₂ hC₂ heq
      simp only [ψ, dite_eq_left hC₁, dite_eq_left hC₂] at heq
      obtain ⟨_, δ₁, δ₂, hq₁, hsd₁⟩ := Classical.choose_spec (hex C₁ hC₁)
      obtain ⟨_, δ₁', δ₂', hq₂, hsd₂⟩ := Classical.choose_spec (hex C₂ hC₂)
      rw [hq₁, hq₂] at heq
      have h1 : (⟨v, δ₁⟩ : PathSpace D) = ⟨v, δ₁'⟩ := congrArg Prod.fst heq
      have h2 : (⟨v, δ₂⟩ : PathSpace D) = ⟨v, δ₂'⟩ := congrArg Prod.snd heq
      have hδ₁ : δ₁ = δ₁' := eq_of_heq (Sigma.mk.inj h1).2
      have hδ₂ : δ₂ = δ₂' := eq_of_heq (Sigma.mk.inj h2).2
      rw [← hsd₁, ← hsd₂, hδ₁, hδ₂]
    have hprod_fin : (B₁ ×ˢ B₁).Finite := hB₁_fin.prod hB₁_fin
    have hfib_fin : fib.Finite := (hprod_fin.subset hψ_maps).of_finite_image hψ_inj
    refine ⟨hfib_fin, ?_⟩
    calc
      fib.ncard = (ψ '' fib).ncard := (ncard_image_eq_of_injOn hfib_fin hψ_inj).symm
      _ ≤ (B₁ ×ˢ B₁).ncard := Set.ncard_le_ncard hψ_maps hprod_fin
      _ = B₁.ncard * B₁.ncard := Set.ncard_prod
      _ ≤ C₁ * C₁ := Nat.mul_le_mul hB₁_card hB₁_card
      _ = C₁ ^ 2 := by ring
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    exact ⟨Set.finite_empty, by simp⟩

private lemma hammingCube_unitVec_dist {k : ℕ} (i : Fin k) :
    dist (Hamming.toHamming (fun _ : Fin k ↦ (0 : ZMod 2)))
      (Hamming.toHamming (Function.update (fun _ : Fin k ↦ (0 : ZMod 2)) i 1)) = 1 := by
  rw [Hamming.dist_eq_hammingDist]
  have hfilter :
      Finset.univ.filter (fun j : Fin k ↦
        (0 : ZMod 2) ≠ Function.update (fun _ : Fin k ↦ (0 : ZMod 2)) i 1 j) = {i} := by
    ext j
    rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and]
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, iff_true]
      exact zero_ne_one
    · simp [hj]
  change ((Finset.univ.filter (fun j : Fin k ↦
    (0 : ZMod 2) ≠ Function.update (fun _ : Fin k ↦ (0 : ZMod 2)) i 1 j)).card : ℝ) = 1
  rw [hfilter, Finset.card_singleton, Nat.cast_one]

/-- Theorem 10, direction $(1) \Rightarrow (2)$: on any loopless graph with controlled cycles
(without any vertex-degree bound), if $P(\Gamma)$ has bounded geometry then for every
$n \in \mathbb{N}$ there exists $m \in \mathbb{N}$ uniformly bounding the number of cycles of
length at most $n$ intersecting any simple path $\gamma \in P_v(\Gamma)$. -/
theorem cyclesLeIntersecting_bounded_of_hasBoundedGeometry [DecidableEq E]
    {G : Graph V E} [G.Loopless] (hG : HasControlledCycles G) {v₀ : V}
    (D : PathCoarseUnionData G v₀)
    (hBG : @HasBoundedGeometry (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace) :
    ∀ n : ℕ, ∃ m : ℕ, ∀ (v : G.vertexSet) (γ : EndpointSimplePath G v₀ v.1),
      (cyclesLeIntersecting γ n).Finite ∧ (cyclesLeIntersecting γ n).ncard ≤ m := by
  classical
  let _ : PseudoMetricSpace (PathSpace D) := (PathSpace.metricSpace D).toPseudoMetricSpace
  intro n
  obtain ⟨C₁, hC₁⟩ := hasBoundedGeometry_iff.mp hBG (2 * (n : ℝ) + 1) (by positivity)
  obtain ⟨C₂, hC₂⟩ := hasBoundedGeometry_iff.mp hBG ((n : ℝ) + 1) (by positivity)
  let M₀ : ℕ := extractionThreshold n C₂
  refine ⟨M₀ * C₁ ^ 2, fun v γ ↦ ?_⟩
  let Pset : Set (V × V) :=
    (fun C ↦ (cycleFirstVert γ C, cycleLastVert γ C)) '' cyclesLeIntersecting γ n
  have hP_fin : Pset.Finite := finite_endpoint_image_cyclesLeIntersecting γ n
  have hP_lt : Pset.ncard ≤ M₀ := by
    by_contra hgt
    have hge : M₀ ≤ Pset.ncard := le_of_not_ge hgt
    obtain ⟨ℱ, hℱ_cyc, hℱ_inj, hℱ_card⟩ :=
      exists_finset_distinct_endpoints_of_ncard_ge γ n M₀ hP_fin hge
    obtain ⟨f, hf⟩ := exists_hammingCube_embedding_of_distinct_endpoint_cycles
      hG γ n C₂ ℱ hℱ_cyc hℱ_inj hℱ_card
    let x₀ : HammingCube C₂ := Hamming.toHamming (fun _ ↦ (0 : ZMod 2))
    let eVec : Fin C₂ → HammingCube C₂ := fun i ↦
      Hamming.toHamming (Function.update (fun _ : Fin C₂ ↦ (0 : ZMod 2)) i 1)
    let g : Option (Fin C₂) → PathSpace D := fun a ↦
      match a with
      | none => ⟨v, f x₀⟩
      | some i => ⟨v, f (eVec i)⟩
    have hf_inj : Function.Injective f := by
      intro x y hxy
      by_contra hne
      have hpos : (0 : ℝ) < dist x y := dist_pos.mpr hne
      have hlow := (hf x y).1
      rw [hxy, symmDiff_self, Finset.bot_eq_empty, Finset.card_empty, Nat.cast_zero] at hlow
      linarith
    have hg_inj : Function.Injective g := by
      intro a b hab
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some j =>
          have hfx : f x₀ = f (eVec j) := eq_of_heq (Sigma.mk.inj hab).2
          have hx : x₀ = eVec j := hf_inj hfx
          have h01 : (0 : ZMod 2) = 1 := by
            have := congrArg (fun z : HammingCube C₂ ↦ Hamming.ofHamming z j) hx
            simp [x₀, eVec] at this
          exact absurd h01 zero_ne_one
      | some i =>
        cases b with
        | none =>
          have hfx : f (eVec i) = f x₀ := eq_of_heq (Sigma.mk.inj hab).2
          have hx : eVec i = x₀ := hf_inj hfx
          have h10 : (1 : ZMod 2) = 0 := by
            have := congrArg (fun z : HammingCube C₂ ↦ Hamming.ofHamming z i) hx
            simp [x₀, eVec] at this
          exact absurd h10 one_ne_zero
        | some j =>
          have hfx : f (eVec i) = f (eVec j) := eq_of_heq (Sigma.mk.inj hab).2
          have hx : eVec i = eVec j := hf_inj hfx
          by_contra hij
          have hij' : i ≠ j := fun h ↦ hij (congrArg some h)
          have h10 : (1 : ZMod 2) = 0 := by
            have := congrArg (fun z : HammingCube C₂ ↦ Hamming.ofHamming z i) hx
            simp [eVec, hij'] at this
          exact absurd h10 one_ne_zero
    have hg_sub : Set.range g ⊆ openBall ((n : ℝ) + 1) (⟨v, f x₀⟩ : PathSpace D) := by
      rintro _ ⟨a, rfl⟩
      rw [mem_openBall_iff]
      cases a with
      | none =>
        change @dist (PathSpace D) (PathSpace.metricSpace D).toDist ⟨v, f x₀⟩ ⟨v, f x₀⟩ <
          (n : ℝ) + 1
        rw [PathSpace.dist_same, symmDiff_self, Finset.bot_eq_empty, Finset.card_empty,
          Nat.cast_zero]
        positivity
      | some i =>
        change @dist (PathSpace D) (PathSpace.metricSpace D).toDist ⟨v, f x₀⟩ ⟨v, f (eVec i)⟩ <
          (n : ℝ) + 1
        rw [PathSpace.dist_same]
        have hup := (hf x₀ (eVec i)).2
        rw [hammingCube_unitVec_dist i, mul_one] at hup
        linarith
    have hball_fin := (hC₂ ⟨v, f x₀⟩).1
    have hball_card := (hC₂ ⟨v, f x₀⟩).2
    have hrange_card : (Set.range g).ncard = C₂ + 1 := by
      rw [← Set.image_univ, Set.ncard_image_of_injective Set.univ hg_inj, Set.ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
    have hle : C₂ + 1 ≤ C₂ := by
      rw [← hrange_card]
      exact (Set.ncard_le_ncard hg_sub hball_fin).trans hball_card
    omega
  have hsub : cyclesLeIntersecting γ n ⊆ ⋃ p ∈ Pset,
      {C ∈ cyclesLeIntersecting γ n |
        cycleFirstVert γ C = p.1 ∧ cycleLastVert γ C = p.2} := by
    intro C hC
    exact Set.mem_biUnion (show (cycleFirstVert γ C, cycleLastVert γ C) ∈ Pset from ⟨C, hC, rfl⟩)
      ⟨hC, rfl, rfl⟩
  obtain ⟨hfin, hcard⟩ := finite_and_ncard_le_of_subset_biUnion hP_fin hsub
    (fun p _ ↦ fiber_bound_of_openBall_bound D hC₁ v γ p)
  exact ⟨hfin, hcard.trans (Nat.mul_le_mul_right (C₁ ^ 2) hP_lt)⟩

/-- **Theorem 10** (Section 5): for a loopless graph $\Gamma$ with controlled cycles, the path
space $P(\Gamma)$ has bounded geometry if and only if for every $n \in \mathbb{N}$ there exists
$m \in \mathbb{N}$ such that every simple path $\gamma \in P_v(\Gamma)$ intersects at most $m$
cycles of length at most $n$. -/
theorem hasBoundedGeometry_pathSpace_iff [DecidableEq E]
    {G : Graph V E} [G.Loopless] (hG : HasControlledCycles G) {v₀ : V}
    (D : PathCoarseUnionData G v₀) :
    @HasBoundedGeometry (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace ↔
      ∀ n : ℕ, ∃ m : ℕ, ∀ (v : G.vertexSet) (γ : EndpointSimplePath G v₀ v.1),
        (cyclesLeIntersecting γ n).Finite ∧ (cyclesLeIntersecting γ n).ncard ≤ m :=
  ⟨cyclesLeIntersecting_bounded_of_hasBoundedGeometry hG D,
   hasBoundedGeometry_pathSpace_of_cyclesLeIntersecting_bounded D⟩

end Theorem10

/-! ## Section 4: Bounded-Degree Cycle Counting and Hamming Cube Extraction -/

section HammingCubeExtraction

private def walkEdgeLists (G : Graph V E) (s : V) (k : ℕ) : Set (List E) :=
  {l : List E | ∃ u : V, ∃ p : G.Walk s u, p.edges = l ∧ p.length = k}

private noncomputable def nextIncVert (G : Graph V E) (s : V) (e : E) : V := by
  classical
  exact if h : G.Inc e s then h.other else s

private lemma walkEdgeLists_finite_and_ncard_le {G : Graph V E} [G.Loopless] {B : ℕ}
    (hdeg : ∀ w ∈ G.vertexSet, G.eDegree w ≤ (B : ℕ∞)) :
    ∀ (k : ℕ) (s : V), s ∈ G.vertexSet →
      (walkEdgeLists G s k).Finite ∧ (walkEdgeLists G s k).ncard ≤ B ^ k := by
  classical
  intro k
  induction k with
  | zero =>
    intro s _
    have hsub : walkEdgeLists G s 0 ⊆ ({[]} : Set (List E)) := by
      rintro l ⟨u, p, rfl, hlen⟩
      cases p with
      | nil => simp
      | cons e h p' => simp at hlen
    refine ⟨(Set.finite_singleton []).subset hsub, ?_⟩
    calc
      (walkEdgeLists G s 0).ncard ≤ ({[]} : Set (List E)).ncard :=
        Set.ncard_le_ncard hsub (Set.finite_singleton [])
      _ = 1 := Set.ncard_singleton []
      _ = B ^ 0 := by simp
  | succ k ih =>
    intro s hs
    have henc : (G.incidenceSet s).encard ≤ (B : ℕ∞) := by
      simpa [G.eDegree_eq_encard_incidenceSet s] using hdeg s hs
    have hinc_fin : (G.incidenceSet s).Finite :=
      Set.encard_lt_top_iff.mp (lt_of_le_of_lt henc (ENat.natCast_lt_top B))
    have hinc_card : (G.incidenceSet s).ncard ≤ B := by
      have hcast : ((G.incidenceSet s).ncard : ℕ∞) ≤ (B : ℕ∞) := by
        rwa [hinc_fin.cast_ncard_eq]
      exact Nat.cast_le.mp hcast
    have hsub : walkEdgeLists G s (k + 1) ⊆
        ⋃ e ∈ G.incidenceSet s, (fun t ↦ e :: t) '' walkEdgeLists G (nextIncVert G s e) k := by
      rintro l ⟨u, p, rfl, hlen⟩
      cases p with
      | nil => simp at hlen
      | @cons _ w _ e h p' =>
        have hinc : G.Inc e s := h.inc_left
        have hw : w = nextIncVert G s e := by
          unfold nextIncVert
          rw [dite_eq_left hinc]
          exact h.right_unique hinc.isLink_other
        have hlen' : p'.length = k := by simpa using hlen
        refine Set.mem_biUnion hinc ⟨p'.edges, ?_, (Graph.Walk.edges_cons e h p').symm⟩
        exact ⟨u, hw ▸ p', by cases hw; rfl, by cases hw; exact hlen'⟩
    have hstep : ∀ e ∈ G.incidenceSet s,
        ((fun t ↦ e :: t) '' walkEdgeLists G (nextIncVert G s e) k).Finite ∧
        ((fun t ↦ e :: t) '' walkEdgeLists G (nextIncVert G s e) k).ncard ≤ B ^ k := by
      intro e he
      have hinc : G.Inc e s := he
      have hw_mem : nextIncVert G s e ∈ G.vertexSet := by
        unfold nextIncVert
        rw [dite_eq_left hinc]
        exact hinc.isLink_other.right_mem
      obtain ⟨hfin_k, hcard_k⟩ := ih (nextIncVert G s e) hw_mem
      exact ⟨hfin_k.image _, (Set.ncard_image_le hfin_k).trans hcard_k⟩
    obtain ⟨hfin, hcard⟩ := finite_and_ncard_le_of_subset_biUnion hinc_fin hsub hstep
    refine ⟨hfin, ?_⟩
    calc
      (walkEdgeLists G s (k + 1)).ncard ≤ (G.incidenceSet s).ncard * B ^ k := hcard
      _ ≤ B * B ^ k := Nat.mul_le_mul_right (B ^ k) hinc_card
      _ = B ^ (k + 1) := by ring

private lemma sum_pow_le_succ_pow (B n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), B ^ k ≤ (B + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero]
    have hmul : ∑ k ∈ Finset.range (n + 1), B ^ (k + 1) =
        B * ∑ k ∈ Finset.range (n + 1), B ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hmul]
    have h1 : 1 ≤ (B + 1) ^ n := Nat.one_le_pow n (B + 1) (Nat.succ_pos B)
    have h2 : B * ∑ k ∈ Finset.range (n + 1), B ^ k ≤ B * (B + 1) ^ n :=
      Nat.mul_le_mul_left B ih
    calc
      B * ∑ k ∈ Finset.range (n + 1), B ^ k + 1 ≤ B * (B + 1) ^ n + (B + 1) ^ n :=
        Nat.add_le_add h2 h1
      _ = (B + 1) ^ (n + 1) := by ring

/-- Bounded-degree cycle fiber bound: in a loopless graph whose vertices all have extended degree
at most $B$, at most $(B + 1)^n$ cycles of length at most $n$ pass through any fixed vertex
$s \in V(\Gamma)$. -/
theorem card_cycles_through_vertex_le_of_boundedDegree [DecidableEq V] [DecidableEq E]
    {G : Graph V E} [G.Loopless] {B : ℕ} (hdeg : ∀ w ∈ G.vertexSet, G.eDegree w ≤ (B : ℕ∞))
    {s : V} (hs : s ∈ G.vertexSet) (n : ℕ) :
    {C : Finset E | IsCycleEdgeFinset G C ∧ C.card ≤ n ∧ s ∈ cycleVertexFinset G C}.Finite ∧
      {C : Finset E | IsCycleEdgeFinset G C ∧ C.card ≤ n ∧ s ∈ cycleVertexFinset G C}.ncard ≤
        (B + 1) ^ n := by
  classical
  let S : Set (Finset E) :=
    {C : Finset E | IsCycleEdgeFinset G C ∧ C.card ≤ n ∧ s ∈ cycleVertexFinset G C}
  let F : ℕ → Set (Finset E) := fun k ↦ List.toFinset '' walkEdgeLists G s k
  have hsub : S ⊆ ⋃ k ∈ (Finset.range (n + 1) : Set ℕ), F k := by
    intro C hC
    obtain ⟨hCcyc, hCle, hsC⟩ := hC
    obtain ⟨u, _, c, hc, hwe⟩ := isCycleEdgeFinset_iff.mp hCcyc
    have hs_supp : s ∈ c.support := (mem_cycleVertexFinset_iff_mem_support hc hwe s).mp hsC
    obtain ⟨c', hc', hwe', _⟩ := cycle_rotate c hc hs_supp
    have hlen : c'.length ≤ n := by
      rw [← card_walkEdgeFinset_of_isCycle hc', hwe', hwe]
      exact hCle
    have hk_mem : c'.length ∈ (Finset.range (n + 1) : Set ℕ) := by
      rw [Finset.mem_coe, Finset.mem_range]
      omega
    refine Set.mem_biUnion hk_mem ⟨c'.edges, ⟨s, c', rfl, rfl⟩, ?_⟩
    rw [← walkEdgeFinset_def, hwe', hwe]
  have hF_fin : ∀ k : ℕ, (F k).Finite := fun k ↦
    (walkEdgeLists_finite_and_ncard_le hdeg k s hs).1.image List.toFinset
  have hF_card : ∀ k : ℕ, (F k).ncard ≤ B ^ k := fun k ↦
    (Set.ncard_image_le (walkEdgeLists_finite_and_ncard_le hdeg k s hs).1).trans
      (walkEdgeLists_finite_and_ncard_le hdeg k s hs).2
  have hU_fin : (⋃ k ∈ (Finset.range (n + 1) : Set ℕ), F k).Finite :=
    (Finset.range (n + 1)).finite_toSet.biUnion (fun k _ ↦ hF_fin k)
  refine ⟨hU_fin.subset hsub, ?_⟩
  have hU_eq : (⋃ k ∈ (Finset.range (n + 1) : Set ℕ), F k) =
      ((Finset.range (n + 1)).biUnion (fun k ↦ (hF_fin k).toFinset) : Set (Finset E)) := by
    ext C
    simp only [Set.mem_iUnion, Finset.coe_biUnion, Finset.mem_coe, Set.Finite.mem_toFinset]
  calc
    S.ncard ≤ (⋃ k ∈ (Finset.range (n + 1) : Set ℕ), F k).ncard := Set.ncard_le_ncard hsub hU_fin
    _ = ((Finset.range (n + 1)).biUnion (fun k ↦ (hF_fin k).toFinset)).card := by
        rw [hU_eq, Set.ncard_coe_finset]
    _ ≤ ∑ k ∈ Finset.range (n + 1), ((hF_fin k).toFinset).card := Finset.card_biUnion_le
    _ = ∑ k ∈ Finset.range (n + 1), (F k).ncard := by
        refine Finset.sum_congr rfl fun k _ ↦ (Set.ncard_eq_toFinset_card (F k) (hF_fin k)).symm
    _ ≤ ∑ k ∈ Finset.range (n + 1), B ^ k := Finset.sum_le_sum fun k _ ↦ hF_card k
    _ ≤ (B + 1) ^ n := sum_pow_le_succ_pow B n

private lemma exists_hammingCube_embeddings_of_not_hasBoundedGeometry_of_fiber_bound
    [DecidableEq V] [DecidableEq E] {G : Graph V E} [G.Loopless]
    (hG : HasControlledCycles G) {v₀ : V} (D : PathCoarseUnionData G v₀)
    (hnotBG : ¬ @HasBoundedGeometry (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace)
    (hfiber : ∀ n : ℕ, ∃ F : ℕ, ∀ (v : G.vertexSet) (γ : EndpointSimplePath G v₀ v.1) (p : V × V),
      {C ∈ cyclesLeIntersecting γ n |
        cycleFirstVert γ C = p.1 ∧ cycleLastVert γ C = p.2}.Finite ∧
      {C ∈ cyclesLeIntersecting γ n |
        cycleFirstVert γ C = p.1 ∧ cycleLastVert γ C = p.2}.ncard ≤ F) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ f : ∀ m : ℕ, HammingCube m → PathSpace D,
      (∀ (m : ℕ) (x y : HammingCube m),
        2 * dist x y ≤ @dist _ (PathSpace.metricSpace D).toDist (f m x) (f m y)) ∧
      (∀ (m : ℕ) (x y : HammingCube m),
        @dist _ (PathSpace.metricSpace D).toDist (f m x) (f m y) ≤ (n : ℝ) * dist x y) := by
  classical
  have hnot_bd : ¬ ∀ n : ℕ, ∃ m : ℕ, ∀ (v : G.vertexSet) (γ : EndpointSimplePath G v₀ v.1),
      (cyclesLeIntersecting γ n).Finite ∧ (cyclesLeIntersecting γ n).ncard ≤ m := fun h ↦
    hnotBG ((hasBoundedGeometry_pathSpace_iff hG D).mpr h)
  push Not at hnot_bd
  obtain ⟨n, hn⟩ := hnot_bd
  have hn2 : 2 ≤ n := by
    by_contra hlt
    obtain ⟨v, γ, hcontra⟩ := hn 0
    have hempty : cyclesLeIntersecting γ n = ∅ := by
      ext C
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hC
      have h2 := two_le_card_of_isCycleEdgeFinset (mem_cyclesLeIntersecting_iff.mp hC).1
      have hle := (mem_cyclesLeIntersecting_iff.mp hC).2.1
      omega
    have hpos := hcontra (hempty ▸ Set.finite_empty)
    simp [hempty] at hpos
  obtain ⟨F, hF⟩ := hfiber n
  have hex : ∀ m : ℕ, ∃ fm : HammingCube m → PathSpace D,
      (∀ x y : HammingCube m,
        2 * dist x y ≤ @dist _ (PathSpace.metricSpace D).toDist (fm x) (fm y)) ∧
      (∀ x y : HammingCube m,
        @dist _ (PathSpace.metricSpace D).toDist (fm x) (fm y) ≤ (n : ℝ) * dist x y) := by
    intro m
    let K : ℕ := extractionThreshold n m
    obtain ⟨v, γ, hbig⟩ := hn (K * F)
    let Pset : Set (V × V) :=
      (fun C ↦ (cycleFirstVert γ C, cycleLastVert γ C)) '' cyclesLeIntersecting γ n
    have hP_fin : Pset.Finite := finite_endpoint_image_cyclesLeIntersecting γ n
    have hP_ge : K ≤ Pset.ncard := by
      by_contra hlt
      have hle : Pset.ncard ≤ K := le_of_not_ge hlt
      have hsub : cyclesLeIntersecting γ n ⊆ ⋃ p ∈ Pset,
          {C ∈ cyclesLeIntersecting γ n |
            cycleFirstVert γ C = p.1 ∧ cycleLastVert γ C = p.2} := by
        intro C hC
        exact Set.mem_biUnion (show (cycleFirstVert γ C, cycleLastVert γ C) ∈ Pset from
          ⟨C, hC, rfl⟩) ⟨hC, rfl, rfl⟩
      obtain ⟨hfin, hcard⟩ := finite_and_ncard_le_of_subset_biUnion hP_fin hsub
        (fun p _ ↦ hF v γ p)
      have hlt' := hbig hfin
      have hle' := hcard.trans (Nat.mul_le_mul_right F hle)
      omega
    obtain ⟨ℱ, hℱ_cyc, hℱ_inj, hℱ_card⟩ :=
      exists_finset_distinct_endpoints_of_ncard_ge γ n K hP_fin hP_ge
    obtain ⟨g, hg⟩ := exists_hammingCube_embedding_of_distinct_endpoint_cycles
      hG γ n m ℱ hℱ_cyc hℱ_inj hℱ_card
    refine ⟨fun x ↦ ⟨v, g x⟩, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · rw [PathSpace.dist_same D v (g x) (g y)]
      exact (hg x y).1
    · rw [PathSpace.dist_same D v (g x) (g y)]
      exact (hg x y).2
  refine ⟨n, hn2, fun m ↦ Classical.choose (hex m),
    fun m x y ↦ (Classical.choose_spec (hex m)).1 x y,
    fun m x y ↦ (Classical.choose_spec (hex m)).2 x y⟩

/-- Hamming cube extraction from unbounded geometry on uniformly bounded-degree graphs with
controlled cycles: if $P(\Gamma)$ does not have bounded geometry, then there exists $n \ge 2$ such
that all Hamming cubes $(\mathbb{Z}/2\mathbb{Z})^m$ admit uniform $(2, n)$-bilipschitz embeddings
into $P(\Gamma)$. -/
theorem exists_hammingCube_embeddings_of_not_hasBoundedGeometry_of_boundedDegree
    [DecidableEq E] {G : Graph V E} [G.Loopless]
    (hG : HasControlledCycles G) (hdeg : HasUniformlyBoundedDegree G) {v₀ : V}
    (D : PathCoarseUnionData G v₀)
    (hnotBG : ¬ @HasBoundedGeometry (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ f : ∀ m : ℕ, HammingCube m → PathSpace D,
      (∀ (m : ℕ) (x y : HammingCube m),
        2 * dist x y ≤ @dist _ (PathSpace.metricSpace D).toDist (f m x) (f m y)) ∧
      (∀ (m : ℕ) (x y : HammingCube m),
        @dist _ (PathSpace.metricSpace D).toDist (f m x) (f m y) ≤ (n : ℝ) * dist x y) := by
  classical
  obtain ⟨B, hB⟩ := hasUniformlyBoundedDegree_iff.mp hdeg
  refine exists_hammingCube_embeddings_of_not_hasBoundedGeometry_of_fiber_bound hG D hnotBG ?_
  intro n
  refine ⟨(B + 1) ^ n, fun v γ p ↦ ?_⟩
  by_cases hp : p.1 ∈ G.vertexSet
  · obtain ⟨hfin, hcard⟩ := card_cycles_through_vertex_le_of_boundedDegree hB hp n
    have hsub : {C ∈ cyclesLeIntersecting γ n |
        cycleFirstVert γ C = p.1 ∧ cycleLastVert γ C = p.2} ⊆
        {C : Finset E | IsCycleEdgeFinset G C ∧ C.card ≤ n ∧ p.1 ∈ cycleVertexFinset G C} := by
      rintro C ⟨hCin, hs, _⟩
      obtain ⟨hCcyc, hCle, hint⟩ := mem_cyclesLeIntersecting_iff.mp hCin
      exact ⟨hCcyc, hCle, hs ▸ (cycleFirstVert_spec γ hCcyc hint).1⟩
    exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans hcard⟩
  · have hempty : {C ∈ cyclesLeIntersecting γ n |
        cycleFirstVert γ C = p.1 ∧ cycleLastVert γ C = p.2} = ∅ := by
      ext C
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hCin, hs, _⟩
      obtain ⟨hCcyc, _, hint⟩ := mem_cyclesLeIntersecting_iff.mp hCin
      have hp_in : p.1 ∈ cycleVertexFinset G C := hs ▸ (cycleFirstVert_spec γ hCcyc hint).1
      exact hp (cycleVertexFinset_subset_vertexSet hCcyc hp_in)
    rw [hempty]
    exact ⟨Set.finite_empty, by simp⟩

/-- Hamming cube extraction from unbounded geometry on loopless cactus graphs (without any
vertex-degree bound): if $P(\Gamma)$ does not have bounded geometry, then there exists $n \ge 2$
such that all Hamming cubes $(\mathbb{Z}/2\mathbb{Z})^m$ admit uniform $(2, n)$-bilipschitz
embeddings into $P(\Gamma)$. -/
theorem exists_hammingCube_embeddings_of_not_hasBoundedGeometry_of_cactus
    [DecidableEq E] {G : Graph V E} [G.Loopless]
    (hG : IsCactusGraph G) {v₀ : V} (D : PathCoarseUnionData G v₀)
    (hnotBG : ¬ @HasBoundedGeometry (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ f : ∀ m : ℕ, HammingCube m → PathSpace D,
      (∀ (m : ℕ) (x y : HammingCube m),
        2 * dist x y ≤ @dist _ (PathSpace.metricSpace D).toDist (f m x) (f m y)) ∧
      (∀ (m : ℕ) (x y : HammingCube m),
        @dist _ (PathSpace.metricSpace D).toDist (f m x) (f m y) ≤ (n : ℝ) * dist x y) := by
  classical
  refine exists_hammingCube_embeddings_of_not_hasBoundedGeometry_of_fiber_bound
    hG.hasControlledCycles D hnotBG ?_
  intro n
  refine ⟨1, fun v γ p ↦ ?_⟩
  have hsubsing : {C ∈ cyclesLeIntersecting γ n |
      cycleFirstVert γ C = p.1 ∧ cycleLastVert γ C = p.2}.Subsingleton := by
    rintro C₁ ⟨hC₁in, hs₁, ht₁⟩ C₂ ⟨hC₂in, hs₂, ht₂⟩
    by_contra hne
    obtain ⟨hC₁cyc, _, hint₁⟩ := mem_cyclesLeIntersecting_iff.mp hC₁in
    obtain ⟨hC₂cyc, _, hint₂⟩ := mem_cyclesLeIntersecting_iff.mp hC₂in
    have hp_ne : p.1 ≠ p.2 := by
      rw [← hs₁, ← ht₁]
      exact cycleFirstVert_ne_cycleLastVert γ hC₁cyc hint₁
    obtain ⟨u₁, _, c₁, hc₁, hwe₁⟩ := isCycleEdgeFinset_iff.mp hC₁cyc
    obtain ⟨u₂, _, c₂, hc₂, hwe₂⟩ := isCycleEdgeFinset_iff.mp hC₂cyc
    have hp₁_mem : p.1 ∈ {w : V | w ∈ c₁.support} ∩ {w : V | w ∈ c₂.support} :=
      ⟨(mem_cycleVertexFinset_iff_mem_support hc₁ hwe₁ p.1).mp
          (hs₁ ▸ (cycleFirstVert_spec γ hC₁cyc hint₁).1),
       (mem_cycleVertexFinset_iff_mem_support hc₂ hwe₂ p.1).mp
          (hs₂ ▸ (cycleFirstVert_spec γ hC₂cyc hint₂).1)⟩
    have hp₂_mem : p.2 ∈ {w : V | w ∈ c₁.support} ∩ {w : V | w ∈ c₂.support} :=
      ⟨(mem_cycleVertexFinset_iff_mem_support hc₁ hwe₁ p.2).mp
          (ht₁ ▸ (cycleLastVert_spec γ hC₁cyc hint₁).1),
       (mem_cycleVertexFinset_iff_mem_support hc₂ hwe₂ p.2).mp
          (ht₂ ▸ (cycleLastVert_spec γ hC₂cyc hint₂).1)⟩
    have hwe_ne : walkEdgeFinset c₁ ≠ walkEdgeFinset c₂ := by rwa [hwe₁, hwe₂]
    exact hp_ne ((isCactusGraph_iff.mp hG).2 c₁ c₂ hc₁ hc₂ hwe_ne hp₁_mem hp₂_mem)
  refine ⟨hsubsing.finite, ?_⟩
  rcases hsubsing.eq_empty_or_singleton with h | ⟨C, h⟩ <;> rw [h] <;> simp

end HammingCubeExtraction

end Papers.arxiv_2511_15855
