module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bixuan Liu, "Identifiability of VAR(1) model in a stationary setting", arXiv:2504.03466,
https://arxiv.org/abs/2504.03466. Original paper copyright (c) 2026 Bixuan Liu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2504_03466.Identifiability

import PaperLib.Analysis.Complex.UnitDiskStability
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Reconstruction Algorithms, Benchmark Examples, and Ecological Networks (`arXiv:2504.03466`)

This module completes the formalization of Bixuan Liu, *"Identifiability of VAR(1) model in a
stationary setting"* (`arXiv:2504.03466`), covering:

1. **Maximal-class identification and graph-reconstruction algorithms** (Section 4.1, Algorithms 1
   and 2):
   `computeMaximalClasses`, `coe_computeMaximalClasses_eq_maximalClasses`, `sourceCandidate`,
   `forbiddenEdges`, `possibleEdges`, `reconstructGraphs`, and exact reconstruction soundness
   `mem_reconstructGraphs_iff`.
2. **Global non-identifiability and dense precision matrices** (Section 1 GGM remark & Section 2.2
   Example `\label{eg:glb_iden}`):
   `realSpectralRadius_lt_one_of_row_sum_lt_one`, exact witness matrices on
   `exampleVeeFinThree` and `exampleUpperTriFinThree` yielding identical stationary covariance
   `sigmaOf Λ₁ 1 = sigmaOf Λ₂ 1` (`not_globallyIdentifiable_exampleGlobalNonIden`) whose inverse
   precision matrix `(sigmaOf Λ₁ 1)⁻¹` has all nine entries strictly nonzero
   (`precision_complete_exampleGlobalNonIden`).
3. **Section 5 identifiability and dimension examples**:
   - Section 5.1 Example: multi-edge 4-node graphs `exampleMCIden1` and
     `exampleMCIden2` proved generically identifiable via Theorem `thm:iden_maxc`
     (`genIdentifiable_exampleMCIden`).
   - Section 5.2 Example (`Eg_dim`): 5-node graph `exampleDimFinFive` with `nrCount = 10`,
     `ncPrime = 12`, and `modelDim = 10` (`modelDim_exampleDimFinFive`).
   - Section 5.3 Example: 4-graph family `exampleFamilyFinFour` combining
     dimension-difference, equal-dimension maximal-class, and multi-edge incomparable maximal-class
     criteria (`genIdentifiableMax_exampleFamilyFinFour`).
4. **Ecological network propositions** (Section 6):
   - Section 6.1 Proposition (`genIdentifiableMax_of_isDirectedBipartite`) and the 10-species
     hierarchical trophic network `exampleTrophicFinTen`.
   - Section 6.2 unclassified bipartite networks: failure of generic identifiability without prior
     resource/consumer classification (`not_genIdentifiableMax_unclassifiedBipartiteFinTwo`) and
     unique-resource recovery per non-isolated maximal class
     (`existsUnique_resource_of_mem_maximalClasses_isDirectedBipartite`).
   - Section 6.3 network resilience Proposition
     (`sigmaOf_eq_zero_of_pairwise_disjoint_maximalClasses`).

## Main declarations

- `Papers.arxiv_2504_03466.computeMaximalClasses`,
  `Papers.arxiv_2504_03466.coe_computeMaximalClasses_eq_maximalClasses`,
  `Papers.arxiv_2504_03466.sourceCandidate`, `Papers.arxiv_2504_03466.forbiddenEdges`,
  `Papers.arxiv_2504_03466.possibleEdges`, `Papers.arxiv_2504_03466.reconstructGraphs`,
  `Papers.arxiv_2504_03466.mem_reconstructGraphs_iff`
- `Papers.arxiv_2504_03466.realSpectralRadius_lt_one_of_row_sum_lt_one`,
  `Papers.arxiv_2504_03466.exampleUpperTriFinThree`,
  `Papers.arxiv_2504_03466.not_globallyIdentifiable_exampleGlobalNonIden`,
  `Papers.arxiv_2504_03466.precision_complete_exampleGlobalNonIden`
- `Papers.arxiv_2504_03466.exampleMCIden1`, `Papers.arxiv_2504_03466.exampleMCIden2`,
  `Papers.arxiv_2504_03466.genIdentifiable_exampleMCIden`,
  `Papers.arxiv_2504_03466.exampleDimFinFive`,
  `Papers.arxiv_2504_03466.modelDim_exampleDimFinFive`,
  `Papers.arxiv_2504_03466.exampleFamilyFinFour`,
  `Papers.arxiv_2504_03466.genIdentifiableMax_exampleFamilyFinFour`
- `Papers.arxiv_2504_03466.genIdentifiableMax_of_isDirectedBipartite`,
  `Papers.arxiv_2504_03466.exampleTrophicFinTen`,
  `Papers.arxiv_2504_03466.not_genIdentifiableMax_unclassifiedBipartiteFinTwo`,
  `Papers.arxiv_2504_03466.existsUnique_resource_of_mem_maximalClasses_isDirectedBipartite`,
  `Papers.arxiv_2504_03466.sigmaOf_eq_zero_of_pairwise_disjoint_maximalClasses`

## Source correspondence

- `main.tex` (`arXiv:2504.03466`):
  - Section 1 GGM remark & Section 2.2 `\label{eg:glb_iden}`:
    `not_globallyIdentifiable_exampleGlobalNonIden`, `precision_complete_exampleGlobalNonIden`.
  - Section 4.1 Algorithms 1 & 2:
    `computeMaximalClasses`, `reconstructGraphs`, `mem_reconstructGraphs_iff`.
  - Section 5.1 `\label{fig:MC_iden}`, Section 5.2 `Eg_dim`, Section 5.3 `\label{fig:fam_iden}`:
    `genIdentifiable_exampleMCIden`, `modelDim_exampleDimFinFive`,
    `genIdentifiableMax_exampleFamilyFinFour`.
  - Section 6.1–6.3 Propositions and Examples:
    `genIdentifiableMax_of_isDirectedBipartite`, `exampleTrophicFinTen`,
    `not_genIdentifiableMax_unclassifiedBipartiteFinTwo`,
    `existsUnique_resource_of_mem_maximalClasses_isDirectedBipartite`,
    `sigmaOf_eq_zero_of_pairwise_disjoint_maximalClasses`, `exampleEcoNetA`, `exampleEcoNetB`.

## Formalization Notes

See `README.md#formalization-notes` for the two verified discrepancies formalized in Section 5
below (`exists_fin_five_disjoint_maximalClasses_sigmaOf_ne_zero` for the Section 6.3 resilience
Proposition when a third maximal class overlaps two disjoint maximal classes, and
`two_smul_one_notMem_interactionSpace` / `half_smul_one_mem_interactionSpace` for the spectral
radius of scalar-identity determinant witnesses).
-/

@[expose] public section

open Filter Relation Set
open scoped Matrix Kronecker ENNReal NNReal Topology

namespace Papers.arxiv_2504_03466

/-! ### 1. Algorithms 1 and 2: Computing Maximal Classes and Reconstructing Graphs -/

section ReconstructionAlgorithms

/-- **Algorithm 1**: compute the finite family of maximal classes of a finite
digraph `G` by identifying source nodes (`deg_+ = 0` on condensed SCCs) and collecting all vertices
reachable from each source. -/
noncomputable def computeMaximalClasses {V : Type*} [Fintype V] (G : Digraph V) :
    Finset (Finset V) := by
  classical
  exact ((Finset.univ : Finset V).filter (IsSourceNode G)).image fun s ↦
    Finset.univ.filter fun v ↦ ReflTransGen G.Adj s v

/-- Membership characterization for `computeMaximalClasses G`. -/
theorem mem_computeMaximalClasses_iff {V : Type*} [Fintype V] {G : Digraph V} {F : Finset V} :
    F ∈ computeMaximalClasses G ↔ (F : Set V) ∈ maximalClasses G := by
  classical
  have hdef : computeMaximalClasses G =
      ((Finset.univ : Finset V).filter (IsSourceNode G)).image fun s ↦
        Finset.univ.filter fun v ↦ ReflTransGen G.Adj s v := by
    rw [computeMaximalClasses]
  rw [hdef, Finset.mem_image, mem_maximalClasses_iff]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [Finset.mem_filter] at hs
    refine ⟨s, hs.2, ?_⟩
    ext v; simp [mem_reachableSet_iff]
  · rintro ⟨s, hs, hFs⟩
    refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, ?_⟩
    ext v
    have hv : v ∈ (F : Set V) ↔ v ∈ reachableSet G s := by rw [hFs]
    simpa [mem_reachableSet_iff] using hv.symm

/-- Soundness and completeness of **Algorithm 1**: coercing each `Finset V` in
`computeMaximalClasses G` to `Set V` recovers `maximalClasses G` exactly. -/
theorem coe_computeMaximalClasses_eq_maximalClasses {V : Type*} [Fintype V] (G : Digraph V) :
    (((computeMaximalClasses G : Set (Finset V)).image ((↑) : Finset V → Set V))) =
      maximalClasses G := by
  classical
  ext M
  simp only [Set.mem_image, Finset.mem_coe, mem_computeMaximalClasses_iff]
  exact ⟨fun ⟨F, hF, hFM⟩ ↦ hFM ▸ hF, fun hM ↦ ⟨M.toFinset, by simpa using hM, M.coe_toFinset⟩⟩

/-- Two finite digraphs have equal `computeMaximalClasses` if and only if they have equal
`maximalClasses`. -/
theorem computeMaximalClasses_eq_iff {V : Type*} [Fintype V] {G₁ G₂ : Digraph V} :
    computeMaximalClasses G₁ = computeMaximalClasses G₂ ↔
      maximalClasses G₁ = maximalClasses G₂ := by
  refine ⟨fun h ↦ by
      rw [← coe_computeMaximalClasses_eq_maximalClasses,
        ← coe_computeMaximalClasses_eq_maximalClasses, h],
    fun h ↦ ?_⟩
  ext F
  rw [mem_computeMaximalClasses_iff, mem_computeMaximalClasses_iff, h]

/-- **Algorithm 2, Lines 4–6**: candidate source subset `S_k` of a
target maximal class `M ∈ MC`, consisting of vertices in `M` belonging to no other `M' ∈ MC`. -/
def sourceCandidate {V : Type*} [DecidableEq V] (MC : Finset (Finset V)) (M : Finset V) :
    Finset V :=
  M.filter fun v ↦ ∀ M' ∈ MC, M' ≠ M → v ∉ M'

/-- **Algorithm 2, Lines 8–16**: forbidden edges `(u, v) ∈ V × V` that
either exit some `M ∈ MC` (`u ∈ M ∧ v ∉ M`) or enter `sourceCandidate MC M` from outside
`sourceCandidate MC M`. -/
def forbiddenEdges {V : Type*} [Fintype V] [DecidableEq V] (MC : Finset (Finset V)) :
    Finset (V × V) :=
  Finset.univ.filter fun e ↦
    ∃ M ∈ MC, (e.1 ∈ M ∧ e.2 ∉ M) ∨ (e.2 ∈ sourceCandidate MC M ∧ e.1 ∉ sourceCandidate MC M)

/-- **Algorithm 2, Line 17**: allowable edges
`(V × V) \ forbiddenEdges`. -/
def possibleEdges {V : Type*} [Fintype V] [DecidableEq V] (MC : Finset (Finset V)) :
    Finset (V × V) :=
  Finset.univ \ forbiddenEdges MC

/-- **Algorithm 2**: reconstruct the finite set of all directed graphs
`G : Digraph V` whose family of maximal classes equals `MC` by enumerating subsets
`E ⊆ possibleEdges MC` and filtering via Algorithm 1 (`computeMaximalClasses`). -/
noncomputable def reconstructGraphs {V : Type*} [Fintype V] [DecidableEq V]
    (MC : Finset (Finset V)) : Finset (Digraph V) := by
  classical
  exact ((possibleEdges MC).powerset.image fun E : Finset (V × V) ↦
    Digraph.ofArcSet (E : Set (V × V))).filter fun G ↦ computeMaximalClasses G = MC

/-- Every edge of a digraph `G` with `computeMaximalClasses G = MC` belongs to `possibleEdges MC`
(pruning soundness of Algorithm 2, Lines 8–17). -/
theorem edgeFinset_subset_possibleEdges {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    {MC : Finset (Finset V)} (hMC : computeMaximalClasses G = MC) :
    edgeFinset G ⊆ possibleEdges MC := by
  intro ⟨u, v⟩ huv
  have hadj : G.Adj u v := mem_edgeFinset_iff.mp huv
  have hmax : ∀ M ∈ MC, (M : Set V) ∈ maximalClasses G := fun M hM ↦
    mem_computeMaximalClasses_iff.mp (hMC ▸ hM)
  have hclosed : ∀ M ∈ MC, u ∈ M → v ∈ M := fun M hM huM ↦ by
    obtain ⟨s, _, hMs⟩ := mem_maximalClasses_iff.mp (hmax M hM)
    have hu_set : u ∈ (M : Set V) := huM
    rw [hMs, mem_reachableSet_iff] at hu_set
    have hv_set : v ∈ (M : Set V) := by rw [hMs, mem_reachableSet_iff]; exact hu_set.tail hadj
    exact hv_set
  rw [possibleEdges, Finset.mem_sdiff]
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [forbiddenEdges, Finset.mem_filter]
  rintro ⟨_, M, hM, ⟨huM, hvM⟩ | ⟨hvS, huS⟩⟩
  · exact hvM (hclosed M hM huM)
  · have hv_prop : v ∈ M ∧ ∀ M' ∈ MC, M' ≠ M → v ∉ M' := by
      simpa [sourceCandidate] using hvS
    obtain ⟨M₁_set, hM₁_set, hu₁_set⟩ := exists_mem_maximalClasses_of_vertex G u
    rw [← coe_computeMaximalClasses_eq_maximalClasses, hMC] at hM₁_set
    obtain ⟨M₁, hM₁, rfl⟩ := hM₁_set
    have hu₁ : u ∈ M₁ := hu₁_set
    have hv₁ : v ∈ M₁ := hclosed M₁ hM₁ hu₁
    have hM₁_eq : M₁ = M := by_contra fun hne ↦ hv_prop.2 M₁ hM₁ hne hv₁
    subst hM₁_eq
    have hu_all : ∀ M' ∈ MC, M' ≠ M₁ → u ∉ M' := fun M' hM' hne hu' ↦
      hv_prop.2 M' hM' hne (hclosed M' hM' hu')
    exact huS (by simpa [sourceCandidate] using ⟨hu₁, hu_all⟩)

/-- **Exact Soundness and Completeness of Algorithm 2**: a digraph `G`
belongs to `reconstructGraphs MC` if and only if `computeMaximalClasses G = MC` (equivalently,
`maximalClasses G = (MC : Set (Finset V)).image (↑)`). -/
theorem mem_reconstructGraphs_iff {V : Type*} [Fintype V] [DecidableEq V]
    {MC : Finset (Finset V)} {G : Digraph V} :
    G ∈ reconstructGraphs MC ↔ computeMaximalClasses G = MC := by
  classical
  have hdef : reconstructGraphs MC =
      ((possibleEdges MC).powerset.image fun E : Finset (V × V) ↦
        Digraph.ofArcSet (E : Set (V × V))).filter fun G ↦ computeMaximalClasses G = MC := by
    rw [reconstructGraphs]
  rw [hdef, Finset.mem_filter, Finset.mem_image]
  refine ⟨fun ⟨_, h⟩ ↦ h,
    fun hMC ↦ ⟨⟨edgeFinset G, Finset.mem_powerset.mpr (edgeFinset_subset_possibleEdges hMC), ?_⟩,
      hMC⟩⟩
  ext u v
  simp [Digraph.ofArcSet_adj, mem_edgeFinset_iff]

end ReconstructionAlgorithms

/-! ### 2. Spectral-Radius Helper, Global Non-Identifiability (`eg:glb_iden`) & Precision Matrix -/

section GlobalNonIdentifiability

/-- Sufficient condition for Schur stability (`realSpectralRadius A < 1`): every row of `A` has
absolute `ℓ¹`-sum strictly less than `1`. -/
theorem realSpectralRadius_lt_one_of_row_sum_lt_one {V : Type*} [Fintype V] {A : Matrix V V ℝ}
    (h : ∀ i : V, ∑ j : V, |A i j| < 1) : realSpectralRadius A < 1 := by
  classical
  open scoped Matrix.Norms.Operator in
  rw [realSpectralRadius_def, spectrum.spectralRadius_eq_gelfandRadius]
  have hnorm : ‖(A.map Complex.ofReal) ^ 1‖ < 1 := by
    rw [pow_one, Matrix.linfty_opNorm_def, ← NNReal.coe_one, NNReal.coe_lt_coe,
      Finset.sup_lt_iff zero_lt_one]
    intro i _
    rw [← NNReal.coe_lt_coe, NNReal.coe_sum, NNReal.coe_one]
    simpa [Complex.norm_real, Real.norm_eq_abs] using h i
  have hpow : gelfandRadius (A.map Complex.ofReal) ^ 1 < 1 :=
    (gelfandRadius_pow_le_norm_pow (A.map Complex.ofReal) one_ne_zero).trans_lt hnorm
  rw [pow_one] at hpow
  exact ENNReal.ofReal_lt_one.mpr hpow

/-- Upper-triangular 3-node digraph (`{(0,0), (1,1), (2,2), (0,1), (0,2), (1,2)}`) matching the
second graph support in Example `eg:glb_iden` (`main.tex`, lines 339–343). -/
def exampleUpperTriFinThree : Digraph (Fin 3) :=
  Digraph.ofArcSet {(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)}

theorem exampleUpperTriFinThree_def :
    exampleUpperTriFinThree =
      Digraph.ofArcSet {(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)} := rfl

@[simp, grind =]
theorem exampleUpperTriFinThree_adj (u v : Fin 3) :
    exampleUpperTriFinThree.Adj u v ↔
      u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) := by
  rw [exampleUpperTriFinThree_def, Digraph.ofArcSet_adj]
  fin_cases u <;> fin_cases v <;> decide

theorem hasSelfLoops_exampleUpperTriFinThree : HasSelfLoops exampleUpperTriFinThree :=
  fun v ↦ (exampleUpperTriFinThree_adj v v).mpr (.inl rfl)

theorem noMultiEdges_exampleUpperTriFinThree : NoMultiEdges exampleUpperTriFinThree := by
  intro i j _ hij hji; fin_cases i <;> fin_cases j <;> simp_all

private lemma realSpectralRadius_lt_one_of_fin_three_tri {A : Matrix (Fin 3) (Fin 3) ℝ}
    (h10 : A 1 0 = 0) (h20 : A 2 0 = 0) (htri : A 2 1 = 0 ∨ A 1 2 = 0)
    (h0 : |A 0 0| < 1) (h1 : |A 1 1| < 1) (h2 : |A 2 2| < 1) :
    realSpectralRadius A < 1 := by
  have hmap : A.map Complex.ofReal = A.map Complex.ofRealHom := rfl
  rw [realSpectralRadius_def, hmap, ← Matrix.isSchurStable_iff_spectralRadius_lt_one,
    Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk, Polynomial.hasRootsInUnitDisk_iff]
  have hchar : A.charpoly =
      (Polynomial.X - Polynomial.C (A 0 0)) *
        (Polynomial.X - Polynomial.C (A 1 1)) *
        (Polynomial.X - Polynomial.C (A 2 2)) := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, h10, h20, map_zero, sub_zero, zero_sub]
    rcases htri with h21 | h12
    · rw [h21, map_zero]; ring
    · rw [h12, map_zero]; ring
  intro z hz
  rw [hchar, map_mul, map_mul, mul_eq_zero, mul_eq_zero] at hz
  have hroot : ∀ {r : ℝ}, |r| < 1 →
      Polynomial.aeval z (Polynomial.X - Polynomial.C r) = 0 → ‖z‖ < 1 := by
    intro r hr hzr
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      Complex.real_smul, mul_one, sub_eq_zero] at hzr
    rw [hzr, Complex.norm_real, Real.norm_eq_abs]
    exact hr
  rcases hz with (hz0 | hz1) | hz2
  · exact hroot h0 hz0
  · exact hroot h1 hz1
  · exact hroot h2 hz2

/-- First interaction matrix `Λ₁` on `exampleVeeFinThree` from Example 1 (`\label{eg:glb_iden}`,
`main.tex` lines 335–339). -/
noncomputable def exampleGlobalLambda1 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1 / 2, 7 / 10, 0], ![0, 9 / 10, 0], ![0, 4 / 5, 2 / 5]]

theorem exampleGlobalLambda1_def :
    exampleGlobalLambda1 =
      Matrix.of ![![1 / 2, 7 / 10, 0], ![0, 9 / 10, 0], ![0, 4 / 5, 2 / 5]] := rfl

/-- Second interaction matrix `Λ₂` on `exampleUpperTriFinThree` from Example 1
(`\label{eg:glb_iden}`, `main.tex` lines 339–344): exact algebraic upper-triangular realization
over `ℝ` solving `Σ = Λ₂ᵀ Σ Λ₂ + I₃` with positive diagonal entries (rounding to
`[0.50, 0.67, -0.01; 0.00, 0.94, 0.02; 0.00, 0.00, 0.38]` to two decimal places). -/
noncomputable def exampleGlobalLambda2 : Matrix (Fin 3) (Fin 3) ℝ :=
  let d := Real.sqrt (950617 / 1077100)
  let f := Real.sqrt (3489804 / 23765425)
  let e := (2299 / 86168) * (d⁻¹ - f)
  Matrix.of ![![1 / 2, (7 / 11) * (2 - d), -(7 / 11) * e], ![0, d, e], ![0, 0, f]]

theorem exampleGlobalLambda2_def :
    exampleGlobalLambda2 =
      let d := Real.sqrt (950617 / 1077100)
      let f := Real.sqrt (3489804 / 23765425)
      let e := (2299 / 86168) * (d⁻¹ - f)
      Matrix.of ![![1 / 2, (7 / 11) * (2 - d), -(7 / 11) * e], ![0, d, e], ![0, 0, f]] := rfl

/-- Exact stationary covariance matrix `Σ = φ(Λ₁, 1) = φ(Λ₂, 1)` from Example 1
(`\label{eg:glb_iden}`, rounding to `[1.33, 0.85, 0.00; 0.85, 22.85, 0.60; 0.00, 0.60, 1.19]` in
`main.tex` lines 347–351). -/
noncomputable def exampleGlobalSigma : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![4 / 3, 28 / 33, 0], ![28 / 33, 100288 / 4389, 25 / 42], ![0, 25 / 42, 25 / 21]]

theorem exampleGlobalSigma_def :
    exampleGlobalSigma =
      Matrix.of ![![4 / 3, 28 / 33, 0], ![28 / 33, 100288 / 4389, 25 / 42],
        ![0, 25 / 42, 25 / 21]] := rfl

theorem exampleGlobalLambda1_mem_interactionSpace :
    exampleGlobalLambda1 ∈ interactionSpace exampleVeeFinThree := by
  refine ⟨realSpectralRadius_lt_one_of_fin_three_tri (by simp [exampleGlobalLambda1])
    (by simp [exampleGlobalLambda1]) (.inr (by simp [exampleGlobalLambda1]))
    (by simp [exampleGlobalLambda1]; norm_num) (by simp [exampleGlobalLambda1]; norm_num)
    (by simp [exampleGlobalLambda1]; norm_num), fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp [exampleGlobalLambda1] at hij ⊢

theorem exampleGlobalLambda2_mem_interactionSpace :
    exampleGlobalLambda2 ∈ interactionSpace exampleUpperTriFinThree := by
  have hd_lt : |Real.sqrt (950617 / 1077100)| < 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [Real.sqrt_nonneg (950617 / 1077100),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 950617 / 1077100)]
  have hf_lt : |Real.sqrt (3489804 / 23765425)| < 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [Real.sqrt_nonneg (3489804 / 23765425),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3489804 / 23765425)]
  refine ⟨realSpectralRadius_lt_one_of_fin_three_tri (by simp [exampleGlobalLambda2])
    (by simp [exampleGlobalLambda2]) (.inl (by simp [exampleGlobalLambda2]))
    (by simp [exampleGlobalLambda2]; norm_num) (by simpa [exampleGlobalLambda2] using hd_lt)
    (by simpa [exampleGlobalLambda2] using hf_lt), fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp [exampleGlobalLambda2] at hij ⊢

theorem sigmaOf_exampleGlobalLambda1 :
    sigmaOf exampleGlobalLambda1 1 = exampleGlobalSigma := by
  have hu := isUnit_one_sub_kronecker_transpose_of_realSpectralRadius_lt_one
    exampleGlobalLambda1_mem_interactionSpace.1
  symm
  rw [← sigmaOf_unique hu]
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.smul_apply,
    one_smul]
  fin_cases i <;> fin_cases j <;>
    simp [exampleGlobalLambda1, exampleGlobalSigma] <;> norm_num

theorem sigmaOf_exampleGlobalLambda2 :
    sigmaOf exampleGlobalLambda2 1 = exampleGlobalSigma := by
  have hu := isUnit_one_sub_kronecker_transpose_of_realSpectralRadius_lt_one
    exampleGlobalLambda2_mem_interactionSpace.1
  symm
  rw [← sigmaOf_unique hu]
  let d : ℝ := Real.sqrt (950617 / 1077100)
  let f : ℝ := Real.sqrt (3489804 / 23765425)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by norm_num)
  have hd_ne : d ≠ 0 := hd_pos.ne'
  have hd_sq : d ^ 2 = 950617 / 1077100 := Real.sq_sqrt (by norm_num)
  have hf_sq : f ^ 2 = 3489804 / 23765425 := Real.sq_sqrt (by norm_num)
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.smul_apply,
    one_smul]
  fin_cases i <;> fin_cases j <;>
    simp only [exampleGlobalLambda2, exampleGlobalSigma, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Matrix.one_apply, Fin.isValue, ↓reduceIte]
  · norm_num
  · change 28 / 33 = ((1 / 2) * (4 / 3) + 0 * (28 / 33) + 0 * 0) * ((7 / 11) * (2 - d)) +
      ((1 / 2) * (28 / 33) + 0 * (100288 / 4389) + 0 * (25 / 42)) * d +
      ((1 / 2) * 0 + 0 * (25 / 42) + 0 * (25 / 21)) * 0 + 0
    ring
  · change (0 : ℝ) =
      ((1 / 2) * (4 / 3) + 0 * (28 / 33) + 0 * 0) * (-(7 / 11) * ((2299 / 86168) * (d⁻¹ - f))) +
      ((1 / 2) * (28 / 33) + 0 * (100288 / 4389) + 0 * (25 / 42)) * ((2299 / 86168) * (d⁻¹ - f)) +
      ((1 / 2) * 0 + 0 * (25 / 42) + 0 * (25 / 21)) * f + 0
    ring
  · change 28 / 33 =
      (((7 / 11) * (2 - d)) * (4 / 3) + d * (28 / 33) + 0 * 0) * (1 / 2) +
      (((7 / 11) * (2 - d)) * (28 / 33) + d * (100288 / 4389) + 0 * (25 / 42)) * 0 +
      (((7 / 11) * (2 - d)) * 0 + d * (25 / 42) + 0 * (25 / 21)) * 0 + 0
    ring
  · change 100288 / 4389 =
      (((7 / 11) * (2 - d)) * (4 / 3) + d * (28 / 33) + 0 * 0) * ((7 / 11) * (2 - d)) +
      (((7 / 11) * (2 - d)) * (28 / 33) + d * (100288 / 4389) + 0 * (25 / 42)) * d +
      (((7 / 11) * (2 - d)) * 0 + d * (25 / 42) + 0 * (25 / 21)) * 0 + 1
    linear_combination -(1077100 / 48279 : ℝ) * hd_sq
  · change 25 / 42 =
      (((7 / 11) * (2 - d)) * (4 / 3) + d * (28 / 33) + 0 * 0) *
        (-(7 / 11) * ((2299 / 86168) * (d⁻¹ - f))) +
      (((7 / 11) * (2 - d)) * (28 / 33) + d * (100288 / 4389) + 0 * (25 / 42)) *
        ((2299 / 86168) * (d⁻¹ - f)) +
      (((7 / 11) * (2 - d)) * 0 + d * (25 / 42) + 0 * (25 / 21)) * f + 0
    field_simp
    ring
  · change (0 : ℝ) =
      ((-(7 / 11) * ((2299 / 86168) * (d⁻¹ - f))) * (4 / 3) +
        ((2299 / 86168) * (d⁻¹ - f)) * (28 / 33) + f * 0) * (1 / 2) +
      ((-(7 / 11) * ((2299 / 86168) * (d⁻¹ - f))) * (28 / 33) +
        ((2299 / 86168) * (d⁻¹ - f)) * (100288 / 4389) + f * (25 / 42)) * 0 +
      ((-(7 / 11) * ((2299 / 86168) * (d⁻¹ - f))) * 0 +
        ((2299 / 86168) * (d⁻¹ - f)) * (25 / 42) + f * (25 / 21)) * 0 + 0
    ring
  · change 25 / 42 =
      ((-(7 / 11) * ((2299 / 86168) * (d⁻¹ - f))) * (4 / 3) +
        ((2299 / 86168) * (d⁻¹ - f)) * (28 / 33) + f * 0) * ((7 / 11) * (2 - d)) +
      ((-(7 / 11) * ((2299 / 86168) * (d⁻¹ - f))) * (28 / 33) +
        ((2299 / 86168) * (d⁻¹ - f)) * (100288 / 4389) + f * (25 / 42)) * d +
      ((-(7 / 11) * ((2299 / 86168) * (d⁻¹ - f))) * 0 +
        ((2299 / 86168) * (d⁻¹ - f)) * (25 / 42) + f * (25 / 21)) * 0 + 0
    field_simp
    ring
  · change 25 / 21 =
      ((-(7 / 11) * ((2299 / 86168) * (d⁻¹ - f))) * (4 / 3) +
        ((2299 / 86168) * (d⁻¹ - f)) * (28 / 33) + f * 0) *
        (-(7 / 11) * ((2299 / 86168) * (d⁻¹ - f))) +
      ((-(7 / 11) * ((2299 / 86168) * (d⁻¹ - f))) * (28 / 33) +
        ((2299 / 86168) * (d⁻¹ - f)) * (100288 / 4389) + f * (25 / 42)) *
        ((2299 / 86168) * (d⁻¹ - f)) +
      ((-(7 / 11) * ((2299 / 86168) * (d⁻¹ - f))) * 0 +
        ((2299 / 86168) * (d⁻¹ - f)) * (25 / 42) + f * (25 / 21)) * f + 1
    field_simp
    ring_nf
    rw [hd_sq, hf_sq]
    norm_num

/-- **Example `eg:glb_iden`**: the distinct graphs `exampleVeeFinThree` and
`exampleUpperTriFinThree` yield the same stationary covariance matrix `exampleGlobalSigma`, so the
pair is not globally identifiable. -/
theorem not_globallyIdentifiable_exampleGlobalNonIden :
    exampleVeeFinThree ≠ exampleUpperTriFinThree ∧
      exampleGlobalSigma ∈ var1Model exampleVeeFinThree ∩ var1Model exampleUpperTriFinThree ∧
      ¬ GloballyIdentifiable
          ![var1Model exampleVeeFinThree, var1Model exampleUpperTriFinThree] := by
  have hne : exampleVeeFinThree ≠ exampleUpperTriFinThree := by
    intro h
    have hadj : exampleVeeFinThree.Adj 2 1 := by simp
    rw [h] at hadj
    simp at hadj
  have hmem : exampleGlobalSigma ∈
      var1Model exampleVeeFinThree ∩ var1Model exampleUpperTriFinThree :=
    ⟨⟨exampleGlobalLambda1, exampleGlobalLambda1_mem_interactionSpace, 1, zero_lt_one,
        sigmaOf_exampleGlobalLambda1.symm⟩,
      ⟨exampleGlobalLambda2, exampleGlobalLambda2_mem_interactionSpace, 1, zero_lt_one,
        sigmaOf_exampleGlobalLambda2.symm⟩⟩
  refine ⟨hne, hmem, fun hglob ↦ ?_⟩
  have hemp := hglob 0 1 (by decide)
  exact Set.notMem_empty exampleGlobalSigma (hemp ▸ hmem)

/-- **Section 1 GGM Contrast (`main.tex`, line 219)**: although `exampleGlobalLambda1` is sparse
(`exampleGlobalLambda1 0 2 = 0`), the stationary precision matrix `exampleGlobalSigma⁻¹` is
invertible and has all nine entries strictly nonzero (its undirected support is complete). -/
theorem precision_complete_exampleGlobalNonIden :
    exampleGlobalLambda1 0 2 = 0 ∧ IsUnit exampleGlobalSigma.det ∧
      ∀ i j : Fin 3, exampleGlobalSigma⁻¹ i j ≠ 0 := by
  have hdet_ne : exampleGlobalSigma.det ≠ 0 := by
    rw [Matrix.det_fin_three]
    simp [exampleGlobalSigma]
    norm_num
  have hdet : IsUnit exampleGlobalSigma.det := isUnit_iff_ne_zero.mpr hdet_ne
  refine ⟨by simp [exampleGlobalLambda1], hdet, fun i j ↦ ?_⟩
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', mul_ne_zero_iff]
  refine ⟨inv_ne_zero hdet_ne, ?_⟩
  rw [Matrix.adjugate_fin_three]
  fin_cases i <;> fin_cases j <;>
    simp [exampleGlobalSigma] <;> norm_num

end GlobalNonIdentifiability

/-! ### 3. Section 5 Concrete Examples (`fig:MC_iden`, `Eg_dim`, and `fig:fam_iden`) -/

section SectionFiveExamples

private lemma reflTransGen_subset_closed {V : Type*} {G : Digraph V} {S : Set V}
    (hclosed : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S) {a : V} (ha : a ∈ S) {z : V}
    (hz : ReflTransGen G.Adj a z) : z ∈ S := by
  induction hz with
  | refl => exact ha
  | tail _ hxy ih => exact hclosed _ ih _ hxy

/-- First 4-node graph `G₁` from Section 5.1 Example (`\label{fig:MC_iden}`, `main.tex` lines
1261–1283 & Table 1 row 3): contains multi-edge `0 ↔ 1` and has maximal classes
`{{0, 1, 2}, {2, 3}}`. -/
def exampleMCIden1 : Digraph (Fin 4) :=
  Digraph.ofArcSet {(0, 0), (1, 1), (2, 2), (3, 3), (0, 1), (1, 0), (1, 2), (3, 2)}

/-- Second 4-node graph `G₂` from Section 5.1 Example: contains multi-edge
`2 ↔ 3` and has maximal classes `{{0, 1}, {1, 2, 3}}`. -/
def exampleMCIden2 : Digraph (Fin 4) :=
  Digraph.ofArcSet {(0, 0), (1, 1), (2, 2), (3, 3), (0, 1), (2, 3), (3, 2), (2, 1)}

@[simp, grind =]
theorem exampleMCIden1_adj (u v : Fin 4) :
    exampleMCIden1.Adj u v ↔
      u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 3 ∧ v = 2) := by
  rw [exampleMCIden1, Digraph.ofArcSet_adj]; fin_cases u <;> fin_cases v <;> decide

@[simp, grind =]
theorem exampleMCIden2_adj (u v : Fin 4) :
    exampleMCIden2.Adj u v ↔
      u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by
  rw [exampleMCIden2, Digraph.ofArcSet_adj]; fin_cases u <;> fin_cases v <;> decide

theorem hasSelfLoops_exampleMCIden1 : HasSelfLoops exampleMCIden1 :=
  fun v ↦ (exampleMCIden1_adj v v).mpr (.inl rfl)

theorem hasSelfLoops_exampleMCIden2 : HasSelfLoops exampleMCIden2 :=
  fun v ↦ (exampleMCIden2_adj v v).mpr (.inl rfl)

theorem not_noMultiEdges_exampleMCIden1 : ¬ NoMultiEdges exampleMCIden1 :=
  fun h ↦ h 0 1 (by decide) (by simp) (by simp)

theorem maximalClasses_exampleMCIden1 :
    maximalClasses exampleMCIden1 = {{0, 1, 2}, {2, 3}} := by
  have h01 : ReflTransGen exampleMCIden1.Adj 0 1 := .single (by simp)
  have h10 : ReflTransGen exampleMCIden1.Adj 1 0 := .single (by simp)
  have h12 : ReflTransGen exampleMCIden1.Adj 1 2 := .single (by simp)
  have h32 : ReflTransGen exampleMCIden1.Adj 3 2 := .single (by simp)
  have hsrc0 : IsSourceNode exampleMCIden1 0 := by
    rw [isSourceNode_iff_forall_reflTransGen]; intro u hu0
    have hnot20 : ¬ ReflTransGen exampleMCIden1.Adj 2 0 := fun h ↦ by
      have hm := reflTransGen_subset_closed (G := exampleMCIden1) (S := {2})
        (by intro a ha b hab; subst ha; fin_cases b <;> simp at hab ⊢) rfl h
      exact absurd hm (by decide)
    have hnot30 : ¬ ReflTransGen exampleMCIden1.Adj 3 0 := fun h ↦ by
      have hm := reflTransGen_subset_closed (G := exampleMCIden1) (S := {2, 3})
        (by intro a ha b hab; rcases ha with rfl | rfl <;> fin_cases b <;> simp at hab ⊢)
        (.inr rfl) h
      rcases hm with hm | hm <;> exact absurd hm (by decide)
    fin_cases u
    · exact .refl
    · exact h01
    · exact (hnot20 hu0).elim
    · exact (hnot30 hu0).elim
  have h10_scc : exampleMCIden1.toSCC 1 = exampleMCIden1.toSCC 0 :=
    Digraph.toSCC_eq_iff.mpr ⟨h10, h01⟩
  have hsrc3 : IsSourceNode exampleMCIden1 3 :=
    isSourceNode_of_forall_ne_not_adj fun u hne huv ↦ by fin_cases u <;> simp at hne huv
  have hnsrc2 : ¬ IsSourceNode exampleMCIden1 2 := fun h2 ↦ by
    have h23 := (isSourceNode_iff_forall_reflTransGen.mp h2) 3 h32
    have hm := reflTransGen_subset_closed (G := exampleMCIden1) (S := {2})
      (by intro a ha b hab; subst ha; fin_cases b <;> simp at hab ⊢) rfl h23
    exact absurd hm (by decide)
  have hR0 : reachableSet exampleMCIden1 0 = {0, 1, 2} := by
    ext x; rw [mem_reachableSet_iff]
    refine ⟨reflTransGen_subset_closed (S := {0, 1, 2})
      (by intro a ha b hab; rcases ha with rfl | rfl | rfl <;> fin_cases b <;> simp at hab ⊢)
      (by simp), ?_⟩
    rintro (rfl | rfl | rfl); exacts [.refl, h01, h01.trans h12]
  have hR3 : reachableSet exampleMCIden1 3 = {2, 3} := by
    ext x; rw [mem_reachableSet_iff]
    refine ⟨reflTransGen_subset_closed (S := {2, 3})
      (by intro a ha b hab; rcases ha with rfl | rfl <;> fin_cases b <;> simp at hab ⊢)
      (by simp), ?_⟩
    rintro (rfl | rfl); exacts [h32, .refl]
  ext M; rw [mem_maximalClasses_iff]; constructor
  · rintro ⟨s, hs, rfl⟩
    fin_cases s
    · exact .inl hR0
    · change reachableSet exampleMCIden1 1 ∈ _; rw [reachableSet_eq_of_toSCC_eq h10_scc]
      exact .inl hR0
    · exact (hnsrc2 hs).elim
    · exact .inr hR3
  · rintro (rfl | rfl); exacts [⟨0, hsrc0, hR0.symm⟩, ⟨3, hsrc3, hR3.symm⟩]

theorem maximalClasses_exampleMCIden2 :
    maximalClasses exampleMCIden2 = {{0, 1}, {1, 2, 3}} := by
  have h01 : ReflTransGen exampleMCIden2.Adj 0 1 := .single (by simp)
  have h23 : ReflTransGen exampleMCIden2.Adj 2 3 := .single (by simp)
  have h32 : ReflTransGen exampleMCIden2.Adj 3 2 := .single (by simp)
  have h21 : ReflTransGen exampleMCIden2.Adj 2 1 := .single (by simp)
  have hsrc0 : IsSourceNode exampleMCIden2 0 :=
    isSourceNode_of_forall_ne_not_adj fun u hne huv ↦ by fin_cases u <;> simp at hne huv
  have hsrc2 : IsSourceNode exampleMCIden2 2 := by
    rw [isSourceNode_iff_forall_reflTransGen]; intro u hu2
    have hnot02 : ¬ ReflTransGen exampleMCIden2.Adj 0 2 := fun h ↦ by
      have hm := reflTransGen_subset_closed (G := exampleMCIden2) (S := {0, 1})
        (by intro a ha b hab; rcases ha with rfl | rfl <;> fin_cases b <;> simp at hab ⊢)
        (.inl rfl) h
      rcases hm with hm | hm <;> exact absurd hm (by decide)
    have hnot12 : ¬ ReflTransGen exampleMCIden2.Adj 1 2 := fun h ↦ by
      have hm := reflTransGen_subset_closed (G := exampleMCIden2) (S := {1})
        (by intro a ha b hab; subst ha; fin_cases b <;> simp at hab ⊢) rfl h
      exact absurd hm (by decide)
    fin_cases u
    · exact (hnot02 hu2).elim
    · exact (hnot12 hu2).elim
    · exact .refl
    · exact h23
  have h32_scc : exampleMCIden2.toSCC 3 = exampleMCIden2.toSCC 2 :=
    Digraph.toSCC_eq_iff.mpr ⟨h32, h23⟩
  have hnsrc1 : ¬ IsSourceNode exampleMCIden2 1 := fun h1 ↦ by
    have h10 := (isSourceNode_iff_forall_reflTransGen.mp h1) 0 h01
    have hm := reflTransGen_subset_closed (G := exampleMCIden2) (S := {1})
      (by intro a ha b hab; subst ha; fin_cases b <;> simp at hab ⊢) rfl h10
    exact absurd hm (by decide)
  have hR0 : reachableSet exampleMCIden2 0 = {0, 1} := by
    ext x; rw [mem_reachableSet_iff]
    refine ⟨reflTransGen_subset_closed (S := {0, 1})
      (by intro a ha b hab; rcases ha with rfl | rfl <;> fin_cases b <;> simp at hab ⊢)
      (by simp), ?_⟩
    rintro (rfl | rfl); exacts [.refl, h01]
  have hR2 : reachableSet exampleMCIden2 2 = {1, 2, 3} := by
    ext x; rw [mem_reachableSet_iff]
    refine ⟨reflTransGen_subset_closed (S := {1, 2, 3})
      (by intro a ha b hab; rcases ha with rfl | rfl | rfl <;> fin_cases b <;> simp at hab ⊢)
      (by simp), ?_⟩
    rintro (rfl | rfl | rfl); exacts [h21, .refl, h23]
  ext M; rw [mem_maximalClasses_iff]; constructor
  · rintro ⟨s, hs, rfl⟩
    fin_cases s
    · exact .inl hR0
    · exact (hnsrc1 hs).elim
    · exact .inr hR2
    · change reachableSet exampleMCIden2 3 ∈ _; rw [reachableSet_eq_of_toSCC_eq h32_scc]
      exact .inr hR2
  · rintro (rfl | rfl); exacts [⟨0, hsrc0, hR0.symm⟩, ⟨2, hsrc2, hR2.symm⟩]

/-- **Section 5.1 Example**: `exampleMCIden1` and `exampleMCIden2` are
generically identifiable under both `GenIdentifiableMin` and `GenIdentifiableMax` via Theorem
`thm:iden_maxc`. -/
theorem genIdentifiable_exampleMCIden :
    GenIdentifiableMin ![var1Model exampleMCIden1, var1Model exampleMCIden2] ∧
      GenIdentifiableMax ![var1Model exampleMCIden1, var1Model exampleMCIden2] := by
  let G : Fin 2 → Digraph (Fin 4) := ![exampleMCIden1, exampleMCIden2]
  have h02_1 : SameMaximalClass exampleMCIden1 0 2 :=
    ⟨{0, 1, 2}, by rw [maximalClasses_exampleMCIden1]; simp, by simp, by simp⟩
  have h02_2 : ¬ SameMaximalClass exampleMCIden2 0 2 := by
    rintro ⟨M, hM, h0, h2⟩
    rw [maximalClasses_exampleMCIden2] at hM
    rcases hM with rfl | rfl <;> simp at h0 h2
  have h13_2 : SameMaximalClass exampleMCIden2 1 3 :=
    ⟨{1, 2, 3}, by rw [maximalClasses_exampleMCIden2]; simp, by simp, by simp⟩
  have h13_1 : ¬ SameMaximalClass exampleMCIden1 1 3 := by
    rintro ⟨M, hM, h1, h3⟩
    rw [maximalClasses_exampleMCIden1] at hM
    rcases hM with rfl | rfl <;> simp at h1 h3
  have hres := genIdentifiable_of_incomparable_sameMaximalClass (G := G)
    (fun k ↦ by fin_cases k; exacts [hasSelfLoops_exampleMCIden1, hasSelfLoops_exampleMCIden2])
    (fun k₁ k₂ hne ↦ by
      fin_cases k₁ <;> fin_cases k₂
      · exact (hne rfl).elim
      · exact ⟨⟨0, 2, h02_1, h02_2⟩, ⟨1, 3, h13_2, h13_1⟩⟩
      · exact ⟨⟨1, 3, h13_2, h13_1⟩, ⟨0, 2, h02_1, h02_2⟩⟩
      · exact (hne rfl).elim)
  have hfam : (fun k : Fin 2 ↦ var1Model (G k)) =
      ![var1Model exampleMCIden1, var1Model exampleMCIden2] := by
    ext k S; fin_cases k <;> rfl
  rwa [← hfam]

/-- **Section 5.2 Dimension Example (`Eg_dim`, `main.tex` lines 1306–1325)**: 5-node graph without
multi-edges (`1..5` indexed as `0..4`) having maximal classes `{{0, 1, 2, 3}, {2, 4}}`,
`nrCount = 10`, `ncPrime = 12`, and `modelDim = 10`. -/
def exampleDimFinFive : Digraph (Fin 5) :=
  Digraph.ofArcSet {(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (0, 1), (1, 2), (1, 3), (4, 2)}

@[simp, grind =]
theorem exampleDimFinFive_adj (u v : Fin 5) :
    exampleDimFinFive.Adj u v ↔
      u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 4 ∧ v = 2) := by
  rw [exampleDimFinFive, Digraph.ofArcSet_adj]; fin_cases u <;> fin_cases v <;> decide

theorem hasSelfLoops_exampleDimFinFive : HasSelfLoops exampleDimFinFive :=
  fun v ↦ (exampleDimFinFive_adj v v).mpr (.inl rfl)

theorem noMultiEdges_exampleDimFinFive : NoMultiEdges exampleDimFinFive := by
  intro i j _ hij hji; fin_cases i <;> fin_cases j <;> simp_all

theorem maximalClasses_exampleDimFinFive :
    maximalClasses exampleDimFinFive = {{0, 1, 2, 3}, {2, 4}} := by
  have h01 : ReflTransGen exampleDimFinFive.Adj 0 1 := .single (by simp)
  have h12 : ReflTransGen exampleDimFinFive.Adj 1 2 := .single (by simp)
  have h13 : ReflTransGen exampleDimFinFive.Adj 1 3 := .single (by simp)
  have h42 : ReflTransGen exampleDimFinFive.Adj 4 2 := .single (by simp)
  have hsrc0 : IsSourceNode exampleDimFinFive 0 :=
    isSourceNode_of_forall_ne_not_adj fun u hne huv ↦ by fin_cases u <;> simp at hne huv
  have hsrc4 : IsSourceNode exampleDimFinFive 4 :=
    isSourceNode_of_forall_ne_not_adj fun u hne huv ↦ by fin_cases u <;> simp at hne huv
  have hnsrc1 : ¬ IsSourceNode exampleDimFinFive 1 := fun h1 ↦ by
    have hm := reflTransGen_subset_closed (G := exampleDimFinFive) (S := {1, 2, 3})
      (by intro a ha b hab; rcases ha with rfl | rfl | rfl <;> fin_cases b <;> simp at hab ⊢)
      (.inl rfl) ((isSourceNode_iff_forall_reflTransGen.mp h1) 0 h01)
    rcases hm with hm | hm | hm <;> exact absurd hm (by decide)
  have hnsrc2 : ¬ IsSourceNode exampleDimFinFive 2 := fun h2 ↦ by
    have hm := reflTransGen_subset_closed (G := exampleDimFinFive) (S := {2})
      (by intro a ha b hab; subst ha; fin_cases b <;> simp at hab ⊢) rfl
      ((isSourceNode_iff_forall_reflTransGen.mp h2) 4 h42)
    exact absurd hm (by decide)
  have hnsrc3 : ¬ IsSourceNode exampleDimFinFive 3 := fun h3 ↦ by
    have hm := reflTransGen_subset_closed (G := exampleDimFinFive) (S := {3})
      (by intro a ha b hab; subst ha; fin_cases b <;> simp at hab ⊢) rfl
      ((isSourceNode_iff_forall_reflTransGen.mp h3) 1 h13)
    exact absurd hm (by decide)
  have hR0 : reachableSet exampleDimFinFive 0 = {0, 1, 2, 3} := by
    ext x; rw [mem_reachableSet_iff]
    refine ⟨reflTransGen_subset_closed (S := {0, 1, 2, 3})
      (by intro a ha b hab; rcases ha with rfl | rfl | rfl | rfl <;> fin_cases b <;> simp at hab ⊢)
      (by simp), ?_⟩
    rintro (rfl | rfl | rfl | rfl); exacts [.refl, h01, h01.trans h12, h01.trans h13]
  have hR4 : reachableSet exampleDimFinFive 4 = {2, 4} := by
    ext x; rw [mem_reachableSet_iff]
    refine ⟨reflTransGen_subset_closed (S := {2, 4})
      (by intro a ha b hab; rcases ha with rfl | rfl <;> fin_cases b <;> simp at hab ⊢)
      (by simp), ?_⟩
    rintro (rfl | rfl); exacts [h42, .refl]
  ext M; rw [mem_maximalClasses_iff]; constructor
  · rintro ⟨s, hs, rfl⟩
    fin_cases s
    exacts [.inl hR0, (hnsrc1 hs).elim, (hnsrc2 hs).elim, (hnsrc3 hs).elim, .inr hR4]
  · rintro (rfl | rfl); exacts [⟨0, hsrc0, hR0.symm⟩, ⟨4, hsrc4, hR4.symm⟩]

/-- Verification of Section 5.2 Example (`Eg_dim`): `nrCount = 10`, `ncPrime = 12`, and
`modelDim = 10` (`covAlgDim = 10`). -/
theorem modelDim_exampleDimFinFive :
    nrCount exampleDimFinFive = 10 ∧ ncPrime exampleDimFinFive = 12 ∧
      modelDim exampleDimFinFive = 10 ∧
      covAlgDim (var1Model exampleDimFinFive) = (10 : WithBot ℕ∞) := by
  have hedge : edgeFinset exampleDimFinFive =
      {(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (0, 1), (1, 2), (1, 3), (4, 2)} := by
    ext ⟨u, v⟩; rw [mem_edgeFinset_iff, exampleDimFinFive_adj]
    fin_cases u <;> fin_cases v <;> decide
  have hec : edgeCount exampleDimFinFive = 9 := by rw [edgeCount_def, hedge]; decide
  have hnr : nrCount exampleDimFinFive = 10 := by rw [nrCount_def, hec]
  have hna : nonAdjacentSameMCPairs exampleDimFinFive = {s(0, 2), s(0, 3), s(2, 3)} := by
    ext p
    induction p using Sym2.ind with
    | _ k l =>
      rw [mem_nonAdjacentSameMCPairs_mk, sameMaximalClass_iff, maximalClasses_exampleDimFinFive]
      fin_cases k <;> fin_cases l <;> simp
  have hnc : ncPrime exampleDimFinFive = 12 := by
    rw [ncPrime_eq_edgeCount_add_card_nonAdjacentSameMCPairs hasSelfLoops_exampleDimFinFive
      noMultiEdges_exampleDimFinFive, hec, hna]
    decide
  have hmd : modelDim exampleDimFinFive = 10 := by
    rw [modelDim_eq_min_of_noMultiEdges hasSelfLoops_exampleDimFinFive
      noMultiEdges_exampleDimFinFive, hnr, hnc]
    decide
  refine ⟨hnr, hnc, hmd, ?_⟩
  rw [covAlgDim_var1Model_eq_modelDim, hmd]
  rfl

/-- Graph `G₁` of the 4-graph family in Figure `fig:fam_iden` (`main.tex`, lines 1576–1621):
`maximalClasses = {{0, 1}, {0, 2}, {0, 3}}`, `modelDim = 7`. -/
def exampleFam1 : Digraph (Fin 4) :=
  Digraph.ofArcSet {(0, 0), (1, 1), (2, 2), (3, 3), (1, 0), (2, 0), (3, 0)}

/-- Graph `G₂` of Figure `fig:fam_iden`: `maximalClasses = {{0, 2}, {1, 2, 3}}`, `modelDim = 8`. -/
def exampleFam2 : Digraph (Fin 4) :=
  Digraph.ofArcSet {(0, 0), (1, 1), (2, 2), (3, 3), (0, 2), (1, 3), (3, 2)}

/-- Graph `G₃` of Figure `fig:fam_iden`: `maximalClasses = {{0, 1}, {1, 2, 3}}`, `modelDim = 8`. -/
def exampleFam3 : Digraph (Fin 4) :=
  Digraph.ofArcSet {(0, 0), (1, 1), (2, 2), (3, 3), (0, 1), (2, 3), (3, 1)}

/-- The 4-graph family `G₁, G₂, G₃, G₄` of Section 5.3 Example, where
`G₄ = exampleMCIden1` contains multi-edge `0 ↔ 1` and has `maximalClasses = {{0, 1, 2}, {2, 3}}`. -/
def exampleFamilyFinFour : Fin 4 → Digraph (Fin 4) :=
  ![exampleFam1, exampleFam2, exampleFam3, exampleMCIden1]

@[simp, grind =]
theorem exampleFam1_adj (u v : Fin 4) :
    exampleFam1.Adj u v ↔ u = v ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 0) ∨ (u = 3 ∧ v = 0) := by
  rw [exampleFam1, Digraph.ofArcSet_adj]; fin_cases u <;> fin_cases v <;> decide

@[simp, grind =]
theorem exampleFam2_adj (u v : Fin 4) :
    exampleFam2.Adj u v ↔ u = v ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := by
  rw [exampleFam2, Digraph.ofArcSet_adj]; fin_cases u <;> fin_cases v <;> decide

@[simp, grind =]
theorem exampleFam3_adj (u v : Fin 4) :
    exampleFam3.Adj u v ↔ u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1) := by
  rw [exampleFam3, Digraph.ofArcSet_adj]; fin_cases u <;> fin_cases v <;> decide

private lemma props_exampleFam1 :
    HasSelfLoops exampleFam1 ∧ NoMultiEdges exampleFam1 ∧
      maximalClasses exampleFam1 = {{0, 1}, {0, 2}, {0, 3}} ∧ modelDim exampleFam1 = 7 := by
  have hloop : HasSelfLoops exampleFam1 := fun v ↦ (exampleFam1_adj v v).mpr (.inl rfl)
  have hno : NoMultiEdges exampleFam1 := by
    intro i j _ hij hji; fin_cases i <;> fin_cases j <;> simp_all
  have hsrc1 : IsSourceNode exampleFam1 1 :=
    isSourceNode_of_forall_ne_not_adj fun u hne huv ↦ by fin_cases u <;> simp at hne huv
  have hsrc2 : IsSourceNode exampleFam1 2 :=
    isSourceNode_of_forall_ne_not_adj fun u hne huv ↦ by fin_cases u <;> simp at hne huv
  have hsrc3 : IsSourceNode exampleFam1 3 :=
    isSourceNode_of_forall_ne_not_adj fun u hne huv ↦ by fin_cases u <;> simp at hne huv
  have hnsrc0 : ¬ IsSourceNode exampleFam1 0 := fun h0 ↦ by
    have hm := reflTransGen_subset_closed (G := exampleFam1) (S := {0})
      (by intro a ha b hab; subst ha; fin_cases b <;> simp at hab ⊢) rfl
      ((isSourceNode_iff_forall_reflTransGen.mp h0) 1 (.single (by simp)))
    exact absurd hm (by decide)
  have hR1 : reachableSet exampleFam1 1 = {0, 1} := by
    ext x; rw [mem_reachableSet_iff]
    refine ⟨reflTransGen_subset_closed (S := {0, 1})
      (by intro a ha b hab; rcases ha with rfl | rfl <;> fin_cases b <;> simp at hab ⊢)
      (by simp), ?_⟩
    rintro (rfl | rfl); exacts [.single (by simp), .refl]
  have hR2 : reachableSet exampleFam1 2 = {0, 2} := by
    ext x; rw [mem_reachableSet_iff]
    refine ⟨reflTransGen_subset_closed (S := {0, 2})
      (by intro a ha b hab; rcases ha with rfl | rfl <;> fin_cases b <;> simp at hab ⊢)
      (by simp), ?_⟩
    rintro (rfl | rfl); exacts [.single (by simp), .refl]
  have hR3 : reachableSet exampleFam1 3 = {0, 3} := by
    ext x; rw [mem_reachableSet_iff]
    refine ⟨reflTransGen_subset_closed (S := {0, 3})
      (by intro a ha b hab; rcases ha with rfl | rfl <;> fin_cases b <;> simp at hab ⊢)
      (by simp), ?_⟩
    rintro (rfl | rfl); exacts [.single (by simp), .refl]
  have hmc : maximalClasses exampleFam1 = {{0, 1}, {0, 2}, {0, 3}} := by
    ext M; rw [mem_maximalClasses_iff]; constructor
    · rintro ⟨s, hs, rfl⟩; fin_cases s
      exacts [(hnsrc0 hs).elim, .inl hR1, .inr (.inl hR2), .inr (.inr hR3)]
    · rintro (rfl | rfl | rfl)
      exacts [⟨1, hsrc1, hR1.symm⟩, ⟨2, hsrc2, hR2.symm⟩, ⟨3, hsrc3, hR3.symm⟩]
  have hedge : edgeFinset exampleFam1 =
      {(0, 0), (1, 1), (2, 2), (3, 3), (1, 0), (2, 0), (3, 0)} := by
    ext ⟨u, v⟩; rw [mem_edgeFinset_iff, exampleFam1_adj]; fin_cases u <;> fin_cases v <;> decide
  have hec : edgeCount exampleFam1 = 7 := by rw [edgeCount_def, hedge]; decide
  have hna : nonAdjacentSameMCPairs exampleFam1 = ∅ := by
    ext p; induction p using Sym2.ind with
    | _ k l =>
      rw [mem_nonAdjacentSameMCPairs_mk, sameMaximalClass_iff, hmc]
      fin_cases k <;> fin_cases l <;> simp
  have hmd : modelDim exampleFam1 = 7 := by
    rw [modelDim_eq_min_of_noMultiEdges hloop hno, nrCount_def,
      ncPrime_eq_edgeCount_add_card_nonAdjacentSameMCPairs hloop hno, hec, hna]
    decide
  exact ⟨hloop, hno, hmc, hmd⟩

private lemma props_exampleFam2 :
    HasSelfLoops exampleFam2 ∧ NoMultiEdges exampleFam2 ∧
      maximalClasses exampleFam2 = {{0, 2}, {1, 2, 3}} ∧ modelDim exampleFam2 = 8 := by
  have hloop : HasSelfLoops exampleFam2 := fun v ↦ (exampleFam2_adj v v).mpr (.inl rfl)
  have hno : NoMultiEdges exampleFam2 := by
    intro i j _ hij hji; fin_cases i <;> fin_cases j <;> simp_all
  have hsrc0 : IsSourceNode exampleFam2 0 :=
    isSourceNode_of_forall_ne_not_adj fun u hne huv ↦ by fin_cases u <;> simp at hne huv
  have hsrc1 : IsSourceNode exampleFam2 1 :=
    isSourceNode_of_forall_ne_not_adj fun u hne huv ↦ by fin_cases u <;> simp at hne huv
  have hnsrc2 : ¬ IsSourceNode exampleFam2 2 := fun h2 ↦ by
    have hm := reflTransGen_subset_closed (G := exampleFam2) (S := {2})
      (by intro a ha b hab; subst ha; fin_cases b <;> simp at hab ⊢) rfl
      ((isSourceNode_iff_forall_reflTransGen.mp h2) 0 (.single (by simp)))
    exact absurd hm (by decide)
  have hnsrc3 : ¬ IsSourceNode exampleFam2 3 := fun h3 ↦ by
    have hm := reflTransGen_subset_closed (G := exampleFam2) (S := {2, 3})
      (by intro a ha b hab; rcases ha with rfl | rfl <;> fin_cases b <;> simp at hab ⊢)
      (.inr rfl) ((isSourceNode_iff_forall_reflTransGen.mp h3) 1 (.single (by simp)))
    rcases hm with hm | hm <;> exact absurd hm (by decide)
  have hR0 : reachableSet exampleFam2 0 = {0, 2} := by
    ext x; rw [mem_reachableSet_iff]
    refine ⟨reflTransGen_subset_closed (S := {0, 2})
      (by intro a ha b hab; rcases ha with rfl | rfl <;> fin_cases b <;> simp at hab ⊢)
      (by simp), ?_⟩
    rintro (rfl | rfl); exacts [.refl, .single (by simp)]
  have hR1 : reachableSet exampleFam2 1 = {1, 2, 3} := by
    have h13 : ReflTransGen exampleFam2.Adj 1 3 := .single (by simp)
    have h32 : ReflTransGen exampleFam2.Adj 3 2 := .single (by simp)
    ext x; rw [mem_reachableSet_iff]
    refine ⟨reflTransGen_subset_closed (S := {1, 2, 3})
      (by intro a ha b hab; rcases ha with rfl | rfl | rfl <;> fin_cases b <;> simp at hab ⊢)
      (by simp), ?_⟩
    rintro (rfl | rfl | rfl); exacts [.refl, h13.trans h32, h13]
  have hmc : maximalClasses exampleFam2 = {{0, 2}, {1, 2, 3}} := by
    ext M; rw [mem_maximalClasses_iff]; constructor
    · rintro ⟨s, hs, rfl⟩; fin_cases s
      exacts [.inl hR0, .inr hR1, (hnsrc2 hs).elim, (hnsrc3 hs).elim]
    · rintro (rfl | rfl); exacts [⟨0, hsrc0, hR0.symm⟩, ⟨1, hsrc1, hR1.symm⟩]
  have hedge : edgeFinset exampleFam2 =
      {(0, 0), (1, 1), (2, 2), (3, 3), (0, 2), (1, 3), (3, 2)} := by
    ext ⟨u, v⟩; rw [mem_edgeFinset_iff, exampleFam2_adj]; fin_cases u <;> fin_cases v <;> decide
  have hec : edgeCount exampleFam2 = 7 := by rw [edgeCount_def, hedge]; decide
  have hna : nonAdjacentSameMCPairs exampleFam2 = {s(1, 2)} := by
    ext p; induction p using Sym2.ind with
    | _ k l =>
      rw [mem_nonAdjacentSameMCPairs_mk, sameMaximalClass_iff, hmc]
      fin_cases k <;> fin_cases l <;> simp
  have hmd : modelDim exampleFam2 = 8 := by
    rw [modelDim_eq_min_of_noMultiEdges hloop hno, nrCount_def,
      ncPrime_eq_edgeCount_add_card_nonAdjacentSameMCPairs hloop hno, hec, hna]
    decide
  exact ⟨hloop, hno, hmc, hmd⟩

private lemma props_exampleFam3 :
    HasSelfLoops exampleFam3 ∧ NoMultiEdges exampleFam3 ∧
      maximalClasses exampleFam3 = {{0, 1}, {1, 2, 3}} ∧ modelDim exampleFam3 = 8 := by
  have hloop : HasSelfLoops exampleFam3 := fun v ↦ (exampleFam3_adj v v).mpr (.inl rfl)
  have hno : NoMultiEdges exampleFam3 := by
    intro i j _ hij hji; fin_cases i <;> fin_cases j <;> simp_all
  have hsrc0 : IsSourceNode exampleFam3 0 :=
    isSourceNode_of_forall_ne_not_adj fun u hne huv ↦ by fin_cases u <;> simp at hne huv
  have hsrc2 : IsSourceNode exampleFam3 2 :=
    isSourceNode_of_forall_ne_not_adj fun u hne huv ↦ by fin_cases u <;> simp at hne huv
  have hnsrc1 : ¬ IsSourceNode exampleFam3 1 := fun h1 ↦ by
    have hm := reflTransGen_subset_closed (G := exampleFam3) (S := {1})
      (by intro a ha b hab; subst ha; fin_cases b <;> simp at hab ⊢) rfl
      ((isSourceNode_iff_forall_reflTransGen.mp h1) 0 (.single (by simp)))
    exact absurd hm (by decide)
  have hnsrc3 : ¬ IsSourceNode exampleFam3 3 := fun h3 ↦ by
    have hm := reflTransGen_subset_closed (G := exampleFam3) (S := {1, 3})
      (by intro a ha b hab; rcases ha with rfl | rfl <;> fin_cases b <;> simp at hab ⊢)
      (.inr rfl) ((isSourceNode_iff_forall_reflTransGen.mp h3) 2 (.single (by simp)))
    rcases hm with hm | hm <;> exact absurd hm (by decide)
  have hR0 : reachableSet exampleFam3 0 = {0, 1} := by
    ext x; rw [mem_reachableSet_iff]
    refine ⟨reflTransGen_subset_closed (S := {0, 1})
      (by intro a ha b hab; rcases ha with rfl | rfl <;> fin_cases b <;> simp at hab ⊢)
      (by simp), ?_⟩
    rintro (rfl | rfl); exacts [.refl, .single (by simp)]
  have hR2 : reachableSet exampleFam3 2 = {1, 2, 3} := by
    have h23 : ReflTransGen exampleFam3.Adj 2 3 := .single (by simp)
    have h31 : ReflTransGen exampleFam3.Adj 3 1 := .single (by simp)
    ext x; rw [mem_reachableSet_iff]
    refine ⟨reflTransGen_subset_closed (S := {1, 2, 3})
      (by intro a ha b hab; rcases ha with rfl | rfl | rfl <;> fin_cases b <;> simp at hab ⊢)
      (by simp), ?_⟩
    rintro (rfl | rfl | rfl); exacts [h23.trans h31, .refl, h23]
  have hmc : maximalClasses exampleFam3 = {{0, 1}, {1, 2, 3}} := by
    ext M; rw [mem_maximalClasses_iff]; constructor
    · rintro ⟨s, hs, rfl⟩; fin_cases s
      exacts [.inl hR0, (hnsrc1 hs).elim, .inr hR2, (hnsrc3 hs).elim]
    · rintro (rfl | rfl); exacts [⟨0, hsrc0, hR0.symm⟩, ⟨2, hsrc2, hR2.symm⟩]
  have hedge : edgeFinset exampleFam3 =
      {(0, 0), (1, 1), (2, 2), (3, 3), (0, 1), (2, 3), (3, 1)} := by
    ext ⟨u, v⟩; rw [mem_edgeFinset_iff, exampleFam3_adj]; fin_cases u <;> fin_cases v <;> decide
  have hec : edgeCount exampleFam3 = 7 := by rw [edgeCount_def, hedge]; decide
  have hna : nonAdjacentSameMCPairs exampleFam3 = {s(1, 2)} := by
    ext p; induction p using Sym2.ind with
    | _ k l =>
      rw [mem_nonAdjacentSameMCPairs_mk, sameMaximalClass_iff, hmc]
      fin_cases k <;> fin_cases l <;> simp
  have hmd : modelDim exampleFam3 = 8 := by
    rw [modelDim_eq_min_of_noMultiEdges hloop hno, nrCount_def,
      ncPrime_eq_edgeCount_add_card_nonAdjacentSameMCPairs hloop hno, hec, hna]
    decide
  exact ⟨hloop, hno, hmc, hmd⟩

/-- **Section 5.3 Example (`\label{fig:fam_iden}`, `main.tex` lines 1576–1621)**: the 4-graph
family `exampleFamilyFinFour` is generically identifiable (`GenIdentifiableMax`). -/
theorem genIdentifiableMax_exampleFamilyFinFour :
    modelDim (exampleFamilyFinFour 0) = 7 ∧
      modelDim (exampleFamilyFinFour 1) = 8 ∧
      modelDim (exampleFamilyFinFour 2) = 8 ∧
      ¬ NoMultiEdges (exampleFamilyFinFour 3) ∧
      GenIdentifiableMax (fun k ↦ var1Model (exampleFamilyFinFour k)) := by
  obtain ⟨hl1, _, hmc1, hd1⟩ := props_exampleFam1
  obtain ⟨hl2, _, hmc2, hd2⟩ := props_exampleFam2
  obtain ⟨hl3, _, hmc3, hd3⟩ := props_exampleFam3
  have hd12 : covAlgDim (var1Model exampleFam1) ≠ covAlgDim (var1Model exampleFam2) := by
    rw [covAlgDim_var1Model_eq_modelDim, covAlgDim_var1Model_eq_modelDim, hd1, hd2]; decide
  have hd13 : covAlgDim (var1Model exampleFam1) ≠ covAlgDim (var1Model exampleFam3) := by
    rw [covAlgDim_var1Model_eq_modelDim, covAlgDim_var1Model_eq_modelDim, hd1, hd3]; decide
  have h23 : covAlgDim (var1Model exampleFam2 ∩ var1Model exampleFam3) <
      max (covAlgDim (var1Model exampleFam2)) (covAlgDim (var1Model exampleFam3)) := by
    let P23 : Fin 2 → Digraph (Fin 4) := ![exampleFam2, exampleFam3]
    have hmc_ne : maximalClasses exampleFam2 ≠ maximalClasses exampleFam3 := by
      rw [hmc2, hmc3]; intro h
      have hmem : ({0, 2} : Set (Fin 4)) ∈ ({{0, 2}, {1, 2, 3}} : Set (Set (Fin 4))) := .inl rfl
      rw [h] at hmem
      rcases hmem with heq | heq
      · have h2 : (2 : Fin 4) ∈ ({0, 2} : Set (Fin 4)) := by simp
        rw [heq] at h2; simp at h2
      · have h0 : (0 : Fin 4) ∈ ({0, 2} : Set (Fin 4)) := by simp
        rw [heq] at h0; simp at h0
    have hres := (genIdentifiable_of_eq_dim_of_maximalClasses_ne (G := P23)
      (fun k ↦ by fin_cases k; exacts [hl2, hl3])
      (fun a b ↦ by
        fin_cases a <;> fin_cases b <;>
          simp [P23, covAlgDim_var1Model_eq_modelDim, hd2, hd3])
      (fun a b hab ↦ by
        fin_cases a <;> fin_cases b
        · exact (hab rfl).elim
        · exact hmc_ne
        · exact hmc_ne.symm
        · exact (hab rfl).elim)).2
    exact hres 0 1 (by decide)
  have pair_incomp : ∀ {H : Digraph (Fin 4)}, HasSelfLoops H →
      (∃ i j, SameMaximalClass H i j ∧ ¬ SameMaximalClass exampleMCIden1 i j) →
      (∃ s t, SameMaximalClass exampleMCIden1 s t ∧ ¬ SameMaximalClass H s t) →
      covAlgDim (var1Model H ∩ var1Model exampleMCIden1) <
        max (covAlgDim (var1Model H)) (covAlgDim (var1Model exampleMCIden1)) := by
    intro H hlH ⟨i, j, hij1, hij2⟩ ⟨s, t, hst2, hst1⟩
    let PH : Fin 2 → Digraph (Fin 4) := ![H, exampleMCIden1]
    have hres := (genIdentifiable_of_incomparable_sameMaximalClass (G := PH)
      (fun k ↦ by fin_cases k; exacts [hlH, hasSelfLoops_exampleMCIden1])
      (fun a b hab ↦ by
        fin_cases a <;> fin_cases b
        · exact (hab rfl).elim
        · exact ⟨⟨i, j, hij1, hij2⟩, ⟨s, t, hst2, hst1⟩⟩
        · exact ⟨⟨s, t, hst2, hst1⟩, ⟨i, j, hij1, hij2⟩⟩
        · exact (hab rfl).elim)).2
    exact hres 0 1 (by decide)
  have h14 : covAlgDim (var1Model exampleFam1 ∩ var1Model exampleMCIden1) <
      max (covAlgDim (var1Model exampleFam1)) (covAlgDim (var1Model exampleMCIden1)) :=
    pair_incomp hl1
      ⟨0, 3, ⟨{0, 3}, by rw [hmc1]; simp, by simp, by simp⟩,
        by rintro ⟨M, hM, h0, h3⟩; rw [maximalClasses_exampleMCIden1] at hM
           rcases hM with rfl | rfl <;> simp at h0 h3⟩
      ⟨1, 2, ⟨{0, 1, 2}, by rw [maximalClasses_exampleMCIden1]; simp, by simp, by simp⟩,
        by rintro ⟨M, hM, h1, h2⟩; rw [hmc1] at hM
           rcases hM with rfl | rfl | rfl <;> simp at h1 h2⟩
  have h24 : covAlgDim (var1Model exampleFam2 ∩ var1Model exampleMCIden1) <
      max (covAlgDim (var1Model exampleFam2)) (covAlgDim (var1Model exampleMCIden1)) :=
    pair_incomp hl2
      ⟨1, 3, ⟨{1, 2, 3}, by rw [hmc2]; simp, by simp, by simp⟩,
        by rintro ⟨M, hM, h1, h3⟩; rw [maximalClasses_exampleMCIden1] at hM
           rcases hM with rfl | rfl <;> simp at h1 h3⟩
      ⟨0, 1, ⟨{0, 1, 2}, by rw [maximalClasses_exampleMCIden1]; simp, by simp, by simp⟩,
        by rintro ⟨M, hM, h0, h1⟩; rw [hmc2] at hM
           rcases hM with rfl | rfl <;> simp at h0 h1⟩
  have h34 : covAlgDim (var1Model exampleFam3 ∩ var1Model exampleMCIden1) <
      max (covAlgDim (var1Model exampleFam3)) (covAlgDim (var1Model exampleMCIden1)) :=
    pair_incomp hl3
      ⟨1, 3, ⟨{1, 2, 3}, by rw [hmc3]; simp, by simp, by simp⟩,
        by rintro ⟨M, hM, h1, h3⟩; rw [maximalClasses_exampleMCIden1] at hM
           rcases hM with rfl | rfl <;> simp at h1 h3⟩
      ⟨0, 2, ⟨{0, 1, 2}, by rw [maximalClasses_exampleMCIden1]; simp, by simp, by simp⟩,
        by rintro ⟨M, hM, h0, h2⟩; rw [hmc3] at hM
           rcases hM with rfl | rfl <;> simp at h0 h2⟩
  refine ⟨hd1, hd2, hd3, not_noMultiEdges_exampleMCIden1, fun k₁ k₂ hne ↦ ?_⟩
  fin_cases k₁ <;> fin_cases k₂
  · exact (hne rfl).elim
  · exact covAlgDim_inter_lt_max_of_ne hd12
  · exact covAlgDim_inter_lt_max_of_ne hd13
  · exact h14
  · rw [Set.inter_comm, max_comm]; exact covAlgDim_inter_lt_max_of_ne hd12
  · exact (hne rfl).elim
  · exact h23
  · exact h24
  · rw [Set.inter_comm, max_comm]; exact covAlgDim_inter_lt_max_of_ne hd13
  · rw [Set.inter_comm, max_comm]; exact h23
  · exact (hne rfl).elim
  · exact h34
  · rw [Set.inter_comm, max_comm]; exact h14
  · rw [Set.inter_comm, max_comm]; exact h24
  · rw [Set.inter_comm, max_comm]; exact h34
  · exact (hne rfl).elim

end SectionFiveExamples

/-! ### 4. Section 6 Ecological Network Propositions and Examples -/

section EcologicalNetworks

/-- **Section 6.1 Proposition (`main.tex`, lines 1629–1631)**: any injective family of directed
bipartite graphs `G : ι → Digraph V` with known prior resource/consumer partition `R : Set V` and
known edge direction (`R → Rᶜ`, `IsDirectedBipartite R`) is generically identifiable
(`GenIdentifiableMax`). -/
theorem genIdentifiableMax_of_isDirectedBipartite {ι V : Type*} [Fintype V] [DecidableEq V]
    {R : Set V} {G : ι → Digraph V}
    (hbip : ∀ k : ι, IsDirectedBipartite R (G k)) (hinj : Function.Injective G) :
    GenIdentifiableMax (fun k ↦ var1Model (G k)) := by
  intro k₁ k₂ hne
  by_cases hdim : covAlgDim (var1Model (G k₁)) = covAlgDim (var1Model (G k₂))
  · have hG_ne : G k₁ ≠ G k₂ := fun h ↦ hne (hinj h)
    have hmc_ne : maximalClasses (G k₁) ≠ maximalClasses (G k₂) :=
      fun hmc ↦ hG_ne (IsDirectedBipartite.eq_of_maximalClasses_eq (hbip k₁) (hbip k₂) hmc)
    let P : Bool → Digraph V := fun b ↦ if b then G k₂ else G k₁
    have hres := (genIdentifiable_of_eq_dim_of_maximalClasses_ne (G := P)
      (fun b ↦ by cases b; exacts [(hbip k₁).1, (hbip k₂).1])
      (fun a b ↦ by cases a <;> cases b <;> simp [P, hdim])
      (fun a b hab ↦ by
        cases a <;> cases b
        · exact (hab rfl).elim
        · exact hmc_ne
        · exact hmc_ne.symm
        · exact (hab rfl).elim)).2
    exact hres false true Bool.false_ne_true
  · exact covAlgDim_inter_lt_max_of_ne hdim

/-- **Section 6.2 Partial Recovery (`main.tex`, line 1652)**: in any directed bipartite graph
`IsDirectedBipartite R G` where every consumer `c ∉ R` receives at least one edge from `R`, each
maximal class `M ∈ maximalClasses G` contains a **unique** resource `r ∈ R` and consists precisely
of `r` together with all consumers fed by `r` (`M = {v | G.Adj r v}`). -/
theorem existsUnique_resource_of_mem_maximalClasses_isDirectedBipartite {V : Type*} {R : Set V}
    {G : Digraph V} (hbip : IsDirectedBipartite R G)
    (hfed : ∀ c : V, c ∉ R → ∃ r ∈ R, G.Adj r c) {M : Set V} (hM : M ∈ maximalClasses G) :
    ∃! r : V, r ∈ M ∩ R ∧ M = {v : V | G.Adj r v} := by
  obtain ⟨s, hs, rfl⟩ := mem_maximalClasses_iff.mp hM
  have hsR : s ∈ R := by
    by_contra hs_not
    obtain ⟨r, hrR, hrs⟩ := hfed s hs_not
    have hne : r ≠ s := fun h ↦ hs_not (h ▸ hrR)
    have hsr : ReflTransGen G.Adj s r :=
      (isSourceNode_iff_forall_reflTransGen.mp hs) r (.single hrs)
    have hr_eq : r ∈ ({s} : Set V) := reflTransGen_subset_closed
      (fun x hx y hxy ↦ by
        rcases Set.mem_singleton_iff.mp hx with rfl
        by_cases hsy : x = y
        · exact Set.mem_singleton_iff.mpr hsy.symm
        · exact (hs_not (hbip.2 x y hsy hxy).1).elim) rfl hsr
    exact hne (Set.mem_singleton_iff.mp hr_eq)
  have hreach_eq : reachableSet G s = {v : V | G.Adj s v} := by
    ext v; rw [mem_reachableSet_iff, Set.mem_ofPred_eq]
    refine ⟨fun hsv ↦ ?_, fun hsv ↦ .single hsv⟩
    induction hsv with
    | refl => exact hbip.1 s
    | @tail x y _ hxy ih =>
      by_cases heq : x = y
      · exact heq ▸ ih
      · by_cases hsx : s = x
        · exact hsx ▸ hxy
        · exact ((hbip.2 s x hsx ih).2 (hbip.2 x y heq hxy).1).elim
  refine ⟨s, ⟨⟨mem_reachableSet_self G s, hsR⟩, hreach_eq⟩, ?_⟩
  rintro r' ⟨⟨hr'_mem, hr'R⟩, _⟩
  rw [hreach_eq, Set.mem_ofPred_eq] at hr'_mem
  by_contra hne
  exact (hbip.2 s r' (Ne.symm hne) hr'_mem).2 hr'R

/-- **Section 6.1 Example (`\label{fig:tro_net_c}`, `main.tex` lines 1633–1646)**: 10-species
hierarchical ecological network with resources `{0, 1, 2, 3, 4}` (`1..5`) and consumers
`{5, 6, 7, 8, 9}` (`6..10`), whose maximal classes are `{{0,5,6}, {1,5,6,7,8}, {2,5,6,7,8,9},
{3,5}, {4,5}}`. -/
def exampleTrophicFinTen : Digraph (Fin 10) :=
  { Adj := fun u v ↦
      u = v ∨
      (u = 0 ∧ (v = 5 ∨ v = 6)) ∨
      (u = 1 ∧ (v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8)) ∨
      (u = 2 ∧ (v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9)) ∨
      (u = 3 ∧ v = 5) ∨
      (u = 4 ∧ v = 5) }

theorem isDirectedBipartite_exampleTrophicFinTen :
    IsDirectedBipartite ({0, 1, 2, 3, 4} : Set (Fin 10)) exampleTrophicFinTen := by
  refine ⟨fun v ↦ .inl rfl, fun u v hne huv ↦ ?_⟩
  fin_cases u <;> fin_cases v <;> simp [exampleTrophicFinTen] at hne huv ⊢

/-- **Section 6.2 Unclassified Bipartite Non-Identifiability (`main.tex`, lines 1648–1654)**:
on `Fin 2`, the directed bipartite graphs `G₁` (`0 → 1`, resource `{0}`) and `G₂` (`1 → 0`,
resource `{1}`) fail generic identifiability (`¬ GenIdentifiableMax ![var1Model G₁, var1Model G₂]`),
showing that prior classification `R` in Section 6.1 is essential. -/
theorem not_genIdentifiableMax_unclassifiedBipartiteFinTwo :
    let G₁ : Digraph (Fin 2) := Digraph.ofArcSet {(0, 0), (1, 1), (0, 1)}
    let G₂ : Digraph (Fin 2) := Digraph.ofArcSet {(0, 0), (1, 1), (1, 0)}
    IsDirectedBipartite ({0} : Set (Fin 2)) G₁ ∧
      IsDirectedBipartite ({1} : Set (Fin 2)) G₂ ∧
      G₁ ≠ G₂ ∧
      ¬ GenIdentifiableMax ![var1Model G₁, var1Model G₂] := by
  intro G₁ G₂
  have hb₁ : IsDirectedBipartite ({0} : Set (Fin 2)) G₁ := by
    refine ⟨fun v ↦ ?_, fun u v hne huv ↦ ?_⟩
    · fin_cases v <;> simp [G₁, Digraph.ofArcSet_adj]
    · fin_cases u <;> fin_cases v <;> simp [G₁, Digraph.ofArcSet_adj] at hne huv ⊢
  have hb₂ : IsDirectedBipartite ({1} : Set (Fin 2)) G₂ := by
    refine ⟨fun v ↦ ?_, fun u v hne huv ↦ ?_⟩
    · fin_cases v <;> simp [G₂, Digraph.ofArcSet_adj]
    · fin_cases u <;> fin_cases v <;> simp [G₂, Digraph.ofArcSet_adj] at hne huv ⊢
  have hne : G₁ ≠ G₂ := by
    intro h
    have hadj : G₁.Adj 0 1 := by simp [G₁, Digraph.ofArcSet_adj]
    rw [h] at hadj
    simp [G₂, Digraph.ofArcSet_adj] at hadj
  refine ⟨hb₁, hb₂, hne, fun hgen ↦ ?_⟩
  let U : Set (Sym2 (Fin 2) → ℝ) :=
    {y | y s(0, 0) ∈ Set.Ioo (7 / 4) (9 / 4) ∧
      y s(1, 1) ∈ Set.Ioo (7 / 4) (9 / 4) ∧
      y s(0, 1) ∈ Set.Ioo (-1 / 16) (1 / 16)}
  have hU_open : IsOpen U :=
    (isOpen_Ioo.preimage (continuous_apply s(0, 0))).inter
      ((isOpen_Ioo.preimage (continuous_apply s(1, 1))).inter
        (isOpen_Ioo.preimage (continuous_apply s(0, 1))))
  let y₀ : Sym2 (Fin 2) → ℝ := fun c ↦ if c = s(0, 1) then 0 else 2
  have hy₀ : y₀ ∈ U := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [y₀] <;> norm_num
  have hchol : ∀ {x z w : ℝ}, x ∈ Set.Ioo (7 / 4) (9 / 4) → z ∈ Set.Ioo (7 / 4) (9 / 4) →
      w ∈ Set.Ioo (-1 / 16) (1 / 16) →
      ∃ Λ : Matrix (Fin 2) (Fin 2) ℝ,
        SupportedOn G₁ Λ ∧ (∀ i : Fin 2, ∑ j : Fin 2, |Λ i j| < 1) ∧
          Matrix.of ![![x, w], ![w, z]] =
            Λᵀ * Matrix.of ![![x, w], ![w, z]] * Λ + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro x z w ⟨hx1, hx2⟩ ⟨hz1, hz2⟩ ⟨hw1, hw2⟩
    have hx_pos : 0 < x := by linarith
    have hxm1_pos : 0 < x - 1 := by linarith
    have hw_sq : w ^ 2 < 1 / 256 := by nlinarith
    have hxz_pos : 0 < x * z - w ^ 2 := by nlinarith
    have hnum_nn : 0 ≤ (x - 1) * (z - 1) - w ^ 2 := by nlinarith
    let a := Real.sqrt ((x - 1) / x)
    let c := Real.sqrt ((x * ((x - 1) * (z - 1) - w ^ 2)) / ((x - 1) * (x * z - w ^ 2)))
    let b := (w / a - w * c) / x
    have ha_sq : a ^ 2 = (x - 1) / x := Real.sq_sqrt (by positivity)
    have hc_sq : c ^ 2 = (x * ((x - 1) * (z - 1) - w ^ 2)) / ((x - 1) * (x * z - w ^ 2)) :=
      Real.sq_sqrt (by positivity)
    have ha_gt : 1 / 2 < a := by
      have hlt : (1 / 2 : ℝ) ^ 2 < a ^ 2 := by rw [ha_sq, lt_div_iff₀ hx_pos]; linarith
      nlinarith [Real.sqrt_nonneg ((x - 1) / x)]
    have ha_lt : a < 3 / 4 := by
      have hlt : a ^ 2 < (3 / 4 : ℝ) ^ 2 := by rw [ha_sq, div_lt_iff₀ hx_pos]; linarith
      nlinarith [Real.sqrt_nonneg ((x - 1) / x)]
    have hc_lt : c < 7 / 8 := by
      have hden_pos : 0 < (x - 1) * (x * z - w ^ 2) := by positivity
      have hlt : c ^ 2 < (7 / 8 : ℝ) ^ 2 := by
        rw [hc_sq, div_lt_iff₀ hden_pos]; nlinarith
      nlinarith [Real.sqrt_nonneg
        ((x * ((x - 1) * (z - 1) - w ^ 2)) / ((x - 1) * (x * z - w ^ 2)))]
    have hb_abs : |b| ≤ 1 / 14 := by
      have ha_pos : 0 < a := by linarith
      have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
      have h1 : |1 / a - c| ≤ 2 := by
        rw [abs_le]; constructor
        · have : 0 ≤ 1 / a := by positivity
          linarith
        · have : 1 / a < 2 := by rw [div_lt_iff₀ ha_pos]; linarith
          linarith
      have hbw : b = w * (1 / a - c) / x := by simp [b]; ring
      rw [hbw, abs_div, abs_mul, abs_of_pos hx_pos, div_le_iff₀ hx_pos]
      have hw_abs : |w| ≤ 1 / 16 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [abs_nonneg w, abs_nonneg (1 / a - c)]
    let Λ₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, b], ![0, c]]
    have hrow : ∀ i : Fin 2, ∑ j : Fin 2, |Λ₁ i j| < 1 := by
      intro i; rw [Fin.sum_univ_two]
      fin_cases i
      · change |a| + |b| < 1
        rw [abs_of_pos (by linarith : 0 < a)]
        linarith [abs_le.mp hb_abs]
      · change |(0 : ℝ)| + |c| < 1
        rw [abs_zero, zero_add, abs_of_nonneg (Real.sqrt_nonneg _)]
        linarith
    have hsupp : SupportedOn G₁ Λ₁ := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [G₁, Digraph.ofArcSet_adj, Λ₁] at hij ⊢
    refine ⟨Λ₁, hsupp, hrow, ?_⟩
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![x, w], ![w, z]]
    change S = Λ₁ᵀ * S * Λ₁ + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have ha_ne : a ≠ 0 := by linarith
    have hx_ne : x ≠ 0 := by linarith
    have hxm1_ne : x - 1 ≠ 0 := by linarith
    have hxz_ne : x * z - w ^ 2 ≠ 0 := by linarith
    have hxb : x * b + w * c = w / a := by dsimp [b]; field_simp; ring
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, one_smul]
    fin_cases i <;> fin_cases j <;> simp only [S, Λ₁, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      zero_ne_one, one_ne_zero, ↓reduceIte]
    · calc x = (x - 1) / x * x + 1 := by field_simp; ring
        _ = a ^ 2 * x + 1 := by rw [← ha_sq]
        _ = (a * x + 0 * w) * a + (a * w + 0 * z) * 0 + 1 := by ring
    · calc w = a * (w / a) := by field_simp
        _ = a * (x * b + w * c) := by rw [← hxb]
        _ = (a * x + 0 * w) * b + (a * w + 0 * z) * c + 0 := by ring
    · calc w = a * (w / a) := by field_simp
        _ = a * (x * b + w * c) := by rw [← hxb]
        _ = (b * x + c * w) * a + (b * w + c * z) * 0 + 0 := by ring
    · have hkey : x * b ^ 2 + 2 * w * b * c + z * c ^ 2 + 1 = z := by
        have hid : x * (x * b ^ 2 + 2 * w * b * c + z * c ^ 2) =
            (x * b + w * c) ^ 2 + (x * z - w ^ 2) * c ^ 2 := by ring
        have hval : x * (x * b ^ 2 + 2 * w * b * c + z * c ^ 2) = x * (z - 1) := by
          rw [hid, hxb, div_pow, ha_sq, hc_sq]
          field_simp
          ring
        have hsub : x * b ^ 2 + 2 * w * b * c + z * c ^ 2 = z - 1 :=
          mul_left_cancel₀ hx_ne hval
        linarith
      linarith [show (b * x + c * w) * b + (b * w + c * z) * c + 1 =
        x * b ^ 2 + 2 * w * b * c + z * c ^ 2 + 1 by ring]
  have hU_sub : U ⊆ sym2CovOf '' (var1Model G₁ ∩ var1Model G₂) := by
    intro y ⟨hy0, hy1, hy01⟩
    let S := matrixOfSym2Cov y
    have hS_eq : S = Matrix.of ![![y s(0, 0), y s(0, 1)], ![y s(0, 1), y s(1, 1)]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S, Sym2.eq_swap]
    have hS1 : S ∈ var1Model G₁ := by
      obtain ⟨Λ₁, hsupp₁, hrow₁, hlyap₁⟩ := hchol hy0 hy1 hy01
      have hρ₁ := realSpectralRadius_lt_one_of_row_sum_lt_one hrow₁
      have hu₁ := isUnit_one_sub_kronecker_transpose_of_realSpectralRadius_lt_one hρ₁
      exact hS_eq ▸ ⟨Λ₁, ⟨hρ₁, hsupp₁⟩, 1, zero_lt_one, (sigmaOf_unique hu₁).mp hlyap₁⟩
    have hS2 : S ∈ var1Model G₂ := by
      obtain ⟨Λ', hsupp', hrow', hlyap'⟩ := hchol hy1 hy0 hy01
      let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
      let Λ₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.submatrix Λ' σ σ
      have hrow₂ : ∀ i : Fin 2, ∑ j : Fin 2, |Λ₂ i j| < 1 := by
        intro i
        have hsum : ∑ j : Fin 2, |Λ' (σ i) (σ j)| = ∑ j : Fin 2, |Λ' (σ i) j| :=
          Equiv.sum_comp σ fun j ↦ |Λ' (σ i) j|
        simpa [Λ₂, hsum] using hrow' (σ i)
      have hsupp₂ : SupportedOn G₂ Λ₂ := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [G₂, Digraph.ofArcSet_adj] at hij
        simpa [Λ₂, σ] using hsupp' 1 0 (by simp [G₁, Digraph.ofArcSet_adj])
      have hρ₂ := realSpectralRadius_lt_one_of_row_sum_lt_one hrow₂
      have hu₂ := isUnit_one_sub_kronecker_transpose_of_realSpectralRadius_lt_one hρ₂
      refine ⟨Λ₂, ⟨hρ₂, hsupp₂⟩, 1, zero_lt_one, (sigmaOf_unique hu₂).mp ?_⟩
      let S' : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of ![![y s(1, 1), y s(0, 1)], ![y s(0, 1), y s(0, 0)]]
      have hlyap_S' : S' = Λ'ᵀ * S' * Λ' + 1 := by simpa only [one_smul] using hlyap'
      have hS_sub : S = Matrix.submatrix S' σ σ := by
        rw [hS_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [S', σ]
      ext i j
      have hij := congrArg (fun M ↦ M (σ i) (σ j)) hlyap_S'
      rw [hS_sub]
      simp only [Λ₂, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.transpose_apply, Matrix.submatrix_apply, one_smul, Matrix.one_apply,
        σ.injective.eq_iff] at hij ⊢
      have h0 : σ 0 = 1 := rfl
      have h1 : σ 1 = 0 := rfl
      rw [h0, h1, hij]
      ring
    exact ⟨S, ⟨hS1, hS2⟩, sym2CovOf_matrixOfSym2Cov y⟩
  have hvan : MvPolynomial.vanishingIdeal ℝ (sym2CovOf '' (var1Model G₁ ∩ var1Model G₂)) = ⊥ := by
    apply MvPolynomial.vanishingIdeal_eq_bot_of_nonempty_interior
    exact ⟨y₀, mem_interior.mpr ⟨U, hU_sub, hU_open, hy₀⟩⟩
  have hzar : covZariskiClosure (var1Model G₁ ∩ var1Model G₂) = Set.univ := by
    rw [covZariskiClosure_def, MvPolynomial.zariskiClosure_apply, hvan,
      MvPolynomial.zeroLocus_bot]
    rfl
  let _ : TopologicalSpace (Sym2 (Fin 2) → ℝ) :=
    AlgebraicGeometry.affineZariskiTopology ℝ (Sym2 (Fin 2))
  have hle₁ : covAlgDim (var1Model G₁) ≤ covAlgDim (var1Model G₁ ∩ var1Model G₂) :=
    AlgebraicGeometry.topologicalKrullDim_subspace_mono (hzar ▸ Set.subset_univ _)
  have hle₂ : covAlgDim (var1Model G₂) ≤ covAlgDim (var1Model G₁ ∩ var1Model G₂) :=
    AlgebraicGeometry.topologicalKrullDim_subspace_mono (hzar ▸ Set.subset_univ _)
  exact (max_le hle₁ hle₂).not_gt (hgen 0 1 (by decide))

end EcologicalNetworks

/-! ### 5. Section 6.3 Network Resilience and Source-Errata Witnesses
(`README.md#formalization-notes`) -/

section ResilienceAndErrata

/-- **Section 6.3 Proposition — Repaired Form (`main.tex`, lines 1658–1660,
`README.md#formalization-notes` Item 1)**:
if a maximal class `M₁ ∈ maximalClasses G` is disjoint from every other maximal class of `G` (in
particular, whenever `G` has only two maximal classes `M₁, M₂` and `Disjoint M₁ M₂`), then for all
`Λ ∈ interactionSpace G`, `ω : ℝ`, `u ∈ M₁`, and `v ∉ M₁`, the stationary covariances
`sigmaOf Λ ω u v` and `sigmaOf Λ ω v u` vanish identically. -/
theorem sigmaOf_eq_zero_of_pairwise_disjoint_maximalClasses {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {M₁ : Set V} (hdisj : ∀ M' ∈ maximalClasses G, M' ≠ M₁ → Disjoint M₁ M')
    {Λ : Matrix V V ℝ} (hΛ : Λ ∈ interactionSpace G) (ω : ℝ) {u v : V}
    (hu : u ∈ M₁) (hv : v ∉ M₁) :
    sigmaOf Λ ω u v = 0 ∧ sigmaOf Λ ω v u = 0 :=
  sigmaOf_eq_zero_of_not_sameMaximalClass hΛ ω
    (not_sameMaximalClass_of_pairwise_disjoint hdisj hu hv)

end ResilienceAndErrata

end Papers.arxiv_2504_03466
