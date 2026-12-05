module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Atenas, Heinz H. Bauschke, Minh N.
   Dao, Matthew K. Tam, "Relocated Fixed-Point Iterations with Applications to Variable Stepsize
   Resolvent Splitting", arXiv:2507.07428v3, https://arxiv.org/abs/2507.07428v3. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_07428.Preliminaries
public import Papers.arxiv_2507_07428.RelocatedIteration
public import Papers.arxiv_2507_07428.Resolvents
public import PaperLib.LinearAlgebra.Matrix.LaplacianFactor
public import PaperLib.Optimization.MonotoneOperator.KroneckerProduct
public import PaperLib.Optimization.MonotoneOperator.Perturbation

/-!
# Graph-Based Douglas--Rachford Operator and Properties

First half of Section 5.1 (plus joint continuity for `Corollary 5.4`) of Atenas, Bauschke, Dao,
and Tam (`arXiv:2507.07428v3`): `GraphDRSetting` and `Fact 5.1(i)`; splitting matrices
`graphDR_L'` (using the spanning-subgraph degree `subDeg i` on the diagonal; see `README.md`),
`graphDR_R`, `graphDR_P`; block operators `graphDR_C`, `graphDR_C_adj`, `graphDR_S_CLM`,
`graphDR_A_gamma`; forward substitution `graphDR_z`, `graphDR_op`, `graphDR_warp_A_gamma`;
`Fact 5.1(ii)--(iv)`; and joint continuity.
-/

@[expose] public section

namespace Papers.arxiv_2507_07428

open Filter MonotoneOperator Set Topology
open scoped InnerProductSpace Matrix NNReal

section GraphSetting

/-- Undirected simple graph underlying a directed edge set `E : Finset (Fin N × Fin N)`. -/
def dagSimpleGraph {N : ℕ} (E : Finset (Fin N × Fin N)) : SimpleGraph (Fin N) where
  Adj i j := i ≠ j ∧ ((i, j) ∈ E ∨ (j, i) ∈ E)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Decidable adjacency instance for `dagSimpleGraph`. -/
instance instDecidableRelDagSimpleGraphAdj {N : ℕ} (E : Finset (Fin N × Fin N)) :
    DecidableRel (dagSimpleGraph E).Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

/-- For an acyclic edge set (`∀ e ∈ E, e.1 < e.2`), adjacency reduces to `(i, j) ∈ E ∨ (j, i) ∈ E`.
-/
theorem dagSimpleGraph_adj_iff {N : ℕ} {E : Finset (Fin N × Fin N)}
    (hE : ∀ e ∈ E, e.1 < e.2) {i j : Fin N} :
    (dagSimpleGraph E).Adj i j ↔ (i, j) ∈ E ∨ (j, i) ∈ E :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨h.elim (fun h1 ↦ (hE _ h1).ne) (fun h2 ↦ (hE _ h2).ne'), h⟩⟩

/-- Connected topologically ordered DAG `G` on `Fin N` (`2 ≤ N`) and connected spanning subgraph
`G'`. -/
@[ext] structure GraphDRSetting (N : ℕ) where
  /-- At least two vertices (`N ≥ 2`). -/
  two_le : 2 ≤ N
  /-- Directed edge set of `G`. -/
  E : Finset (Fin N × Fin N)
  /-- Topological ordering condition (`(i, j) ∈ E → i < j`). -/
  acyclic : ∀ e ∈ E, e.1 < e.2
  /-- Directed edge set of the spanning subgraph `G'`. -/
  E' : Finset (Fin N × Fin N)
  /-- Spanning subgraph inclusion `E' ⊆ E`. -/
  sub : E' ⊆ E
  /-- Connectivity of the underlying undirected graph of `G'`. -/
  connectedSub : (dagSimpleGraph E').Connected

namespace GraphDRSetting
variable {N : ℕ} (G : GraphDRSetting N)

/-- Every edge of `G.E'` satisfies `e.1 < e.2`. -/
theorem acyclicSub : ∀ e ∈ G.E', e.1 < e.2 := fun e he ↦ G.acyclic e (G.sub he)
/-- Every edge of `G.E \ G.E'` satisfies `e.1 < e.2`. -/
theorem acyclicDiff : ∀ e ∈ G.E \ G.E', e.1 < e.2 := fun e he ↦ G.acyclic e (Finset.sdiff_subset he)
/-- Connectivity of `dagSimpleGraph G.E` inherited from `G.connectedSub` via `G.sub`. -/
theorem connected : (dagSimpleGraph G.E).Connected :=
  have hle : dagSimpleGraph G.E' ≤ dagSimpleGraph G.E :=
    fun _ _ ⟨hne, h⟩ ↦ ⟨hne, h.imp (fun h' ↦ G.sub h') (fun h' ↦ G.sub h')⟩
  G.connectedSub.mono hle

/-- In-degree `d_i^+` of vertex `i` in `G.E`. -/
def inDeg (i : Fin N) : ℕ := (G.E.filter fun e ↦ e.2 = i).card
/-- Out-degree `d_i^-` of vertex `i` in `G.E`. -/
def outDeg (i : Fin N) : ℕ := (G.E.filter fun e ↦ e.1 = i).card
/-- Total degree `d_i = d_i^+ + d_i^-` of vertex `i` in `G.E`. -/
def deg (i : Fin N) : ℕ := G.inDeg i + G.outDeg i
/-- Degree `d'_i` of vertex `i` in the spanning subgraph `G.E'`. -/
def subDeg (i : Fin N) : ℕ :=
  (G.E'.filter fun e ↦ e.2 = i).card + (G.E'.filter fun e ↦ e.1 = i).card
/-- Degree `\overline{d}_i` of vertex `i` in the difference graph `G.E \ G.E'`. -/
def diffDeg (i : Fin N) : ℕ :=
  ((G.E \ G.E').filter fun e ↦ e.2 = i).card + ((G.E \ G.E').filter fun e ↦ e.1 = i).card
theorem inDeg_def (i : Fin N) : G.inDeg i = (G.E.filter fun e ↦ e.2 = i).card := rfl
theorem outDeg_def (i : Fin N) : G.outDeg i = (G.E.filter fun e ↦ e.1 = i).card := rfl
theorem deg_def (i : Fin N) : G.deg i = G.inDeg i + G.outDeg i := rfl
theorem subDeg_def (i : Fin N) : G.subDeg i =
    (G.E'.filter fun e ↦ e.2 = i).card + (G.E'.filter fun e ↦ e.1 = i).card := rfl
theorem diffDeg_def (i : Fin N) : G.diffDeg i =
    ((G.E \ G.E').filter fun e ↦ e.2 = i).card + ((G.E \ G.E').filter fun e ↦ e.1 = i).card :=
  rfl

private lemma degree_dagSimpleGraph_eq {F : Finset (Fin N × Fin N)}
    (hF : ∀ e ∈ F, e.1 < e.2) (i : Fin N) :
    (F.filter fun e ↦ e.2 = i).card + (F.filter fun e ↦ e.1 = i).card =
      (dagSimpleGraph F).degree i := by
  let s₁ := (F.filter fun e ↦ e.2 = i).image Prod.fst
  let s₂ := (F.filter fun e ↦ e.1 = i).image Prod.snd
  have hnb : (dagSimpleGraph F).neighborFinset i = s₁ ∪ s₂ := by
    ext j; simp only [SimpleGraph.mem_neighborFinset, dagSimpleGraph_adj_iff hF, Finset.mem_union,
      Finset.mem_image, Finset.mem_filter, Prod.exists, s₁, s₂]
    exact ⟨Or.rec (fun h ↦ Or.inr ⟨i, j, ⟨h, rfl⟩, rfl⟩) (fun h ↦ Or.inl ⟨j, i, ⟨h, rfl⟩, rfl⟩),
      Or.rec (fun ⟨_, _, ⟨h, rfl⟩, rfl⟩ ↦ Or.inr h) (fun ⟨_, _, ⟨h, rfl⟩, rfl⟩ ↦ Or.inl h)⟩
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ by
    simp only [Finset.mem_image, Finset.mem_filter, Prod.exists, s₁, s₂] at hj₁ hj₂
    obtain ⟨_, _, ⟨ha, rfl⟩, rfl⟩ := hj₁; obtain ⟨_, _, ⟨hb, rfl⟩, rfl⟩ := hj₂
    exact lt_asymm (hF _ ha) (hF _ hb)
  have hc₁ : s₁.card = (F.filter fun e ↦ e.2 = i).card := Finset.card_image_of_injOn
    fun _ h₁ _ h₂ h ↦ Prod.ext h ((Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2.trans
      (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2.symm)
  have hc₂ : s₂.card = (F.filter fun e ↦ e.1 = i).card := Finset.card_image_of_injOn
    fun _ h₁ _ h₂ h ↦ Prod.ext ((Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2.trans
      (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2.symm) h
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_union_of_disjoint hdisj,
    hc₁, hc₂]

/-- `G.deg i` equals the undirected degree of `i` in `dagSimpleGraph G.E`. -/
theorem deg_eq_degree (i : Fin N) : G.deg i = (dagSimpleGraph G.E).degree i :=
  degree_dagSimpleGraph_eq G.acyclic i
/-- `G.subDeg i` equals the undirected degree of `i` in `dagSimpleGraph G.E'`. -/
theorem subDeg_eq_degree (i : Fin N) : G.subDeg i = (dagSimpleGraph G.E').degree i :=
  degree_dagSimpleGraph_eq G.acyclicSub i
/-- `G.diffDeg i` equals the undirected degree of `i` in `dagSimpleGraph (G.E \ G.E')`. -/
theorem diffDeg_eq_degree (i : Fin N) : G.diffDeg i = (dagSimpleGraph (G.E \ G.E')).degree i :=
  degree_dagSimpleGraph_eq G.acyclicDiff i

/-- Partition of degrees across `E'` and `E \ E'`: `subDeg i + diffDeg i = deg i`. -/
theorem subDeg_add_diffDeg (i : Fin N) : G.subDeg i + G.diffDeg i = G.deg i := by
  have hc (p : Fin N × Fin N → Prop) [DecidablePred p] :
      (G.E'.filter p).card + ((G.E \ G.E').filter p).card = (G.E.filter p).card := by
    rw [← Finset.card_union_of_disjoint (disjoint_sdiff_self_right.mono
      (Finset.filter_subset p G.E') (Finset.filter_subset p (G.E \ G.E'))),
      ← Finset.filter_union, Finset.union_sdiff_of_subset G.sub]
  have h1 := hc fun e ↦ e.2 = i; have h2 := hc fun e ↦ e.1 = i
  dsimp only [subDeg, diffDeg, deg, inDeg, outDeg]; omega

/-- Vertex `0` of a connected topologically ordered DAG `G` has zero in-degree. -/
theorem inDeg_zero : G.inDeg ⟨0, Nat.zero_lt_of_lt G.two_le⟩ = 0 := by
  rw [inDeg_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he h2; have hlt : e.1.val < e.2.val := G.acyclic e he
  have h0 : e.2.val = 0 := congrArg Fin.val h2; omega
/-- Vertex `N - 1` of a connected topologically ordered DAG `G` has zero out-degree. -/
theorem outDeg_last :
    G.outDeg ⟨N - 1, Nat.sub_lt (Nat.zero_lt_of_lt G.two_le) zero_lt_one⟩ = 0 := by
  rw [outDeg_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he h1; have hlt : e.1.val < e.2.val := G.acyclic e he
  have hv : e.1.val = N - 1 := congrArg Fin.val h1; have hb := e.2.isLt; omega
/-- Every vertex of a connected topologically ordered DAG `G` with `N ≥ 2` has total degree at
least `1`. -/
theorem one_le_deg (i : Fin N) : 1 ≤ G.deg i := by
  have hnt : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr G.two_le
  rw [G.deg_eq_degree i]; exact G.connected.preconnected.degree_pos_of_nontrivial i
/-- Strict positivity of every vertex degree `0 < G.deg i`. -/
theorem deg_pos (i : Fin N) : 0 < G.deg i := G.one_le_deg i
/-- Sum of vertex in-degrees in `G` equals `|G.E|`. -/
theorem sum_inDeg_eq_card : ∑ i : Fin N, G.inDeg i = G.E.card := by
  simpa only [inDeg] using (Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := G.E)
    (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _).symm
/-- Sum of vertex out-degrees in `G` equals `|G.E|`. -/
theorem sum_outDeg_eq_card : ∑ i : Fin N, G.outDeg i = G.E.card := by
  simpa only [outDeg] using (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := G.E)
    (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _).symm
/-- Sum of total vertex degrees in `G` equals `2 * |G.E|`. -/
theorem sum_deg_eq_two_mul_card : ∑ i : Fin N, G.deg i = 2 * G.E.card := by
  simp only [deg, Finset.sum_add_distrib, G.sum_inDeg_eq_card, G.sum_outDeg_eq_card, two_mul]

/-- Bundle of vertex-degree identities for a connected topologically ordered DAG `G` (`N ≥ 2`). -/
theorem graphDR_degree_facts :
    G.inDeg ⟨0, Nat.zero_lt_of_lt G.two_le⟩ = 0 ∧
      G.outDeg ⟨N - 1, Nat.sub_lt (Nat.zero_lt_of_lt G.two_le) zero_lt_one⟩ = 0 ∧
      (∀ i : Fin N, 1 ≤ G.deg i) ∧ ∑ i : Fin N, G.inDeg i = G.E.card ∧
      ∑ i : Fin N, G.outDeg i = G.E.card ∧ ∑ i : Fin N, G.deg i = 2 * G.E.card :=
  ⟨G.inDeg_zero, G.outDeg_last, G.one_le_deg, G.sum_inDeg_eq_card,
    G.sum_outDeg_eq_card, G.sum_deg_eq_two_mul_card⟩

end GraphDRSetting
end GraphSetting

section GraphDRMatrices
variable {N : ℕ} (G : GraphDRSetting N)

/-- Laplacian matrix `L'` of the undirected spanning subgraph `dagSimpleGraph G.E'` (with
diagonal `G.subDeg i`). -/
noncomputable def graphDR_L' : Matrix (Fin N) (Fin N) ℝ := (dagSimpleGraph G.E').lapMatrix ℝ
theorem graphDR_L'_def : graphDR_L' G = (dagSimpleGraph G.E').lapMatrix ℝ := rfl

/-- Explicit entrywise formula for `graphDR_L' G`. -/
theorem graphDR_L'_apply (i j : Fin N) : graphDR_L' G i j =
    if i = j then (G.subDeg i : ℝ) else if (i, j) ∈ G.E' ∨ (j, i) ∈ G.E' then -1 else 0 := by
  rw [graphDR_L'_def, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp [G.subDeg_eq_degree i]
  · simp only [hij, ↓reduceIte, zero_sub, dagSimpleGraph_adj_iff G.acyclicSub]
    split_ifs <;> norm_num

/-- Skew-symmetric strictly-lower/upper splitting matrix `R` derived from `L'`. -/
noncomputable def graphDR_R : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else if j < i then graphDR_L' G i j else -graphDR_L' G i j
theorem graphDR_R_def : graphDR_R G = Matrix.of fun i j ↦
    if i = j then 0 else if j < i then graphDR_L' G i j else -graphDR_L' G i j := rfl

/-- Symmetry of `graphDR_L' G`. -/
theorem graphDR_L'_transpose : (graphDR_L' G)ᵀ = graphDR_L' G :=
  (dagSimpleGraph G.E').isSymm_lapMatrix ℝ

/-- `graphDR_R G` is skew-symmetric: `Rᵀ = -R`. -/
theorem graphDR_R_transpose_eq_neg : (graphDR_R G)ᵀ = -graphDR_R G := by
  ext i j; rw [Matrix.transpose_apply, Matrix.neg_apply, graphDR_R_def, Matrix.of_apply,
    Matrix.of_apply]
  have hsymm : graphDR_L' G j i = graphDR_L' G i j := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (graphDR_L'_transpose G) i) j
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · simp only [hlt.ne', hlt.ne, ↓reduceIte, hlt, not_lt.mpr hlt.le, hsymm, neg_neg]
  · simp only [↓reduceIte, neg_zero]
  · simp only [hgt.ne, hgt.ne', ↓reduceIte, not_lt.mpr hgt.le, hgt, hsymm]

/-- Difference-edge matrix `P` for `G.E \ G.E'`. -/
noncomputable def graphDR_P : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i = j then (G.diffDeg i : ℝ) else if (j, i) ∈ G.E \ G.E' then -2 else 0
theorem graphDR_P_def : graphDR_P G = Matrix.of fun i j ↦
    if i = j then (G.diffDeg i : ℝ) else if (j, i) ∈ G.E \ G.E' then -2 else 0 := rfl

/-- Symmetric part identity: `P + Pᵀ = 2 • L_{G \ G'}`. -/
theorem graphDR_P_add_transpose :
    graphDR_P G + (graphDR_P G)ᵀ = (2 : ℝ) • (dagSimpleGraph (G.E \ G.E')).lapMatrix ℝ := by
  ext i j; rw [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
    SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply, graphDR_P_def, Matrix.of_apply, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp [G.diffDeg_eq_degree i, two_mul]
  · simp only [hij, Ne.symm hij, ↓reduceIte, zero_sub, dagSimpleGraph_adj_iff G.acyclicDiff]
    by_cases h1 : (j, i) ∈ G.E \ G.E'
    · have h2 : (i, j) ∉ G.E \ G.E' := fun h' ↦ lt_asymm (G.acyclicDiff _ h1) (G.acyclicDiff _ h')
      simp [h1, h2]
    · by_cases h2 : (i, j) ∈ G.E \ G.E' <;> simp [h1, h2]

/-- `graphDR_P G + (graphDR_P G)ᵀ` is positive semidefinite. -/
theorem graphDR_P_add_transpose_posSemidef : (graphDR_P G + (graphDR_P G)ᵀ).PosSemidef :=
  graphDR_P_add_transpose G ▸
    ((dagSimpleGraph (G.E \ G.E')).posSemidef_lapMatrix ℝ).smul zero_le_two

/-- Entrywise formula for `L' + R + P`: diagonal `G.deg i`, `-2` on `(j, i) ∈ G.E`, else `0`. -/
theorem graphDR_L'_add_R_add_P_apply (i j : Fin N) :
    (graphDR_L' G + graphDR_R G + graphDR_P G) i j =
      if i = j then (G.deg i : ℝ) else if (j, i) ∈ G.E then -2 else 0 := by
  rw [Matrix.add_apply, Matrix.add_apply, graphDR_R_def, graphDR_P_def, Matrix.of_apply,
    Matrix.of_apply]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hnot_ji : ¬ j < i := not_lt.mpr hlt.le
    have hnotE : (j, i) ∉ G.E := fun h ↦ absurd (G.acyclic _ h) hnot_ji
    simp only [hlt.ne, ↓reduceIte, hnot_ji, show (j, i) ∉ G.E \ G.E' from
      fun h ↦ hnotE (Finset.sdiff_subset h), hnotE]; ring
  · simp only [↓reduceIte, add_zero, graphDR_L'_apply, ← Nat.cast_add, G.subDeg_add_diffDeg i]
  · rw [graphDR_L'_apply]
    simp only [hgt.ne', ↓reduceIte, hgt, show (i, j) ∉ G.E' from
      fun h ↦ lt_asymm (G.acyclicSub _ h) hgt, false_or]
    by_cases hE' : (j, i) ∈ G.E'
    · simp only [hE', ↓reduceIte, show (j, i) ∉ G.E \ G.E' from
        fun h ↦ (Finset.mem_sdiff.mp h).2 hE', G.sub hE']; norm_num
    · by_cases hE : (j, i) ∈ G.E <;> simp [hE', hE, Finset.mem_sdiff]

/-- Positive semidefiniteness of the Kronecker quadratic form of `graphDR_P G`. -/
theorem kroneckerQuadForm_graphDR_P_nonneg {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (x : Fin N → X) : 0 ≤ kroneckerQuadForm (graphDR_P G) x := by
  rw [kroneckerQuadForm_eq_symm_part, kroneckerQuadForm_smul_matrix]
  exact mul_nonneg (by norm_num)
    (kroneckerQuadForm_nonneg_of_posSemidef (graphDR_P_add_transpose_posSemidef G) x)

/-- Positive semidefiniteness of the Kronecker quadratic form of `graphDR_R G + graphDR_P G`. -/
theorem kroneckerQuadForm_graphDR_R_add_P_nonneg {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (x : Fin N → X) :
    0 ≤ kroneckerQuadForm (graphDR_R G + graphDR_P G) x := by
  rw [kroneckerQuadForm_add_matrix,
    kroneckerQuadForm_eq_zero_of_skew (graphDR_R_transpose_eq_neg G), zero_add]
  exact kroneckerQuadForm_graphDR_P_nonneg G x

/-- Zero total sum of `(graphDR_R G + graphDR_P G) *ᵥ 1`, derived from `Rᵀ = -R` and
`P + Pᵀ = 2 • L_{G \ G'}`. -/
theorem sum_mulVec_const_one_graphDR_R_add_P :
    ∑ i : Fin N, ((graphDR_R G + graphDR_P G) *ᵥ (fun _ ↦ (1 : ℝ))) i = 0 := by
  let ones : Fin N → ℝ := fun _ ↦ 1
  have hR : ones ⬝ᵥ (graphDR_R G *ᵥ ones) = 0 := by
    have h1 : ones ⬝ᵥ (graphDR_R G *ᵥ ones) = -(graphDR_R G *ᵥ ones ⬝ᵥ ones) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, graphDR_R_transpose_eq_neg,
        Matrix.neg_mulVec, neg_dotProduct]
    linarith [h1, dotProduct_comm (graphDR_R G *ᵥ ones) ones]
  have hP : ones ⬝ᵥ (graphDR_P G *ᵥ ones) = 0 := by
    have hL : (dagSimpleGraph (G.E \ G.E')).lapMatrix ℝ *ᵥ ones = 0 :=
      (dagSimpleGraph (G.E \ G.E')).lapMatrix_mulVec_one_eq_zero ℝ
    have hsum : ones ⬝ᵥ ((graphDR_P G + (graphDR_P G)ᵀ) *ᵥ ones) = 0 := by
      rw [graphDR_P_add_transpose, Matrix.smul_mulVec, hL, smul_zero, dotProduct_zero]
    have hsym : ones ⬝ᵥ ((graphDR_P G)ᵀ *ᵥ ones) = ones ⬝ᵥ (graphDR_P G *ᵥ ones) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        dotProduct_comm]
    rw [Matrix.add_mulVec, dotProduct_add, hsym] at hsum; linarith
  simpa [dotProduct, ones, Matrix.add_mulVec, Finset.sum_add_distrib] using
    congrArg₂ (· + ·) hR hP

end GraphDRMatrices

section BlockOperators
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Preconditioning coupling map `C : X^{N-1} →L[ℝ] X^N × X^{N-1}`, `x ↦ (Z x, x)`. -/
noncomputable def graphDR_C {N : ℕ} (Z : Matrix (Fin N) (Fin (N - 1)) ℝ) :
    (PiLp 2 fun _ : Fin (N - 1) ↦ X) →L[ℝ]
      WithLp 2 ((PiLp 2 fun _ : Fin N ↦ X) × (PiLp 2 fun _ : Fin (N - 1) ↦ X)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (PiLp 2 fun _ : Fin N ↦ X)
    (PiLp 2 fun _ : Fin (N - 1) ↦ X)).symm.toContinuousLinearMap.comp
      ((Matrix.kronIdCLM Z).prod (ContinuousLinearMap.id ℝ _))
@[simp] theorem graphDR_C_apply {N : ℕ} (Z : Matrix (Fin N) (Fin (N - 1)) ℝ)
    (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) :
    graphDR_C Z x = WithLp.toLp 2 (Matrix.kronIdCLM Z x, x) := rfl

/-- Adjoint coupling map `C^* : X^N × X^{N-1} →L[ℝ] X^{N-1}`, `(z, v) ↦ Z^* z + v`. -/
noncomputable def graphDR_C_adj {N : ℕ} (Z : Matrix (Fin N) (Fin (N - 1)) ℝ) :
    WithLp 2 ((PiLp 2 fun _ : Fin N ↦ X) × (PiLp 2 fun _ : Fin (N - 1) ↦ X)) →L[ℝ]
      (PiLp 2 fun _ : Fin (N - 1) ↦ X) :=
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (PiLp 2 fun _ : Fin N ↦ X)
    (PiLp 2 fun _ : Fin (N - 1) ↦ X)).toContinuousLinearMap
  (Matrix.kronIdCLM Zᵀ).comp ((ContinuousLinearMap.fst ℝ _ _).comp e) +
    (ContinuousLinearMap.snd ℝ _ _).comp e
@[simp] theorem graphDR_C_adj_apply {N : ℕ} (Z : Matrix (Fin N) (Fin (N - 1)) ℝ)
    (u : WithLp 2 ((PiLp 2 fun _ : Fin N ↦ X) × (PiLp 2 fun _ : Fin (N - 1) ↦ X))) :
    graphDR_C_adj Z u = Matrix.kronIdCLM Zᵀ u.ofLp.1 + u.ofLp.2 := rfl

/-- Adjoint identity `⟪graphDR_C Z x, u⟫ = ⟪x, graphDR_C_adj Z u⟫`. -/
theorem inner_graphDR_C_left {N : ℕ} (Z : Matrix (Fin N) (Fin (N - 1)) ℝ)
    (x : PiLp 2 fun _ : Fin (N - 1) ↦ X)
    (u : WithLp 2 ((PiLp 2 fun _ : Fin N ↦ X) × (PiLp 2 fun _ : Fin (N - 1) ↦ X))) :
    ⟪graphDR_C Z x, u⟫_ℝ = ⟪x, graphDR_C_adj Z u⟫_ℝ := by
  rw [graphDR_C_apply, graphDR_C_adj_apply, WithLp.prod_inner_apply]; dsimp only
  rw [inner_add_right, Matrix.kronIdCLM_apply, Matrix.kronIdCLM_apply, Matrix.inner_kronIdMap_left]

/-- Hilbert-space adjoint of `graphDR_C Z` equals `graphDR_C_adj Z`. -/
theorem graphDR_C_adjoint [CompleteSpace X] {N : ℕ} (Z : Matrix (Fin N) (Fin (N - 1)) ℝ) :
    (graphDR_C (X := X) Z).adjoint = graphDR_C_adj Z :=
  ((ContinuousLinearMap.eq_adjoint_iff (graphDR_C_adj (X := X) Z) (graphDR_C Z)).mpr
    fun u x ↦ by rw [real_inner_comm, ← inner_graphDR_C_left Z x u, real_inner_comm]).symm

/-- Monotone continuous linear part `S` of `graphDR_A_gamma`: `(z, v) ↦ ((R+P)z - Z v, Z^* z)`. -/
noncomputable def graphDR_S_CLM {N : ℕ} (G : GraphDRSetting N)
    (Z : Matrix (Fin N) (Fin (N - 1)) ℝ) :
    WithLp 2 ((PiLp 2 fun _ : Fin N ↦ X) × (PiLp 2 fun _ : Fin (N - 1) ↦ X)) →L[ℝ]
      WithLp 2 ((PiLp 2 fun _ : Fin N ↦ X) × (PiLp 2 fun _ : Fin (N - 1) ↦ X)) :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (PiLp 2 fun _ : Fin N ↦ X)
    (PiLp 2 fun _ : Fin (N - 1) ↦ X)
  let fst := (ContinuousLinearMap.fst ℝ _ _).comp e.toContinuousLinearMap
  let snd := (ContinuousLinearMap.snd ℝ _ _).comp e.toContinuousLinearMap
  e.symm.toContinuousLinearMap.comp (((kroneckerActCLM (graphDR_R G + graphDR_P G)).comp fst -
    (Matrix.kronIdCLM Z).comp snd).prod ((Matrix.kronIdCLM Zᵀ).comp fst))
@[simp] theorem graphDR_S_CLM_apply {N : ℕ} (G : GraphDRSetting N)
    (Z : Matrix (Fin N) (Fin (N - 1)) ℝ)
    (u : WithLp 2 ((PiLp 2 fun _ : Fin N ↦ X) × (PiLp 2 fun _ : Fin (N - 1) ↦ X))) :
    graphDR_S_CLM G Z u = WithLp.toLp 2 (kroneckerActCLM (graphDR_R G + graphDR_P G) u.ofLp.1 -
      Matrix.kronIdCLM Z u.ofLp.2, Matrix.kronIdCLM Zᵀ u.ofLp.1) := rfl

/-- Monotonicity of `graphDR_S_CLM`: `0 ≤ ⟪u, graphDR_S_CLM G Z u⟫` for all `u`. -/
theorem inner_graphDR_S_CLM_nonneg {N : ℕ} (G : GraphDRSetting N)
    (Z : Matrix (Fin N) (Fin (N - 1)) ℝ)
    (u : WithLp 2 ((PiLp 2 fun _ : Fin N ↦ X) × (PiLp 2 fun _ : Fin (N - 1) ↦ X))) :
    0 ≤ ⟪u, graphDR_S_CLM G Z u⟫_ℝ := by
  rw [graphDR_S_CLM_apply, WithLp.prod_inner_apply]; dsimp only
  rw [inner_sub_right, Matrix.kronIdCLM_apply, Matrix.kronIdCLM_apply,
    Matrix.inner_kronIdMap_right, real_inner_comm (Matrix.kronIdMap Zᵀ u.ofLp.1) u.ofLp.2,
    sub_add_cancel, real_inner_comm, kroneckerActCLM_apply, ← kroneckerQuadForm_eq_inner_piLp]
  exact kroneckerQuadForm_graphDR_R_add_P_nonneg G (WithLp.ofLp u.ofLp.1)

/-- Block primal-dual monotone operator `A_γ` on `X^N × X^{N-1}`. -/
noncomputable def graphDR_A_gamma {N : ℕ} (G : GraphDRSetting N)
    (Z : Matrix (Fin N) (Fin (N - 1)) ℝ) (A : Fin N → X → Set X) (γ : ℝ) :
    WithLp 2 ((PiLp 2 fun _ : Fin N ↦ X) × (PiLp 2 fun _ : Fin (N - 1) ↦ X)) →
      Set (WithLp 2 ((PiLp 2 fun _ : Fin N ↦ X) × (PiLp 2 fun _ : Fin (N - 1) ↦ X))) :=
  opAdd (prodPairOp (opSmul γ (prodOp A)) (fun _ ↦ {0})) (ofFun (graphDR_S_CLM G Z))
theorem graphDR_A_gamma_def {N : ℕ} (G : GraphDRSetting N) (Z : Matrix (Fin N) (Fin (N - 1)) ℝ)
    (A : Fin N → X → Set X) (γ : ℝ) : graphDR_A_gamma G Z A γ =
      opAdd (prodPairOp (opSmul γ (prodOp A)) (fun _ ↦ {0})) (ofFun (graphDR_S_CLM G Z)) := rfl

/-- Coordinatewise characterization of membership in `graphDR_A_gamma G Z A γ`. -/
theorem mem_graphDR_A_gamma_iff {N : ℕ} {G : GraphDRSetting N}
    {Z : Matrix (Fin N) (Fin (N - 1)) ℝ} {A : Fin N → X → Set X} {γ : ℝ}
    {z : PiLp 2 fun _ : Fin N ↦ X} {v : PiLp 2 fun _ : Fin (N - 1) ↦ X}
    {w₁ : PiLp 2 fun _ : Fin N ↦ X} {w₂ : PiLp 2 fun _ : Fin (N - 1) ↦ X} :
    WithLp.toLp 2 (w₁, w₂) ∈ graphDR_A_gamma G Z A γ (WithLp.toLp 2 (z, v)) ↔
      (∃ y : PiLp 2 (fun _ : Fin N ↦ X), (∀ i, y i ∈ A i (z i)) ∧
        γ • y + kroneckerActCLM (graphDR_R G + graphDR_P G) z - Matrix.kronIdCLM Z v = w₁) ∧
      Matrix.kronIdCLM Zᵀ z = w₂ := by
  rw [graphDR_A_gamma_def, mem_opAdd_iff]; constructor
  · rintro ⟨u, hu, s, hs, huv⟩
    rw [mem_ofFun_iff] at hs; rw [mem_prodPairOp_iff, mem_opSmul_iff] at hu
    obtain ⟨⟨y, hy, hyu⟩, hu₂⟩ := hu
    have h1 := congrArg (fun p ↦ p.ofLp.1) (hs ▸ huv)
    have h2 := congrArg (fun p ↦ p.ofLp.2) (hs ▸ huv)
    simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, graphDR_S_CLM_apply,
      Set.mem_singleton_iff.mp hu₂, zero_add] at h1 h2
    rw [← hyu, ← add_sub_assoc] at h1; exact ⟨⟨y, mem_prodOp_iff.mp hy, h1⟩, h2⟩
  · rintro ⟨⟨y, hy, h1⟩, h2⟩
    refine ⟨WithLp.toLp 2 (γ • y, 0), mem_prodPairOp_iff.mpr
      ⟨mem_opSmul_iff.mpr ⟨y, mem_prodOp_iff.mpr hy, rfl⟩, Set.mem_singleton 0⟩,
      graphDR_S_CLM G Z (WithLp.toLp 2 (z, v)), rfl, ?_⟩
    apply WithLp.ofLp_injective; apply Prod.ext
    · simp only [WithLp.ofLp_add, Prod.fst_add, graphDR_S_CLM_apply]; rw [← add_sub_assoc, h1]
    · simp only [WithLp.ofLp_add, Prod.snd_add, graphDR_S_CLM_apply, zero_add, h2]

/-- Monotonicity of `graphDR_A_gamma` whenever every `A i` is monotone and `0 ≤ γ`. -/
theorem isSetMonotone_graphDR_A_gamma {N : ℕ} (G : GraphDRSetting N)
    (Z : Matrix (Fin N) (Fin (N - 1)) ℝ) {A : Fin N → X → Set X}
    (hA : ∀ i, IsSetMonotone (A i)) {γ : ℝ} (hγ : 0 ≤ γ) :
    IsSetMonotone (graphDR_A_gamma G Z A γ) :=
  isSetMonotone_opAdd (isSetMonotone_prodPairOp (isSetMonotone_opSmul hγ
    (isSetMonotone_prodOp hA)) fun _ _ _ _ hu hv ↦ by
      rw [Set.mem_singleton_iff.mp hu, Set.mem_singleton_iff.mp hv, sub_self, inner_zero_right])
    (isSetMonotone_ofFun_iff (B := graphDR_S_CLM (X := X) G Z) |>.mpr fun x y ↦ by
      rw [← map_sub, real_inner_comm]; exact inner_graphDR_S_CLM_nonneg G Z (x - y))

/-- Maximal monotonicity of the block primal-dual operator `graphDR_A_gamma`. -/
theorem isMaximalMonotone_graphDR_A_gamma [CompleteSpace X] {N : ℕ} (G : GraphDRSetting N)
    (Z : Matrix (Fin N) (Fin (N - 1)) ℝ) {A : Fin N → X → Set X}
    (hA : ∀ i, IsMaximalMonotone (A i)) {γ : ℝ} (hγ : 0 < γ) :
    IsMaximalMonotone (graphDR_A_gamma G Z A γ) :=
  let Z₀ : (PiLp 2 fun _ : Fin (N - 1) ↦ X) → Set (PiLp 2 fun _ : Fin (N - 1) ↦ X) := fun _ ↦ {0}
  have hzero : IsMaximalMonotone Z₀ :=
    (funext fun _ ↦ (ofFun_def 0 _).symm : Z₀ = ofFun 0) ▸ isMaximalMonotone_zero
  ((IsMaximalMonotone.prodOp hA).opSmul hγ |>.prodPairOp hzero).add_continuousLinearMap
    (inner_graphDR_S_CLM_nonneg G Z)

end BlockOperators

section ForwardSubstitutionAndWarp
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Strong recursion helper on `k : ℕ` computing forward substitution `graphDR_z`. -/
noncomputable def graphDRZNat {N : ℕ} (G : GraphDRSetting N)
    (Z : Matrix (Fin N) (Fin (N - 1)) ℝ) (A : Fin N → X → Set X) (γ : ℝ)
    (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) (k : ℕ) : X :=
  if hk : k < N then
    let i : Fin N := ⟨k, hk⟩
    let prev : X := ∑ h : Fin N, if he : (h, i) ∈ G.E then
      have : h.1 < k := G.acyclic _ he; graphDRZNat G Z A γ x h.1 else 0
    resolvent (A i) (γ / (G.deg i : ℝ))
      ((2 / (G.deg i : ℝ)) • prev + (1 / (G.deg i : ℝ)) • (Matrix.kronIdCLM Z x) i)
  else 0
termination_by k

/-- Forward-substitution vector `z = (z_0, ..., z_{N-1})` for graph-based Douglas--Rachford
splitting. -/
noncomputable def graphDR_z {N : ℕ} (G : GraphDRSetting N)
    (Z : Matrix (Fin N) (Fin (N - 1)) ℝ) (A : Fin N → X → Set X) (γ : ℝ)
    (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) : Fin N → X := fun i ↦ graphDRZNat G Z A γ x i.1

/-- Defining recursive equation for `graphDR_z`. -/
theorem graphDR_z_apply {N : ℕ} (G : GraphDRSetting N) (Z : Matrix (Fin N) (Fin (N - 1)) ℝ)
    (A : Fin N → X → Set X) (γ : ℝ) (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) (i : Fin N) :
    graphDR_z G Z A γ x i = resolvent (A i) (γ / G.deg i)
      ((2 / (G.deg i : ℝ)) • (∑ h : Fin N, if (h, i) ∈ G.E then graphDR_z G Z A γ x h else 0) +
        (1 / (G.deg i : ℝ)) • Matrix.kronIdCLM Z x i) := by
  change graphDRZNat G Z A γ x i.1 = _; rw [graphDRZNat.eq_def]; simp only [i.isLt, ↓reduceDIte]
  have hsum : (∑ h : Fin N, if he : (h, (⟨i.1, i.isLt⟩ : Fin N)) ∈ G.E then
      graphDRZNat G Z A γ x h.1 else 0) =
      ∑ h : Fin N, if (h, i) ∈ G.E then graphDR_z G Z A γ x h else 0 :=
    Finset.sum_congr rfl fun h _ ↦ by by_cases he : (h, i) ∈ G.E <;> simp [he, graphDR_z]
  rw [hsum]

/-- Any vector `z : Fin N → X` satisfying the forward-substitution equations coincides with
`graphDR_z`. -/
theorem eq_graphDR_z_of_forall {N : ℕ} {G : GraphDRSetting N}
    {Z : Matrix (Fin N) (Fin (N - 1)) ℝ} {A : Fin N → X → Set X} {γ : ℝ}
    {x : PiLp 2 fun _ : Fin (N - 1) ↦ X} {z : Fin N → X}
    (hz : ∀ i : Fin N, z i = resolvent (A i) (γ / G.deg i)
      ((2 / (G.deg i : ℝ)) • (∑ h : Fin N, if (h, i) ∈ G.E then z h else 0) +
        (1 / (G.deg i : ℝ)) • Matrix.kronIdCLM Z x i)) :
    z = graphDR_z G Z A γ x := by
  have hnat : ∀ k (hk : k < N), z ⟨k, hk⟩ = graphDR_z G Z A γ x ⟨k, hk⟩ := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; let i : Fin N := ⟨k, hk⟩; rw [hz i, graphDR_z_apply G Z A γ x i]
      have hsum : (∑ h : Fin N, if (h, i) ∈ G.E then z h else 0) =
          ∑ h : Fin N, if (h, i) ∈ G.E then graphDR_z G Z A γ x h else 0 :=
        Finset.sum_congr rfl fun h _ ↦ by
          by_cases he : (h, i) ∈ G.E
          · simp only [he, ↓reduceIte, ih h.1 (G.acyclic _ he) h.2]
          · simp only [he, ↓reduceIte]
      rw [hsum]
  ext i; exact hnat i.1 i.isLt

/-- Graph-based Douglas--Rachford operator `T_{θ,γ}(x) = x - θ Z^* z(x)`. -/
noncomputable def graphDR_op {N : ℕ} (G : GraphDRSetting N)
    (Z : Matrix (Fin N) (Fin (N - 1)) ℝ) (A : Fin N → X → Set X) (θ γ : ℝ)
    (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) : PiLp 2 fun _ : Fin (N - 1) ↦ X :=
  x - θ • Matrix.kronIdCLM Zᵀ (WithLp.toLp 2 (graphDR_z G Z A γ x))
theorem graphDR_op_def {N : ℕ} (G : GraphDRSetting N) (Z : Matrix (Fin N) (Fin (N - 1)) ℝ)
    (A : Fin N → X → Set X) (θ γ : ℝ) (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) :
    graphDR_op G Z A θ γ x =
      x - θ • Matrix.kronIdCLM Zᵀ (WithLp.toLp 2 (graphDR_z G Z A γ x)) := rfl

/-- Warped operator `C^* ▷ A_γ := (C^* A_γ⁻¹ C)⁻¹`. -/
noncomputable def graphDR_warp_A_gamma {N : ℕ} (G : GraphDRSetting N)
    (Z : Matrix (Fin N) (Fin (N - 1)) ℝ) (A : Fin N → X → Set X) (γ : ℝ) :
    (PiLp 2 fun _ : Fin (N - 1) ↦ X) → Set (PiLp 2 fun _ : Fin (N - 1) ↦ X) :=
  opInv fun u ↦ graphDR_C_adj Z '' opInv (graphDR_A_gamma G Z A γ) (graphDR_C Z u)
theorem graphDR_warp_A_gamma_def {N : ℕ} (G : GraphDRSetting N)
    (Z : Matrix (Fin N) (Fin (N - 1)) ℝ) (A : Fin N → X → Set X) (γ : ℝ) :
    graphDR_warp_A_gamma G Z A γ =
      opInv fun u ↦ graphDR_C_adj Z '' opInv (graphDR_A_gamma G Z A γ) (graphDR_C Z u) := rfl

private lemma kronIdCLM_eq_kroneckerActCLM {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (x : PiLp 2 fun _ : κ ↦ X) :
    Matrix.kronIdCLM M x = kroneckerActCLM M x := by
  ext i; rw [Matrix.kronIdCLM_apply, Matrix.kronIdMap_apply, kroneckerActCLM_apply,
    kroneckerActLp_apply]

private lemma kroneckerActCLM_split {N : ℕ} {G : GraphDRSetting N}
    {Z : Matrix (Fin N) (Fin (N - 1)) ℝ} (hZ : Matrix.IsLaplacianFactor (dagSimpleGraph G.E') Z)
    (z : PiLp 2 fun _ : Fin N ↦ X) :
    kroneckerActCLM (graphDR_L' G + graphDR_R G + graphDR_P G) z =
      Matrix.kronIdCLM Z (Matrix.kronIdCLM Zᵀ z) +
        kroneckerActCLM (graphDR_R G + graphDR_P G) z := by
  have hL : Matrix.kronIdCLM (graphDR_L' G) z = Matrix.kronIdCLM Z (Matrix.kronIdCLM Zᵀ z) := by
    simp only [graphDR_L'_def, ← hZ.mul_transpose, Matrix.kronIdCLM_apply, ← LinearMap.comp_apply,
      ← Matrix.kronIdMap_mul]
  rw [← hL, kronIdCLM_eq_kroneckerActCLM (graphDR_L' G), kroneckerActCLM_apply, add_assoc,
    kroneckerActLp_def, kroneckerAct_add_matrix, WithLp.toLp_add, ← kroneckerActLp_def,
    ← kroneckerActLp_def, ← kroneckerActCLM_apply, ← kroneckerActCLM_apply]

private lemma kroneckerActCLM_full_apply {N : ℕ} (G : GraphDRSetting N)
    (z : PiLp 2 fun _ : Fin N ↦ X) (i : Fin N) :
    kroneckerActCLM (graphDR_L' G + graphDR_R G + graphDR_P G) z i =
      (G.deg i : ℝ) • z i - (2 : ℝ) • ∑ h : Fin N, if (h, i) ∈ G.E then z h else 0 := by
  rw [kroneckerActCLM_apply, kroneckerActLp_apply]
  have hterm : ∀ j : Fin N, (graphDR_L' G + graphDR_R G + graphDR_P G) i j • z j =
      (if i = j then (G.deg i : ℝ) • z j else 0) + (if (j, i) ∈ G.E then (-2 : ℝ) • z j else 0) :=
    fun j ↦ by
      rw [graphDR_L'_add_R_add_P_apply]; by_cases hij : i = j
      · subst hij; have hnot : (i, i) ∉ G.E := fun h ↦ lt_irrefl _ (G.acyclic _ h); simp [hnot]
      · by_cases hji : (j, i) ∈ G.E <;> simp [hij, hji]
  simp_rw [hterm]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [show (∑ j : Fin N, if (j, i) ∈ G.E then (-2 : ℝ) • z j else 0) =
      -((2 : ℝ) • ∑ j : Fin N, if (j, i) ∈ G.E then z j else 0) by
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp [neg_smul], sub_eq_add_neg]

/-- Exact resolvent characterization of the warped operator `C^* ▷ A_γ`:
`x - w ∈ (C^* ▷ A_γ)(w) ↔ w = x - Z^* z(x)`. -/
theorem mem_graphDR_warp_iff [CompleteSpace X] {N : ℕ} {G : GraphDRSetting N}
    {Z : Matrix (Fin N) (Fin (N - 1)) ℝ} (hZ : Matrix.IsLaplacianFactor (dagSimpleGraph G.E') Z)
    {A : Fin N → X → Set X} (hA : ∀ i, IsMaximalMonotone (A i))
    {γ : ℝ} (hγ : 0 < γ) (x w : PiLp 2 fun _ : Fin (N - 1) ↦ X) :
    x - w ∈ graphDR_warp_A_gamma G Z A γ w ↔
      w = x - Matrix.kronIdCLM Zᵀ (WithLp.toLp 2 (graphDR_z G Z A γ x)) := by
  rw [graphDR_warp_A_gamma_def, mem_opInv_iff, Set.mem_image]; constructor
  · rintro ⟨p, hp, hpw⟩
    rw [mem_opInv_iff, graphDR_C_apply, show p = WithLp.toLp 2 (p.ofLp.1, p.ofLp.2) from rfl,
      mem_graphDR_A_gamma_iff] at hp
    rw [show p = WithLp.toLp 2 (p.ofLp.1, p.ofLp.2) from rfl, graphDR_C_adj_apply,
      WithLp.ofLp_toLp] at hpw
    rcases hp with ⟨⟨y, hy, h1⟩, h2⟩
    have hw_eq : w = x - Matrix.kronIdCLM Zᵀ p.ofLp.1 := eq_sub_of_add_eq' (h2.symm ▸ by abel)
    have hfull : γ • y + kroneckerActCLM (graphDR_L' G + graphDR_R G + graphDR_P G) p.ofLp.1 =
        Matrix.kronIdCLM Z x := by
      have heq := map_add (Matrix.kronIdCLM (E := X) Z) p.ofLp.2 (x - w)
      rw [← h1, add_comm (Matrix.kronIdCLM Z p.ofLp.2), sub_add_cancel] at heq
      have hZx : Matrix.kronIdCLM Z (p.ofLp.2 + (x - w)) =
          Matrix.kronIdCLM Z x - Matrix.kronIdCLM Z (Matrix.kronIdCLM Zᵀ p.ofLp.1) := by
        rw [show p.ofLp.2 + (x - w) = x - Matrix.kronIdCLM Zᵀ p.ofLp.1 by rw [← hpw, h2]; abel,
          map_sub]
      rw [kroneckerActCLM_split hZ, ← eq_sub_iff_add_eq'.mp hZx, heq]; abel
    have hz_eq : (fun i ↦ p.ofLp.1 i) = graphDR_z G Z A γ x := eq_graphDR_z_of_forall fun i ↦ by
      have hd : 0 < (G.deg i : ℝ) := Nat.cast_pos.mpr (G.deg_pos i)
      rw [(hA i).eq_resolvent_iff (div_pos hγ hd)]; refine ⟨y i, hy i, ?_⟩
      have hi := congrArg (fun q : PiLp 2 fun _ : Fin N ↦ X ↦ q i) hfull
      simp only [PiLp.add_apply, PiLp.smul_apply, kroneckerActCLM_full_apply] at hi
      have hdiv := congrArg ((G.deg i : ℝ)⁻¹ • ·) hi
      rw [smul_add, smul_sub, smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ hd.ne', one_smul,
        inv_mul_eq_div, inv_mul_eq_div] at hdiv
      rw [one_div, ← hdiv]; abel
    rw [hw_eq, show p.ofLp.1 = WithLp.toLp 2 (graphDR_z G Z A γ x) from
      PiLp.ext fun i ↦ congrFun hz_eq i]
  · intro hw
    let z : PiLp 2 fun _ : Fin N ↦ X := WithLp.toLp 2 (graphDR_z G Z A γ x)
    let v : PiLp 2 fun _ : Fin (N - 1) ↦ X := x - (2 : ℝ) • Matrix.kronIdCLM Zᵀ z
    let y : PiLp 2 fun _ : Fin N ↦ X := WithLp.toLp 2 fun i ↦ (γ / G.deg i)⁻¹ •
      (((2 / (G.deg i : ℝ)) • (∑ h : Fin N, if (h, i) ∈ G.E then graphDR_z G Z A γ x h else 0) +
        (1 / (G.deg i : ℝ)) • Matrix.kronIdCLM Z x i) - graphDR_z G Z A γ x i)
    refine ⟨WithLp.toLp 2 (z, v), ?_, by
      rw [graphDR_C_adj_apply, WithLp.ofLp_toLp, hw]; dsimp [v]; module⟩
    rw [mem_opInv_iff, graphDR_C_apply, mem_graphDR_A_gamma_iff]
    refine ⟨⟨y, fun i ↦ ?_, ?_⟩, by rw [hw]; abel⟩
    · simpa only [y, PiLp.smul_apply] using ((hA i).eq_resolvent_iff_mem
        (div_pos hγ (Nat.cast_pos.mpr (G.deg_pos i)))).mp (graphDR_z_apply G Z A γ x i)
    · have hZ_rhs : Matrix.kronIdCLM Z (x - w) + Matrix.kronIdCLM Z v =
          Matrix.kronIdCLM Z x - Matrix.kronIdCLM Z (Matrix.kronIdCLM Zᵀ z) := by
        rw [← map_add, show (x - w) + v = x - Matrix.kronIdCLM Zᵀ z by
          dsimp only [v]; rw [hw]; module, map_sub]
      rw [sub_eq_iff_eq_add, hZ_rhs, eq_sub_iff_add_eq]; ext i
      have hd : (G.deg i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (G.deg_pos i)).ne'
      have hyi : γ • y i = (2 : ℝ) • (∑ h : Fin N, if (h, i) ∈ G.E then z h else 0) +
          Matrix.kronIdCLM Z x i - (G.deg i : ℝ) • z i := by
        dsimp only [y, z]; rw [smul_smul, inv_div, mul_div_cancel₀ _ hγ.ne', smul_sub, smul_add,
          smul_smul, smul_smul, mul_div_cancel₀ _ hd, mul_div_cancel₀ _ hd, one_smul]
      rw [add_assoc, PiLp.add_apply, add_comm (kroneckerActCLM (graphDR_R G + graphDR_P G) z),
        ← kroneckerActCLM_split hZ, PiLp.smul_apply, hyi, kroneckerActCLM_full_apply]
      abel

/-- `graphDR_warp_A_gamma` is monotone whenever every `A i` is monotone and `0 ≤ γ`. -/
theorem isSetMonotone_graphDR_warp {N : ℕ} (G : GraphDRSetting N)
    (Z : Matrix (Fin N) (Fin (N - 1)) ℝ) {A : Fin N → X → Set X}
    (hA : ∀ i, IsSetMonotone (A i)) {γ : ℝ} (hγ : 0 ≤ γ) :
    IsSetMonotone (graphDR_warp_A_gamma G Z A γ) := by
  intro w₁ w₂ u₁ u₂ hu₁ hu₂
  rw [graphDR_warp_A_gamma_def, mem_opInv_iff, Set.mem_image] at hu₁ hu₂
  obtain ⟨p₁, hp₁, hpw₁⟩ := hu₁; obtain ⟨p₂, hp₂, hpw₂⟩ := hu₂
  rw [mem_opInv_iff] at hp₁ hp₂
  rw [← hpw₁, ← hpw₂, ← map_sub, real_inner_comm, ← inner_graphDR_C_left, map_sub,
    real_inner_comm]
  exact isSetMonotone_graphDR_A_gamma G Z hA hγ hp₁ hp₂

/-- Unconditional maximal monotonicity of `C^* ▷ A_γ` via Minty's theorem. -/
theorem isMaximalMonotone_graphDR_warp [CompleteSpace X] {N : ℕ} {G : GraphDRSetting N}
    {Z : Matrix (Fin N) (Fin (N - 1)) ℝ} (hZ : Matrix.IsLaplacianFactor (dagSimpleGraph G.E') Z)
    {A : Fin N → X → Set X} (hA : ∀ i, IsMaximalMonotone (A i)) {γ : ℝ} (hγ : 0 < γ) :
    IsMaximalMonotone (graphDR_warp_A_gamma G Z A γ) :=
  (isSetMonotone_graphDR_warp G Z (fun i ↦ (hA i).isSetMonotone) hγ.le
    ).isMaximalMonotone_of_surjective_id_add fun x ↦
      ⟨x - Matrix.kronIdCLM Zᵀ (WithLp.toLp 2 (graphDR_z G Z A γ x)),
        (mem_graphDR_warp_iff hZ hA hγ x _).mpr rfl⟩

/-- Unit resolvent formula `J_{C^* ▷ A_γ}(x) = x - Z^* z(x)`. -/
theorem resolvent_graphDR_warp_one_eq [CompleteSpace X] {N : ℕ} {G : GraphDRSetting N}
    {Z : Matrix (Fin N) (Fin (N - 1)) ℝ} (hZ : Matrix.IsLaplacianFactor (dagSimpleGraph G.E') Z)
    {A : Fin N → X → Set X} (hA : ∀ i, IsMaximalMonotone (A i))
    {γ : ℝ} (hγ : 0 < γ) (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) :
    resolvent (graphDR_warp_A_gamma G Z A γ) 1 x =
      x - Matrix.kronIdCLM Zᵀ (WithLp.toLp 2 (graphDR_z G Z A γ x)) := by
  symm; rw [(isMaximalMonotone_graphDR_warp hZ hA hγ).eq_resolvent_iff_mem zero_lt_one, inv_one,
    one_smul]; exact (mem_graphDR_warp_iff hZ hA hγ x _).mpr rfl

/-- Relaxation representation:
`graphDR_op G Z A θ γ x = (1 - θ) • x + θ • J_{C^* ▷ A_γ}(x)`. -/
theorem graphDR_op_eq_relaxed_resolvent [CompleteSpace X] {N : ℕ} {G : GraphDRSetting N}
    {Z : Matrix (Fin N) (Fin (N - 1)) ℝ} (hZ : Matrix.IsLaplacianFactor (dagSimpleGraph G.E') Z)
    {A : Fin N → X → Set X} (hA : ∀ i, IsMaximalMonotone (A i))
    (θ : ℝ) {γ : ℝ} (hγ : 0 < γ) (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) :
    graphDR_op G Z A θ γ x = (1 - θ) • x + θ • resolvent (graphDR_warp_A_gamma G Z A γ) 1 x := by
  rw [graphDR_op_def, resolvent_graphDR_warp_one_eq hZ hA hγ x]; module

end ForwardSubstitutionAndWarp

section Fact51AndJointContinuity
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Characterization of zeros of `graphDR_A_gamma`: `(z, v) ∈ zer(A_γ)` for some `v` iff
`z = (ζ, ..., ζ)` with `ζ ∈ zer(∑ A_i)`. -/
theorem mem_zeroSet_graphDR_A_gamma_iff {N : ℕ} {G : GraphDRSetting N}
    {Z : Matrix (Fin N) (Fin (N - 1)) ℝ} (hZ : Matrix.IsLaplacianFactor (dagSimpleGraph G.E') Z)
    (A : Fin N → X → Set X) {γ : ℝ} (hγ : 0 < γ) (z : PiLp 2 fun _ : Fin N ↦ X) :
    (∃ v : PiLp 2 (fun _ : Fin (N - 1) ↦ X),
        WithLp.toLp 2 (z, v) ∈ zeroSet (graphDR_A_gamma G Z A γ)) ↔
      ∃ ζ : X, (∀ i, z i = ζ) ∧ ζ ∈ zeroSet (opSum Finset.univ A) := by
  have hconst_sum : ∀ ζ : X,
      ∑ i : Fin N, kroneckerActCLM (graphDR_R G + graphDR_P G) (WithLp.toLp 2 fun _ ↦ ζ) i = 0 :=
    fun ζ ↦ by
      have h1 : ∀ i : Fin N,
          kroneckerActCLM (graphDR_R G + graphDR_P G) (WithLp.toLp 2 fun _ ↦ ζ) i =
            ((graphDR_R G + graphDR_P G) *ᵥ (fun _ ↦ (1 : ℝ))) i • ζ := fun i ↦ by
        rw [kroneckerActCLM_apply, kroneckerActLp_apply]
        simp [Matrix.mulVec, dotProduct, Finset.sum_smul]
      simp_rw [h1, ← Finset.sum_smul, sum_mulVec_const_one_graphDR_R_add_P G, zero_smul]
  constructor
  · rintro ⟨v, hv⟩
    rw [mem_zeroSet_iff] at hv
    change WithLp.toLp 2 (0, 0) ∈ graphDR_A_gamma G Z A γ (WithLp.toLp 2 (z, v)) at hv
    rw [mem_graphDR_A_gamma_iff] at hv; rcases hv with ⟨⟨y, hy, h1⟩, h2⟩
    have hconst := (hZ.mem_ker_kronIdCLM_transpose_iff G.connectedSub z).mp
      (LinearMap.mem_ker.mpr h2)
    let i₀ : Fin N := ⟨0, Nat.zero_lt_of_lt G.two_le⟩; refine ⟨z i₀, fun i ↦ hconst i i₀, ?_⟩
    have hsum0 := (hZ.mem_range_kronIdCLM_iff G.connectedSub
      (γ • y + kroneckerActCLM (graphDR_R G + graphDR_P G) z)).mp ⟨v, (sub_eq_zero.mp h1).symm⟩
    rw [show z = WithLp.toLp 2 (fun _ : Fin N ↦ z i₀) from PiLp.ext fun i ↦ hconst i i₀] at hsum0
    simp only [PiLp.add_apply, PiLp.smul_apply, Finset.sum_add_distrib, hconst_sum (z i₀),
      add_zero, ← Finset.smul_sum] at hsum0
    rw [mem_zeroSet_iff, mem_opSum_iff]
    exact ⟨fun i ↦ y i, fun i _ ↦ (hconst i i₀) ▸ hy i, (smul_eq_zero.mp hsum0).resolve_left hγ.ne'⟩
  · rintro ⟨ζ, hz, hζ⟩
    rw [mem_zeroSet_iff, mem_opSum_iff] at hζ; obtain ⟨u, hu, husum⟩ := hζ
    let y : PiLp 2 fun _ : Fin N ↦ X := WithLp.toLp 2 u
    let w := γ • y + kroneckerActCLM (graphDR_R G + graphDR_P G) z
    have hw_sum : ∑ i : Fin N, w i = 0 := by
      dsimp only [w]; rw [show z = WithLp.toLp 2 (fun _ : Fin N ↦ ζ) from PiLp.ext hz]
      simp only [PiLp.add_apply, PiLp.smul_apply, Finset.sum_add_distrib, hconst_sum ζ,
        add_zero, ← Finset.smul_sum]; simp [y, husum]
    obtain ⟨v, hv⟩ := (hZ.mem_range_kronIdCLM_iff G.connectedSub w).mpr hw_sum; refine ⟨v, ?_⟩
    rw [mem_zeroSet_iff]
    change WithLp.toLp 2 (0, 0) ∈ graphDR_A_gamma G Z A γ (WithLp.toLp 2 (z, v))
    rw [mem_graphDR_A_gamma_iff]
    exact ⟨⟨y, fun i ↦ by simpa [y, hz i] using hu i (Finset.mem_univ i), sub_eq_zero.mpr hv.symm⟩,
      LinearMap.mem_ker.mp ((hZ.mem_ker_kronIdCLM_transpose_iff G.connectedSub z).mpr
        fun i j ↦ by rw [hz i, hz j])⟩

/-- For `θ ∈ (0, 2)` and `γ > 0`, `graphDR_op G Z A θ γ` is `(θ / 2)`-averaged. -/
theorem isAveraged_graphDR_op [CompleteSpace X] {N : ℕ} {G : GraphDRSetting N}
    {Z : Matrix (Fin N) (Fin (N - 1)) ℝ} (hZ : Matrix.IsLaplacianFactor (dagSimpleGraph G.E') Z)
    {A : Fin N → X → Set X} (hA : ∀ i, IsMaximalMonotone (A i))
    {θ γ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 2) (hγ : 0 < γ) :
    IsAveraged (θ / 2) (graphDR_op G Z A θ γ) := by
  have havgJ : IsAveraged (1 / 2 : ℝ) (resolvent (graphDR_warp_A_gamma G Z A γ) 1) :=
    isFirmlyNonexpansive_iff_isAveraged_one_half.mp
      ((isMaximalMonotone_graphDR_warp hZ hA hγ).isFirmlyNonexpansive_resolvent zero_lt_one)
  have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ)⁻¹ := by simpa only [one_div, inv_inv] using hθ
  have havg := (isAveraged_iff_relaxed (by norm_num) hθ_mem
    (resolvent (graphDR_warp_A_gamma G Z A γ) 1)).mp havgJ
  rwa [show θ * (1 / 2 : ℝ) = θ / 2 by ring,
    show (fun x ↦ (1 - θ) • x + θ • resolvent (graphDR_warp_A_gamma G Z A γ) 1 x) =
      graphDR_op G Z A θ γ from
      funext fun x ↦ (graphDR_op_eq_relaxed_resolvent hZ hA θ hγ x).symm] at havg

/-- For `θ ≠ 0` and `γ > 0`, `Fix(T_{θ,γ}) = C^*(zer(A_γ))`. -/
theorem fixedPoints_graphDR_op_eq [CompleteSpace X] {N : ℕ} {G : GraphDRSetting N}
    {Z : Matrix (Fin N) (Fin (N - 1)) ℝ} (hZ : Matrix.IsLaplacianFactor (dagSimpleGraph G.E') Z)
    {A : Fin N → X → Set X} (hA : ∀ i, IsMaximalMonotone (A i))
    {θ γ : ℝ} (hθ : θ ≠ 0) (hγ : 0 < γ) :
    Function.fixedPoints (graphDR_op G Z A θ γ) =
      graphDR_C_adj Z '' zeroSet (graphDR_A_gamma G Z A γ) := by
  ext x; rw [Function.mem_fixedPoints_iff]; change graphDR_op G Z A θ γ x = x ↔ _
  rw [graphDR_op_eq_relaxed_resolvent hZ hA θ hγ x]
  have hfix : (1 - θ) • x + θ • resolvent (graphDR_warp_A_gamma G Z A γ) 1 x = x ↔
      resolvent (graphDR_warp_A_gamma G Z A γ) 1 x = x := by
    have hlin : (1 - θ) • x + θ • resolvent (graphDR_warp_A_gamma G Z A γ) 1 x - x =
        θ • (resolvent (graphDR_warp_A_gamma G Z A γ) 1 x - x) := by module
    rw [← sub_eq_zero, hlin, smul_eq_zero, sub_eq_zero]
    exact ⟨fun h ↦ h.resolve_left hθ, fun h ↦ Or.inr h⟩
  rw [hfix, (isMaximalMonotone_graphDR_warp hZ hA hγ).isFixedPt_resolvent_iff zero_lt_one,
    mem_zeroSet_iff, graphDR_warp_A_gamma_def, mem_opInv_iff, map_zero]
  simp only [Set.mem_image, mem_zeroSet_iff, mem_opInv_iff, eq_comm]

/-- Nonemptiness of `Fix(T_{θ,γ})` from nonemptiness of `zer(∑ A_i)`. -/
theorem nonempty_fixedPoints_graphDR_op [CompleteSpace X] {N : ℕ} {G : GraphDRSetting N}
    {Z : Matrix (Fin N) (Fin (N - 1)) ℝ} (hZ : Matrix.IsLaplacianFactor (dagSimpleGraph G.E') Z)
    {A : Fin N → X → Set X} (hA : ∀ i, IsMaximalMonotone (A i))
    {θ γ : ℝ} (hθ : θ ≠ 0) (hγ : 0 < γ) (hzer : (zeroSet (opSum Finset.univ A)).Nonempty) :
    (Function.fixedPoints (graphDR_op G Z A θ γ)).Nonempty := by
  obtain ⟨ζ, hζ⟩ := hzer
  obtain ⟨v, hv⟩ := (mem_zeroSet_graphDR_A_gamma_iff hZ A hγ (WithLp.toLp 2 fun _ ↦ ζ)).mpr
    ⟨ζ, fun _ ↦ rfl, hζ⟩
  rw [fixedPoints_graphDR_op_eq hZ hA hθ hγ]
  exact ⟨graphDR_C_adj Z (WithLp.toLp 2 (WithLp.toLp 2 (fun _ ↦ ζ), v)), Set.mem_image_of_mem _ hv⟩

/-- Joint continuity of `(x, γ) ↦ graphDR_z G Z A γ x` on `X^{N-1} × (0, ∞)`. -/
theorem continuousOn_graphDR_z [CompleteSpace X] {N : ℕ} (G : GraphDRSetting N)
    (Z : Matrix (Fin N) (Fin (N - 1)) ℝ) {A : Fin N → X → Set X}
    (hA : ∀ i, IsMaximalMonotone (A i)) :
    ContinuousOn (fun p : (PiLp 2 fun _ : Fin (N - 1) ↦ X) × ℝ ↦ graphDR_z G Z A p.2 p.1)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
  let S : Set ((PiLp 2 fun _ : Fin (N - 1) ↦ X) × ℝ) := Set.univ ×ˢ Set.Ioi (0 : ℝ)
  rw [continuousOn_pi]; intro i
  have hnat : ∀ k (hk : k < N), ContinuousOn (fun p : (PiLp 2 fun _ : Fin (N - 1) ↦ X) × ℝ ↦
      graphDR_z G Z A p.2 p.1 ⟨k, hk⟩) S := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; let j : Fin N := ⟨k, hk⟩
      have hd : 0 < (G.deg j : ℝ) := Nat.cast_pos.mpr (G.deg_pos j)
      have hprev : ContinuousOn (fun p : (PiLp 2 fun _ : Fin (N - 1) ↦ X) × ℝ ↦
          ∑ h : Fin N, if (h, j) ∈ G.E then graphDR_z G Z A p.2 p.1 h else 0) S := by
        rw [show (fun p : (PiLp 2 fun _ : Fin (N - 1) ↦ X) × ℝ ↦
              ∑ h : Fin N, if (h, j) ∈ G.E then graphDR_z G Z A p.2 p.1 h else 0) =
            ∑ h : Fin N, fun p : (PiLp 2 fun _ : Fin (N - 1) ↦ X) × ℝ ↦
              if (h, j) ∈ G.E then graphDR_z G Z A p.2 p.1 h else 0 by
            ext p; simp only [Finset.sum_apply]]
        refine Finset.sum_induction _ (fun g ↦ ContinuousOn g S)
          (fun _ _ hg₁ hg₂ ↦ hg₁.add hg₂) continuousOn_const fun h _ ↦ ?_
        by_cases he : (h, j) ∈ G.E
        · exact (ih h.1 (G.acyclic _ he) h.2).congr fun p _ ↦ by simp [he]
        · exact (continuousOn_const : ContinuousOn (fun _ ↦ (0 : X)) S).congr
            fun p _ ↦ by simp [he]
      have hZx : Continuous (fun p : (PiLp 2 fun _ : Fin (N - 1) ↦ X) × ℝ ↦
          Matrix.kronIdCLM Z p.1 j) :=
        (((ContinuousLinearMap.proj (R := ℝ) j).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ X)).toContinuousLinearMap).comp
            (Matrix.kronIdCLM Z)).continuous.comp continuous_fst
      have harg : ContinuousOn (fun p : (PiLp 2 fun _ : Fin (N - 1) ↦ X) × ℝ ↦
          (2 / (G.deg j : ℝ)) • (∑ h : Fin N, if (h, j) ∈ G.E then
            graphDR_z G Z A p.2 p.1 h else 0) +
          (1 / (G.deg j : ℝ)) • Matrix.kronIdCLM Z p.1 j) S :=
        (continuousOn_const.smul hprev).add (continuousOn_const.smul hZx.continuousOn)
      exact ((continuousOn_extResolvent (hA j)).comp
        (harg.prodMk (continuous_snd.div_const (G.deg j : ℝ)).continuousOn)
        fun p hp ↦ (div_pos hp.2 hd).le).congr fun p hp ↦ by
          dsimp only [Function.comp_def]
          rw [graphDR_z_apply G Z A p.2 p.1 j, extResolvent_of_pos _ _ (div_pos hp.2 hd)]
  exact hnat i.1 i.isLt

/-- Joint continuity of `(x, γ) ↦ graphDR_op G Z A θ γ x` on `X^{N-1} × (0, ∞)`. -/
theorem isJointlyContinuousOn_graphDR_op [CompleteSpace X] {N : ℕ} (G : GraphDRSetting N)
    (Z : Matrix (Fin N) (Fin (N - 1)) ℝ) {A : Fin N → X → Set X}
    (hA : ∀ i, IsMaximalMonotone (A i)) (θ : ℝ) :
    IsJointlyContinuousOn (Set.Ioi (0 : ℝ)) (fun γ x ↦ graphDR_op G Z A θ γ x) := by
  rw [isJointlyContinuousOn_iff]
  have hZ_cont : ContinuousOn (fun p : (PiLp 2 fun _ : Fin (N - 1) ↦ X) × ℝ ↦
      Matrix.kronIdCLM Zᵀ (WithLp.toLp 2 (graphDR_z G Z A p.2 p.1)))
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
    ((Matrix.kronIdCLM Zᵀ).continuous.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ X)).symm.continuous).comp_continuousOn
      (continuousOn_graphDR_z G Z hA)
  rw [show (fun p : (PiLp 2 fun _ : Fin (N - 1) ↦ X) × ℝ ↦ graphDR_op G Z A θ p.2 p.1) =
      fun p ↦ p.1 - θ • Matrix.kronIdCLM Zᵀ (WithLp.toLp 2 (graphDR_z G Z A p.2 p.1)) from
      funext fun p ↦ graphDR_op_def G Z A θ p.2 p.1]
  exact continuous_fst.continuousOn.sub
    ((continuousOn_const : ContinuousOn (fun _ ↦ θ) _).smul hZ_cont)

end Fact51AndJointContinuity

end Papers.arxiv_2507_07428
