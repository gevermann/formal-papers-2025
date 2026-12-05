module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carla Ferradini, Victor Gitton, V.
   Vilasini, "Cyclic quantum causal modelling with a graph separation theorem", arXiv:2502.04168
   (v1), https://arxiv.org/abs/2502.04168. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2502_04168.Defs
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
/-!
# DAG Sequential-Parallel Composition and Acyclic Probabilities

Formalizes topological-order-independent sequential-parallel composition of vertex CP maps and
the acyclic probability rule of `arXiv:2502.04168v1` under
standard Lean axioms. Source discrepancies: none.
-/
@[expose] public section
namespace Papers.arxiv_2502_04168
open scoped BigOperators ComplexOrder CStarAlgebra Kronecker MatrixOrder
open QuantumInformation
private lemma cstarMatrix_one_nonneg {I : Type*} [Fintype I] [DecidableEq I] :
    (0 : CStarMatrix I I ℂ) ≤ 1 := by
  have h := star_mul_self_nonneg (1 : CStarMatrix I I ℂ); rwa [star_one, one_mul] at h
private lemma complex_eq_ofReal_re_of_nonneg {z : ℂ} (hz : 0 ≤ z) : z = (z.re : ℂ) :=
  Complex.ext rfl (Complex.nonneg_iff.mp hz).2.symm
/-! ### 5. DAG sequential-parallel composition and the acyclic probability rule -/
section AcyclicComposition
private lemma sum_equiv_two {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : α → α → ℂ) :
    (∑ a, ∑ a', f a a') = ∑ b, ∑ b', f (e.symm b) (e.symm b') := by
  rw [Fintype.sum_equiv e _ (fun b ↦ ∑ a', f (e.symm b) a') (fun _ ↦ by rw [e.symm_apply_apply])]
  exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_equiv e _ _ (fun _ ↦ by rw [e.symm_apply_apply])
private lemma sum4_swap {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℂ) : (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  rw [show (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d from
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
private lemma kronecker_id_apply {I₁ K₁ B : Type*} [Fintype I₁] [Fintype K₁] [Fintype B]
    [DecidableEq I₁] (Φ : CStarMatrix I₁ I₁ ℂ →CP CStarMatrix K₁ K₁ ℂ)
    (M : CStarMatrix (I₁ × B) (I₁ × B) ℂ) (xOut xOut' : K₁) (w w' : B) :
    (Φ.kronecker (CompletelyPositiveMap.id (CStarMatrix B B ℂ))) M (xOut, w) (xOut', w') =
      ∑ xIn : I₁, ∑ xIn' : I₁,
        M (xIn, w) (xIn', w') * Φ (CStarMatrix.stdBasis xIn xIn') xOut xOut' := by
  classical
  rw [CompletelyPositiveMap.kronecker_def, CompletelyPositiveMap.kroneckerLinearMap_apply]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Fintype.sum_eq_single w]
  · rw [Fintype.sum_eq_single w']; · simp
    · intro j₂ hj₂; simp [CompletelyPositiveMap.id_apply, CStarMatrix.stdBasis_apply, hj₂]
  · intro i₂ hi₂; exact Finset.sum_eq_zero fun _ _ ↦ by
      simp [CompletelyPositiveMap.id_apply, CStarMatrix.stdBasis_apply, hi₂]
private lemma unique_cstarMatrix_eq_trace_smul_one {I : Type*} [Fintype I] [DecidableEq I]
    [Unique I] (M : CStarMatrix I I ℂ) : M = CStarMatrix.trace M • (1 : CStarMatrix I I ℂ) := by
  ext i j; rw [Subsingleton.elim i default, Subsingleton.elim j default]
  simp [CStarMatrix.trace_def, Matrix.trace, Unique.eq_default]
section DagSets
variable {V : Type*} [Fintype V] (D : Digraph V)
/-- Active cut-set $W_k = \{e \in E \mid \sigma^{-1}(e_1) < k \le \sigma^{-1}(e_2)\}$. -/
def dagCutSet (σ : Fin (Fintype.card V) ≃ V) (k : ℕ) : Set D.arcSet :=
  {e : D.arcSet | (σ.symm e.1.1 : ℕ) < k ∧ k ≤ (σ.symm e.1.2 : ℕ)}
/-- Bypass cut-set $\{e \in E \mid \sigma^{-1}(e_1) < k \wedge k + 1 \le \sigma^{-1}(e_2)\}$. -/
def dagBypassSet (σ : Fin (Fintype.card V) ≃ V) (k : ℕ) : Set D.arcSet :=
  {e : D.arcSet | (σ.symm e.1.1 : ℕ) < k ∧ k + 1 ≤ (σ.symm e.1.2 : ℕ)}
/-- Internal arc set $\{e \in E \mid \sigma^{-1}(e_1) < k \wedge \sigma^{-1}(e_2) < k\}$. -/
def dagInternalSet (σ : Fin (Fintype.card V) ≃ V) (k : ℕ) : Set D.arcSet :=
  {e : D.arcSet | (σ.symm e.1.1 : ℕ) < k ∧ (σ.symm e.1.2 : ℕ) < k}
/-- Processed outgoing arc set $\{e \in E \mid \sigma^{-1}(e_1) < k\}$. -/
def dagProcessedSet (σ : Fin (Fintype.card V) ≃ V) (k : ℕ) : Set D.arcSet :=
  {e : D.arcSet | (σ.symm e.1.1 : ℕ) < k}
variable {D} (σ : Fin (Fintype.card V) ≃ V)
private lemma arc_lt_of_topOrd {σ : Fin (Fintype.card V) ≃ V}
    (hσ : ∀ i j, D.Adj (σ i) (σ j) → i < j) (e : D.arcSet) :
    (σ.symm e.1.1 : ℕ) < (σ.symm e.1.2 : ℕ) :=
  Fin.lt_def.mp (hσ _ _ (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact e.2))
private lemma mem_inEdges_topOrd_iff {k : ℕ} (hk : k < Fintype.card V) (e : D.arcSet) :
    e ∈ inEdges D (σ ⟨k, hk⟩) ↔ (σ.symm e.1.2 : ℕ) = k := by
  rw [mem_inEdges_iff, ← σ.symm_apply_eq, Fin.ext_iff]
private lemma mem_outEdges_topOrd_iff {k : ℕ} (hk : k < Fintype.card V) (e : D.arcSet) :
    e ∈ outEdges D (σ ⟨k, hk⟩) ↔ (σ.symm e.1.1 : ℕ) = k := by
  rw [mem_outEdges_iff, ← σ.symm_apply_eq, Fin.ext_iff]
theorem dagCutSet_zero : dagCutSet D σ 0 = ∅ := by ext e; simp [dagCutSet]
theorem dagCutSet_card : dagCutSet D σ (Fintype.card V) = ∅ := by
  ext e; simp only [dagCutSet, Set.mem_empty_iff_false, iff_false]
  change ¬ (_ ∧ _); have := (σ.symm e.1.2).isLt; omega
private lemma dagInternalSet_zero : dagInternalSet D σ 0 = ∅ := by ext e; simp [dagInternalSet]
private lemma dagInternalSet_card : dagInternalSet D σ (Fintype.card V) = Set.univ := by
  ext e; simp only [Set.mem_univ, iff_true]; exact ⟨(σ.symm e.1.1).isLt, (σ.symm e.1.2).isLt⟩
private lemma dagProcessedSet_card : dagProcessedSet D σ (Fintype.card V) = Set.univ := by
  ext e; simp [dagProcessedSet]
theorem dagCutSet_eq_inEdges_union {σ : Fin (Fintype.card V) ≃ V}
    (hσ : ∀ i j, D.Adj (σ i) (σ j) → i < j) {k : ℕ} (hk : k < Fintype.card V) :
    inEdges D (σ ⟨k, hk⟩) ∪ dagBypassSet D σ k = dagCutSet D σ k := by
  ext e; simp only [Set.mem_union, mem_inEdges_topOrd_iff]; change _ ∨ (_ ∧ _) ↔ _ ∧ _
  have := arc_lt_of_topOrd hσ e; omega
theorem disjoint_inEdges_dagBypassSet {k : ℕ} (hk : k < Fintype.card V) :
    Disjoint (inEdges D (σ ⟨k, hk⟩)) (dagBypassSet D σ k) := by
  rw [Set.disjoint_left]; intro e h1 h2; rw [mem_inEdges_topOrd_iff] at h1; have := h2.2; omega
theorem dagCutSet_succ_eq_outEdges_union {σ : Fin (Fintype.card V) ≃ V}
    (hσ : ∀ i j, D.Adj (σ i) (σ j) → i < j) {k : ℕ} (hk : k < Fintype.card V) :
    outEdges D (σ ⟨k, hk⟩) ∪ dagBypassSet D σ k = dagCutSet D σ (k + 1) := by
  ext e; simp only [Set.mem_union, mem_outEdges_topOrd_iff]; change _ ∨ (_ ∧ _) ↔ _ ∧ _
  have := arc_lt_of_topOrd hσ e; omega
theorem disjoint_outEdges_dagBypassSet {k : ℕ} (hk : k < Fintype.card V) :
    Disjoint (outEdges D (σ ⟨k, hk⟩)) (dagBypassSet D σ k) := by
  rw [Set.disjoint_left]; intro e h1 h2; rw [mem_outEdges_topOrd_iff] at h1; have := h2.1; omega
private lemma dagInternalSet_succ_eq_union {σ : Fin (Fintype.card V) ≃ V}
    (hσ : ∀ i j, D.Adj (σ i) (σ j) → i < j) {k : ℕ} (hk : k < Fintype.card V) :
    dagInternalSet D σ k ∪ inEdges D (σ ⟨k, hk⟩) = dagInternalSet D σ (k + 1) := by
  ext e; simp only [Set.mem_union, mem_inEdges_topOrd_iff]; change (_ ∧ _) ∨ _ ↔ _ ∧ _
  have := arc_lt_of_topOrd hσ e; omega
private lemma disjoint_dagInternalSet_inEdges {k : ℕ} (hk : k < Fintype.card V) :
    Disjoint (dagInternalSet D σ k) (inEdges D (σ ⟨k, hk⟩)) := by
  rw [Set.disjoint_left]; intro e h1 h2; rw [mem_inEdges_topOrd_iff] at h2; have := h1.2; omega
private lemma dagInternalSet_union_dagCutSet (k : ℕ) :
    dagInternalSet D σ k ∪ dagCutSet D σ k = dagProcessedSet D σ k := by
  ext e; simp only [Set.mem_union]
  change ((σ.symm e.1.1 : ℕ) < k ∧ (σ.symm e.1.2 : ℕ) < k) ∨
    ((σ.symm e.1.1 : ℕ) < k ∧ k ≤ (σ.symm e.1.2 : ℕ)) ↔ (σ.symm e.1.1 : ℕ) < k; omega
private lemma disjoint_dagInternalSet_dagCutSet (k : ℕ) :
    Disjoint (dagInternalSet D σ k) (dagCutSet D σ k) := by
  rw [Set.disjoint_left]; intro e h1 h2; have := h1.2; have := h2.2; omega
private lemma dagProcessedSet_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    dagProcessedSet D σ k₁ ⊆ dagProcessedSet D σ k₂ := fun _ he ↦ Nat.lt_of_lt_of_le he h
private lemma inEdges_subset_dagProcessedSet {σ : Fin (Fintype.card V) ≃ V}
    (hσ : ∀ i j, D.Adj (σ i) (σ j) → i < j) {k : ℕ} {i : Fin (Fintype.card V)}
    (hi : (i : ℕ) < k) : inEdges D (σ i) ⊆ dagProcessedSet D σ k := fun e he ↦ by
  have h1 : (σ.symm e.1.2 : ℕ) = (i : ℕ) :=
    congrArg Fin.val (by rwa [mem_inEdges_iff, ← σ.symm_apply_eq] at he)
  have := arc_lt_of_topOrd hσ e; change (σ.symm e.1.1 : ℕ) < k; omega
private lemma outEdges_subset_dagProcessedSet {k : ℕ} {i : Fin (Fintype.card V)}
    (hi : (i : ℕ) < k) : outEdges D (σ i) ⊆ dagProcessedSet D σ k := fun e he ↦ by
  have h1 : (σ.symm e.1.1 : ℕ) = (i : ℕ) :=
    congrArg Fin.val (by rwa [mem_outEdges_iff, ← σ.symm_apply_eq] at he)
  change (σ.symm e.1.1 : ℕ) < k; omega
end DagSets
section DagCompose
variable {V : Type*} [Fintype V] {D : Digraph V} {EdgeBasis : D.arcSet → Type*}
private noncomputable def dagMerge (σ : Fin (Fintype.card V) ≃ V) (k : ℕ)
    (a : EdgeConfig EdgeBasis (dagInternalSet D σ k))
    (c : EdgeConfig EdgeBasis (dagCutSet D σ k)) : EdgeConfig EdgeBasis (dagProcessedSet D σ k) :=
  (edgeConfigSplitEquiv EdgeBasis (dagInternalSet_union_dagCutSet σ k)
    (disjoint_dagInternalSet_dagCutSet σ k)).symm (a, c)
variable [∀ e, Fintype (EdgeBasis e)]
section Ordered
variable (σ : Fin (Fintype.card V) ≃ V) (hσ : ∀ i j, D.Adj (σ i) (σ j) → i < j)
  (T : ∀ v : V, EdgeOp EdgeBasis (inEdges D v) →CP EdgeOp EdgeBasis (outEdges D v))
/-- Single vertex step CP map advancing cut-set `k` to `k + 1` along `σ`. -/
noncomputable def dagStepCP (k : ℕ) (hk : k < Fintype.card V) :
    EdgeOp EdgeBasis (dagCutSet D σ k) →CP EdgeOp EdgeBasis (dagCutSet D σ (k + 1)) :=
  reindexCP (edgeConfigSplitEquiv EdgeBasis (dagCutSet_eq_inEdges_union hσ hk)
      (disjoint_inEdges_dagBypassSet σ hk)).symm
    (edgeConfigSplitEquiv EdgeBasis (dagCutSet_succ_eq_outEdges_union hσ hk)
      (disjoint_outEdges_dagBypassSet σ hk)).symm
    ((T (σ ⟨k, hk⟩)).kronecker (CompletelyPositiveMap.id (EdgeOp EdgeBasis (dagBypassSet D σ k))))
/-- Prefix composition of the first `k` vertices along `σ`. -/
noncomputable def dagPrefixCP :
    ∀ (k : ℕ), k ≤ Fintype.card V → EdgeOp EdgeBasis ∅ →CP EdgeOp EdgeBasis (dagCutSet D σ k)
  | 0, _ => reindexOpCP (edgeConfigEqEquiv EdgeBasis (dagCutSet_zero σ).symm)
  | k + 1, hk =>
    (dagStepCP σ hσ T k (Nat.lt_of_succ_le hk)).comp (dagPrefixCP k (Nat.le_of_succ_le hk))
/-- Sequential-parallel composition of vertex CP maps `T` along topological ordering `σ`. -/
noncomputable def dagComposeOrd : EdgeOp EdgeBasis ∅ →CP EdgeOp EdgeBasis ∅ :=
  (reindexOpCP (edgeConfigEqEquiv EdgeBasis (dagCutSet_card σ))).comp
    (dagPrefixCP σ hσ T (Fintype.card V) le_rfl)
private noncomputable def dagFactorAt (k : ℕ) (b b' : EdgeConfig EdgeBasis (dagProcessedSet D σ k))
    (i : Fin (Fintype.card V)) : ℂ :=
  if hi : (i : ℕ) < k then
    T (σ i) (CStarMatrix.stdBasis (b.restrict (inEdges_subset_dagProcessedSet hσ hi))
        (b'.restrict (inEdges_subset_dagProcessedSet hσ hi)))
      (b.restrict (outEdges_subset_dagProcessedSet σ hi))
      (b'.restrict (outEdges_subset_dagProcessedSet σ hi))
  else 1
private lemma dagPrefixCP_one_apply :
    ∀ (k : ℕ) (hk : k ≤ Fintype.card V) (c c' : EdgeConfig EdgeBasis (dagCutSet D σ k)),
      dagPrefixCP σ hσ T k hk 1 c c' =
        ∑ a : EdgeConfig EdgeBasis (dagInternalSet D σ k),
          ∑ a' : EdgeConfig EdgeBasis (dagInternalSet D σ k),
            ∏ i : Fin (Fintype.card V),
              dagFactorAt σ hσ T k (dagMerge σ k a c) (dagMerge σ k a' c') i
  | 0, _, c, c' => by
    have hcu := (edgeConfigEqEquiv EdgeBasis (dagCutSet_zero σ)).unique
    have hiu := (edgeConfigEqEquiv EdgeBasis (dagInternalSet_zero σ)).unique
    rw [(hcu.uniq c).trans (hcu.uniq c').symm]; simp [dagPrefixCP, dagFactorAt]
  | k + 1, hk1, c, c' => by
    have hk : k < Fintype.card V := Nat.lt_of_succ_le hk1
    let eIn := edgeConfigSplitEquiv EdgeBasis (dagCutSet_eq_inEdges_union hσ hk)
      (disjoint_inEdges_dagBypassSet σ hk)
    let eOut := edgeConfigSplitEquiv EdgeBasis (dagCutSet_succ_eq_outEdges_union hσ hk)
      (disjoint_outEdges_dagBypassSet σ hk)
    let eInt := edgeConfigSplitEquiv EdgeBasis (dagInternalSet_succ_eq_union hσ hk)
      (disjoint_dagInternalSet_inEdges σ hk)
    obtain ⟨xOut, w, rfl⟩ : ∃ xOut w, c = eOut.symm (xOut, w) :=
      ⟨(eOut c).1, (eOut c).2, (eOut.symm_apply_apply c).symm⟩
    obtain ⟨xOut', w', rfl⟩ : ∃ xOut' w', c' = eOut.symm (xOut', w') :=
      ⟨(eOut c').1, (eOut c').2, (eOut.symm_apply_apply c').symm⟩
    change dagStepCP σ hσ T k hk (dagPrefixCP σ hσ T k (Nat.le_of_succ_le hk1) 1)
      (eOut.symm (xOut, w)) (eOut.symm (xOut', w')) = _
    simp only [dagStepCP, reindexCP_apply, reindexOp_apply, Equiv.symm_symm]
    change (T (σ ⟨k, hk⟩)).kronecker (CompletelyPositiveMap.id _)
      (reindexOp eIn (dagPrefixCP σ hσ T k (Nat.le_of_succ_le hk1) 1))
      (eOut (eOut.symm (xOut, w))) (eOut (eOut.symm (xOut', w'))) = _
    rw [eOut.apply_symm_apply, eOut.apply_symm_apply, kronecker_id_apply]
    simp only [reindexOp_apply, dagPrefixCP_one_apply k (Nat.le_of_succ_le hk1)]
    let m1 (a : EdgeConfig EdgeBasis (dagInternalSet D σ k))
        (xI : EdgeConfig EdgeBasis (inEdges D (σ ⟨k, hk⟩)))
        (xO : EdgeConfig EdgeBasis (outEdges D (σ ⟨k, hk⟩)))
        (ww : EdgeConfig EdgeBasis (dagBypassSet D σ k)) :=
      dagMerge σ (k + 1) (eInt.symm (a, xI)) (eOut.symm (xO, ww))
    have hR (a xI xO ww) :
        (m1 a xI xO ww).restrict (dagProcessedSet_mono σ (Nat.le_succ k)) =
          dagMerge σ k a (eIn.symm (xI, ww)) ∧
        (m1 a xI xO ww).restrict (inEdges_subset_dagProcessedSet hσ (i := ⟨k, hk⟩)
          (Nat.lt_succ_self k)) = xI ∧
        (m1 a xI xO ww).restrict (outEdges_subset_dagProcessedSet σ (i := ⟨k, hk⟩)
          (Nat.lt_succ_self k)) = xO := by
      refine ⟨?_, ?_, ?_⟩
      · ext ⟨e, he⟩; have hlt : (σ.symm e.1.1 : ℕ) < k := he; rw [EdgeConfig.restrict_coord]
        rcases lt_trichotomy (σ.symm e.1.2 : ℕ) k with h1 | h1 | h1
        · have h0 : e ∈ dagInternalSet D σ k := ⟨hlt, h1⟩
          dsimp only [m1]
          rw [dagMerge, edgeConfigSplitEquiv_symm_coord_left _ _ _ _ _ (⟨by omega, by omega⟩ :
              e ∈ dagInternalSet D σ (k + 1)), edgeConfigSplitEquiv_symm_coord_left _ _ _ _ _ h0,
            dagMerge, edgeConfigSplitEquiv_symm_coord_left _ _ _ _ _ h0]
        · have hI : e ∈ inEdges D (σ ⟨k, hk⟩) := (mem_inEdges_topOrd_iff σ hk e).mpr h1
          dsimp only [m1]
          rw [dagMerge, edgeConfigSplitEquiv_symm_coord_left _ _ _ _ _ (⟨by omega, by omega⟩ :
              e ∈ dagInternalSet D σ (k + 1)), edgeConfigSplitEquiv_symm_coord_right _ _ _ _ _ hI,
            dagMerge, edgeConfigSplitEquiv_symm_coord_right _ _ _ _ _ (⟨hlt, by omega⟩ :
              e ∈ dagCutSet D σ k), edgeConfigSplitEquiv_symm_coord_left _ _ _ _ _ hI]
        · have hB : e ∈ dagBypassSet D σ k := ⟨hlt, h1⟩
          dsimp only [m1]
          rw [dagMerge, edgeConfigSplitEquiv_symm_coord_right _ _ _ _ _ (⟨by omega, by omega⟩ :
              e ∈ dagCutSet D σ (k + 1)), edgeConfigSplitEquiv_symm_coord_right _ _ _ _ _ hB,
            dagMerge, edgeConfigSplitEquiv_symm_coord_right _ _ _ _ _ (⟨hlt, by omega⟩ :
              e ∈ dagCutSet D σ k), edgeConfigSplitEquiv_symm_coord_right _ _ _ _ _ hB]
      · ext ⟨e, he⟩; have := (mem_inEdges_topOrd_iff σ hk e).mp he; have := arc_lt_of_topOrd hσ e
        dsimp only [m1]; rw [EdgeConfig.restrict_coord, dagMerge,
          edgeConfigSplitEquiv_symm_coord_left _ _ _ _ _ (⟨by omega, by omega⟩ :
            e ∈ dagInternalSet D σ (k + 1)), edgeConfigSplitEquiv_symm_coord_right _ _ _ _ _ he]
      · ext ⟨e, he⟩; have := (mem_outEdges_topOrd_iff σ hk e).mp he; have := arc_lt_of_topOrd hσ e
        dsimp only [m1]; rw [EdgeConfig.restrict_coord, dagMerge,
          edgeConfigSplitEquiv_symm_coord_right _ _ _ _ _ (⟨by omega, by omega⟩ :
            e ∈ dagCutSet D σ (k + 1)), edgeConfigSplitEquiv_symm_coord_left _ _ _ _ _ he]
    have hprod (a a' xIn xIn') :
        (∏ i : Fin (Fintype.card V), dagFactorAt σ hσ T k
            (dagMerge σ k a (eIn.symm (xIn, w))) (dagMerge σ k a' (eIn.symm (xIn', w'))) i) *
          T (σ ⟨k, hk⟩) (CStarMatrix.stdBasis xIn xIn') xOut xOut' =
        ∏ i : Fin (Fintype.card V),
          dagFactorAt σ hσ T (k + 1) (m1 a xIn xOut w) (m1 a' xIn' xOut' w') i := by
      obtain ⟨hb0, hIn1, hOut1⟩ := hR a xIn xOut w
      obtain ⟨hb0', hIn1', hOut1'⟩ := hR a' xIn' xOut' w'
      have hfk : dagFactorAt σ hσ T (k + 1) (m1 a xIn xOut w) (m1 a' xIn' xOut' w') ⟨k, hk⟩ =
          T (σ ⟨k, hk⟩) (CStarMatrix.stdBasis xIn xIn') xOut xOut' := by
        simp only [dagFactorAt, Nat.lt_succ_self, ↓reduceDIte]; rw [hIn1, hIn1', hOut1, hOut1']
      have hne (i : Fin (Fintype.card V)) (hi : i ≠ ⟨k, hk⟩) :
          dagFactorAt σ hσ T k (dagMerge σ k a (eIn.symm (xIn, w)))
            (dagMerge σ k a' (eIn.symm (xIn', w'))) i =
          dagFactorAt σ hσ T (k + 1) (m1 a xIn xOut w) (m1 a' xIn' xOut' w') i := by
        have hival : (i : ℕ) ≠ k := fun h ↦ hi (Fin.ext h)
        dsimp only [dagFactorAt]; split_ifs with h₁ h₂ h₂
        · rw [← hb0, ← hb0', EdgeConfig.restrict_restrict, EdgeConfig.restrict_restrict,
            EdgeConfig.restrict_restrict, EdgeConfig.restrict_restrict]
        · exact absurd (Nat.lt_succ_of_lt h₁) h₂
        · exact absurd (by omega) h₁
        · rfl
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨k, hk⟩ : Fin (Fintype.card V))),
        show dagFactorAt σ hσ T k _ _ ⟨k, hk⟩ = 1 by simp [dagFactorAt], one_mul, mul_comm,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨k, hk⟩ : Fin (Fintype.card V))),
        hfk]
      exact congrArg _ (Finset.prod_congr rfl fun i hi ↦ hne i (Finset.ne_of_mem_erase hi))
    symm; rw [sum_equiv_two eInt, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun xIn _ ↦ ?_
    rw [show (∑ a, ∑ a', ∑ xIn', _) = ∑ a, ∑ xIn', ∑ a', _ from
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun xIn' _ ↦ ?_; simp_rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun a' _ ↦ (hprod a a' xIn xIn').symm
/-- **Fundamental DAG Contraction Formula** for `dagComposeOrd`. -/
theorem trace_dagComposeOrd_one_eq :
    CStarMatrix.trace (dagComposeOrd σ hσ T 1) =
      ∑ b : EdgeConfig EdgeBasis Set.univ, ∑ b' : EdgeConfig EdgeBasis Set.univ,
        ∏ v : V, T v
          (CStarMatrix.stdBasis (b.restrict (Set.subset_univ _)) (b'.restrict (Set.subset_univ _)))
          (b.restrict (Set.subset_univ _)) (b'.restrict (Set.subset_univ _)) := by
  let c₀ := (edgeConfigEqEquiv EdgeBasis (dagCutSet_card σ)).symm default
  have htr : CStarMatrix.trace (dagComposeOrd σ hσ T 1) =
      dagPrefixCP σ hσ T (Fintype.card V) le_rfl 1 c₀ c₀ := by
    rw [dagComposeOrd, CompletelyPositiveMap.comp_apply, reindexOpCP_apply, trace_reindexOp,
      CStarMatrix.trace_def, Matrix.trace]
    have hcu := (edgeConfigEqEquiv EdgeBasis (dagCutSet_card σ)).unique
    exact Fintype.sum_eq_single c₀ fun x hx ↦
      False.elim (hx ((hcu.uniq x).trans (hcu.uniq c₀).symm))
  rw [htr, dagPrefixCP_one_apply σ hσ T (Fintype.card V) le_rfl]
  let eInt := edgeConfigEqEquiv EdgeBasis (dagInternalSet_card σ)
  have hmerge (u : EdgeConfig EdgeBasis (dagInternalSet D σ (Fintype.card V))) :
      (dagMerge σ (Fintype.card V) u c₀).restrict (dagProcessedSet_card σ).symm.subset =
        eInt u := by
    ext ⟨e, _⟩; rw [EdgeConfig.restrict_coord, dagMerge, edgeConfigSplitEquiv_symm_coord_left _ _ _
      _ _ ((dagInternalSet_card σ).symm ▸ Set.mem_univ e)]; rfl
  refine Fintype.sum_equiv eInt _ _ fun a ↦ Fintype.sum_equiv eInt _ _ fun a' ↦
    Fintype.prod_equiv σ _ _ fun i ↦ ?_
  simp only [dagFactorAt, i.isLt, ↓reduceDIte]
  have hr {E' : Set D.arcSet} (hsub : E' ⊆ dagProcessedSet D σ (Fintype.card V)) (u) :
      (dagMerge σ (Fintype.card V) u c₀).restrict hsub = (eInt u).restrict (Set.subset_univ _) := by
    rw [← hmerge u, EdgeConfig.restrict_restrict]
  rw [hr _ a, hr _ a', hr _ a, hr _ a']
private lemma isTracePreserving_dagPrefixCP (hT : ∀ v, IsTracePreserving (T v).toLinearMap) :
    ∀ (k : ℕ) (hk : k ≤ Fintype.card V), IsTracePreserving (dagPrefixCP σ hσ T k hk).toLinearMap
  | 0, _ => isTracePreserving_reindexOpCP _
  | k + 1, hk =>
    (isTracePreserving_reindexCP _ _
      (QuantumChannel.kronecker ⟨T _, hT _⟩ (QuantumChannel.id _)).isTracePreserving).comp
      (isTracePreserving_dagPrefixCP hT k (Nat.le_of_succ_le hk))
theorem isTracePreserving_dagComposeOrd (hT : ∀ v, IsTracePreserving (T v).toLinearMap) :
    IsTracePreserving (dagComposeOrd σ hσ T).toLinearMap :=
  (isTracePreserving_reindexOpCP _).comp
    (isTracePreserving_dagPrefixCP σ hσ T hT (Fintype.card V) le_rfl)
end Ordered
theorem dagComposeOrd_eq (σ₁ σ₂ : Fin (Fintype.card V) ≃ V)
    (hσ₁ : ∀ i j, D.Adj (σ₁ i) (σ₁ j) → i < j) (hσ₂ : ∀ i j, D.Adj (σ₂ i) (σ₂ j) → i < j)
    (T : ∀ v : V, EdgeOp EdgeBasis (inEdges D v) →CP EdgeOp EdgeBasis (outEdges D v)) :
    dagComposeOrd σ₁ hσ₁ T = dagComposeOrd σ₂ hσ₂ T := by
  have h1 : dagComposeOrd σ₁ hσ₁ T 1 = dagComposeOrd σ₂ hσ₂ T 1 := by
    rw [unique_cstarMatrix_eq_trace_smul_one (dagComposeOrd σ₁ hσ₁ T 1),
      unique_cstarMatrix_eq_trace_smul_one (dagComposeOrd σ₂ hσ₂ T 1),
      trace_dagComposeOrd_one_eq σ₁ hσ₁ T, trace_dagComposeOrd_one_eq σ₂ hσ₂ T]
  refine CompletelyPositiveMap.ext fun M ↦ ?_
  rw [unique_cstarMatrix_eq_trace_smul_one M, map_smul, map_smul, h1]
section Unordered
variable (hD : D.IsAcyclic)
  (T : ∀ v : V, EdgeOp EdgeBasis (inEdges D v) →CP EdgeOp EdgeBasis (outEdges D v))
/-- Canonical topological-order-independent DAG composition `dagCompose hD T`. -/
noncomputable def dagCompose : EdgeOp EdgeBasis ∅ →CP EdgeOp EdgeBasis ∅ :=
  let h := Digraph.isAcyclic_iff_exists_equiv_fin.mp hD
  dagComposeOrd h.choose.symm (fun _ _ hadj ↦ by simpa using h.choose_spec hadj) T
theorem dagCompose_eq_dagComposeOrd (σ : Fin (Fintype.card V) ≃ V)
    (hσ : ∀ i j, D.Adj (σ i) (σ j) → i < j) : dagCompose hD T = dagComposeOrd σ hσ T :=
  dagComposeOrd_eq _ σ _ hσ T
/-- **Canonical Contraction Formula** for `dagCompose hD T`. -/
theorem trace_dagCompose_one_eq :
    CStarMatrix.trace (dagCompose hD T 1) =
      ∑ b : EdgeConfig EdgeBasis Set.univ, ∑ b' : EdgeConfig EdgeBasis Set.univ,
        ∏ v : V, T v
          (CStarMatrix.stdBasis (b.restrict (Set.subset_univ _)) (b'.restrict (Set.subset_univ _)))
          (b.restrict (Set.subset_univ _)) (b'.restrict (Set.subset_univ _)) := by
  have h := Digraph.isAcyclic_iff_exists_equiv_fin.mp hD
  rw [dagCompose_eq_dagComposeOrd hD T h.choose.symm (fun _ _ ha ↦ by simpa using h.choose_spec ha)]
  exact trace_dagComposeOrd_one_eq _ _ T
theorem trace_dagCompose_one_nonneg : 0 ≤ CStarMatrix.trace (dagCompose hD T 1) := by
  simpa using CStarMatrix.trace_mul_nonneg cstarMatrix_one_nonneg
    (_root_.map_nonneg (dagCompose hD T) cstarMatrix_one_nonneg)
theorem isTracePreserving_dagCompose (hT : ∀ v, IsTracePreserving (T v).toLinearMap) :
    IsTracePreserving (dagCompose hD T).toLinearMap := by
  have h := Digraph.isAcyclic_iff_exists_equiv_fin.mp hD
  rw [dagCompose_eq_dagComposeOrd hD T h.choose.symm (fun _ _ ha ↦ by simpa using h.choose_spec ha)]
  exact isTracePreserving_dagComposeOrd _ _ T hT
theorem trace_dagCompose_one_eq_one (hT : ∀ v, IsTracePreserving (T v).toLinearMap) :
    CStarMatrix.trace (dagCompose hD T 1) = 1 := by
  have h1 := isTracePreserving_dagCompose hD T hT 1
  change CStarMatrix.trace (dagCompose hD T 1) = CStarMatrix.trace (1 : EdgeOp EdgeBasis ∅) at h1
  rw [h1, CStarMatrix.trace_one, Fintype.card_unique, Nat.cast_one]
theorem trace_dagCompose_smul_one (c : ℂ) :
    CStarMatrix.trace (dagCompose hD T (c • 1)) = c * CStarMatrix.trace (dagCompose hD T 1) := by
  rw [map_smul, CStarMatrix.trace_smul, smul_eq_mul]
end Unordered
end DagCompose
end AcyclicComposition
namespace CausalModel
variable {V : Type*} [Fintype V] {CG : CausalGraph V}
  (CM : CausalModel CG) (hG : CG.graph.IsAcyclic)
/-- Complex-valued acyclic probability $\mathrm{Tr}[\bigcomp_{v \in V} \mathcal{T}_{x_v}^v(1)]$. -/
noncomputable def acyclicProbC (x : CM.JointOutcome) : ℂ :=
  CStarMatrix.trace (dagCompose hG (CM.vertexCPMap x) 1)
/-- Real-valued acyclic probability $\mathrm{Pr}_{\mathrm{acyc}}(x)_G$. -/
noncomputable def acyclicProb (x : CM.JointOutcome) : ℝ := (CM.acyclicProbC hG x).re
lemma acyclicProb_def (x : CM.JointOutcome) : CM.acyclicProb hG x = (CM.acyclicProbC hG x).re := rfl
theorem acyclicProbC_eq_ofReal_acyclicProb (x : CM.JointOutcome) :
    CM.acyclicProbC hG x = (CM.acyclicProb hG x : ℂ) :=
  complex_eq_ofReal_re_of_nonneg (trace_dagCompose_one_nonneg hG (CM.vertexCPMap x))
theorem acyclicProb_nonneg (x : CM.JointOutcome) : 0 ≤ CM.acyclicProb hG x :=
  (Complex.nonneg_iff.mp (trace_dagCompose_one_nonneg hG (CM.vertexCPMap x))).1
theorem acyclicProbC_eq_sum_prod (x : CM.JointOutcome) :
    CM.acyclicProbC hG x =
      ∑ b : EdgeConfig CM.EdgeBasis Set.univ, ∑ b' : EdgeConfig CM.EdgeBasis Set.univ,
        ∏ v : V, CM.vertexCPMap x v
          (CStarMatrix.stdBasis (b.restrict (Set.subset_univ _)) (b'.restrict (Set.subset_univ _)))
          (b.restrict (Set.subset_univ _)) (b'.restrict (Set.subset_univ _)) :=
  trace_dagCompose_one_eq hG (CM.vertexCPMap x)
theorem sum_acyclicProbC_eq_one [Fintype CG.observed] [DecidableEq CG.observed] :
    ∑ x : CM.JointOutcome, CM.acyclicProbC hG x = 1 := by
  classical
  have hsplit (f : V → ℂ) (fo : CG.observed → ℂ) (fu : CG.unobserved → ℂ)
      (hfo : ∀ v : CG.observed, f v.1 = fo v) (hfu : ∀ v : CG.unobserved, f v.1 = fu v) :
      ∏ v : V, f v = (∏ v : CG.observed, fo v) * (∏ v : CG.unobserved, fu v) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : V ↦ v ∈ CG.observed)]
    congr 1
    · rw [Finset.prod_subtype (Finset.univ.filter (· ∈ CG.observed))
        (p := (· ∈ CG.observed)) (fun _ ↦ by simp)]
      exact Finset.prod_congr rfl fun v _ ↦ hfo v
    · rw [Finset.prod_subtype (Finset.univ.filter (· ∉ CG.observed))
        (p := (· ∈ CG.unobserved)) (fun _ ↦ by simp [CG.mem_unobserved_iff])]
      exact Finset.prod_congr rfl fun v _ ↦ hfu v
  have hfactor (b b' : EdgeConfig CM.EdgeBasis Set.univ) :
      ∑ x : CM.JointOutcome, ∏ v : V, CM.vertexCPMap x v
          (CStarMatrix.stdBasis (b.restrict (Set.subset_univ _)) (b'.restrict (Set.subset_univ _)))
          (b.restrict (Set.subset_univ _)) (b'.restrict (Set.subset_univ _)) =
      ∏ v : V, (CM.totalVertexChannel v).toCP
        (CStarMatrix.stdBasis (b.restrict (Set.subset_univ _)) (b'.restrict (Set.subset_univ _)))
        (b.restrict (Set.subset_univ _)) (b'.restrict (Set.subset_univ _)) := by
    let F (v : CG.observed) (xv : CM.ObsOutcome v) := CM.obsCPMap v xv
      (CStarMatrix.stdBasis (b.restrict (Set.subset_univ _)) (b'.restrict (Set.subset_univ _)))
      (b.restrict (Set.subset_univ _)) (b'.restrict (Set.subset_univ _))
    let G (v : CG.unobserved) := (CM.unobsChannel v).toCP
      (CStarMatrix.stdBasis (b.restrict (Set.subset_univ _)) (b'.restrict (Set.subset_univ _)))
      (b.restrict (Set.subset_univ _)) (b'.restrict (Set.subset_univ _))
    rw [hsplit _ (fun v ↦ ∑ xv, F v xv) G
        (fun v ↦ by
          rw [CM.totalVertexChannel_of_mem_observed v.2]; change (CM.obsTotalChannel v _) _ _ = _
          rw [CM.obsTotalChannel_apply, CStarMatrix.sum_apply])
        (fun v ↦ by rw [CM.totalVertexChannel_of_mem_unobserved v.2]),
      show (∑ x : CM.JointOutcome, ∏ v : V, _) =
        ∑ x : CM.JointOutcome, (∏ v : CG.observed, F v (x v)) * (∏ v : CG.unobserved, G v) from
          Finset.sum_congr rfl fun x _ ↦ hsplit _ (fun v ↦ F v (x v)) G
            (fun v ↦ by rw [CM.vertexCPMap_of_mem_observed x v.2])
            (fun v ↦ by rw [CM.vertexCPMap_of_mem_unobserved x v.2]),
      ← Finset.sum_mul, Fintype.prod_sum F]
  simp_rw [acyclicProbC_eq_sum_prod]; rw [Finset.sum_comm,
    show (∑ b, ∑ x, ∑ b', _) = ∑ b, ∑ b', ∑ x, _ from
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
  simp_rw [hfactor]
  rw [← trace_dagCompose_one_eq hG (fun v ↦ (CM.totalVertexChannel v).toCP)]
  exact trace_dagCompose_one_eq_one hG _ fun v ↦ (CM.totalVertexChannel v).isTracePreserving
theorem sum_acyclicProb_eq_one [Fintype CG.observed] [DecidableEq CG.observed] :
    ∑ x : CM.JointOutcome, CM.acyclicProb hG x = 1 := by
  have h := CM.sum_acyclicProbC_eq_one hG
  simp_rw [CM.acyclicProbC_eq_ofReal_acyclicProb hG] at h
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using h)
/-- **Acyclic probability distribution theorem**. -/
theorem isProbDist_acyclicProb [Fintype CG.observed] [DecidableEq CG.observed] :
    ProbabilityTheory.IsProbDist (CM.acyclicProb hG) :=
  ProbabilityTheory.isProbDist_iff.mpr ⟨CM.acyclicProb_nonneg hG, CM.sum_acyclicProb_eq_one hG⟩
/-- **Input-state scalar remark** (`gencyclic.tex:424-427`). -/
theorem sum_trace_dagCompose_smul_one_eq_one_iff [Fintype CG.observed] [DecidableEq CG.observed]
    (c : ℂ) : (∑ x : CM.JointOutcome, CStarMatrix.trace (dagCompose hG (CM.vertexCPMap x) (c • 1)))
      = 1 ↔ c = 1 := by
  simp_rw [trace_dagCompose_smul_one, ← Finset.mul_sum]
  rw [show (∑ x : CM.JointOutcome, CStarMatrix.trace (dagCompose hG (CM.vertexCPMap x) 1)) = 1
    from CM.sum_acyclicProbC_eq_one hG, mul_one]
end CausalModel
end Papers.arxiv_2502_04168
