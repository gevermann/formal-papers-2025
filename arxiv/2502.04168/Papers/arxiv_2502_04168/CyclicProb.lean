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
public import Papers.arxiv_2502_04168.TeleGraph
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
/-!
# Self-Cycle Contraction, General Cyclic Probability Rule, and Markovianity

Formalizes Section 4.3 (`\label{sec:probability rule CM}`, Propositions 9 and 12, Corollaries 13
and 14, Definitions 10 and 11), Definition 17, and Appendix C of `arXiv:2502.04168v1` under
standard Lean axioms. Source discrepancies: none.
-/
@[expose] public section
namespace Papers.arxiv_2502_04168
open scoped BigOperators ComplexOrder CStarAlgebra Kronecker MatrixOrder
open QuantumInformation
open CStarMatrix (ofMatrix stdBasis trace ofMatrix_apply stdBasis_apply trace_mul_stdBasis
  trace_stdBasis matrix_eq_sum_stdBasis)
open Finset (sum_congr sum_eq_zero sum_comm mul_sum sum_mul prod_congr prod_pos mem_univ)
private lemma complex_eq_ofReal_re_of_nonneg {z : ℂ} (hz : 0 ≤ z) : z = (z.re : ℂ) :=
  Complex.ext rfl (Complex.nonneg_iff.mp hz).2.symm
private lemma selfCycle_eq_sum {I : Type*} [Fintype I] [DecidableEq I]
    (M : CStarMatrix I I ℂ →ₗ[ℂ] CStarMatrix I I ℂ) :
    selfCycle M = ∑ k : I, ∑ l : I, M (stdBasis k l) k l := rfl
private lemma spL {V : Type*} {D : Digraph V} {B : D.arcSet → Type*} {E E₁ E₂ : Set D.arcSet}
    {hu : E₁ ∪ E₂ = E} {hd : Disjoint E₁ E₂} {b₁ : EdgeConfig B E₁} {b₂ : EdgeConfig B E₂}
    {e : D.arcSet} {he : e ∈ E} (h : e ∈ E₁) :
    ((edgeConfigSplitEquiv B hu hd).symm (b₁, b₂)).coord ⟨e, he⟩ = b₁.coord ⟨e, h⟩ :=
  edgeConfigSplitEquiv_symm_coord_left hu hd b₁ b₂ ⟨e, he⟩ h
private lemma spR {V : Type*} {D : Digraph V} {B : D.arcSet → Type*} {E E₁ E₂ : Set D.arcSet}
    {hu : E₁ ∪ E₂ = E} {hd : Disjoint E₁ E₂} {b₁ : EdgeConfig B E₁} {b₂ : EdgeConfig B E₂}
    {e : D.arcSet} {he : e ∈ E} (h : e ∈ E₂) :
    ((edgeConfigSplitEquiv B hu hd).symm (b₁, b₂)).coord ⟨e, he⟩ = b₂.coord ⟨e, h⟩ :=
  edgeConfigSplitEquiv_symm_coord_right hu hd b₁ b₂ ⟨e, he⟩ h
private lemma kronecker_id_apply {I₁ K₁ B : Type*} [Fintype I₁] [Fintype K₁] [Fintype B]
    [DecidableEq I₁] (Φ : CStarMatrix I₁ I₁ ℂ →CP CStarMatrix K₁ K₁ ℂ)
    (M : CStarMatrix (I₁ × B) (I₁ × B) ℂ) (xOut xOut' : K₁) (w w' : B) :
    (Φ.kronecker (CompletelyPositiveMap.id (CStarMatrix B B ℂ))) M (xOut, w) (xOut', w') =
      ∑ xIn : I₁, ∑ xIn' : I₁, M (xIn, w) (xIn', w') * Φ (stdBasis xIn xIn') xOut xOut' := by
  classical
  rw [CompletelyPositiveMap.kronecker_def, CompletelyPositiveMap.kroneckerLinearMap_apply]
  refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ ?_
  rw [Fintype.sum_eq_single w (fun _ hi ↦ sum_eq_zero fun _ _ ↦ by
      simp [CompletelyPositiveMap.id_apply, stdBasis_apply, hi]),
    Fintype.sum_eq_single w' (fun _ hj ↦ by
      simp [CompletelyPositiveMap.id_apply, stdBasis_apply, hj])]; simp
private lemma sum_equiv_two {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : α → α → ℂ) :
    (∑ a, ∑ a', f a a') = ∑ b, ∑ b', f (e.symm b) (e.symm b') :=
  (Fintype.sum_equiv e _ (fun b ↦ ∑ a', f (e.symm b) a') fun _ ↦ by rw [e.symm_apply_apply]).trans
    (sum_congr rfl fun _ _ ↦ Fintype.sum_equiv e _ _ fun _ ↦ by rw [e.symm_apply_apply])
private lemma sum12_comm {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℂ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ b, ∑ c, ∑ a, f a b c :=
  sum_comm.trans (sum_congr rfl fun _ _ ↦ sum_comm)
private lemma sum2_comm {α₁ α₂ β₁ β₂ : Type*} [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    (f : α₁ → α₂ → β₁ → β₂ → ℂ) :
    (∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂, f a₁ a₂ b₁ b₂) = ∑ b₁, ∑ b₂, ∑ a₁, ∑ a₂, f a₁ a₂ b₁ b₂ :=
  (sum12_comm fun b₁ a₁ a₂ ↦ ∑ b₂, f a₁ a₂ b₁ b₂).symm.trans
    (sum_congr rfl fun b₁ _ ↦ (sum12_comm fun b₂ a₁ a₂ ↦ f a₁ a₂ b₁ b₂).symm)
section OpenComposition
section ComposeOpen
variable {V : Type*} [Fintype V] {D : Digraph V} {B : D.arcSet → Type*}
/-- Basis index type of the open-wire cut at step `k` along `σ`. -/
abbrev OwCut (B : D.arcSet → Type*) (S : Set D.arcSet) (σ : Fin (Fintype.card V) ≃ V) (k : ℕ) :=
  EdgeConfig B (owRem S σ k) × EdgeConfig B (owAct S σ k)
/-- Basis index type of the bypass wires across step `k` along `σ`. -/
abbrev OwByp (B : D.arcSet → Type*) (S : Set D.arcSet) (σ : Fin (Fintype.card V) ≃ V) (k : ℕ) :=
  EdgeConfig B (owRem S σ (k + 1)) × EdgeConfig B (owByp S σ k)
/-- Initial cut equivalence `OwCut B S σ 0 ≃ EdgeConfig B S`. -/
def owZeroEq (B : D.arcSet → Type*) (S : Set D.arcSet) (σ : Fin (Fintype.card V) ≃ V) :
    OwCut B S σ 0 ≃ EdgeConfig B S :=
  (Equiv.prodCongr (edgeConfigEqEquiv B (owRem_zero S σ))
    ((edgeConfigEqEquiv B (owAct_zero S σ)).trans
      (edgeConfigEmptyEquiv B))).trans (Equiv.prodPUnit _)
/-- Terminal cut equivalence `OwCut B S σ (card V) ≃ EdgeConfig B S`. -/
def owCardEq (B : D.arcSet → Type*) (S : Set D.arcSet) (σ : Fin (Fintype.card V) ≃ V) :
    OwCut B S σ (Fintype.card V) ≃ EdgeConfig B S :=
  (Equiv.prodCongr ((edgeConfigEqEquiv B (owRem_card S σ)).trans (edgeConfigEmptyEquiv B))
    (edgeConfigEqEquiv B (owAct_card S σ))).trans (Equiv.punitProd _)
/-- Input cut decomposition at step `k` along `σ`. -/
noncomputable def owInEq (B : D.arcSet → Type*) {S : Set D.arcSet} {σ : Fin (Fintype.card V) ≃ V}
    (hσ : ∀ i j, (retainedDigraph D S).Adj (σ i) (σ j) → i < j) {k : ℕ} (hk : k < Fintype.card V) :
    OwCut B S σ k ≃ EdgeConfig B (inEdges D (σ ⟨k, hk⟩)) × OwByp B S σ k :=
  ((Equiv.prodCongr (edgeConfigSplitEquiv B (owRem_eq_union S σ hk) (disjoint_inSplit_owRem S σ hk))
      (edgeConfigSplitEquiv B (owAct_eq_union hσ hk) (disjoint_inRet_owByp S σ hk))).trans
    (Equiv.prodProdProdComm _ _ _ _)).trans
    (Equiv.prodCongr (edgeConfigSplitEquiv B (inEdges_split_union S (σ ⟨k, hk⟩))
      (disjoint_inEdges_split S (σ ⟨k, hk⟩))).symm (Equiv.refl _))
/-- Output cut decomposition at step `k` along `σ`. -/
noncomputable def owOutEq (B : D.arcSet → Type*) {S : Set D.arcSet} {σ : Fin (Fintype.card V) ≃ V}
    (hσ : ∀ i j, (retainedDigraph D S).Adj (σ i) (σ j) → i < j) {k : ℕ} (hk : k < Fintype.card V) :
    OwCut B S σ (k + 1) ≃ EdgeConfig B (outEdges D (σ ⟨k, hk⟩)) × OwByp B S σ k :=
  (Equiv.prodCongr (Equiv.refl _)
    (edgeConfigSplitEquiv B (owAct_succ_eq_union hσ hk) (disjoint_outEdges_owByp S σ hk))).trans
    ((Equiv.prodAssoc _ _ _).symm.trans
      ((Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)))
section OrderedCP
variable [∀ e, Fintype (B e)] (S : Set D.arcSet) (σ : Fin (Fintype.card V) ≃ V)
  (hσ : ∀ i j, (retainedDigraph D S).Adj (σ i) (σ j) → i < j)
  (T : ∀ v : V, EdgeOp B (inEdges D v) →CP EdgeOp B (outEdges D v))
/-- Single open-wire step CP map advancing cut `k` to `k + 1` along `σ`. -/
noncomputable def owStepCP (k : ℕ) (hk : k < Fintype.card V) :
    CStarMatrix (OwCut B S σ k) (OwCut B S σ k) ℂ →CP
      CStarMatrix (OwCut B S σ (k + 1)) (OwCut B S σ (k + 1)) ℂ :=
  reindexCP (owInEq B hσ hk).symm (owOutEq B hσ hk).symm
    ((T (σ ⟨k, hk⟩)).kronecker (CompletelyPositiveMap.id _))
/-- Prefix open-wire composition of the first `k` vertices along `σ`. -/
noncomputable def owPrefCP : ∀ (k : ℕ), k ≤ Fintype.card V → EdgeOp B S →CP
      CStarMatrix (OwCut B S σ k) (OwCut B S σ k) ℂ
  | 0, _ => reindexOpCP (owZeroEq B S σ).symm
  | k + 1, hk =>
    (owStepCP S σ hσ T k (Nat.lt_of_succ_le hk)).comp (owPrefCP k (Nat.le_of_succ_le hk))
/-- Open-wire DAG sequential-parallel composition of `T` along topological ordering `σ`. -/
noncomputable def openDagComposeOrd : EdgeOp B S →CP EdgeOp B S :=
  (reindexOpCP (owCardEq B S σ)).comp (owPrefCP S σ hσ T (Fintype.card V) le_rfl)
private lemma owRem_sub (k : ℕ) : owRem S σ k ⊆ S := fun _ h ↦ h.1
private noncomputable def owInCfg (s : EdgeConfig B S) {k : ℕ} (a : EdgeConfig B (owInt S σ k))
    {i : Fin (Fintype.card V)} (hi : (i : ℕ) < k) : EdgeConfig B (inEdges D (σ i)) :=
  ⟨fun ⟨e, he⟩ ↦ @dite _ (e ∈ S) (Classical.propDecidable _) (fun hs ↦ s.coord ⟨e, hs⟩) fun hs ↦
    a.coord ⟨e, hs, by have := congrArg Fin.val (σ.symm_apply_eq.mpr he); omega⟩⟩
private noncomputable def owOutCfg {S : Set D.arcSet} {σ : Fin (Fintype.card V) ≃ V} {k : ℕ}
    (a : EdgeConfig B (owInt S σ k)) (c : EdgeConfig B (owAct S σ k)) {i : Fin (Fintype.card V)}
    (hi : (i : ℕ) < k) : EdgeConfig B (outEdges D (σ i)) :=
  ⟨fun ⟨e, he⟩ ↦ @dite _ (e ∉ S ∧ (σ.symm e.1.2 : ℕ) < k) (Classical.propDecidable _)
    (fun h2 ↦ a.coord ⟨e, h2⟩) fun h2 ↦ c.coord ⟨e, by
      have := congrArg Fin.val (σ.symm_apply_eq.mpr he); refine ⟨by omega, ?_⟩
      by_cases hs : e ∈ S; exacts [.inl hs, .inr (Nat.not_lt.mp fun hlt ↦ h2 ⟨hs, hlt⟩)]⟩⟩
private noncomputable def owFac {S : Set D.arcSet} {σ : Fin (Fintype.card V) ≃ V}
    (T : ∀ v : V, EdgeOp B (inEdges D v) →CP EdgeOp B (outEdges D v))
    (sIn sIn' : EdgeConfig B S) (k : ℕ) (a a' : EdgeConfig B (owInt S σ k))
    (c c' : EdgeConfig B (owAct S σ k)) (i : Fin (Fintype.card V)) : ℂ :=
  if hi : (i : ℕ) < k then
    T (σ i) (stdBasis (owInCfg S σ sIn a hi) (owInCfg S σ sIn' a' hi))
      (owOutCfg a c hi) (owOutCfg a' c' hi)
  else 1
private lemma owPrefCP_stdBasis (sIn sIn' : EdgeConfig B S) :
    ∀ (k : ℕ) (hk : k ≤ Fintype.card V) (p p' : OwCut B S σ k),
      owPrefCP S σ hσ T k hk (stdBasis sIn sIn') p p' =
        @ite _ (p.1 = sIn.restrict (owRem_sub S σ k) ∧ p'.1 = sIn'.restrict (owRem_sub S σ k))
          (Classical.propDecidable _)
          (∑ a : EdgeConfig B (owInt S σ k), ∑ a' : EdgeConfig B (owInt S σ k),
            ∏ i : Fin (Fintype.card V), owFac T sIn sIn' k a a' p.2 p'.2 i) 0
  | 0, _, (r, c), (r', c') => by
    have h0 : owInt S σ 0 = ∅ := by ext e; simp
    have hiu : Unique (EdgeConfig B (owInt S σ 0)) := (edgeConfigEqEquiv B h0).unique
    change reindexOp (owZeroEq B S σ).symm (stdBasis sIn sIn') (r, c) (r', c') = _
    rw [reindexOp_apply, Equiv.symm_symm, stdBasis_apply]
    have hEq (s0 : EdgeConfig B S) (r0 : EdgeConfig B (owRem S σ 0))
        (c0 : EdgeConfig B (owAct S σ 0)) :
        (s0 = owZeroEq B S σ (r0, c0)) ↔ r0 = s0.restrict (owRem_sub S σ 0) :=
      ⟨fun h ↦ by subst h; rfl, fun h ↦ by
        ext ⟨e, he⟩; exact congrArg (·.coord ⟨e, he, Nat.zero_le _⟩) h.symm⟩
    by_cases hr : r = sIn.restrict (owRem_sub S σ 0) ∧ r' = sIn'.restrict (owRem_sub S σ 0)
    · rw [ite_eq_left ⟨(hEq _ _ _).mpr hr.1, (hEq _ _ _).mpr hr.2⟩, ite_eq_left hr]; simp [owFac]
    · rw [ite_eq_right (fun h ↦ hr ⟨(hEq _ _ _).mp h.1, (hEq _ _ _).mp h.2⟩), ite_eq_right hr]
  | k + 1, hk1, p, p' => by
    classical
    have hk : k < Fintype.card V := Nat.lt_of_succ_le hk1
    let eSOut := owOutEq B hσ hk; let eSIn := owInEq B hσ hk
    let eInSp := edgeConfigSplitEquiv B (inEdges_split_union S (σ ⟨k, hk⟩))
      (disjoint_inEdges_split S (σ ⟨k, hk⟩))
    let eRem := edgeConfigSplitEquiv B (owRem_eq_union S σ hk) (disjoint_inSplit_owRem S σ hk)
    let eAct := edgeConfigSplitEquiv B (owAct_eq_union hσ hk) (disjoint_inRet_owByp S σ hk)
    let eActS := edgeConfigSplitEquiv B (owAct_succ_eq_union hσ hk)
      (disjoint_outEdges_owByp S σ hk)
    have hIntUn : owInt S σ k ∪ (inEdges D (σ ⟨k, hk⟩) ∩ Sᶜ) = owInt S σ (k + 1) := by
      ext e; by_cases hs : e ∈ S <;> simp [mem_in_top_iff σ hk, hs]; omega
    have hIntDj : Disjoint (owInt S σ k) (inEdges D (σ ⟨k, hk⟩) ∩ Sᶜ) :=
      Set.disjoint_left.mpr fun e ⟨_, h1⟩ ⟨h2, _⟩ ↦ by rw [mem_in_top_iff σ hk] at h2; omega
    let eInt := edgeConfigSplitEquiv B hIntUn hIntDj
    obtain ⟨rN, xOut, w, rfl⟩ : ∃ rN xOut w, p = (rN, eActS.symm (xOut, w)) :=
      ⟨p.1, (eActS p.2).1, (eActS p.2).2, Prod.ext rfl (eActS.symm_apply_apply p.2).symm⟩
    obtain ⟨rN', xOut', w', rfl⟩ : ∃ rN' xOut' w', p' = (rN', eActS.symm (xOut', w')) :=
      ⟨p'.1, (eActS p'.2).1, (eActS p'.2).2, Prod.ext rfl (eActS.symm_apply_apply p'.2).symm⟩
    have heSOut (r0 xO w0) : eSOut (r0, eActS.symm (xO, w0)) = (xO, (r0, w0)) := by
      simp [eSOut, eActS, owOutEq]
    have heSIn (xS xR r0 w0) :
        eSIn.symm (eInSp.symm (xS, xR), (r0, w0)) = (eRem.symm (xS, r0), eAct.symm (xR, w0)) := by
      simp [eSIn, eInSp, eRem, eAct, owInEq]
    change owStepCP S σ hσ T k hk (owPrefCP S σ hσ T k (Nat.le_of_succ_le hk1) (stdBasis sIn sIn'))
      (rN, eActS.symm (xOut, w)) (rN', eActS.symm (xOut', w')) = _
    simp only [owStepCP, reindexCP_apply, reindexOp_apply, Equiv.symm_symm]
    change (T (σ ⟨k, hk⟩)).kronecker (CompletelyPositiveMap.id _)
      (reindexOp eSIn (owPrefCP S σ hσ T k (Nat.le_of_succ_le hk1) (stdBasis sIn sIn')))
      (eSOut (rN, eActS.symm (xOut, w))) (eSOut (rN', eActS.symm (xOut', w'))) = _
    rw [heSOut, heSOut, kronecker_id_apply]
    simp only [reindexOp_apply, owPrefCP_stdBasis sIn sIn' k (Nat.le_of_succ_le hk1)]
    have hrem_iff (xS : EdgeConfig B (inEdges D (σ ⟨k, hk⟩) ∩ S))
        (r0 : EdgeConfig B (owRem S σ (k + 1))) (s0 : EdgeConfig B S) :
        eRem.symm (xS, r0) = s0.restrict (owRem_sub S σ k) ↔
          xS = s0.restrict Set.inter_subset_right ∧ r0 = s0.restrict (owRem_sub S σ (k + 1)) :=
      eRem.symm_apply_eq.trans Prod.ext_iff
    by_cases hrN : rN = sIn.restrict (owRem_sub S σ (k + 1)) ∧
        rN' = sIn'.restrict (owRem_sub S σ (k + 1))
    · rw [ite_eq_left hrN, sum_equiv_two eInSp, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, heSIn]
      rw [Fintype.sum_eq_single (sIn.restrict Set.inter_subset_right) (fun xS hxS ↦
        sum_eq_zero fun xR _ ↦ sum_eq_zero fun xS' _ ↦ sum_eq_zero fun xR' _ ↦ by
          rw [ite_eq_right (fun h ↦ hxS (((hrem_iff _ _ _).mp h.1).1)), zero_mul])]
      trans ∑ xR, ∑ xR', (∑ a, ∑ a', ∏ i, owFac T sIn sIn' k a a'
          (eAct.symm (xR, w)) (eAct.symm (xR', w')) i) *
        T (σ ⟨k, hk⟩) (stdBasis (eInSp.symm (sIn.restrict Set.inter_subset_right, xR))
          (eInSp.symm (sIn'.restrict Set.inter_subset_right, xR'))) xOut xOut'
      · refine sum_congr rfl fun xR _ ↦ ?_
        rw [Fintype.sum_eq_single (sIn'.restrict Set.inter_subset_right) (fun xS' hxS' ↦
          sum_eq_zero fun xR' _ ↦ by
            rw [ite_eq_right (fun h ↦ hxS' (((hrem_iff _ _ _).mp h.2).1)), zero_mul])]
        exact sum_congr rfl fun xR' _ ↦ by
          rw [ite_eq_left ⟨(hrem_iff _ _ _).mpr ⟨rfl, hrN.1⟩, (hrem_iff _ _ _).mpr ⟨rfl, hrN.2⟩⟩]
      · symm; rw [sum_equiv_two eInt, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
        rw [sum_comm]; refine sum_congr rfl fun xR _ ↦ ?_
        rw [show (∑ a, ∑ a', ∑ xR', _) = ∑ a, ∑ xR', ∑ a', _ from
          sum_congr rfl fun _ _ ↦ sum_comm, sum_comm]
        refine sum_congr rfl fun xR' _ ↦ ?_; simp_rw [sum_mul]
        refine sum_congr rfl fun a _ ↦ sum_congr rfl fun a' _ ↦ ?_
        have hInK (s0 a0 r0) : owInCfg S σ s0 (eInt.symm (a0, r0))
              (i := ⟨k, hk⟩) (Nat.lt_succ_self k) =
            eInSp.symm (s0.restrict Set.inter_subset_right, r0) := by
          ext ⟨e, he⟩; dsimp only [owInCfg, eInt, eInSp]; split_ifs with hs
          · have heL : e ∈ inEdges D (σ ⟨k, hk⟩) ∩ S := ⟨he, hs⟩; rw [spL heL]; rfl
          · have heR : e ∈ inEdges D (σ ⟨k, hk⟩) ∩ Sᶜ := ⟨he, hs⟩; rw [spR heR, spR heR]
        have hOutK (a1 xO w0) :
            owOutCfg a1 (eActS.symm (xO, w0)) (i := ⟨k, hk⟩) (Nat.lt_succ_self k) = xO := by
          ext ⟨e, he⟩; dsimp only [owOutCfg, eActS]; split_ifs with h2
          · have := (mem_out_top_iff σ hk e).mp he; have := ret_arc_lt hσ h2.1; have := h2.2; omega
          · exact spL he
        have hfk : owFac T sIn sIn' (k + 1) (eInt.symm (a, xR)) (eInt.symm (a', xR'))
              (eActS.symm (xOut, w)) (eActS.symm (xOut', w')) ⟨k, hk⟩ =
            T (σ ⟨k, hk⟩) (stdBasis (eInSp.symm (sIn.restrict Set.inter_subset_right, xR))
                (eInSp.symm (sIn'.restrict Set.inter_subset_right, xR'))) xOut xOut' := by
          simp only [owFac, Nat.lt_succ_self, ↓reduceDIte]; rw [hInK, hInK, hOutK, hOutK]
        have hne (i : Fin (Fintype.card V)) (hi : i ≠ ⟨k, hk⟩) :
            owFac T sIn sIn' (k + 1) (eInt.symm (a, xR)) (eInt.symm (a', xR'))
              (eActS.symm (xOut, w)) (eActS.symm (xOut', w')) i =
            owFac T sIn sIn' k a a' (eAct.symm (xR, w)) (eAct.symm (xR', w')) i := by
          have hival : (i : ℕ) ≠ k := fun h ↦ hi (Fin.ext h)
          dsimp only [owFac]; split_ifs with h₁ h₂
          · have hPI (s0 a0 r0) :
                owInCfg S σ s0 (eInt.symm (a0, r0)) h₁ = owInCfg S σ s0 a0 h₂ := by
              ext ⟨e, he⟩; dsimp only [owInCfg, eInt]; split_ifs with hs
              · rfl
              · have := congrArg Fin.val (σ.symm_apply_eq.mpr he)
                exact spL (⟨hs, by omega⟩ : e ∈ owInt S σ k)
            have hPO (a0 r0 xO w0) : owOutCfg (eInt.symm (a0, r0)) (eActS.symm (xO, w0)) h₁ =
                owOutCfg a0 (eAct.symm (r0, w0)) h₂ := by
              ext ⟨e, he⟩; have := congrArg Fin.val (σ.symm_apply_eq.mpr he)
              dsimp only [owOutCfg, eInt, eActS, eAct]; split_ifs with hA1 hA hA'
              · exact spL (hA : e ∈ owInt S σ k)
              · have heq : (σ.symm e.1.2 : ℕ) = k := by
                  have : ¬ (σ.symm e.1.2 : ℕ) < k := fun h ↦ hA ⟨hA1.1, h⟩; have := hA1.2; omega
                have heR : e ∈ inEdges D (σ ⟨k, hk⟩) ∩ Sᶜ :=
                  ⟨(mem_in_top_iff σ hk e).mpr heq, hA1.1⟩
                rw [spR heR, spL heR]
              · exact absurd ⟨hA'.1, Nat.lt_succ_of_lt hA'.2⟩ hA1
              · have heB : e ∈ owByp S σ k := ⟨by omega, by
                  by_cases hs : e ∈ S
                  · exact .inl hs
                  · exact .inr (Nat.not_lt.mp fun h ↦ hA1 ⟨hs, h⟩)⟩
                rw [spR heB, spR heB]
            rw [hPI, hPI, hPO, hPO]
          · omega
          · omega
          · rfl
        rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ (⟨k, hk⟩ : Fin (Fintype.card V))), hfk,
          ← Finset.mul_prod_erase Finset.univ _ (mem_univ (⟨k, hk⟩ : Fin (Fintype.card V))),
          show owFac T sIn sIn' k _ _ _ _ ⟨k, hk⟩ = 1 by simp [owFac], one_mul, mul_comm]
        congr 1; exact prod_congr rfl fun i hi ↦ hne i (Finset.ne_of_mem_erase hi)
    · rw [ite_eq_right hrN]; refine sum_eq_zero fun xIn _ ↦ sum_eq_zero fun xIn' _ ↦ ?_
      obtain ⟨xS, xR, rfl⟩ : ∃ xS xR, xIn = eInSp.symm (xS, xR) :=
        ⟨(eInSp xIn).1, (eInSp xIn).2, (eInSp.symm_apply_apply xIn).symm⟩
      obtain ⟨xS', xR', rfl⟩ : ∃ xS' xR', xIn' = eInSp.symm (xS', xR') :=
        ⟨(eInSp xIn').1, (eInSp xIn').2, (eInSp.symm_apply_apply xIn').symm⟩
      rw [heSIn, heSIn, ite_eq_right (fun h ↦ hrN ⟨((hrem_iff _ _ _).mp h.1).2,
        ((hrem_iff _ _ _).mp h.2).2⟩), zero_mul]
/-- Matrix-element contraction formula for `openDagComposeOrd` on standard basis units. -/
theorem openDagComposeOrd_stdBasis (sIn sIn' sOut sOut' : EdgeConfig B S) :
    openDagComposeOrd S σ hσ T (stdBasis sIn sIn') sOut sOut' =
      ∑ d : EdgeConfig B Sᶜ, ∑ d' : EdgeConfig B Sᶜ, ∏ v : V, T v
        (stdBasis ((mergeSplitCompl S sIn d).restrict (Set.subset_univ _))
          ((mergeSplitCompl S sIn' d').restrict (Set.subset_univ _)))
        ((mergeSplitCompl S sOut d).restrict (Set.subset_univ _))
        ((mergeSplitCompl S sOut' d').restrict (Set.subset_univ _)) := by
  classical
  let p := (owCardEq B S σ).symm sOut; let p' := (owCardEq B S σ).symm sOut'
  change owPrefCP S σ hσ T (Fintype.card V) le_rfl (stdBasis sIn sIn') p p' = _
  rw [owPrefCP_stdBasis S σ hσ T sIn sIn' (Fintype.card V) le_rfl p p']
  have hru : Unique (EdgeConfig B (owRem S σ (Fintype.card V))) :=
    (edgeConfigEqEquiv B (owRem_card S σ)).unique
  rw [ite_eq_left ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩]
  have hRetEq : owInt S σ (Fintype.card V) = Sᶜ := by
    ext e; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (σ.symm e.1.2).isLt⟩⟩
  let eCompl := edgeConfigEqEquiv B hRetEq
  refine Fintype.sum_equiv eCompl _ _ fun a ↦ Fintype.sum_equiv eCompl _ _ fun a' ↦
    Fintype.prod_equiv σ _ _ fun i ↦ ?_
  simp only [owFac, i.isLt, ↓reduceDIte]
  have hIn (s0 a0) : owInCfg S σ s0 a0 i.isLt =
      (mergeSplitCompl S s0 (eCompl a0)).restrict (Set.subset_univ _) := by
    ext e; dsimp only [owInCfg]; split_ifs with hs
    · exact (mergeSplitCompl_left S s0 (eCompl a0) _ e hs).symm
    · exact (mergeSplitCompl_right S s0 (eCompl a0) _ e hs).symm
  have hOut (s0 a0) : owOutCfg a0 (((owCardEq B S σ).symm s0).2) i.isLt =
      (mergeSplitCompl S s0 (eCompl a0)).restrict (Set.subset_univ _) := by
    ext e; dsimp only [owOutCfg]; split_ifs with h2
    · exact (mergeSplitCompl_right S s0 (eCompl a0) _ e h2.1).symm
    · exact (mergeSplitCompl_left S s0 (eCompl a0) _ e
        (by by_contra hns; exact h2 ⟨hns, (σ.symm e.1.1.2).isLt⟩)).symm
  rw [hIn sIn a, hIn sIn' a', hOut sOut a, hOut sOut' a']
end OrderedCP
end ComposeOpen
end OpenComposition
namespace CausalModel
variable {V : Type*} [Fintype V] {CG : CausalGraph V} (CM : CausalModel CG)
/-- Open-wire DAG-composed CP map $\mathcal{C}_x$ keeping split edges $E_{\mathrm{split}}$ open. -/
noncomputable def openDagCPMap {E_split : Set CG.graph.arcSet}
    (hsplit : IsValidSplitSet CG.graph E_split) (x : CM.JointOutcome) :
    EdgeOp CM.EdgeBasis E_split →CP EdgeOp CM.EdgeBasis E_split :=
  let h := Digraph.isAcyclic_iff_exists_equiv_fin.mp hsplit
  openDagComposeOrd E_split h.choose.symm (fun _ _ hadj ↦ by simpa using h.choose_spec hadj)
    (CM.vertexCPMap x)
/-- Contraction formula for `CM.openDagCPMap hsplit x` on standard matrix units. -/
theorem openDagCPMap_stdBasis {E_split : Set CG.graph.arcSet}
    (hsplit : IsValidSplitSet CG.graph E_split) (x : CM.JointOutcome)
    (sIn sIn' sOut sOut' : EdgeConfig CM.EdgeBasis E_split) :
    CM.openDagCPMap hsplit x (stdBasis sIn sIn') sOut sOut' =
      ∑ d : EdgeConfig CM.EdgeBasis E_splitᶜ, ∑ d' : EdgeConfig CM.EdgeBasis E_splitᶜ,
        ∏ v : V, CM.vertexCPMap x v
          (stdBasis ((mergeSplitCompl E_split sIn d).restrict (Set.subset_univ _))
            ((mergeSplitCompl E_split sIn' d').restrict (Set.subset_univ _)))
          ((mergeSplitCompl E_split sOut d).restrict (Set.subset_univ _))
          ((mergeSplitCompl E_split sOut' d').restrict (Set.subset_univ _)) :=
  openDagComposeOrd_stdBasis E_split _ _ (CM.vertexCPMap x) sIn sIn' sOut sOut'
/-- Topological-order independence of `CM.openDagCPMap`. -/
theorem openDagCPMap_eq_openDagComposeOrd {E_split : Set CG.graph.arcSet}
    (hsplit : IsValidSplitSet CG.graph E_split) (σ : Fin (Fintype.card V) ≃ V)
    (hσ : ∀ i j, (retainedDigraph CG.graph E_split).Adj (σ i) (σ j) → i < j)
    (x : CM.JointOutcome) :
    CM.openDagCPMap hsplit x = openDagComposeOrd E_split σ hσ (CM.vertexCPMap x) := by
  refine CompletelyPositiveMap.ext fun M ↦ ?_
  rw [matrix_eq_sum_stdBasis M, map_sum, map_sum]; refine sum_congr rfl fun sIn _ ↦ ?_
  rw [map_sum, map_sum]; refine sum_congr rfl fun sIn' _ ↦ ?_
  rw [map_smul, map_smul]; congr 1; ext sOut sOut'
  rw [CM.openDagCPMap_stdBasis hsplit x, openDagComposeOrd_stdBasis]
/-- Explicit linear map of $\mathcal{C}_x^{\max} = \bigotimes_{v \in V} \mathcal{T}_{x_v}^v$
(`gencyclic.tex:921`). -/
noncomputable def maxOpenLinearMap (x : CM.JointOutcome) :
    EdgeOp CM.EdgeBasis Set.univ →ₗ[ℂ] EdgeOp CM.EdgeBasis Set.univ where
  toFun X := ofMatrix (Matrix.of fun c c' ↦
    ∑ b : EdgeConfig CM.EdgeBasis Set.univ, ∑ b' : EdgeConfig CM.EdgeBasis Set.univ,
      X b b' * ∏ v : V, CM.vertexCPMap x v
        (stdBasis (b.restrict (Set.subset_univ _)) (b'.restrict (Set.subset_univ _)))
        (c.restrict (Set.subset_univ _)) (c'.restrict (Set.subset_univ _)))
  map_add' _ _ := by
    ext; simp only [ofMatrix_apply, Matrix.of_apply, CStarMatrix.add_apply, add_mul,
      Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext; simp only [ofMatrix_apply, Matrix.of_apply, CStarMatrix.smul_apply, smul_eq_mul,
      RingHom.id_apply, mul_assoc, mul_sum]
private lemma openDagCPMap_univ_eq_maxOpenLinearMap (x : CM.JointOutcome)
    (X : EdgeOp CM.EdgeBasis Set.univ) :
    CM.openDagCPMap (isValidSplitSet_univ CG.graph) x X = CM.maxOpenLinearMap x X := by
  have hstd (b b' c c' : EdgeConfig CM.EdgeBasis Set.univ) :
      CM.openDagCPMap (isValidSplitSet_univ CG.graph) x (stdBasis b b') c c' =
        CM.maxOpenLinearMap x (stdBasis b b') c c' := by
    rw [CM.openDagCPMap_stdBasis]
    have hu : Unique (EdgeConfig CM.EdgeBasis (Set.univ : Set CG.graph.arcSet)ᶜ) :=
      (edgeConfigEqEquiv CM.EdgeBasis Set.compl_univ).unique
    rw [Fintype.sum_unique, Fintype.sum_unique]
    have hm (u : EdgeConfig CM.EdgeBasis Set.univ) : mergeSplitCompl Set.univ u default = u := by
      ext e; exact mergeSplitCompl_left Set.univ u default Set.Subset.rfl e trivial
    rw [hm b, hm b', hm c, hm c']; change _ = ∑ y, ∑ y', stdBasis b b' y y' * _; symm
    rw [Fintype.sum_eq_single b (fun y hy ↦ sum_eq_zero fun _ _ ↦ by
        simp [stdBasis_apply, Ne.symm hy]),
      Fintype.sum_eq_single b' (fun y' hy' ↦ by simp [stdBasis_apply, Ne.symm hy'])]; simp
  rw [matrix_eq_sum_stdBasis X, map_sum, map_sum]; refine sum_congr rfl fun b _ ↦ ?_
  rw [map_sum, map_sum]; refine sum_congr rfl fun b' _ ↦ ?_
  rw [map_smul, map_smul]; congr 1; ext c c'; exact hstd b b' c c'
/-- Maximal open-wire CP map $\mathcal{C}_x^{\max} = \bigotimes_{v \in V} \mathcal{T}_{x_v}^v$
(`gencyclic.tex:921`). -/
noncomputable def maxOpenCPMap (x : CM.JointOutcome) :
    EdgeOp CM.EdgeBasis Set.univ →CP EdgeOp CM.EdgeBasis Set.univ where
  toLinearMap := CM.maxOpenLinearMap x
  map_cstarMatrix_nonneg' l M hM := by
    have hmap : M.map (CM.maxOpenLinearMap x) =
        M.map (CM.openDagCPMap (isValidSplitSet_univ CG.graph) x) := by
      ext p q c c'; exact congrArg (fun Y ↦ Y c c')
        (CM.openDagCPMap_univ_eq_maxOpenLinearMap x (M p q)).symm
    exact hmap ▸ (CM.openDagCPMap (isValidSplitSet_univ CG.graph) x).map_cstarMatrix_nonneg' l M hM
lemma maxOpenCPMap_def (x : CM.JointOutcome) :
    (CM.maxOpenCPMap x).toLinearMap = CM.maxOpenLinearMap x := rfl
theorem maxOpenCPMap_apply (x : CM.JointOutcome) (X : EdgeOp CM.EdgeBasis Set.univ)
    (c c' : EdgeConfig CM.EdgeBasis Set.univ) :
    CM.maxOpenCPMap x X c c' = ∑ b : EdgeConfig CM.EdgeBasis Set.univ,
      ∑ b' : EdgeConfig CM.EdgeBasis Set.univ, X b b' * ∏ v : V, CM.vertexCPMap x v
        (stdBasis (b.restrict (Set.subset_univ _)) (b'.restrict (Set.subset_univ _)))
        (c.restrict (Set.subset_univ _)) (c'.restrict (Set.subset_univ _)) := rfl
/-- On `E_split = Set.univ`, `openDagCPMap` coincides with `maxOpenCPMap` (`gencyclic.tex:921`). -/
theorem openDagCPMap_univ (x : CM.JointOutcome) :
    CM.openDagCPMap (isValidSplitSet_univ CG.graph) x = CM.maxOpenCPMap x :=
  CompletelyPositiveMap.ext (CM.openDagCPMap_univ_eq_maxOpenLinearMap x)
@[simp] theorem maxOpenCPMap_stdBasis (x : CM.JointOutcome)
    (b b' c c' : EdgeConfig CM.EdgeBasis Set.univ) :
    CM.maxOpenCPMap x (stdBasis b b') c c' = ∏ v : V, CM.vertexCPMap x v
      (stdBasis (b.restrict (Set.subset_univ _)) (b'.restrict (Set.subset_univ _)))
      (c.restrict (Set.subset_univ _)) (c'.restrict (Set.subset_univ _)) := by
  change (∑ y, ∑ y', stdBasis b b' y y' * _) = _
  rw [Fintype.sum_eq_single b (fun y hy ↦ sum_eq_zero fun _ _ ↦ by
      simp [stdBasis_apply, Ne.symm hy]),
    Fintype.sum_eq_single b' (fun y' hy' ↦ by simp [stdBasis_apply, Ne.symm hy'])]; simp
/-- Matrix-element sum-of-products expansion of `selfCycle (CM.maxOpenCPMap x).toLinearMap`. -/
theorem selfCycle_maxOpenCPMap_eq (x : CM.JointOutcome) :
    selfCycle (CM.maxOpenCPMap x).toLinearMap =
      ∑ b : EdgeConfig CM.EdgeBasis Set.univ, ∑ b' : EdgeConfig CM.EdgeBasis Set.univ,
        ∏ v : V, CM.vertexCPMap x v
          (stdBasis (b.restrict (Set.subset_univ _)) (b'.restrict (Set.subset_univ _)))
          (b.restrict (Set.subset_univ _)) (b'.restrict (Set.subset_univ _)) := by
  rw [selfCycle_eq_sum]
  exact sum_congr rfl fun b _ ↦ sum_congr rfl fun b' _ ↦ CM.maxOpenCPMap_stdBasis x b b' b b'
/-- **Corollary 13**. -/
theorem selfCycle_openDagCPMap_eq_maxOpenCPMap {E_split : Set CG.graph.arcSet}
    (hsplit : IsValidSplitSet CG.graph E_split) (x : CM.JointOutcome) :
    selfCycle (CM.openDagCPMap hsplit x).toLinearMap =
      selfCycle (CM.maxOpenCPMap x).toLinearMap := by
  rw [selfCycle_eq_sum, CM.selfCycle_maxOpenCPMap_eq]
  have h1 (s s' : EdgeConfig CM.EdgeBasis E_split) :
      (CM.openDagCPMap hsplit x).toLinearMap (stdBasis s s') s s' =
        CM.openDagCPMap hsplit x (stdBasis s s') s s' := rfl
  simp_rw [h1, CM.openDagCPMap_stdBasis hsplit x]
  rw [sum_equiv_two (edgeConfigSplitEquiv CM.EdgeBasis (Set.union_compl_self E_split)
    disjoint_compl_right), Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ ↦ sum_comm
theorem selfCycle_openDagCPMap_eq_openDagCPMap {E₁ E₂ : Set CG.graph.arcSet}
    (h₁ : IsValidSplitSet CG.graph E₁) (h₂ : IsValidSplitSet CG.graph E₂) (x : CM.JointOutcome) :
    selfCycle (CM.openDagCPMap h₁ x).toLinearMap =
      selfCycle (CM.openDagCPMap h₂ x).toLinearMap :=
  (CM.selfCycle_openDagCPMap_eq_maxOpenCPMap h₁ x).trans
    (CM.selfCycle_openDagCPMap_eq_maxOpenCPMap h₂ x).symm
/-- Nonnegative real self-cycle weight $\mathrm{selfcycle}(\mathcal{C}_x^{\max})$. -/
noncomputable def cycleWeight (x : CM.JointOutcome) : ℝ :=
  (selfCycle (CM.maxOpenCPMap x).toLinearMap).re
lemma cycleWeight_def (x : CM.JointOutcome) :
    CM.cycleWeight x = (selfCycle (CM.maxOpenCPMap x).toLinearMap).re := rfl
theorem cycleWeight_nonneg (x : CM.JointOutcome) : 0 ≤ CM.cycleWeight x :=
  selfCycle_re_nonneg_of_cp (CM.maxOpenCPMap x)
theorem selfCycle_maxOpenCPMap_eq_ofReal_cycleWeight (x : CM.JointOutcome) :
    selfCycle (CM.maxOpenCPMap x).toLinearMap = (CM.cycleWeight x : ℂ) :=
  complex_eq_ofReal_re_of_nonneg (selfCycle_nonneg_of_cp (CM.maxOpenCPMap x))
theorem selfCycle_openDagCPMap_eq_ofReal_cycleWeight {E_split : Set CG.graph.arcSet}
    (hsplit : IsValidSplitSet CG.graph E_split) (x : CM.JointOutcome) :
    selfCycle (CM.openDagCPMap hsplit x).toLinearMap = (CM.cycleWeight x : ℂ) :=
  (CM.selfCycle_openDagCPMap_eq_maxOpenCPMap hsplit x).trans
    (CM.selfCycle_maxOpenCPMap_eq_ofReal_cycleWeight x)
theorem re_selfCycle_openDagCPMap_eq_cycleWeight {E_split : Set CG.graph.arcSet}
    (hsplit : IsValidSplitSet CG.graph E_split) (x : CM.JointOutcome) :
    (selfCycle (CM.openDagCPMap hsplit x).toLinearMap).re = CM.cycleWeight x :=
  congrArg Complex.re (CM.selfCycle_openDagCPMap_eq_maxOpenCPMap hsplit x)
end CausalModel
/-! ### 4. Proof of Proposition 12, Proposition 9, Definition 11, Acyclic Agreement, and Def 17 -/
section MainTheorems
variable {V : Type*} [Fintype V] {CG : CausalGraph V}
private def teleUnivConfigEquiv (CM : CausalModel CG) (S : Set CG.graph.arcSet)
    (P : TeleProtocolChoice CM S) :
    EdgeConfig (CM.toTeleportationCausalModel S P).EdgeBasis Set.univ ≃
      (∀ e : S, CM.EdgeBasis e.1) × (∀ e : S, P.AuxBasis e) ×
        (∀ e : S, CM.EdgeBasis e.1) × EdgeConfig CM.EdgeBasis Sᶜ where
  toFun β := (fun e ↦ β.coord ⟨arcOP S e, trivial⟩, fun e ↦ β.coord ⟨arcPP S e, trivial⟩,
    fun e ↦ β.coord ⟨arcPO S e, trivial⟩, ⟨fun e ↦ β.coord ⟨arcRet S e.1 e.2, trivial⟩⟩)
  invFun q := ⟨fun
    | ⟨⟨(.orig u, .orig v), h⟩, _⟩ => q.2.2.2.coord ⟨⟨(u, v), h.choose⟩, h.choose_spec⟩
    | ⟨⟨(.orig _, .post e), _⟩, _⟩ => q.1 e
    | ⟨⟨(.pre e, .post _), _⟩, _⟩ => q.2.1 e
    | ⟨⟨(.pre e, .orig _), _⟩, _⟩ => q.2.2.1 e
    | ⟨⟨(x, .pre e), h⟩, _⟩ => (isSource_pre e x h).elim
    | ⟨⟨(.post e, y), h⟩, _⟩ => (isSink_post e y h).elim⟩
  left_inv β := by
    ext ⟨⟨⟨x, y⟩, h⟩, _⟩; cases x <;> cases y <;> first | exact h.elim | rfl | (cases h; rfl)
  right_inv _ := rfl
private lemma sum8_rearrange {A B D : Type*} [Fintype A] [Fintype B] [Fintype D]
    (E : A → B → A → B → ℂ) (S : B → A → B → A → ℂ) (W : A → A → A → A → D → D → ℂ) :
    (∑ aO, ∑ bP, ∑ cI, ∑ dR, ∑ aO', ∑ bP', ∑ cI', ∑ dR',
        E aO' bP' aO bP * S bP cI bP' cI' * W cI cI' aO aO' dR dR') =
      ∑ aO', ∑ bP', ∑ aO, ∑ bP, E aO' bP' aO bP *
        ∑ cI, ∑ cI', S bP cI bP' cI' * ∑ dR, ∑ dR', W cI cI' aO aO' dR dR' := by
  have h1 (aO' bP' aO bP) : E aO' bP' aO bP *
      (∑ cI, ∑ cI', S bP cI bP' cI' * ∑ dR, ∑ dR', W cI cI' aO aO' dR dR') =
      ∑ cI, ∑ dR, ∑ cI', ∑ dR', E aO' bP' aO bP * S bP cI bP' cI' * W cI cI' aO aO' dR dR' := by
    simp_rw [mul_sum, ← mul_assoc]; exact sum_congr rfl fun cI _ ↦ sum_comm
  simp_rw [h1]
  refine (sum_congr rfl fun aO _ ↦ sum_congr rfl fun bP _ ↦
    sum2_comm fun cI dR aO' bP' ↦ ∑ cI', ∑ dR', _).trans ?_
  exact sum2_comm fun aO bP aO' bP' ↦ ∑ cI, ∑ dR, ∑ cI', ∑ dR', _
private lemma tele_orig_vertexCPMap_eq (CM : CausalModel CG) (S : Set CG.graph.arcSet)
    (P : TeleProtocolChoice CM S) (x : CM.JointOutcome) (v : V) :
    (CM.toTeleportationCausalModel S P).vertexCPMap
        (postSuccessOutcome (E_split := S) (P := P) x) (.orig v) =
      reindexCP (tInO CM S P v).symm (tOutO CM S P v).symm (CM.vertexCPMap x v) := by
  rcases CG.mem_observed_or_unobserved v with hv | hv
  · have hvo : TeleVertex.orig v ∈ (teleCausalGraph CG S).observed := .inl ⟨v, hv, rfl⟩
    rw [(CM.toTeleportationCausalModel S P).vertexCPMap_of_mem_observed _ hvo,
      CM.vertexCPMap_of_mem_observed x hv]
    ext ρ b b'
    rw [CausalModel.obsCPMap_apply, reindexCP_apply, reindexOp_apply, CausalModel.obsCPMap_apply]
    simp only [CStarMatrix.smul_apply, Equiv.symm_symm]; congr 1
    · change trace (reindexOp (tInO CM S P v).symm (CM.obsPOVM ⟨v, hv⟩ (x ⟨v, hv⟩)) * ρ) =
        trace (CM.obsPOVM ⟨v, hv⟩ (x ⟨v, hv⟩) * reindexOp (tInO CM S P v) ρ)
      conv_lhs =>
        rw [← (reindexOp (tInO CM S P v)).symm_apply_apply ρ, reindexOp_symm, ← map_mul,
          trace_reindexOp]
    · have hbc : (CM.toTeleportationCausalModel S P).broadcastConfig ⟨.orig v, hvo⟩
          (postSuccessOutcome (E_split := S) (P := P) x ⟨.orig v, hvo⟩) =
          (tOutO CM S P v).symm (CM.broadcastConfig ⟨v, hv⟩ (x ⟨v, hv⟩)) := by
        ext ⟨⟨⟨u, y⟩, h⟩, hu⟩; have huv : u = .orig v := hu; subst huv
        cases y with | orig _ | post _ => rfl | pre _ => exact h.elim
      rw [hbc]; simp [stdBasis_apply, (tOutO CM S P v).symm_apply_eq]
  · have hvu : TeleVertex.orig v ∈ (teleCausalGraph CG S).unobserved := .inl ⟨v, hv, rfl⟩
    rw [(CM.toTeleportationCausalModel S P).vertexCPMap_of_mem_unobserved _ hvu,
      CM.vertexCPMap_of_mem_unobserved x hv]; rfl
/-- **Equation `\label{eq: self_cycle_proof}`** (`gencyclic.tex:3349`): joint post-selected
probability formula. -/
theorem jointSuccessProb_eq_prod_prob_mul_cycleWeight (CM : CausalModel CG)
    {E_split : Set CG.graph.arcSet} [Fintype E_split] (hsplit : IsValidSplitSet CG.graph E_split)
    (P : TeleProtocolChoice CM E_split) (x : CM.JointOutcome) :
    jointSuccessProb CM hsplit P x = (∏ e : E_split, (P.prot e).prob) * CM.cycleWeight x := by
  let CM' := CM.toTeleportationCausalModel E_split P; let hT := teleDigraph_isAcyclic hsplit
  let y : CM'.JointOutcome := postSuccessOutcome (E_split := E_split) (P := P) x
  suffices hC : CM'.acyclicProbC hT y =
      ((∏ e : E_split, (P.prot e).prob : ℝ) : ℂ) * selfCycle (CM.openDagCPMap hsplit x).toLinearMap
      by
    rw [CM.selfCycle_openDagCPMap_eq_ofReal_cycleWeight hsplit x, ← Complex.ofReal_mul] at hC
    rw [jointSuccessProb_def, CM'.acyclicProb_def, hC, Complex.ofReal_re]
  classical
  let eU := teleUnivConfigEquiv CM E_split P; let Pall := PostSelectedTeleportation.pi P.prot
  let eFn : EdgeConfig CM.EdgeBasis E_split ≃ ∀ e : E_split, CM.EdgeBasis e.1 :=
    ⟨EdgeConfig.coord, EdgeConfig.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let M := (reindexCP eFn eFn (CM.openDagCPMap hsplit x)).toLinearMap
  have hsc : selfCycle M = selfCycle (CM.openDagCPMap hsplit x).toLinearMap := by
    rw [selfCycle_eq_sum, selfCycle_eq_sum, sum_equiv_two eFn]
    refine sum_congr rfl fun c _ ↦ sum_congr rfl fun c' _ ↦ ?_
    change reindexCP eFn eFn (CM.openDagCPMap hsplit x) (stdBasis c c') c c' = _
    simp only [reindexCP_apply, reindexOp_apply, reindexOp_stdBasis]; rfl
  rw [← hsc, ← PostSelectedTeleportation.prob_pi, ← Pall.trace_povmElem_mul_applyOnC M,
    CM'.acyclicProbC_eq_sum_prod, sum_equiv_two eU]
  let eVert : TeleVertex E_split ≃ (E_split ⊕ E_split) ⊕ V :=
    { toFun := fun | .post e => .inl (.inl e) | .pre e => .inl (.inr e) | .orig v => .inr v
      invFun := fun | .inl (.inl e) => .post e | .inl (.inr e) => .pre e | .inr v => .orig v
      left_inv := fun w ↦ by cases w <;> rfl
      right_inv := fun s ↦ by rcases s with (e | e) | v <;> rfl }
  let mSplit (f : ∀ e : E_split, CM.EdgeBasis e.1) (d : EdgeConfig CM.EdgeBasis E_splitᶜ) :
      EdgeConfig CM.EdgeBasis Set.univ := mergeSplitCompl E_split (eFn.symm f) d
  let Wfn (cI cI' aO aO' : ∀ e : E_split, CM.EdgeBasis e.1)
      (dR dR' : EdgeConfig CM.EdgeBasis E_splitᶜ) : ℂ :=
    ∏ v : V, CM.vertexCPMap x v
      (stdBasis ((mSplit cI dR).restrict (Set.subset_univ _))
        ((mSplit cI' dR').restrict (Set.subset_univ _)))
      ((mSplit aO dR).restrict (Set.subset_univ _))
      ((mSplit aO' dR').restrict (Set.subset_univ _))
  have hprod (aO bP cI dR aO' bP' cI' dR') :
      (∏ w : TeleVertex E_split, CM'.vertexCPMap y w
          (stdBasis ((eU.symm (aO, bP, cI, dR)).restrict (Set.subset_univ _))
            ((eU.symm (aO', bP', cI', dR')).restrict (Set.subset_univ _)))
          ((eU.symm (aO, bP, cI, dR)).restrict (Set.subset_univ _))
          ((eU.symm (aO', bP', cI', dR')).restrict (Set.subset_univ _))) =
        Pall.povmElem (aO', bP') (aO, bP) * Pall.state (bP, cI) (bP', cI') *
          Wfn cI cI' aO aO' dR dR' := by
    let β := eU.symm (aO, bP, cI, dR); let β' := eU.symm (aO', bP', cI', dR')
    let fT (w : TeleVertex E_split) : ℂ := CM'.vertexCPMap y w
      (stdBasis (β.restrict (Set.subset_univ _)) (β'.restrict (Set.subset_univ _)))
      (β.restrict (Set.subset_univ _)) (β'.restrict (Set.subset_univ _))
    rw [Fintype.prod_equiv eVert fT (fun s ↦ fT (eVert.symm s))
        (fun w ↦ congrArg fT (eVert.symm_apply_apply w).symm),
      Fintype.prod_sum_type, Fintype.prod_sum_type]
    congr 1
    · congr 1
      · rw [PostSelectedTeleportation.povmElem_pi_apply]; refine prod_congr rfl fun e _ ↦ ?_
        dsimp only [fT, eVert, Equiv.coe_fn_symm_mk]
        have hpo : TeleVertex.post e ∈ (teleCausalGraph CG E_split).observed := .inr ⟨e, rfl⟩
        rw [CM'.vertexCPMap_of_mem_observed y hpo, CausalModel.obsCPMap_apply]
        have hOutU : Unique (EdgeConfig CM'.EdgeBasis
            (outEdges (teleDigraph CG.graph E_split) (.post e))) :=
          (edgeConfigEqEquiv CM'.EdgeBasis (outEdges_eq_empty_iff.mpr (isSink_post e))).unique
        have hobs_post : CM'.obsPOVM ⟨.post e, hpo⟩ (y ⟨.post e, hpo⟩) =
            reindexOp (tInP CM E_split P e).symm (P.prot e).povmElem :=
          povmOfElement_true (isPOVMElement_reindexOp (tInP CM E_split P e).symm
            (P.prot e).isPOVMElement)
        let bc0 := CM'.broadcastConfig ⟨.post e, hpo⟩ (y ⟨.post e, hpo⟩)
        have hstd1 : stdBasis bc0 bc0 (β.restrict (Set.subset_univ _))
            (β'.restrict (Set.subset_univ _)) = 1 := by
          rw [Subsingleton.elim (β.restrict _) bc0, Subsingleton.elim (β'.restrict _) bc0]
          simp [stdBasis_apply]
        rw [hobs_post, CStarMatrix.smul_apply, hstd1, smul_eq_mul, mul_one, trace_mul_stdBasis,
          reindexOp_apply, Equiv.symm_symm]; rfl
      · rw [PostSelectedTeleportation.state_pi_apply]; refine prod_congr rfl fun e _ ↦ ?_
        dsimp only [fT, eVert, Equiv.coe_fn_symm_mk]
        have hpr : TeleVertex.pre e ∈ (teleCausalGraph CG E_split).unobserved := .inr ⟨e, rfl⟩
        rw [CM'.vertexCPMap_of_mem_unobserved y hpr]
        have hInU : Unique (EdgeConfig CM'.EdgeBasis
            (inEdges (teleDigraph CG.graph E_split) (.pre e))) :=
          (edgeConfigEqEquiv CM'.EdgeBasis (inEdges_eq_empty_iff.mpr (isSource_pre e))).unique
        let rPr := β.restrict (Set.subset_univ (inEdges (teleDigraph CG.graph E_split) (.pre e)))
        let rPr' := β'.restrict (Set.subset_univ (inEdges (teleDigraph CG.graph E_split) (.pre e)))
        have hpre_ch : (CM'.unobsChannel ⟨.pre e, hpr⟩).toCP (stdBasis rPr rPr') =
            QuantumChannel.replace (reindexOp (tOutP CM E_split P e).symm (P.prot e).state)
              (isDensityMatrix_reindexOp _ (P.prot e).isDensityMatrix_state)
              (stdBasis rPr rPr') := rfl
        rw [hpre_ch, QuantumChannel.replace_apply, Subsingleton.elim rPr rPr', trace_stdBasis,
          ite_eq_left rfl, one_smul, reindexOp_apply, Equiv.symm_symm]; rfl
    · refine prod_congr rfl fun v _ ↦ ?_
      dsimp only [fT, eVert, Equiv.coe_fn_symm_mk, β, β']
      rw [tele_orig_vertexCPMap_eq CM E_split P x v, reindexCP_apply, reindexOp_apply,
        reindexOp_stdBasis]
      simp only [Equiv.symm_symm]
      have hInEq (a0 b0 c0 d0) :
          tInO CM E_split P v ((eU.symm (a0, b0, c0, d0)).restrict (Set.subset_univ _)) =
            (mSplit c0 d0).restrict (Set.subset_univ _) := by
        ext e; by_cases hs : e.1 ∈ E_split
        · rw [tInO_coord_of_mem CM E_split P _ e hs]
          exact (mergeSplitCompl_left E_split (eFn.symm c0) d0 _ e hs).symm
        · rw [tInO_coord_of_notMem CM E_split P _ e hs]
          exact (mergeSplitCompl_right E_split (eFn.symm c0) d0 _ e hs).symm
      have hOutEq (a0 b0 c0 d0) :
          tOutO CM E_split P v ((eU.symm (a0, b0, c0, d0)).restrict (Set.subset_univ _)) =
            (mSplit a0 d0).restrict (Set.subset_univ _) := by
        ext e; by_cases hs : e.1 ∈ E_split
        · rw [tOutO_coord_of_mem CM E_split P _ e hs]
          exact (mergeSplitCompl_left E_split (eFn.symm a0) d0 _ e hs).symm
        · rw [tOutO_coord_of_notMem CM E_split P _ e hs]
          exact (mergeSplitCompl_right E_split (eFn.symm a0) d0 _ e hs).symm
      rw [hInEq, hInEq, hOutEq, hOutEq]
  change _ = ∑ ab, ∑ ab', Pall.povmElem ab ab' * applyOnC M Pall.state ab' ab
  simp only [applyOnC_apply, Fintype.sum_prod_type]
  have hM (cI cI' aO aO') : M (stdBasis cI cI') aO aO' = ∑ dR, ∑ dR', Wfn cI cI' aO aO' dR dR' :=
    by
    change reindexCP eFn eFn (CM.openDagCPMap hsplit x) (stdBasis cI cI') aO aO' = _
    simp only [reindexCP_apply, reindexOp_apply, reindexOp_stdBasis, CM.openDagCPMap_stdBasis]; rfl
  simp_rw [hprod, hM]
  exact sum8_rearrange (fun a b c d ↦ Pall.povmElem (a, b) (c, d))
    (fun a b c d ↦ Pall.state (a, b) (c, d)) Wfn
section Props9And12
variable (CM : CausalModel CG) [Fintype CG.observed] [DecidableEq CG.observed]
/-- **Proposition 12, part 1**. -/
theorem successProb_eq_prod_prob_mul_sum_cycleWeight {E_split : Set CG.graph.arcSet}
    [Fintype E_split] (hsplit : IsValidSplitSet CG.graph E_split)
    (P : TeleProtocolChoice CM E_split) :
    successProb CM hsplit P =
      (∏ e : E_split, (P.prot e).prob) * ∑ x : CM.JointOutcome, CM.cycleWeight x := by
  rw [successProb_def, mul_sum]
  exact sum_congr rfl fun x _ ↦ jointSuccessProb_eq_prod_prob_mul_cycleWeight CM hsplit P x
/-- **Proposition 12, part 2**. -/
theorem successProb_pos_iff_sum_cycleWeight_pos {E_split : Set CG.graph.arcSet}
    (hsplit : IsValidSplitSet CG.graph E_split) (P : TeleProtocolChoice CM E_split) :
    0 < successProb CM hsplit P ↔ 0 < ∑ x : CM.JointOutcome, CM.cycleWeight x := by
  have : Finite CG.graph.arcSet := Set.toFinite _; have : Finite E_split := Set.toFinite _
  let _ : Fintype E_split := Fintype.ofFinite E_split
  rw [successProb_eq_prod_prob_mul_sum_cycleWeight CM hsplit P,
    mul_pos_iff_of_pos_left (prod_pos fun e _ ↦ (P.prot e).prob_pos)]
/-- **Proposition 12, part 3**. -/
theorem condTeleportProb_eq_cycleWeight_div_sum {E_split : Set CG.graph.arcSet}
    (hsplit : IsValidSplitSet CG.graph E_split) (P : TeleProtocolChoice CM E_split)
    (x : CM.JointOutcome) :
    condTeleportProb CM hsplit P x =
      CM.cycleWeight x / ∑ x' : CM.JointOutcome, CM.cycleWeight x' := by
  have : Finite CG.graph.arcSet := Set.toFinite _; have : Finite E_split := Set.toFinite _
  let _ : Fintype E_split := Fintype.ofFinite E_split
  rw [condTeleportProb_def, jointSuccessProb_eq_prod_prob_mul_cycleWeight CM hsplit P x,
    successProb_eq_prod_prob_mul_sum_cycleWeight CM hsplit P,
    mul_div_mul_left _ _ (prod_pos fun e _ ↦ (P.prot e).prob_pos).ne']
/-- **Proposition 9**. -/
theorem condTeleportProb_eq_condTeleportProb {E₁ E₂ : Set CG.graph.arcSet}
    (h₁ : IsValidSplitSet CG.graph E₁) (h₂ : IsValidSplitSet CG.graph E₂)
    (P₁ : TeleProtocolChoice CM E₁) (P₂ : TeleProtocolChoice CM E₂) (x : CM.JointOutcome) :
    condTeleportProb CM h₁ P₁ x = condTeleportProb CM h₂ P₂ x :=
  (condTeleportProb_eq_cycleWeight_div_sum CM h₁ P₁ x).trans
    (condTeleportProb_eq_cycleWeight_div_sum CM h₂ P₂ x).symm
/-- **Proposition 9 (consistency invariance)**. -/
theorem successProb_pos_iff_successProb_pos {E₁ E₂ : Set CG.graph.arcSet}
    (h₁ : IsValidSplitSet CG.graph E₁) (h₂ : IsValidSplitSet CG.graph E₂)
    (P₁ : TeleProtocolChoice CM E₁) (P₂ : TeleProtocolChoice CM E₂) :
    0 < successProb CM h₁ P₁ ↔ 0 < successProb CM h₂ P₂ :=
  (successProb_pos_iff_sum_cycleWeight_pos CM h₁ P₁).trans
    (successProb_pos_iff_sum_cycleWeight_pos CM h₂ P₂).symm
end Props9And12
namespace CausalModel
variable (CM : CausalModel CG) [Fintype CG.observed] [DecidableEq CG.observed]
/-- Consistency predicate:
$0 < \sum_x \mathrm{selfcycle}(\mathcal{C}_x)$. -/
def IsConsistent : Prop := 0 < ∑ x : CM.JointOutcome, CM.cycleWeight x
lemma isConsistent_def : CM.IsConsistent = (0 < ∑ x : CM.JointOutcome, CM.cycleWeight x) := rfl
@[simp, grind =] theorem isConsistent_iff :
    CM.IsConsistent ↔ 0 < ∑ x : CM.JointOutcome, CM.cycleWeight x := .rfl
/-- **Corollary 14 (consistency part)**.
-/
theorem isConsistent_iff_successProb_pos {E_split : Set CG.graph.arcSet}
    (hsplit : IsValidSplitSet CG.graph E_split) (P : TeleProtocolChoice CM E_split) :
    CM.IsConsistent ↔ 0 < successProb CM hsplit P :=
  (successProb_pos_iff_sum_cycleWeight_pos CM hsplit P).symm
/-- General cyclic probability distribution $\mathrm{Pr}(x)_G$. -/
noncomputable def cyclicProb (x : CM.JointOutcome) : ℝ :=
  CM.cycleWeight x / ∑ x' : CM.JointOutcome, CM.cycleWeight x'
lemma cyclicProb_def (x : CM.JointOutcome) :
    CM.cyclicProb x = CM.cycleWeight x / ∑ x' : CM.JointOutcome, CM.cycleWeight x' := rfl
theorem cyclicProb_nonneg (x : CM.JointOutcome) : 0 ≤ CM.cyclicProb x :=
  div_nonneg (CM.cycleWeight_nonneg x) (Finset.sum_nonneg fun x' _ ↦ CM.cycleWeight_nonneg x')
/-- **Corollary 14 (value part)**. -/
theorem cyclicProb_eq_condTeleportProb {E_split : Set CG.graph.arcSet}
    (hsplit : IsValidSplitSet CG.graph E_split) (P : TeleProtocolChoice CM E_split)
    (x : CM.JointOutcome) : CM.cyclicProb x = condTeleportProb CM hsplit P x :=
  (condTeleportProb_eq_cycleWeight_div_sum CM hsplit P x).symm
/-- Open-wire self-cycle ratio formula for `CM.cyclicProb`. -/
theorem cyclicProb_eq_selfCycle_openDagCPMap_div {E_split : Set CG.graph.arcSet}
    (hsplit : IsValidSplitSet CG.graph E_split) (x : CM.JointOutcome) :
    CM.cyclicProb x = (selfCycle (CM.openDagCPMap hsplit x).toLinearMap).re /
      ∑ x' : CM.JointOutcome, (selfCycle (CM.openDagCPMap hsplit x').toLinearMap).re := by
  simp_rw [CM.re_selfCycle_openDagCPMap_eq_cycleWeight hsplit]; rfl
/-- When `CM.IsConsistent`, `CM.cyclicProb` is a normalized probability distribution. -/
theorem isProbDist_cyclicProb (hcons : CM.IsConsistent) :
    ProbabilityTheory.IsProbDist CM.cyclicProb := by
  rw [ProbabilityTheory.isProbDist_iff]; refine ⟨CM.cyclicProb_nonneg, ?_⟩
  simp_rw [cyclicProb_def, ← Finset.sum_div]; exact div_self hcons.ne'
section AcyclicAgreement
omit [Fintype CG.observed] [DecidableEq CG.observed] in
/-- **Acyclic self-cycle agreement**. -/
theorem cycleWeight_eq_acyclicProb (hG : CG.graph.IsAcyclic) (x : CM.JointOutcome) :
    CM.cycleWeight x = CM.acyclicProb hG x := by
  rw [cycleWeight_def, CM.acyclicProb_def, CM.selfCycle_maxOpenCPMap_eq x,
    CM.acyclicProbC_eq_sum_prod hG x]
theorem sum_cycleWeight_eq_one_of_isAcyclic (hG : CG.graph.IsAcyclic) :
    ∑ x : CM.JointOutcome, CM.cycleWeight x = 1 := by
  simp_rw [CM.cycleWeight_eq_acyclicProb hG]; exact CM.sum_acyclicProb_eq_one hG
theorem isConsistent_of_isAcyclic (hG : CG.graph.IsAcyclic) : CM.IsConsistent :=
  CM.isConsistent_iff.mpr ((CM.sum_cycleWeight_eq_one_of_isAcyclic hG).symm ▸ zero_lt_one)
theorem cyclicProb_eq_acyclicProb_apply (hG : CG.graph.IsAcyclic) (x : CM.JointOutcome) :
    CM.cyclicProb x = CM.acyclicProb hG x := by
  rw [cyclicProb_def, CM.sum_cycleWeight_eq_one_of_isAcyclic hG, div_one,
    CM.cycleWeight_eq_acyclicProb hG x]
/-- On an acyclic causal graph, `CM.cyclicProb` coincides with `CM.acyclicProb hG`. -/
theorem cyclicProb_eq_acyclicProb (hG : CG.graph.IsAcyclic) : CM.cyclicProb = CM.acyclicProb hG :=
  funext (CM.cyclicProb_eq_acyclicProb_apply hG)
end AcyclicAgreement
/-- **Definition 17**: probabilistic Markovianity of a causal model. -/
def IsProbabilisticallyMarkov : Prop :=
  CM.IsConsistent ∧ ∀ x : CM.JointOutcome,
    CM.cyclicProb x = (selfCycle (CM.maxOpenCPMap x).toLinearMap).re
lemma isProbabilisticallyMarkov_def :
    CM.IsProbabilisticallyMarkov = (CM.IsConsistent ∧ ∀ x : CM.JointOutcome,
      CM.cyclicProb x = (selfCycle (CM.maxOpenCPMap x).toLinearMap).re) := rfl
@[simp, grind =] theorem isProbabilisticallyMarkov_iff :
    CM.IsProbabilisticallyMarkov ↔ CM.IsConsistent ∧ ∀ x : CM.JointOutcome,
      CM.cyclicProb x = (selfCycle (CM.maxOpenCPMap x).toLinearMap).re := .rfl
/-- Characterization of `IsProbabilisticallyMarkov` by unit total cycle weight
(`gencyclic.tex:1444`). -/
theorem isProbabilisticallyMarkov_iff_sum_cycleWeight_eq_one :
    CM.IsProbabilisticallyMarkov ↔ ∑ x : CM.JointOutcome, CM.cycleWeight x = 1 := by
  refine ⟨fun ⟨hc, hm⟩ ↦ ?_, fun hs ↦ ⟨CM.isConsistent_iff.mpr (hs ▸ zero_lt_one),
      fun x ↦ by rw [cyclicProb_def, hs, div_one, cycleWeight_def]⟩⟩
  have h1 := (CM.isProbDist_cyclicProb hc).sum_eq_one
  simp_rw [hm, ← cycleWeight_def] at h1; exact h1
/-- Every causal model on an acyclic causal graph is probabilistically Markovian. -/
theorem isProbabilisticallyMarkov_of_isAcyclic (hG : CG.graph.IsAcyclic) :
    CM.IsProbabilisticallyMarkov :=
  CM.isProbabilisticallyMarkov_iff_sum_cycleWeight_eq_one.mpr
    (CM.sum_cycleWeight_eq_one_of_isAcyclic hG)
end CausalModel
end MainTheorems
end Papers.arxiv_2502_04168
