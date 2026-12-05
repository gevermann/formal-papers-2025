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
public import Papers.arxiv_2502_04168.AcyclicProb
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
/-!
# Acyclic Quantum and Classical Causal Graph Examples

Formalizes Section 3.2 of `arXiv:2502.04168v1` under
standard Lean axioms: quantum and classical prepare-and-measure
and Bell scenarios. Source discrepancies: none.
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
/-! ### 6. Examples of acyclic causal graphs (§3.2) -/
section AcyclicExamples
private lemma diag_eq_ofReal_re_of_nonneg {I : Type*} [Fintype I] {M : CStarMatrix I I ℂ}
    (hM : 0 ≤ M) (i : I) : M i i = ((M i i).re : ℂ) :=
  complex_eq_ofReal_re_of_nonneg ((CStarMatrix.nonneg_iff_posSemidef.mp hM).diag_nonneg (i := i))
private lemma decohere_univ_offDiag_eq_zero {V : Type*} [Fintype V] {CG : CausalGraph V}
    (CM : CausalModel CG) (hCl : CG.classicalEdges = Set.univ) (v : CG.unobserved)
    (ρ : EdgeOp CM.EdgeBasis (inEdges CG.graph v.1))
    {l l' : EdgeConfig CM.EdgeBasis (outEdges CG.graph v.1)} (hne : l ≠ l') :
    CM.unobsChannel v ρ l l' = 0 := by
  have h := congrArg (fun M ↦ M l l') (congrArg (fun Φ ↦ Φ ρ) (CM.unobs_decohere_all v))
  change decohereChannel (EdgeBasis := CM.EdgeBasis) (outEdges CG.graph v.1)
    (outClassicalEdges CG v.1) (CM.unobsChannel v ρ) l l' = CM.unobsChannel v ρ l l' at h
  rw [decohereChannel_apply, ite_eq_right (fun hall ↦
    hne (by ext e; exact hall e ⟨e.2, hCl ▸ Set.mem_univ _⟩))] at h; exact h.symm
private lemma isProbDist_povm_diag {I Ω : Type*} [Fintype I] [Fintype Ω] [DecidableEq I]
    (E : QuantumObservable I Ω) (idx : I) :
    ProbabilityTheory.IsProbDist (fun x ↦ (E x idx idx).re) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun x ↦ (Complex.nonneg_iff.mp ((CStarMatrix.nonneg_iff_posSemidef.mp
      (E.nonneg x)).diag_nonneg (i := idx))).1, ?_⟩
  simpa [CStarMatrix.sum_apply] using
    congrArg (fun M : CStarMatrix I I ℂ ↦ (M idx idx).re) E.sum_eq_one
private lemma stdBasis_eq_one_of_eq_empty {V : Type*} {D : Digraph V}
    {EdgeBasis : D.arcSet → Type*} {E' : Set D.arcSet} (hE : E' = ∅)
    (a a' : EdgeConfig EdgeBasis E') : CStarMatrix.stdBasis a a' = (1 : EdgeOp EdgeBasis E') := by
  have hu := (edgeConfigEqEquiv EdgeBasis hE).unique
  ext i j; rw [hu.uniq i, hu.uniq j, hu.uniq a, hu.uniq a']; simp
private lemma obsCPMap_one_apply_exog {V : Type*} [Fintype V] {CG : CausalGraph V}
    (CM : CausalModel CG) (v : CG.observed) (x : CM.ObsOutcome v)
    (b b' : EdgeConfig CM.EdgeBasis (outEdges CG.graph v.1)) :
    CM.obsCPMap v x 1 b b' =
      if CM.broadcastConfig v x = b ∧ CM.broadcastConfig v x = b' then (CM.exogObsProb v x : ℂ)
      else 0 := by
  rw [CausalModel.obsCPMap_apply, mul_one, CM.trace_obsPOVM_eq_ofReal_exogObsProb,
    CStarMatrix.smul_apply, smul_eq_mul, CStarMatrix.stdBasis_apply]; split_ifs <;> simp
private lemma obsCPMap_stdBasis_apply_sink {V : Type*} [Fintype V] {CG : CausalGraph V}
    (CM : CausalModel CG) (v : CG.observed) (hv : outEdges CG.graph v.1 = ∅) (x : CM.ObsOutcome v)
    (a a' : EdgeConfig CM.EdgeBasis (inEdges CG.graph v.1))
    (b b' : EdgeConfig CM.EdgeBasis (outEdges CG.graph v.1)) :
    CM.obsCPMap v x (CStarMatrix.stdBasis a a') b b' = CM.obsPOVM v x a' a := by
  have hu := (edgeConfigEqEquiv CM.EdgeBasis hv).unique
  rw [CausalModel.obsCPMap_apply, CStarMatrix.smul_apply, smul_eq_mul, CStarMatrix.stdBasis_apply,
    CStarMatrix.trace_mul_stdBasis, hu.uniq b, hu.uniq b', hu.uniq (CM.broadcastConfig v x)]; simp
/-! #### Prepare-and-measure scenarios -/
/-- Vertex set `{A, L, B}` of the 3-vertex prepare-and-measure causal graphs. -/
inductive PMVertex : Type | A | L | B deriving DecidableEq
instance instFintypePMVertex : Fintype PMVertex :=
  Fintype.ofEquiv (Fin 3) ⟨fun | 0 => .A | 1 => .L | 2 => .B, fun | .A => 0 | .L => 1 | .B => 2,
    fun i ↦ by fin_cases i <;> rfl, fun v ↦ by cases v <;> rfl⟩
/-- Underlying directed graph $A \to L \to B$. -/
def pmDigraph : Digraph PMVertex where Adj u v := (u = .A ∧ v = .L) ∨ (u = .L ∧ v = .B)
private lemma pmDigraph_isAcyclic : pmDigraph.IsAcyclic := by
  rw [Digraph.isAcyclic_iff_exists_linearOrder]
  let idx : PMVertex → Fin 3 := fun | .A => 0 | .L => 1 | .B => 2
  refine ⟨LinearOrder.lift' idx (fun u v h ↦ by cases u <;> cases v <;> simp_all [idx]), ?_⟩
  rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
/-- Directed arc $A \to L$ in `pmDigraph`. -/
def pmEdgeAL : pmDigraph.arcSet := ⟨(.A, .L), Or.inl ⟨rfl, rfl⟩⟩
/-- Directed arc $L \to B$ in `pmDigraph`. -/
def pmEdgeLB : pmDigraph.arcSet := ⟨(.L, .B), Or.inr ⟨rfl, rfl⟩⟩
private lemma pmArc_eq : ∀ e : pmDigraph.arcSet, e = pmEdgeAL ∨ e = pmEdgeLB
  | ⟨(_, _), .inl ⟨rfl, rfl⟩⟩ => .inl rfl
  | ⟨(_, _), .inr ⟨rfl, rfl⟩⟩ => .inr rfl
/-- Quantum prepare-and-measure causal graph $G_{\mathrm{q}}$. -/
abbrev pmQuantumGraph : CausalGraph PMVertex :=
  CausalGraph.ofSubsets pmDigraph {.A, .B} {pmEdgeAL} fun v hv e he ↦ by
    rcases pmArc_eq e with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all [pmEdgeAL, pmEdgeLB]
/-- Classical prepare-and-measure causal graph $G_{\mathrm{c}}$. -/
abbrev pmClassicalGraph : CausalGraph PMVertex :=
  CausalGraph.ofSubsets pmDigraph {.A, .B} Set.univ fun _ _ _ _ ↦ Set.mem_univ _
theorem pmQuantumGraph_isAcyclic : pmQuantumGraph.graph.IsAcyclic := pmDigraph_isAcyclic
theorem pmClassicalGraph_isAcyclic : pmClassicalGraph.graph.IsAcyclic := pmDigraph_isAcyclic
private lemma pm_in_iff (v : PMVertex) (e : pmDigraph.arcSet) :
    e ∈ inEdges pmDigraph v ↔ (e = pmEdgeAL ∧ v = .L) ∨ (e = pmEdgeLB ∧ v = .B) := by
  rcases pmArc_eq e with rfl | rfl <;> simp [pmEdgeAL, pmEdgeLB, Subtype.ext_iff, eq_comm]
private lemma pm_out_iff (v : PMVertex) (e : pmDigraph.arcSet) :
    e ∈ outEdges pmDigraph v ↔ (e = pmEdgeAL ∧ v = .A) ∨ (e = pmEdgeLB ∧ v = .L) := by
  rcases pmArc_eq e with rfl | rfl <;> simp [pmEdgeAL, pmEdgeLB, Subtype.ext_iff, eq_comm]
theorem pm_inEdges_A : inEdges pmDigraph .A = ∅ := by ext e; rw [pm_in_iff]; simp
theorem pm_outEdges_B : outEdges pmDigraph .B = ∅ := by ext e; rw [pm_out_iff]; simp
theorem pm_outEdges_A : outEdges pmDigraph .A = {pmEdgeAL} := by ext e; rw [pm_out_iff]; simp
theorem pm_inEdges_L : inEdges pmDigraph .L = {pmEdgeAL} := by ext e; rw [pm_in_iff]; simp
theorem pm_outEdges_L : outEdges pmDigraph .L = {pmEdgeLB} := by ext e; rw [pm_out_iff]; simp
theorem pm_inEdges_B : inEdges pmDigraph .B = {pmEdgeLB} := by ext e; rw [pm_in_iff]; simp
theorem pm_mem_A_obs : PMVertex.A ∈ ({.A, .B} : Set PMVertex) := by simp
theorem pm_mem_B_obs : PMVertex.B ∈ ({.A, .B} : Set PMVertex) := by simp
theorem pm_mem_L_unobs : PMVertex.L ∈ ({.A, .B} : Set PMVertex)ᶜ := by simp
private lemma pm_acyclicProbC_formula {Ec : Set pmDigraph.arcSet}
    {hout : ∀ v ∈ ({.A, .B} : Set PMVertex), outEdges pmDigraph v ⊆ Ec}
    (CM : CausalModel (CausalGraph.ofSubsets pmDigraph {.A, .B} Ec hout)) (x : CM.JointOutcome) :
    CM.acyclicProbC pmDigraph_isAcyclic x =
      (CM.exogObsProb ⟨.A, pm_mem_A_obs⟩ (x ⟨.A, pm_mem_A_obs⟩) : ℂ) *
        CStarMatrix.trace (CM.obsPOVM ⟨.B, pm_mem_B_obs⟩ (x ⟨.B, pm_mem_B_obs⟩) *
          reindexOp (edgeConfigEqEquiv CM.EdgeBasis (pm_outEdges_L.trans pm_inEdges_B.symm))
            (CM.unobsChannel ⟨.L, pm_mem_L_unobs⟩
              (reindexOp (edgeConfigEqEquiv CM.EdgeBasis (pm_outEdges_A.trans pm_inEdges_L.symm))
                (CStarMatrix.stdBasis
                  (CM.broadcastConfig ⟨.A, pm_mem_A_obs⟩ (x ⟨.A, pm_mem_A_obs⟩))
                  (CM.broadcastConfig ⟨.A, pm_mem_A_obs⟩ (x ⟨.A, pm_mem_A_obs⟩)))))) := by
  have hAL := pm_outEdges_A.trans pm_inEdges_L.symm
  have hLB := pm_outEdges_L.trans pm_inEdges_B.symm
  let eAL := edgeConfigEqEquiv CM.EdgeBasis hAL; let eLB := edgeConfigEqEquiv CM.EdgeBasis hLB
  let bA := CM.broadcastConfig ⟨.A, pm_mem_A_obs⟩ (x ⟨.A, pm_mem_A_obs⟩)
  have hU : outEdges pmDigraph .A ∪ outEdges pmDigraph .L = Set.univ := by
    ext e; rcases pmArc_eq e with rfl | rfl <;> simp [pmEdgeAL, pmEdgeLB]
  have hd : Disjoint _ _ := disjoint_outEdges (D := pmDigraph) (u := .A) (v := .L) (by decide)
  let eU := edgeConfigSplitEquiv CM.EdgeBasis hU hd
  have hR (s t) : (eU.symm (s, t)).restrict (Set.subset_univ _) = s ∧
      (eU.symm (s, t)).restrict (Set.subset_univ _) = eAL s ∧
      (eU.symm (s, t)).restrict (Set.subset_univ _) = t ∧
      (eU.symm (s, t)).restrict (Set.subset_univ _) = eLB t :=
    ⟨by ext e; exact edgeConfigSplitEquiv_symm_coord_left hU hd s t ⟨e.1, trivial⟩ e.2,
     by ext e; exact edgeConfigSplitEquiv_symm_coord_left hU hd s t ⟨e.1, trivial⟩
          (hAL.symm ▸ e.2),
     by ext e; exact edgeConfigSplitEquiv_symm_coord_right hU hd s t ⟨e.1, trivial⟩ e.2,
     by ext e; exact edgeConfigSplitEquiv_symm_coord_right hU hd s t ⟨e.1, trivial⟩
          (hLB.symm ▸ e.2)⟩
  have hterm (s t s' t') :
      ∏ v : PMVertex, CM.vertexCPMap x v
          (CStarMatrix.stdBasis ((eU.symm (s, t)).restrict (Set.subset_univ _))
            ((eU.symm (s', t')).restrict (Set.subset_univ _)))
          ((eU.symm (s, t)).restrict (Set.subset_univ _))
          ((eU.symm (s', t')).restrict (Set.subset_univ _)) =
      (if bA = s ∧ bA = s' then (CM.exogObsProb ⟨.A, pm_mem_A_obs⟩ (x ⟨.A, pm_mem_A_obs⟩) : ℂ)
        else 0) *
      (CM.unobsChannel ⟨.L, pm_mem_L_unobs⟩ (CStarMatrix.stdBasis (eAL s) (eAL s')) t t' *
        CM.obsPOVM ⟨.B, pm_mem_B_obs⟩ (x ⟨.B, pm_mem_B_obs⟩) (eLB t') (eLB t)) := by
    rw [show (Finset.univ : Finset PMVertex) = {.A, .L, .B} by ext v; cases v <;> simp,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      CM.vertexCPMap_of_mem_observed x pm_mem_A_obs,
      CM.vertexCPMap_of_mem_unobserved x pm_mem_L_unobs,
      CM.vertexCPMap_of_mem_observed x pm_mem_B_obs]
    obtain ⟨h1, h2, h3, h4⟩ := hR s t; obtain ⟨h1', h2', h3', h4'⟩ := hR s' t'
    rw [stdBasis_eq_one_of_eq_empty pm_inEdges_A, h1, h1', h2, h2', h3, h3', h4, h4',
      QuantumChannel.toCP_apply]
    exact congrArg₂ (· * ·) (obsCPMap_one_apply_exog CM ⟨.A, pm_mem_A_obs⟩ _ s s')
      (congrArg₂ (· * ·) rfl
        (obsCPMap_stdBasis_apply_sink CM ⟨.B, pm_mem_B_obs⟩ pm_outEdges_B _ (eLB t) (eLB t') _ _))
  rw [CausalModel.acyclicProbC_eq_sum_prod, sum_equiv_two eU, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, hterm]; rw [Finset.sum_eq_single bA]
  · trans ∑ t, ∑ t', (CM.exogObsProb ⟨.A, pm_mem_A_obs⟩ (x ⟨.A, pm_mem_A_obs⟩) : ℂ) *
      (CM.unobsChannel ⟨.L, pm_mem_L_unobs⟩ (CStarMatrix.stdBasis (eAL bA) (eAL bA)) t t' *
        CM.obsPOVM ⟨.B, pm_mem_B_obs⟩ (x ⟨.B, pm_mem_B_obs⟩) (eLB t') (eLB t))
    · refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [Finset.sum_eq_single bA]; · simp
      · exact fun _ _ hs' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hs']
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · simp_rw [← Finset.mul_sum]; congr 1
      rw [reindexOp_stdBasis, CStarMatrix.trace_def, Matrix.trace]
      simp only [Matrix.diag_apply, CStarMatrix.ofMatrix_symm_apply, CStarMatrix.mul_apply,
        reindexOp_apply]
      refine (Fintype.sum_equiv eLB _ _ fun _ ↦
        Fintype.sum_equiv eLB _ _ fun _ ↦ ?_).trans Finset.sum_comm
      dsimp only [eAL, eLB, bA]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; ring
  · exact fun _ _ hs ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hs]
  · exact fun h ↦ absurd (Finset.mem_univ _) h
/-- **Quantum prepare-and-measure probability formula**. -/
theorem acyclicProb_pmQuantumGraph (CM : CausalModel pmQuantumGraph) (x : CM.JointOutcome) :
    CM.acyclicProb pmQuantumGraph_isAcyclic x =
      CM.exogObsProb ⟨.A, pm_mem_A_obs⟩ (x ⟨.A, pm_mem_A_obs⟩) *
        (CStarMatrix.trace (CM.obsPOVM ⟨.B, pm_mem_B_obs⟩ (x ⟨.B, pm_mem_B_obs⟩) *
          reindexOp (edgeConfigEqEquiv CM.EdgeBasis (pm_outEdges_L.trans pm_inEdges_B.symm))
            (CM.unobsChannel ⟨.L, pm_mem_L_unobs⟩
              (reindexOp (edgeConfigEqEquiv CM.EdgeBasis (pm_outEdges_A.trans pm_inEdges_L.symm))
                (CStarMatrix.stdBasis
                  (CM.broadcastConfig ⟨.A, pm_mem_A_obs⟩ (x ⟨.A, pm_mem_A_obs⟩))
                  (CM.broadcastConfig ⟨.A, pm_mem_A_obs⟩ (x ⟨.A, pm_mem_A_obs⟩))))))).re := by
  rw [CausalModel.acyclicProb_def, pm_acyclicProbC_formula CM x, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
section PMClassical
variable (CM : CausalModel pmClassicalGraph)
/-- Classical transition probabilities $p_{l|a}^L$ at latent vertex `L`. -/
noncomputable def pmClassicalTransL (a : CM.ObsOutcome ⟨.A, pm_mem_A_obs⟩)
    (l : EdgeConfig CM.EdgeBasis (outEdges pmClassicalGraph.graph .L)) : ℝ :=
  (CM.unobsChannel ⟨.L, pm_mem_L_unobs⟩
    (reindexOp (edgeConfigEqEquiv CM.EdgeBasis (pm_outEdges_A.trans pm_inEdges_L.symm))
      (CStarMatrix.stdBasis (CM.broadcastConfig ⟨.A, pm_mem_A_obs⟩ a)
        (CM.broadcastConfig ⟨.A, pm_mem_A_obs⟩ a))) l l).re
/-- Classical measurement response probabilities $p_{b|l}^B$ at observed vertex `B`. -/
noncomputable def pmClassicalRespB
    (l : EdgeConfig CM.EdgeBasis (outEdges pmClassicalGraph.graph .L))
    (b : CM.ObsOutcome ⟨.B, pm_mem_B_obs⟩) : ℝ :=
  let eLB := edgeConfigEqEquiv CM.EdgeBasis (pm_outEdges_L.trans pm_inEdges_B.symm)
  (CM.obsPOVM ⟨.B, pm_mem_B_obs⟩ b (eLB l) (eLB l)).re
theorem isProbDist_pmClassicalTransL (a : CM.ObsOutcome ⟨.A, pm_mem_A_obs⟩) :
    ProbabilityTheory.IsProbDist (pmClassicalTransL CM a) := by
  let bL := edgeConfigEqEquiv CM.EdgeBasis (pm_outEdges_A.trans pm_inEdges_L.symm)
    (CM.broadcastConfig ⟨.A, pm_mem_A_obs⟩ a)
  have hρ := (CM.unobsChannel ⟨.L, pm_mem_L_unobs⟩).map_isDensityMatrix
    (CStarMatrix.isDensityMatrix_pure_stdBasis bL)
  rw [ProbabilityTheory.isProbDist_iff]; refine ⟨fun l ↦ ?_, ?_⟩
  · simpa [pmClassicalTransL, bL] using
      (Complex.nonneg_iff.mp (CStarMatrix.nonneg_iff_posSemidef.mp hρ.nonneg).diag_nonneg).1
  · have htr := congrArg Complex.re hρ.trace_eq_one
    rw [CStarMatrix.trace_def, Matrix.trace, Complex.re_sum, Complex.one_re] at htr
    simpa [pmClassicalTransL, bL] using htr
theorem isProbDist_pmClassicalRespB
    (l : EdgeConfig CM.EdgeBasis (outEdges pmClassicalGraph.graph .L)) :
    ProbabilityTheory.IsProbDist (pmClassicalRespB CM l) :=
  isProbDist_povm_diag (CM.obsPOVM ⟨.B, pm_mem_B_obs⟩)
    (edgeConfigEqEquiv CM.EdgeBasis (pm_outEdges_L.trans pm_inEdges_B.symm) l)
/-- **Classical prepare-and-measure Markov-chain factorization** (`gencyclic.tex:495-498`). -/
theorem acyclicProb_pmClassicalGraph (x : CM.JointOutcome) :
    CM.acyclicProb pmClassicalGraph_isAcyclic x =
      CM.exogObsProb ⟨.A, pm_mem_A_obs⟩ (x ⟨.A, pm_mem_A_obs⟩) *
        ∑ l : EdgeConfig CM.EdgeBasis (outEdges pmClassicalGraph.graph .L),
          pmClassicalTransL CM (x ⟨.A, pm_mem_A_obs⟩) l *
            pmClassicalRespB CM l (x ⟨.B, pm_mem_B_obs⟩) := by
  let a := x ⟨.A, pm_mem_A_obs⟩; let b := x ⟨.B, pm_mem_B_obs⟩
  let eAL := edgeConfigEqEquiv CM.EdgeBasis (pm_outEdges_A.trans pm_inEdges_L.symm)
  let eLB := edgeConfigEqEquiv CM.EdgeBasis (pm_outEdges_L.trans pm_inEdges_B.symm)
  let bL := eAL (CM.broadcastConfig ⟨.A, pm_mem_A_obs⟩ a)
  let ρ := CM.unobsChannel ⟨.L, pm_mem_L_unobs⟩ (CStarMatrix.stdBasis bL bL)
  have hρ_nn : 0 ≤ ρ := (CM.unobsChannel ⟨.L, pm_mem_L_unobs⟩).map_nonneg
    (CStarMatrix.stdBasis_diag_nonneg bL)
  rw [CausalModel.acyclicProb_def, pm_acyclicProbC_formula CM x, reindexOp_stdBasis,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1; rw [CStarMatrix.trace_def, Matrix.trace]
  simp only [Matrix.diag_apply, CStarMatrix.ofMatrix_symm_apply, CStarMatrix.mul_apply,
    reindexOp_apply]
  have htr : (∑ i, ∑ j, CM.obsPOVM ⟨.B, pm_mem_B_obs⟩ b i j * ρ (eLB.symm j) (eLB.symm i)) =
      ∑ l, (pmClassicalTransL CM a l : ℂ) * (pmClassicalRespB CM l b : ℂ) := by
    refine Fintype.sum_equiv eLB.symm _ _ fun i ↦ ?_; rw [Finset.sum_eq_single i]
    · rw [diag_eq_ofReal_re_of_nonneg hρ_nn (eLB.symm i),
        diag_eq_ofReal_re_of_nonneg ((CM.obsPOVM ⟨.B, pm_mem_B_obs⟩).nonneg b)]
      simp only [pmClassicalTransL, pmClassicalRespB, ρ, bL, eAL, eLB, reindexOp_stdBasis,
        Equiv.apply_symm_apply]; ring
    · intro j _ hji; dsimp only [ρ]
      rw [decohere_univ_offDiag_eq_zero CM rfl ⟨.L, pm_mem_L_unobs⟩ _
        (fun h ↦ hji (eLB.symm.injective h)), mul_zero]
    · exact fun hi ↦ absurd (Finset.mem_univ _) hi
  change (∑ i, ∑ j, CM.obsPOVM ⟨.B, pm_mem_B_obs⟩ b i j * ρ (eLB.symm j) (eLB.symm i)).re = _
  rw [htr]; simp [a, b]
end PMClassical
/-! #### Bell scenarios -/
/-- Vertex set `{X, Y, L, A, B}` of the 5-vertex Bell causal graphs. -/
inductive BellVertex : Type | X | Y | L | A | B deriving DecidableEq
instance instFintypeBellVertex : Fintype BellVertex :=
  Fintype.ofEquiv (Fin 5) ⟨fun | 0 => .X | 1 => .Y | 2 => .L | 3 => .A | 4 => .B,
    fun | .X => 0 | .Y => 1 | .L => 2 | .A => 3 | .B => 4,
    fun i ↦ by fin_cases i <;> rfl, fun v ↦ by cases v <;> rfl⟩
/-- Underlying directed graph of the Bell scenario: $X \to A$, $Y \to B$, $L \to A$, $L \to B$. -/
def bellDigraph : Digraph BellVertex where
  Adj u v := (u = .X ∧ v = .A) ∨ (u = .Y ∧ v = .B) ∨ (u = .L ∧ v = .A) ∨ (u = .L ∧ v = .B)
private lemma bellDigraph_isAcyclic : bellDigraph.IsAcyclic := by
  rw [Digraph.isAcyclic_iff_exists_linearOrder]
  let idx : BellVertex → Fin 5 := fun | .X => 0 | .Y => 1 | .L => 2 | .A => 3 | .B => 4
  refine ⟨LinearOrder.lift' idx (fun u v h ↦ by cases u <;> cases v <;> simp_all [idx]), ?_⟩
  rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
/-- Directed arc $X \to A$ in `bellDigraph`. -/
def bellEdgeXA : bellDigraph.arcSet := ⟨(.X, .A), Or.inl ⟨rfl, rfl⟩⟩
/-- Directed arc $Y \to B$ in `bellDigraph`. -/
def bellEdgeYB : bellDigraph.arcSet := ⟨(.Y, .B), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
/-- Directed arc $L \to A$ in `bellDigraph`. -/
def bellEdgeLA : bellDigraph.arcSet := ⟨(.L, .A), Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
/-- Directed arc $L \to B$ in `bellDigraph`. -/
def bellEdgeLB : bellDigraph.arcSet := ⟨(.L, .B), Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
private lemma bellArc_eq : ∀ e : bellDigraph.arcSet,
    e = bellEdgeXA ∨ e = bellEdgeYB ∨ e = bellEdgeLA ∨ e = bellEdgeLB
  | ⟨(_, _), .inl ⟨rfl, rfl⟩⟩ => .inl rfl
  | ⟨(_, _), .inr (.inl ⟨rfl, rfl⟩)⟩ => .inr (.inl rfl)
  | ⟨(_, _), .inr (.inr (.inl ⟨rfl, rfl⟩))⟩ => .inr (.inr (.inl rfl))
  | ⟨(_, _), .inr (.inr (.inr ⟨rfl, rfl⟩))⟩ => .inr (.inr (.inr rfl))
/-- Quantum Bell causal graph $G_{\mathrm{q}}$. -/
abbrev bellQuantumGraph : CausalGraph BellVertex :=
  CausalGraph.ofSubsets bellDigraph {.X, .Y, .A, .B} {bellEdgeXA, bellEdgeYB} fun v hv e he ↦ by
    rcases bellArc_eq e with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      simp_all [bellEdgeXA, bellEdgeYB, bellEdgeLA, bellEdgeLB]
/-- Classical Bell causal graph $G_{\mathrm{c}}$. -/
abbrev bellClassicalGraph : CausalGraph BellVertex :=
  CausalGraph.ofSubsets bellDigraph {.X, .Y, .A, .B} Set.univ fun _ _ _ _ ↦ Set.mem_univ _
theorem bellQuantumGraph_isAcyclic : bellQuantumGraph.graph.IsAcyclic := bellDigraph_isAcyclic
theorem bellClassicalGraph_isAcyclic : bellClassicalGraph.graph.IsAcyclic := bellDigraph_isAcyclic
private lemma bell_in_iff (v : BellVertex) (e : bellDigraph.arcSet) :
    e ∈ inEdges bellDigraph v ↔ ((e = bellEdgeXA ∨ e = bellEdgeLA) ∧ v = .A) ∨
      ((e = bellEdgeYB ∨ e = bellEdgeLB) ∧ v = .B) := by
  rcases bellArc_eq e with rfl | rfl | rfl | rfl <;>
    simp [bellEdgeXA, bellEdgeYB, bellEdgeLA, bellEdgeLB, Subtype.ext_iff, eq_comm]
private lemma bell_out_iff (v : BellVertex) (e : bellDigraph.arcSet) :
    e ∈ outEdges bellDigraph v ↔ (e = bellEdgeXA ∧ v = .X) ∨ (e = bellEdgeYB ∧ v = .Y) ∨
      ((e = bellEdgeLA ∨ e = bellEdgeLB) ∧ v = .L) := by
  rcases bellArc_eq e with rfl | rfl | rfl | rfl <;>
    simp [bellEdgeXA, bellEdgeYB, bellEdgeLA, bellEdgeLB, Subtype.ext_iff, eq_comm]
theorem bell_inEdges_X : inEdges bellDigraph .X = ∅ := by ext e; rw [bell_in_iff]; simp
theorem bell_inEdges_Y : inEdges bellDigraph .Y = ∅ := by ext e; rw [bell_in_iff]; simp
theorem bell_inEdges_L : inEdges bellDigraph .L = ∅ := by ext e; rw [bell_in_iff]; simp
theorem bell_outEdges_A : outEdges bellDigraph .A = ∅ := by ext e; rw [bell_out_iff]; simp
theorem bell_outEdges_B : outEdges bellDigraph .B = ∅ := by ext e; rw [bell_out_iff]; simp
theorem bell_outEdges_X : outEdges bellDigraph .X = {bellEdgeXA} := by
  ext e; rw [bell_out_iff]; simp
theorem bell_outEdges_Y : outEdges bellDigraph .Y = {bellEdgeYB} := by
  ext e; rw [bell_out_iff]; simp
theorem bell_outEdges_L : outEdges bellDigraph .L = {bellEdgeLA} ∪ {bellEdgeLB} := by
  ext e; rw [bell_out_iff]; simp [or_comm]
theorem bell_inEdges_A : inEdges bellDigraph .A = {bellEdgeXA} ∪ {bellEdgeLA} := by
  ext e; rw [bell_in_iff]; simp [or_comm]
theorem bell_inEdges_B : inEdges bellDigraph .B = {bellEdgeYB} ∪ {bellEdgeLB} := by
  ext e; rw [bell_in_iff]; simp [or_comm]
theorem bell_mem_X_obs : BellVertex.X ∈ ({.X, .Y, .A, .B} : Set BellVertex) := by simp
theorem bell_mem_Y_obs : BellVertex.Y ∈ ({.X, .Y, .A, .B} : Set BellVertex) := by simp
theorem bell_mem_A_obs : BellVertex.A ∈ ({.X, .Y, .A, .B} : Set BellVertex) := by simp
theorem bell_mem_B_obs : BellVertex.B ∈ ({.X, .Y, .A, .B} : Set BellVertex) := by simp
theorem bell_mem_L_unobs : BellVertex.L ∈ ({.X, .Y, .A, .B} : Set BellVertex)ᶜ := by simp
section BellEquivs
variable (EdgeBasis : bellDigraph.arcSet → Type*)
/-- Canonical basis equivalence splitting `outEdges bellDigraph .L`. -/
noncomputable def bellOutLEquiv :
    EdgeConfig EdgeBasis (outEdges bellDigraph .L) ≃ EdgeBasis bellEdgeLA × EdgeBasis bellEdgeLB :=
  (edgeConfigSplitEquiv EdgeBasis bell_outEdges_L.symm
    (Set.disjoint_singleton.mpr (by simp [bellEdgeLA, bellEdgeLB, Subtype.ext_iff]))).trans
    ((edgeConfigSingletonEquiv EdgeBasis bellEdgeLA).prodCongr
      (edgeConfigSingletonEquiv EdgeBasis bellEdgeLB))
/-- Canonical basis equivalence splitting `inEdges bellDigraph .A`. -/
noncomputable def bellInAEquiv :
    EdgeConfig EdgeBasis (inEdges bellDigraph .A) ≃ EdgeBasis bellEdgeXA × EdgeBasis bellEdgeLA :=
  (edgeConfigSplitEquiv EdgeBasis bell_inEdges_A.symm
    (Set.disjoint_singleton.mpr (by simp [bellEdgeXA, bellEdgeLA, Subtype.ext_iff]))).trans
    ((edgeConfigSingletonEquiv EdgeBasis bellEdgeXA).prodCongr
      (edgeConfigSingletonEquiv EdgeBasis bellEdgeLA))
/-- Canonical basis equivalence splitting `inEdges bellDigraph .B`. -/
noncomputable def bellInBEquiv :
    EdgeConfig EdgeBasis (inEdges bellDigraph .B) ≃ EdgeBasis bellEdgeYB × EdgeBasis bellEdgeLB :=
  (edgeConfigSplitEquiv EdgeBasis bell_inEdges_B.symm
    (Set.disjoint_singleton.mpr (by simp [bellEdgeYB, bellEdgeLB, Subtype.ext_iff]))).trans
    ((edgeConfigSingletonEquiv EdgeBasis bellEdgeYB).prodCongr
      (edgeConfigSingletonEquiv EdgeBasis bellEdgeLB))
end BellEquivs
/-- Conditional POVM effect $E_{a|x}^A$ on `bellEdgeLA` in `bellQuantumGraph`. -/
noncomputable def bellCondPOVMA (CM : CausalModel bellQuantumGraph)
    (xVal : CM.ObsOutcome ⟨.X, bell_mem_X_obs⟩) (aVal : CM.ObsOutcome ⟨.A, bell_mem_A_obs⟩) :
    CStarMatrix (CM.EdgeBasis bellEdgeLA) (CM.EdgeBasis bellEdgeLA) ℂ :=
  let xb := CM.obsEdgeBasisEquiv ⟨.X, bell_mem_X_obs⟩ bellEdgeXA rfl xVal
  CStarMatrix.ofMatrix (Matrix.of fun l₁ l₁' ↦ CM.obsPOVM ⟨.A, bell_mem_A_obs⟩ aVal
    ((bellInAEquiv CM.EdgeBasis).symm (xb, l₁)) ((bellInAEquiv CM.EdgeBasis).symm (xb, l₁')))
/-- Conditional POVM effect $E_{b|y}^B$ on `bellEdgeLB` in `bellQuantumGraph`. -/
noncomputable def bellCondPOVMB (CM : CausalModel bellQuantumGraph)
    (yVal : CM.ObsOutcome ⟨.Y, bell_mem_Y_obs⟩) (bVal : CM.ObsOutcome ⟨.B, bell_mem_B_obs⟩) :
    CStarMatrix (CM.EdgeBasis bellEdgeLB) (CM.EdgeBasis bellEdgeLB) ℂ :=
  let yb := CM.obsEdgeBasisEquiv ⟨.Y, bell_mem_Y_obs⟩ bellEdgeYB rfl yVal
  CStarMatrix.ofMatrix (Matrix.of fun l₂ l₂' ↦ CM.obsPOVM ⟨.B, bell_mem_B_obs⟩ bVal
    ((bellInBEquiv CM.EdgeBasis).symm (yb, l₂)) ((bellInBEquiv CM.EdgeBasis).symm (yb, l₂')))
private lemma bell_acyclicProbC_formula {Ec : Set bellDigraph.arcSet}
    {hout : ∀ v ∈ ({.X, .Y, .A, .B} : Set BellVertex), outEdges bellDigraph v ⊆ Ec}
    (CM : CausalModel (CausalGraph.ofSubsets bellDigraph {.X, .Y, .A, .B} Ec hout))
    (ev : CM.JointOutcome) :
    let xb := CM.obsEdgeBasisEquiv ⟨.X, bell_mem_X_obs⟩ bellEdgeXA rfl (ev ⟨.X, bell_mem_X_obs⟩)
    let yb := CM.obsEdgeBasisEquiv ⟨.Y, bell_mem_Y_obs⟩ bellEdgeYB rfl (ev ⟨.Y, bell_mem_Y_obs⟩)
    CM.acyclicProbC bellDigraph_isAcyclic ev =
      (CM.exogObsProb ⟨.X, bell_mem_X_obs⟩ (ev ⟨.X, bell_mem_X_obs⟩) : ℂ) *
        (CM.exogObsProb ⟨.Y, bell_mem_Y_obs⟩ (ev ⟨.Y, bell_mem_Y_obs⟩) : ℂ) *
          ∑ l₁, ∑ l₂, ∑ l₁', ∑ l₂',
            CM.obsPOVM ⟨.A, bell_mem_A_obs⟩ (ev ⟨.A, bell_mem_A_obs⟩)
                ((bellInAEquiv CM.EdgeBasis).symm (xb, l₁'))
                ((bellInAEquiv CM.EdgeBasis).symm (xb, l₁)) *
              CM.obsPOVM ⟨.B, bell_mem_B_obs⟩ (ev ⟨.B, bell_mem_B_obs⟩)
                ((bellInBEquiv CM.EdgeBasis).symm (yb, l₂'))
                ((bellInBEquiv CM.EdgeBasis).symm (yb, l₂)) *
                CM.exogUnobsState ⟨.L, bell_mem_L_unobs⟩
                  ((bellOutLEquiv CM.EdgeBasis).symm (l₁, l₂))
                  ((bellOutLEquiv CM.EdgeBasis).symm (l₁', l₂')) := by
  dsimp only
  let xb := CM.obsEdgeBasisEquiv ⟨.X, bell_mem_X_obs⟩ bellEdgeXA rfl (ev ⟨.X, bell_mem_X_obs⟩)
  let yb := CM.obsEdgeBasisEquiv ⟨.Y, bell_mem_Y_obs⟩ bellEdgeYB rfl (ev ⟨.Y, bell_mem_Y_obs⟩)
  let eL := bellOutLEquiv CM.EdgeBasis
  let eA := bellInAEquiv CM.EdgeBasis; let eB := bellInBEquiv CM.EdgeBasis
  have hU12 : (outEdges bellDigraph .X ∪ outEdges bellDigraph .Y) ∪ outEdges bellDigraph .L =
      Set.univ := by
    ext e; rcases bellArc_eq e with rfl | rfl | rfl | rfl <;>
      simp [bellEdgeXA, bellEdgeYB, bellEdgeLA, bellEdgeLB]
  have hdXY_L : Disjoint (outEdges bellDigraph .X ∪ outEdges bellDigraph .Y)
      (outEdges bellDigraph .L) :=
    Set.disjoint_union_left.mpr ⟨disjoint_outEdges (by decide), disjoint_outEdges (by decide)⟩
  let eXY := (edgeConfigUnionEquiv CM.EdgeBasis (disjoint_outEdges (by decide))).trans
    (((edgeConfigEqEquiv CM.EdgeBasis bell_outEdges_X).trans
        (edgeConfigSingletonEquiv CM.EdgeBasis bellEdgeXA)).prodCongr
      ((edgeConfigEqEquiv CM.EdgeBasis bell_outEdges_Y).trans
        (edgeConfigSingletonEquiv CM.EdgeBasis bellEdgeYB)))
  let eU := (edgeConfigSplitEquiv CM.EdgeBasis hU12 hdXY_L).trans (eXY.prodCongr eL)
  have hrestL (p : _) : (eU.symm p).restrict (Set.subset_univ _) = eL.symm p.2 :=
    eL.injective ((congrArg Prod.snd (eU.apply_symm_apply p)).trans (eL.apply_symm_apply p.2).symm)
  have hrestA (p : _) : (eU.symm p).restrict (Set.subset_univ _) = eA.symm (p.1.1, p.2.1) := by
    apply eA.injective; rw [eA.apply_symm_apply]
    exact Prod.ext (congrArg (·.1.1) (eU.apply_symm_apply p))
      (congrArg (·.2.1) (eU.apply_symm_apply p))
  have hrestB (p : _) : (eU.symm p).restrict (Set.subset_univ _) = eB.symm (p.1.2, p.2.2) := by
    apply eB.injective; rw [eB.apply_symm_apply]
    exact Prod.ext (congrArg (·.1.2) (eU.apply_symm_apply p))
      (congrArg (·.2.2) (eU.apply_symm_apply p))
  have hrestX_eq (p : _) :
      CM.broadcastConfig ⟨.X, bell_mem_X_obs⟩ (ev ⟨.X, bell_mem_X_obs⟩) =
        (eU.symm p).restrict (Set.subset_univ _) ↔ xb = p.1.1 :=
    ⟨fun h ↦ (congrArg (·.coord ⟨bellEdgeXA, rfl⟩) h).trans
        (congrArg (·.1.1) (eU.apply_symm_apply p)),
      fun h ↦ by ext ⟨e, he⟩; obtain rfl := Set.mem_singleton_iff.mp (bell_outEdges_X ▸ he)
                 exact h.trans (congrArg (·.1.1) (eU.apply_symm_apply p)).symm⟩
  have hrestY_eq (p : _) :
      CM.broadcastConfig ⟨.Y, bell_mem_Y_obs⟩ (ev ⟨.Y, bell_mem_Y_obs⟩) =
        (eU.symm p).restrict (Set.subset_univ _) ↔ yb = p.1.2 :=
    ⟨fun h ↦ (congrArg (·.coord ⟨bellEdgeYB, rfl⟩) h).trans
        (congrArg (·.1.2) (eU.apply_symm_apply p)),
      fun h ↦ by ext ⟨e, he⟩; obtain rfl := Set.mem_singleton_iff.mp (bell_outEdges_Y ▸ he)
                 exact h.trans (congrArg (·.1.2) (eU.apply_symm_apply p)).symm⟩
  have hterm (p p') :
      ∏ v : BellVertex, CM.vertexCPMap ev v
          (CStarMatrix.stdBasis ((eU.symm p).restrict (Set.subset_univ _))
            ((eU.symm p').restrict (Set.subset_univ _)))
          ((eU.symm p).restrict (Set.subset_univ _)) ((eU.symm p').restrict (Set.subset_univ _)) =
      (if p.1 = (xb, yb) ∧ p'.1 = (xb, yb) then
        (CM.exogObsProb ⟨.X, bell_mem_X_obs⟩ (ev ⟨.X, bell_mem_X_obs⟩) : ℂ) *
          (CM.exogObsProb ⟨.Y, bell_mem_Y_obs⟩ (ev ⟨.Y, bell_mem_Y_obs⟩) : ℂ) *
          (CM.obsPOVM ⟨.A, bell_mem_A_obs⟩ (ev ⟨.A, bell_mem_A_obs⟩)
              (eA.symm (p'.1.1, p'.2.1)) (eA.symm (p.1.1, p.2.1)) *
            CM.obsPOVM ⟨.B, bell_mem_B_obs⟩ (ev ⟨.B, bell_mem_B_obs⟩)
              (eB.symm (p'.1.2, p'.2.2)) (eB.symm (p.1.2, p.2.2)) *
            CM.exogUnobsState ⟨.L, bell_mem_L_unobs⟩ (eL.symm p.2) (eL.symm p'.2)) else 0) := by
    rw [show (Finset.univ : Finset BellVertex) = {.X, .Y, .L, .A, .B} by ext v; cases v <;> simp,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      CM.vertexCPMap_of_mem_observed ev bell_mem_X_obs,
      CM.vertexCPMap_of_mem_observed ev bell_mem_Y_obs,
      CM.vertexCPMap_of_mem_unobserved ev bell_mem_L_unobs,
      CM.vertexCPMap_of_mem_observed ev bell_mem_A_obs,
      CM.vertexCPMap_of_mem_observed ev bell_mem_B_obs]
    rw [stdBasis_eq_one_of_eq_empty bell_inEdges_X, stdBasis_eq_one_of_eq_empty bell_inEdges_Y,
      stdBasis_eq_one_of_eq_empty bell_inEdges_L, hrestL p, hrestL p', hrestA p, hrestA p',
      hrestB p, hrestB p', QuantumChannel.toCP_apply]
    have hX := obsCPMap_one_apply_exog CM ⟨.X, bell_mem_X_obs⟩ (ev ⟨.X, bell_mem_X_obs⟩)
      ((eU.symm p).restrict (Set.subset_univ _)) ((eU.symm p').restrict (Set.subset_univ _))
    simp only [hrestX_eq] at hX
    have hY := obsCPMap_one_apply_exog CM ⟨.Y, bell_mem_Y_obs⟩ (ev ⟨.Y, bell_mem_Y_obs⟩)
      ((eU.symm p).restrict (Set.subset_univ _)) ((eU.symm p').restrict (Set.subset_univ _))
    simp only [hrestY_eq] at hY
    have hA := obsCPMap_stdBasis_apply_sink CM ⟨.A, bell_mem_A_obs⟩ bell_outEdges_A
      (ev ⟨.A, bell_mem_A_obs⟩) (eA.symm (p.1.1, p.2.1)) (eA.symm (p'.1.1, p'.2.1))
      ((eU.symm p).restrict (Set.subset_univ _)) ((eU.symm p').restrict (Set.subset_univ _))
    have hB := obsCPMap_stdBasis_apply_sink CM ⟨.B, bell_mem_B_obs⟩ bell_outEdges_B
      (ev ⟨.B, bell_mem_B_obs⟩) (eB.symm (p.1.2, p.2.2)) (eB.symm (p'.1.2, p'.2.2))
      ((eU.symm p).restrict (Set.subset_univ _)) ((eU.symm p').restrict (Set.subset_univ _))
    have hiff : (xb = p.1.1 ∧ xb = p'.1.1) ∧ (yb = p.1.2 ∧ yb = p'.1.2) ↔
        p.1 = (xb, yb) ∧ p'.1 = (xb, yb) :=
      ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨Prod.ext h1.symm h3.symm, Prod.ext h2.symm h4.symm⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨(congrArg Prod.fst h1).symm, (congrArg Prod.fst h2).symm⟩,
          ⟨(congrArg Prod.snd h1).symm, (congrArg Prod.snd h2).symm⟩⟩⟩
    refine (congrArg₂ (· * ·) hX (congrArg₂ (· * ·) hY
      (congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) hA hB)))).trans ?_
    by_cases hXc : xb = p.1.1 ∧ xb = p'.1.1
    · by_cases hYc : yb = p.1.2 ∧ yb = p'.1.2
      · rw [ite_eq_left hXc, ite_eq_left hYc, ite_eq_left (hiff.mp ⟨hXc, hYc⟩),
          ← CausalModel.exogUnobsState_def]; ring
      · rw [ite_eq_right hYc, ite_eq_right (fun h ↦ hYc (hiff.mpr h).2)]; simp
    · rw [ite_eq_right hXc, ite_eq_right (fun h ↦ hXc (hiff.mpr h).1)]; simp
  rw [CausalModel.acyclicProbC_eq_sum_prod, sum_equiv_two eU]; simp_rw [hterm]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (xb, yb)]
  · rw [Fintype.sum_prod_type]; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (xb, yb)]
    · rw [Fintype.sum_prod_type]; simp only [and_self, ↓reduceIte]; rfl
    · exact fun _ _ hq' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hq']
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · exact fun _ _ hq ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hq]
  · exact fun h ↦ absurd (Finset.mem_univ _) h
/-- **Quantum Bell probability formula**. -/
theorem acyclicProb_bellQuantumGraph (CM : CausalModel bellQuantumGraph) (ev : CM.JointOutcome) :
    CM.acyclicProb bellQuantumGraph_isAcyclic ev =
      CM.exogObsProb ⟨.X, bell_mem_X_obs⟩ (ev ⟨.X, bell_mem_X_obs⟩) *
        CM.exogObsProb ⟨.Y, bell_mem_Y_obs⟩ (ev ⟨.Y, bell_mem_Y_obs⟩) *
          (CStarMatrix.trace (CStarMatrix.ofMatrix
              (CStarMatrix.ofMatrix.symm
                  (bellCondPOVMA CM (ev ⟨.X, bell_mem_X_obs⟩) (ev ⟨.A, bell_mem_A_obs⟩)) ⊗ₖ
                CStarMatrix.ofMatrix.symm
                  (bellCondPOVMB CM (ev ⟨.Y, bell_mem_Y_obs⟩) (ev ⟨.B, bell_mem_B_obs⟩))) *
            reindexOp (bellOutLEquiv CM.EdgeBasis)
              (CM.exogUnobsState ⟨.L, bell_mem_L_unobs⟩))).re := by
  rw [CausalModel.acyclicProb_def, bell_acyclicProbC_formula CM ev, ← Complex.ofReal_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1; apply congrArg Complex.re; symm; rw [CStarMatrix.trace_def, Matrix.trace]
  simp only [Matrix.diag_apply, CStarMatrix.ofMatrix_symm_apply, CStarMatrix.mul_apply,
    CStarMatrix.ofMatrix_apply, reindexOp_apply, bellCondPOVMA, bellCondPOVMB]
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; exact sum4_swap _
section BellClassical
variable (CM : CausalModel bellClassicalGraph)
/-- Classical Bell latent-source joint probability $p_{(l_1, l_2)}^L$. -/
noncomputable def bellClassicalSourceProb
    (l : CM.EdgeBasis bellEdgeLA × CM.EdgeBasis bellEdgeLB) : ℝ :=
  (CM.exogUnobsState ⟨.L, bell_mem_L_unobs⟩
    ((bellOutLEquiv CM.EdgeBasis).symm l) ((bellOutLEquiv CM.EdgeBasis).symm l)).re
/-- Classical Bell local response probability $p_{a|x, l_1}^A$ at `A`. -/
noncomputable def bellClassicalRespA (xVal : CM.ObsOutcome ⟨.X, bell_mem_X_obs⟩)
    (l₁ : CM.EdgeBasis bellEdgeLA) (aVal : CM.ObsOutcome ⟨.A, bell_mem_A_obs⟩) : ℝ :=
  let xb := CM.obsEdgeBasisEquiv ⟨.X, bell_mem_X_obs⟩ bellEdgeXA rfl xVal
  (CM.obsPOVM ⟨.A, bell_mem_A_obs⟩ aVal
    ((bellInAEquiv CM.EdgeBasis).symm (xb, l₁)) ((bellInAEquiv CM.EdgeBasis).symm (xb, l₁))).re
/-- Classical Bell local response probability $p_{b|y, l_2}^B$ at `B`. -/
noncomputable def bellClassicalRespB (yVal : CM.ObsOutcome ⟨.Y, bell_mem_Y_obs⟩)
    (l₂ : CM.EdgeBasis bellEdgeLB) (bVal : CM.ObsOutcome ⟨.B, bell_mem_B_obs⟩) : ℝ :=
  let yb := CM.obsEdgeBasisEquiv ⟨.Y, bell_mem_Y_obs⟩ bellEdgeYB rfl yVal
  (CM.obsPOVM ⟨.B, bell_mem_B_obs⟩ bVal
    ((bellInBEquiv CM.EdgeBasis).symm (yb, l₂)) ((bellInBEquiv CM.EdgeBasis).symm (yb, l₂))).re
theorem isProbDist_bellClassicalSourceProb :
    ProbabilityTheory.IsProbDist (bellClassicalSourceProb CM) := by
  have hρ := CM.isDensityMatrix_exogUnobsState ⟨.L, bell_mem_L_unobs⟩ bell_inEdges_L
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun l ↦ (Complex.nonneg_iff.mp ((CStarMatrix.nonneg_iff_posSemidef.mp
      hρ.nonneg).diag_nonneg (i := (bellOutLEquiv CM.EdgeBasis).symm l))).1, ?_⟩
  have htr := congrArg Complex.re hρ.trace_eq_one
  rw [CStarMatrix.trace_def, Matrix.trace, Complex.re_sum, Complex.one_re] at htr
  simpa [bellClassicalSourceProb] using (Equiv.sum_comp (bellOutLEquiv CM.EdgeBasis).symm
    (fun i ↦ (CM.exogUnobsState ⟨.L, bell_mem_L_unobs⟩ i i).re)).trans htr
theorem isProbDist_bellClassicalRespA (xVal : CM.ObsOutcome ⟨.X, bell_mem_X_obs⟩)
    (l₁ : CM.EdgeBasis bellEdgeLA) : ProbabilityTheory.IsProbDist (bellClassicalRespA CM xVal l₁) :=
  isProbDist_povm_diag (CM.obsPOVM ⟨.A, bell_mem_A_obs⟩)
    ((bellInAEquiv CM.EdgeBasis).symm
      (CM.obsEdgeBasisEquiv ⟨.X, bell_mem_X_obs⟩ bellEdgeXA rfl xVal, l₁))
theorem isProbDist_bellClassicalRespB (yVal : CM.ObsOutcome ⟨.Y, bell_mem_Y_obs⟩)
    (l₂ : CM.EdgeBasis bellEdgeLB) : ProbabilityTheory.IsProbDist (bellClassicalRespB CM yVal l₂) :=
  isProbDist_povm_diag (CM.obsPOVM ⟨.B, bell_mem_B_obs⟩)
    ((bellInBEquiv CM.EdgeBasis).symm
      (CM.obsEdgeBasisEquiv ⟨.Y, bell_mem_Y_obs⟩ bellEdgeYB rfl yVal, l₂))
/-- **Classical Bell local-hidden-variable factorization** (`gencyclic.tex:583-585`). -/
theorem acyclicProb_bellClassicalGraph (ev : CM.JointOutcome) :
    CM.acyclicProb bellClassicalGraph_isAcyclic ev =
      CM.exogObsProb ⟨.X, bell_mem_X_obs⟩ (ev ⟨.X, bell_mem_X_obs⟩) *
        CM.exogObsProb ⟨.Y, bell_mem_Y_obs⟩ (ev ⟨.Y, bell_mem_Y_obs⟩) *
          ∑ l₁ : CM.EdgeBasis bellEdgeLA, ∑ l₂ : CM.EdgeBasis bellEdgeLB,
            bellClassicalSourceProb CM (l₁, l₂) *
              bellClassicalRespA CM (ev ⟨.X, bell_mem_X_obs⟩) l₁ (ev ⟨.A, bell_mem_A_obs⟩) *
              bellClassicalRespB CM (ev ⟨.Y, bell_mem_Y_obs⟩) l₂ (ev ⟨.B, bell_mem_B_obs⟩) := by
  let aVal := ev ⟨.A, bell_mem_A_obs⟩; let bVal := ev ⟨.B, bell_mem_B_obs⟩
  let eL := bellOutLEquiv CM.EdgeBasis
  have hρ_nn := (CM.isDensityMatrix_exogUnobsState ⟨.L, bell_mem_L_unobs⟩ bell_inEdges_L).nonneg
  have hoff {p q} (h : p ≠ q) :
      CM.exogUnobsState ⟨.L, bell_mem_L_unobs⟩ (eL.symm p) (eL.symm q) = 0 :=
    decohere_univ_offDiag_eq_zero CM rfl ⟨.L, bell_mem_L_unobs⟩ 1 fun h' ↦ h (eL.symm.injective h')
  rw [CausalModel.acyclicProb_def, bell_acyclicProbC_formula CM ev, ← Complex.ofReal_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1; simp only [Complex.re_sum]
  refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ ?_
  rw [Finset.sum_eq_single l₁]
  · rw [Finset.sum_eq_single l₂]
    · rw [diag_eq_ofReal_re_of_nonneg hρ_nn,
        diag_eq_ofReal_re_of_nonneg ((CM.obsPOVM ⟨.A, bell_mem_A_obs⟩).nonneg aVal),
        diag_eq_ofReal_re_of_nonneg ((CM.obsPOVM ⟨.B, bell_mem_B_obs⟩).nonneg bVal)]
      simp only [bellClassicalSourceProb, bellClassicalRespA, bellClassicalRespB,
        ← Complex.ofReal_mul, Complex.ofReal_re]; ring
    · intro l₂' _ hl₂'
      rw [hoff (fun h ↦ hl₂' (congrArg Prod.snd h).symm), mul_zero, Complex.zero_re]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · intro l₁' _ hl₁'; refine Finset.sum_eq_zero fun l₂' _ ↦ ?_
    rw [hoff (fun h ↦ hl₁' (congrArg Prod.fst h).symm), mul_zero, Complex.zero_re]
  · exact fun h ↦ absurd (Finset.mem_univ _) h
end BellClassical
end AcyclicExamples

end Papers.arxiv_2502_04168
