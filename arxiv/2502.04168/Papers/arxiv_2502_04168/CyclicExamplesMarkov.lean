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
public import Papers.arxiv_2502_04168.CyclicProb
public import Papers.arxiv_2502_04168.DSeparation
import Mathlib.Tactic.TFAE
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
/-!
# Cyclic Causal Graph Examples, Probabilistic Markovianity, and Linearity

Formalizes Section 4.4 (`\label{sec:examples cyclic causal graphs}`, self-cycle and two-cycle
with classical inputs, loop-induced correlations, and prior shifts) and Section 6
(`\label{sec: quantum_Markov}`, Corollary 18, Bell / linear P-CTC criterion, and linearity) of
`arXiv:2502.04168v1` under standard Lean axioms. Source discrepancies: none.
-/
@[expose] public section
namespace Papers.arxiv_2502_04168
open scoped BigOperators ComplexOrder CStarAlgebra Kronecker MatrixOrder
open ProbabilityTheory QuantumInformation Relation
open CStarMatrix (ofMatrix stdBasis trace partialTraceRightCP ofMatrix_apply ofMatrix_symm_apply
  stdBasis_apply partialTraceRightCP_apply trace_stdBasis_mul trace_mul_stdBasis
  matrix_eq_sum_stdBasis)

/-! ### 0. POVM partial-trace instruments and classically controlled channels -/

section Helpers
private lemma selfCycle_eq_sum {I : Type*} [Fintype I] [DecidableEq I]
    (M : CStarMatrix I I ℂ →ₗ[ℂ] CStarMatrix I I ℂ) :
    selfCycle M = ∑ k : I, ∑ l : I, M (stdBasis k l) k l := rfl
private lemma selfCycle_sum {ι I : Type*} [Fintype I] [DecidableEq I] (s : Finset ι)
    (f : ι → CStarMatrix I I ℂ →ₗ[ℂ] CStarMatrix I I ℂ) :
    selfCycle (∑ i ∈ s, f i) = ∑ i ∈ s, selfCycle (f i) := by
  rw [selfCycle_eq_sum]; simp_rw [LinearMap.sum_apply, CStarMatrix.sum_apply]
  exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
private lemma selfCycle_comp_eq_sum {A D : Type*} [Fintype A] [DecidableEq A] [Fintype D]
    [DecidableEq D] (M₁ : CStarMatrix D D ℂ →ₗ[ℂ] CStarMatrix A A ℂ)
    (M₂ : CStarMatrix A A ℂ →ₗ[ℂ] CStarMatrix D D ℂ) : selfCycle (M₁.comp M₂) =
      ∑ a, ∑ a', ∑ d, ∑ d', M₂ (stdBasis a a') d d' * M₁ (stdBasis d d') a a' := by
  rw [selfCycle_eq_sum]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [LinearMap.comp_apply]; conv_lhs => rw [matrix_eq_sum_stdBasis (M₂ (stdBasis a a'))]
  simp only [map_sum, map_smul, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul]
private lemma isAcyclic_of_nat_rank {V : Type*} {D : Digraph V} (f : V → ℕ)
    (hf : ∀ {a b : V}, D.Adj a b → f a < f b) : D.IsAcyclic := fun v hv ↦ by
  have hlt : ∀ {a b : V}, TransGen D.Adj a b → f a < f b := fun h ↦ by
    induction h with | single h => exact hf h | tail _ h ih => exact ih.trans (hf h)
  exact Nat.lt_irrefl (f v) (hlt hv)
private lemma stdBasis_eq_one_of_eq_empty {V : Type*} {D : Digraph V} {EB : D.arcSet → Type*}
    {E' : Set D.arcSet} (hE : E' = ∅) (a a' : EdgeConfig EB E') :
    stdBasis a a' = (1 : EdgeOp EB E') := by
  have hu := (edgeConfigEqEquiv EB hE).unique; ext i j
  rw [hu.uniq i, hu.uniq j, hu.uniq a, hu.uniq a']; simp
private lemma obsCPMap_one_apply_exog {V : Type*} [Fintype V] {CG : CausalGraph V}
    (CM : CausalModel CG) (v : CG.observed) (x : CM.ObsOutcome v)
    (b b' : EdgeConfig CM.EdgeBasis (outEdges CG.graph v.1)) : CM.obsCPMap v x 1 b b' =
      if CM.broadcastConfig v x = b ∧ CM.broadcastConfig v x = b' then (CM.exogObsProb v x : ℂ)
      else 0 := by
  rw [CausalModel.obsCPMap_apply, mul_one, CM.trace_obsPOVM_eq_ofReal_exogObsProb,
    CStarMatrix.smul_apply, smul_eq_mul, stdBasis_apply]; split_ifs <;> ring
private lemma obsCPMap_stdBasis_apply_sink {V : Type*} [Fintype V] {CG : CausalGraph V}
    (CM : CausalModel CG) (v : CG.observed) (hv : outEdges CG.graph v.1 = ∅) (x : CM.ObsOutcome v)
    (a a' : EdgeConfig CM.EdgeBasis (inEdges CG.graph v.1))
    (b b' : EdgeConfig CM.EdgeBasis (outEdges CG.graph v.1)) :
    CM.obsCPMap v x (stdBasis a a') b b' = CM.obsPOVM v x a' a := by
  have hu := (edgeConfigEqEquiv CM.EdgeBasis hv).unique
  rw [CausalModel.obsCPMap_apply, CStarMatrix.smul_apply, smul_eq_mul, stdBasis_apply,
    trace_mul_stdBasis, hu.uniq b, hu.uniq b', hu.uniq (CM.broadcastConfig v x)]
  simp only [and_self, ↓reduceIte, mul_one]
private lemma sum_equiv_two {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : α → α → ℂ) :
    (∑ a, ∑ a', f a a') = ∑ b, ∑ b', f (e.symm b) (e.symm b') :=
  (Fintype.sum_equiv e _ (fun b ↦ ∑ a', f (e.symm b) a') fun _ ↦ by
    rw [e.symm_apply_apply]).trans (Finset.sum_congr rfl fun _ _ ↦
      Fintype.sum_equiv e _ _ fun _ ↦ by rw [e.symm_apply_apply])
private lemma sum8_factor {A D E F : Type} [Fintype A] [Fintype D] [Fintype E] [Fintype F]
    (u : A → A → D → D → E → E → ℂ) (v : A → A → D → D → F → F → ℂ) :
    (∑ a, ∑ e, ∑ d, ∑ f, ∑ a', ∑ e', ∑ d', ∑ f', u a a' d d' e e' * v a a' d d' f f') =
      ∑ a, ∑ a', ∑ d, ∑ d', (∑ e, ∑ e', u a a' d d' e e') * (∑ f, ∑ f', v a a' d d' f f') := by
  let e : (A × E × D × F) × (A × E × D × F) ≃ (A × A × D × D) × (E × E) × (F × F) :=
    ⟨fun p ↦ ((p.1.1, p.2.1, p.1.2.2.1, p.2.2.2.1), (p.1.2.1, p.2.2.1), (p.1.2.2.2, p.2.2.2.2)),
     fun q ↦ ((q.1.1, q.2.1.1, q.1.2.2.1, q.2.2.1), (q.1.2.1, q.2.1.2, q.1.2.2.2, q.2.2.2)),
     fun ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ ↦ rfl, fun ⟨⟨_, _, _, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl⟩
  have h := Fintype.sum_equiv e (fun p ↦ u p.1.1 p.2.1 p.1.2.2.1 p.2.2.2.1 p.1.2.1 p.2.2.1 *
    v p.1.1 p.2.1 p.1.2.2.1 p.2.2.2.1 p.1.2.2.2 p.2.2.2.2) (fun q ↦ u q.1.1 q.1.2.1 q.1.2.2.1
      q.1.2.2.2 q.2.1.1 q.2.1.2 * v q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2.2.1 q.2.2.2) fun _ ↦ rfl
  simp only [Fintype.sum_prod_type] at h; rw [h]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
/-- Right-unit equivalence `(α × Unit) ≃ α` pinned to `Unit : Type`. -/
def prodUnitEquiv (α : Type*) : α × Unit ≃ α := ⟨Prod.fst, (·, ()), fun ⟨_, ()⟩ ↦ rfl, fun _ ↦ rfl⟩
section POVMTrace
variable (Out : Type*) [Fintype Out] {E MOut : Type*} [Fintype E] [DecidableEq E]
  [Fintype MOut]
/-- Partial-trace effect map $X \mapsto \mathrm{Tr}_E[(I_{\mathrm{Out}} \otimes E_m)\,X]$. -/
noncomputable def povmPartialTraceRightCP (EM : QuantumObservable E MOut) (m : MOut) :
    CStarMatrix (Out × E) (Out × E) ℂ →CP CStarMatrix Out Out ℂ :=
  (reindexOpCP (prodUnitEquiv Out)).comp ((CompletelyPositiveMap.id _).kronecker
    (QuantumInstrument.measureAndPrepare EM (stdBasis () () : CStarMatrix Unit Unit ℂ)
      (CStarMatrix.isDensityMatrix_pure_stdBasis ()) m))
@[simp, grind =] theorem povmPartialTraceRightCP_apply (EM : QuantumObservable E MOut) (m : MOut)
    (X : CStarMatrix (Out × E) (Out × E) ℂ) (a a' : Out) :
    povmPartialTraceRightCP Out EM m X a a' = ∑ e₁ : E, ∑ e₂ : E, X (a, e₁) (a', e₂) * EM m e₂ e₁
      := by
  classical
  change CompletelyPositiveMap.kroneckerLinearMap (CompletelyPositiveMap.id _) _ X (a, ())
    (a', ()) = _
  rw [CompletelyPositiveMap.kroneckerLinearMap_apply,
    Fintype.sum_eq_single a fun _ h ↦ by simp [CompletelyPositiveMap.id_apply, stdBasis_apply, h],
    Fintype.sum_eq_single a' fun _ h ↦ by simp [CompletelyPositiveMap.id_apply, stdBasis_apply, h]]
  simp [QuantumInstrument.measureAndPrepare_apply, trace_stdBasis_mul, stdBasis_apply]
theorem sum_povmPartialTraceRightCP (EM : QuantumObservable E MOut) :
    CompletelyPositiveMap.sumCP Finset.univ (povmPartialTraceRightCP Out EM) =
      partialTraceRightCP Out E := by
  refine CompletelyPositiveMap.ext fun X ↦ ?_; ext a a'
  rw [CompletelyPositiveMap.sumCP_apply, CStarMatrix.sum_apply, partialTraceRightCP_apply]
  simp_rw [povmPartialTraceRightCP_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_comm.trans ?_
  simp_rw [← Finset.mul_sum]
  have hs (e₂) : (∑ m : MOut, EM m e₂ e₁) = if e₂ = e₁ then 1 else 0 := by
    simpa only [CStarMatrix.sum_apply, CStarMatrix.one_apply] using congrArg (· e₂ e₁) EM.sum_eq_one
  simp_rw [hs]; rw [Fintype.sum_eq_single e₁ fun _ h ↦ by simp [h]]; simp
end POVMTrace
/-- Reduced quantum channel $\mathrm{Tr}_E \circ \Phi$ (`gencyclic.tex:988, 1051-1052`). -/
noncomputable def reducedChannel {In Out E : Type*} [Fintype In] [Fintype Out] [Fintype E]
    (Φ : QuantumChannel In (Out × E)) : QuantumChannel In Out :=
  (QuantumChannel.partialTraceRight Out E).comp Φ
@[simp, grind =] theorem reducedChannel_apply {In Out E : Type*} [Fintype In] [Fintype Out]
    [Fintype E] (Φ : QuantumChannel In (Out × E)) (ρ : CStarMatrix In In ℂ) :
    reducedChannel Φ ρ = partialTraceRightCP Out E (Φ ρ) := rfl
section ChannelPOVM
variable {In Out E MOut : Type*} [Fintype In] [Fintype Out] [Fintype E] [DecidableEq E]
  [Fintype MOut]
/-- Outcome-conditioned CP map $\rho \mapsto \mathrm{Tr}_E[(I \otimes E_m)\,\Phi(\rho)]$. -/
noncomputable def channelPOVMMap (Φ : QuantumChannel In (Out × E))
    (EM : QuantumObservable E MOut) (m : MOut) : CStarMatrix In In ℂ →CP CStarMatrix Out Out ℂ :=
  (povmPartialTraceRightCP Out EM m).comp Φ.toCP
@[simp, grind =] theorem channelPOVMMap_apply (Φ : QuantumChannel In (Out × E))
    (EM : QuantumObservable E MOut) (m : MOut) (ρ : CStarMatrix In In ℂ) :
    channelPOVMMap Φ EM m ρ = povmPartialTraceRightCP Out EM m (Φ ρ) := rfl
theorem sum_channelPOVMMap (Φ : QuantumChannel In (Out × E)) (EM : QuantumObservable E MOut) :
    CompletelyPositiveMap.sumCP Finset.univ (channelPOVMMap Φ EM) = (reducedChannel Φ).toCP := by
  refine CompletelyPositiveMap.ext fun ρ ↦ ?_; rw [CompletelyPositiveMap.sumCP_apply]
  change (∑ m : MOut, povmPartialTraceRightCP Out EM m (Φ ρ)) = partialTraceRightCP Out E (Φ ρ)
  rw [← CompletelyPositiveMap.sumCP_apply, sum_povmPartialTraceRightCP]
end ChannelPOVM
/-- Slice Kraus operator $|d\rangle\langle (x, d)|$ for classical-to-quantum conditioning. -/
def sliceKraus {XOut In : Type*} [DecidableEq XOut] [DecidableEq In] (x : XOut) :
    CStarMatrix In (XOut × In) ℂ :=
  ofMatrix (Matrix.of fun d xd ↦ if xd = (x, d) then (1 : ℂ) else 0)
private lemma sliceKrausMap_apply {XOut In : Type*} [Fintype XOut] [DecidableEq XOut]
    [Fintype In] [DecidableEq In] (x : XOut) (ρ : CStarMatrix (XOut × In) (XOut × In) ℂ)
    (a b : In) : CStarMatrix.schrodingerKrausMap
      (fun _ : Unit ↦ sliceKraus (XOut := XOut) (In := In) x) ρ a b = ρ (x, a) (x, b) := by
  rw [CStarMatrix.schrodingerKrausMap_apply, Fintype.sum_unique, CStarMatrix.mul_apply,
    Fintype.sum_eq_single (x, b) (fun k hk ↦ by
      change ((sliceKraus (XOut := XOut) (In := In) x * ρ) a k) *
        (sliceKraus (XOut := XOut) (In := In) x).conjTranspose k b = 0
      rw [CStarMatrix.conjTranspose_apply, sliceKraus, ofMatrix_apply, Matrix.of_apply,
        ite_eq_right hk, star_zero, mul_zero]),
    CStarMatrix.mul_apply, Fintype.sum_eq_single (x, a) (fun l hl ↦ by
      change sliceKraus (XOut := XOut) (In := In) x a l * ρ l (x, b) = 0
      rw [sliceKraus, ofMatrix_apply, Matrix.of_apply, ite_eq_right hl, zero_mul])]
  rw [CStarMatrix.conjTranspose_apply]; simp [sliceKraus]
section Controlled
variable {XOut In Out : Type*} [Fintype XOut] [DecidableEq XOut] [Fintype In] [DecidableEq In]
  [Fintype Out]
/-- Classically controlled channel $\rho \mapsto \sum_x \mathcal{C}_x(\langle x|\rho|x\rangle)$
(`gencyclic.tex:1039`). -/
noncomputable def controlledChannel (C : XOut → QuantumChannel In Out) :
    QuantumChannel (XOut × In) Out :=
  let Φ := CompletelyPositiveMap.sumCP Finset.univ fun x ↦ (C x).toCP.comp
    (CStarMatrix.schrodingerKrausMap fun _ : Unit ↦ sliceKraus (XOut := XOut) (In := In) x)
  ⟨Φ, fun ρ ↦ by
    change CStarMatrix.trace (Φ ρ) = CStarMatrix.trace ρ
    rw [CompletelyPositiveMap.sumCP_apply, CStarMatrix.trace_sum]
    simp_rw [CompletelyPositiveMap.comp_apply, QuantumChannel.toCP_apply, (C _).trace_map,
      CStarMatrix.trace_def, Matrix.trace, Matrix.diag_apply, ofMatrix_symm_apply,
      sliceKrausMap_apply]
    exact (Fintype.sum_prod_type fun p : XOut × In ↦ ρ p p).symm⟩
@[simp] theorem controlledChannel_stdBasis (C : XOut → QuantumChannel In Out)
    (x₁ x₂ : XOut) (d₁ d₂ : In) : controlledChannel C (stdBasis (x₁, d₁) (x₂, d₂)) =
      if x₁ = x₂ then C x₁ (stdBasis d₁ d₂) else 0 := by
  change (CompletelyPositiveMap.sumCP Finset.univ fun x ↦ (C x).toCP.comp _) _ = _
  rw [CompletelyPositiveMap.sumCP_apply]; simp_rw [CompletelyPositiveMap.comp_apply]
  have hsl (x : XOut) : CStarMatrix.schrodingerKrausMap
      (fun _ : Unit ↦ sliceKraus (XOut := XOut) (In := In) x) (stdBasis (x₁, d₁) (x₂, d₂)) =
      if x₁ = x ∧ x₂ = x then stdBasis d₁ d₂ else 0 := by
    ext a b; rw [sliceKrausMap_apply, stdBasis_apply]
    by_cases hx : x₁ = x ∧ x₂ = x <;> simp [hx, stdBasis_apply]; tauto
  simp_rw [hsl]; by_cases hx : x₁ = x₂
  · subst hx; rw [Fintype.sum_eq_single x₁ fun _ h ↦ by simp [Ne.symm h]]; simp
  · rw [ite_eq_right hx]; exact Finset.sum_eq_zero fun _ _ ↦ by
      rw [ite_eq_right fun h ↦ hx (h.1.trans h.2.symm), map_zero]
end Controlled
end Helpers

/-! ### 1. Section 4.4 Example 1: The Self-Cycle Graph (`gencyclic.tex:951-995`) -/

section SelfCycleExample
/-- Vertex type `{L, M}` of the two-vertex self-cycle causal graph (`gencyclic.tex:955-961`). -/
inductive SelfCycleVertex : Type | L | M deriving DecidableEq
instance instFintypeSelfCycleVertex : Fintype SelfCycleVertex :=
  Fintype.ofEquiv Bool ⟨fun | false => .L | true => .M, fun | .L => false | .M => true,
    fun b ↦ by cases b <;> rfl, fun v ↦ by cases v <;> rfl⟩
/-- Directed graph with self-loop $L \to L$ and edge $L \to M$ (`gencyclic.tex:955-961`). -/
def selfCycleDigraph : Digraph SelfCycleVertex where
  Adj u v := (u = .L ∧ v = .L) ∨ (u = .L ∧ v = .M)
lemma selfCycleDigraph_def : selfCycleDigraph =
    ⟨fun u v : SelfCycleVertex ↦ (u = .L ∧ v = .L) ∨ (u = .L ∧ v = .M)⟩ := rfl
@[simp, grind =] theorem selfCycleDigraph_adj (u v : SelfCycleVertex) :
    selfCycleDigraph.Adj u v ↔ (u = .L ∧ v = .L) ∨ (u = .L ∧ v = .M) := .rfl
/-- Arc `(L, L)` of `selfCycleDigraph`. -/
abbrev selfCycleEdgeLL : selfCycleDigraph.arcSet := ⟨(.L, .L), .inl ⟨rfl, rfl⟩⟩
/-- Arc `(L, M)` of `selfCycleDigraph`. -/
abbrev selfCycleEdgeLM : selfCycleDigraph.arcSet := ⟨(.L, .M), .inr ⟨rfl, rfl⟩⟩
private lemma selfCycleArc_eq : ∀ e : selfCycleDigraph.arcSet,
    e = selfCycleEdgeLL ∨ e = selfCycleEdgeLM
  | ⟨(_, _), .inl ⟨rfl, rfl⟩⟩ => .inl rfl | ⟨(_, _), .inr ⟨rfl, rfl⟩⟩ => .inr rfl
theorem not_isAcyclic_selfCycleDigraph : ¬ selfCycleDigraph.IsAcyclic :=
  fun h ↦ h .L (.single (.inl ⟨rfl, rfl⟩))
theorem selfCycle_outEdges_M : outEdges selfCycleDigraph .M = ∅ := by
  ext e; rcases selfCycleArc_eq e with rfl | rfl <;> simp
theorem selfCycle_inEdges_L : inEdges selfCycleDigraph .L = {selfCycleEdgeLL} := by
  ext e; rcases selfCycleArc_eq e with rfl | rfl <;> simp [Subtype.ext_iff]
theorem selfCycle_inEdges_M : inEdges selfCycleDigraph .M = {selfCycleEdgeLM} := by
  ext e; rcases selfCycleArc_eq e with rfl | rfl <;> simp [Subtype.ext_iff]
theorem selfCycle_outEdges_L :
    outEdges selfCycleDigraph .L = {selfCycleEdgeLL} ∪ {selfCycleEdgeLM} := by
  ext e; rcases selfCycleArc_eq e with rfl | rfl <;> simp
theorem selfCycle_outEdges_L_eq_univ : outEdges selfCycleDigraph .L = Set.univ := by
  ext e; rcases selfCycleArc_eq e with rfl | rfl <;> simp
/-- Causal graph on `selfCycleDigraph` (`observed = {.M}`, `classicalEdges = ∅`). -/
abbrev selfCycleCausalGraph : CausalGraph SelfCycleVertex :=
  CausalGraph.ofSubsets selfCycleDigraph {.M} ∅ fun v hv ↦ by
    obtain rfl : v = .M := Set.mem_singleton_iff.mp hv; rw [selfCycle_outEdges_M]
theorem selfCycle_mem_M_obs : SelfCycleVertex.M ∈ selfCycleCausalGraph.observed := rfl
theorem selfCycle_mem_L_unobs : SelfCycleVertex.L ∈ selfCycleCausalGraph.unobserved := by
  change SelfCycleVertex.L ∉ ({.M} : Set SelfCycleVertex); simp
/-- Singleton split-edge set `{(L, L)}` cutting the self-loop (`gencyclic.tex:964-975`). -/
abbrev selfCycleSplitSet : Set selfCycleDigraph.arcSet := {selfCycleEdgeLL}
theorem isValidSplitSet_selfCycleSplitSet : IsValidSplitSet selfCycleDigraph selfCycleSplitSet := by
  rw [isValidSplitSet_iff]; refine isAcyclic_of_nat_rank (fun | .L => 0 | .M => 1) fun ⟨h, hns⟩ ↦ ?_
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [(hns rfl).elim, by decide]
/-- Hilbert-space basis family on `selfCycleDigraph` (`L → L` has `A`, `L → M` has `D`). -/
abbrev selfCycleEdgeBasis.{u} (A D : Type u) : selfCycleDigraph.arcSet → Type u
  | ⟨(_, .L), _⟩ => A | ⟨(_, .M), _⟩ => D
instance instFintypeSelfCycleEdgeBasis.{u} (A D : Type u) [Fintype A] [Fintype D] :
    ∀ e, Fintype (selfCycleEdgeBasis A D e) := fun ⟨⟨_, v⟩, _⟩ ↦ by cases v <;> infer_instance
instance instDecidableEqSelfCycleEdgeBasis.{u} (A D : Type u) [DecidableEq A] [DecidableEq D] :
    ∀ e, DecidableEq (selfCycleEdgeBasis A D e) := fun ⟨⟨_, v⟩, _⟩ ↦ by cases v <;> infer_instance
instance instNonemptySelfCycleEdgeBasis.{u} (A D : Type u) [Nonempty A] [Nonempty D] :
    ∀ e, Nonempty (selfCycleEdgeBasis A D e) := fun ⟨⟨_, v⟩, _⟩ ↦ by cases v <;> infer_instance
/-- Identification of incoming basis at `L` with `A`. -/
noncomputable def selfCycleInLEquiv.{u} (A D : Type u) :
    EdgeConfig (selfCycleEdgeBasis A D) (inEdges selfCycleDigraph .L) ≃ A :=
  (edgeConfigEqEquiv _ selfCycle_inEdges_L).trans (edgeConfigSingletonEquiv _ selfCycleEdgeLL)
/-- Identification of incoming basis at `M` with `D`. -/
noncomputable def selfCycleInMEquiv.{u} (A D : Type u) :
    EdgeConfig (selfCycleEdgeBasis A D) (inEdges selfCycleDigraph .M) ≃ D :=
  (edgeConfigEqEquiv _ selfCycle_inEdges_M).trans (edgeConfigSingletonEquiv _ selfCycleEdgeLM)
/-- Identification of outgoing basis at `L` with `A × D`. -/
noncomputable def selfCycleOutLEquiv.{u} (A D : Type u) :
    EdgeConfig (selfCycleEdgeBasis A D) (outEdges selfCycleDigraph .L) ≃ A × D :=
  (edgeConfigSplitEquiv _ selfCycle_outEdges_L.symm
    (Set.disjoint_singleton.mpr (by simp [Subtype.ext_iff]))).trans
    ((edgeConfigSingletonEquiv _ selfCycleEdgeLL).prodCongr
      (edgeConfigSingletonEquiv _ selfCycleEdgeLM))
section SelfCycleModelSec
universe u
variable {A D : Type u} {MOut : Type} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype MOut] [DecidableEq MOut] [Nonempty MOut]
  (CL : QuantumChannel A (A × D)) (EM : QuantumObservable D MOut)
/-- Genuine quantum causal model on `selfCycleCausalGraph` (`gencyclic.tex:977`). -/
noncomputable abbrev selfCycleCausalModel : CausalModel.{0, u, 0, 0} selfCycleCausalGraph where
  EdgeBasis := selfCycleEdgeBasis A D; ObsOutcome _ := MOut
  ClassicalOutcome e := False.elim e.2; classicalOutcomeFintype e := False.elim e.2
  classicalBasisEquiv e := False.elim e.2
  obsOutBasisEquiv | ⟨.M, _⟩, _, he => False.elim ((selfCycle_outEdges_M ▸ he : _ ∈ (∅ : Set _)))
                   | ⟨.L, hv⟩, _, _ => False.elim (selfCycle_mem_L_unobs hv)
  unobsChannel | ⟨.L, _⟩ => QuantumChannel.mk (reindexCP (selfCycleInLEquiv A D).symm
      (selfCycleOutLEquiv A D).symm CL.toCP) (isTracePreserving_reindexCP _ _ CL.isTracePreserving)
               | ⟨.M, hv⟩ => False.elim (hv selfCycle_mem_M_obs)
  unobs_decohere := fun _ ⟨_, ha⟩ ↦ False.elim ha.2
  obsPOVM | ⟨.M, _⟩ => let σ := selfCycleInMEquiv A D
            QuantumObservable.mk (fun m ↦ reindexOp σ.symm (EM m))
              (fun m ↦ (reindexOp_nonneg_iff σ.symm _).mpr (EM.nonneg m))
              (by rw [← map_sum, EM.sum_eq_one, reindexOp_one])
          | ⟨.L, hv⟩ => False.elim (selfCycle_mem_L_unobs hv)
/-- Complex self-cycle of `maxOpenCPMap` for `selfCycleCausalModel CL EM` (`gencyclic.tex:990`). -/
theorem selfCycle_maxOpenCPMap_selfCycleCausalModel
    (x : (selfCycleCausalModel CL EM).JointOutcome) :
    selfCycle ((selfCycleCausalModel CL EM).maxOpenCPMap x).toLinearMap =
      selfCycle (channelPOVMMap CL EM (x ⟨.M, selfCycle_mem_M_obs⟩)).toLinearMap := by
  let CM := selfCycleCausalModel CL EM; let m : MOut := x ⟨.M, selfCycle_mem_M_obs⟩
  let eOutL := selfCycleOutLEquiv A D; let eInL := selfCycleInLEquiv A D
  let eInM := selfCycleInMEquiv A D
  let eU : EdgeConfig CM.EdgeBasis Set.univ ≃ A × D :=
    (edgeConfigEqEquiv CM.EdgeBasis selfCycle_outEdges_L_eq_univ.symm).trans eOutL
  have hOutL (p : A × D) : (eU.symm p).restrict (Set.subset_univ _) = eOutL.symm p :=
    eOutL.injective ((eU.apply_symm_apply p).trans (eOutL.apply_symm_apply p).symm)
  have hInL (p : A × D) : (eU.symm p).restrict (Set.subset_univ _) = eInL.symm p.1 :=
    eInL.injective
      ((congrArg Prod.fst (eU.apply_symm_apply p)).trans (eInL.apply_symm_apply _).symm)
  have hInM (p : A × D) : (eU.symm p).restrict (Set.subset_univ _) = eInM.symm p.2 :=
    eInM.injective
      ((congrArg Prod.snd (eU.apply_symm_apply p)).trans (eInM.apply_symm_apply _).symm)
  have hterm (p p' : A × D) : ∏ v : SelfCycleVertex,
      CM.vertexCPMap x v (stdBasis ((eU.symm p).restrict (Set.subset_univ _))
          ((eU.symm p').restrict (Set.subset_univ _)))
        ((eU.symm p).restrict (Set.subset_univ _)) ((eU.symm p').restrict (Set.subset_univ _)) =
      CL (stdBasis p.1 p'.1) p p' * EM m p'.2 p.2 := by
    rw [show (Finset.univ : Finset SelfCycleVertex) = {.L, .M} by ext v; cases v <;> simp,
      Finset.prod_insert (by decide), Finset.prod_singleton,
      CM.vertexCPMap_of_mem_unobserved x selfCycle_mem_L_unobs,
      CM.vertexCPMap_of_mem_observed x selfCycle_mem_M_obs,
      obsCPMap_stdBasis_apply_sink CM ⟨.M, selfCycle_mem_M_obs⟩ selfCycle_outEdges_M,
      hInL p, hInL p', hOutL p, hOutL p', hInM p, hInM p']
    change reindexCP eInL.symm eOutL.symm CL.toCP (stdBasis (eInL.symm p.1) (eInL.symm p'.1))
      (eOutL.symm p) (eOutL.symm p') * reindexOp eInM.symm (EM m) (eInM.symm p'.2) (eInM.symm p.2)
      = _
    simp only [reindexCP_apply, reindexOp_apply, Equiv.symm_symm, reindexOp_stdBasis,
      Equiv.apply_symm_apply, QuantumChannel.toCP_apply]
  rw [CM.selfCycle_maxOpenCPMap_eq, sum_equiv_two eU, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, hterm]; rw [selfCycle_eq_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm.trans (Finset.sum_congr rfl fun a' _ ↦ ?_)
  exact (povmPartialTraceRightCP_apply A EM m (CL (stdBasis a a')) a a').symm
theorem cycleWeight_selfCycleCausalModel (x : (selfCycleCausalModel CL EM).JointOutcome) :
    (selfCycleCausalModel CL EM).cycleWeight x =
      (selfCycle (channelPOVMMap CL EM (x ⟨.M, selfCycle_mem_M_obs⟩)).toLinearMap).re := by
  rw [(selfCycleCausalModel CL EM).cycleWeight_def, selfCycle_maxOpenCPMap_selfCycleCausalModel]
theorem sum_cycleWeight_selfCycleCausalModel :
    ∑ x : (selfCycleCausalModel CL EM).JointOutcome, (selfCycleCausalModel CL EM).cycleWeight x =
      (selfCycle (reducedChannel CL).toCP.toLinearMap).re := by
  let eOut : (selfCycleCausalModel CL EM).JointOutcome ≃ MOut :=
    ⟨fun x ↦ x ⟨.M, selfCycle_mem_M_obs⟩, fun m _ ↦ m,
     fun _ ↦ by funext ⟨v, hv⟩; obtain rfl : v = .M := Set.mem_singleton_iff.mp hv; rfl,
     fun _ ↦ rfl⟩
  simp_rw [cycleWeight_selfCycleCausalModel]
  refine (Fintype.sum_equiv eOut _ (fun m ↦ (selfCycle (channelPOVMMap CL EM m).toLinearMap).re)
    fun _ ↦ rfl).trans ?_
  rw [← Complex.re_sum, ← selfCycle_sum, ← CompletelyPositiveMap.toLinearMap_sumCP,
    sum_channelPOVMMap]
theorem successProb_selfCycleCausalModel
    (P : TeleProtocolChoice.{0, u, u, 0, 0} (selfCycleCausalModel CL EM) selfCycleSplitSet) :
    successProb (selfCycleCausalModel CL EM) isValidSplitSet_selfCycleSplitSet P =
      (P.prot ⟨selfCycleEdgeLL, Set.mem_singleton _⟩).prob *
        (selfCycle (reducedChannel CL).toCP.toLinearMap).re := by
  rw [successProb_eq_prod_prob_mul_sum_cycleWeight _ isValidSplitSet_selfCycleSplitSet P,
    sum_cycleWeight_selfCycleCausalModel]
  congr 1; let _ : Unique selfCycleSplitSet := Set.uniqueSingleton selfCycleEdgeLL
  exact Fintype.prod_unique (fun e : selfCycleSplitSet ↦ (P.prot e).prob)
theorem successProb_selfCycleCausalModel_eq_trace
    (P : TeleProtocolChoice.{0, u, u, 0, 0} (selfCycleCausalModel CL EM) selfCycleSplitSet) :
    successProb (selfCycleCausalModel CL EM) isValidSplitSet_selfCycleSplitSet P =
      (trace ((P.prot ⟨selfCycleEdgeLL, Set.mem_singleton _⟩).povmElem *
        applyOnC (reducedChannel CL).toCP.toLinearMap
          (P.prot ⟨selfCycleEdgeLL, Set.mem_singleton _⟩).state)).re := by
  let P₀ : PostSelectedTeleportation A (P.AuxBasis ⟨selfCycleEdgeLL, Set.mem_singleton _⟩) :=
    P.prot ⟨selfCycleEdgeLL, Set.mem_singleton _⟩
  rw [P₀.trace_povmElem_mul_applyOnC (reducedChannel CL).toCP.toLinearMap, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, successProb_selfCycleCausalModel]
theorem successProb_bell_selfCycleCausalModel :
    successProb (selfCycleCausalModel CL EM) isValidSplitSet_selfCycleSplitSet
        (TeleProtocolChoice.bell (selfCycleCausalModel CL EM) selfCycleSplitSet) =
      (selfCycle (reducedChannel CL).toCP.toLinearMap).re / (Fintype.card A : ℝ) ^ 2 := by
  rw [successProb_selfCycleCausalModel]; change (bellTeleportation A).prob * _ = _
  rw [bellTeleportation_prob A, one_div_mul_eq_div]
theorem isConsistent_selfCycleCausalModel_iff : (selfCycleCausalModel CL EM).IsConsistent ↔
    0 < (selfCycle (reducedChannel CL).toCP.toLinearMap).re := by
  rw [CausalModel.isConsistent_iff, sum_cycleWeight_selfCycleCausalModel]
theorem cyclicProb_selfCycleCausalModel (x : (selfCycleCausalModel CL EM).JointOutcome) :
    (selfCycleCausalModel CL EM).cyclicProb x =
      (selfCycle (channelPOVMMap CL EM (x ⟨.M, selfCycle_mem_M_obs⟩)).toLinearMap).re /
        (selfCycle (reducedChannel CL).toCP.toLinearMap).re := by
  rw [CausalModel.cyclicProb_def, cycleWeight_selfCycleCausalModel,
    sum_cycleWeight_selfCycleCausalModel]
end SelfCycleModelSec
end SelfCycleExample

/-! ### 2. Section 4.4 Example 2: Two-Cycle with Classical Inputs (`gencyclic.tex:996-1069`) -/

section TwoCycleExample
/-- Vertex type `{L1, L2, M, N, X, Y}` of the two-cycle graph (`gencyclic.tex:1001-1016`). -/
inductive TwoCycleVertex : Type | L1 | L2 | M | N | X | Y deriving DecidableEq
instance instFintypeTwoCycleVertex : Fintype TwoCycleVertex :=
  Fintype.ofEquiv (Fin 6) ⟨fun | 0 => .L1 | 1 => .L2 | 2 => .M | 3 => .N | 4 => .X | 5 => .Y,
    fun | .L1 => 0 | .L2 => 1 | .M => 2 | .N => 3 | .X => 4 | .Y => 5,
    fun i ↦ by fin_cases i <;> rfl, fun v ↦ by cases v <;> rfl⟩
/-- Directed graph of the two-cycle with classical inputs (`gencyclic.tex:1001-1016`). -/
def twoCycleDigraph : Digraph TwoCycleVertex where
  Adj u v := (u = .L1 ∧ v = .L2) ∨ (u = .L2 ∧ v = .L1) ∨ (u = .L1 ∧ v = .M) ∨
    (u = .L2 ∧ v = .N) ∨ (u = .X ∧ v = .L1) ∨ (u = .Y ∧ v = .L2)
lemma twoCycleDigraph_def : twoCycleDigraph = ⟨fun u v : TwoCycleVertex ↦
    (u = .L1 ∧ v = .L2) ∨ (u = .L2 ∧ v = .L1) ∨ (u = .L1 ∧ v = .M) ∨
      (u = .L2 ∧ v = .N) ∨ (u = .X ∧ v = .L1) ∨ (u = .Y ∧ v = .L2)⟩ := rfl
@[simp, grind =] theorem twoCycleDigraph_adj (u v : TwoCycleVertex) :
    twoCycleDigraph.Adj u v ↔ (u = .L1 ∧ v = .L2) ∨ (u = .L2 ∧ v = .L1) ∨ (u = .L1 ∧ v = .M) ∨
      (u = .L2 ∧ v = .N) ∨ (u = .X ∧ v = .L1) ∨ (u = .Y ∧ v = .L2) := .rfl
/-- Arc `(L1, L2)` of `twoCycleDigraph`. -/
abbrev twoCycleEdgeL1L2 : twoCycleDigraph.arcSet := ⟨(.L1, .L2), .inl ⟨rfl, rfl⟩⟩
/-- Arc `(L2, L1)` of `twoCycleDigraph`. -/
abbrev twoCycleEdgeL2L1 : twoCycleDigraph.arcSet := ⟨(.L2, .L1), .inr (.inl ⟨rfl, rfl⟩)⟩
/-- Arc `(L1, M)` of `twoCycleDigraph`. -/
abbrev twoCycleEdgeL1M : twoCycleDigraph.arcSet := ⟨(.L1, .M), .inr (.inr (.inl ⟨rfl, rfl⟩))⟩
/-- Arc `(L2, N)` of `twoCycleDigraph`. -/
abbrev twoCycleEdgeL2N : twoCycleDigraph.arcSet := ⟨(.L2, .N), .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))⟩
/-- Classical arc `(X, L1)` of `twoCycleDigraph`. -/
abbrev twoCycleEdgeXL1 : twoCycleDigraph.arcSet :=
  ⟨(.X, .L1), .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))⟩
/-- Classical arc `(Y, L2)` of `twoCycleDigraph`. -/
abbrev twoCycleEdgeYL2 : twoCycleDigraph.arcSet :=
  ⟨(.Y, .L2), .inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))⟩
private lemma twoCycleArc_eq : ∀ e : twoCycleDigraph.arcSet,
    e = twoCycleEdgeL1L2 ∨ e = twoCycleEdgeL2L1 ∨ e = twoCycleEdgeL1M ∨
      e = twoCycleEdgeL2N ∨ e = twoCycleEdgeXL1 ∨ e = twoCycleEdgeYL2
  | ⟨(_, _), .inl ⟨rfl, rfl⟩⟩ => .inl rfl
  | ⟨(_, _), .inr (.inl ⟨rfl, rfl⟩)⟩ => .inr (.inl rfl)
  | ⟨(_, _), .inr (.inr (.inl ⟨rfl, rfl⟩))⟩ => .inr (.inr (.inl rfl))
  | ⟨(_, _), .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))⟩ => .inr (.inr (.inr (.inl rfl)))
  | ⟨(_, _), .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))⟩ => .inr (.inr (.inr (.inr (.inl rfl))))
  | ⟨(_, _), .inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))⟩ => .inr (.inr (.inr (.inr (.inr rfl))))
theorem not_isAcyclic_twoCycleDigraph : ¬ twoCycleDigraph.IsAcyclic :=
  fun h ↦ h .L1 (.tail (.single twoCycleEdgeL1L2.2) twoCycleEdgeL2L1.2)
private lemma tI (v : TwoCycleVertex) (e : twoCycleDigraph.arcSet) :
    e ∈ inEdges twoCycleDigraph v ↔ ((e = twoCycleEdgeXL1 ∨ e = twoCycleEdgeL2L1) ∧ v = .L1) ∨
      ((e = twoCycleEdgeYL2 ∨ e = twoCycleEdgeL1L2) ∧ v = .L2) ∨
      (e = twoCycleEdgeL1M ∧ v = .M) ∨ (e = twoCycleEdgeL2N ∧ v = .N) := by
  rcases twoCycleArc_eq e with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Subtype.ext_iff, eq_comm]
private lemma tO (v : TwoCycleVertex) (e : twoCycleDigraph.arcSet) :
    e ∈ outEdges twoCycleDigraph v ↔ ((e = twoCycleEdgeL1L2 ∨ e = twoCycleEdgeL1M) ∧ v = .L1) ∨
      ((e = twoCycleEdgeL2L1 ∨ e = twoCycleEdgeL2N) ∧ v = .L2) ∨
      (e = twoCycleEdgeXL1 ∧ v = .X) ∨ (e = twoCycleEdgeYL2 ∧ v = .Y) := by
  rcases twoCycleArc_eq e with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Subtype.ext_iff, eq_comm]
theorem twoCycle_inEdges_L1 : inEdges twoCycleDigraph .L1 = {twoCycleEdgeXL1} ∪ {twoCycleEdgeL2L1}
    := by ext e; rw [tI]; simp [or_comm]
theorem twoCycle_outEdges_L1 :
    outEdges twoCycleDigraph .L1 = {twoCycleEdgeL1L2} ∪ {twoCycleEdgeL1M} := by
  ext e; rw [tO]; simp [or_comm]
theorem twoCycle_inEdges_L2 : inEdges twoCycleDigraph .L2 = {twoCycleEdgeYL2} ∪ {twoCycleEdgeL1L2}
    := by ext e; rw [tI]; simp [or_comm]
theorem twoCycle_outEdges_L2 :
    outEdges twoCycleDigraph .L2 = {twoCycleEdgeL2L1} ∪ {twoCycleEdgeL2N} := by
  ext e; rw [tO]; simp [or_comm]
theorem twoCycle_inEdges_M : inEdges twoCycleDigraph .M = {twoCycleEdgeL1M} := by
  ext e; rw [tI]; simp
theorem twoCycle_inEdges_N : inEdges twoCycleDigraph .N = {twoCycleEdgeL2N} := by
  ext e; rw [tI]; simp
theorem twoCycle_outEdges_X : outEdges twoCycleDigraph .X = {twoCycleEdgeXL1} := by
  ext e; rw [tO]; simp
theorem twoCycle_outEdges_Y : outEdges twoCycleDigraph .Y = {twoCycleEdgeYL2} := by
  ext e; rw [tO]; simp
theorem twoCycle_outEdges_M : outEdges twoCycleDigraph .M = ∅ := by ext e; rw [tO]; simp
theorem twoCycle_outEdges_N : outEdges twoCycleDigraph .N = ∅ := by ext e; rw [tO]; simp
theorem twoCycle_inEdges_X : inEdges twoCycleDigraph .X = ∅ := by ext e; rw [tI]; simp
theorem twoCycle_inEdges_Y : inEdges twoCycleDigraph .Y = ∅ := by ext e; rw [tI]; simp
/-- Causal graph on `twoCycleDigraph` (`observed = {M, N, X, Y}`, classical `{X → L1, Y → L2}`). -/
abbrev twoCycleCausalGraph : CausalGraph TwoCycleVertex :=
  CausalGraph.ofSubsets twoCycleDigraph {.M, .N, .X, .Y} {twoCycleEdgeXL1, twoCycleEdgeYL2}
    fun v hv e he ↦ by
      rcases twoCycleArc_eq e with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hv with rfl | rfl | rfl | rfl <;> simp_all
theorem twoCycle_mem_M_obs : TwoCycleVertex.M ∈ twoCycleCausalGraph.observed := by simp
theorem twoCycle_mem_N_obs : TwoCycleVertex.N ∈ twoCycleCausalGraph.observed := by simp
theorem twoCycle_mem_X_obs : TwoCycleVertex.X ∈ twoCycleCausalGraph.observed := by simp
theorem twoCycle_mem_Y_obs : TwoCycleVertex.Y ∈ twoCycleCausalGraph.observed := by simp
theorem twoCycle_mem_L1_unobs : TwoCycleVertex.L1 ∈ twoCycleCausalGraph.unobserved := by
  change TwoCycleVertex.L1 ∉ ({.M, .N, .X, .Y} : Set TwoCycleVertex); simp
theorem twoCycle_mem_L2_unobs : TwoCycleVertex.L2 ∈ twoCycleCausalGraph.unobserved := by
  change TwoCycleVertex.L2 ∉ ({.M, .N, .X, .Y} : Set TwoCycleVertex); simp
/-- Singleton split-edge set `{(L1, L2)}` cutting the two-cycle (`gencyclic.tex:1018-1037`). -/
abbrev twoCycleSplitSet : Set twoCycleDigraph.arcSet := {twoCycleEdgeL1L2}
theorem isValidSplitSet_twoCycleSplitSet : IsValidSplitSet twoCycleDigraph twoCycleSplitSet := by
  rw [isValidSplitSet_iff]; refine isAcyclic_of_nat_rank
    (fun | .X => 0 | .Y => 0 | .L2 => 1 | .L1 => 2 | .M => 3 | .N => 3) fun ⟨h, hns⟩ ↦ ?_
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (hns rfl).elim
  all_goals decide
/-- Arc basis family for the two-cycle causal model. -/
abbrev twoCycleEdgeBasis (A D E F XOut YOut : Type) (e : twoCycleDigraph.arcSet) : Type :=
  match e.1 with
  | (.L1, .L2) => A | (.L2, .L1) => D | (.L1, .M) => E
  | (.L2, .N) => F | (.X, .L1) => XOut | _ => YOut
instance instFintypeTwoCycleEdgeBasis (A D E F XOut YOut : Type) [Fintype A] [Fintype D]
    [Fintype E] [Fintype F] [Fintype XOut] [Fintype YOut] :
    ∀ e, Fintype (twoCycleEdgeBasis A D E F XOut YOut e) :=
  fun ⟨⟨u, v⟩, _⟩ ↦ by cases u <;> cases v <;> infer_instance
instance instDecidableEqTwoCycleEdgeBasis (A D E F XOut YOut : Type) [DecidableEq A] [DecidableEq D]
    [DecidableEq E] [DecidableEq F] [DecidableEq XOut] [DecidableEq YOut] :
    ∀ e, DecidableEq (twoCycleEdgeBasis A D E F XOut YOut e) :=
  fun ⟨⟨u, v⟩, _⟩ ↦ by cases u <;> cases v <;> infer_instance
instance instNonemptyTwoCycleEdgeBasis (A D E F XOut YOut : Type) [Nonempty A] [Nonempty D]
    [Nonempty E] [Nonempty F] [Nonempty XOut] [Nonempty YOut] :
    ∀ e, Nonempty (twoCycleEdgeBasis A D E F XOut YOut e) :=
  fun ⟨⟨u, v⟩, _⟩ ↦ by cases u <;> cases v <;> infer_instance
/-- Observed outcome type family on `twoCycleCausalGraph`. -/
abbrev twoCycleObsOutcome (MOut NOut XOut YOut : Type) (v : twoCycleCausalGraph.observed) : Type :=
  match v.1 with | .M => MOut | .N => NOut | .X => XOut | _ => YOut
instance instFintypeTwoCycleObsOutcome (MOut NOut XOut YOut : Type) [Fintype MOut] [Fintype NOut]
    [Fintype XOut] [Fintype YOut] : ∀ v, Fintype (twoCycleObsOutcome MOut NOut XOut YOut v) :=
  fun ⟨v, _⟩ ↦ by cases v <;> infer_instance
instance instDecidableEqTwoCycleObsOutcome (MOut NOut XOut YOut : Type) [DecidableEq MOut]
    [DecidableEq NOut] [DecidableEq XOut] [DecidableEq YOut] :
    ∀ v, DecidableEq (twoCycleObsOutcome MOut NOut XOut YOut v) :=
  fun ⟨v, _⟩ ↦ by cases v <;> infer_instance
instance instNonemptyTwoCycleObsOutcome (MOut NOut XOut YOut : Type) [Nonempty MOut] [Nonempty NOut]
    [Nonempty XOut] [Nonempty YOut] : ∀ v, Nonempty (twoCycleObsOutcome MOut NOut XOut YOut v) :=
  fun ⟨v, _⟩ ↦ by cases v <;> infer_instance
/-- Classical edge outcome type family on `twoCycleCausalGraph`. -/
abbrev twoCycleClassOutcome (XOut YOut : Type) (e : twoCycleCausalGraph.classicalEdges) : Type :=
  match e.1.1 with | (.X, .L1) => XOut | _ => YOut
instance instFintypeTwoCycleClassOutcome (XOut YOut : Type) [Fintype XOut] [Fintype YOut] :
    ∀ e, Fintype (twoCycleClassOutcome XOut YOut e) :=
  fun ⟨⟨⟨u, v⟩, _⟩, _⟩ ↦ by cases u <;> cases v <;> infer_instance
section TwoCycleEquivs
variable (A D E F XOut YOut : Type)
/-- Pair edge-configuration equivalence for a union of two distinct arcs. -/
noncomputable def pairEdgeEquiv {B : twoCycleDigraph.arcSet → Type}
    {E' : Set twoCycleDigraph.arcSet} {e₁ e₂ : twoCycleDigraph.arcSet}
    (hun : E' = {e₁} ∪ {e₂}) (hne : e₁ ≠ e₂) : EdgeConfig B E' ≃ B e₁ × B e₂ :=
  (edgeConfigSplitEquiv B hun.symm (Set.disjoint_singleton.mpr hne)).trans
    ((edgeConfigSingletonEquiv B e₁).prodCongr (edgeConfigSingletonEquiv B e₂))
/-- Incoming basis equivalence at `L1`. -/
noncomputable def twoCycleInL1Equiv :
    EdgeConfig (twoCycleEdgeBasis A D E F XOut YOut) (inEdges twoCycleDigraph .L1) ≃ XOut × D :=
  pairEdgeEquiv twoCycle_inEdges_L1 (by simp [Subtype.ext_iff])
/-- Outgoing basis equivalence at `L1`. -/
noncomputable def twoCycleOutL1Equiv :
    EdgeConfig (twoCycleEdgeBasis A D E F XOut YOut) (outEdges twoCycleDigraph .L1) ≃ A × E :=
  pairEdgeEquiv twoCycle_outEdges_L1 (by simp [Subtype.ext_iff])
/-- Incoming basis equivalence at `L2`. -/
noncomputable def twoCycleInL2Equiv :
    EdgeConfig (twoCycleEdgeBasis A D E F XOut YOut) (inEdges twoCycleDigraph .L2) ≃ YOut × A :=
  pairEdgeEquiv twoCycle_inEdges_L2 (by simp [Subtype.ext_iff])
/-- Outgoing basis equivalence at `L2`. -/
noncomputable def twoCycleOutL2Equiv :
    EdgeConfig (twoCycleEdgeBasis A D E F XOut YOut) (outEdges twoCycleDigraph .L2) ≃ D × F :=
  pairEdgeEquiv twoCycle_outEdges_L2 (by simp [Subtype.ext_iff])
/-- Incoming basis equivalence at `M`. -/
noncomputable def twoCycleInMEquiv :
    EdgeConfig (twoCycleEdgeBasis A D E F XOut YOut) (inEdges twoCycleDigraph .M) ≃ E :=
  (edgeConfigEqEquiv _ twoCycle_inEdges_M).trans (edgeConfigSingletonEquiv _ twoCycleEdgeL1M)
/-- Incoming basis equivalence at `N`. -/
noncomputable def twoCycleInNEquiv :
    EdgeConfig (twoCycleEdgeBasis A D E F XOut YOut) (inEdges twoCycleDigraph .N) ≃ F :=
  (edgeConfigEqEquiv _ twoCycle_inEdges_N).trans (edgeConfigSingletonEquiv _ twoCycleEdgeL2N)
end TwoCycleEquivs
section TwoCycleModelSec
variable {A D E F XOut YOut MOut NOut : Type} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype E] [DecidableEq E] [Nonempty E]
  [Fintype F] [DecidableEq F] [Nonempty F] [Fintype XOut] [DecidableEq XOut] [Nonempty XOut]
  [Fintype YOut] [DecidableEq YOut] [Nonempty YOut] [Fintype MOut] [DecidableEq MOut]
  [Nonempty MOut] [Fintype NOut] [DecidableEq NOut] [Nonempty NOut]
  {pX : XOut → ℝ} (hpX : IsProbDist pX) {pY : YOut → ℝ} (hpY : IsProbDist pY)
  (EM : QuantumObservable E MOut) (EN : QuantumObservable F NOut)
  (CL1 : XOut → QuantumChannel D (A × E)) (CL2 : YOut → QuantumChannel A (D × F))
/-- Genuine quantum-classical causal model on `twoCycleCausalGraph` (`gencyclic.tex:1039`). -/
noncomputable abbrev twoCycleCausalModel : CausalModel.{0, 0, 0, 0} twoCycleCausalGraph where
  EdgeBasis := twoCycleEdgeBasis A D E F XOut YOut
  ObsOutcome := twoCycleObsOutcome MOut NOut XOut YOut
  ClassicalOutcome := twoCycleClassOutcome XOut YOut
  classicalBasisEquiv := fun ⟨⟨⟨u, w⟩, _⟩, he⟩ ↦ by
    cases u <;> cases w
    case X.L1 => exact Equiv.refl XOut
    case Y.L2 => exact Equiv.refl YOut
    all_goals exact False.elim (by simp [Subtype.ext_iff] at he)
  obsOutBasisEquiv := fun ⟨v, hv⟩ ⟨⟨u, w⟩, _⟩ he ↦ by
    have hc := twoCycleCausalGraph.outEdges_observed_subset_classicalEdges v hv he
    have huv : u = v := mem_outEdges_iff.mp he; subst huv; cases u <;> cases w
    case X.L1 => exact Equiv.refl XOut
    case Y.L2 => exact Equiv.refl YOut
    all_goals exact False.elim (by simp [Subtype.ext_iff] at hc)
  unobsChannel
    | ⟨.L1, _⟩ => QuantumChannel.mk (reindexCP (twoCycleInL1Equiv A D E F XOut YOut).symm
        (twoCycleOutL1Equiv A D E F XOut YOut).symm (controlledChannel CL1).toCP)
        (isTracePreserving_reindexCP _ _ (controlledChannel CL1).isTracePreserving)
    | ⟨.L2, _⟩ => QuantumChannel.mk (reindexCP (twoCycleInL2Equiv A D E F XOut YOut).symm
        (twoCycleOutL2Equiv A D E F XOut YOut).symm (controlledChannel CL2).toCP)
        (isTracePreserving_reindexCP _ _ (controlledChannel CL2).isTracePreserving)
    | ⟨.M, hv⟩ | ⟨.N, hv⟩ | ⟨.X, hv⟩ | ⟨.Y, hv⟩ => False.elim (hv (by simp))
  unobs_decohere := fun ⟨v, hv⟩ ⟨⟨⟨u, w⟩, _⟩, hout, hcl⟩ ↦ False.elim (by
    have huv : u = v := mem_outEdges_iff.mp hout; subst huv
    have hcl' : u = .X ∨ u = .Y := by
      rcases hcl with h | h <;> simp [Subtype.ext_iff] at h <;> simp [h]
    rcases hcl' with rfl | rfl; exacts [hv twoCycle_mem_X_obs, hv twoCycle_mem_Y_obs])
  obsPOVM
    | ⟨.M, _⟩ => let σ := twoCycleInMEquiv A D E F XOut YOut
      QuantumObservable.mk (fun m ↦ reindexOp σ.symm (EM m))
        (fun m ↦ (reindexOp_nonneg_iff σ.symm _).mpr (EM.nonneg m))
        (by rw [← map_sum, EM.sum_eq_one, reindexOp_one])
    | ⟨.N, _⟩ => let σ := twoCycleInNEquiv A D E F XOut YOut
      QuantumObservable.mk (fun n ↦ reindexOp σ.symm (EN n))
        (fun n ↦ (reindexOp_nonneg_iff σ.symm _).mpr (EN.nonneg n))
        (by rw [← map_sum, EN.sum_eq_one, reindexOp_one])
    | ⟨.X, _⟩ => QuantumObservable.trivial _ pX hpX.nonneg hpX.sum_eq_one
    | ⟨.Y, _⟩ => QuantumObservable.trivial _ pY hpY.nonneg hpY.sum_eq_one
    | ⟨.L1, hv⟩ => False.elim (twoCycle_mem_L1_unobs hv)
    | ⟨.L2, hv⟩ => False.elim (twoCycle_mem_L2_unobs hv)
private lemma exogObsProb_twoCycle_X (x : XOut) :
    (twoCycleCausalModel hpX hpY EM EN CL1 CL2).exogObsProb ⟨.X, twoCycle_mem_X_obs⟩ x = pX x := by
  rw [CausalModel.exogObsProb_def]
  change (trace ((pX x : ℂ) • (1 : EdgeOp _ (inEdges twoCycleDigraph .X)))).re = _
  rw [CStarMatrix.trace_smul, CStarMatrix.trace_one, Fintype.card_congr
    (edgeConfigEqEquiv _ twoCycle_inEdges_X), Fintype.card_unique, Nat.cast_one, smul_eq_mul,
    mul_one, Complex.ofReal_re]
private lemma exogObsProb_twoCycle_Y (y : YOut) :
    (twoCycleCausalModel hpX hpY EM EN CL1 CL2).exogObsProb ⟨.Y, twoCycle_mem_Y_obs⟩ y = pY y := by
  rw [CausalModel.exogObsProb_def]
  change (trace ((pY y : ℂ) • (1 : EdgeOp _ (inEdges twoCycleDigraph .Y)))).re = _
  rw [CStarMatrix.trace_smul, CStarMatrix.trace_one, Fintype.card_congr
    (edgeConfigEqEquiv _ twoCycle_inEdges_Y), Fintype.card_unique, Nat.cast_one, smul_eq_mul,
    mul_one, Complex.ofReal_re]
/-- Complex self-cycle of `maxOpenCPMap` for `twoCycleCausalModel` (`gencyclic.tex:1060`). -/
theorem selfCycle_maxOpenCPMap_twoCycleCausalModel
    (z : (twoCycleCausalModel hpX hpY EM EN CL1 CL2).JointOutcome) :
    selfCycle ((twoCycleCausalModel hpX hpY EM EN CL1 CL2).maxOpenCPMap z).toLinearMap =
      (pX (z ⟨.X, twoCycle_mem_X_obs⟩) : ℂ) * (pY (z ⟨.Y, twoCycle_mem_Y_obs⟩) : ℂ) *
        selfCycle (((channelPOVMMap (CL1 (z ⟨.X, twoCycle_mem_X_obs⟩)) EM
          (z ⟨.M, twoCycle_mem_M_obs⟩)).comp (channelPOVMMap (CL2 (z ⟨.Y, twoCycle_mem_Y_obs⟩)) EN
            (z ⟨.N, twoCycle_mem_N_obs⟩))).toLinearMap) := by
  let CM := twoCycleCausalModel hpX hpY EM EN CL1 CL2
  let zX : XOut := z ⟨.X, twoCycle_mem_X_obs⟩; let zY : YOut := z ⟨.Y, twoCycle_mem_Y_obs⟩
  let zM : MOut := z ⟨.M, twoCycle_mem_M_obs⟩; let zN : NOut := z ⟨.N, twoCycle_mem_N_obs⟩
  let eInL1 := twoCycleInL1Equiv A D E F XOut YOut
  let eOutL1 := twoCycleOutL1Equiv A D E F XOut YOut
  let eInL2 := twoCycleInL2Equiv A D E F XOut YOut
  let eOutL2 := twoCycleOutL2Equiv A D E F XOut YOut
  let eInM := twoCycleInMEquiv A D E F XOut YOut; let eInN := twoCycleInNEquiv A D E F XOut YOut
  let eU : EdgeConfig CM.EdgeBasis Set.univ ≃ (XOut × YOut) × (A × E) × (D × F) :=
    { toFun := fun b ↦ ((b.coord ⟨twoCycleEdgeXL1, trivial⟩, b.coord ⟨twoCycleEdgeYL2, trivial⟩),
        (b.coord ⟨twoCycleEdgeL1L2, trivial⟩, b.coord ⟨twoCycleEdgeL1M, trivial⟩),
        (b.coord ⟨twoCycleEdgeL2L1, trivial⟩, b.coord ⟨twoCycleEdgeL2N, trivial⟩))
      invFun := fun q ↦ ⟨fun ⟨⟨(u, w), h⟩, _⟩ ↦ by
        cases u <;> cases w
        case L1.L2 => exact q.2.1.1
        case L2.L1 => exact q.2.2.1
        case L1.M => exact q.2.1.2
        case L2.N => exact q.2.2.2
        case X.L1 => exact q.1.1
        case Y.L2 => exact q.1.2
        all_goals exact False.elim (by have ha : twoCycleDigraph.Adj _ _ := h; simp at ha)⟩
      left_inv := fun b ↦ by
        ext ⟨e, _⟩; rcases twoCycleArc_eq e with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  have hOutL1 (q) : (eU.symm q).restrict (Set.subset_univ _) = eOutL1.symm q.2.1 :=
    eOutL1.injective (by change (eU (eU.symm q)).2.1 = _; simp)
  have hOutL2 (q) : (eU.symm q).restrict (Set.subset_univ _) = eOutL2.symm q.2.2 :=
    eOutL2.injective (by change (eU (eU.symm q)).2.2 = _; simp)
  have hInM (q) : (eU.symm q).restrict (Set.subset_univ _) = eInM.symm q.2.1.2 :=
    eInM.injective (by change (eU (eU.symm q)).2.1.2 = _; simp)
  have hInN (q) : (eU.symm q).restrict (Set.subset_univ _) = eInN.symm q.2.2.2 :=
    eInN.injective (by change (eU (eU.symm q)).2.2.2 = _; simp)
  have hInL1 (q) : (eU.symm q).restrict (Set.subset_univ _) = eInL1.symm (q.1.1, q.2.2.1) :=
    eInL1.injective (by change ((eU (eU.symm q)).1.1, (eU (eU.symm q)).2.2.1) = _; simp)
  have hInL2 (q) : (eU.symm q).restrict (Set.subset_univ _) = eInL2.symm (q.1.2, q.2.1.1) :=
    eInL2.injective (by change ((eU (eU.symm q)).1.2, (eU (eU.symm q)).2.1.1) = _; simp)
  have hbcX (q) : CM.broadcastConfig ⟨.X, twoCycle_mem_X_obs⟩ (z ⟨.X, twoCycle_mem_X_obs⟩) =
      (eU.symm q).restrict (Set.subset_univ _) ↔ q.1.1 = zX :=
    ⟨fun h ↦ (congrArg (·.1.1) (eU.apply_symm_apply q)).symm.trans
        (congrArg (·.coord ⟨twoCycleEdgeXL1, rfl⟩) h).symm, fun h ↦ by
      ext ⟨e, he⟩; obtain rfl := Set.mem_singleton_iff.mp (twoCycle_outEdges_X ▸ he)
      exact h.symm.trans (congrArg (·.1.1) (eU.apply_symm_apply q)).symm⟩
  have hbcY (q) : CM.broadcastConfig ⟨.Y, twoCycle_mem_Y_obs⟩ (z ⟨.Y, twoCycle_mem_Y_obs⟩) =
      (eU.symm q).restrict (Set.subset_univ _) ↔ q.1.2 = zY :=
    ⟨fun h ↦ (congrArg (·.1.2) (eU.apply_symm_apply q)).symm.trans
        (congrArg (·.coord ⟨twoCycleEdgeYL2, rfl⟩) h).symm, fun h ↦ by
      ext ⟨e, he⟩; obtain rfl := Set.mem_singleton_iff.mp (twoCycle_outEdges_Y ▸ he)
      exact h.symm.trans (congrArg (·.1.2) (eU.apply_symm_apply q)).symm⟩
  have hterm (q q' : (XOut × YOut) × (A × E) × (D × F)) :
      ∏ v : TwoCycleVertex, CM.vertexCPMap z v (stdBasis ((eU.symm q).restrict (Set.subset_univ _))
          ((eU.symm q').restrict (Set.subset_univ _)))
          ((eU.symm q).restrict (Set.subset_univ _)) ((eU.symm q').restrict (Set.subset_univ _)) =
        if q.1 = (zX, zY) ∧ q'.1 = (zX, zY) then (pX zX : ℂ) * (pY zY : ℂ) *
          ((CL1 zX (stdBasis q.2.2.1 q'.2.2.1) q.2.1 q'.2.1 * EM zM q'.2.1.2 q.2.1.2) *
           (CL2 zY (stdBasis q.2.1.1 q'.2.1.1) q.2.2 q'.2.2 * EN zN q'.2.2.2 q.2.2.2)) else 0 := by
    rw [show (Finset.univ : Finset TwoCycleVertex) = {.X, .Y, .L1, .L2, .M, .N} by
        ext v; cases v <;> simp, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton,
      CM.vertexCPMap_of_mem_observed z twoCycle_mem_X_obs,
      CM.vertexCPMap_of_mem_observed z twoCycle_mem_Y_obs,
      CM.vertexCPMap_of_mem_unobserved z twoCycle_mem_L1_unobs,
      CM.vertexCPMap_of_mem_unobserved z twoCycle_mem_L2_unobs,
      CM.vertexCPMap_of_mem_observed z twoCycle_mem_M_obs,
      CM.vertexCPMap_of_mem_observed z twoCycle_mem_N_obs,
      stdBasis_eq_one_of_eq_empty twoCycle_inEdges_X,
      stdBasis_eq_one_of_eq_empty twoCycle_inEdges_Y, obsCPMap_one_apply_exog,
      obsCPMap_one_apply_exog, obsCPMap_stdBasis_apply_sink CM ⟨.M, _⟩ twoCycle_outEdges_M,
      obsCPMap_stdBasis_apply_sink CM ⟨.N, _⟩ twoCycle_outEdges_N,
      exogObsProb_twoCycle_X, exogObsProb_twoCycle_Y]
    simp_rw [hbcX, hbcY]; rw [hInM q, hInM q', hInN q, hInN q', hInL1 q, hInL1 q', hOutL1 q,
      hOutL1 q', hInL2 q, hInL2 q', hOutL2 q, hOutL2 q']
    change (if q.1.1 = zX ∧ q'.1.1 = zX then (pX zX : ℂ) else 0) *
      ((if q.1.2 = zY ∧ q'.1.2 = zY then (pY zY : ℂ) else 0) *
        (reindexCP eInL1.symm eOutL1.symm (controlledChannel CL1).toCP
            (stdBasis (eInL1.symm (q.1.1, q.2.2.1)) (eInL1.symm (q'.1.1, q'.2.2.1)))
            (eOutL1.symm q.2.1) (eOutL1.symm q'.2.1) *
          (reindexCP eInL2.symm eOutL2.symm (controlledChannel CL2).toCP
              (stdBasis (eInL2.symm (q.1.2, q.2.1.1)) (eInL2.symm (q'.1.2, q'.2.1.1)))
              (eOutL2.symm q.2.2) (eOutL2.symm q'.2.2) *
            (reindexOp eInM.symm (EM zM) (eInM.symm q'.2.1.2) (eInM.symm q.2.1.2) *
              reindexOp eInN.symm (EN zN) (eInN.symm q'.2.2.2) (eInN.symm q.2.2.2))))) = _
    simp only [reindexCP_apply, reindexOp_apply, Equiv.symm_symm, reindexOp_stdBasis,
      Equiv.apply_symm_apply, QuantumChannel.toCP_apply]
    rcases q with ⟨⟨qx, qy⟩, qr⟩; rcases q' with ⟨⟨qx', qy'⟩, qr'⟩
    by_cases hx : qx = zX ∧ qx' = zX <;> by_cases hy : qy = zY ∧ qy' = zY
    · rcases hx with ⟨rfl, rfl⟩; rcases hy with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, controlledChannel_stdBasis]; ring
    all_goals simp only [hx, hy, ↓reduceIte, zero_mul, mul_zero]; exact (ite_eq_right fun h ↦ by
      simp only [Prod.ext_iff] at h; tauto).symm
  rw [CM.selfCycle_maxOpenCPMap_eq, sum_equiv_two eU]
  refine (Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun q' _ ↦ hterm q q').trans ?_
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single (zX, zY) fun _ hxy ↦ Finset.sum_eq_zero fun _ _ ↦
    Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun h ↦ hxy h.1]
  have hr2 (r : (A × E) × (D × F)) :
      (∑ q' : (XOut × YOut) × (A × E) × (D × F), if (zX, zY) = (zX, zY) ∧ q'.1 = (zX, zY) then
          (pX zX : ℂ) * (pY zY : ℂ) * ((CL1 zX (stdBasis r.2.1 q'.2.2.1) r.1 q'.2.1 *
            EM zM q'.2.1.2 r.1.2) * (CL2 zY (stdBasis r.1.1 q'.2.1.1) r.2 q'.2.2 *
              EN zN q'.2.2.2 r.2.2)) else 0) = ∑ r' : (A × E) × (D × F),
        (pX zX : ℂ) * (pY zY : ℂ) * ((CL1 zX (stdBasis r.2.1 r'.2.1) r.1 r'.1 * EM zM r'.1.2 r.1.2)
          * (CL2 zY (stdBasis r.1.1 r'.1.1) r.2 r'.2 * EN zN r'.2.2 r.2.2)) := by
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single (zX, zY) fun _ hxy ↦
      Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun h ↦ hxy h.2]
    exact Finset.sum_congr rfl fun _ _ ↦ ite_eq_left ⟨rfl, rfl⟩
  refine (Finset.sum_congr rfl fun r _ ↦ hr2 r).trans ?_
  simp_rw [← Finset.mul_sum]; congr 1; simp_rw [Fintype.sum_prod_type]
  change _ = selfCycle ((channelPOVMMap (CL1 zX) EM zM).toLinearMap.comp
    (channelPOVMMap (CL2 zY) EN zN).toLinearMap)
  rw [selfCycle_comp_eq_sum]
  change _ = ∑ a, ∑ a', ∑ d, ∑ d',
    channelPOVMMap (CL2 zY) EN zN (stdBasis a a') d d' *
      channelPOVMMap (CL1 zX) EM zM (stdBasis d d') a a'
  simp_rw [channelPOVMMap_apply, povmPartialTraceRightCP_apply]
  refine (sum8_factor (fun a a' d d' e e' ↦ CL1 zX (stdBasis d d') (a, e) (a', e') * EM zM e' e)
    (fun a a' d d' f f' ↦ CL2 zY (stdBasis a a') (d, f) (d', f') * EN zN f' f)).trans ?_
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
theorem cycleWeight_twoCycleCausalModel
    (z : (twoCycleCausalModel hpX hpY EM EN CL1 CL2).JointOutcome) :
    (twoCycleCausalModel hpX hpY EM EN CL1 CL2).cycleWeight z =
      pX (z ⟨.X, twoCycle_mem_X_obs⟩) * pY (z ⟨.Y, twoCycle_mem_Y_obs⟩) *
        (selfCycle (((channelPOVMMap (CL1 (z ⟨.X, twoCycle_mem_X_obs⟩)) EM
          (z ⟨.M, twoCycle_mem_M_obs⟩)).comp (channelPOVMMap (CL2 (z ⟨.Y, twoCycle_mem_Y_obs⟩)) EN
            (z ⟨.N, twoCycle_mem_N_obs⟩))).toLinearMap)).re := by
  rw [(twoCycleCausalModel hpX hpY EM EN CL1 CL2).cycleWeight_def,
    selfCycle_maxOpenCPMap_twoCycleCausalModel, ← Complex.ofReal_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
theorem sum_cycleWeight_twoCycleCausalModel :
    ∑ z : (twoCycleCausalModel hpX hpY EM EN CL1 CL2).JointOutcome,
      (twoCycleCausalModel hpX hpY EM EN CL1 CL2).cycleWeight z =
        ∑ x : XOut, ∑ y : YOut, pX x * pY y * (selfCycle (((reducedChannel (CL1 x)).comp
          (reducedChannel (CL2 y))).toCP.toLinearMap)).re := by
  let eOut : (twoCycleCausalModel hpX hpY EM EN CL1 CL2).JointOutcome ≃
      (XOut × YOut) × (MOut × NOut) :=
    { toFun := fun z ↦ ((z ⟨.X, twoCycle_mem_X_obs⟩, z ⟨.Y, twoCycle_mem_Y_obs⟩),
        (z ⟨.M, twoCycle_mem_M_obs⟩, z ⟨.N, twoCycle_mem_N_obs⟩))
      invFun := fun q ↦ fun
        | ⟨.M, _⟩ => q.2.1 | ⟨.N, _⟩ => q.2.2 | ⟨.X, _⟩ => q.1.1 | ⟨.Y, _⟩ => q.1.2
        | ⟨.L1, hv⟩ => False.elim (twoCycle_mem_L1_unobs hv)
        | ⟨.L2, hv⟩ => False.elim (twoCycle_mem_L2_unobs hv)
      left_inv := fun z ↦ by funext ⟨v, hv⟩; rcases hv with rfl | rfl | rfl | rfl <;> rfl
      right_inv := fun _ ↦ rfl }
  simp_rw [cycleWeight_twoCycleCausalModel]
  refine (Fintype.sum_equiv eOut _ (fun q ↦ pX q.1.1 * pY q.1.2 * (selfCycle (((channelPOVMMap
    (CL1 q.1.1) EM q.2.1).comp (channelPOVMMap (CL2 q.1.2) EN q.2.2)).toLinearMap)).re)
    fun _ ↦ rfl).trans ?_
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  simp_rw [← Finset.mul_sum]; congr 1; simp_rw [← Complex.re_sum, ← selfCycle_sum]; congr 2
  refine LinearMap.ext fun ρ ↦ ?_; rw [LinearMap.sum_apply]; simp_rw [LinearMap.sum_apply]
  change (∑ m : MOut, ∑ n : NOut, channelPOVMMap (CL1 x) EM m (channelPOVMMap (CL2 y) EN n ρ)) =
    reducedChannel (CL1 x) (reducedChannel (CL2 y) ρ)
  simp_rw [← map_sum, ← CompletelyPositiveMap.sumCP_apply, sum_channelPOVMMap (CL2 y) EN]
  rw [sum_channelPOVMMap (CL1 x) EM]; rfl
theorem successProb_twoCycleCausalModel
    (P : TeleProtocolChoice (twoCycleCausalModel hpX hpY EM EN CL1 CL2) twoCycleSplitSet) :
    successProb (twoCycleCausalModel hpX hpY EM EN CL1 CL2) isValidSplitSet_twoCycleSplitSet P =
      (P.prot ⟨twoCycleEdgeL1L2, Set.mem_singleton _⟩).prob * ∑ x : XOut, ∑ y : YOut, pX x * pY y *
        (selfCycle (((reducedChannel (CL1 x)).comp (reducedChannel (CL2 y))).toCP.toLinearMap)).re
          := by
  rw [successProb_eq_prod_prob_mul_sum_cycleWeight _ isValidSplitSet_twoCycleSplitSet P,
    sum_cycleWeight_twoCycleCausalModel]
  congr 1; let _ : Unique twoCycleSplitSet := Set.uniqueSingleton twoCycleEdgeL1L2
  exact Fintype.prod_unique (fun e : twoCycleSplitSet ↦ (P.prot e).prob)
theorem isConsistent_twoCycleCausalModel_iff :
    (twoCycleCausalModel hpX hpY EM EN CL1 CL2).IsConsistent ↔
      0 < ∑ x : XOut, ∑ y : YOut, pX x * pY y * (selfCycle (((reducedChannel (CL1 x)).comp
        (reducedChannel (CL2 y))).toCP.toLinearMap)).re := by
  rw [CausalModel.isConsistent_iff, sum_cycleWeight_twoCycleCausalModel]
theorem cyclicProb_twoCycleCausalModel
    (z : (twoCycleCausalModel hpX hpY EM EN CL1 CL2).JointOutcome) :
    (twoCycleCausalModel hpX hpY EM EN CL1 CL2).cyclicProb z =
      (pX (z ⟨.X, twoCycle_mem_X_obs⟩) * pY (z ⟨.Y, twoCycle_mem_Y_obs⟩) *
        (selfCycle (((channelPOVMMap (CL1 (z ⟨.X, twoCycle_mem_X_obs⟩)) EM
          (z ⟨.M, twoCycle_mem_M_obs⟩)).comp (channelPOVMMap (CL2 (z ⟨.Y, twoCycle_mem_Y_obs⟩)) EN
            (z ⟨.N, twoCycle_mem_N_obs⟩))).toLinearMap)).re) /
      (∑ x' : XOut, ∑ y' : YOut, pX x' * pY y' * (selfCycle (((reducedChannel (CL1 x')).comp
        (reducedChannel (CL2 y'))).toCP.toLinearMap)).re) := by
  rw [CausalModel.cyclicProb_def, cycleWeight_twoCycleCausalModel,
    sum_cycleWeight_twoCycleCausalModel]
end TwoCycleModelSec

/-! #### Loop-induced correlations and prior shift (`gencyclic.tex:1065-1067`) -/

section LoopInducedCorrelations
/-- Bernoulli prior on `Bool` assigning `p` to `false` and `1 - p` to `true`. -/
def boolPrior (p : ℝ) (b : Bool) : ℝ := if b then 1 - p else p
@[simp] theorem boolPrior_false (p : ℝ) : boolPrior p false = p := rfl
@[simp] theorem boolPrior_true (p : ℝ) : boolPrior p true = 1 - p := rfl
theorem isProbDist_boolPrior {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : IsProbDist (boolPrior p) := by
  rw [isProbDist_iff]; refine ⟨fun b ↦ by cases b <;> simp <;> linarith, ?_⟩
  rw [Fintype.sum_bool, boolPrior_true, boolPrior_false]; ring
/-- Kraus operators $|(\mathrm{xor}\ \mathrm{flip}\ s, ())\rangle\langle s|$ for dephasing XOR. -/
def dephaseXorKraus (flip s : Bool) : CStarMatrix (Bool × Unit) Bool ℂ :=
  ofMatrix (Matrix.of fun out inp ↦ if out.1 = xor flip s ∧ inp = s then (1 : ℂ) else 0)
theorem sum_dephaseXorKraus_sq (flip : Bool) :
    ∑ s : Bool, (dephaseXorKraus flip s).conjTranspose * dephaseXorKraus flip s = 1 := by
  ext i j; rw [Fintype.sum_bool, CStarMatrix.add_apply, CStarMatrix.mul_apply,
    CStarMatrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  cases flip <;> cases i <;> cases j <;> simp [dephaseXorKraus]
/-- Dephasing copy (`flip = false`) / bit-flip (`flip = true`) CPTP channel on `Bool`. -/
noncomputable def dephaseXorChannel (flip : Bool) : QuantumChannel Bool (Bool × Unit) :=
  QuantumChannel.ofSchrodingerKraus (dephaseXorKraus flip) (sum_dephaseXorKraus_sq flip)
private lemma reducedChannel_dephaseXorChannel_stdBasis (flip b₁ b₂ : Bool) :
    reducedChannel (dephaseXorChannel flip) (stdBasis b₁ b₂) =
      if b₁ = b₂ then stdBasis (xor flip b₁) (xor flip b₁) else 0 := by
  ext a₁ a₂; rw [reducedChannel_apply, partialTraceRightCP_apply, Fintype.sum_unique,
    dephaseXorChannel, QuantumChannel.ofSchrodingerKraus_apply, Fintype.sum_bool,
    CStarMatrix.add_apply]
  cases flip <;> cases b₁ <;> cases b₂ <;> cases a₁ <;> cases a₂ <;>
    simp [dephaseXorKraus, CStarMatrix.mul_apply, stdBasis_apply]
/-- On `dephaseXorChannel`, the two-cycle self-cycle equals `2` when `x = y` and `0` otherwise. -/
theorem selfCycle_dephaseXorChannel_comp (x y : Bool) :
    selfCycle (((reducedChannel (dephaseXorChannel x)).comp
      (reducedChannel (dephaseXorChannel y))).toCP.toLinearMap) = if x = y then 2 else 0 := by
  change selfCycle ((reducedChannel (dephaseXorChannel x)).toCP.toLinearMap.comp
    (reducedChannel (dephaseXorChannel y)).toCP.toLinearMap) = _
  rw [selfCycle_comp_eq_sum]
  change (∑ a, ∑ a', ∑ d, ∑ d', reducedChannel (dephaseXorChannel y) (stdBasis a a') d d' *
    reducedChannel (dephaseXorChannel x) (stdBasis d d') a a') = _
  simp_rw [reducedChannel_dephaseXorChannel_stdBasis]
  cases x <;> cases y <;> simp [stdBasis_apply] <;> norm_num
/-- Concrete `Bool` instance of `twoCycleCausalModel` (`pX = boolPrior (1/2)`,
`pY = boolPrior (1/3)`) exhibiting loop-induced correlations and prior shift
(`gencyclic.tex:1065-1067`). -/
noncomputable abbrev twoCycleCorrModel : CausalModel twoCycleCausalGraph :=
  twoCycleCausalModel (isProbDist_boolPrior (p := 1 / 2) (by norm_num) (by norm_num))
    (isProbDist_boolPrior (p := 1 / 3) (by norm_num) (by norm_num))
    (QuantumObservable.stdBasisProj Unit) (QuantumObservable.stdBasisProj Unit)
    dephaseXorChannel dephaseXorChannel
/-- Construct a joint outcome of `twoCycleCorrModel` from `(x, y) : Bool × Bool`. -/
def twoCycleCorrOutcome (x y : Bool) : twoCycleCorrModel.JointOutcome
  | ⟨.M, _⟩ => () | ⟨.N, _⟩ => () | ⟨.X, _⟩ => x | ⟨.Y, _⟩ => y
  | ⟨.L1, hv⟩ => False.elim (twoCycle_mem_L1_unobs hv)
  | ⟨.L2, hv⟩ => False.elim (twoCycle_mem_L2_unobs hv)
private lemma sum_cycleWeight_twoCycleCorrModel :
    ∑ z : twoCycleCorrModel.JointOutcome, twoCycleCorrModel.cycleWeight z = 1 := by
  rw [sum_cycleWeight_twoCycleCausalModel, Fintype.sum_bool]
  simp_rw [Fintype.sum_bool, selfCycle_dephaseXorChannel_comp, boolPrior]; norm_num
theorem isConsistent_twoCycleCorrModel : twoCycleCorrModel.IsConsistent := by
  rw [CausalModel.isConsistent_iff, sum_cycleWeight_twoCycleCorrModel]; exact zero_lt_one
private lemma cyclicProb_twoCycleCorrModel (z : twoCycleCorrModel.JointOutcome) :
    twoCycleCorrModel.cyclicProb z = if z ⟨.X, twoCycle_mem_X_obs⟩ = z ⟨.Y, twoCycle_mem_Y_obs⟩
      then if z ⟨.X, twoCycle_mem_X_obs⟩ then 2 / 3 else 1 / 3 else 0 := by
  have hunit (b : Bool) : channelPOVMMap (dephaseXorChannel b)
      (QuantumObservable.stdBasisProj Unit) () = (reducedChannel (dephaseXorChannel b)).toCP := by
    rw [← sum_channelPOVMMap (dephaseXorChannel b) (QuantumObservable.stdBasisProj Unit)]
    refine CompletelyPositiveMap.ext fun ρ ↦ ?_
    rw [CompletelyPositiveMap.sumCP_apply, Fintype.sum_unique]
  rw [CausalModel.cyclicProb_def, sum_cycleWeight_twoCycleCorrModel, div_one,
    cycleWeight_twoCycleCausalModel, hunit, hunit]
  change boolPrior (1 / 2) _ * boolPrior (1 / 3) _ * (selfCycle (((reducedChannel _).comp
    (reducedChannel _)).toCP.toLinearMap)).re = _
  rw [selfCycle_dephaseXorChannel_comp]
  cases z ⟨.X, twoCycle_mem_X_obs⟩ <;> cases z ⟨.Y, twoCycle_mem_Y_obs⟩ <;> simp <;> norm_num
private lemma cylinderMarginal_twoCycleCorrModel (S : Set TwoCycleVertex)
    [DecidablePred (· ∈ S)] (x₀ y₀ : Bool) :
    cylinderMarginal twoCycleCorrModel.cyclicProb (obsSubset twoCycleCausalGraph S)
      (twoCycleCorrOutcome x₀ y₀) = ∑ x : Bool, ∑ y : Bool,
        (if (TwoCycleVertex.X ∈ S → x = x₀) ∧ (TwoCycleVertex.Y ∈ S → y = y₀) then (1 : ℝ) else 0)
          * (if x = y then (if x then 2 / 3 else 1 / 3) else 0) := by
  classical
  let eOut : Bool × Bool ≃ twoCycleCorrModel.JointOutcome :=
    ⟨fun p ↦ twoCycleCorrOutcome p.1 p.2,
     fun z ↦ (z ⟨.X, twoCycle_mem_X_obs⟩, z ⟨.Y, twoCycle_mem_Y_obs⟩), fun ⟨_, _⟩ ↦ rfl,
     fun z ↦ by funext ⟨v, hv⟩; rcases hv with rfl | rfl | rfl | rfl
                exacts [Subsingleton.elim _ _, Subsingleton.elim _ _, rfl, rfl]⟩
  rw [cylinderMarginal_eq_sum, ← eOut.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [show eOut (x, y) = twoCycleCorrOutcome x y from rfl]
  have hiff : (∀ v ∈ obsSubset twoCycleCausalGraph S,
      twoCycleCorrOutcome x y v = twoCycleCorrOutcome x₀ y₀ v) ↔
      (TwoCycleVertex.X ∈ S → x = x₀) ∧ (TwoCycleVertex.Y ∈ S → y = y₀) := by
    refine ⟨fun h ↦ ⟨fun hX ↦ h ⟨.X, twoCycle_mem_X_obs⟩ hX,
      fun hY ↦ h ⟨.Y, twoCycle_mem_Y_obs⟩ hY⟩, fun ⟨hX, hY⟩ ⟨v, hv⟩ hvS ↦ ?_⟩
    rcases hv with rfl | rfl | rfl | rfl; exacts [rfl, rfl, hX hvS, hY hvS]
  by_cases hc : (TwoCycleVertex.X ∈ S → x = x₀) ∧ (TwoCycleVertex.Y ∈ S → y = y₀)
  · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc, one_mul, cyclicProb_twoCycleCorrModel]; rfl
  · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc, zero_mul]
/-- **Prior-shift theorem** (`gencyclic.tex:1065`): $\mathrm{Pr}(X=\mathrm{true})_G = 2/3 \neq
p^X_{\mathrm{true}} = 1/2$. -/
theorem marginal_X_twoCycleCorrModel_ne_prior :
    cylinderMarginal twoCycleCorrModel.cyclicProb (obsSubset twoCycleCausalGraph {.X})
        (twoCycleCorrOutcome true false) ≠ boolPrior (1 / 2) true := by
  rw [cylinderMarginal_twoCycleCorrModel, Fintype.sum_bool]; simp_rw [Fintype.sum_bool]
  simp only [Set.mem_singleton_iff, reduceCtorEq, IsEmpty.forall_iff, and_true, forall_const,
    boolPrior_true]; norm_num
/-- **Joint prior-shift theorem** (`gencyclic.tex:1066`): $\mathrm{Pr}(X=\mathrm{true},
Y=\mathrm{false})_G = 0 \neq p^X_{\mathrm{true}} p^Y_{\mathrm{false}}$. -/
theorem marginal_XY_twoCycleCorrModel_ne_mul_prior :
    cylinderMarginal twoCycleCorrModel.cyclicProb (obsSubset twoCycleCausalGraph {.X, .Y})
        (twoCycleCorrOutcome true false) ≠ boolPrior (1 / 2) true * boolPrior (1 / 3) false := by
  rw [cylinderMarginal_twoCycleCorrModel, Fintype.sum_bool]; simp_rw [Fintype.sum_bool]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_false, or_true,
    forall_const, boolPrior_true, boolPrior_false]; norm_num
/-- **Loop-induced correlation theorem** (`gencyclic.tex:1066-1067`): $X$ and $Y$ fail to be
independent (`Pr(x, y)_G ≠ Pr(x)_G Pr(y)_G`) under `twoCycleCorrModel.cyclicProb`. -/
theorem not_configCondIndep_X_Y_twoCycleCorrModel :
    ¬ configCondIndep (twoCycleCorrModel.isProbDist_cyclicProb isConsistent_twoCycleCorrModel)
        (obsSubset twoCycleCausalGraph {.X}) (obsSubset twoCycleCausalGraph {.Y}) ∅ := by
  rw [configCondIndep_iff_cylinderMarginal_of_disjoint
    (twoCycleCorrModel.isProbDist_cyclicProb isConsistent_twoCycleCorrModel)
    (disjoint_obsSubset (Set.disjoint_singleton.mpr (by decide)))]
  intro hall; have h := hall (twoCycleCorrOutcome true false)
  have h1 : obsSubset twoCycleCausalGraph {.X} ∪ obsSubset twoCycleCausalGraph {.Y} ∪ ∅ =
      obsSubset twoCycleCausalGraph {.X, .Y} := by rw [Set.union_empty]; rfl
  rw [h1, Set.union_empty, Set.union_empty, cylinderMarginal_empty,
    (twoCycleCorrModel.isProbDist_cyclicProb isConsistent_twoCycleCorrModel).sum_eq_one, mul_one,
    cylinderMarginal_twoCycleCorrModel {.X, .Y}, cylinderMarginal_twoCycleCorrModel {.X},
    cylinderMarginal_twoCycleCorrModel {.Y}] at h
  simp only [Fintype.sum_bool, Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_false,
    or_true, IsEmpty.forall_iff, forall_const, and_true, true_and] at h
  norm_num at h
end LoopInducedCorrelations
end TwoCycleExample

/-! ### 3. Section 6: Markovianity, Linearity, and Post-Selection (`gencyclic.tex:1395-1470`) -/

section MarkovAndLinearity
namespace CausalModel
variable {V : Type*} [Fintype V] {CG : CausalGraph V}
  (CM : CausalModel CG) [Fintype CG.observed] [DecidableEq CG.observed]
/-- **Corollary 18** (`gencyclic.tex:1446-1457, 1462, 1468-1469`): equivalence of probabilistic
Markovianity, unit total cycle weight, mechanism-independent post-selection success probability,
and the $1/d_e^2$ Bell / linear P-CTC success probability criterion. -/
theorem isProbabilisticallyMarkov_tfae : List.TFAE
      [ CM.IsProbabilisticallyMarkov, ∑ x : CM.JointOutcome, CM.cycleWeight x = 1,
        ∀ (E_split : Set CG.graph.arcSet) [Fintype E_split]
          (hsplit : IsValidSplitSet CG.graph E_split) (P : TeleProtocolChoice CM E_split),
          successProb CM hsplit P = ∏ e : E_split, (P.prot e).prob,
        ∀ (E_split : Set CG.graph.arcSet) [Fintype E_split]
          (hsplit : IsValidSplitSet CG.graph E_split),
          successProb CM hsplit (TeleProtocolChoice.bell CM E_split) =
            ∏ e : E_split, (1 / (Fintype.card (CM.EdgeBasis e.1) : ℝ) ^ 2) ] := by
  tfae_have 1 ↔ 2 := CM.isProbabilisticallyMarkov_iff_sum_cycleWeight_eq_one
  tfae_have 2 → 3 := fun hsum E_split _ hsplit P ↦ by
    rw [successProb_eq_prod_prob_mul_sum_cycleWeight CM hsplit P, hsum, mul_one]
  tfae_have 3 → 4 := fun h3 E_split _ hsplit ↦
    h3 E_split hsplit (TeleProtocolChoice.bell CM E_split)
  tfae_have 4 → 2 := fun h4 ↦ by
    have : Finite CG.graph.arcSet := Set.toFinite _
    let _ : Fintype (Set.univ : Set CG.graph.arcSet) := Fintype.ofFinite _
    have hu := h4 Set.univ (isValidSplitSet_univ CG.graph)
    rw [successProb_eq_prod_prob_mul_sum_cycleWeight CM (isValidSplitSet_univ CG.graph)
      (TeleProtocolChoice.bell CM Set.univ)] at hu
    have hp : 0 < ∏ e : (Set.univ : Set CG.graph.arcSet),
        ((TeleProtocolChoice.bell CM Set.univ).prot e).prob :=
      Finset.prod_pos fun e _ ↦ ((TeleProtocolChoice.bell CM Set.univ).prot e).prob_pos
    exact mul_left_cancel₀ hp.ne' (hu.trans (mul_one _).symm)
  tfae_finish
theorem isProbabilisticallyMarkov_iff_forall_successProb_eq_prod :
    CM.IsProbabilisticallyMarkov ↔ ∀ (E_split : Set CG.graph.arcSet) [Fintype E_split]
      (hsplit : IsValidSplitSet CG.graph E_split) (P : TeleProtocolChoice CM E_split),
      successProb CM hsplit P = ∏ e : E_split, (P.prot e).prob :=
  CM.isProbabilisticallyMarkov_tfae.out 1 3
theorem isProbabilisticallyMarkov_implies_successProb_eq_prod
    (hM : CM.IsProbabilisticallyMarkov) {E_split : Set CG.graph.arcSet} [Fintype E_split]
    (hsplit : IsValidSplitSet CG.graph E_split) (P : TeleProtocolChoice CM E_split) :
    successProb CM hsplit P = ∏ e : E_split, (P.prot e).prob := by
  rw [successProb_eq_prod_prob_mul_sum_cycleWeight CM hsplit P,
    CM.isProbabilisticallyMarkov_iff_sum_cycleWeight_eq_one.mp hM, mul_one]
theorem isProbabilisticallyMarkov_iff_forall_bell_successProb_eq_prod :
    CM.IsProbabilisticallyMarkov ↔ ∀ (E_split : Set CG.graph.arcSet) [Fintype E_split]
      (hsplit : IsValidSplitSet CG.graph E_split),
      successProb CM hsplit (TeleProtocolChoice.bell CM E_split) =
        ∏ e : E_split, (1 / (Fintype.card (CM.EdgeBasis e.1) : ℝ) ^ 2) :=
  CM.isProbabilisticallyMarkov_tfae.out 1 4
/-- **Constant-denominator linearity theorem** (`gencyclic.tex:1464-1465`): if total cycle weight
equals `c > 0`, then `CM` is consistent and `CM.cyclicProb x = c⁻¹ * CM.cycleWeight x`. -/
theorem isConsistent_and_cyclicProb_eq_inv_mul_of_sum_cycleWeight_eq
    {c : ℝ} (hsum : ∑ x : CM.JointOutcome, CM.cycleWeight x = c) (hc : 0 < c) :
    CM.IsConsistent ∧ ∀ x : CM.JointOutcome, CM.cyclicProb x = c⁻¹ * CM.cycleWeight x :=
  ⟨CM.isConsistent_iff.mpr (hsum.symm ▸ hc),
    fun x ↦ by rw [CM.cyclicProb_def, hsum, div_eq_inv_mul]⟩
end CausalModel
theorem isProbabilisticallyMarkov_twoCycleCorrModel :
    twoCycleCorrModel.IsProbabilisticallyMarkov :=
  twoCycleCorrModel.isProbabilisticallyMarkov_iff_sum_cycleWeight_eq_one.mpr
    sum_cycleWeight_twoCycleCorrModel
/-- Consistent non-Markovian cyclic witness (`c = 2 ≠ 1`, `gencyclic.tex:1464-1465`). -/
theorem exists_consistent_not_isProbabilisticallyMarkov_selfCycle :
    ∃ CM : CausalModel.{0, 0, 0, 0} selfCycleCausalGraph,
      CM.IsConsistent ∧ ¬ CM.IsProbabilisticallyMarkov := by
  let CM := selfCycleCausalModel (dephaseXorChannel false) (QuantumObservable.stdBasisProj Unit)
  have hsum : (selfCycle (reducedChannel (dephaseXorChannel false)).toCP.toLinearMap).re = 2 := by
    rw [selfCycle_eq_sum, Fintype.sum_bool]; simp_rw [Fintype.sum_bool]
    change (reducedChannel (dephaseXorChannel false) (stdBasis true true) true true +
      reducedChannel (dephaseXorChannel false) (stdBasis true false) true false +
      (reducedChannel (dephaseXorChannel false) (stdBasis false true) false true +
      reducedChannel (dephaseXorChannel false) (stdBasis false false) false false)).re = 2
    simp_rw [reducedChannel_dephaseXorChannel_stdBasis]; simp [stdBasis_apply]; norm_num
  refine ⟨CM, ?_, ?_⟩
  · rw [isConsistent_selfCycleCausalModel_iff, hsum]; norm_num
  · rw [CM.isProbabilisticallyMarkov_iff_sum_cycleWeight_eq_one,
      sum_cycleWeight_selfCycleCausalModel, hsum]; norm_num
end MarkovAndLinearity
end Papers.arxiv_2502_04168
