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
public import Papers.arxiv_2502_04168.QuantumFrameworks
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
/-!
# Faithful Mapping of `BLOQCMTensor` to Cyclic Quantum Causal Models

Formalizes Section 5 (`\label{sec:quantum aspects}`, `gencyclic.tex:2064-2152`) faithful mapping
of `BLOQCMTensor` to cyclic quantum causal models (`bloMappedCausalModel`, `arXiv:2502.04168v1`)
under standard Lean axioms: equality of self-cycle weights and cyclic probabilities with `bloProb`,
consistency and probabilistic Markovianity, `IsFaithfulMapping` (Definition 20), specialization to
acyclic Costa–Shrapnel models, and the 10-vertex 4-party `Fin 4` example
(`gencyclic.tex:2084-2113`). See `ProcessMatrixMapping.lean` for the generic `(2N + 1)`-vertex
process-matrix mapping. Source discrepancies: none.
-/
public section
noncomputable section
namespace Papers.arxiv_2502_04168
open scoped BigOperators ComplexOrder CStarAlgebra Kronecker Matrix MatrixOrder
open QuantumInformation
open CStarMatrix (ofMatrix stdBasis trace partialTraceLeftLinearMap partialTraceRightLinearMap
  partialTraceRightCP ofMatrix_apply stdBasis_apply trace_def trace_stdBasis trace_mul_stdBasis
  trace_sum trace_smul partialTraceLeftLinearMap_apply partialTraceRightLinearMap_apply
  partialTraceRightCP_apply matrix_eq_sum_stdBasis one_eq_sum_stdBasis stdBasis_diag_nonneg
  isDensityMatrix_pure_stdBasis)
open Finset (sum_congr sum_eq_zero sum_comm mul_sum sum_mul prod_congr prod_eq_one prod_eq_zero
  mem_univ)

section PrivateHelpers

private lemma nonempty_outX_of_instrument {InB OutB OutX : Type*} [Fintype InB]
    [Nonempty InB] [Fintype OutB] [Fintype OutX] (I : QuantumInstrument InB OutB OutX) :
    Nonempty OutX := by
  classical
  by_contra hne
  have : IsEmpty OutX := not_nonempty_iff.mp hne
  have htr : trace (I.totalChannel (stdBasis (Classical.arbitrary InB)
      (Classical.arbitrary InB))) = 1 := by
    rw [I.totalChannel.trace_map, trace_stdBasis, ite_eq_left rfl]
  rw [I.totalChannel_apply, Finset.univ_eq_empty, Finset.sum_empty, CStarMatrix.trace_zero] at htr
  exact zero_ne_one htr

private lemma obs_vertexCPMap_eq {V : Type*} [Fintype V] {CG : CausalGraph V}
    (CM : CausalModel CG) (y : CM.JointOutcome) (v : CG.observed)
    (hv : outEdges CG.graph v.1 = ∅)
    (b b' : EdgeConfig CM.EdgeBasis (inEdges CG.graph v.1))
    (c c' : EdgeConfig CM.EdgeBasis (outEdges CG.graph v.1))
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (eIn : EdgeConfig CM.EdgeBasis (inEdges CG.graph v.1) ≃ Ω) (x₀ : Ω)
    (hPOVM : CM.obsPOVM v (y v) = reindexOp eIn.symm (stdBasis x₀ x₀)) :
    CM.vertexCPMap y v.1 (stdBasis b b') c c' =
      if eIn b = x₀ ∧ eIn b' = x₀ then (1 : ℂ) else 0 := by
  rw [CM.vertexCPMap_of_mem_observed y v.2, CausalModel.obsCPMap_apply]
  have hU : Unique (EdgeConfig CM.EdgeBasis (outEdges CG.graph v.1)) :=
    (edgeConfigEqEquiv CM.EdgeBasis hv).unique
  rw [Subsingleton.elim c (CM.broadcastConfig v (y v)),
    Subsingleton.elim c' (CM.broadcastConfig v (y v)), CStarMatrix.smul_apply, smul_eq_mul,
    hPOVM, trace_mul_stdBasis, reindexOp_apply, Equiv.symm_symm, stdBasis_apply]
  simp only [stdBasis_apply, and_self, ↓reduceIte, mul_one, @eq_comm _ _ x₀, and_comm]

private lemma xCollapse_sum {Pty : Type*} [Fintype Pty] [DecidableEq Pty] {OutX : Pty → Type*}
    [∀ i, Fintype (OutX i)] [∀ i, DecidableEq (OutX i)] (x : ∀ i, OutX i)
    (g : (∀ i, OutX i) → ℂ) :
    (∑ xC : ∀ i, OutX i, ∑ xC' : ∀ i, OutX i,
      (∏ i : Pty, if xC i = x i ∧ xC' i = x i then (1 : ℂ) else 0) *
        if xC = xC' then g xC else 0) = g x := by
  rw [Fintype.sum_eq_single x (fun xC hxC ↦ sum_eq_zero fun _ _ ↦ by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hxC
      rw [prod_eq_zero (mem_univ i₀) (by simp [hi₀]), zero_mul]),
    Fintype.sum_eq_single x (fun xC' hxC' ↦ by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hxC'
      rw [prod_eq_zero (mem_univ i₀) (by simp [hi₀]), zero_mul])]
  simp

private lemma sum_equiv_two {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (f : α → α → ℂ) :
    (∑ a, ∑ a', f a a') = ∑ b, ∑ b', f (e.symm b) (e.symm b') :=
  Fintype.sum_equiv e _ (fun b ↦ ∑ b', f (e.symm b) (e.symm b')) fun a ↦
    Fintype.sum_equiv e _ (fun b' ↦ f (e.symm (e a)) (e.symm b')) fun a' ↦ by
      rw [e.symm_apply_apply, e.symm_apply_apply]

private lemma sum6_reorder {α₁ α₂ α₃ β₁ β₂ β₃ : Type*} [Fintype α₁] [Fintype α₂] [Fintype α₃]
    [Fintype β₁] [Fintype β₂] [Fintype β₃] (f : α₁ → α₂ → α₃ → β₁ → β₂ → β₃ → ℂ) :
    (∑ a₁, ∑ a₂, ∑ a₃, ∑ b₁, ∑ b₂, ∑ b₃, f a₁ a₂ a₃ b₁ b₂ b₃) =
      ∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂, ∑ a₃, ∑ b₃, f a₁ a₂ a₃ b₁ b₂ b₃ :=
  sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by
    rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_comm

end PrivateHelpers

/-! ### 1. Faithful Mapping of `BLOQCMTensor` (`gencyclic.tex:2064-2152`) -/

section BLOMapping

section BLOCopies
universe u₁ u₂ u₃ u₄
variable {Pty : Type u₁} [Fintype Pty] [DecidableEq Pty] {G : Digraph Pty}
  {EdgeBasis : G.arcSet → Type u₂} [∀ e, Fintype (EdgeBasis e)] [∀ e, DecidableEq (EdgeBasis e)]
  [∀ e, Nonempty (EdgeBasis e)] {InB : Pty → Type u₃} [∀ i, Fintype (InB i)]
  [∀ i, DecidableEq (InB i)] [∀ i, Nonempty (InB i)] {OutX : Pty → Type u₄}
  [∀ i, Fintype (OutX i)]

private def bloUnivConfigEquiv (nonTriv : Set Pty)
    (hTriv : ∀ i, i ∉ nonTriv → Subsingleton (InB i) ∧ inEdges G i = ∅)
    (hAdj : ∀ i j, G.Adj i j → j ∈ nonTriv) :
    EdgeConfig (bloEdgeBasisFn EdgeBasis InB OutX nonTriv) Set.univ ≃
      (∀ i : Pty, InB i) × (∀ k : Pty, EdgeConfig EdgeBasis (outEdges G k)) ×
        (∀ i : Pty, OutX i) where
  toFun b :=
    (fun i ↦ @dite _ (i ∈ nonTriv) (Classical.propDecidable _)
      (fun hi ↦ (b.coord ⟨⟨(.sigma ⟨i, hi⟩, .lab i), rfl⟩, trivial⟩).down)
      (fun _ ↦ Classical.arbitrary (InB i)),
     fun k ↦ ⟨fun ⟨⟨⟨u, v⟩, huv⟩, hu⟩ ↦ by
      obtain rfl : u = k := mem_outEdges_iff.mp hu
      exact (b.coord ⟨⟨(.lab u, .sigma ⟨v, hAdj u v huv⟩), huv⟩, trivial⟩).down⟩,
     fun i ↦ (b.coord ⟨⟨(.lab i, .obs i), rfl⟩, trivial⟩).down)
  invFun p := ⟨fun ⟨a, _⟩ ↦ match a with
    | ⟨(.lab u, .sigma j), h⟩ => ULift.up ((p.2.1 u).coord ⟨⟨(u, j.1), h⟩, rfl⟩)
    | ⟨(.sigma j, .lab i), h⟩ => ULift.up ((h : j.1 = i) ▸ p.1 j.1)
    | ⟨(.lab k, .obs i), h⟩ => ULift.up ((h : k = i) ▸ p.2.2 i)
    | ⟨(.lab _, .lab _), h⟩ | ⟨(.sigma _, .sigma _), h⟩ | ⟨(.sigma _, .obs _), h⟩
    | ⟨(.obs _, _), h⟩ => False.elim h⟩
  left_inv b := by
    ext ⟨⟨⟨x, y⟩, h⟩, _⟩; cases x with
    | lab u => cases y with
      | sigma j => rfl
      | obs k => obtain rfl : u = k := h; rfl
      | lab _ => exact False.elim h
    | sigma j => cases y with
      | lab i =>
        obtain rfl : j.1 = i := h; dsimp only; rw [@dite_eq_left _ (Classical.propDecidable _) j.2]
      | sigma _ | obs _ => exact False.elim h
    | obs _ => cases y <;> exact False.elim h
  right_inv p := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · funext i; dsimp only; by_cases hi : i ∈ nonTriv
      · rw [@dite_eq_left _ (Classical.propDecidable _) hi]
      · rw [@dite_eq_right _ (Classical.propDecidable _) hi]; exact (hTriv i hi).1.elim _ _
    · funext k; ext ⟨⟨⟨u, v⟩, huv⟩, hu⟩; cases mem_outEdges_iff.mp hu; rfl

end BLOCopies

section BLOModel
universe u₁ u₂ u₃ u₄
variable {Pty : Type u₁} [Fintype Pty] [DecidableEq Pty] {G : Digraph Pty}
  {EdgeBasis : G.arcSet → Type u₂} [∀ e, Fintype (EdgeBasis e)] [∀ e, DecidableEq (EdgeBasis e)]
  [∀ e, Nonempty (EdgeBasis e)] {InB : Pty → Type u₃} [∀ i, Fintype (InB i)]
  [∀ i, DecidableEq (InB i)] [∀ i, Nonempty (InB i)] {OutX : Pty → Type u₄}
  [∀ i, Fintype (OutX i)]

/-- Party index extracted from an observed vertex of `bloMappedCausalGraph`. -/
@[expose] def bloObsPty {nonTriv : Set Pty} {v : BLOMappedVertex Pty nonTriv}
    (hv : v ∈ (bloMappedCausalGraph G nonTriv).observed) : Pty :=
  match v with
  | .obs i => i
  | .lab _ => False.elim (by rcases hv with ⟨_, h⟩; cases h)
  | .sigma _ => False.elim (by rcases hv with ⟨_, h⟩; cases h)

/-- Internal CPTP mechanism at an unobserved vertex of `bloMappedCausalModel`. -/
def bloMappedUnobsChannel (M : BLOQCMTensor G EdgeBasis InB) (nonTriv : Set Pty)
    (hTriv : ∀ i, i ∉ nonTriv → Subsingleton (InB i) ∧ inEdges G i = ∅)
    (hAdj : ∀ i j, G.Adj i j → j ∈ nonTriv)
    (inst : ∀ i : Pty, QuantumInstrument (InB i) (EdgeConfig EdgeBasis (outEdges G i)) (OutX i))
    (v : (bloMappedCausalGraph G nonTriv).unobserved) :
    QuantumChannel
      (EdgeConfig (bloEdgeBasisFn EdgeBasis InB OutX nonTriv)
        (inEdges (bloMappedDigraph G nonTriv) v.1))
      (EdgeConfig (bloEdgeBasisFn EdgeBasis InB OutX nonTriv)
        (outEdges (bloMappedDigraph G nonTriv) v.1)) :=
  match hv : v.1 with
  | .lab i =>
    let _ := Classical.decEq (OutX i)
    QuantumChannel.mk
      (reindexCP (bloLabInEquiv hTriv i).symm (bloLabOutEquiv hAdj i).symm
        (dilatedInstrumentChannel (inst i)).toCP)
      (isTracePreserving_reindexCP _ _ (dilatedInstrumentChannel (inst i)).isTracePreserving)
  | .sigma j => QuantumChannel.mk
      (reindexCP (bloSigmaInEquiv nonTriv j).symm (bloSigmaOutEquiv nonTriv j).symm
        (M.chan j.1).toCP)
      (isTracePreserving_reindexCP _ _ (M.chan j.1).isTracePreserving)
  | .obs i => False.elim (v.2 ⟨i, hv.symm⟩)

/-- Internal POVM at an observed vertex of `bloMappedCausalModel`. -/
def bloMappedObsPOVM (nonTriv : Set Pty)
    (v : (bloMappedCausalGraph G nonTriv).observed) :
    QuantumObservable
      (EdgeConfig (bloEdgeBasisFn EdgeBasis InB OutX nonTriv)
        (inEdges (bloMappedDigraph G nonTriv) v.1))
      (OutX (bloObsPty v.2)) :=
  match v with
  | ⟨.obs i, _⟩ =>
    let _ := Classical.decEq (OutX i)
    (QuantumObservable.mk
      (fun x : OutX i ↦ reindexOp (bloObsInEquiv nonTriv i).symm (stdBasis x x))
      (fun x ↦ (reindexOp_nonneg_iff _ _).mpr (stdBasis_diag_nonneg x))
      (by
        rw [← map_sum, ← one_eq_sum_stdBasis, reindexOp_one]) :
      QuantumObservable
        (EdgeConfig (bloEdgeBasisFn EdgeBasis InB OutX nonTriv)
          (inEdges (bloMappedDigraph G nonTriv) (.obs i)))
        (OutX i))
  | ⟨.lab _, hv⟩ | ⟨.sigma _, hv⟩ => False.elim (by rcases hv with ⟨_, h⟩; cases h)

/-- Outgoing classical edges of `bloMappedUnobsChannel` decohere in the outcome basis. -/
theorem decohere_bloMappedUnobsChannel (M : BLOQCMTensor G EdgeBasis InB) (nonTriv : Set Pty)
    (hTriv : ∀ i, i ∉ nonTriv → Subsingleton (InB i) ∧ inEdges G i = ∅)
    (hAdj : ∀ i j, G.Adj i j → j ∈ nonTriv)
    (inst : ∀ i : Pty, QuantumInstrument (InB i) (EdgeConfig EdgeBasis (outEdges G i)) (OutX i))
    (v : (bloMappedCausalGraph G nonTriv).unobserved) :
    (decohereChannel (EdgeBasis := bloEdgeBasisFn EdgeBasis InB OutX nonTriv)
      (outEdges (bloMappedDigraph G nonTriv) v.1)
      (outClassicalEdges (bloMappedCausalGraph G nonTriv) v.1)).comp
      (bloMappedUnobsChannel M nonTriv hTriv hAdj inst v) =
      bloMappedUnobsChannel M nonTriv hTriv hAdj inst v := by
  classical
  ext ρ c c'
  rw [QuantumChannel.comp_apply, decohereChannel_apply]
  by_cases hDec : ∀ e : outEdges (bloMappedDigraph G nonTriv) v.1,
      e.1 ∈ outClassicalEdges (bloMappedCausalGraph G nonTriv) v.1 → c.coord e = c'.coord e
  · rw [@ite_eq_left _ (Classical.propDecidable _) hDec]
  · rw [@ite_eq_right _ (Classical.propDecidable _) hDec]
    push Not at hDec
    obtain ⟨⟨e, he⟩, heCl, hneC⟩ := hDec
    rcases v with ⟨v1, hv1⟩; dsimp only at ρ c c' he heCl hneC ⊢
    cases v1 with
    | obs i => exact False.elim (hv1 ⟨i, rfl⟩)
    | sigma j =>
      exfalso; obtain ⟨k, hk⟩ := heCl.2
      exact absurd (mem_outEdges_iff.mp he |>.symm.trans (congrArg Prod.fst hk)) (by simp)
    | lab i =>
      obtain ⟨k, hk⟩ := heCl.2
      obtain rfl : i = k :=
        BLOMappedVertex.lab.inj ((mem_outEdges_iff.mp he).symm.trans (congrArg Prod.fst hk))
      have he0 : e = ⟨(.lab i, .obs i), rfl⟩ := Subtype.ext hk; subst he0
      have hneOut : (bloLabOutEquiv hAdj i c).2 ≠ (bloLabOutEquiv hAdj i c').2 :=
        fun hEq ↦ hneC (congrArg ULift.up hEq)
      dsimp only [bloMappedUnobsChannel]
      rw [QuantumChannel.mk_apply, reindexCP_apply, reindexOp_apply]
      simp only [Equiv.symm_symm]
      rw [QuantumChannel.toCP_apply, dilatedInstrumentChannel_apply, ite_eq_right hneOut]

/-- Mapped cyclic `CausalModel` on `bloMappedCausalGraph G nonTriv` associated with a
`BLOQCMTensor` and a family of local quantum instruments (`gencyclic.tex:2071-2080`). -/
@[expose] def bloMappedCausalModel (M : BLOQCMTensor G EdgeBasis InB) (nonTriv : Set Pty)
    (hTriv : ∀ i, i ∉ nonTriv → Subsingleton (InB i) ∧ inEdges G i = ∅)
    (hAdj : ∀ i j, G.Adj i j → j ∈ nonTriv)
    (inst : ∀ i : Pty, QuantumInstrument (InB i) (EdgeConfig EdgeBasis (outEdges G i)) (OutX i)) :
    CausalModel (bloMappedCausalGraph G nonTriv) :=
  let _ : ∀ i, Nonempty (OutX i) := fun i ↦ by
    classical
    by_contra hne
    have : IsEmpty (OutX i) := not_nonempty_iff.mp hne
    let d := Classical.arbitrary (InB i)
    have htr : trace ((inst i).totalChannel (stdBasis d d)) = 1 := by
      rw [(inst i).totalChannel.trace_map, trace_stdBasis, ite_eq_left rfl]
    rw [(inst i).totalChannel_apply, Finset.univ_eq_empty, Finset.sum_empty,
      CStarMatrix.trace_zero] at htr
    exact zero_ne_one htr
  { EdgeBasis := bloEdgeBasisFn EdgeBasis InB OutX nonTriv
    edgeBasisFintype := fun _ ↦ inferInstance
    edgeBasisDecidableEq := fun _ ↦ inferInstance
    edgeBasisNonempty := fun _ ↦ inferInstance
    ObsOutcome := fun v ↦ OutX (bloObsPty v.2)
    obsOutcomeFintype := fun _ ↦ inferInstance
    obsOutcomeDecidableEq := fun _ ↦ Classical.decEq _
    obsOutcomeNonempty := fun _ ↦ inferInstance
    ClassicalOutcome := fun e ↦ bloEdgeBasisFn EdgeBasis InB OutX nonTriv e.1
    classicalOutcomeFintype := fun _ ↦ inferInstance
    classicalBasisEquiv := fun _ ↦ Equiv.refl _
    obsOutBasisEquiv := fun v e he ↦ by
      exfalso; rcases v.2 with ⟨i, hi⟩; rw [← hi, mem_outEdges_iff] at he
      exact (show (bloMappedDigraph G nonTriv).Adj (.obs i) e.1.2 from he ▸ e.2).elim
    unobsChannel := bloMappedUnobsChannel M nonTriv hTriv hAdj inst
    unobs_decohere := fun v _ ↦ decohere_bloMappedUnobsChannel M nonTriv hTriv hAdj inst v
    obsPOVM := bloMappedObsPOVM nonTriv }

/-- Canonical identification between joint outcomes of `bloMappedCausalModel` and `∀ i, OutX i`. -/
@[expose] def bloMappedOutcomeEquiv (M : BLOQCMTensor G EdgeBasis InB) (nonTriv : Set Pty)
    (hTriv : ∀ i, i ∉ nonTriv → Subsingleton (InB i) ∧ inEdges G i = ∅)
    (hAdj : ∀ i j, G.Adj i j → j ∈ nonTriv)
    (inst : ∀ i : Pty, QuantumInstrument (InB i) (EdgeConfig EdgeBasis (outEdges G i)) (OutX i)) :
    (bloMappedCausalModel M nonTriv hTriv hAdj inst).JointOutcome ≃ ∀ i : Pty, OutX i where
  toFun y i := y ⟨.obs i, ⟨i, rfl⟩⟩
  invFun x v := match v with
    | ⟨.obs i, _⟩ => x i
    | ⟨.lab _, hv⟩ | ⟨.sigma _, hv⟩ => False.elim (by rcases hv with ⟨_, h⟩; cases h)
  left_inv y := by
    funext ⟨v, hv⟩; cases v with
    | obs _ => rfl
    | lab _ | sigma _ => exfalso; rcases hv with ⟨_, h⟩; cases h
  right_inv _ := rfl

@[simp] theorem bloMappedOutcomeEquiv_apply (M : BLOQCMTensor G EdgeBasis InB)
    (nonTriv : Set Pty) (hTriv : ∀ i, i ∉ nonTriv → Subsingleton (InB i) ∧ inEdges G i = ∅)
    (hAdj : ∀ i j, G.Adj i j → j ∈ nonTriv)
    (inst : ∀ i : Pty, QuantumInstrument (InB i) (EdgeConfig EdgeBasis (outEdges G i)) (OutX i))
    (y : (bloMappedCausalModel M nonTriv hTriv hAdj inst).JointOutcome) (i : Pty) :
    bloMappedOutcomeEquiv M nonTriv hTriv hAdj inst y i = y ⟨.obs i, ⟨i, rfl⟩⟩ := rfl

private lemma blo_trivial_channel_one (M : BLOQCMTensor G EdgeBasis InB) (nonTriv : Set Pty)
    (hTriv : ∀ i, i ∉ nonTriv → Subsingleton (InB i) ∧ inEdges G i = ∅)
    {i : Pty} (hi : i ∉ nonTriv)
    (aOut aOut' : ∀ k : Pty, EdgeConfig EdgeBasis (outEdges G k)) (aIn aIn' : ∀ k : Pty, InB k) :
    M.chan i (stdBasis (bloInCfg aOut i) (bloInCfg aOut' i)) (aIn i) (aIn' i) = 1 := by
  let _ : Unique (InB i) := ⟨⟨Classical.arbitrary _⟩, fun a ↦ (hTriv i hi).1.elim a _⟩
  let _ : Unique (EdgeConfig EdgeBasis (inEdges G i)) :=
    (edgeConfigEqEquiv EdgeBasis (hTriv i hi).2).unique
  have h1 : stdBasis (bloInCfg aOut i) (bloInCfg aOut' i) =
      (1 : CStarMatrix (EdgeConfig EdgeBasis (inEdges G i))
        (EdgeConfig EdgeBasis (inEdges G i)) ℂ) := by
    rw [Subsingleton.elim (bloInCfg aOut i) default,
      Subsingleton.elim (bloInCfg aOut' i) default, one_eq_sum_stdBasis, Fintype.sum_unique]
  have htr : trace (M.chan i (1 : CStarMatrix _ _ ℂ)) = 1 := by
    rw [(M.chan i).trace_map, CStarMatrix.trace_one, Fintype.card_unique, Nat.cast_one]
  rw [h1, Subsingleton.elim (aIn i) default, Subsingleton.elim (aIn' i) default]
  simpa [trace_def, Matrix.trace, Fintype.sum_unique] using htr

private lemma blo_prod_nonTriv_eq_processMatrix (M : BLOQCMTensor G EdgeBasis InB)
    (nonTriv : Set Pty) [Fintype nonTriv]
    (hTriv : ∀ i, i ∉ nonTriv → Subsingleton (InB i) ∧ inEdges G i = ∅)
    (aOut aOut' : ∀ k : Pty, EdgeConfig EdgeBasis (outEdges G k)) (aIn aIn' : ∀ k : Pty, InB k) :
    (∏ j : nonTriv, M.chan j.1 (stdBasis (bloInCfg aOut j.1) (bloInCfg aOut' j.1))
        (aIn j.1) (aIn' j.1)) = M.processMatrix (aIn, aOut) (aIn', aOut') := by
  classical
  rw [BLOQCMTensor.processMatrix_apply,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Pty ↦ i ∈ nonTriv)]
  rw [prod_eq_one (fun i hi ↦ blo_trivial_channel_one M nonTriv hTriv
    (Finset.mem_filter.mp hi).2 aOut aOut' aIn aIn'), mul_one]
  exact (Finset.prod_subtype (Finset.univ.filter (fun i : Pty ↦ i ∈ nonTriv))
    (fun _ ↦ by simp)
    (fun i ↦ M.chan i (stdBasis (bloInCfg aOut i) (bloInCfg aOut' i)) (aIn i) (aIn' i))).symm

/-- Self-cycle contraction of `bloMappedCausalModel` equals the Born trace of
`M.processMatrix` against `jointChoiTranspose` (`gencyclic.tex:2148-2151`). -/
theorem selfCycle_maxOpenCPMap_bloMappedCausalModel_eq (M : BLOQCMTensor G EdgeBasis InB)
    (nonTriv : Set Pty) (hTriv : ∀ i, i ∉ nonTriv → Subsingleton (InB i) ∧ inEdges G i = ∅)
    (hAdj : ∀ i j, G.Adj i j → j ∈ nonTriv)
    (inst : ∀ i : Pty, QuantumInstrument (InB i) (EdgeConfig EdgeBasis (outEdges G i)) (OutX i))
    (y : (bloMappedCausalModel M nonTriv hTriv hAdj inst).JointOutcome) :
    selfCycle ((bloMappedCausalModel M nonTriv hTriv hAdj inst).maxOpenCPMap y).toLinearMap =
      trace (M.processMatrix * jointChoiTranspose
        fun i ↦ inst i (bloMappedOutcomeEquiv M nonTriv hTriv hAdj inst y i)) := by
  classical
  have : Finite nonTriv := Subtype.finite
  let _ : Fintype nonTriv := Fintype.ofFinite nonTriv
  let _ : ∀ i, Nonempty (OutX i) := fun i ↦ nonempty_outX_of_instrument (inst i)
  let CM' := bloMappedCausalModel M nonTriv hTriv hAdj inst
  let x : ∀ i, OutX i := bloMappedOutcomeEquiv M nonTriv hTriv hAdj inst y
  let eU := bloUnivConfigEquiv (EdgeBasis := EdgeBasis) (InB := InB) (OutX := OutX)
    nonTriv hTriv hAdj
  let eVert : BLOMappedVertex Pty nonTriv ≃ Pty ⊕ nonTriv ⊕ Pty :=
    ⟨fun | .lab i => .inl i | .sigma j => .inr (.inl j) | .obs i => .inr (.inr i),
     fun | .inl i => .lab i | .inr (.inl j) => .sigma j | .inr (.inr i) => .obs i,
     fun v ↦ by cases v <;> rfl, fun s ↦ by rcases s with _ | _ | _ <;> rfl⟩
  rw [CM'.selfCycle_maxOpenCPMap_eq y]
  change (∑ b : EdgeConfig (bloEdgeBasisFn EdgeBasis InB OutX nonTriv) Set.univ,
      ∑ b' : EdgeConfig (bloEdgeBasisFn EdgeBasis InB OutX nonTriv) Set.univ,
        ∏ v : BLOMappedVertex Pty nonTriv, CM'.vertexCPMap y v
          (stdBasis (b.restrict (Set.subset_univ _)) (b'.restrict (Set.subset_univ _)))
          (b.restrict (Set.subset_univ _)) (b'.restrict (Set.subset_univ _))) = _
  rw [sum_equiv_two eU]; simp only [Fintype.sum_prod_type]
  have hprod (aIn aIn' : ∀ i, InB i) (aOut aOut' : ∀ k, EdgeConfig EdgeBasis (outEdges G k))
      (xC xC' : ∀ i, OutX i) :
      (∏ v : BLOMappedVertex Pty nonTriv, CM'.vertexCPMap y v
        (stdBasis ((eU.symm (aIn, aOut, xC)).restrict (Set.subset_univ _))
          ((eU.symm (aIn', aOut', xC')).restrict (Set.subset_univ _)))
        ((eU.symm (aIn, aOut, xC)).restrict (Set.subset_univ _))
        ((eU.symm (aIn', aOut', xC')).restrict (Set.subset_univ _))) =
      (∏ i : Pty, if xC i = x i ∧ xC' i = x i then (1 : ℂ) else 0) *
        (if xC = xC' then M.processMatrix (aIn, aOut) (aIn', aOut') *
          ∏ i : Pty, inst i (xC i) (stdBasis (aIn i) (aIn' i)) (aOut i) (aOut' i) else 0) := by
    let β := eU.symm (aIn, aOut, xC); let β' := eU.symm (aIn', aOut', xC')
    let fV (v : BLOMappedVertex Pty nonTriv) : ℂ := CM'.vertexCPMap y v
      (stdBasis (β.restrict (Set.subset_univ _)) (β'.restrict (Set.subset_univ _)))
      (β.restrict (Set.subset_univ _)) (β'.restrict (Set.subset_univ _))
    rw [Fintype.prod_equiv eVert fV (fun s ↦ fV (eVert.symm s))
        (fun v ↦ congrArg fV (eVert.symm_apply_apply v).symm),
      Fintype.prod_sum_type, Fintype.prod_sum_type]
    have hEvL (i : Pty) : eVert.symm (.inl i) = .lab i := rfl
    have hEvS (j : nonTriv) : eVert.symm (.inr (.inl j)) = .sigma j := rfl
    have hEvO (i : Pty) : eVert.symm (.inr (.inr i)) = .obs i := rfl
    simp only [hEvL, hEvS, hEvO]
    have hLab (i : Pty) : fV (.lab i) =
        if xC i = xC' i then inst i (xC i) (stdBasis (aIn i) (aIn' i)) (aOut i) (aOut' i)
        else 0 := by
      dsimp only [fV]
      have hlu : BLOMappedVertex.lab i ∈ (bloMappedCausalGraph G nonTriv).unobserved := by
        rintro ⟨_, h⟩; cases h
      rw [CM'.vertexCPMap_of_mem_unobserved y hlu]
      change reindexCP (bloLabInEquiv hTriv i).symm (bloLabOutEquiv hAdj i).symm
          (dilatedInstrumentChannel (inst i)).toCP
          (stdBasis (β.restrict (Set.subset_univ _)) (β'.restrict (Set.subset_univ _)))
          (β.restrict (Set.subset_univ _)) (β'.restrict (Set.subset_univ _)) = _
      rw [reindexCP_apply, reindexOp_apply, reindexOp_stdBasis]
      simp only [Equiv.symm_symm]
      have hIn1 : bloLabInEquiv hTriv i (β.restrict (Set.subset_univ _)) = aIn i := by
        by_cases hi : i ∈ nonTriv
        · rw [bloLabInEquiv_apply_of_mem hTriv hi]; rfl
        · exact (hTriv i hi).1.elim _ _
      have hIn2 : bloLabInEquiv hTriv i (β'.restrict (Set.subset_univ _)) = aIn' i := by
        by_cases hi : i ∈ nonTriv
        · rw [bloLabInEquiv_apply_of_mem hTriv hi]; rfl
        · exact (hTriv i hi).1.elim _ _
      have hOut1 : bloLabOutEquiv hAdj i (β.restrict (Set.subset_univ _)) = (aOut i, xC i) :=
        Prod.ext (by ext ⟨⟨⟨_, _⟩, _⟩, hu⟩; cases mem_outEdges_iff.mp hu; rfl) rfl
      have hOut2 : bloLabOutEquiv hAdj i (β'.restrict (Set.subset_univ _)) = (aOut' i, xC' i) :=
        Prod.ext (by ext ⟨⟨⟨_, _⟩, _⟩, hu⟩; cases mem_outEdges_iff.mp hu; rfl) rfl
      rw [hIn1, hIn2, hOut1, hOut2, QuantumChannel.toCP_apply, dilatedInstrumentChannel_apply]
    have hSig (j : nonTriv) : fV (.sigma j) =
        M.chan j.1 (stdBasis (bloInCfg aOut j.1) (bloInCfg aOut' j.1)) (aIn j.1) (aIn' j.1) := by
      have hsu : BLOMappedVertex.sigma j ∈ (bloMappedCausalGraph G nonTriv).unobserved := by
        rintro ⟨_, h⟩; cases h
      dsimp only [fV]; rw [CM'.vertexCPMap_of_mem_unobserved y hsu]
      change reindexCP (bloSigmaInEquiv nonTriv j).symm (bloSigmaOutEquiv nonTriv j).symm
          (M.chan j.1).toCP
          (stdBasis (β.restrict (Set.subset_univ _)) (β'.restrict (Set.subset_univ _)))
          (β.restrict (Set.subset_univ _)) (β'.restrict (Set.subset_univ _)) = _
      rw [reindexCP_apply, reindexOp_apply, reindexOp_stdBasis]; simp only [Equiv.symm_symm]
      have hS1 : bloSigmaInEquiv nonTriv j (β.restrict (Set.subset_univ _)) = bloInCfg aOut j.1 :=
        by ext ⟨⟨⟨_, _⟩, _⟩, hv⟩; cases mem_inEdges_iff.mp hv; rfl
      have hS2 : bloSigmaInEquiv nonTriv j (β'.restrict (Set.subset_univ _)) =
          bloInCfg aOut' j.1 := by ext ⟨⟨⟨_, _⟩, _⟩, hv⟩; cases mem_inEdges_iff.mp hv; rfl
      rw [hS1, hS2]; rfl
    have hObs (i : Pty) : fV (.obs i) =
        if xC i = x i ∧ xC' i = x i then (1 : ℂ) else 0 := by
      have ho : BLOMappedVertex.obs i ∈ (bloMappedCausalGraph G nonTriv).observed := ⟨i, rfl⟩
      have hOE : outEdges (bloMappedDigraph G nonTriv) (.obs i) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun ⟨⟨_, _⟩, h⟩ hz ↦ by
          rw [mem_outEdges_iff] at hz; subst hz; exact h.elim
      exact obs_vertexCPMap_eq CM' y ⟨.obs i, ho⟩ hOE _ _ _ _ (bloObsInEquiv nonTriv i) (x i)
        (by ext a b; change reindexOp (bloObsInEquiv nonTriv i).symm (stdBasis _ _) a b = _
            simp only [reindexOp_apply, stdBasis_apply]; rfl)
    rw [prod_congr rfl fun i _ ↦ hLab i, prod_congr rfl fun j _ ↦ hSig j,
      prod_congr rfl fun i _ ↦ hObs i, blo_prod_nonTriv_eq_processMatrix M nonTriv hTriv]
    by_cases hEq : xC = xC'
    · subst hEq; simp only [↓reduceIte]; ring
    · rw [ite_eq_right hEq, mul_zero]
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hEq
      rw [prod_eq_zero (mem_univ i₀) (by simp [hi₀]), zero_mul]
  simp_rw [hprod]; rw [sum6_reorder]
  have hcol (aIn aIn' : ∀ i, InB i) (aOut aOut' : ∀ k, EdgeConfig EdgeBasis (outEdges G k)) :
      (∑ xC : ∀ i, OutX i, ∑ xC' : ∀ i, OutX i,
        (∏ i : Pty, if xC i = x i ∧ xC' i = x i then (1 : ℂ) else 0) *
          if xC = xC' then M.processMatrix (aIn, aOut) (aIn', aOut') *
            ∏ i : Pty, inst i (xC i) (stdBasis (aIn i) (aIn' i)) (aOut i) (aOut' i) else 0) =
      M.processMatrix (aIn, aOut) (aIn', aOut') *
        ∏ i : Pty, inst i (x i) (stdBasis (aIn i) (aIn' i)) (aOut i) (aOut' i) :=
    xCollapse_sum x _
  simp_rw [hcol]
  rw [trace_def, Matrix.trace]
  simp only [Matrix.diag_apply, CStarMatrix.ofMatrix_symm_apply, CStarMatrix.mul_apply,
    Fintype.sum_prod_type, jointChoiTranspose_apply]
  rfl

/-- Cycle weight of `bloMappedCausalModel` equals the Born probability `bloProb`
(`gencyclic.tex:2148-2151`). -/
theorem cycleWeight_bloMappedCausalModel_eq (M : BLOQCMTensor G EdgeBasis InB)
    (nonTriv : Set Pty) (hTriv : ∀ i, i ∉ nonTriv → Subsingleton (InB i) ∧ inEdges G i = ∅)
    (hAdj : ∀ i j, G.Adj i j → j ∈ nonTriv)
    (inst : ∀ i : Pty, QuantumInstrument (InB i) (EdgeConfig EdgeBasis (outEdges G i)) (OutX i))
    (y : (bloMappedCausalModel M nonTriv hTriv hAdj inst).JointOutcome) :
    (bloMappedCausalModel M nonTriv hTriv hAdj inst).cycleWeight y =
      bloProb M.processMatrix inst (bloMappedOutcomeEquiv M nonTriv hTriv hAdj inst y) := by
  classical
  rw [CausalModel.cycleWeight_def, bloProb_def,
    selfCycle_maxOpenCPMap_bloMappedCausalModel_eq M nonTriv hTriv hAdj inst y]

private lemma sum_cycleWeight_bloMappedCausalModel (M : BLOQCMTensor G EdgeBasis InB)
    (nonTriv : Set Pty) (hTriv : ∀ i, i ∉ nonTriv → Subsingleton (InB i) ∧ inEdges G i = ∅)
    (hAdj : ∀ i j, G.Adj i j → j ∈ nonTriv)
    (inst : ∀ i : Pty, QuantumInstrument (InB i) (EdgeConfig EdgeBasis (outEdges G i)) (OutX i)) :
    ∑ y : (bloMappedCausalModel M nonTriv hTriv hAdj inst).JointOutcome,
      (bloMappedCausalModel M nonTriv hTriv hAdj inst).cycleWeight y = 1 := by
  classical
  simp_rw [cycleWeight_bloMappedCausalModel_eq M nonTriv hTriv hAdj inst]
  rw [Fintype.sum_equiv (bloMappedOutcomeEquiv M nonTriv hTriv hAdj inst) _ _ fun _ ↦ rfl]
  exact (M.valid.isProbDist_bloProb inst).sum_eq_one

/-- `bloMappedCausalModel` is consistent for every `BLOQCMTensor` (`gencyclic.tex:2151`). -/
theorem isConsistent_bloMappedCausalModel (M : BLOQCMTensor G EdgeBasis InB)
    (nonTriv : Set Pty) (hTriv : ∀ i, i ∉ nonTriv → Subsingleton (InB i) ∧ inEdges G i = ∅)
    (hAdj : ∀ i j, G.Adj i j → j ∈ nonTriv)
    (inst : ∀ i : Pty, QuantumInstrument (InB i) (EdgeConfig EdgeBasis (outEdges G i)) (OutX i)) :
    (bloMappedCausalModel M nonTriv hTriv hAdj inst).IsConsistent := by
  rw [CausalModel.isConsistent_iff,
    sum_cycleWeight_bloMappedCausalModel M nonTriv hTriv hAdj inst]
  exact zero_lt_one

/-- Cyclic probability distribution of `bloMappedCausalModel` is a normalized probability
distribution. -/
theorem isProbDist_cyclicProb_bloMappedCausalModel (M : BLOQCMTensor G EdgeBasis InB)
    (nonTriv : Set Pty) (hTriv : ∀ i, i ∉ nonTriv → Subsingleton (InB i) ∧ inEdges G i = ∅)
    (hAdj : ∀ i j, G.Adj i j → j ∈ nonTriv)
    (inst : ∀ i : Pty, QuantumInstrument (InB i) (EdgeConfig EdgeBasis (outEdges G i)) (OutX i)) :
    ProbabilityTheory.IsProbDist
      (bloMappedCausalModel M nonTriv hTriv hAdj inst).cyclicProb :=
  CausalModel.isProbDist_cyclicProb _
    (isConsistent_bloMappedCausalModel M nonTriv hTriv hAdj inst)

/-- Cyclic probability of `bloMappedCausalModel` coincides with `bloProb`
(`gencyclic.tex:2148-2151`). -/
theorem cyclicProb_bloMappedCausalModel_eq_bloProb (M : BLOQCMTensor G EdgeBasis InB)
    (nonTriv : Set Pty) (hTriv : ∀ i, i ∉ nonTriv → Subsingleton (InB i) ∧ inEdges G i = ∅)
    (hAdj : ∀ i j, G.Adj i j → j ∈ nonTriv)
    (inst : ∀ i : Pty, QuantumInstrument (InB i) (EdgeConfig EdgeBasis (outEdges G i)) (OutX i))
    (y : (bloMappedCausalModel M nonTriv hTriv hAdj inst).JointOutcome) :
    (bloMappedCausalModel M nonTriv hTriv hAdj inst).cyclicProb y =
      bloProb M.processMatrix inst (bloMappedOutcomeEquiv M nonTriv hTriv hAdj inst y) := by
  rw [CausalModel.cyclicProb_def,
    sum_cycleWeight_bloMappedCausalModel M nonTriv hTriv hAdj inst, div_one,
    cycleWeight_bloMappedCausalModel_eq]

/-- `bloMappedCausalModel` is probabilistically Markovian (`gencyclic.tex:2151`). -/
theorem isProbabilisticallyMarkov_bloMappedCausalModel (M : BLOQCMTensor G EdgeBasis InB)
    (nonTriv : Set Pty) (hTriv : ∀ i, i ∉ nonTriv → Subsingleton (InB i) ∧ inEdges G i = ∅)
    (hAdj : ∀ i j, G.Adj i j → j ∈ nonTriv)
    (inst : ∀ i : Pty, QuantumInstrument (InB i) (EdgeConfig EdgeBasis (outEdges G i)) (OutX i)) :
    (bloMappedCausalModel M nonTriv hTriv hAdj inst).IsProbabilisticallyMarkov :=
  (CausalModel.isProbabilisticallyMarkov_iff_sum_cycleWeight_eq_one _).mpr
    (sum_cycleWeight_bloMappedCausalModel M nonTriv hTriv hAdj inst)

/-- Faithful mapping theorem (`gencyclic.tex:2064-2152`): every `BLOQCMTensor` together with local
quantum instruments maps faithfully (Definition 20) to `bloMappedCausalModel`. -/
theorem isFaithfulMapping_bloMappedCausalModel [∀ i, DecidableEq (OutX i)]
    (M : BLOQCMTensor G EdgeBasis InB)
    (nonTriv : Set Pty) (hTriv : ∀ i, i ∉ nonTriv → Subsingleton (InB i) ∧ inEdges G i = ∅)
    (hAdj : ∀ i j, G.Adj i j → j ∈ nonTriv)
    (inst : ∀ i : Pty, QuantumInstrument (InB i) (EdgeConfig EdgeBasis (outEdges G i)) (OutX i)) :
    IsFaithfulMapping (M.toQuantumCausalDescription inst)
      (bloMappedCausalModel M nonTriv hTriv hAdj inst).toQuantumCausalDescription
      BLOMappedVertex.lab (bloMappedOutcomeEquiv M nonTriv hTriv hAdj inst) := by
  let _ : ∀ i, Nonempty (OutX i) := fun i ↦ nonempty_outX_of_instrument (inst i)
  let CM' := bloMappedCausalModel M nonTriv hTriv hAdj inst
  refine ⟨⟨fun _ _ h ↦ BLOMappedVertex.lab.inj h, fun (i : Pty) ↦ ?_⟩,
    fun u v hne ↦ ?_, fun y ↦ ?_⟩
  · refine ⟨(bloLabInEquiv (OutX := OutX) hTriv i).symm,
      (bloLabOutEquiv (InB := InB) (OutX := OutX) hAdj i).symm, ?_⟩
    have hlu : BLOMappedVertex.lab i ∈ (bloMappedCausalGraph G nonTriv).unobserved := by
      rintro ⟨_, h⟩; cases h
    change _ = (CM'.totalVertexChannel (.lab i)).toCP
    rw [CM'.totalVertexChannel_of_mem_unobserved hlu]
    change reindexCP (bloLabInEquiv hTriv i).symm (bloLabOutEquiv hAdj i).symm
        (dilatedInstrumentChannel (inst i)).toCP =
      (bloMappedUnobsChannel M nonTriv hTriv hAdj inst ⟨.lab i, hlu⟩).toCP
    dsimp only [bloMappedUnobsChannel]; rw [QuantumChannel.toCP_mk]; ext ρ b b'
    simp only [reindexCP_apply, reindexOp_apply, Equiv.symm_symm, QuantumChannel.toCP_apply,
      dilatedInstrumentChannel_apply]
    split_ifs <;> rfl
  · exact mt (bloMappedDigraph_transGen_lab_iff G nonTriv hAdj u v).mp hne
  · exact cyclicProb_bloMappedCausalModel_eq_bloProb M nonTriv hTriv hAdj inst y

end BLOModel

section CostaShrapnelAndEx

/-- Mapping preserves directed acyclicity (Costa–Shrapnel specialization, `gencyclic.tex:2066`).
-/
theorem bloMappedDigraph_isAcyclic {Pty : Type*} (G : Digraph Pty) (nonTriv : Set Pty)
    (hG : G.IsAcyclic) : (bloMappedDigraph G nonTriv).IsAcyclic := by
  have haux : ∀ {x y : BLOMappedVertex Pty nonTriv},
      Relation.TransGen (bloMappedDigraph G nonTriv).Adj x y →
      (∀ i j, x = .lab i → y = .lab j → Relation.TransGen G.Adj i j) ∧
      (∀ (i j : nonTriv), x = .sigma i → y = .sigma j → Relation.TransGen G.Adj i.1 j.1) ∧
      (∀ (i : nonTriv) k, x = .sigma i → y = .lab k → Relation.ReflTransGen G.Adj i.1 k) ∧
      (∀ u (j : nonTriv), x = .lab u → y = .sigma j → Relation.TransGen G.Adj u j.1) := by
    intro x y hxy; induction hxy with
    | single ha =>
      exact ⟨fun _ _ hx hy ↦ by subst hx hy; exact ha.elim,
        fun _ _ hx hy ↦ by subst hx hy; exact ha.elim,
        fun _ _ hx hy ↦ by subst hx hy; cases (ha : _ = _); exact .refl,
        fun _ _ hx hy ↦ by subst hx hy; exact .single ha⟩
    | @tail z _ _ hzy ih =>
      refine ⟨fun i j hx hy ↦ ?_, fun i j hx hy ↦ ?_, fun i k hx hy ↦ ?_, fun u j hx hy ↦ ?_⟩
      · subst hy; cases z with
        | lab _ | obs _ => exact hzy.elim
        | sigma r => cases (hzy : r.1 = j); exact ih.2.2.2 i r hx rfl
      · subst hy; cases z with
        | sigma _ | obs _ => exact hzy.elim
        | lab w => exact Relation.TransGen.tail' (ih.2.2.1 i w hx rfl) hzy
      · subst hy; cases z with
        | lab _ | obs _ => exact hzy.elim
        | sigma r => cases (hzy : r.1 = k); exact (ih.2.1 i r hx rfl).to_reflTransGen
      · subst hy; cases z with
        | sigma _ | obs _ => exact hzy.elim
        | lab w => exact (ih.1 u w hx rfl).tail hzy
  intro v hv; cases v with
  | lab i => exact hG i ((haux hv).1 i i rfl rfl)
  | sigma j => exact hG j.1 ((haux hv).2.1 j j rfl rfl)
  | obs _ => obtain ⟨_, h, _⟩ := Relation.TransGen.head'_iff.mp hv; exact h.elim

/-- On an acyclic graph `G`, the acyclic probability of `bloMappedCausalModel` agrees with
`bloProb` (`Costa_2016`, `gencyclic.tex:2066`). -/
theorem acyclicProb_bloMappedCausalModel_eq_bloProb {Pty : Type*} [Fintype Pty] [DecidableEq Pty]
    {G : Digraph Pty} {EdgeBasis : G.arcSet → Type*} [∀ e, Fintype (EdgeBasis e)]
    [∀ e, DecidableEq (EdgeBasis e)] [∀ e, Nonempty (EdgeBasis e)] {InB : Pty → Type*}
    [∀ i, Fintype (InB i)] [∀ i, DecidableEq (InB i)] [∀ i, Nonempty (InB i)]
    {OutX : Pty → Type*} [∀ i, Fintype (OutX i)] (M : BLOQCMTensor G EdgeBasis InB)
    (nonTriv : Set Pty) (hTriv : ∀ i, i ∉ nonTriv → Subsingleton (InB i) ∧ inEdges G i = ∅)
    (hAdj : ∀ i j, G.Adj i j → j ∈ nonTriv)
    (inst : ∀ i : Pty, QuantumInstrument (InB i) (EdgeConfig EdgeBasis (outEdges G i)) (OutX i))
    (hG : G.IsAcyclic) (y : (bloMappedCausalModel M nonTriv hTriv hAdj inst).JointOutcome) :
    (bloMappedCausalModel M nonTriv hTriv hAdj inst).acyclicProb
        (bloMappedDigraph_isAcyclic G nonTriv hG) y =
      bloProb M.processMatrix inst (bloMappedOutcomeEquiv M nonTriv hTriv hAdj inst y) :=
  ((bloMappedCausalModel M nonTriv hTriv hAdj inst).cyclicProb_eq_acyclicProb_apply
    (bloMappedDigraph_isAcyclic G nonTriv hG) y).symm.trans
    (cyclicProb_bloMappedCausalModel_eq_bloProb M nonTriv hTriv hAdj inst y)

/-- Concrete 4-vertex BLO example graph `D → B ← A → C` (`0=A, 1=B, 2=C, 3=D`,
`gencyclic.tex:2084-2113`). -/
@[expose] def bloExDigraph : Digraph (Fin 4) where
  Adj u v := (u = 3 ∧ v = 1) ∨ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2)

@[simp] theorem bloExDigraph_adj (u v : Fin 4) :
    bloExDigraph.Adj u v ↔ (u = 3 ∧ v = 1) ∨ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) := .rfl

theorem bloExDigraph_target_mem (i j : Fin 4) (h : bloExDigraph.Adj i j) :
    j ∈ ({1, 2} : Set (Fin 4)) := by rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

private lemma isAcyclic_of_nat_rank {V : Type*} {D : Digraph V} (f : V → ℕ)
    (hf : ∀ {a b : V}, D.Adj a b → f a < f b) : D.IsAcyclic := by
  have hlt : ∀ {a b : V}, Relation.TransGen D.Adj a b → f a < f b := by
    intro a b hab
    induction hab with
    | single h => exact hf h
    | tail _ h ih => exact ih.trans (hf h)
  exact fun v hv ↦ Nat.lt_irrefl (f v) (hlt hv)

theorem bloExDigraph_isAcyclic : bloExDigraph.IsAcyclic :=
  isAcyclic_of_nat_rank (fun v : Fin 4 ↦ if v = 1 ∨ v = 2 then 1 else 0) fun {u v} h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem not_transGen_bloExDigraph_three_two : ¬ Relation.TransGen bloExDigraph.Adj 3 2 := by
  intro h; obtain ⟨v, h3v, hv2⟩ := Relation.TransGen.head'_iff.mp h
  have hv1 : v = 1 := by
    rcases h3v with ⟨_, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
    · rfl
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
  subst hv1; rcases Relation.ReflTransGen.cases_head hv2 with h12 | ⟨_, h1w, _⟩
  · exact absurd h12 (by decide)
  · rcases h1w with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by decide)

theorem not_transGen_bloMappedDigraph_three_two :
    ¬ Relation.TransGen (bloMappedDigraph bloExDigraph ({1, 2} : Set (Fin 4))).Adj
      (.lab 3) (.lab 2) :=
  mt (bloMappedDigraph_transGen_lab_iff bloExDigraph ({1, 2} : Set (Fin 4))
    bloExDigraph_target_mem 3 2).mp not_transGen_bloExDigraph_three_two

theorem card_bloMappedVertex_ex :
    Fintype.card (BLOMappedVertex (Fin 4) ({1, 2} : Set (Fin 4))) = 10 := by
  classical
  let eSet : ({1, 2} : Set (Fin 4)) ≃ Fin 2 :=
    ⟨fun x ↦ if x.1 = 1 then 0 else 1, fun | 0 => ⟨1, by simp⟩ | 1 => ⟨2, by simp⟩,
     fun ⟨_, hx⟩ ↦ by rcases hx with rfl | rfl <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  let eVert : BLOMappedVertex (Fin 4) ({1, 2} : Set (Fin 4)) ≃ Fin 4 ⊕ Fin 2 ⊕ Fin 4 :=
    ⟨fun | .lab i => .inl i | .sigma j => .inr (.inl (eSet j)) | .obs i => .inr (.inr i),
     fun | .inl i => .lab i | .inr (.inl k) => .sigma (eSet.symm k) | .inr (.inr i) => .obs i,
     fun v ↦ by cases v <;> simp, fun s ↦ by rcases s with _ | _ | _ <;> simp⟩
  rw [Fintype.card_congr eVert, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin]

end CostaShrapnelAndEx

end BLOMapping

end Papers.arxiv_2502_04168
end
