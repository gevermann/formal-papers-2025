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
# Generic `(2N + 1)`-Vertex Process-Matrix Mapping

Formalizes Section 5 (`\label{sec:quantum aspects}`, `gencyclic.tex:2199-2276`) process-matrix
embedding of `arXiv:2502.04168v1` under standard Lean axioms: proves
`partialTraceLeft_eq_one_of_isValidProcessMatrix` and `processMatrixChannel` for any valid
process matrix, embeds every process matrix into `procMappedCausalModel` on the `(2N + 1)`-vertex
causal graph, proves equality of cyclic probabilities with `bloProb`
and probabilistic Markovianity, and exhibits a `Fin 2` unfaithfulness witness
(`gencyclic.tex:2274`). Source discrepancies: none.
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

/-! ### Generic `(2N + 1)`-Vertex Process-Matrix Mapping (`gencyclic.tex:2199-2276`) -/

section ProcessMapping

section ProcessChannel

private noncomputable def processPair {Pty : Type*} [Fintype Pty] [DecidableEq Pty]
    {OutB : Pty → Type*} [∀ i, Fintype (OutB i)]
    (M : CStarMatrix (∀ i, OutB i) (∀ i, OutB i) ℂ)
    (X : ∀ i : Pty, CStarMatrix (OutB i) (OutB i) ℂ) : ℂ :=
  ∑ aOut : ∀ i, OutB i, ∑ aOut' : ∀ i, OutB i,
    M aOut aOut' * ∏ i : Pty, X i (aOut i) (aOut' i)

private lemma prod_update_apply {Pty : Type*} [Fintype Pty] [DecidableEq Pty]
    {OutB : Pty → Type*} (X : ∀ i : Pty, CStarMatrix (OutB i) (OutB i) ℂ) (j : Pty)
    (Y : CStarMatrix (OutB j) (OutB j) ℂ) (aOut aOut' : ∀ i : Pty, OutB i) :
    (∏ i : Pty, Function.update X j Y i (aOut i) (aOut' i)) =
      Y (aOut j) (aOut' j) * ∏ i ∈ Finset.univ.erase j, X i (aOut i) (aOut' i) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  exact prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

private noncomputable def processPairLinear {Pty : Type*} [Fintype Pty] [DecidableEq Pty]
    {OutB : Pty → Type*} [∀ i, Fintype (OutB i)]
    (M : CStarMatrix (∀ i, OutB i) (∀ i, OutB i) ℂ)
    (X : ∀ i : Pty, CStarMatrix (OutB i) (OutB i) ℂ) (j : Pty) :
    CStarMatrix (OutB j) (OutB j) ℂ →ₗ[ℂ] ℂ where
  toFun Y := processPair M (Function.update X j Y)
  map_add' Y Z := by
    simp only [processPair, prod_update_apply, CStarMatrix.add_apply]
    simp_rw [add_mul, mul_add, Finset.sum_add_distrib]
  map_smul' c Y := by
    simp only [processPair, prod_update_apply, CStarMatrix.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    simp_rw [mul_assoc, mul_left_comm, ← mul_sum]

/-- Left partial trace over all input systems of a valid process matrix equals `1`
(`gencyclic.tex:1994, 2201`). -/
theorem partialTraceLeft_eq_one_of_isValidProcessMatrix {Pty : Type*} [Fintype Pty]
    [DecidableEq Pty] {InB OutB : Pty → Type*} [∀ i, Fintype (InB i)] [∀ i, DecidableEq (InB i)]
    [∀ i, Fintype (OutB i)] [∀ i, DecidableEq (OutB i)]
    {W : CStarMatrix (ProcIdx InB OutB) (ProcIdx InB OutB) ℂ}
    (hW : IsValidProcessMatrix W) :
    partialTraceLeftLinearMap (∀ i, InB i) (∀ i, OutB i) W = 1 := by
  let L : CStarMatrix (∀ i, OutB i) (∀ i, OutB i) ℂ :=
    partialTraceLeftLinearMap (∀ i, InB i) (∀ i, OutB i) W
  have hL_dm (X : ∀ i : Pty, CStarMatrix (OutB i) (OutB i) ℂ)
      (hX : ∀ i, CStarMatrix.IsDensityMatrix (X i)) : processPair L X = 1 := by
    have hW2 := hW.2 fun i ↦ QuantumChannel.replace (X i) (hX i)
    rw [trace_def, Matrix.trace] at hW2
    simp only [Matrix.diag_apply, CStarMatrix.ofMatrix_symm_apply, CStarMatrix.mul_apply,
      Fintype.sum_prod_type, jointChoiTranspose_apply, QuantumChannel.toCP_apply,
      QuantumChannel.replace_apply, trace_stdBasis, CStarMatrix.smul_apply, smul_eq_mul] at hW2
    have hsum : (∑ aIn : ∀ i, InB i, ∑ aOut : ∀ i, OutB i,
        ∑ aIn' : ∀ i, InB i, ∑ aOut' : ∀ i, OutB i,
          W (aIn, aOut) (aIn', aOut') *
            ∏ i : Pty, (if aIn i = aIn' i then (1 : ℂ) else 0) * X i (aOut i) (aOut' i)) =
        processPair L X := by
      have h1 (aIn : ∀ i, InB i) (aOut : ∀ i, OutB i) :
          (∑ aIn' : ∀ i, InB i, ∑ aOut' : ∀ i, OutB i,
            W (aIn, aOut) (aIn', aOut') *
              ∏ i : Pty, (if aIn i = aIn' i then (1 : ℂ) else 0) * X i (aOut i) (aOut' i)) =
            ∑ aOut' : ∀ i, OutB i,
              W (aIn, aOut) (aIn, aOut') * ∏ i : Pty, X i (aOut i) (aOut' i) := by
        rw [Fintype.sum_eq_single aIn]
        · refine sum_congr rfl fun aOut' _ ↦ ?_
          simp only [↓reduceIte, one_mul]
        · intro aIn' hne
          refine sum_eq_zero fun aOut' _ ↦ ?_
          obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
          rw [prod_eq_zero (mem_univ i₀) (by simp [Ne.symm hi₀]), mul_zero]
      simp_rw [h1]
      rw [sum_comm]
      refine sum_congr rfl fun aOut _ ↦ ?_
      rw [sum_comm]
      refine sum_congr rfl fun aOut' _ ↦ ?_
      dsimp only [L]
      rw [← sum_mul, partialTraceLeftLinearMap_apply]
    exact hsum.symm.trans hW2
  have h1_dm (X : ∀ i : Pty, CStarMatrix (OutB i) (OutB i) ℂ)
      (hX : ∀ i, CStarMatrix.IsDensityMatrix (X i)) :
      processPair (1 : CStarMatrix (∀ i, OutB i) (∀ i, OutB i) ℂ) X = 1 := by
    simp only [processPair, CStarMatrix.one_apply]
    trans ∑ aOut : ∀ i, OutB i, ∏ i : Pty, X i (aOut i) (aOut i)
    · refine sum_congr rfl fun aOut _ ↦ ?_
      rw [Fintype.sum_eq_single aOut fun _ hne ↦ by
        rw [ite_eq_right (Ne.symm hne), zero_mul], ite_eq_left rfl, one_mul]
    · rw [← Fintype.prod_sum fun i b ↦ X i b b]
      exact prod_eq_one fun i _ ↦ (hX i).trace_eq_one
  have hind : ∀ S : Finset Pty, ∀ X : ∀ i : Pty, CStarMatrix (OutB i) (OutB i) ℂ,
      (∀ i ∉ S, CStarMatrix.IsDensityMatrix (X i)) →
      processPair L X = processPair (1 : CStarMatrix (∀ i, OutB i) (∀ i, OutB i) ℂ) X := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro X hX
      exact (hL_dm X fun i ↦ hX i (Finset.notMem_empty i)).trans
        (h1_dm X fun i ↦ hX i (Finset.notMem_empty i)).symm
    | @insert j s hj ih =>
      intro X hX
      have hfg : processPairLinear L X j = processPairLinear 1 X j :=
        CStarMatrix.linearMap_eq_of_forall_isDensityMatrix_apply_eq fun ρ hρ ↦
          ih (Function.update X j ρ) fun i hi ↦ by
            by_cases hij : i = j
            · subst hij; simpa using hρ
            · rw [Function.update_of_ne hij]
              exact hX i fun him ↦ hi ((Finset.mem_insert.mp him).resolve_left hij)
      have heval := DFunLike.congr_fun hfg (X j)
      simpa [processPairLinear, Function.update_eq_self] using heval
  have heval (aOut aOut' : ∀ i, OutB i) :
      processPair L (fun i ↦ stdBasis (aOut i) (aOut' i)) = L aOut aOut' ∧
        processPair (1 : CStarMatrix (∀ i, OutB i) (∀ i, OutB i) ℂ)
          (fun i ↦ stdBasis (aOut i) (aOut' i)) =
          (1 : CStarMatrix (∀ i, OutB i) (∀ i, OutB i) ℂ) aOut aOut' := by
    have hM (M : CStarMatrix (∀ i, OutB i) (∀ i, OutB i) ℂ) :
        processPair M (fun i ↦ stdBasis (aOut i) (aOut' i)) = M aOut aOut' := by
      dsimp only [processPair]
      rw [Fintype.sum_eq_single aOut]
      · rw [Fintype.sum_eq_single aOut']
        · simp [stdBasis_apply]
        · intro b' hb'
          obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hb'
          rw [prod_eq_zero (mem_univ i₀) (by simp [stdBasis_apply, hi₀.symm]), mul_zero]
      · intro b hb
        refine sum_eq_zero fun b' _ ↦ ?_
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hb
        rw [prod_eq_zero (mem_univ i₀) (by simp [stdBasis_apply, hi₀.symm]), mul_zero]
    exact ⟨hM L, hM 1⟩
  ext aOut aOut'
  have hU := hind Finset.univ (fun i ↦ stdBasis (aOut i) (aOut' i))
    fun i hi ↦ absurd (mem_univ i) hi
  rw [(heval aOut aOut').1, (heval aOut aOut').2] at hU
  exact hU

private noncomputable def processMatrixLinearMap {Pty : Type*} [Fintype Pty] [DecidableEq Pty]
    {InB OutB : Pty → Type*} [∀ i, Fintype (OutB i)]
    (W : CStarMatrix (ProcIdx InB OutB) (ProcIdx InB OutB) ℂ) :
    CStarMatrix (∀ i, OutB i) (∀ i, OutB i) ℂ →ₗ[ℂ]
      CStarMatrix (∀ i, InB i) (∀ i, InB i) ℂ where
  toFun M := ofMatrix (Matrix.of fun b b' ↦
    ∑ a : ∀ i, OutB i, ∑ a' : ∀ i, OutB i, M a a' * W (b, a) (b', a'))
  map_add' M N := by
    ext b b'
    simp only [ofMatrix_apply, Matrix.of_apply, CStarMatrix.add_apply, add_mul,
      Finset.sum_add_distrib]
  map_smul' c M := by
    ext b b'
    simp only [ofMatrix_apply, Matrix.of_apply, CStarMatrix.smul_apply, smul_eq_mul,
      RingHom.id_apply, mul_assoc, mul_sum]

private lemma choiOp1_processMatrixLinearMap {Pty : Type*} [Fintype Pty] [DecidableEq Pty]
    {InB OutB : Pty → Type*} [∀ i, Fintype (OutB i)]
    [∀ i, DecidableEq (OutB i)]
    (W : CStarMatrix (ProcIdx InB OutB) (ProcIdx InB OutB) ℂ) :
    choiOp1 (processMatrixLinearMap W) = W := by
  ext ⟨b, a⟩ ⟨b', a'⟩
  rw [choiOp1_apply]
  dsimp only [processMatrixLinearMap, LinearMap.coe_mk, AddHom.coe_mk, ofMatrix_apply,
    Matrix.of_apply]
  rw [Fintype.sum_eq_single a (fun x hx ↦ sum_eq_zero fun _ _ ↦ by
      simp [stdBasis_apply, Ne.symm hx]),
    Fintype.sum_eq_single a' (fun x' hx' ↦ by simp [stdBasis_apply, Ne.symm hx'])]
  simp

/-- Reconstructed CPTP quantum channel $\hat{\sigma}$ whose flattened CJ operator `choiOp1`
equals a given valid process matrix `W` (`gencyclic.tex:2201-2271`). -/
def processMatrixChannel {Pty : Type*} [Fintype Pty] [DecidableEq Pty]
    {InB OutB : Pty → Type*} [∀ i, Fintype (InB i)] [∀ i, DecidableEq (InB i)]
    [∀ i, Fintype (OutB i)] [∀ i, DecidableEq (OutB i)]
    (W : CStarMatrix (ProcIdx InB OutB) (ProcIdx InB OutB) ℂ)
    (hW : IsValidProcessMatrix W) : QuantumChannel (∀ i, OutB i) (∀ i, InB i) :=
  let hcp : ∃ Ψ : CStarMatrix (∀ i, OutB i) (∀ i, OutB i) ℂ →CP
      CStarMatrix (∀ i, InB i) (∀ i, InB i) ℂ,
      Ψ.toLinearMap = processMatrixLinearMap W :=
    (choiOp1_nonneg_iff_exists_cp (processMatrixLinearMap W)).mp
      ((choiOp1_processMatrixLinearMap W).symm ▸ hW.1)
  ⟨hcp.choose, (isTracePreserving_iff_partialTraceLeft_choiOp1 hcp.choose.toLinearMap).mpr
    (by rw [hcp.choose_spec, choiOp1_processMatrixLinearMap]
        exact partialTraceLeft_eq_one_of_isValidProcessMatrix hW)⟩

@[simp] theorem choiOp1_processMatrixChannel {Pty : Type*} [Fintype Pty] [DecidableEq Pty]
    {InB OutB : Pty → Type*} [∀ i, Fintype (InB i)] [∀ i, DecidableEq (InB i)]
    [∀ i, Fintype (OutB i)] [∀ i, DecidableEq (OutB i)]
    (W : CStarMatrix (ProcIdx InB OutB) (ProcIdx InB OutB) ℂ)
    (hW : IsValidProcessMatrix W) :
    choiOp1 (processMatrixChannel W hW).toCP.toLinearMap = W := by
  have hspec : (processMatrixChannel W hW).toCP.toLinearMap = processMatrixLinearMap W :=
    Classical.choose_spec ((choiOp1_nonneg_iff_exists_cp (processMatrixLinearMap W)).mp
      ((choiOp1_processMatrixLinearMap W).symm ▸ hW.1))
  rw [hspec, choiOp1_processMatrixLinearMap]

@[simp, grind =] theorem processMatrixChannel_stdBasis {Pty : Type*} [Fintype Pty]
    [DecidableEq Pty] {InB OutB : Pty → Type*} [∀ i, Fintype (InB i)]
    [∀ i, DecidableEq (InB i)] [∀ i, Fintype (OutB i)] [∀ i, DecidableEq (OutB i)]
    (W : CStarMatrix (ProcIdx InB OutB) (ProcIdx InB OutB) ℂ)
    (hW : IsValidProcessMatrix W) (aOut aOut' : ∀ i, OutB i) (aIn aIn' : ∀ i, InB i) :
    processMatrixChannel W hW (stdBasis aOut aOut') aIn aIn' = W (aIn, aOut) (aIn', aOut') := by
  have h := congrArg (fun M ↦ M (aIn, aOut) (aIn', aOut')) (choiOp1_processMatrixChannel W hW)
  rw [choiOp1_apply] at h
  change (processMatrixChannel W hW).toCP (stdBasis aOut aOut') aIn aIn' = _ at h
  rwa [QuantumChannel.toCP_apply] at h

theorem processMatrixChannel_apply_eq_partialTraceRight {Pty : Type*} [Fintype Pty]
    [DecidableEq Pty] {InB OutB : Pty → Type*} [∀ i, Fintype (InB i)]
    [∀ i, DecidableEq (InB i)] [∀ i, Fintype (OutB i)] [∀ i, DecidableEq (OutB i)]
    (W : CStarMatrix (ProcIdx InB OutB) (ProcIdx InB OutB) ℂ)
    (hW : IsValidProcessMatrix W) (M : CStarMatrix (∀ i, OutB i) (∀ i, OutB i) ℂ) :
    processMatrixChannel W hW M = partialTraceRightLinearMap (∀ i, InB i) (∀ i, OutB i)
      (W * kroneckerOp 1 (CStarMatrix.transposeLinearMap (∀ i, OutB i) M)) := by
  have hrec := apply_eq_partialTraceRight_choiOp1 (processMatrixChannel W hW).toCP.toLinearMap M
  rw [choiOp1_processMatrixChannel] at hrec
  change (processMatrixChannel W hW).toCP M = _ at hrec
  rwa [QuantumChannel.toCP_apply] at hrec

end ProcessChannel

section ProcGraphAndModel

/-- Generic `(2N + 1)`-vertex causal graph vertex type (`gencyclic.tex:2271`). -/
inductive ProcMappedVertex (Pty : Type*) : Type _
  | /-- Laboratory party vertex $A_i$. -/ lab (i : Pty)
  | /-- Central process-matrix vertex $\sigma$. -/ proc
  | /-- Observed classical outcome vertex $X_i$. -/ obs (i : Pty)

instance instFiniteProcMappedVertex {Pty : Type*} [Finite Pty] :
    Finite (ProcMappedVertex Pty) :=
  Finite.of_equiv (Pty ⊕ Unit ⊕ Pty)
    ⟨fun | .inl i => .lab i | .inr (.inl ()) => .proc | .inr (.inr i) => .obs i,
     fun | .lab i => .inl i | .proc => .inr (.inl ()) | .obs i => .inr (.inr i),
     fun x ↦ by rcases x with _ | _ | _ <;> rfl, fun x ↦ by cases x <;> rfl⟩

instance instFintypeProcMappedVertex {Pty : Type*} [Finite Pty] :
    Fintype (ProcMappedVertex Pty) := Fintype.ofFinite _

instance instDecidableEqProcMappedVertex {Pty : Type*} :
    DecidableEq (ProcMappedVertex Pty) := Classical.decEq _

theorem card_procMappedVertex (Pty : Type*) [Fintype Pty] :
    Fintype.card (ProcMappedVertex Pty) = 2 * Fintype.card Pty + 1 := by
  let e : ProcMappedVertex Pty ≃ Pty ⊕ Unit ⊕ Pty :=
    ⟨fun | .lab i => .inl i | .proc => .inr (.inl ()) | .obs i => .inr (.inr i),
     fun | .inl i => .lab i | .inr (.inl ()) => .proc | .inr (.inr i) => .obs i,
     fun v ↦ by cases v <;> rfl, fun s ↦ by rcases s with _ | _ | _ <;> rfl⟩
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum, Fintype.card_punit]
  ring

/-- Directed `(2N + 1)`-vertex causal graph for any process matrix (`gencyclic.tex:2271`). -/
@[expose] def procMappedDigraph (Pty : Type*) : Digraph (ProcMappedVertex Pty) where
  Adj
    | .proc, .lab _ => True
    | .lab _, .proc => True
    | .lab i, .obs j => i = j
    | _, _ => False

theorem procMappedDigraph_transGen_lab {Pty : Type*} (i j : Pty) :
    Relation.TransGen (procMappedDigraph Pty).Adj (.lab i) (.lab j) :=
  .tail (.single (show (procMappedDigraph Pty).Adj (.lab i) .proc from trivial))
    (show (procMappedDigraph Pty).Adj .proc (.lab j) from trivial)

/-- Generic `(2N + 1)`-vertex causal graph with observed outcome nodes `{X_i}` and classical
arcs `(A_i, X_i)` (`gencyclic.tex:2271`). -/
abbrev procMappedCausalGraph (Pty : Type*) : CausalGraph (ProcMappedVertex Pty) :=
  CausalGraph.ofSubsets (procMappedDigraph Pty) (Set.range .obs)
    {a | ∃ i : Pty, a.1 = (.lab i, .obs i)} (by
      rintro _ ⟨i, rfl⟩ ⟨⟨x, y⟩, h⟩ hx
      rw [mem_outEdges_iff] at hx
      dsimp only at hx
      subst hx
      exact h.elim)

universe u₁ u₂ u₃ u₄

/-- Edge Hilbert-space basis assignment on `(procMappedDigraph Pty).arcSet`. -/
abbrev procEdgeBasisFn {Pty : Type u₁} (InB : Pty → Type u₂) (OutB : Pty → Type u₃)
    (OutX : Pty → Type u₄) : (procMappedDigraph Pty).arcSet → Type (max u₂ u₃ u₄)
  | ⟨(.proc, .lab i), _⟩ => ULift.{max u₃ u₄} (InB i)
  | ⟨(.lab i, .proc), _⟩ => ULift.{max u₂ u₄} (OutB i)
  | ⟨(.lab i, .obs _), _⟩ => ULift.{max u₂ u₃} (OutX i)
  | ⟨(.lab _, .lab _), h⟩ | ⟨(.proc, .proc), h⟩ | ⟨(.proc, .obs _), h⟩
  | ⟨(.obs _, _), h⟩ => False.elim h

instance instFintypeProcEdgeBasisFn {Pty : Type u₁} {InB : Pty → Type u₂} [∀ i, Fintype (InB i)]
    {OutB : Pty → Type u₃} [∀ i, Fintype (OutB i)] {OutX : Pty → Type u₄} [∀ i, Fintype (OutX i)]
    (a : (procMappedDigraph Pty).arcSet) : Fintype (procEdgeBasisFn InB OutB OutX a) :=
  match a with
  | ⟨(.proc, .lab _), _⟩ | ⟨(.lab _, .proc), _⟩ | ⟨(.lab _, .obs _), _⟩ => inferInstance
  | ⟨(.lab _, .lab _), h⟩ | ⟨(.proc, .proc), h⟩ | ⟨(.proc, .obs _), h⟩
  | ⟨(.obs _, _), h⟩ => False.elim h

instance instDecidableEqProcEdgeBasisFn {Pty : Type u₁} {InB : Pty → Type u₂}
    {OutB : Pty → Type u₃} {OutX : Pty → Type u₄} (a : (procMappedDigraph Pty).arcSet) :
    DecidableEq (procEdgeBasisFn InB OutB OutX a) := Classical.decEq _

instance instNonemptyProcEdgeBasisFn {Pty : Type u₁} {InB : Pty → Type u₂}
    [∀ i, Nonempty (InB i)] {OutB : Pty → Type u₃} [∀ i, Nonempty (OutB i)]
    {OutX : Pty → Type u₄} [∀ i, Nonempty (OutX i)] (a : (procMappedDigraph Pty).arcSet) :
    Nonempty (procEdgeBasisFn InB OutB OutX a) :=
  match a with
  | ⟨(.proc, .lab _), _⟩ | ⟨(.lab _, .proc), _⟩ | ⟨(.lab _, .obs _), _⟩ => inferInstance
  | ⟨(.lab _, .lab _), h⟩ | ⟨(.proc, .proc), h⟩ | ⟨(.proc, .obs _), h⟩
  | ⟨(.obs _, _), h⟩ => False.elim h

section ProcEquivs
variable {Pty : Type u₁} {InB : Pty → Type u₂} {OutB : Pty → Type u₃} {OutX : Pty → Type u₄}

private def procLabInEquiv (i : Pty) :
    EdgeConfig (procEdgeBasisFn InB OutB OutX) (inEdges (procMappedDigraph Pty) (.lab i)) ≃
      InB i where
  toFun b := (b.coord ⟨⟨(.proc, .lab i), trivial⟩, rfl⟩).down
  invFun y := ⟨fun ⟨⟨⟨x, z⟩, h⟩, hz⟩ ↦ by
    cases x with
    | proc => cases z with
      | lab k =>
        obtain rfl : k = i := ProcMappedVertex.lab.inj hz
        exact ULift.up y
      | proc | obs _ => exact False.elim h
    | lab _ | obs _ => cases z <;> first
        | exact False.elim h | exact nomatch (mem_inEdges_iff.mp hz)⟩
  left_inv b := by
    ext ⟨⟨⟨x, z⟩, h⟩, hz⟩
    rw [mem_inEdges_iff] at hz
    cases x with
    | proc => cases z with
      | lab k => obtain rfl : k = i := ProcMappedVertex.lab.inj hz; rfl
      | proc | obs _ => exact False.elim h
    | lab _ | obs _ => cases z <;> first | exact False.elim h | exact nomatch hz
  right_inv _ := rfl

private def procLabOutEquiv (i : Pty) :
    EdgeConfig (procEdgeBasisFn InB OutB OutX) (outEdges (procMappedDigraph Pty) (.lab i)) ≃
      OutB i × OutX i where
  toFun b :=
    ((b.coord ⟨⟨(.lab i, .proc), trivial⟩, rfl⟩).down,
     (b.coord ⟨⟨(.lab i, .obs i), rfl⟩, rfl⟩).down)
  invFun p := ⟨fun ⟨⟨⟨x, y⟩, h⟩, hx⟩ ↦ by
    cases x with
    | lab u =>
      obtain rfl : u = i := ProcMappedVertex.lab.inj hx
      cases y with
      | proc => exact ULift.up p.1
      | obs _ => exact ULift.up p.2
      | lab _ => exact False.elim h
    | proc | obs _ => cases y <;> first
        | exact False.elim h | exact nomatch (mem_outEdges_iff.mp hx)⟩
  left_inv b := by
    ext ⟨⟨⟨x, y⟩, h⟩, hx⟩
    rw [mem_outEdges_iff] at hx
    cases x with
    | lab u =>
      obtain rfl : u = i := ProcMappedVertex.lab.inj hx
      cases y with
      | proc => rfl
      | obs k => obtain rfl : u = k := h; rfl
      | lab _ => exact False.elim h
    | proc | obs _ => cases y <;> first | exact False.elim h | exact nomatch hx
  right_inv _ := rfl

private def procProcInEquiv :
    EdgeConfig (procEdgeBasisFn InB OutB OutX) (inEdges (procMappedDigraph Pty) .proc) ≃
      ∀ i : Pty, OutB i where
  toFun b i := (b.coord ⟨⟨(.lab i, .proc), trivial⟩, rfl⟩).down
  invFun f := ⟨fun ⟨⟨⟨x, z⟩, h⟩, hz⟩ ↦ by
    cases x with
    | lab i => cases z with
      | proc => exact ULift.up (f i)
      | lab _ | obs _ => exact nomatch (mem_inEdges_iff.mp hz)
    | proc | obs _ => cases z <;> first
        | exact False.elim h | exact nomatch (mem_inEdges_iff.mp hz)⟩
  left_inv b := by
    ext ⟨⟨⟨x, z⟩, h⟩, hz⟩
    rw [mem_inEdges_iff] at hz
    cases x with
    | lab _ => cases z with
      | proc => rfl
      | lab _ | obs _ => exact nomatch hz
    | proc | obs _ => cases z <;> first | exact False.elim h | exact nomatch hz
  right_inv _ := rfl

private def procProcOutEquiv :
    EdgeConfig (procEdgeBasisFn InB OutB OutX) (outEdges (procMappedDigraph Pty) .proc) ≃
      ∀ i : Pty, InB i where
  toFun b i := (b.coord ⟨⟨(.proc, .lab i), trivial⟩, rfl⟩).down
  invFun f := ⟨fun ⟨⟨⟨x, z⟩, h⟩, hx⟩ ↦ by
    cases x with
    | proc => cases z with
      | lab i => exact ULift.up (f i)
      | proc | obs _ => exact False.elim h
    | lab _ | obs _ => cases z <;> first
        | exact False.elim h | exact nomatch (mem_outEdges_iff.mp hx)⟩
  left_inv b := by
    ext ⟨⟨⟨x, z⟩, h⟩, hx⟩
    rw [mem_outEdges_iff] at hx
    cases x with
    | proc => cases z with
      | lab _ => rfl
      | proc | obs _ => exact False.elim h
    | lab _ | obs _ => cases z <;> first | exact False.elim h | exact nomatch hx
  right_inv _ := rfl

private def procObsInEquiv (i : Pty) :
    EdgeConfig (procEdgeBasisFn InB OutB OutX) (inEdges (procMappedDigraph Pty) (.obs i)) ≃
      OutX i where
  toFun b := (b.coord ⟨⟨(.lab i, .obs i), rfl⟩, rfl⟩).down
  invFun x := ⟨fun ⟨⟨⟨u, z⟩, h⟩, hz⟩ ↦ by
    cases u with
    | lab k => cases z with
      | obs l =>
        obtain rfl : l = i := ProcMappedVertex.obs.inj hz
        exact ULift.up ((h : k = l) ▸ x)
      | lab _ | proc => exact nomatch (mem_inEdges_iff.mp hz)
    | proc | obs _ => cases z <;> first
        | exact False.elim h | exact nomatch (mem_inEdges_iff.mp hz)⟩
  left_inv b := by
    ext ⟨⟨⟨u, z⟩, h⟩, hz⟩
    rw [mem_inEdges_iff] at hz
    cases u with
    | lab k => cases z with
      | obs l =>
        obtain rfl : l = i := ProcMappedVertex.obs.inj hz
        cases (h : k = l)
        rfl
      | lab _ | proc => exact nomatch hz
    | proc | obs _ => cases z <;> first | exact False.elim h | exact nomatch hz
  right_inv _ := rfl

private def procUnivConfigEquiv :
    EdgeConfig (procEdgeBasisFn InB OutB OutX) Set.univ ≃
      (∀ i : Pty, InB i) × (∀ i : Pty, OutB i) × (∀ i : Pty, OutX i) where
  toFun b :=
    (fun i ↦ (b.coord ⟨⟨(.proc, .lab i), trivial⟩, trivial⟩).down,
     fun i ↦ (b.coord ⟨⟨(.lab i, .proc), trivial⟩, trivial⟩).down,
     fun i ↦ (b.coord ⟨⟨(.lab i, .obs i), rfl⟩, trivial⟩).down)
  invFun p := ⟨fun ⟨a, _⟩ ↦ match a with
    | ⟨(.proc, .lab i), _⟩ => ULift.up (p.1 i)
    | ⟨(.lab i, .proc), _⟩ => ULift.up (p.2.1 i)
    | ⟨(.lab i, .obs _), _⟩ => ULift.up (p.2.2 i)
    | ⟨(.lab _, .lab _), h⟩ | ⟨(.proc, .proc), h⟩ | ⟨(.proc, .obs _), h⟩
    | ⟨(.obs _, _), h⟩ => False.elim h⟩
  left_inv b := by
    ext ⟨⟨⟨x, y⟩, h⟩, _⟩
    cases x with
    | lab i => cases y with
      | proc => rfl
      | obs j => obtain rfl : i = j := h; rfl
      | lab _ => exact False.elim h
    | proc => cases y with
      | lab _ => rfl
      | proc | obs _ => exact False.elim h
    | obs _ => cases y <;> exact False.elim h
  right_inv _ := rfl

end ProcEquivs

section ProcModel
variable {Pty : Type u₁} [Fintype Pty] [DecidableEq Pty]
  {InB : Pty → Type u₂} [∀ i, Fintype (InB i)] [∀ i, DecidableEq (InB i)]
  {OutB : Pty → Type u₃} [∀ i, Fintype (OutB i)] [∀ i, DecidableEq (OutB i)]
  {OutX : Pty → Type u₄} [∀ i, Fintype (OutX i)]

/-- Party index extracted from an observed vertex of `procMappedCausalGraph`. -/
@[expose] def procObsPty {v : ProcMappedVertex Pty}
    (hv : v ∈ (procMappedCausalGraph Pty).observed) : Pty :=
  match v with
  | .obs i => i
  | .lab _ => False.elim (by rcases hv with ⟨_, h⟩; cases h)
  | .proc => False.elim (by rcases hv with ⟨_, h⟩; cases h)

/-- Internal CPTP mechanism at an unobserved vertex of `procMappedCausalModel`. -/
def procMappedUnobsChannel
    (W : CStarMatrix (ProcIdx InB OutB) (ProcIdx InB OutB) ℂ) (hW : IsValidProcessMatrix W)
    (inst : ∀ i : Pty, QuantumInstrument (InB i) (OutB i) (OutX i))
    (v : (procMappedCausalGraph Pty).unobserved) :
    QuantumChannel
      (EdgeConfig (procEdgeBasisFn InB OutB OutX) (inEdges (procMappedDigraph Pty) v.1))
      (EdgeConfig (procEdgeBasisFn InB OutB OutX) (outEdges (procMappedDigraph Pty) v.1)) :=
  match hv : v.1 with
  | .lab i =>
    let _ := Classical.decEq (OutX i)
    QuantumChannel.mk
      (reindexCP (procLabInEquiv i).symm (procLabOutEquiv i).symm
        (dilatedInstrumentChannel (inst i)).toCP)
      (isTracePreserving_reindexCP _ _ (dilatedInstrumentChannel (inst i)).isTracePreserving)
  | .proc => QuantumChannel.mk
      (reindexCP procProcInEquiv.symm procProcOutEquiv.symm (processMatrixChannel W hW).toCP)
      (isTracePreserving_reindexCP _ _ (processMatrixChannel W hW).isTracePreserving)
  | .obs i => False.elim (v.2 ⟨i, hv.symm⟩)

/-- Internal POVM at an observed vertex of `procMappedCausalModel`. -/
def procMappedObsPOVM (v : (procMappedCausalGraph Pty).observed) :
    QuantumObservable
      (EdgeConfig (procEdgeBasisFn InB OutB OutX) (inEdges (procMappedDigraph Pty) v.1))
      (OutX (procObsPty v.2)) :=
  match v with
  | ⟨.obs i, _⟩ =>
    let _ := Classical.decEq (OutX i)
    (QuantumObservable.mk
      (fun x : OutX i ↦ reindexOp (procObsInEquiv i).symm (stdBasis x x))
      (fun x ↦ (reindexOp_nonneg_iff _ _).mpr (stdBasis_diag_nonneg x))
      (by rw [← map_sum, ← one_eq_sum_stdBasis, reindexOp_one]) :
      QuantumObservable
        (EdgeConfig (procEdgeBasisFn InB OutB OutX) (inEdges (procMappedDigraph Pty) (.obs i)))
        (OutX i))
  | ⟨.lab _, hv⟩ | ⟨.proc, hv⟩ => False.elim (by rcases hv with ⟨_, h⟩; cases h)

/-- Outgoing classical edges of `procMappedUnobsChannel` decohere in the outcome basis. -/
theorem decohere_procMappedUnobsChannel
    (W : CStarMatrix (ProcIdx InB OutB) (ProcIdx InB OutB) ℂ) (hW : IsValidProcessMatrix W)
    (inst : ∀ i : Pty, QuantumInstrument (InB i) (OutB i) (OutX i))
    (v : (procMappedCausalGraph Pty).unobserved) :
    (decohereChannel (EdgeBasis := procEdgeBasisFn InB OutB OutX)
      (outEdges (procMappedDigraph Pty) v.1)
      (outClassicalEdges (procMappedCausalGraph Pty) v.1)).comp
      (procMappedUnobsChannel W hW inst v) = procMappedUnobsChannel W hW inst v := by
  classical
  ext ρ c c'
  rw [QuantumChannel.comp_apply, decohereChannel_apply]
  by_cases hDec : ∀ e : outEdges (procMappedDigraph Pty) v.1,
      e.1 ∈ outClassicalEdges (procMappedCausalGraph Pty) v.1 → c.coord e = c'.coord e
  · rw [@ite_eq_left _ (Classical.propDecidable _) hDec]
  · rw [@ite_eq_right _ (Classical.propDecidable _) hDec]
    push Not at hDec
    obtain ⟨⟨e, he⟩, heCl, hneC⟩ := hDec
    rcases v with ⟨v1, hv1⟩
    dsimp only at ρ c c' he heCl hneC ⊢
    cases v1 with
    | obs i => exact False.elim (hv1 ⟨i, rfl⟩)
    | proc =>
      exfalso
      obtain ⟨k, hk⟩ := heCl.2
      rw [mem_outEdges_iff] at he
      have : ProcMappedVertex.proc = ProcMappedVertex.lab k :=
        he.symm.trans (congrArg Prod.fst hk)
      cases this
    | lab i =>
      obtain ⟨k, hk⟩ := heCl.2
      have hfst : e.1.1 = .lab i := mem_outEdges_iff.mp he
      have hk1 : .lab i = ProcMappedVertex.lab k := hfst.symm.trans (congrArg Prod.fst hk)
      obtain rfl : i = k := ProcMappedVertex.lab.inj hk1
      have he0 : e = ⟨(.lab i, .obs i), rfl⟩ := Subtype.ext hk
      subst he0
      have hneOut : (procLabOutEquiv i c).2 ≠ (procLabOutEquiv i c').2 :=
        fun hEq ↦ hneC (congrArg ULift.up hEq)
      dsimp only [procMappedUnobsChannel]
      rw [QuantumChannel.mk_apply, reindexCP_apply, reindexOp_apply]
      simp only [Equiv.symm_symm]
      rw [QuantumChannel.toCP_apply, dilatedInstrumentChannel_apply, ite_eq_right hneOut]

variable [∀ i, Nonempty (InB i)] [∀ i, Nonempty (OutB i)]

/-- Generic `(2N + 1)`-vertex cyclic `CausalModel` on `procMappedCausalGraph Pty` representing
any valid process matrix `W` and local quantum instruments `inst` (`gencyclic.tex:2271`). -/
@[expose] def procMappedCausalModel
    (W : CStarMatrix (ProcIdx InB OutB) (ProcIdx InB OutB) ℂ) (hW : IsValidProcessMatrix W)
    (inst : ∀ i : Pty, QuantumInstrument (InB i) (OutB i) (OutX i)) :
    CausalModel (procMappedCausalGraph Pty) :=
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
  { EdgeBasis := procEdgeBasisFn InB OutB OutX
    edgeBasisFintype := fun _ ↦ inferInstance
    edgeBasisDecidableEq := fun _ ↦ inferInstance
    edgeBasisNonempty := fun _ ↦ inferInstance
    ObsOutcome := fun v ↦ OutX (procObsPty v.2)
    obsOutcomeFintype := fun _ ↦ inferInstance
    obsOutcomeDecidableEq := fun _ ↦ Classical.decEq _
    obsOutcomeNonempty := fun _ ↦ inferInstance
    ClassicalOutcome := fun e ↦ procEdgeBasisFn InB OutB OutX e.1
    classicalOutcomeFintype := fun _ ↦ inferInstance
    classicalBasisEquiv := fun _ ↦ Equiv.refl _
    obsOutBasisEquiv := fun v e he ↦ by
      exfalso
      rcases v.2 with ⟨i, hi⟩
      rw [← hi, mem_outEdges_iff] at he
      exact (show (procMappedDigraph Pty).Adj (.obs i) e.1.2 from he ▸ e.2).elim
    unobsChannel := procMappedUnobsChannel W hW inst
    unobs_decohere := fun v _ ↦ decohere_procMappedUnobsChannel W hW inst v
    obsPOVM := procMappedObsPOVM }

/-- Canonical identification between joint outcomes of `procMappedCausalModel` and `∀ i, OutX i`.
-/
@[expose] def procMappedOutcomeEquiv
    (W : CStarMatrix (ProcIdx InB OutB) (ProcIdx InB OutB) ℂ) (hW : IsValidProcessMatrix W)
    (inst : ∀ i : Pty, QuantumInstrument (InB i) (OutB i) (OutX i)) :
    (procMappedCausalModel W hW inst).JointOutcome ≃ ∀ i : Pty, OutX i where
  toFun y i := y ⟨.obs i, ⟨i, rfl⟩⟩
  invFun x v := match v with
    | ⟨.obs i, _⟩ => x i
    | ⟨.lab _, hv⟩ | ⟨.proc, hv⟩ => False.elim (by rcases hv with ⟨_, h⟩; cases h)
  left_inv y := by
    funext ⟨v, hv⟩
    cases v with
    | obs i => rfl
    | lab _ | proc => exfalso; rcases hv with ⟨_, h⟩; cases h
  right_inv _ := rfl

@[simp] theorem procMappedOutcomeEquiv_apply
    (W : CStarMatrix (ProcIdx InB OutB) (ProcIdx InB OutB) ℂ) (hW : IsValidProcessMatrix W)
    (inst : ∀ i : Pty, QuantumInstrument (InB i) (OutB i) (OutX i))
    (y : (procMappedCausalModel W hW inst).JointOutcome) (i : Pty) :
    procMappedOutcomeEquiv W hW inst y i = y ⟨.obs i, ⟨i, rfl⟩⟩ := rfl

/-- Self-cycle contraction of `procMappedCausalModel` equals the Born trace of `W` against
`jointChoiTranspose` (`gencyclic.tex:2271`). -/
theorem selfCycle_maxOpenCPMap_procMappedCausalModel_eq
    (W : CStarMatrix (ProcIdx InB OutB) (ProcIdx InB OutB) ℂ) (hW : IsValidProcessMatrix W)
    (inst : ∀ i : Pty, QuantumInstrument (InB i) (OutB i) (OutX i))
    (y : (procMappedCausalModel W hW inst).JointOutcome) :
    selfCycle ((procMappedCausalModel W hW inst).maxOpenCPMap y).toLinearMap =
      trace (W * jointChoiTranspose
        fun i ↦ inst i (procMappedOutcomeEquiv W hW inst y i)) := by
  classical
  let _ : ∀ i, Nonempty (OutX i) := fun i ↦ nonempty_outX_of_instrument (inst i)
  let CM' := procMappedCausalModel W hW inst
  let x : ∀ i, OutX i := procMappedOutcomeEquiv W hW inst y
  let eU := procUnivConfigEquiv (Pty := Pty) (InB := InB) (OutB := OutB) (OutX := OutX)
  let eVert : ProcMappedVertex Pty ≃ Pty ⊕ Unit ⊕ Pty :=
    ⟨fun | .lab i => .inl i | .proc => .inr (.inl ()) | .obs i => .inr (.inr i),
     fun | .inl i => .lab i | .inr (.inl ()) => .proc | .inr (.inr i) => .obs i,
     fun v ↦ by cases v <;> rfl, fun s ↦ by rcases s with _ | _ | _ <;> rfl⟩
  rw [CM'.selfCycle_maxOpenCPMap_eq y]
  change (∑ b : EdgeConfig (procEdgeBasisFn InB OutB OutX) Set.univ,
      ∑ b' : EdgeConfig (procEdgeBasisFn InB OutB OutX) Set.univ,
        ∏ v : ProcMappedVertex Pty, CM'.vertexCPMap y v
          (stdBasis (b.restrict (Set.subset_univ _)) (b'.restrict (Set.subset_univ _)))
          (b.restrict (Set.subset_univ _)) (b'.restrict (Set.subset_univ _))) = _
  rw [sum_equiv_two eU]
  simp only [Fintype.sum_prod_type]
  have hprod (aIn aIn' : ∀ i, InB i) (aOut aOut' : ∀ i, OutB i) (xC xC' : ∀ i, OutX i) :
      (∏ v : ProcMappedVertex Pty, CM'.vertexCPMap y v
        (stdBasis ((eU.symm (aIn, aOut, xC)).restrict (Set.subset_univ _))
          ((eU.symm (aIn', aOut', xC')).restrict (Set.subset_univ _)))
        ((eU.symm (aIn, aOut, xC)).restrict (Set.subset_univ _))
        ((eU.symm (aIn', aOut', xC')).restrict (Set.subset_univ _))) =
      (∏ i : Pty, if xC i = x i ∧ xC' i = x i then (1 : ℂ) else 0) *
        (if xC = xC' then
          W (aIn, aOut) (aIn', aOut') *
            ∏ i : Pty, inst i (xC i) (stdBasis (aIn i) (aIn' i)) (aOut i) (aOut' i)
        else 0) := by
    let β := eU.symm (aIn, aOut, xC)
    let β' := eU.symm (aIn', aOut', xC')
    let fV (v : ProcMappedVertex Pty) : ℂ := CM'.vertexCPMap y v
      (stdBasis (β.restrict (Set.subset_univ _)) (β'.restrict (Set.subset_univ _)))
      (β.restrict (Set.subset_univ _)) (β'.restrict (Set.subset_univ _))
    rw [Fintype.prod_equiv eVert fV (fun s ↦ fV (eVert.symm s))
        (fun v ↦ congrArg fV (eVert.symm_apply_apply v).symm),
      Fintype.prod_sum_type, Fintype.prod_sum_type,
      show (∏ u : Unit, fV (eVert.symm (.inr (.inl u)))) = fV (eVert.symm (.inr (.inl ()))) from
        Fintype.prod_unique _]
    have hEvL (i : Pty) : eVert.symm (.inl i) = .lab i := rfl
    have hEvP : eVert.symm (.inr (.inl ())) = .proc := rfl
    have hEvO (i : Pty) : eVert.symm (.inr (.inr i)) = .obs i := rfl
    simp only [hEvL, hEvP, hEvO]
    have hLab (i : Pty) : fV (.lab i) =
        if xC i = xC' i then
          inst i (xC i) (stdBasis (aIn i) (aIn' i)) (aOut i) (aOut' i)
        else 0 := by
      dsimp only [fV]
      have hlu : ProcMappedVertex.lab i ∈ (procMappedCausalGraph Pty).unobserved := by
        rintro ⟨_, h⟩; cases h
      rw [CM'.vertexCPMap_of_mem_unobserved y hlu]
      change reindexCP (procLabInEquiv i).symm (procLabOutEquiv i).symm
          (dilatedInstrumentChannel (inst i)).toCP
          (stdBasis (β.restrict (Set.subset_univ _)) (β'.restrict (Set.subset_univ _)))
          (β.restrict (Set.subset_univ _)) (β'.restrict (Set.subset_univ _)) = _
      rw [reindexCP_apply, reindexOp_apply, reindexOp_stdBasis]
      simp only [Equiv.symm_symm]
      have hIn1 : procLabInEquiv i (β.restrict (Set.subset_univ _)) = aIn i := rfl
      have hIn2 : procLabInEquiv i (β'.restrict (Set.subset_univ _)) = aIn' i := rfl
      have hOut1 : procLabOutEquiv i (β.restrict (Set.subset_univ _)) = (aOut i, xC i) := rfl
      have hOut2 : procLabOutEquiv i (β'.restrict (Set.subset_univ _)) = (aOut' i, xC' i) := rfl
      rw [hIn1, hIn2, hOut1, hOut2, QuantumChannel.toCP_apply, dilatedInstrumentChannel_apply]
    have hProc : fV .proc = W (aIn, aOut) (aIn', aOut') := by
      dsimp only [fV]
      have hpu : ProcMappedVertex.proc ∈ (procMappedCausalGraph Pty).unobserved := by
        rintro ⟨_, h⟩; cases h
      rw [CM'.vertexCPMap_of_mem_unobserved y hpu]
      change reindexCP procProcInEquiv.symm procProcOutEquiv.symm
          (processMatrixChannel W hW).toCP
          (stdBasis (β.restrict (Set.subset_univ _)) (β'.restrict (Set.subset_univ _)))
          (β.restrict (Set.subset_univ _)) (β'.restrict (Set.subset_univ _)) = _
      rw [reindexCP_apply, reindexOp_apply, reindexOp_stdBasis]
      simp only [Equiv.symm_symm]
      have hPIn1 : procProcInEquiv (β.restrict (Set.subset_univ _)) = aOut := rfl
      have hPIn2 : procProcInEquiv (β'.restrict (Set.subset_univ _)) = aOut' := rfl
      have hPOut1 : procProcOutEquiv (β.restrict (Set.subset_univ _)) = aIn := rfl
      have hPOut2 : procProcOutEquiv (β'.restrict (Set.subset_univ _)) = aIn' := rfl
      rw [hPIn1, hPIn2, hPOut1, hPOut2, QuantumChannel.toCP_apply,
        processMatrixChannel_stdBasis]
    have hObs (i : Pty) : fV (.obs i) =
        if xC i = x i ∧ xC' i = x i then (1 : ℂ) else 0 := by
      have ho : ProcMappedVertex.obs i ∈ (procMappedCausalGraph Pty).observed := ⟨i, rfl⟩
      have hOE : outEdges (procMappedDigraph Pty) (.obs i) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun ⟨⟨z, _⟩, h⟩ hz ↦ by
          rw [mem_outEdges_iff] at hz; subst hz; exact h.elim
      exact obs_vertexCPMap_eq CM' y ⟨.obs i, ho⟩ hOE _ _ _ _ (procObsInEquiv i) (x i) (by
        ext a b
        change (reindexOp (procObsInEquiv i).symm
          (stdBasis (y ⟨.obs i, ho⟩) (y ⟨.obs i, ho⟩))) a b = _
        simp only [reindexOp_apply, stdBasis_apply]
        rfl)
    rw [prod_congr rfl fun i _ ↦ hLab i, hProc, prod_congr rfl fun i _ ↦ hObs i]
    by_cases hEq : xC = xC'
    · subst hEq
      simp only [↓reduceIte]
      ring
    · rw [ite_eq_right hEq, mul_zero]
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hEq
      rw [prod_eq_zero (mem_univ i₀) (by simp [hi₀]), zero_mul]
  simp_rw [hprod]
  rw [sum6_reorder]
  have hcol (aIn aIn' : ∀ i, InB i) (aOut aOut' : ∀ i, OutB i) :
      (∑ xC : ∀ i, OutX i, ∑ xC' : ∀ i, OutX i,
        (∏ i : Pty, if xC i = x i ∧ xC' i = x i then (1 : ℂ) else 0) *
          if xC = xC' then W (aIn, aOut) (aIn', aOut') *
            ∏ i : Pty, inst i (xC i) (stdBasis (aIn i) (aIn' i)) (aOut i) (aOut' i) else 0) =
      W (aIn, aOut) (aIn', aOut') *
        ∏ i : Pty, inst i (x i) (stdBasis (aIn i) (aIn' i)) (aOut i) (aOut' i) :=
    xCollapse_sum x _
  simp_rw [hcol]
  change (∑ aIn : ∀ i, InB i, ∑ aOut : ∀ i, OutB i,
      ∑ aIn' : ∀ i, InB i, ∑ aOut' : ∀ i, OutB i,
        W (aIn, aOut) (aIn', aOut') *
          ∏ i, inst i (x i) (stdBasis (aIn i) (aIn' i)) (aOut i) (aOut' i)) = _
  rw [trace_def, Matrix.trace]
  simp only [Matrix.diag_apply, CStarMatrix.ofMatrix_symm_apply, CStarMatrix.mul_apply,
    Fintype.sum_prod_type, jointChoiTranspose_apply]
  refine sum_congr rfl fun aIn _ ↦ sum_congr rfl fun aOut _ ↦
    sum_congr rfl fun aIn' _ ↦ sum_congr rfl fun aOut' _ ↦ rfl

/-- Cycle weight of `procMappedCausalModel` equals `bloProb` (`gencyclic.tex:2271`). -/
theorem cycleWeight_procMappedCausalModel_eq
    (W : CStarMatrix (ProcIdx InB OutB) (ProcIdx InB OutB) ℂ) (hW : IsValidProcessMatrix W)
    (inst : ∀ i : Pty, QuantumInstrument (InB i) (OutB i) (OutX i))
    (y : (procMappedCausalModel W hW inst).JointOutcome) :
    (procMappedCausalModel W hW inst).cycleWeight y =
      bloProb W inst (procMappedOutcomeEquiv W hW inst y) := by
  classical
  rw [CausalModel.cycleWeight_def, bloProb_def,
    selfCycle_maxOpenCPMap_procMappedCausalModel_eq W hW inst y]

private lemma sum_cycleWeight_procMappedCausalModel
    (W : CStarMatrix (ProcIdx InB OutB) (ProcIdx InB OutB) ℂ) (hW : IsValidProcessMatrix W)
    (inst : ∀ i : Pty, QuantumInstrument (InB i) (OutB i) (OutX i)) :
    ∑ y : (procMappedCausalModel W hW inst).JointOutcome,
      (procMappedCausalModel W hW inst).cycleWeight y = 1 := by
  classical
  simp_rw [cycleWeight_procMappedCausalModel_eq W hW inst]
  rw [Fintype.sum_equiv (procMappedOutcomeEquiv W hW inst) _ _ fun _ ↦ rfl]
  exact (hW.isProbDist_bloProb inst).sum_eq_one

/-- `procMappedCausalModel` is consistent for every valid process matrix `W`. -/
theorem isConsistent_procMappedCausalModel
    (W : CStarMatrix (ProcIdx InB OutB) (ProcIdx InB OutB) ℂ) (hW : IsValidProcessMatrix W)
    (inst : ∀ i : Pty, QuantumInstrument (InB i) (OutB i) (OutX i)) :
    (procMappedCausalModel W hW inst).IsConsistent := by
  rw [CausalModel.isConsistent_iff, sum_cycleWeight_procMappedCausalModel W hW inst]
  exact zero_lt_one

/-- Cyclic probability distribution of `procMappedCausalModel` is a normalized probability
distribution. -/
theorem isProbDist_cyclicProb_procMappedCausalModel
    (W : CStarMatrix (ProcIdx InB OutB) (ProcIdx InB OutB) ℂ) (hW : IsValidProcessMatrix W)
    (inst : ∀ i : Pty, QuantumInstrument (InB i) (OutB i) (OutX i)) :
    ProbabilityTheory.IsProbDist (procMappedCausalModel W hW inst).cyclicProb :=
  CausalModel.isProbDist_cyclicProb _ (isConsistent_procMappedCausalModel W hW inst)

/-- Cyclic probability of `procMappedCausalModel` agrees identically with `bloProb`
(`gencyclic.tex:2271`). -/
theorem cyclicProb_procMappedCausalModel_eq_bloProb
    (W : CStarMatrix (ProcIdx InB OutB) (ProcIdx InB OutB) ℂ) (hW : IsValidProcessMatrix W)
    (inst : ∀ i : Pty, QuantumInstrument (InB i) (OutB i) (OutX i))
    (y : (procMappedCausalModel W hW inst).JointOutcome) :
    (procMappedCausalModel W hW inst).cyclicProb y =
      bloProb W inst (procMappedOutcomeEquiv W hW inst y) := by
  rw [CausalModel.cyclicProb_def, sum_cycleWeight_procMappedCausalModel W hW inst, div_one,
    cycleWeight_procMappedCausalModel_eq]

/-- `procMappedCausalModel` is probabilistically Markovian (`gencyclic.tex:2271`). -/
theorem isProbabilisticallyMarkov_procMappedCausalModel
    (W : CStarMatrix (ProcIdx InB OutB) (ProcIdx InB OutB) ℂ) (hW : IsValidProcessMatrix W)
    (inst : ∀ i : Pty, QuantumInstrument (InB i) (OutB i) (OutX i)) :
    (procMappedCausalModel W hW inst).IsProbabilisticallyMarkov :=
  (CausalModel.isProbabilisticallyMarkov_iff_sum_cycleWeight_eq_one _).mpr
    (sum_cycleWeight_procMappedCausalModel W hW inst)

end ProcModel

section UnfaithfulnessWitness

/-- Directed path from `.lab 0` to `.lab 1` in `procMappedDigraph (Fin 2)` via `.proc`. -/
theorem procMappedDigraph_transGen_lab_zero_one :
    Relation.TransGen (procMappedDigraph (Fin 2)).Adj (.lab 0) (.lab 1) :=
  procMappedDigraph_transGen_lab 0 1

/-- Independent two-party quantum causal description on the empty graph on `Fin 2`, preparing
$|0\rangle\langle 0| \otimes |0\rangle\langle 0|$ (`gencyclic.tex:2274`). -/
@[expose] def emptyFin2QuantumCausalDescription {OutX : Fin 2 → Type*} [∀ i, Fintype (OutX i)]
    (inst : ∀ i : Fin 2, QuantumInstrument (Fin 2) (Fin 2) (OutX i)) :
    QuantumCausalDescription where
  V := Fin 2
  graph := ⟨fun _ _ ↦ False⟩
  MechIn _ := Fin 2
  MechOut i := Fin 2 × OutX i
  mechanism i := let _ := Classical.decEq (OutX i); dilatedInstrumentChannel (inst i)
  Outcome := ∀ i : Fin 2, OutX i
  prob x := (trace (inst 0 (x 0) (stdBasis 0 0))).re * (trace (inst 1 (x 1) (stdBasis 0 0))).re

/-- Product process matrix $|00\rangle\langle 00|$ on `Fin 2`. -/
@[expose] noncomputable def fin2ZeroProdProcessMatrix :
    CStarMatrix (ProcIdx (fun _ : Fin 2 ↦ Fin 2) (fun _ : Fin 2 ↦ Fin 2))
      (ProcIdx (fun _ : Fin 2 ↦ Fin 2) (fun _ : Fin 2 ↦ Fin 2)) ℂ :=
  choiOp1 (QuantumChannel.replace (n := ∀ _ : Fin 2, Fin 2)
    (stdBasis (fun _ : Fin 2 ↦ (0 : Fin 2)) (fun _ ↦ 0))
    (isDensityMatrix_pure_stdBasis _)).toCP.toLinearMap

theorem isValidProcessMatrix_fin2ZeroProdProcessMatrix :
    IsValidProcessMatrix fin2ZeroProdProcessMatrix :=
  isValidProcessMatrix_choiOp1_replace (isDensityMatrix_pure_stdBasis _)

/-- Under `fin2ZeroProdProcessMatrix`, the cyclic probability distribution of
`procMappedCausalModel` factorizes completely across the two parties (`gencyclic.tex:2274`). -/
theorem cyclicProb_procMappedCausalModel_fin2ZeroProd_eq {OutX : Fin 2 → Type*}
    [∀ i, Fintype (OutX i)] (inst : ∀ i : Fin 2, QuantumInstrument (Fin 2) (Fin 2) (OutX i))
    (y : (procMappedCausalModel fin2ZeroProdProcessMatrix
      isValidProcessMatrix_fin2ZeroProdProcessMatrix inst).JointOutcome) :
    (procMappedCausalModel fin2ZeroProdProcessMatrix
        isValidProcessMatrix_fin2ZeroProdProcessMatrix inst).cyclicProb y =
      (emptyFin2QuantumCausalDescription inst).prob
        (procMappedOutcomeEquiv fin2ZeroProdProcessMatrix
          isValidProcessMatrix_fin2ZeroProdProcessMatrix inst y) := by
  rw [cyclicProb_procMappedCausalModel_eq_bloProb, bloProb_def]
  let x := procMappedOutcomeEquiv fin2ZeroProdProcessMatrix
    isValidProcessMatrix_fin2ZeroProdProcessMatrix inst y
  have hchoi (aIn aIn' aOut aOut' : ∀ _ : Fin 2, Fin 2) :
      fin2ZeroProdProcessMatrix (aIn, aOut) (aIn', aOut') =
        (if aOut = aOut' then (1 : ℂ) else 0) *
          stdBasis (fun _ : Fin 2 ↦ (0 : Fin 2)) (fun _ ↦ 0) aIn aIn' := by
    rw [fin2ZeroProdProcessMatrix, choiOp1_apply]
    change QuantumChannel.replace (n := ∀ _ : Fin 2, Fin 2)
      (stdBasis (fun _ : Fin 2 ↦ (0 : Fin 2)) (fun _ ↦ 0)) _ (stdBasis aOut aOut') aIn aIn' = _
    rw [QuantumChannel.replace_apply, trace_stdBasis, CStarMatrix.smul_apply, smul_eq_mul]
  have htr : trace (fin2ZeroProdProcessMatrix * jointChoiTranspose fun i ↦ inst i (x i)) =
      trace (inst 0 (x 0) (stdBasis 0 0)) * trace (inst 1 (x 1) (stdBasis 0 0)) := by
    rw [trace_def, Matrix.trace]
    simp only [Matrix.diag_apply, CStarMatrix.ofMatrix_symm_apply, CStarMatrix.mul_apply,
      Fintype.sum_prod_type, hchoi, jointChoiTranspose_apply]
    rw [Fintype.sum_eq_single (fun _ ↦ (0 : Fin 2))]
    · have h1 (aOut : Fin 2 → Fin 2) :
          (∑ aIn' : Fin 2 → Fin 2, ∑ aOut' : Fin 2 → Fin 2,
            ((if aOut = aOut' then (1 : ℂ) else 0) *
              stdBasis (fun _ : Fin 2 ↦ (0 : Fin 2)) (fun _ ↦ 0) (fun _ ↦ 0) aIn') *
              ∏ i : Fin 2, inst i (x i) (stdBasis 0 (aIn' i)) (aOut i) (aOut' i)) =
            ∏ i : Fin 2, inst i (x i) (stdBasis 0 0) (aOut i) (aOut i) := by
        rw [Fintype.sum_eq_single (fun _ ↦ (0 : Fin 2))]
        · rw [Fintype.sum_eq_single aOut]
          · simp [stdBasis_apply]
          · intro aOut' hne; rw [ite_eq_right (Ne.symm hne), zero_mul, zero_mul]
        · intro aIn' hne; exact sum_eq_zero fun _ _ ↦ by simp [stdBasis_apply, Ne.symm hne]
      simp_rw [h1, ← Fintype.prod_sum fun i b ↦ inst i (x i) (stdBasis 0 0) b b]
      exact Fin.prod_univ_two fun i ↦ trace (inst i (x i) (stdBasis 0 0))
    · intro aIn hne
      exact sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦ by
        simp [stdBasis_apply, Ne.symm hne]
  have hnn (i : Fin 2) : 0 ≤ trace (inst i (x i) (stdBasis 0 0)) := by
    have h0 : 0 ≤ (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) := by
      have h := star_mul_self_nonneg (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)
      rwa [star_one, one_mul] at h
    simpa [one_mul] using CStarMatrix.trace_mul_nonneg h0
      (_root_.map_nonneg (inst i (x i)) (stdBasis_diag_nonneg 0))
  have him0 : (trace (inst 0 (x 0) (stdBasis 0 0))).im = 0 := (Complex.nonneg_iff.mp (hnn 0)).2.symm
  have him1 : (trace (inst 1 (x 1) (stdBasis 0 0))).im = 0 := (Complex.nonneg_iff.mp (hnn 1)).2.symm
  rw [htr, Complex.mul_re, him0, him1]
  simp [emptyFin2QuantumCausalDescription, x]

/-- Unfaithfulness witness (`gencyclic.tex:2274`): `procMappedCausalModel` preserves local
mechanisms and reproduces the factorized probabilities of `emptyFin2QuantumCausalDescription`,
yet fails `IsFaithfulMapping` along `ProcMappedVertex.lab` because `.lab 0` reaches `.lab 1` via
`.proc`. -/
theorem not_isFaithfulMapping_procMappedCausalModel_fin_two {OutX : Fin 2 → Type*}
    [∀ i, Fintype (OutX i)] (inst : ∀ i : Fin 2, QuantumInstrument (Fin 2) (Fin 2) (OutX i)) :
    ¬ IsFaithfulMapping (emptyFin2QuantumCausalDescription inst)
      (procMappedCausalModel fin2ZeroProdProcessMatrix
        isValidProcessMatrix_fin2ZeroProdProcessMatrix inst).toQuantumCausalDescription
      ProcMappedVertex.lab
      (procMappedOutcomeEquiv fin2ZeroProdProcessMatrix
        isValidProcessMatrix_fin2ZeroProdProcessMatrix inst) := by
  intro hF
  have hno : ¬ Relation.TransGen (emptyFin2QuantumCausalDescription inst).graph.Adj
      (0 : Fin 2) (1 : Fin 2) := by
    intro h; obtain ⟨_, h0, _⟩ := Relation.TransGen.head'_iff.mp h; exact h0
  exact (hF.2.1 (0 : Fin 2) (1 : Fin 2) hno) procMappedDigraph_transGen_lab_zero_one

private lemma emptyFin2_procMapped_mech_equiv
    (W : CStarMatrix (ProcIdx (fun _ : Fin 2 ↦ Fin 2) (fun _ : Fin 2 ↦ Fin 2))
      (ProcIdx (fun _ : Fin 2 ↦ Fin 2) (fun _ : Fin 2 ↦ Fin 2)) ℂ)
    (hW : IsValidProcessMatrix W)
    (inst : ∀ _ : Fin 2, QuantumInstrument (Fin 2) (Fin 2) (Fin 2)) (i : Fin 2) :
    let D₁ := emptyFin2QuantumCausalDescription inst
    let D₂ := (procMappedCausalModel W hW inst).toQuantumCausalDescription
    ∃ (eIn : D₁.MechIn i ≃ D₂.MechIn (.lab i))
        (eOut : D₁.MechOut i ≃ D₂.MechOut (.lab i)),
      @reindexCP _ _ _ _ (D₁.mechInFintype i) (D₂.mechInFintype (.lab i))
        (D₁.mechOutFintype i) (D₂.mechOutFintype (.lab i)) eIn eOut
        (@QuantumChannel.toCP _ _ (D₁.mechInFintype i) (D₁.mechOutFintype i)
          (D₁.mechanism i)) =
        @QuantumChannel.toCP _ _ (D₂.mechInFintype (.lab i)) (D₂.mechOutFintype (.lab i))
          (D₂.mechanism (.lab i)) := by
  let CM' := procMappedCausalModel W hW inst
  refine ⟨(procLabInEquiv (InB := fun _ ↦ Fin 2) (OutB := fun _ ↦ Fin 2)
      (OutX := fun _ ↦ Fin 2) i).symm,
    (procLabOutEquiv (InB := fun _ ↦ Fin 2) (OutB := fun _ ↦ Fin 2)
      (OutX := fun _ ↦ Fin 2) i).symm, ?_⟩
  have hlu : ProcMappedVertex.lab i ∈ (procMappedCausalGraph (Fin 2)).unobserved := by
    rintro ⟨_, h⟩; cases h
  change _ = (CM'.totalVertexChannel (.lab i)).toCP
  rw [CM'.totalVertexChannel_of_mem_unobserved hlu]
  change reindexCP (procLabInEquiv i).symm (procLabOutEquiv i).symm
      (let _ := Classical.decEq (Fin 2); (dilatedInstrumentChannel (inst i)).toCP) =
    (procMappedUnobsChannel W hW inst ⟨.lab i, hlu⟩).toCP
  dsimp only [procMappedUnobsChannel]
  rw [QuantumChannel.toCP_mk]

/-- Concrete non-vacuous `Fin 2` unfaithfulness witness with computational-basis measure-and-prepare
instruments at both parties (`gencyclic.tex:2274`). -/
theorem exists_unfaithful_procMappedCausalModel_fin_two :
    ∃ (inst : ∀ _ : Fin 2, QuantumInstrument (Fin 2) (Fin 2) (Fin 2)),
      (let D₁ := emptyFin2QuantumCausalDescription inst
       let D₂ := (procMappedCausalModel fin2ZeroProdProcessMatrix
         isValidProcessMatrix_fin2ZeroProdProcessMatrix inst).toQuantumCausalDescription
       ∀ i : Fin 2, ∃ (eIn : D₁.MechIn i ≃ D₂.MechIn (.lab i))
           (eOut : D₁.MechOut i ≃ D₂.MechOut (.lab i)),
         @reindexCP _ _ _ _ (D₁.mechInFintype i) (D₂.mechInFintype (.lab i))
           (D₁.mechOutFintype i) (D₂.mechOutFintype (.lab i)) eIn eOut
           (@QuantumChannel.toCP _ _ (D₁.mechInFintype i) (D₁.mechOutFintype i)
             (D₁.mechanism i)) =
           @QuantumChannel.toCP _ _ (D₂.mechInFintype (.lab i)) (D₂.mechOutFintype (.lab i))
             (D₂.mechanism (.lab i))) ∧
      (∀ y, (procMappedCausalModel fin2ZeroProdProcessMatrix
          isValidProcessMatrix_fin2ZeroProdProcessMatrix inst).cyclicProb y =
        (emptyFin2QuantumCausalDescription inst).prob
          (procMappedOutcomeEquiv fin2ZeroProdProcessMatrix
            isValidProcessMatrix_fin2ZeroProdProcessMatrix inst y)) ∧
      ¬ IsFaithfulMapping (emptyFin2QuantumCausalDescription inst)
        (procMappedCausalModel fin2ZeroProdProcessMatrix
          isValidProcessMatrix_fin2ZeroProdProcessMatrix inst).toQuantumCausalDescription
        ProcMappedVertex.lab
        (procMappedOutcomeEquiv fin2ZeroProdProcessMatrix
          isValidProcessMatrix_fin2ZeroProdProcessMatrix inst) := by
  let inst : ∀ _ : Fin 2, QuantumInstrument (Fin 2) (Fin 2) (Fin 2) := fun _ ↦
    QuantumInstrument.measureAndPrepare (QuantumObservable.stdBasisProj (Fin 2))
      (stdBasis 0 0) (isDensityMatrix_pure_stdBasis 0)
  exact ⟨inst,
    emptyFin2_procMapped_mech_equiv fin2ZeroProdProcessMatrix
      isValidProcessMatrix_fin2ZeroProdProcessMatrix inst,
    cyclicProb_procMappedCausalModel_fin2ZeroProd_eq inst,
    not_isFaithfulMapping_procMappedCausalModel_fin_two inst⟩

end UnfaithfulnessWitness

end ProcGraphAndModel

end ProcessMapping

end Papers.arxiv_2502_04168
end
