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
public import Papers.arxiv_2502_04168.DSepCompleteness
public import Papers.arxiv_2502_04168.PSepDefs
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
/-!
# Functional Causal Models and Embedding into Quantum Causal Models

Formalizes Appendix B.2 (`\label{sec:classical aspects}`, Definitions 24–28, Lemma 28, and
latent-vertex marginalization `\label{Remark:unobserved in fcm}`) and Appendix B.4
(`\label{sec:equivalence_of_defs_fCM}`, Lemma 31 Steps 1–6 and Lemma 32
`\label{lem: decoherence in fcm}`) of `arXiv:2502.04168v1` under standard Lean axioms.
Source discrepancies: none.
-/
@[expose] public section
namespace Papers.arxiv_2502_04168
open scoped BigOperators ComplexOrder CStarAlgebra Kronecker MatrixOrder
open ProbabilityTheory QuantumInformation
open CStarMatrix (ofMatrix stdBasis trace ofMatrix_apply stdBasis_apply trace_mul_stdBasis
  trace_stdBasis)
open Finset (sum_congr sum_eq_zero sum_comm mul_sum sum_mul prod_congr prod_pos mem_univ)

private lemma decohereChannel_stdBasis_diag {V : Type*} [Finite V] {D : Digraph V}
    {EB : D.arcSet → Type*} [∀ e, Finite (EB e)] (E' E_dec : Set D.arcSet)
    (bc : EdgeConfig EB E') : decohereChannel E' E_dec (stdBasis bc bc) = stdBasis bc bc := by
  ext b b'; rw [decohereChannel_apply]
  by_cases hbb' : b = b'
  · subst hbb'; exact ite_eq_left fun _ _ ↦ rfl
  · by_cases hdec : ∀ e : E', e.1 ∈ E_dec → b.coord e = b'.coord e
    · rw [ite_eq_left hdec, stdBasis_apply, ite_eq_right fun h ↦ hbb' (h.1.symm.trans h.2)]
    · rw [ite_eq_right hdec, stdBasis_apply, ite_eq_right fun h ↦ hbb' (h.1.symm.trans h.2)]

private lemma sum_smul_stdBasis_diag_apply {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℂ) (a b : α) : (∑ c : α, f c • stdBasis c c) a b = if a = b then f a else 0 := by
  rw [CStarMatrix.sum_apply]; by_cases hab : a = b
  · subst hab; rw [ite_eq_left rfl, Fintype.sum_eq_single a fun c hc ↦ by
      rw [CStarMatrix.smul_apply, stdBasis_apply, ite_eq_right fun h ↦ hc h.1, smul_zero]]
    rw [CStarMatrix.smul_apply, stdBasis_apply, ite_eq_left (⟨rfl, rfl⟩ : _ ∧ _), smul_eq_mul,
      mul_one]
  · rw [ite_eq_right hab]; exact sum_eq_zero fun c _ ↦ by
      rw [CStarMatrix.smul_apply, stdBasis_apply]
      split_ifs with h
      · exact False.elim (hab (h.1.symm.trans h.2))
      · exact smul_zero _

private lemma sum_diag_stdBasis_eq {α : Type*} [Fintype α] [DecidableEq α] (p q : α × α) :
    (∑ x : α, (stdBasis (x, x) (x, x) : CStarMatrix (α × α) (α × α) ℂ)) p q =
      if p = q ∧ p.1 = p.2 then 1 else 0 := by
  rw [CStarMatrix.sum_apply]; by_cases h : p = q ∧ p.1 = p.2
  · obtain ⟨rfl, hp12⟩ := h; rw [ite_eq_left ⟨rfl, hp12⟩, Fintype.sum_eq_single p.1 fun x hx ↦ by
      rw [stdBasis_apply, ite_eq_right fun h' ↦ hx (congrArg Prod.fst h'.1)]]
    have hp : (p.1, p.1) = p := Prod.ext rfl hp12
    rw [hp, stdBasis_apply, ite_eq_left (⟨rfl, rfl⟩ : _ ∧ _)]
  · rw [ite_eq_right h]; exact sum_eq_zero fun x _ ↦ by
      rw [stdBasis_apply, ite_eq_right fun h' ↦ h ⟨h'.1.symm.trans h'.2,
        (congrArg Prod.fst h'.1).symm.trans (congrArg Prod.snd h'.1)⟩]

private lemma sum_tele_prod_eq {Z W V : Type*} [Fintype Z] [Fintype W] [DecidableEq W]
    [Fintype V] {X_w : W → Type*} [∀ w, DecidableEq (X_w w)] [∀ w, Fintype (X_w w)]
    (eV : Z ≃ (W ⊕ W) ⊕ V) (ker : (∀ w, X_w w) → Z → ℝ) (target : ∀ w, X_w w)
    (pPre : W → ℝ) (wOrig : ℝ)
    (hpost : ∀ r w, ker r (eV.symm (.inl (.inl w))) = if r w = target w then 1 else 0)
    (hpre : ∀ r w, ker r (eV.symm (.inl (.inr w))) = pPre w)
    (horig : (∏ v : V, ker target (eV.symm (.inr v))) = wOrig) :
    (∑ r : (∀ w, X_w w), ∏ z : Z, ker r z) = (∏ w : W, pPre w) * wOrig := by
  classical
  have hterm (r : ∀ w, X_w w) :
      (∏ z : Z, ker r z) = if r = target then (∏ w : W, pPre w) * wOrig else 0 := by
    rw [Fintype.prod_equiv eV _ (fun s ↦ ker r (eV.symm s)) fun z ↦ by
        rw [Equiv.symm_apply_apply], Fintype.prod_sum_type, Fintype.prod_sum_type]
    by_cases hr : r = target
    · subst hr; rw [ite_eq_left rfl,
        Finset.prod_eq_one fun w _ ↦ (hpost r w).trans (ite_eq_left rfl), one_mul,
        prod_congr rfl fun w _ ↦ hpre r w, horig]
    · rw [ite_eq_right hr]
      obtain ⟨w₀, hw₀⟩ : ∃ w₀, r w₀ ≠ target w₀ := by by_contra! h; exact hr (funext h)
      rw [Finset.prod_eq_zero (mem_univ w₀) ((hpost r w₀).trans (ite_eq_right hw₀)),
        zero_mul, zero_mul]
  simp_rw [hterm]
  rw [Fintype.sum_eq_single target (fun _ hne ↦ ite_eq_right hne), ite_eq_left rfl]

/-! ### 1. Finite functional causal models and acyclic functional probability -/
section FunctionalCausalModel

/-- Canonical bijection between `inEdges G v` and `{u : V // G.Adj u v}`. -/
def inEdgesParentEquiv {V : Type*} (G : Digraph V) (v : V) :
    inEdges G v ≃ {u : V // G.Adj u v} where
  toFun | ⟨⟨(u, _), h⟩, hw⟩ => ⟨u, (mem_inEdges_iff.mp hw) ▸ h⟩
  invFun u := ⟨⟨(u.1, v), u.2⟩, rfl⟩
  left_inv := fun ⟨⟨(_, _), _⟩, hw⟩ ↦ by cases mem_inEdges_iff.mp hw; rfl
  right_inv _ := rfl

/-- **Definition 24**: finite functional causal model on `G`. -/
structure FunctionalCausalModel {V : Type*} (G : Digraph V) where
  /-- Finite outcome alphabet $\mathcal{X}_v$ at each vertex `v`. -/
  Outcome : V → Type*
  /-- Fintype instance for `Outcome v`. -/
  [outcomeFintype : ∀ v, Fintype (Outcome v)]
  /-- DecidableEq instance for `Outcome v`. -/
  [outcomeDecidableEq : ∀ v, DecidableEq (Outcome v)]
  [outcomeNonempty : ∀ v, Nonempty (Outcome v)]
  /-- Finite exogenous error alphabet $\mathcal{U}_v$ at each vertex `v`. -/
  Error : V → Type*
  /-- Fintype instance for `Error v`. -/
  [errorFintype : ∀ v, Fintype (Error v)]
  /-- DecidableEq instance for `Error v`. -/
  [errorDecidableEq : ∀ v, DecidableEq (Error v)]
  /-- Prior probability distribution $P(u_v)$ over exogenous error `Error v`. -/
  errorProb : ∀ v : V, Error v → ℝ
  errorProb_isProbDist : ∀ v : V, IsProbDist (errorProb v)
  /-- Deterministic functional mechanism $f_v(x_{\mathrm{Pa}(v)}, u_v)$. -/
  mech : ∀ v : V, (∀ e : inEdges G v, Outcome e.1.1.1) → Error v → Outcome v

scoped[Papers.arxiv_2502_04168] attribute [instance] FunctionalCausalModel.outcomeFintype
  FunctionalCausalModel.outcomeDecidableEq FunctionalCausalModel.outcomeNonempty
  FunctionalCausalModel.errorFintype FunctionalCausalModel.errorDecidableEq

namespace FunctionalCausalModel
variable {V : Type*} {G : Digraph V} (FCM : FunctionalCausalModel G)

instance instNonemptyError (v : V) : Nonempty (FCM.Error v) :=
  (FCM.errorProb_isProbDist v).nonempty

/-- Joint outcome configuration across all vertices of `G`. -/
abbrev JointOutcome := ∀ v : V, FCM.Outcome v
/-- Joint exogenous error configuration across all vertices of `G`. -/
abbrev JointError := ∀ v : V, FCM.Error v
/-- Outcome configuration restricted to a vertex subset `S`. -/
abbrev SubsetOutcome (S : Set V) := ∀ v : S, FCM.Outcome v.1

/-- Induced conditional probability kernel $P(x_v \mid x_{\mathrm{Pa}(v)})$. -/
noncomputable def vertexKernel (v : V) (inp : ∀ e : inEdges G v, FCM.Outcome e.1.1.1)
    (xv : FCM.Outcome v) : ℝ :=
  ∑ uv : FCM.Error v, if xv = FCM.mech v inp uv then FCM.errorProb v uv else 0

lemma vertexKernel_def (v : V) (inp : ∀ e : inEdges G v, FCM.Outcome e.1.1.1)
    (xv : FCM.Outcome v) : FCM.vertexKernel v inp xv =
      ∑ uv : FCM.Error v, if xv = FCM.mech v inp uv then FCM.errorProb v uv else 0 := rfl

theorem vertexKernel_nonneg (v : V) (inp : ∀ e : inEdges G v, FCM.Outcome e.1.1.1)
    (xv : FCM.Outcome v) : 0 ≤ FCM.vertexKernel v inp xv :=
  Finset.sum_nonneg fun uv _ ↦ by
    split_ifs; exacts [(FCM.errorProb_isProbDist v).nonneg uv, le_rfl]

theorem isProbDist_vertexKernel (v : V) (inp : ∀ e : inEdges G v, FCM.Outcome e.1.1.1) :
    IsProbDist (FCM.vertexKernel v inp) := by
  rw [isProbDist_iff]; refine ⟨FCM.vertexKernel_nonneg v inp, ?_⟩
  simp_rw [vertexKernel_def]; rw [sum_comm]
  have h1 (uv : FCM.Error v) :
      (∑ xv : FCM.Outcome v, if xv = FCM.mech v inp uv then FCM.errorProb v uv else 0) =
        FCM.errorProb v uv :=
    (Fintype.sum_eq_single (FCM.mech v inp uv) fun _ h ↦ ite_eq_right h).trans (ite_eq_left rfl)
  simp_rw [h1]; exact (FCM.errorProb_isProbDist v).sum_eq_one

/-- Unnormalized functional model weight on any finite digraph `G`. -/
noncomputable def funcWeight [Fintype V] (x : FCM.JointOutcome) : ℝ :=
  let _ : DecidableEq V := Classical.decEq V
  ∑ u : FCM.JointError, ∏ v : V,
    FCM.errorProb v (u v) * (if x v = FCM.mech v (fun e ↦ x e.1.1.1) (u v) then 1 else 0)

theorem funcWeight_def [Fintype V] [DecidableEq V] (x : FCM.JointOutcome) :
    FCM.funcWeight x = ∑ u : FCM.JointError, ∏ v : V,
      FCM.errorProb v (u v) * (if x v = FCM.mech v (fun e ↦ x e.1.1.1) (u v) then 1 else 0) := by
  dsimp only [funcWeight]; convert rfl

/-- **Definition 25**: acyclic probability. -/
noncomputable def acyclicFuncProb [Fintype V] (_hG : G.IsAcyclic) (x : FCM.JointOutcome) : ℝ :=
  FCM.funcWeight x

lemma acyclicFuncProb_def [Fintype V] (hG : G.IsAcyclic) (x : FCM.JointOutcome) :
    FCM.acyclicFuncProb hG x = FCM.funcWeight x := rfl

theorem funcWeight_eq_prod_sum [Fintype V] (x : FCM.JointOutcome) :
    FCM.funcWeight x = ∏ v : V, ∑ uv : FCM.Error v,
      if x v = FCM.mech v (fun e ↦ x e.1.1.1) uv then FCM.errorProb v uv else 0 := by
  classical
  rw [FCM.funcWeight_def, Fintype.prod_sum fun (v : V) (uv : FCM.Error v) ↦
    if x v = FCM.mech v (fun e ↦ x e.1.1.1) uv then FCM.errorProb v uv else 0]
  exact sum_congr rfl fun u _ ↦ prod_congr rfl fun v _ ↦ by split_ifs <;> ring

theorem funcWeight_eq_prod_vertexKernel [Fintype V] (x : FCM.JointOutcome) :
    FCM.funcWeight x = ∏ v : V, FCM.vertexKernel v (fun e ↦ x e.1.1.1) (x v) :=
  FCM.funcWeight_eq_prod_sum x

theorem funcWeight_nonneg [Fintype V] (x : FCM.JointOutcome) : 0 ≤ FCM.funcWeight x :=
  (FCM.funcWeight_eq_prod_vertexKernel x) ▸
    Finset.prod_nonneg fun v _ ↦ FCM.vertexKernel_nonneg v _ (x v)

theorem acyclicFuncProb_nonneg [Fintype V] (hG : G.IsAcyclic) (x : FCM.JointOutcome) :
    0 ≤ FCM.acyclicFuncProb hG x := FCM.funcWeight_nonneg x

end FunctionalCausalModel
end FunctionalCausalModel

/-! ### 2. Embedding functional models into quantum causal models and Lemma 28 -/
section Embedding

/-- **Definition 26**: causal graph of an `fCM`. -/
abbrev FunctionalCausalModel.causalGraph {V : Type*} (G : Digraph V) : CausalGraph V :=
  CausalGraph.allClassicalObserved G

/-- **Definition 27**: projective POVM of $f : Y \to X$. -/
noncomputable def functionPOVM {Y X : Type*} [Fintype Y] [DecidableEq Y] [Fintype X] [DecidableEq X]
    (f : Y → X) : QuantumObservable Y X :=
  QuantumObservable.mk
    (fun x ↦ ∑ y : Y, (if x = f y then (1 : ℂ) else 0) • stdBasis y y)
    (fun x ↦ Finset.sum_nonneg fun y _ ↦ by
      by_cases h : x = f y
      · rw [ite_eq_left h, one_smul]; exact CStarMatrix.stdBasis_diag_nonneg y
      · rw [ite_eq_right h, zero_smul])
    (by
      rw [sum_comm]; simp_rw [← Finset.sum_smul]
      have h1 (y : Y) : (∑ x : X, if x = f y then (1 : ℂ) else 0) = 1 :=
        (Fintype.sum_eq_single (f y) fun _ h ↦ ite_eq_right h).trans (ite_eq_left rfl)
      simp_rw [h1, one_smul]; exact CStarMatrix.one_eq_sum_stdBasis.symm)

theorem functionPOVM_apply {Y X : Type*} [Fintype Y] [DecidableEq Y] [Fintype X] [DecidableEq X]
    (f : Y → X) (x : X) :
    functionPOVM f x = ∑ y : Y, (if x = f y then (1 : ℂ) else 0) • stdBasis y y := rfl

/-- **Equation `\label{eq:action povm func}`**:
$\mathrm{Tr}[E_x^f |y\rangle\langle y|] = \delta_{x, f(y)}$. -/
theorem trace_functionPOVM_mul_stdBasis {Y X : Type*} [Fintype Y] [DecidableEq Y]
    [Fintype X] [DecidableEq X] (f : Y → X) (x : X) (y : Y) :
    trace (functionPOVM f x * stdBasis y y) = if x = f y then 1 else 0 := by
  rw [trace_mul_stdBasis, functionPOVM_apply, sum_smul_stdBasis_diag_apply, ite_eq_left rfl]

/-- Kronecker tensor product $A \otimes B$ of operators in `CStarMatrix`. -/
def fcmKroneckerOp {I J : Type*} (A : CStarMatrix I I ℂ) (B : CStarMatrix J J ℂ) :
    CStarMatrix (I × J) (I × J) ℂ :=
  ofMatrix (ofMatrix.symm A ⊗ₖ ofMatrix.symm B)

@[simp, grind =] theorem fcmKroneckerOp_apply {I J : Type*} (A : CStarMatrix I I ℂ)
    (B : CStarMatrix J J ℂ) (p q : I × J) : fcmKroneckerOp A B p q = A p.1 q.1 * B p.2 q.2 := rfl

namespace FunctionalCausalModel
variable {V : Type*} {G : Digraph V} (FCM : FunctionalCausalModel G)

/-- Diagonal exogenous error density operator $\sigma^v$. -/
noncomputable def errorDensityState (v : V) : CStarMatrix (FCM.Error v) (FCM.Error v) ℂ :=
  ∑ uv : FCM.Error v, (FCM.errorProb v uv : ℂ) • stdBasis uv uv

lemma errorDensityState_def (v : V) :
    FCM.errorDensityState v = ∑ uv : FCM.Error v, (FCM.errorProb v uv : ℂ) • stdBasis uv uv := rfl

@[simp] theorem errorDensityState_apply (v : V) (u u' : FCM.Error v) :
    FCM.errorDensityState v u u' = if u = u' then (FCM.errorProb v u : ℂ) else 0 := by
  rw [errorDensityState_def, sum_smul_stdBasis_diag_apply]

theorem isDensityMatrix_errorDensityState (v : V) :
    CStarMatrix.IsDensityMatrix (FCM.errorDensityState v) := by
  rw [CStarMatrix.isDensityMatrix_iff, errorDensityState_def]
  refine ⟨Finset.sum_nonneg fun uv _ ↦ _root_.map_nonneg
    (CompletelyPositiveMap.smulNonneg _ ((FCM.errorProb_isProbDist v).nonneg uv)
      (CompletelyPositiveMap.id _)) (CStarMatrix.stdBasis_diag_nonneg uv), ?_⟩
  rw [CStarMatrix.trace_sum]
  have hterm (uv : FCM.Error v) :
      trace ((FCM.errorProb v uv : ℂ) • stdBasis (n := FCM.Error v) uv uv) =
        (FCM.errorProb v uv : ℂ) := by
    rw [CStarMatrix.trace_smul, trace_stdBasis, ite_eq_left rfl, smul_eq_mul, mul_one]
  simp_rw [hterm, ← Complex.ofReal_sum, (FCM.errorProb_isProbDist v).sum_eq_one,
    Complex.ofReal_one]

/-- Uncurried mechanism map on `EdgeConfig _ (inEdges G v) × FCM.Error v`. -/
def mechUncurry (v : V)
    (p : EdgeConfig (fun e : G.arcSet ↦ FCM.Outcome e.1.1) (inEdges G v) × FCM.Error v) :
    FCM.Outcome v :=
  FCM.mech v (fun e ↦ p.1.coord e) p.2

@[simp] theorem mechUncurry_apply (v : V)
    (b : EdgeConfig (fun e : G.arcSet ↦ FCM.Outcome e.1.1) (inEdges G v)) (u : FCM.Error v) :
    FCM.mechUncurry v (b, u) = FCM.mech v (fun e ↦ b.coord e) u := rfl

section FiniteGraph
variable [Fintype V]

/-- Effective vertex POVM on $\mathcal{H}_{\mathrm{In}(v)}$. -/
noncomputable def vertexPOVM (v : V) :
    QuantumObservable (EdgeConfig (fun e : G.arcSet ↦ FCM.Outcome e.1.1) (inEdges G v))
      (FCM.Outcome v) :=
  QuantumObservable.mk
    (fun x ↦ ∑ b : EdgeConfig (fun e : G.arcSet ↦ FCM.Outcome e.1.1) (inEdges G v),
      (FCM.vertexKernel v (fun e ↦ b.coord e) x : ℂ) • stdBasis b b)
    (fun x ↦ Finset.sum_nonneg fun b _ ↦ _root_.map_nonneg
      (CompletelyPositiveMap.smulNonneg _ (FCM.vertexKernel_nonneg v (fun e ↦ b.coord e) x)
        (CompletelyPositiveMap.id _)) (CStarMatrix.stdBasis_diag_nonneg b))
    (by
      rw [sum_comm]; simp_rw [← Finset.sum_smul, ← Complex.ofReal_sum,
        (FCM.isProbDist_vertexKernel v _).sum_eq_one, Complex.ofReal_one, one_smul]
      exact CStarMatrix.one_eq_sum_stdBasis.symm)

theorem vertexPOVM_apply (v : V) (x : FCM.Outcome v) :
    FCM.vertexPOVM v x =
      ∑ b : EdgeConfig (fun e : G.arcSet ↦ FCM.Outcome e.1.1) (inEdges G v),
        (∑ u : FCM.Error v,
          if x = FCM.mech v (fun e ↦ b.coord e) u then (FCM.errorProb v u : ℂ) else 0) •
          stdBasis b b := by
  classical
  change (∑ b : EdgeConfig (fun e : G.arcSet ↦ FCM.Outcome e.1.1) (inEdges G v),
    (FCM.vertexKernel v (fun e ↦ b.coord e) x : ℂ) • stdBasis b b) = _
  refine sum_congr rfl fun b _ ↦ congrArg (· • stdBasis b b) ?_
  rw [vertexKernel_def, Complex.ofReal_sum]
  exact sum_congr rfl fun u _ ↦ by
    by_cases h : x = FCM.mech v (fun e ↦ b.coord e) u <;> simp [h]

theorem trace_vertexPOVM_mul_eq (v : V) (x : FCM.Outcome v)
    (ρ : EdgeOp (fun e : G.arcSet ↦ FCM.Outcome e.1.1) (inEdges G v)) :
    trace (FCM.vertexPOVM v x * ρ) =
      trace (functionPOVM (FCM.mechUncurry v) x *
        fcmKroneckerOp ρ (FCM.errorDensityState v)) := by
  classical
  rw [vertexPOVM_apply, functionPOVM_apply, sum_mul, sum_mul, CStarMatrix.trace_sum,
    CStarMatrix.trace_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [smul_mul_assoc, CStarMatrix.trace_smul, CStarMatrix.trace_mul_comm (stdBasis b b) ρ,
    trace_mul_stdBasis, smul_eq_mul, sum_mul]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [smul_mul_assoc, CStarMatrix.trace_smul,
    CStarMatrix.trace_mul_comm (stdBasis (b, u) (b, u)) _, trace_mul_stdBasis,
    fcmKroneckerOp_apply, errorDensityState_apply, ite_eq_left rfl, mechUncurry_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Identification of the outcome alphabet of vertex `v` with outgoing arc `e`. -/
def outOutcomeEquiv {v : V} {e : G.arcSet} (he : e ∈ outEdges G v) :
    FCM.Outcome v ≃ FCM.Outcome e.1.1 where
  toFun x := (mem_outEdges_iff.mp he).symm ▸ x
  invFun x := (mem_outEdges_iff.mp he) ▸ x
  left_inv _ := by cases mem_outEdges_iff.mp he; rfl
  right_inv _ := by cases mem_outEdges_iff.mp he; rfl

/-- **Definition 28**: $\mathrm{CM}(\mathrm{fCM})_G$. -/
noncomputable abbrev toCausalModel : CausalModel (CausalGraph.allClassicalObserved G) where
  EdgeBasis e := FCM.Outcome e.1.1
  ObsOutcome v := FCM.Outcome v.1
  ClassicalOutcome e := FCM.Outcome e.1.1.1
  classicalBasisEquiv _ := Equiv.refl _
  obsOutBasisEquiv _ _ he := FCM.outOutcomeEquiv he
  unobsChannel v := False.elim v.2
  unobs_decohere v := False.elim v.2
  obsPOVM v := FCM.vertexPOVM v.1

/-- **Equation 2389**: exact action of `obsCPMap`. -/
theorem obsCPMap_toCausalModel_eq (v : (CausalGraph.allClassicalObserved G).observed)
    (x : (FCM.toCausalModel).ObsOutcome v)
    (ρ : EdgeOp (FCM.toCausalModel).EdgeBasis (inEdges G v.1)) :
    (FCM.toCausalModel).obsCPMap v x ρ =
      trace (functionPOVM (FCM.mechUncurry v.1) x *
          fcmKroneckerOp ρ (FCM.errorDensityState v.1)) •
        stdBasis ((FCM.toCausalModel).broadcastConfig v x)
          ((FCM.toCausalModel).broadcastConfig v x) := by
  rw [CausalModel.obsCPMap_apply]
  exact congrArg (· • stdBasis ((FCM.toCausalModel).broadcastConfig v x) _)
    (FCM.trace_vertexPOVM_mul_eq v.1 x ρ)

/-- **Equation `\label{eq:action of cp maps}`**: action on computational-basis product states. -/
theorem obsCPMap_toCausalModel_stdBasis (v : (CausalGraph.allClassicalObserved G).observed)
    (x : (FCM.toCausalModel).ObsOutcome v)
    (b : EdgeConfig (FCM.toCausalModel).EdgeBasis (inEdges G v.1)) :
    (FCM.toCausalModel).obsCPMap v x (stdBasis b b) =
      (∑ u : FCM.Error v.1,
        if x = FCM.mech v.1 (fun e ↦ b.coord e) u then (FCM.errorProb v.1 u : ℂ) else 0) •
        stdBasis ((FCM.toCausalModel).broadcastConfig v x)
          ((FCM.toCausalModel).broadcastConfig v x) := by
  rw [CausalModel.obsCPMap_apply, trace_mul_stdBasis]
  change (∑ c : EdgeConfig (fun e : G.arcSet ↦ FCM.Outcome e.1.1) (inEdges G v.1),
      (FCM.vertexKernel v.1 (fun e ↦ c.coord e) x : ℂ) • stdBasis c c) b b • _ = _
  rw [sum_smul_stdBasis_diag_apply, ite_eq_left rfl, vertexKernel_def, Complex.ofReal_sum]
  exact congrArg (· • stdBasis _ _) (sum_congr rfl fun u _ ↦ by
    by_cases h : x = FCM.mech v.1 (fun e ↦ b.coord e) u <;> simp [h])

/-- Canonical equivalence between joint outcomes of `FCM.toCausalModel` and `FCM`. -/
def toCausalModelJointOutcomeEquiv : (FCM.toCausalModel).JointOutcome ≃ FCM.JointOutcome where
  toFun y v := y ⟨v, Set.mem_univ v⟩
  invFun x v := x v.1
  left_inv y := by funext ⟨_, _⟩; rfl
  right_inv _ := rfl

private lemma sum_prod_toCausalModel_eq_funcWeight (x : FCM.JointOutcome) :
    (∑ b : EdgeConfig (FCM.toCausalModel).EdgeBasis Set.univ,
      ∑ b' : EdgeConfig (FCM.toCausalModel).EdgeBasis Set.univ,
        ∏ v : V, (FCM.toCausalModel).vertexCPMap (fun w ↦ x w.1) v
          (stdBasis (b.restrict (Set.subset_univ _)) (b'.restrict (Set.subset_univ _)))
          (b.restrict (Set.subset_univ _)) (b'.restrict (Set.subset_univ _))) =
      (FCM.funcWeight x : ℂ) := by
  classical
  let CM := FCM.toCausalModel
  let bStar : EdgeConfig CM.EdgeBasis Set.univ := ⟨fun e ↦ x e.1.1.1⟩
  have hbc (v : V) : CM.broadcastConfig ⟨v, Set.mem_univ v⟩ (x v) =
      bStar.restrict (Set.subset_univ (outEdges G v)) := by
    ext ⟨e, he⟩; rw [CausalModel.broadcastConfig_coord]
    change FCM.outOutcomeEquiv he (x v) = x e.1.1
    dsimp only [outOutcomeEquiv]; cases mem_outEdges_iff.mp he; rfl
  have hzero (b b' : EdgeConfig CM.EdgeBasis Set.univ) (hne : ¬ (b = bStar ∧ b' = bStar)) :
      (∏ v : V, CM.vertexCPMap (fun w ↦ x w.1) v
        (stdBasis (b.restrict (Set.subset_univ _)) (b'.restrict (Set.subset_univ _)))
        (b.restrict (Set.subset_univ _)) (b'.restrict (Set.subset_univ _))) = 0 := by
    have hex : (∃ e : G.arcSet, b.coord ⟨e, Set.mem_univ _⟩ ≠ bStar.coord ⟨e, Set.mem_univ _⟩) ∨
        (∃ e : G.arcSet, b'.coord ⟨e, Set.mem_univ _⟩ ≠ bStar.coord ⟨e, Set.mem_univ _⟩) := by
      by_contra! hall; exact hne ⟨by ext ⟨e, _⟩; exact hall.1 e, by ext ⟨e, _⟩; exact hall.2 e⟩
    rcases hex with ⟨e, he⟩ | ⟨e, he⟩ <;>
      refine Finset.prod_eq_zero (mem_univ e.1.1) ?_ <;>
      rw [CM.vertexCPMap_of_mem_observed _ (Set.mem_univ _), CausalModel.obsCPMap_apply,
        CStarMatrix.smul_apply, smul_eq_mul, hbc e.1.1, stdBasis_apply] <;>
      refine mul_eq_zero_of_right _ (ite_eq_right fun ⟨hl, hr⟩ ↦ ?_)
    exacts [he (congrArg (fun c ↦ c.coord ⟨e, rfl⟩) hl).symm,
      he (congrArg (fun c ↦ c.coord ⟨e, rfl⟩) hr).symm]
  rw [Fintype.sum_eq_single bStar fun b hb ↦ sum_eq_zero fun b' _ ↦ hzero b b' fun h ↦ hb h.1,
    Fintype.sum_eq_single bStar fun b' hb' ↦ hzero bStar b' fun h ↦ hb' h.2,
    FCM.funcWeight_eq_prod_vertexKernel, Complex.ofReal_prod]
  refine prod_congr rfl fun v _ ↦ ?_
  rw [CM.vertexCPMap_of_mem_observed _ (Set.mem_univ _),
    FCM.obsCPMap_toCausalModel_stdBasis ⟨v, Set.mem_univ v⟩ (x v), hbc v, CStarMatrix.smul_apply,
    stdBasis_apply, ite_eq_left (⟨rfl, rfl⟩ : _ ∧ _), smul_eq_mul, mul_one, vertexKernel_def,
    Complex.ofReal_sum]
  change (∑ u : FCM.Error v,
    if x v = FCM.mech v (fun e : inEdges G v ↦ x e.1.1.1) u then (FCM.errorProb v u : ℂ) else 0) =
    _
  exact sum_congr rfl fun u _ ↦ by
    by_cases h : x v = FCM.mech v (fun e ↦ x e.1.1.1) u <;> simp [h]

/-- **Lemma 31 (self-cycle weight identity)**: for *any* finite directed graph `G`,
`(FCM.toCausalModel).cycleWeight (fun v ↦ x v.1) = FCM.funcWeight x`. -/
theorem cycleWeight_toCausalModel_eq_funcWeight (x : FCM.JointOutcome) :
    (FCM.toCausalModel).cycleWeight (fun v ↦ x v.1) = FCM.funcWeight x := by
  rw [CausalModel.cycleWeight_def, (FCM.toCausalModel).selfCycle_maxOpenCPMap_eq,
    FCM.sum_prod_toCausalModel_eq_funcWeight x, Complex.ofReal_re]

private lemma sum_cycleWeight_toCausalModel_eq [DecidableEq V] :
    (∑ y : (FCM.toCausalModel).JointOutcome, (FCM.toCausalModel).cycleWeight y) =
      ∑ x : FCM.JointOutcome, FCM.funcWeight x :=
  (Fintype.sum_equiv FCM.toCausalModelJointOutcomeEquiv _
    (fun x ↦ (FCM.toCausalModel).cycleWeight (fun v ↦ x v.1)) fun _ ↦ rfl).trans
    (sum_congr rfl fun x _ ↦ FCM.cycleWeight_toCausalModel_eq_funcWeight x)

/-- **Lemma 28**. -/
theorem acyclicProb_toCausalModel_eq_acyclicFuncProb (hG : G.IsAcyclic) (x : FCM.JointOutcome) :
    (FCM.toCausalModel).acyclicProb hG (fun v ↦ x v.1) = FCM.acyclicFuncProb hG x := by
  rw [← (FCM.toCausalModel).cycleWeight_eq_acyclicProb hG,
    FCM.cycleWeight_toCausalModel_eq_funcWeight x, acyclicFuncProb_def]

theorem sum_acyclicFuncProb_eq_one [DecidableEq V] (hG : G.IsAcyclic) :
    ∑ x : FCM.JointOutcome, FCM.acyclicFuncProb hG x = 1 :=
  (sum_congr rfl fun x _ ↦ (FCM.acyclicProb_toCausalModel_eq_acyclicFuncProb hG x).symm).trans
    ((Fintype.sum_equiv FCM.toCausalModelJointOutcomeEquiv.symm _
      ((FCM.toCausalModel).acyclicProb hG) fun _ ↦ rfl).trans
      ((FCM.toCausalModel).sum_acyclicProb_eq_one hG))

theorem isProbDist_acyclicFuncProb [DecidableEq V] (hG : G.IsAcyclic) :
    IsProbDist (FCM.acyclicFuncProb hG) :=
  isProbDist_iff.mpr ⟨FCM.acyclicFuncProb_nonneg hG, FCM.sum_acyclicFuncProb_eq_one hG⟩

/-! #### Latent-vertex marginalization Remark -/

/-- Classical causal graph with observed vertex subset `Vo` and all vertices classical. -/
abbrev latentCausalGraph (G : Digraph V) (Vo : Set V) : CausalGraph V :=
  CausalGraph.ofSubsets G Vo Set.univ fun _ _ ↦ Set.subset_univ _

/-- Causal model obtained from `FCM` by marginalizing unobserved vertices outside `Vo`. -/
noncomputable abbrev toLatentCausalModel (Vo : Set V) :
    CausalModel (latentCausalGraph G Vo) where
  EdgeBasis e := FCM.Outcome e.1.1
  ObsOutcome v := FCM.Outcome v.1
  ClassicalOutcome e := FCM.Outcome e.1.1.1
  classicalBasisEquiv _ := Equiv.refl _
  obsOutBasisEquiv _ _ he := FCM.outOutcomeEquiv he
  unobsChannel v := (FCM.toCausalModel).obsTotalChannel ⟨v.1, Set.mem_univ v.1⟩
  unobs_decohere v _ := by
    ext ρ b b'
    rw [QuantumChannel.comp_apply, CausalModel.obsTotalChannel_apply, map_sum,
      CStarMatrix.sum_apply, CStarMatrix.sum_apply]
    exact sum_congr rfl fun xv _ ↦ by
      rw [CausalModel.obsCPMap_apply, map_smul, decohereChannel_stdBasis_diag]
  obsPOVM v := FCM.vertexPOVM v.1

theorem unobsChannel_toLatentCausalModel_apply (Vo : Set V)
    (v : (latentCausalGraph G Vo).unobserved)
    (ρ : EdgeOp (FCM.toLatentCausalModel Vo).EdgeBasis (inEdges G v.1)) :
    (FCM.toLatentCausalModel Vo).unobsChannel v ρ =
      ∑ x : FCM.Outcome v.1, (FCM.toCausalModel).obsCPMap ⟨v.1, Set.mem_univ v.1⟩ x ρ :=
  (FCM.toCausalModel).obsTotalChannel_apply ⟨v.1, Set.mem_univ v.1⟩ ρ

theorem cycleWeight_toLatentCausalModel_eq_sum [DecidableEq V] (Vo : Set V)
    [DecidablePred (· ∈ Vo)] (x_obs : (FCM.toLatentCausalModel Vo).JointOutcome) :
    (FCM.toLatentCausalModel Vo).cycleWeight x_obs =
      ∑ x : {y : FCM.JointOutcome // ∀ v : Vo, y v.1 = x_obs v}, FCM.funcWeight x.1 := by
  classical
  let CM_lat := FCM.toLatentCausalModel Vo; let CM_all := FCM.toCausalModel
  suffices hC : selfCycle (CM_lat.maxOpenCPMap x_obs).toLinearMap =
      ∑ x : {y : FCM.JointOutcome // ∀ v : Vo, y v.1 = x_obs v}, (FCM.funcWeight x.1 : ℂ) by
    rw [CausalModel.cycleWeight_def, hC, ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [CM_lat.selfCycle_maxOpenCPMap_eq]
  let F (b b' : EdgeConfig CM_all.EdgeBasis Set.univ) (v : V) (xv : FCM.Outcome v) : ℂ :=
    CM_all.obsCPMap ⟨v, Set.mem_univ v⟩ xv
      (stdBasis (b.restrict (Set.subset_univ _)) (b'.restrict (Set.subset_univ _)))
      (b.restrict (Set.subset_univ _)) (b'.restrict (Set.subset_univ _))
  let Gfac (b b' : EdgeConfig CM_all.EdgeBasis Set.univ) (v : V) (xv : FCM.Outcome v) : ℂ :=
    if hv : v ∈ Vo then (if xv = x_obs ⟨v, hv⟩ then F b b' v xv else 0) else F b b' v xv
  have hvert (b b' : EdgeConfig CM_all.EdgeBasis Set.univ) (v : V) :
      CM_lat.vertexCPMap x_obs v
          (stdBasis (b.restrict (Set.subset_univ _)) (b'.restrict (Set.subset_univ _)))
          (b.restrict (Set.subset_univ _)) (b'.restrict (Set.subset_univ _)) =
        ∑ xv : FCM.Outcome v, Gfac b b' v xv := by
    by_cases hv : v ∈ Vo
    · rw [CM_lat.vertexCPMap_of_mem_observed x_obs hv]; change F b b' v (x_obs ⟨v, hv⟩) = _
      dsimp only [Gfac]; simp_rw [dite_eq_left hv]
      rw [Fintype.sum_eq_single (x_obs ⟨v, hv⟩) fun _ hne ↦ ite_eq_right hne, ite_eq_left rfl]
    · rw [CM_lat.vertexCPMap_of_mem_unobserved x_obs (show v ∈ (latentCausalGraph G Vo).unobserved
        from hv)]
      change ((CM_all.obsTotalChannel ⟨v, Set.mem_univ v⟩) _) _ _ = _
      rw [CM_all.obsTotalChannel_apply, CStarMatrix.sum_apply]; dsimp only [Gfac]
      simp_rw [dite_eq_right hv]; rfl
  have hprod (b b' : EdgeConfig CM_all.EdgeBasis Set.univ) (y : FCM.JointOutcome) :
      (∏ v : V, Gfac b b' v (y v)) =
        if ∀ v : Vo, y v.1 = x_obs v then ∏ v : V, F b b' v (y v) else 0 := by
    by_cases hall : ∀ v : Vo, y v.1 = x_obs v
    · rw [ite_eq_left hall]; refine prod_congr rfl fun v _ ↦ ?_
      dsimp only [Gfac]; by_cases hv : v ∈ Vo
      · rw [dite_eq_left hv, ite_eq_left (hall ⟨v, hv⟩)]
      · rw [dite_eq_right hv]
    · rw [ite_eq_right hall]; push Not at hall; obtain ⟨⟨v, hv⟩, hne⟩ := hall
      refine Finset.prod_eq_zero (mem_univ v) ?_
      dsimp only [Gfac]; rw [dite_eq_left hv, ite_eq_right hne]
  calc (∑ b : EdgeConfig CM_all.EdgeBasis Set.univ,
      ∑ b' : EdgeConfig CM_all.EdgeBasis Set.univ, ∏ v : V, CM_lat.vertexCPMap x_obs v _ _ _)
    _ = ∑ b, ∑ b', ∑ y : FCM.JointOutcome,
          if ∀ v : Vo, y v.1 = x_obs v then ∏ v : V, F b b' v (y v) else 0 := by
        simp_rw [hvert, Fintype.prod_sum, hprod]
    _ = ∑ y : FCM.JointOutcome, ∑ b, ∑ b',
          if ∀ v : Vo, y v.1 = x_obs v then ∏ v : V, F b b' v (y v) else 0 := by
        rw [sum_congr rfl fun _ _ ↦ sum_comm, sum_comm]
    _ = ∑ y : FCM.JointOutcome,
          if ∀ v : Vo, y v.1 = x_obs v then (FCM.funcWeight y : ℂ) else 0 := by
        refine sum_congr rfl fun y _ ↦ ?_; by_cases hall : ∀ v : Vo, y v.1 = x_obs v
        · simp_rw [ite_eq_left hall]; rw [← FCM.sum_prod_toCausalModel_eq_funcWeight y]
          refine sum_congr rfl fun b _ ↦ sum_congr rfl fun b' _ ↦ prod_congr rfl fun v _ ↦ ?_
          rw [CM_all.vertexCPMap_of_mem_observed _ (Set.mem_univ v)]
        · simp_rw [ite_eq_right hall, Finset.sum_const_zero]
    _ = ∑ x : {y : FCM.JointOutcome // ∀ v : Vo, y v.1 = x_obs v}, (FCM.funcWeight x.1 : ℂ) := by
        rw [← Finset.sum_filter]
        exact Finset.sum_subtype (Finset.univ.filter fun y : FCM.JointOutcome ↦
          ∀ v : Vo, y v.1 = x_obs v)
          (fun _ ↦ Finset.mem_filter.trans (and_iff_right (mem_univ _)))
          (fun y ↦ (FCM.funcWeight y : ℂ))

/-- **Latent-vertex marginalization**: on acyclic `G`,
`toLatentCausalModel Vo` marginalizes `FCM.acyclicFuncProb hG`. -/
theorem acyclicProb_toLatentCausalModel_eq_sum [DecidableEq V] (Vo : Set V)
    [DecidablePred (· ∈ Vo)] (hG : G.IsAcyclic)
    (x_obs : (FCM.toLatentCausalModel Vo).JointOutcome) :
    (FCM.toLatentCausalModel Vo).acyclicProb hG x_obs =
      ∑ x : {y : FCM.JointOutcome // ∀ v : Vo, y v.1 = x_obs v}, FCM.acyclicFuncProb hG x.1 := by
  rw [← (FCM.toLatentCausalModel Vo).cycleWeight_eq_acyclicProb hG x_obs,
    FCM.cycleWeight_toLatentCausalModel_eq_sum Vo x_obs]; rfl

end FiniteGraph
end FunctionalCausalModel
end Embedding

/-! ### 3. Lemma 32, classical teleportation functional models, and Lemma 31 -/
section CyclicEquivalence
namespace FunctionalCausalModel
variable {V : Type*} {G : Digraph V} (FCM : FunctionalCausalModel G)

section Lemma32
variable [Fintype V]

theorem decohereChannel_comp_obsCPMap (v : (CausalGraph.allClassicalObserved G).observed)
    (x : (FCM.toCausalModel).ObsOutcome v) (E_out : Set G.arcSet) :
    (decohereChannel (outEdges G v.1) E_out).toCP.comp ((FCM.toCausalModel).obsCPMap v x) =
      (FCM.toCausalModel).obsCPMap v x := by
  ext ρ b b'
  rw [CompletelyPositiveMap.comp_apply, CausalModel.obsCPMap_apply, QuantumChannel.toCP_apply,
    map_smul, decohereChannel_stdBasis_diag]

theorem obsCPMap_comp_decohereChannel (v : (CausalGraph.allClassicalObserved G).observed)
    (x : (FCM.toCausalModel).ObsOutcome v) (E_in : Set G.arcSet) :
    ((FCM.toCausalModel).obsCPMap v x).comp (decohereChannel (inEdges G v.1) E_in).toCP =
      (FCM.toCausalModel).obsCPMap v x := by
  ext ρ b b'
  rw [CompletelyPositiveMap.comp_apply, QuantumChannel.toCP_apply, CausalModel.obsCPMap_apply,
    CausalModel.obsCPMap_apply, trace_mul_decohereChannel]
  have hdec : decohereChannel (inEdges G v.1) E_in ((FCM.toCausalModel).obsPOVM v x) =
      (FCM.toCausalModel).obsPOVM v x := by
    change decohereChannel (inEdges G v.1) E_in (FCM.vertexPOVM v.1 x) = FCM.vertexPOVM v.1 x
    rw [vertexPOVM_apply, map_sum]
    exact sum_congr rfl fun c _ ↦ by rw [map_smul, decohereChannel_stdBasis_diag]
  rw [hdec]

/-- **Lemma 32**. -/
theorem decohereChannel_comp_obsCPMap_comp_decohereChannel
    (v : (CausalGraph.allClassicalObserved G).observed) (x : (FCM.toCausalModel).ObsOutcome v)
    (E_in E_out : Set G.arcSet) :
    (decohereChannel (outEdges G v.1) E_out).toCP.comp
        (((FCM.toCausalModel).obsCPMap v x).comp (decohereChannel (inEdges G v.1) E_in).toCP) =
      (FCM.toCausalModel).obsCPMap v x := by
  rw [FCM.obsCPMap_comp_decohereChannel v x E_in, FCM.decohereChannel_comp_obsCPMap v x E_out]

end Lemma32

/-! #### Step 1: Classical split-vertex teleportation functional model -/
section Step1ClassicalTele

lemma ulift_const_isProbDist {α : Type*} [Fintype α] [Nonempty α] :
    IsProbDist (fun _ : ULift α ↦ (1 / (Fintype.card α : ℝ))) :=
  (isProbDist_iff.mpr ⟨fun _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _), by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]⟩).comp_equiv Equiv.ulift

private def classicalTeleInOrigTo (G : Digraph V) (V_split : Set V) (w : V) :
    inEdges (classicalTeleDigraph G V_split) (.orig w) → {u : V // G.Adj u w}
  | ⟨⟨(.orig u, .orig _), h⟩, hw⟩ => ⟨u, (ClassicalTeleVertex.orig.inj hw) ▸ h.1⟩
  | ⟨⟨(.pre v, .orig _), h⟩, hw⟩ => ⟨v.1, (ClassicalTeleVertex.orig.inj hw) ▸ h⟩
  | ⟨⟨(_, .pre _), _⟩, hw⟩ | ⟨⟨(_, .post _), _⟩, hw⟩ => nomatch hw
  | ⟨⟨(.post _, _), h⟩, _⟩ => False.elim h

private noncomputable def classicalTeleInOrigInv (G : Digraph V) (V_split : Set V) (w : V)
    (u : {u : V // G.Adj u w}) : inEdges (classicalTeleDigraph G V_split) (.orig w) :=
  @dite _ (u.1 ∈ V_split) (Classical.propDecidable _)
    (fun hu ↦ ⟨⟨(.pre ⟨u.1, hu⟩, .orig w), u.2⟩, rfl⟩)
    (fun hu ↦ ⟨⟨(.orig u.1, .orig w), ⟨u.2, hu⟩⟩, rfl⟩)

private noncomputable def classicalTeleInOrigEquiv (G : Digraph V) (V_split : Set V) (w : V) :
    inEdges (classicalTeleDigraph G V_split) (.orig w) ≃ inEdges G w :=
  Equiv.trans
    { toFun := classicalTeleInOrigTo G V_split w
      invFun := classicalTeleInOrigInv G V_split w
      left_inv := fun
        | ⟨⟨(.orig u, .orig w'), h⟩, hw⟩ => by
          cases ClassicalTeleVertex.orig.inj hw
          dsimp only [classicalTeleInOrigTo, classicalTeleInOrigInv]; rw [dite_eq_right h.2]
        | ⟨⟨(.pre ⟨u, hu⟩, .orig w'), h⟩, hw⟩ => by
          cases ClassicalTeleVertex.orig.inj hw
          dsimp only [classicalTeleInOrigTo, classicalTeleInOrigInv]; rw [dite_eq_left hu]
        | ⟨⟨(_, .pre _), _⟩, hw⟩ | ⟨⟨(_, .post _), _⟩, hw⟩ => nomatch hw
        | ⟨⟨(.post _, _), h⟩, _⟩ => False.elim h
      right_inv := fun u ↦ by
        dsimp only [classicalTeleInOrigInv]; by_cases hu : u.1 ∈ V_split
        · rw [dite_eq_left hu]; rfl
        · rw [dite_eq_right hu]; rfl }
    (inEdgesParentEquiv G w).symm

/-- Incoming arc from `.orig v.1` to `.post v` in `classicalTeleDigraph`. -/
def classicalArcOrigPost (G : Digraph V) (V_split : Set V) (v : V_split) :
    inEdges (classicalTeleDigraph G V_split) (.post v) := ⟨⟨(.orig v.1, .post v), rfl⟩, rfl⟩

/-- Incoming arc from `.pre v` to `.post v` in `classicalTeleDigraph`. -/
def classicalArcPrePost (G : Digraph V) (V_split : Set V) (v : V_split) :
    inEdges (classicalTeleDigraph G V_split) (.post v) := ⟨⟨(.pre v, .post v), rfl⟩, rfl⟩

/-- Outcome alphabet for vertices of `classicalTeleDigraph G V_split`. -/
abbrev cTeleOutcome.{uV, uO, uE} {V : Type uV} {G : Digraph V}
    (FCM : FunctionalCausalModel.{uV, uO, uE} G) (V_split : Set V) :
    ClassicalTeleVertex V_split → Type uO
  | .orig w => FCM.Outcome w
  | .pre v => FCM.Outcome v.1
  | .post _ => ULift.{uO} Bool

/-- Exogenous error alphabet for vertices of `classicalTeleDigraph G V_split`. -/
abbrev cTeleError.{uV, uO, uE} {V : Type uV} {G : Digraph V}
    (FCM : FunctionalCausalModel.{uV, uO, uE} G) (V_split : Set V) :
    ClassicalTeleVertex V_split → Type (max uO uE)
  | .orig w => ULift.{max uO uE, uE} (FCM.Error w)
  | .pre v => ULift.{max uO uE, uO} (FCM.Outcome v.1)
  | .post _ => ULift.{max uO uE, 0} PUnit

/-- Reads original incoming edge values for `.orig w` in `classicalTeleDigraph`. -/
noncomputable def readClassicalOrigIn (V_split : Set V) (w : V)
    (inp : ∀ a : inEdges (classicalTeleDigraph G V_split) (.orig w),
      FCM.cTeleOutcome V_split a.1.1.1)
    (e : inEdges G w) : FCM.Outcome e.1.1.1 :=
  @dite _ (e.1.1.1 ∈ V_split) (Classical.propDecidable _)
    (fun hu ↦ inp ⟨⟨(.pre ⟨e.1.1.1, hu⟩, .orig e.1.1.2), e.1.2⟩,
      congrArg ClassicalTeleVertex.orig (mem_inEdges_iff.mp e.2)⟩)
    (fun hu ↦ inp ⟨⟨(.orig e.1.1.1, .orig e.1.1.2), ⟨e.1.2, hu⟩⟩,
      congrArg ClassicalTeleVertex.orig (mem_inEdges_iff.mp e.2)⟩)

/-- **Step 1 (`gencyclic.tex:2987-2989`)**: classical split-vertex teleportation `fCM`. -/
noncomputable abbrev toClassicalTeleportationFCM (V_split : Set V) :
    FunctionalCausalModel (classicalTeleDigraph G V_split) where
  Outcome := FCM.cTeleOutcome V_split
  outcomeFintype
    | .orig w => inferInstanceAs (Fintype (FCM.Outcome w))
    | .pre v => inferInstanceAs (Fintype (FCM.Outcome v.1))
    | .post _ => Fintype.ofEquiv Bool Equiv.ulift.symm
  outcomeDecidableEq
    | .orig w => inferInstanceAs (DecidableEq (FCM.Outcome w))
    | .pre v => inferInstanceAs (DecidableEq (FCM.Outcome v.1))
    | .post _ => Equiv.ulift.decidableEq
  outcomeNonempty
    | .orig w => inferInstanceAs (Nonempty (FCM.Outcome w))
    | .pre v => inferInstanceAs (Nonempty (FCM.Outcome v.1))
    | .post _ => ⟨.up true⟩
  Error := FCM.cTeleError V_split
  errorFintype
    | .orig w => Fintype.ofEquiv (FCM.Error w) Equiv.ulift.symm
    | .pre v => Fintype.ofEquiv (FCM.Outcome v.1) Equiv.ulift.symm
    | .post _ => Fintype.ofEquiv PUnit Equiv.ulift.symm
  errorDecidableEq
    | .orig _ | .pre _ | .post _ => Equiv.ulift.decidableEq
  errorProb
    | .orig w, u => FCM.errorProb w u.down
    | .pre v, _ => 1 / (Fintype.card (FCM.Outcome v.1) : ℝ)
    | .post _, _ => 1
  errorProb_isProbDist
    | .orig w => (FCM.errorProb_isProbDist w).comp_equiv Equiv.ulift
    | .pre _ => ulift_const_isProbDist
    | .post _ => ProbabilityTheory.isProbDist_const_one.comp_equiv Equiv.ulift
  mech
    | .orig w, inp, u => FCM.mech w (FCM.readClassicalOrigIn V_split w inp) u.down
    | .pre _, _, u => u.down
    | .post v, inp, _ => by
      classical
      exact .up (decide (inp (classicalArcOrigPost G V_split v) =
        inp (classicalArcPrePost G V_split v)))

/-- Joint outcome configuration on the classical split-vertex teleportation graph. -/
def classicalTeleJointOutcome (V_split : Set V) (x : FCM.JointOutcome)
    (r : ∀ v : V_split, FCM.Outcome v.1) (p : V_split → Bool) :
    (FCM.toClassicalTeleportationFCM V_split).JointOutcome
  | ClassicalTeleVertex.orig w => x w
  | ClassicalTeleVertex.pre v => r v
  | ClassicalTeleVertex.post v => .up (p v)

/-- Equivalence decomposing joint outcomes on `classicalTeleDigraph` into components. -/
def classicalTeleJointOutcomeEquiv (V_split : Set V) :
    (FCM.toClassicalTeleportationFCM V_split).JointOutcome ≃
      FCM.JointOutcome × (∀ v : V_split, FCM.Outcome v.1) × (V_split → Bool) where
  toFun y := (fun w ↦ y (.orig w), fun v ↦ y (.pre v), fun v ↦ (y (.post v)).down)
  invFun q := FCM.classicalTeleJointOutcome V_split q.1 q.2.1 q.2.2
  left_inv y := by funext z; cases z <;> rfl
  right_inv _ := rfl

private lemma classicalTele_post_ker {V_split : Set V} (x : FCM.JointOutcome)
    (r : ∀ v : V_split, FCM.Outcome v.1) (v : V_split) :
    (FCM.toClassicalTeleportationFCM V_split).vertexKernel (.post v)
        (fun e ↦ FCM.classicalTeleJointOutcome V_split x r (fun _ ↦ true) e.1.1.1)
        (FCM.classicalTeleJointOutcome V_split x r (fun _ ↦ true) (.post v)) =
      if r v = x v.1 then 1 else 0 := by
  classical
  rw [vertexKernel_def,
    Fintype.sum_eq_single (.up PUnit.unit) fun u h ↦ False.elim (h (Subsingleton.elim _ _))]
  dsimp only [toClassicalTeleportationFCM, classicalTeleJointOutcome,
    classicalArcOrigPost, classicalArcPrePost]
  by_cases h : r v = x v.1
  · simp [h]
  · simp [h, Ne.symm h]

private lemma classicalTele_pre_ker {V_split : Set V} (x : FCM.JointOutcome)
    (r : ∀ v : V_split, FCM.Outcome v.1) (v : V_split) :
    (FCM.toClassicalTeleportationFCM V_split).vertexKernel (.pre v)
        (fun e ↦ FCM.classicalTeleJointOutcome V_split x r (fun _ ↦ true) e.1.1.1)
        (FCM.classicalTeleJointOutcome V_split x r (fun _ ↦ true) (.pre v)) =
      1 / (Fintype.card (FCM.Outcome v.1) : ℝ) := by
  rw [vertexKernel_def]
  exact (Fintype.sum_eq_single (.up (r v)) fun u hu ↦
    ite_eq_right fun h ↦ hu (congrArg ULift.up h.symm)).trans (ite_eq_left rfl)

private lemma classicalTele_orig_ker {V_split : Set V} (x : FCM.JointOutcome) (w : V) :
    (FCM.toClassicalTeleportationFCM V_split).vertexKernel (.orig w)
        (fun e ↦ FCM.classicalTeleJointOutcome V_split x (fun v ↦ x v.1) (fun _ ↦ true) e.1.1.1)
        (FCM.classicalTeleJointOutcome V_split x (fun v ↦ x v.1) (fun _ ↦ true) (.orig w)) =
      FCM.vertexKernel w (fun e ↦ x e.1.1.1) (x w) := by
  have hin : FCM.readClassicalOrigIn V_split w (fun a ↦
      FCM.classicalTeleJointOutcome V_split x (fun v ↦ x v.1) (fun _ ↦ true) a.1.1.1) =
      fun (e : inEdges G w) ↦ x e.1.1.1 := by
    funext e; dsimp only [readClassicalOrigIn]; split_ifs <;> rfl
  rw [vertexKernel_def, vertexKernel_def]
  change (∑ u : ULift (FCM.Error w),
    if x w = FCM.mech w (FCM.readClassicalOrigIn V_split w _) u.down
    then FCM.errorProb w u.down else 0) = _
  rw [hin]; exact Fintype.sum_equiv Equiv.ulift _ _ fun _ ↦ rfl

section FiniteClassicalTele
variable [Fintype V]

/-- Joint probability of outcome `x` and successful classical teleportation post-selection. -/
noncomputable def classicalJointSuccessProb {V_split : Set V}
    (hsplit : IsValidSplitVertSet G V_split) (x : FCM.JointOutcome) : ℝ :=
  have _ : Finite V_split := Set.toFinite V_split
  let _ : Fintype V_split := Fintype.ofFinite V_split
  let _ : DecidableEq V_split := Classical.decEq V_split
  ∑ r : (∀ v : V_split, FCM.Outcome v.1),
    (FCM.toClassicalTeleportationFCM V_split).acyclicFuncProb
      (classicalTeleDigraph_isAcyclic hsplit)
      (FCM.classicalTeleJointOutcome V_split x r fun _ ↦ true)

theorem classicalJointSuccessProb_eq {V_split : Set V} [Fintype V_split]
    (hsplit : IsValidSplitVertSet G V_split) (x : FCM.JointOutcome) :
    FCM.classicalJointSuccessProb hsplit x =
      (∏ v : V_split, (1 / (Fintype.card (FCM.Outcome v.1) : ℝ))) * FCM.funcWeight x := by
  classical
  have hdef : FCM.classicalJointSuccessProb hsplit x =
      ∑ r : (∀ v : V_split, FCM.Outcome v.1),
        (FCM.toClassicalTeleportationFCM V_split).acyclicFuncProb
          (classicalTeleDigraph_isAcyclic hsplit)
          (FCM.classicalTeleJointOutcome V_split x r fun _ ↦ true) := by
    dsimp only [classicalJointSuccessProb]; convert rfl
  rw [hdef]
  let eV : ClassicalTeleVertex V_split ≃ (V_split ⊕ V_split) ⊕ V :=
    { toFun := fun | .post v => .inl (.inl v) | .pre v => .inl (.inr v) | .orig w => .inr w
      invFun := fun | .inl (.inl v) => .post v | .inl (.inr v) => .pre v | .inr w => .orig w
      left_inv := fun z ↦ by cases z <;> rfl
      right_inv := fun s ↦ by rcases s with (v | v) | w <;> rfl }
  let ker (r : ∀ v : V_split, FCM.Outcome v.1) (z : ClassicalTeleVertex V_split) : ℝ :=
    (FCM.toClassicalTeleportationFCM V_split).vertexKernel z
      (fun e ↦ FCM.classicalTeleJointOutcome V_split x r (fun _ ↦ true) e.1.1.1)
      (FCM.classicalTeleJointOutcome V_split x r (fun _ ↦ true) z)
  have hsum : (∑ r, (FCM.toClassicalTeleportationFCM V_split).acyclicFuncProb
      (classicalTeleDigraph_isAcyclic hsplit)
      (FCM.classicalTeleJointOutcome V_split x r fun _ ↦ true)) = ∑ r, ∏ z, ker r z :=
    sum_congr rfl fun r _ ↦ by rw [acyclicFuncProb_def, funcWeight_eq_prod_vertexKernel]
  rw [hsum]; refine sum_tele_prod_eq eV ker (fun v : V_split ↦ x v.1)
    (fun v : V_split ↦ 1 / (Fintype.card (FCM.Outcome v.1) : ℝ)) (FCM.funcWeight x)
    (fun r v ↦ FCM.classicalTele_post_ker x r v) (fun r v ↦ FCM.classicalTele_pre_ker x r v) ?_
  rw [FCM.funcWeight_eq_prod_vertexKernel]
  exact prod_congr rfl fun w _ ↦ FCM.classicalTele_orig_ker x w

theorem classicalJointSuccessProb_nonneg {V_split : Set V}
    (hsplit : IsValidSplitVertSet G V_split) (x : FCM.JointOutcome) :
    0 ≤ FCM.classicalJointSuccessProb hsplit x := by
  have _ : Finite V_split := Set.toFinite V_split; let _ : Fintype V_split := Fintype.ofFinite _
  rw [FCM.classicalJointSuccessProb_eq hsplit x]
  exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _))
    (FCM.funcWeight_nonneg x)

/-- Total teleportation post-selection success probability in the classical split-vertex model. -/
noncomputable def classicalSuccessProb {V_split : Set V}
    (hsplit : IsValidSplitVertSet G V_split) : ℝ :=
  let _ : DecidableEq V := Classical.decEq V
  ∑ x : FCM.JointOutcome, FCM.classicalJointSuccessProb hsplit x

theorem classicalSuccessProb_def [DecidableEq V] {V_split : Set V}
    (hsplit : IsValidSplitVertSet G V_split) :
    FCM.classicalSuccessProb hsplit =
      ∑ x : FCM.JointOutcome, FCM.classicalJointSuccessProb hsplit x := by
  dsimp only [classicalSuccessProb]; convert rfl

theorem classicalSuccessProb_eq [DecidableEq V] {V_split : Set V} [Fintype V_split]
    (hsplit : IsValidSplitVertSet G V_split) :
    FCM.classicalSuccessProb hsplit =
      (∏ v : V_split, (1 / (Fintype.card (FCM.Outcome v.1) : ℝ))) *
        ∑ x : FCM.JointOutcome, FCM.funcWeight x := by
  rw [FCM.classicalSuccessProb_def, mul_sum]
  exact sum_congr rfl fun x _ ↦ FCM.classicalJointSuccessProb_eq hsplit x

theorem classicalSuccessProb_nonneg {V_split : Set V}
    (hsplit : IsValidSplitVertSet G V_split) : 0 ≤ FCM.classicalSuccessProb hsplit := by
  classical
  rw [FCM.classicalSuccessProb_def]
  exact Finset.sum_nonneg fun x _ ↦ FCM.classicalJointSuccessProb_nonneg hsplit x

theorem classicalSuccessProb_pos_iff_sum_funcWeight_pos [DecidableEq V] {V_split : Set V}
    (hsplit : IsValidSplitVertSet G V_split) :
    0 < FCM.classicalSuccessProb hsplit ↔ 0 < ∑ x : FCM.JointOutcome, FCM.funcWeight x := by
  have _ : Finite V_split := Set.toFinite V_split; let _ : Fintype V_split := Fintype.ofFinite _
  rw [FCM.classicalSuccessProb_eq hsplit, mul_pos_iff_of_pos_left
    (prod_pos fun v _ ↦ one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))]

/-- Consistency condition for a cyclic functional causal model: strictly positive success
probability (`gencyclic.tex:2812`). -/
def IsConsistent : Prop :=
  ∃ (V_split : Set V) (hsplit : IsValidSplitVertSet G V_split),
    0 < FCM.classicalSuccessProb hsplit

theorem isConsistent_iff_sum_funcWeight_pos [DecidableEq V] :
    FCM.IsConsistent ↔ 0 < ∑ x : FCM.JointOutcome, FCM.funcWeight x :=
  ⟨fun ⟨_, hsplit, hpos⟩ ↦ (FCM.classicalSuccessProb_pos_iff_sum_funcWeight_pos hsplit).mp hpos,
    fun hpos ↦ ⟨Set.univ, isValidSplitVertSet_univ G,
      (FCM.classicalSuccessProb_pos_iff_sum_funcWeight_pos (isValidSplitVertSet_univ G)).mpr hpos⟩⟩

theorem isConsistent_iff_classicalSuccessProb_pos {V_split : Set V}
    (hsplit : IsValidSplitVertSet G V_split) :
    FCM.IsConsistent ↔ 0 < FCM.classicalSuccessProb hsplit := by
  classical
  exact FCM.isConsistent_iff_sum_funcWeight_pos.trans
    (FCM.classicalSuccessProb_pos_iff_sum_funcWeight_pos hsplit).symm

/-- **Step 1 (`gencyclic.tex:2814, 2992`)**: cyclic functional probability distribution $P(x)_G$. -/
noncomputable def cyclicFuncProb {V_split : Set V} (hsplit : IsValidSplitVertSet G V_split)
    (x : FCM.JointOutcome) : ℝ :=
  FCM.classicalJointSuccessProb hsplit x / FCM.classicalSuccessProb hsplit

lemma cyclicFuncProb_def {V_split : Set V} (hsplit : IsValidSplitVertSet G V_split)
    (x : FCM.JointOutcome) :
    FCM.cyclicFuncProb hsplit x =
      FCM.classicalJointSuccessProb hsplit x / FCM.classicalSuccessProb hsplit := rfl

theorem cyclicFuncProb_nonneg {V_split : Set V} (hsplit : IsValidSplitVertSet G V_split)
    (x : FCM.JointOutcome) : 0 ≤ FCM.cyclicFuncProb hsplit x :=
  div_nonneg (FCM.classicalJointSuccessProb_nonneg hsplit x)
    (FCM.classicalSuccessProb_nonneg hsplit)

theorem cyclicFuncProb_eq_funcWeight_div_sum [DecidableEq V] {V_split : Set V}
    (hsplit : IsValidSplitVertSet G V_split) (x : FCM.JointOutcome) :
    FCM.cyclicFuncProb hsplit x =
      FCM.funcWeight x / ∑ x' : FCM.JointOutcome, FCM.funcWeight x' := by
  have _ : Finite V_split := Set.toFinite V_split; let _ : Fintype V_split := Fintype.ofFinite _
  rw [cyclicFuncProb_def, FCM.classicalJointSuccessProb_eq hsplit x,
    FCM.classicalSuccessProb_eq hsplit, mul_div_mul_left _ _
      (prod_pos fun _ _ ↦ one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne']

theorem cyclicFuncProb_eq_cyclicFuncProb {V₁ V₂ : Set V}
    (h₁ : IsValidSplitVertSet G V₁) (h₂ : IsValidSplitVertSet G V₂) (x : FCM.JointOutcome) :
    FCM.cyclicFuncProb h₁ x = FCM.cyclicFuncProb h₂ x := by
  classical
  exact (FCM.cyclicFuncProb_eq_funcWeight_div_sum h₁ x).trans
    (FCM.cyclicFuncProb_eq_funcWeight_div_sum h₂ x).symm

theorem isProbDist_cyclicFuncProb [DecidableEq V] (hcons : FCM.IsConsistent) {V_split : Set V}
    (hsplit : IsValidSplitVertSet G V_split) : IsProbDist (FCM.cyclicFuncProb hsplit) := by
  rw [isProbDist_iff]; refine ⟨FCM.cyclicFuncProb_nonneg hsplit, ?_⟩
  simp_rw [FCM.cyclicFuncProb_eq_funcWeight_div_sum hsplit, ← Finset.sum_div]
  exact div_self (FCM.isConsistent_iff_sum_funcWeight_pos.mp hcons).ne'

theorem cyclicFuncProb_eq_acyclicFuncProb (hG : G.IsAcyclic) {V_split : Set V}
    (hsplit : IsValidSplitVertSet G V_split) (x : FCM.JointOutcome) :
    FCM.cyclicFuncProb hsplit x = FCM.acyclicFuncProb hG x := by
  classical
  have hsum : (∑ x' : FCM.JointOutcome, FCM.funcWeight x') = 1 := FCM.sum_acyclicFuncProb_eq_one hG
  rw [FCM.cyclicFuncProb_eq_funcWeight_div_sum hsplit x, hsum, div_one, acyclicFuncProb_def]

end FiniteClassicalTele
end Step1ClassicalTele

/-! #### Steps 2, 3, 6 & Lemma 31: Edge-split classical model and cyclic equivalence -/
section Steps2To6AndLemma31

/-- Incoming arc from `.orig e.1.1.1` to `.post e` in `teleDigraph`. -/
def edgeArcOrigPost (G : Digraph V) (E_split : Set G.arcSet) (e : E_split) :
    inEdges (teleDigraph G E_split) (.post e) := ⟨arcOP E_split e, rfl⟩

/-- Incoming arc from `.pre e` to `.post e` in `teleDigraph`. -/
def edgeArcPrePost (G : Digraph V) (E_split : Set G.arcSet) (e : E_split) :
    inEdges (teleDigraph G E_split) (.post e) := ⟨arcPP E_split e, rfl⟩

/-- Outcome alphabet for vertices of `teleDigraph G E_split`. -/
abbrev eTeleOutcome.{uV, uO, uE} {V : Type uV} {G : Digraph V}
    (FCM : FunctionalCausalModel.{uV, uO, uE} G) (E_split : Set G.arcSet) :
    TeleVertex E_split → Type uO
  | .orig w => FCM.Outcome w
  | .pre e => FCM.Outcome e.1.1.1
  | .post _ => ULift.{uO} Bool

/-- Exogenous error alphabet for vertices of `teleDigraph G E_split`. -/
abbrev eTeleError.{uV, uO, uE} {V : Type uV} {G : Digraph V}
    (FCM : FunctionalCausalModel.{uV, uO, uE} G) (E_split : Set G.arcSet) :
    TeleVertex E_split → Type (max uO uE)
  | .orig w => ULift.{max uO uE, uE} (FCM.Error w)
  | .pre e => ULift.{max uO uE, uO} (FCM.Outcome e.1.1.1)
  | .post _ => ULift.{max uO uE, 0} PUnit

/-- Reads original incoming edge values for `.orig w` in `teleDigraph`. -/
noncomputable def readEdgeOrigIn (E_split : Set G.arcSet) (w : V)
    (inp : ∀ a : inEdges (teleDigraph G E_split) (.orig w), FCM.eTeleOutcome E_split a.1.1.1)
    (e : inEdges G w) : FCM.Outcome e.1.1.1 :=
  @dite _ (e.1 ∈ E_split) (Classical.propDecidable _)
    (fun hs ↦ inp ⟨arcPO E_split ⟨e.1, hs⟩,
      mem_inEdges_iff.mpr (congrArg TeleVertex.orig (mem_inEdges_iff.mp e.2))⟩)
    (fun hs ↦ inp ⟨arcRet E_split e.1 hs,
      mem_inEdges_iff.mpr (congrArg TeleVertex.orig (mem_inEdges_iff.mp e.2))⟩)

/-- **Step 2 (`gencyclic.tex:2995-3042`)**: intermediate edge-split `fCM` on `teleDigraph`. -/
noncomputable abbrev toEdgeTeleportationFCM (E_split : Set G.arcSet) :
    FunctionalCausalModel (teleDigraph G E_split) where
  Outcome := FCM.eTeleOutcome E_split
  outcomeFintype
    | .orig w => inferInstanceAs (Fintype (FCM.Outcome w))
    | .pre e => inferInstanceAs (Fintype (FCM.Outcome e.1.1.1))
    | .post _ => Fintype.ofEquiv Bool Equiv.ulift.symm
  outcomeDecidableEq
    | .orig w => inferInstanceAs (DecidableEq (FCM.Outcome w))
    | .pre e => inferInstanceAs (DecidableEq (FCM.Outcome e.1.1.1))
    | .post _ => Equiv.ulift.decidableEq
  outcomeNonempty
    | .orig w => inferInstanceAs (Nonempty (FCM.Outcome w))
    | .pre e => inferInstanceAs (Nonempty (FCM.Outcome e.1.1.1))
    | .post _ => ⟨.up true⟩
  Error := FCM.eTeleError E_split
  errorFintype
    | .orig w => Fintype.ofEquiv (FCM.Error w) Equiv.ulift.symm
    | .pre e => Fintype.ofEquiv (FCM.Outcome e.1.1.1) Equiv.ulift.symm
    | .post _ => Fintype.ofEquiv PUnit Equiv.ulift.symm
  errorDecidableEq
    | .orig _ | .pre _ | .post _ => Equiv.ulift.decidableEq
  errorProb
    | .orig w, u => FCM.errorProb w u.down
    | .pre e, _ => 1 / (Fintype.card (FCM.Outcome e.1.1.1) : ℝ)
    | .post _, _ => 1
  errorProb_isProbDist
    | .orig w => (FCM.errorProb_isProbDist w).comp_equiv Equiv.ulift
    | .pre _ => ulift_const_isProbDist
    | .post _ => ProbabilityTheory.isProbDist_const_one.comp_equiv Equiv.ulift
  mech
    | .orig w, inp, u => FCM.mech w (FCM.readEdgeOrigIn E_split w inp) u.down
    | .pre _, _, u => u.down
    | .post e, inp, _ => by
      classical
      exact .up (decide (inp (edgeArcOrigPost G E_split e) = inp (edgeArcPrePost G E_split e)))

/-- Joint outcome configuration on the edge-split teleportation graph. -/
def edgeTeleJointOutcome (E_split : Set G.arcSet) (x : FCM.JointOutcome)
    (r : ∀ e : E_split, FCM.Outcome e.1.1.1) (p : E_split → Bool) :
    (FCM.toEdgeTeleportationFCM E_split).JointOutcome
  | TeleVertex.orig w => x w
  | TeleVertex.pre e => r e
  | TeleVertex.post e => .up (p e)

private lemma edgeTele_post_ker {E_split : Set G.arcSet} (x : FCM.JointOutcome)
    (r : ∀ e : E_split, FCM.Outcome e.1.1.1) (e : E_split) :
    (FCM.toEdgeTeleportationFCM E_split).vertexKernel (.post e)
        (fun a ↦ FCM.edgeTeleJointOutcome E_split x r (fun _ ↦ true) a.1.1.1)
        (FCM.edgeTeleJointOutcome E_split x r (fun _ ↦ true) (.post e)) =
      if r e = x e.1.1.1 then 1 else 0 := by
  classical
  rw [vertexKernel_def,
    Fintype.sum_eq_single (.up PUnit.unit) fun u h ↦ False.elim (h (Subsingleton.elim _ _))]
  have hop : FCM.edgeTeleJointOutcome E_split x r (fun _ ↦ true)
      (edgeArcOrigPost G E_split e).1.1.1 = x e.1.1.1 := rfl
  have hpp : FCM.edgeTeleJointOutcome E_split x r (fun _ ↦ true)
      (edgeArcPrePost G E_split e).1.1.1 = r e := rfl
  have hm : (FCM.toEdgeTeleportationFCM E_split).mech (.post e)
      (fun a ↦ FCM.edgeTeleJointOutcome E_split x r (fun _ ↦ true) a.1.1.1) (.up PUnit.unit) =
      .up (@decide (x e.1.1.1 = r e) (Classical.propDecidable _)) := by
    dsimp only [toEdgeTeleportationFCM]; apply congrArg ULift.up
    by_cases heq : x e.1.1.1 = r e
    · have heq' := hop.trans (heq.trans hpp.symm)
      exact (@decide_eq_true _ (Classical.propDecidable _) heq').trans
        (@decide_eq_true _ (Classical.propDecidable _) heq).symm
    · have hne' : FCM.edgeTeleJointOutcome E_split x r (fun _ ↦ true)
          (edgeArcOrigPost G E_split e).1.1.1 ≠
          FCM.edgeTeleJointOutcome E_split x r (fun _ ↦ true)
            (edgeArcPrePost G E_split e).1.1.1 := fun h ↦ heq (hop.symm.trans (h.trans hpp))
      exact (@decide_eq_false _ (Classical.propDecidable _) hne').trans
        (@decide_eq_false _ (Classical.propDecidable _) heq).symm
  change (if (FCM.edgeTeleJointOutcome E_split x r (fun _ ↦ true) (.post e)) =
      (FCM.toEdgeTeleportationFCM E_split).mech (.post e)
        (fun a ↦ FCM.edgeTeleJointOutcome E_split x r (fun _ ↦ true) a.1.1.1) (.up PUnit.unit)
    then (FCM.toEdgeTeleportationFCM E_split).errorProb (.post e) (.up PUnit.unit)
    else 0) = _
  rw [hm]
  dsimp only [toEdgeTeleportationFCM, edgeTeleJointOutcome]
  by_cases h : r e = x e.1.1.1
  · simp [h]
  · simp [h, @decide_eq_false _ (Classical.propDecidable _) (Ne.symm h)]

private lemma edgeTele_pre_ker {E_split : Set G.arcSet} (x : FCM.JointOutcome)
    (r : ∀ e : E_split, FCM.Outcome e.1.1.1) (e : E_split) :
    (FCM.toEdgeTeleportationFCM E_split).vertexKernel (.pre e)
        (fun a ↦ FCM.edgeTeleJointOutcome E_split x r (fun _ ↦ true) a.1.1.1)
        (FCM.edgeTeleJointOutcome E_split x r (fun _ ↦ true) (.pre e)) =
      1 / (Fintype.card (FCM.Outcome e.1.1.1) : ℝ) := by
  rw [vertexKernel_def]
  exact (Fintype.sum_eq_single (.up (r e)) fun u hu ↦
    ite_eq_right fun h ↦ hu (congrArg ULift.up h.symm)).trans (ite_eq_left rfl)

private lemma edgeTele_orig_ker {E_split : Set G.arcSet} (x : FCM.JointOutcome) (w : V) :
    (FCM.toEdgeTeleportationFCM E_split).vertexKernel (.orig w)
        (fun a ↦ FCM.edgeTeleJointOutcome E_split x (fun e ↦ x e.1.1.1) (fun _ ↦ true) a.1.1.1)
        (FCM.edgeTeleJointOutcome E_split x (fun e ↦ x e.1.1.1) (fun _ ↦ true) (.orig w)) =
      FCM.vertexKernel w (fun e ↦ x e.1.1.1) (x w) := by
  have hin : FCM.readEdgeOrigIn E_split w (fun a ↦
      FCM.edgeTeleJointOutcome E_split x (fun e ↦ x e.1.1.1) (fun _ ↦ true) a.1.1.1) =
      fun (e : inEdges G w) ↦ x e.1.1.1 := by
    funext e; dsimp only [toEdgeTeleportationFCM, readEdgeOrigIn]
    by_cases hs : e.1 ∈ E_split
    · erw [@dite_eq_left _ (Classical.propDecidable _) hs]; rfl
    · erw [@dite_eq_right _ (Classical.propDecidable _) hs]; rfl
  rw [vertexKernel_def, vertexKernel_def]
  change (∑ u : ULift (FCM.Error w),
    if x w = FCM.mech w (FCM.readEdgeOrigIn E_split w _) u.down
    then FCM.errorProb w u.down else 0) = _
  rw [hin]; exact Fintype.sum_equiv Equiv.ulift _ _ fun _ ↦ rfl

section FiniteSteps
variable [Fintype V]

/-- Joint post-selection probability for the edge-split teleportation functional model. -/
noncomputable def edgeClassicalJointSuccessProb {E_split : Set G.arcSet}
    (hsplit : IsValidSplitSet G E_split) (x : FCM.JointOutcome) : ℝ :=
  have _ : Finite G.arcSet := Set.toFinite _
  have _ : Finite E_split := Set.toFinite _
  let _ : Fintype E_split := Fintype.ofFinite E_split
  let _ : DecidableEq E_split := Classical.decEq E_split
  ∑ r : (∀ e : E_split, FCM.Outcome e.1.1.1),
    (FCM.toEdgeTeleportationFCM E_split).acyclicFuncProb (teleDigraph_isAcyclic hsplit)
      (FCM.edgeTeleJointOutcome E_split x r fun _ ↦ true)

theorem edgeClassicalJointSuccessProb_eq {E_split : Set G.arcSet} [Fintype E_split]
    (hsplit : IsValidSplitSet G E_split) (x : FCM.JointOutcome) :
    FCM.edgeClassicalJointSuccessProb hsplit x =
      (∏ e : E_split, (1 / (Fintype.card (FCM.Outcome e.1.1.1) : ℝ))) * FCM.funcWeight x := by
  classical
  have hdef : FCM.edgeClassicalJointSuccessProb hsplit x =
      ∑ r : (∀ e : E_split, FCM.Outcome e.1.1.1),
        (FCM.toEdgeTeleportationFCM E_split).acyclicFuncProb (teleDigraph_isAcyclic hsplit)
          (FCM.edgeTeleJointOutcome E_split x r fun _ ↦ true) := by
    dsimp only [edgeClassicalJointSuccessProb]; convert rfl
  rw [hdef]
  let eV : TeleVertex E_split ≃ (E_split ⊕ E_split) ⊕ V :=
    { toFun := fun | .post e => .inl (.inl e) | .pre e => .inl (.inr e) | .orig w => .inr w
      invFun := fun | .inl (.inl e) => .post e | .inl (.inr e) => .pre e | .inr w => .orig w
      left_inv := fun z ↦ by cases z <;> rfl
      right_inv := fun s ↦ by rcases s with (e | e) | w <;> rfl }
  let ker (r : ∀ e : E_split, FCM.Outcome e.1.1.1) (z : TeleVertex E_split) : ℝ :=
    (FCM.toEdgeTeleportationFCM E_split).vertexKernel z
      (fun e ↦ FCM.edgeTeleJointOutcome E_split x r (fun _ ↦ true) e.1.1.1)
      (FCM.edgeTeleJointOutcome E_split x r (fun _ ↦ true) z)
  have hsum : (∑ r, (FCM.toEdgeTeleportationFCM E_split).acyclicFuncProb
      (teleDigraph_isAcyclic hsplit)
      (FCM.edgeTeleJointOutcome E_split x r fun _ ↦ true)) = ∑ r, ∏ z, ker r z :=
    sum_congr rfl fun r _ ↦ by rw [acyclicFuncProb_def, funcWeight_eq_prod_vertexKernel]
  rw [hsum]; refine sum_tele_prod_eq eV ker (fun e : E_split ↦ x e.1.1.1)
    (fun e : E_split ↦ 1 / (Fintype.card (FCM.Outcome e.1.1.1) : ℝ)) (FCM.funcWeight x)
    (fun r e ↦ FCM.edgeTele_post_ker x r e) (fun r e ↦ FCM.edgeTele_pre_ker x r e) ?_
  rw [FCM.funcWeight_eq_prod_vertexKernel]
  exact prod_congr rfl fun w _ ↦ FCM.edgeTele_orig_ker x w

/-- Edge-split classical post-selected probability distribution. -/
noncomputable def edgeClassicalCondProb {E_split : Set G.arcSet}
    (hsplit : IsValidSplitSet G E_split) (x : FCM.JointOutcome) : ℝ :=
  let _ : DecidableEq V := Classical.decEq V
  FCM.edgeClassicalJointSuccessProb hsplit x /
    ∑ x' : FCM.JointOutcome, FCM.edgeClassicalJointSuccessProb hsplit x'

lemma edgeClassicalCondProb_def [DecidableEq V] {E_split : Set G.arcSet}
    (hsplit : IsValidSplitSet G E_split) (x : FCM.JointOutcome) :
    FCM.edgeClassicalCondProb hsplit x =
      FCM.edgeClassicalJointSuccessProb hsplit x /
        ∑ x' : FCM.JointOutcome, FCM.edgeClassicalJointSuccessProb hsplit x' := by
  dsimp only [edgeClassicalCondProb]; convert rfl

/-- **Step 2 (`gencyclic.tex:2824, 3046`)**: edge-splitting preserves the conditional
post-selected distribution. -/
theorem edgeClassicalCondProb_eq_cyclicFuncProb {V_split : Set V}
    (hsplit : IsValidSplitVertSet G V_split) (x : FCM.JointOutcome) :
    FCM.edgeClassicalCondProb (isValidSplitVertSet_iff.mp hsplit) x =
      FCM.cyclicFuncProb hsplit x := by
  classical
  have _ : Finite G.arcSet := Set.toFinite _
  have _ : Finite (splitVertEdges G V_split) := Set.toFinite _
  let _ : Fintype (splitVertEdges G V_split) := Fintype.ofFinite _
  rw [FCM.edgeClassicalCondProb_def (isValidSplitVertSet_iff.mp hsplit) x,
    FCM.cyclicFuncProb_eq_funcWeight_div_sum hsplit x]
  simp_rw [FCM.edgeClassicalJointSuccessProb_eq (isValidSplitVertSet_iff.mp hsplit)]
  rw [← mul_sum, mul_div_mul_left _ _
    (prod_pos fun _ _ ↦ one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne']

/-- Joint outcome on the observed subgraph fixing `.orig` to `x` and `.post` to `true`. -/
def step3PostSuccessOutcome (E_split : Set G.arcSet) (x : FCM.JointOutcome) :
    ((FCM.toEdgeTeleportationFCM E_split).toLatentCausalModel
      (origSet E_split ∪ postSet E_split)).JointOutcome
  | ⟨TeleVertex.orig w, _⟩ => x w
  | ⟨TeleVertex.post _, _⟩ => .up true
  | ⟨TeleVertex.pre e, hmem⟩ => False.elim (hmem.elim (pre_notMem_origSet e) (pre_notMem_postSet e))

/-- **Step 3 (`gencyclic.tex:2833, 3073`)**: latent-marginalizing `preSet E_split` preserves
the joint success probability. -/
theorem acyclicProb_step3LatentModel_eq {E_split : Set G.arcSet}
    (hsplit : IsValidSplitSet G E_split) (x : FCM.JointOutcome) :
    ((FCM.toEdgeTeleportationFCM E_split).toLatentCausalModel
        (origSet E_split ∪ postSet E_split)).acyclicProb
      (teleDigraph_isAcyclic hsplit) (FCM.step3PostSuccessOutcome E_split x) =
      FCM.edgeClassicalJointSuccessProb hsplit x := by
  classical
  have _ : Finite G.arcSet := Set.toFinite _; have _ : Finite E_split := Set.toFinite _
  let _ : Fintype E_split := Fintype.ofFinite _
  let CM_e := FCM.toEdgeTeleportationFCM E_split
  let S_obs := origSet E_split ∪ postSet E_split
  let x_obs := FCM.step3PostSuccessOutcome E_split x
  rw [CM_e.acyclicProb_toLatentCausalModel_eq_sum S_obs (teleDigraph_isAcyclic hsplit)]
  let hsub : {y : CM_e.JointOutcome // ∀ v : ↑S_obs, y v.1 = x_obs v} ≃
      (∀ e : E_split, FCM.Outcome e.1.1.1) :=
    { toFun := fun y e ↦ y.1 (.pre e)
      invFun := fun r ↦ ⟨FCM.edgeTeleJointOutcome E_split x r fun _ ↦ true, fun
        | ⟨.orig _, _⟩ | ⟨.post _, _⟩ => rfl
        | ⟨.pre e, hm⟩ => False.elim (hm.elim (pre_notMem_origSet e) (pre_notMem_postSet e))⟩
      left_inv := fun ⟨y, hy⟩ ↦ Subtype.ext <| funext fun
        | .orig w => (hy ⟨.orig w, .inl ⟨w, rfl⟩⟩).symm
        | .pre _ => rfl
        | .post e => (hy ⟨.post e, .inr ⟨e, rfl⟩⟩).symm
      right_inv := fun _ ↦ rfl }
  have hdef : FCM.edgeClassicalJointSuccessProb hsplit x =
      ∑ r : (∀ e : E_split, FCM.Outcome e.1.1.1),
        CM_e.acyclicFuncProb (teleDigraph_isAcyclic hsplit)
          (FCM.edgeTeleJointOutcome E_split x r fun _ ↦ true) := by
    dsimp only [edgeClassicalJointSuccessProb]; convert rfl
  let _ : Fintype {y : CM_e.JointOutcome // ∀ v : ↑S_obs, y v.1 = x_obs v} :=
    Fintype.ofEquiv _ hsub.symm
  rw [hdef]
  convert Fintype.sum_equiv hsub
    (fun y ↦ CM_e.acyclicFuncProb (teleDigraph_isAcyclic hsplit) y.1)
    (fun r ↦ CM_e.acyclicFuncProb (teleDigraph_isAcyclic hsplit)
      (FCM.edgeTeleJointOutcome E_split x r fun _ ↦ true))
    fun y ↦ congrArg (CM_e.acyclicFuncProb (teleDigraph_isAcyclic hsplit))
      (congrArg Subtype.val (hsub.symm_apply_apply y).symm)

/-- **Step 6 Bell decoherence**: decohering the first
subsystem maps `(bellTeleportation X).state` to $|X|^{-1} \sum_x |x,x\rangle\langle x,x|$. -/
theorem bellTeleportation_state_diag_eq {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (p q : X × X) :
    (if p.1 = q.1 then (bellTeleportation X).state p q else 0) =
      ((1 / (Fintype.card X : ℂ)) • ∑ x : X, stdBasis (x, x) (x, x)) p q := by
  have hent : (bellTeleportation X).state p q =
      if p.1 = p.2 ∧ q.1 = q.2 then (1 / (Fintype.card X : ℂ)) else 0 := by
    rw [bellTeleportation_state]; change CStarMatrix.pureState (bellVec X) p q = _
    rw [CStarMatrix.pureState_apply, bellVec_apply, bellVec_apply]
    by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2
    · rw [ite_eq_left hp, ite_eq_left hq, ite_eq_left ⟨hp, hq⟩, ← Complex.ofReal_inv,
        Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_inv, Complex.ofReal_natCast,
        one_div]
    · simp [hp, hq]
    · simp [hp, hq]
    · simp [hp, hq]
  rw [hent, CStarMatrix.smul_apply, smul_eq_mul, sum_diag_stdBasis_eq]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.1 = p.2 <;> by_cases h3 : q.1 = q.2
  · rw [ite_eq_left h1, ite_eq_left ⟨h2, h3⟩,
      ite_eq_left ⟨Prod.ext h1 (h2.symm.trans (h1.trans h3)), h2⟩, mul_one]
  · rw [ite_eq_left h1, ite_eq_right fun h ↦ h3 h.2,
      ite_eq_right fun (h : p = q ∧ p.1 = p.2) ↦ h3 (h.1 ▸ h2), mul_zero]
  · rw [ite_eq_left h1, ite_eq_right fun h ↦ h2 h.1, ite_eq_right fun h ↦ h2 h.2, mul_zero]
  · rw [ite_eq_left h1, ite_eq_right fun h ↦ h2 h.1, ite_eq_right fun h ↦ h2 h.2, mul_zero]
  all_goals rw [ite_eq_right h1, ite_eq_right fun (h : p = q ∧ p.1 = p.2) ↦
    h1 (congrArg Prod.fst h.1), mul_zero]

/-- **Step 6**: against any input decohered on the first leg, the Bell
POVM element equals $|X|^{-1}$ times the classical equality POVM element `decide (p.1 = p.2)`. -/
theorem trace_bellPOVM_mul_diagFirst {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (ρ : CStarMatrix (X × X) (X × X) ℂ) (hρ : ∀ p q : X × X, p.1 ≠ q.1 → ρ p q = 0) :
    trace ((bellTeleportation X).povmElem * ρ) = (1 / (Fintype.card X : ℂ)) *
      trace (functionPOVM (fun p : X × X ↦ decide (p.1 = p.2)) true * ρ) := by
  have hst : (bellTeleportation X).povmElem = (bellTeleportation X).state := rfl
  simp only [CStarMatrix.trace_def, Matrix.trace, Matrix.diag_apply,
    CStarMatrix.ofMatrix_symm_apply, CStarMatrix.mul_apply, hst, functionPOVM_apply]
  rw [mul_sum]; refine sum_congr rfl fun p _ ↦ ?_
  rw [mul_sum]; refine sum_congr rfl fun q _ ↦ ?_
  by_cases h1 : p.1 = q.1
  · have hb := bellTeleportation_state_diag_eq p q
    rw [ite_eq_left h1, CStarMatrix.smul_apply, smul_eq_mul] at hb; rw [hb]
    have hf : (∑ y : X × X, (if true = decide (y.1 = y.2) then (1 : ℂ) else 0) •
        stdBasis y y : CStarMatrix (X × X) (X × X) ℂ) p q =
        (∑ x : X, (stdBasis (x, x) (x, x) : CStarMatrix (X × X) (X × X) ℂ)) p q := by
      rw [sum_smul_stdBasis_diag_apply, sum_diag_stdBasis_eq]
      by_cases hpq : p = q
      · subst hpq; by_cases hp12 : p.1 = p.2
        · rw [ite_eq_left rfl, ite_eq_left (decide_eq_true hp12).symm,
            ite_eq_left ⟨rfl, hp12⟩]
        · rw [ite_eq_left rfl, ite_eq_right fun h ↦ hp12 (of_decide_eq_true h.symm),
            ite_eq_right fun h ↦ hp12 h.2]
      · rw [ite_eq_right hpq, ite_eq_right fun h ↦ hpq h.1]
    rw [hf]; ring
  · rw [hρ q p (Ne.symm h1), mul_zero, mul_zero, mul_zero]

/-- **Step 6 (`gencyclic.tex:3199-3201`)**: conditional Bell-teleportation probability on
`FCM.toCausalModel` equals `FCM.edgeClassicalCondProb`. -/
theorem condTeleportProb_bell_eq_edgeClassicalCondProb [DecidableEq V] {E_split : Set G.arcSet}
    (hsplit : IsValidSplitSet G E_split) (x : FCM.JointOutcome) :
    condTeleportProb FCM.toCausalModel hsplit (TeleProtocolChoice.bell FCM.toCausalModel E_split)
        (fun v ↦ x v.1) =
      FCM.edgeClassicalCondProb hsplit x := by
  have _ : Finite G.arcSet := Set.toFinite _; have _ : Finite E_split := Set.toFinite _
  let _ : Fintype E_split := Fintype.ofFinite _
  rw [condTeleportProb_eq_cycleWeight_div_sum, FCM.cycleWeight_toCausalModel_eq_funcWeight x,
    FCM.sum_cycleWeight_toCausalModel_eq, FCM.edgeClassicalCondProb_def]
  simp_rw [FCM.edgeClassicalJointSuccessProb_eq hsplit]
  rw [← mul_sum, mul_div_mul_left _ _
    (prod_pos fun _ _ ↦ one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne']

/-- **Lemma 31 (consistency equivalence)**: `(FCM.toCausalModel).IsConsistent ↔ FCM.IsConsistent`.
-/
theorem isConsistent_toCausalModel_iff [DecidableEq V] :
    (FCM.toCausalModel).IsConsistent ↔ FCM.IsConsistent := by
  rw [CausalModel.isConsistent_iff, FCM.isConsistent_iff_sum_funcWeight_pos,
    sum_cycleWeight_toCausalModel_eq FCM]

/-- **Lemma 31**:
`FCM.cyclicFuncProb hsplit x = (FCM.toCausalModel).cyclicProb (fun v ↦ x v.1)`. -/
theorem cyclicFuncProb_eq_cyclicProb_toCausalModel [DecidableEq V] {V_split : Set V}
    (hsplit : IsValidSplitVertSet G V_split) (x : FCM.JointOutcome) :
    FCM.cyclicFuncProb hsplit x = (FCM.toCausalModel).cyclicProb (fun v ↦ x v.1) := by
  rw [FCM.cyclicFuncProb_eq_funcWeight_div_sum hsplit x, CausalModel.cyclicProb_def,
    FCM.cycleWeight_toCausalModel_eq_funcWeight x, FCM.sum_cycleWeight_toCausalModel_eq]

end FiniteSteps
end Steps2To6AndLemma31
end FunctionalCausalModel
end CyclicEquivalence
end Papers.arxiv_2502_04168
