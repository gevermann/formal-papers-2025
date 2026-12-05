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
public import Papers.arxiv_2502_04168.DSeparation
public import Papers.arxiv_2502_04168.AcyclicExamples
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
/-!
# Quantum $d$-Separation Completeness and Bipartite Bell Non-Signalling

Formalizes Completeness of Theorem 12 via classical Markov-kernel
causal models on arbitrary finite graphs, together with the bipartite Bell scenario $d$-separations
and quantum non-signalling equations (`gencyclic.tex:1152-1177`), under standard Lean axioms.
Source discrepancies: none.
-/
@[expose] public section
namespace Papers.arxiv_2502_04168
open scoped BigOperators ComplexOrder CStarAlgebra Kronecker MatrixOrder
open ProbabilityTheory QuantumInformation Relation
section Completeness
/-- Classical Markov-kernel causal model embedded into `CausalModel` on
`CausalGraph.allClassicalObserved G` across arbitrary universe levels. -/
noncomputable def classicalCausalModel.{uV, uE, uO, uC} {V : Type uV} [Fintype V]
    (G : Digraph V) (Ω : Type) [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (kernel : ∀ v : V, (inEdges G v → Ω) → Ω → ℝ) (hkernel : ∀ v inp, IsProbDist (kernel v inp)) :
    CausalModel.{uV, uE, uO, uC} (CausalGraph.allClassicalObserved G) where
  EdgeBasis _ := ULift.{uE} Ω
  edgeBasisDecidableEq _ := Equiv.ulift.decidableEq
  ObsOutcome _ := ULift.{uO} Ω
  obsOutcomeDecidableEq _ := Equiv.ulift.decidableEq
  ClassicalOutcome _ := ULift.{uC} Ω
  classicalBasisEquiv _ := Equiv.ulift.trans Equiv.ulift.symm
  obsOutBasisEquiv _ _ _ := Equiv.ulift.trans Equiv.ulift.symm
  unobsChannel v := False.elim v.2
  unobs_decohere v := False.elim v.2
  obsPOVM v := QuantumObservable.mk
    (fun x ↦ ∑ b : EdgeConfig (fun _ ↦ ULift.{uE} Ω) (inEdges G v.1),
      (kernel v.1 (fun e ↦ (b.coord e).down) x.down : ℂ) • CStarMatrix.stdBasis b b)
    (fun x ↦ Finset.sum_nonneg fun b _ ↦ by
      have hnn := (hkernel v.1 (fun e ↦ (b.coord e).down)).nonneg x.down
      obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
        (CStarMatrix.stdBasis_diag_nonneg b)
      let s : ℂ := ((Real.sqrt (kernel v.1 (fun e ↦ (b.coord e).down) x.down) : ℝ) : ℂ)
      have hs : s * s = (kernel v.1 (fun e ↦ (b.coord e).down) x.down : ℂ) := by
        dsimp only [s]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
      have hprod : star (s • R) * (s • R) =
          (kernel v.1 (fun e ↦ (b.coord e).down) x.down : ℂ) • CStarMatrix.stdBasis b b := by
        rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm,
          smul_smul, hs, ← hR]
      exact hprod ▸ star_mul_self_nonneg (s • R))
    (by
      rw [Finset.sum_comm]; simp_rw [← Finset.sum_smul]
      have hsum1 (b : EdgeConfig (fun _ ↦ ULift.{uE} Ω) (inEdges G v.1)) :
          (∑ x : ULift.{uO} Ω, (kernel v.1 (fun e ↦ (b.coord e).down) x.down : ℂ)) = 1 :=
        (Fintype.sum_equiv Equiv.ulift _ (fun y ↦ (kernel v.1 _ y : ℂ)) fun _ ↦ rfl).trans
          (by rw [← Complex.ofReal_sum, (hkernel v.1 _).sum_eq_one, Complex.ofReal_one])
      simp_rw [hsum1, one_smul]; exact CStarMatrix.one_eq_sum_stdBasis.symm)
/-- Extract the `Ω`-valued outcome at vertex `v` from a joint outcome of
`classicalCausalModel`. -/
def cmVal.{uV, uE, uO, uC} {V : Type uV} [Fintype V] {G : Digraph V} {Ω : Type}
    [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {kernel : ∀ v : V, (inEdges G v → Ω) → Ω → ℝ}
    {hkernel : ∀ v inp, IsProbDist (kernel v inp)}
    (x : (classicalCausalModel.{uV, uE, uO, uC} G Ω kernel hkernel).JointOutcome) (v : V) : Ω :=
  ULift.down (x ⟨v, Set.mem_univ _⟩)
/-- Acyclic probability of `classicalCausalModel` equals the Markov-kernel product. -/
theorem acyclicProb_classicalCausalModel.{uV, uE, uO, uC} {V : Type uV} [Fintype V]
    {G : Digraph V} (hG : G.IsAcyclic) (Ω : Type) [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (kernel : ∀ v : V, (inEdges G v → Ω) → Ω → ℝ) (hkernel : ∀ v inp, IsProbDist (kernel v inp))
    (x : (classicalCausalModel.{uV, uE, uO, uC} G Ω kernel hkernel).JointOutcome) :
    (classicalCausalModel.{uV, uE, uO, uC} G Ω kernel hkernel).acyclicProb hG x =
      ∏ v : V, kernel v (fun e : inEdges G v ↦ cmVal x e.1.1.1) (cmVal x v) := by
  let CM := classicalCausalModel.{uV, uE, uO, uC} G Ω kernel hkernel
  let bStar : EdgeConfig CM.EdgeBasis Set.univ := ⟨fun e ↦ .up (cmVal x e.1.1.1)⟩
  suffices hC : CM.acyclicProbC hG x =
      ∏ v : V, (kernel v (fun e ↦ cmVal x e.1.1.1) (cmVal x v) : ℂ) by
    rw [CM.acyclicProb_def, hC, ← Complex.ofReal_prod, Complex.ofReal_re]
  rw [CM.acyclicProbC_eq_sum_prod hG]
  have hzero (b b' : EdgeConfig CM.EdgeBasis Set.univ) (hne : ¬ (b = bStar ∧ b' = bStar)) :
      (∏ v : V, CM.vertexCPMap x v
        (CStarMatrix.stdBasis (b.restrict (Set.subset_univ _)) (b'.restrict (Set.subset_univ _)))
        (b.restrict (Set.subset_univ _)) (b'.restrict (Set.subset_univ _))) = 0 := by
    have hex : (∃ e : G.arcSet, b.coord ⟨e, Set.mem_univ _⟩ ≠ bStar.coord ⟨e, Set.mem_univ _⟩) ∨
        (∃ e : G.arcSet, b'.coord ⟨e, Set.mem_univ _⟩ ≠ bStar.coord ⟨e, Set.mem_univ _⟩) := by
      by_contra! hall; exact hne ⟨by ext ⟨e, _⟩; exact hall.1 e, by ext ⟨e, _⟩; exact hall.2 e⟩
    rcases hex with ⟨e, he⟩ | ⟨e, he⟩ <;>
      refine Finset.prod_eq_zero (Finset.mem_univ e.1.1) ?_ <;>
      rw [CM.vertexCPMap_of_mem_observed x (Set.mem_univ _), CausalModel.obsCPMap_apply,
        CStarMatrix.smul_apply, smul_eq_mul, CStarMatrix.stdBasis_apply] <;>
      refine mul_eq_zero_of_right _ (ite_eq_right fun ⟨hl, hr⟩ ↦ ?_)
    exacts [he (congrArg (fun c ↦ c.coord ⟨e, rfl⟩) hl).symm,
      he (congrArg (fun c ↦ c.coord ⟨e, rfl⟩) hr).symm]
  rw [Fintype.sum_eq_single bStar fun b hb ↦ Finset.sum_eq_zero fun b' _ ↦
      hzero b b' fun h ↦ hb h.1,
    Fintype.sum_eq_single bStar fun b' hb' ↦ hzero bStar b' fun h ↦ hb' h.2]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [CM.vertexCPMap_of_mem_observed x (Set.mem_univ _), CausalModel.obsCPMap_apply,
    CStarMatrix.smul_apply, smul_eq_mul, CStarMatrix.stdBasis_apply]
  have hbc : CM.broadcastConfig ⟨v, Set.mem_univ _⟩ (x ⟨v, Set.mem_univ _⟩) =
      bStar.restrict (Set.subset_univ _) := by
    ext ⟨e, he⟩; exact congrArg (fun u ↦ ULift.up (cmVal x u)) (mem_outEdges_iff.mp he).symm
  rw [ite_eq_left ⟨hbc, hbc⟩, mul_one, CStarMatrix.trace_mul_stdBasis]
  let bIn : EdgeConfig (fun _ ↦ ULift.{uE} Ω) (inEdges G v) :=
    bStar.restrict (Set.subset_univ (inEdges G v))
  change (∑ b : EdgeConfig (fun _ ↦ ULift.{uE} Ω) (inEdges G v),
      (kernel v (fun e ↦ (b.coord e).down) (cmVal x v) : ℂ) • CStarMatrix.stdBasis b b) bIn bIn = _
  rw [CStarMatrix.sum_apply, Fintype.sum_eq_single bIn fun c hc ↦ by
    rw [CStarMatrix.smul_apply, CStarMatrix.stdBasis_apply,
      ite_eq_right fun (h : c = bIn ∧ c = bIn) ↦ hc h.1, smul_zero]]
  rw [CStarMatrix.smul_apply, CStarMatrix.stdBasis_apply,
    ite_eq_left (⟨rfl, rfl⟩ : bIn = bIn ∧ bIn = bIn), smul_eq_mul, mul_one]; rfl
private lemma exists_nat_chain_to_set {V : Type*} {G : Digraph V} (hG : G.IsAcyclic)
    {S : Set V} {u : V} (hu : u ∈ G.ancestorSet S) :
    ∃ (m : ℕ) (d : ℕ → V), d 0 = u ∧ d m ∈ S ∧ (∀ j < m, G.Adj (d j) (d (j + 1))) ∧
      ∀ i ≤ m, ∀ j ≤ m, d i = d j → i = j := by
  have hex : ∃ (m : ℕ) (d : ℕ → V), d 0 = u ∧ d m ∈ S ∧ ∀ j < m, G.Adj (d j) (d (j + 1)) := by
    obtain ⟨z, hzS, huz⟩ := hu; induction huz using ReflTransGen.head_induction_on with
    | refl => exact ⟨0, fun _ ↦ z, rfl, hzS, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩
    | @head x _ hxy _ ih =>
      obtain ⟨m, d, hd0, hdm, hstep⟩ := ih
      exact ⟨m + 1, fun | 0 => x | k + 1 => d k, rfl, hdm, fun j hj ↦ by
        cases j with
        | zero => change G.Adj x (d 0); rwa [hd0]
        | succ k => exact hstep k (Nat.lt_of_succ_lt_succ hj)⟩
  obtain ⟨m, d, hd0, hdm, hstep⟩ := hex
  have htr : ∀ a b : ℕ, a < b → b ≤ m → TransGen G.Adj (d a) (d b) := fun a b hab hbm ↦ by
    obtain ⟨k, rfl⟩ : ∃ k, b = a + (k + 1) := ⟨b - a - 1, by omega⟩
    induction k with
    | zero => exact .single (hstep a (by omega))
    | succ k' ih => exact (ih (by omega) (by omega)).tail (hstep (a + (k' + 1)) (by omega))
  refine ⟨m, d, hd0, hdm, hstep, fun i hi j hj heq ↦ ?_⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  exacts [(hG.ne_of_transGen (htr i j hlt hj) heq).elim, rfl,
    (hG.ne_of_transGen (htr j i hgt hi) heq.symm).elim]
/-- **Theorem 12 (Completeness)**: on any finite acyclic digraph
`G`, whenever pairwise disjoint vertex sets `V₁, V₂, V₃` are $d$-connected
(`¬ G.IsDSeparated V₁ V₂ V₃`), there exists a causal model `CM` on
`CausalGraph.allClassicalObserved G` in which `(X₁ ⊥⊥ X₂ | X₃)` fails under `CM.acyclicProb hG`. -/
theorem exists_causalModel_not_configCondIndep_of_not_isDSeparated
    {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V} (hG : G.IsAcyclic)
    {V₁ V₂ V₃ : Set V} (h12 : Disjoint V₁ V₂) (h13 : Disjoint V₁ V₃) (h23 : Disjoint V₂ V₃)
    (hconn : ¬ G.IsDSeparated V₁ V₂ V₃) :
    ∃ CM : CausalModel (CausalGraph.allClassicalObserved G),
      ¬ configCondIndep (CM.isProbDist_acyclicProb hG)
        (obsSubset (CausalGraph.allClassicalObserved G) V₁)
        (obsSubset (CausalGraph.allClassicalObserved G) V₂)
        (obsSubset (CausalGraph.allClassicalObserved G) V₃) := by
  classical
  rw [isDSeparated_iff_dSeparated hG, Digraph.dSeparated_iff] at hconn; push Not at hconn
  obtain ⟨a, hd₀_V1, b, hj_V2, p, hp⟩ := hconn
  let L := p.length; let Ω := Bool × (Fin (L + 1) → Bool)
  have hget_inj : Function.Injective (fun k : Fin (L + 1) ↦ p.getVert k.1) := fun k₁ k₂ heq ↦
    Fin.ext (hp.2.getVert_injOn (Nat.le_of_lt_succ k₁.2) (Nat.le_of_lt_succ k₂.2) heq)
  let leftIn (k : Fin (L + 1)) : Prop := 0 < k.1 ∧ G.Adj (p.getVert (k.1 - 1)) (p.getVert k.1)
  let rightIn (k : Fin (L + 1)) : Prop := k.1 < L ∧ G.Adj (p.getVert (k.1 + 1)) (p.getVert k.1)
  let isCol (k : Fin (L + 1)) : Prop := leftIn k ∧ rightIn k
  let isApex (v : V) : Prop := ∃ k : Fin (L + 1), p.getVert k.1 = v ∧ ¬ leftIn k ∧ ¬ rightIn k
  have hcol_anc (r : Fin (L + 1)) (hr : isCol r) : p.getVert r.1 ∈ G.ancestorSet V₃ := by
    have hk : (r.1 - 1) + 1 < L := by have := hr.1.1; have := hr.2.1; omega
    have h := (hp.1.2.2 (r.1 - 1) hk).1
      ⟨by rw [show r.1 - 1 + 1 = r.1 by have := hr.1.1; omega]; exact hr.1.2,
       by rw [show r.1 - 1 + 1 = r.1 by have := hr.1.1; omega,
            show r.1 - 1 + 2 = r.1 + 1 by have := hr.1.1; omega]; exact hr.2.2⟩
    rwa [show r.1 - 1 + 1 = r.1 by have := hr.1.1; omega] at h
  let chLen (r : Fin (L + 1)) : ℕ :=
    if hr : isCol r then (exists_nat_chain_to_set hG (hcol_anc r hr)).choose else 0
  let chVert (r : Fin (L + 1)) : ℕ → V :=
    if hr : isCol r then (exists_nat_chain_to_set hG (hcol_anc r hr)).choose_spec.choose
    else fun _ ↦ p.getVert r.1
  have hch (r : Fin (L + 1)) (hr : isCol r) :
      chVert r 0 = p.getVert r.1 ∧ chVert r (chLen r) ∈ V₃ ∧
        (∀ m < chLen r, G.Adj (chVert r m) (chVert r (m + 1))) ∧
        ∀ m₁ ≤ chLen r, ∀ m₂ ≤ chLen r, chVert r m₁ = chVert r m₂ → m₁ = m₂ := by
    have hsp := (exists_nat_chain_to_set hG (hcol_anc r hr)).choose_spec.choose_spec
    have hv : chVert r = _ := dite_eq_left hr; have hl : chLen r = _ := dite_eq_left hr
    rwa [hv, hl]
  let bitRule (v : V) (inp : inEdges G v → Ω) (k : Fin (L + 1)) (hk : p.getVert k.1 = v) : Bool :=
    if hl : leftIn k then
      if rightIn k then false else (inp ⟨⟨(p.getVert (k.1 - 1), v), hk ▸ hl.2⟩, rfl⟩).1
    else if hr : rightIn k then (inp ⟨⟨(p.getVert (k.1 + 1), v), hk ▸ hr.2⟩, rfl⟩).1 else false
  let detBit (v : V) (inp : inEdges G v → Ω) : Bool :=
    if hv : ∃ k : Fin (L + 1), p.getVert k.1 = v then bitRule v inp hv.choose hv.choose_spec
    else false
  let vecRule (v : V) (inp : inEdges G v → Ω) (r : Fin (L + 1)) (hr : isCol r)
      (idx : Fin (chLen r + 1)) (hidx : chVert r idx.1 = v) : Bool :=
    if h0 : idx.1 = 0 then
      have hvr : p.getVert r.1 = v := (hch r hr).1.symm.trans (h0 ▸ hidx)
      xor (inp ⟨⟨(p.getVert (r.1 - 1), v), hvr ▸ hr.1.2⟩, rfl⟩).1
        (inp ⟨⟨(p.getVert (r.1 + 1), v), hvr ▸ hr.2.2⟩, rfl⟩).1
    else
      have hs := (hch r hr).2.2.1 (idx.1 - 1) (by omega)
      (inp ⟨⟨(chVert r (idx.1 - 1), v),
        by rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0), hidx] at hs⟩, rfl⟩).2 r
  let detVec (v : V) (inp : inEdges G v → Ω) (r : Fin (L + 1)) : Bool :=
    if hr : isCol r then
      if hm : ∃ idx : Fin (chLen r + 1), chVert r idx.1 = v then
        vecRule v inp r hr hm.choose hm.choose_spec
      else false
    else false
  let kernel (v : V) (inp : inEdges G v → Ω) (out : Ω) : ℝ :=
    if isApex v then if out.2 = detVec v inp then 1 / 2 else 0
    else if out = (detBit v inp, detVec v inp) then 1 else 0
  have hkernel : ∀ v inp, IsProbDist (kernel v inp) := fun v inp ↦ by
    rw [isProbDist_iff]; refine ⟨fun _ ↦ by dsimp only [kernel]; split_ifs <;> norm_num, ?_⟩
    dsimp only [kernel]; by_cases hap : isApex v
    · simp_rw [ite_eq_left hap]; rw [Fintype.sum_prod_type]; dsimp only; rw [Fintype.sum_bool]
      rw [Fintype.sum_eq_single (detVec v inp) fun _ hne ↦ ite_eq_right hne, ite_eq_left rfl]
      norm_num
    · simp_rw [ite_eq_right hap]
      rw [Fintype.sum_eq_single (detBit v inp, detVec v inp) fun _ hne ↦ ite_eq_right hne]
      exact ite_eq_left rfl
  let CG := CausalGraph.allClassicalObserved G; let CM := classicalCausalModel G Ω kernel hkernel
  refine ⟨CM, ?_⟩; rw [acyclicProb_configCondIndep_iff_cylinderMarginal hG CM h12 V₃]; push Not
  let zeroΩ : Ω := (false, fun _ ↦ false); let x₀ : CM.JointOutcome := fun _ ↦ .up zeroΩ
  let x₁ : CM.JointOutcome := fun v ↦
    .up (decide (∃ k : Fin (L + 1), p.getVert k.1 = v.1 ∧ ¬ isCol k), fun _ ↦ false)
  let xMix : CM.JointOutcome := patchConfig (obsSubset CG V₂) x₁ x₀; refine ⟨xMix, ?_⟩
  have hval_eq {y z : CM.JointOutcome} {v : V}
      (h : y ⟨v, Set.mem_univ _⟩ = z ⟨v, Set.mem_univ _⟩) : cmVal y v = cmVal z v :=
    congrArg ULift.down h
  have hnc_prev (k : Fin (L + 1)) (hl : leftIn k) :
      ¬ isCol ⟨k.1 - 1, by have := hl.1; omega⟩ := fun hc ↦
    hG.isOriented.not_adj_symm hl.2
      (by have h := hc.2.2; rwa [show k.1 - 1 + 1 = k.1 by have := hl.1; omega] at h)
  have hnc_next (k : Fin (L + 1)) (hr : rightIn k) :
      ¬ isCol ⟨k.1 + 1, Nat.succ_lt_succ hr.1⟩ := fun hc ↦
    hG.isOriented.not_adj_symm hr.2 (by have h := hc.1.2; rwa [Nat.add_sub_cancel] at h)
  have hdetBit_at (k : Fin (L + 1)) (inp : inEdges G (p.getVert k.1) → Ω) :
      detBit (p.getVert k.1) inp = bitRule (p.getVert k.1) inp k rfl := by
    have hex : ∃ q : Fin (L + 1), p.getVert q.1 = p.getVert k.1 := ⟨k, rfl⟩
    dsimp only [detBit]; rw [dite_eq_left hex]
    have haux (q : Fin (L + 1)) (hq : p.getVert q.1 = p.getVert k.1) :
        bitRule _ inp q hq = bitRule _ inp k rfl := by
      obtain rfl : q = k := hget_inj hq; cases Subsingleton.elim hq rfl; rfl
    exact haux hex.choose hex.choose_spec
  have hdetVec_at (r : Fin (L + 1)) (hr : isCol r) (idx : Fin (chLen r + 1))
      (inp : inEdges G (chVert r idx.1) → Ω) :
      detVec (chVert r idx.1) inp r = vecRule (chVert r idx.1) inp r hr idx rfl := by
    have hex : ∃ q : Fin (chLen r + 1), chVert r q.1 = chVert r idx.1 := ⟨idx, rfl⟩
    dsimp only [detVec]; rw [dite_eq_left hr, dite_eq_left hex]
    have haux (q : Fin (chLen r + 1)) (hq : chVert r q.1 = chVert r idx.1) :
        vecRule _ inp r hr q hq = vecRule _ inp r hr idx rfl := by
      obtain rfl : q = idx := Fin.ext ((hch r hr).2.2.2 _ (Nat.le_of_lt_succ q.2) _
        (Nat.le_of_lt_succ idx.2) hq)
      cases Subsingleton.elim hq rfl; rfl
    exact haux hex.choose hex.choose_spec
  have hx0_pos : 0 < CM.acyclicProb hG x₀ := by
    rw [acyclicProb_classicalCausalModel]; refine Finset.prod_pos fun v _ ↦ ?_
    have hv : detVec v (fun _ ↦ zeroΩ) = fun _ ↦ false := by
      funext r; dsimp only [detVec, vecRule, zeroΩ]; split_ifs <;> rfl
    have hb : detBit v (fun _ ↦ zeroΩ) = false := by
      dsimp only [detBit, bitRule, zeroΩ]; split_ifs <;> rfl
    have hx0v (u : V) : cmVal x₀ u = zeroΩ := rfl; simp_rw [hx0v]; dsimp only [kernel, zeroΩ]
    rw [hv, hb]; by_cases hap : isApex v <;> [rw [ite_eq_left hap]; rw [ite_eq_right hap]] <;>
      (rw [ite_eq_left rfl]; norm_num)
  have hx1_pos : 0 < CM.acyclicProb hG x₁ := by
    rw [acyclicProb_classicalCausalModel]; refine Finset.prod_pos fun v _ ↦ ?_
    have hx1_p (k : Fin (L + 1)) : (cmVal x₁ (p.getVert k.1)).1 = decide (¬ isCol k) := by
      dsimp only [cmVal, x₁]; simp only [decide_eq_decide]
      exact ⟨fun ⟨q, hq, hnc⟩ ↦ hget_inj hq ▸ hnc, fun hnc ↦ ⟨k, rfl, hnc⟩⟩
    have hv : detVec v (fun e ↦ cmVal x₁ e.1.1.1) = fun _ ↦ false := by
      funext r; by_cases hr : isCol r; swap; · exact dite_eq_right hr
      by_cases hm : ∃ idx : Fin (chLen r + 1), chVert r idx.1 = v; swap
      · dsimp only [detVec]; rw [dite_eq_left hr, dite_eq_right hm]
      obtain ⟨idx, rfl⟩ := hm
      refine (hdetVec_at r hr idx (fun e ↦ cmVal x₁ e.1.1.1)).trans ?_; dsimp only [vecRule]
      split_ifs with h0; swap; · rfl
      rw [hx1_p ⟨r.1 - 1, by have := hr.1.1; omega⟩, hx1_p ⟨r.1 + 1, Nat.succ_lt_succ hr.2.1⟩,
        decide_eq_true (hnc_prev r hr.1), decide_eq_true (hnc_next r hr.2)]; rfl
    dsimp only [kernel]; by_cases hap : isApex v
    · rw [ite_eq_left hap, ite_eq_left (show (cmVal x₁ v).2 = _ from hv.symm)]; norm_num
    · rw [ite_eq_right hap]
      have hb : (cmVal x₁ v).1 = detBit v (fun e ↦ cmVal x₁ e.1.1.1) := by
        by_cases hex : ∃ k : Fin (L + 1), p.getVert k.1 = v; swap
        · dsimp only [detBit, cmVal, x₁]; rw [dite_eq_right hex]
          exact decide_eq_false fun ⟨k, hk, _⟩ ↦ hex ⟨k, hk⟩
        obtain ⟨k, rfl⟩ := hex; rw [hx1_p k]; symm
        refine (hdetBit_at k (fun e ↦ cmVal x₁ e.1.1.1)).trans ?_
        dsimp only [bitRule]; split_ifs with hl hcol hr
        · exact (decide_eq_false fun (hnc : ¬ isCol k) ↦ hnc ⟨hl, hcol⟩).symm
        · rw [hx1_p ⟨k.1 - 1, by have := hl.1; omega⟩]
          exact (decide_eq_true (hnc_prev k hl)).trans
            (decide_eq_true (show ¬ isCol k from fun hc ↦ hcol hc.2)).symm
        · rw [hx1_p ⟨k.1 + 1, Nat.succ_lt_succ hr.1⟩]
          exact (decide_eq_true (hnc_next k hr)).trans
            (decide_eq_true (show ¬ isCol k from fun hc ↦ hl hc.1)).symm
        · exact (hap ⟨k, rfl, hl, hr⟩).elim
      rw [ite_eq_left (Prod.ext hb (show (fun _ ↦ false) = _ from hv.symm))]; norm_num
  have hx1_V3 : ∀ v : CG.observed, v.1 ∈ V₃ → x₁ v = .up zeroΩ := fun v hv3 ↦ by
    refine congrArg ULift.up (Prod.ext (decide_eq_false fun ⟨k, hk, hnc⟩ ↦ ?_) rfl)
    rw [← hk] at hv3; rcases eq_or_lt_of_le (Nat.zero_le k.1) with h0 | hkpos
    · rw [← h0, SimpleGraph.Walk.getVert_zero] at hv3; exact Set.disjoint_left.mp h13 hd₀_V1 hv3
    · rcases eq_or_lt_of_le (Nat.le_of_lt_succ k.2) with hL | hklt
      · rw [hL, SimpleGraph.Walk.getVert_length] at hv3; exact Set.disjoint_left.mp h23 hj_V2 hv3
      · have hnon := (hp.1.2.2 (k.1 - 1) (by omega)).2
        rw [show k.1 - 1 + 1 = k.1 by omega, show k.1 - 1 + 2 = k.1 + 1 by omega] at hnon
        exact hnon (fun hc ↦ hnc ⟨⟨hkpos, hc.1⟩, ⟨hklt, hc.2⟩⟩) hv3
  have hcyl_pos {S : Set V} {z : CM.JointOutcome} (hz : 0 < CM.acyclicProb hG z)
      (hm : ∀ v ∈ obsSubset CG S, z v = xMix v) :
      0 < cylinderMarginal (CM.acyclicProb hG) (obsSubset CG S) xMix := by
    rw [cylinderMarginal_eq_sum]
    exact hz.trans_le ((ite_eq_left hm).symm.trans_le (Finset.single_le_sum
      (f := fun y ↦ if ∀ v ∈ obsSubset CG S, y v = xMix v then CM.acyclicProb hG y else 0)
      (fun y _ ↦ by split_ifs; exacts [CM.acyclicProb_nonneg hG y, le_rfl]) (Finset.mem_univ z)))
  have h13_pos := hcyl_pos (S := V₁ ∪ V₃) hx0_pos fun v hv ↦
    (patchConfig_of_notMem x₁ x₀ fun hv2 ↦ hv.elim
      (fun h1 ↦ Set.disjoint_left.mp h12 h1 hv2) (fun h3 ↦ Set.disjoint_right.mp h23 h3 hv2)).symm
  have h23_pos := hcyl_pos (S := V₂ ∪ V₃) hx1_pos fun v hv ↦ hv.elim
    (fun hv2 ↦ (patchConfig_of_mem x₁ x₀ (hv := hv2)).symm) fun hv3 ↦ by
      dsimp only [xMix]; rw [patchConfig_of_notMem x₁ x₀
        (fun h2 ↦ Set.disjoint_right.mp h23 hv3 h2), hx1_V3 v hv3]
  have h123_zero : cylinderMarginal (CM.acyclicProb hG) (obsSubset CG (V₁ ∪ V₂ ∪ V₃)) xMix = 0 := by
    rw [cylinderMarginal_eq_sum]; refine Finset.sum_eq_zero fun y _ ↦ ?_
    split_ifs with hy; swap; · rfl
    by_contra hy_ne; rw [acyclicProb_classicalCausalModel] at hy_ne
    have hfac (v : V) : kernel v (fun e ↦ cmVal y e.1.1.1) (cmVal y v) ≠ 0 :=
      fun hv0 ↦ hy_ne (Finset.prod_eq_zero (Finset.mem_univ v) hv0)
    have hvec_eq (v : V) : (cmVal y v).2 = detVec v (fun e ↦ cmVal y e.1.1.1) := by
      have h := hfac v; dsimp only [kernel] at h; split_ifs at h with _ h1 h2
      exacts [h1, (h rfl).elim, congrArg Prod.snd h2, (h rfl).elim]
    have hbit_eq (v : V) (hnap : ¬ isApex v) :
        (cmVal y v).1 = detBit v (fun e ↦ cmVal y e.1.1.1) := by
      have h := hfac v; dsimp only [kernel] at h; rw [ite_eq_right hnap] at h
      split_ifs at h with h2; exacts [congrArg Prod.fst h2, (h rfl).elim]
    have hcol_xor (r : Fin (L + 1)) (hr : isCol r) :
        (cmVal y (p.getVert (r.1 - 1))).1 = (cmVal y (p.getVert (r.1 + 1))).1 := by
      have hdm := (hch r hr).2.1
      have hback (d : ℕ) (hd : d ≤ chLen r) :
          (cmVal y (chVert r (chLen r - d))).2 r = false := by
        induction d with
        | zero =>
          rw [Nat.sub_zero]
          have hyz := hval_eq ((hy ⟨chVert r (chLen r), Set.mem_univ _⟩ (.inr hdm)).trans
            (patchConfig_of_notMem x₁ x₀ fun h2 ↦ Set.disjoint_right.mp h23 hdm h2))
          exact congrFun (congrArg Prod.snd hyz) r
        | succ d ih =>
          have hlt : chLen r - (d + 1) < chLen r := by omega
          have hstep : chLen r - d = chLen r - (d + 1) + 1 := by omega
          have hv := (congrFun (hvec_eq (chVert r (chLen r - d))) r).trans
            (hdetVec_at r hr ⟨chLen r - d, by omega⟩ (fun e ↦ cmVal y e.1.1.1))
          dsimp only [vecRule] at hv; rw [dite_eq_right (by omega : chLen r - d ≠ 0)] at hv
          change _ = (cmVal y (chVert r (chLen r - d - 1))).2 r at hv
          rw [show chLen r - d - 1 = chLen r - (d + 1) by omega] at hv
          exact hv.symm.trans (ih (by omega))
      have h0f := hback (chLen r) le_rfl; rw [Nat.sub_self] at h0f
      have hv0_eq : detVec (chVert r 0) (fun e ↦ cmVal y e.1.1.1) r =
          xor (cmVal y (p.getVert (r.1 - 1))).1 (cmVal y (p.getVert (r.1 + 1))).1 := by
        simpa [vecRule] using hdetVec_at r hr 0 (fun e ↦ cmVal y e.1.1.1)
      have hv0 : xor (cmVal y (p.getVert (r.1 - 1))).1 (cmVal y (p.getVert (r.1 + 1))).1 = false :=
        hv0_eq.symm.trans ((congrFun (hvec_eq (chVert r 0)) r).symm.trans h0f)
      cases hL : (cmVal y (p.getVert (r.1 - 1))).1 <;>
        cases hR : (cmVal y (p.getVert (r.1 + 1))).1 <;> simp [hL, hR] at hv0 ⊢
    have hprop : ∀ k : ℕ, (hk : k ≤ L) → ¬ isCol ⟨k, Nat.lt_succ_of_le hk⟩ →
        (cmVal y (p.getVert k)).1 = false := by
      intro k; induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk hnc; rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
        · have hy0 := hval_eq ((hy ⟨a, Set.mem_univ _⟩ (.inl (.inl hd₀_V1))).trans
            (patchConfig_of_notMem x₁ x₀ fun h2 ↦ Set.disjoint_left.mp h12 hd₀_V1 h2))
          rw [SimpleGraph.Walk.getVert_zero]; exact congrArg Prod.fst hy0
        · let k1Fin : Fin (L + 1) := ⟨k - 1, by omega⟩
          by_cases hcp : isCol k1Fin
          · have hk2 : 2 ≤ k := by have h1 : 0 < k - 1 := hcp.1.1; omega
            have hx := hcol_xor k1Fin hcp; dsimp only [k1Fin] at hx
            rw [show k - 1 - 1 = k - 2 by omega, show k - 1 + 1 = k by omega] at hx
            exact hx.symm.trans (ih (k - 2) (by omega) (by omega) (by
              have hpv := hnc_prev k1Fin hcp.1; dsimp only [k1Fin] at hpv
              simpa [show k - 1 - 1 = k - 2 by omega] using hpv))
          · have hs := p.adj_getVert_succ (i := k - 1) (by omega)
            rw [show k - 1 + 1 = k by omega] at hs
            have hadj : G.Adj (p.getVert (k - 1)) (p.getVert k) ∨
                G.Adj (p.getVert k) (p.getVert (k - 1)) :=
              (by simpa [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] using hs :
                _ ∧ _).2
            have hst : (cmVal y (p.getVert k)).1 = (cmVal y (p.getVert (k - 1))).1 := by
              rcases hadj with hfwd | hbwd
              · let kFin : Fin (L + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
                have hlk : leftIn kFin := ⟨hkpos, hfwd⟩
                have hnr : ¬ rightIn kFin := fun hr ↦ hnc ⟨hlk, hr⟩
                exact (hbit_eq _ fun ⟨q, hq, hnl, _⟩ ↦ hnl (hget_inj hq ▸ hlk)).trans
                  ((hdetBit_at kFin (fun e ↦ cmVal y e.1.1.1)).trans
                    (by dsimp only [bitRule]; rw [dite_eq_left hlk, ite_eq_right hnr]))
              · have hr1 : rightIn k1Fin :=
                  ⟨by dsimp only [k1Fin]; omega,
                   by dsimp only [k1Fin]; rwa [show k - 1 + 1 = k by omega]⟩
                have hnl1 : ¬ leftIn k1Fin := fun hl ↦ hcp ⟨hl, hr1⟩
                have hb : (cmVal y (p.getVert k1Fin.1)).1 =
                    (cmVal y (p.getVert (k1Fin.1 + 1))).1 :=
                  (hbit_eq _ fun ⟨q, hq, _, hnr⟩ ↦ hnr (hget_inj hq ▸ hr1)).trans
                    ((hdetBit_at k1Fin (fun e ↦ cmVal y e.1.1.1)).trans
                      (by dsimp only [bitRule]; rw [dite_eq_right hnl1, dite_eq_left hr1]))
                dsimp only [k1Fin] at hb; rw [show k - 1 + 1 = k by omega] at hb; exact hb.symm
            exact hst.trans (ih (k - 1) (by omega) (by omega) hcp)
    have hL_nc : ¬ isCol ⟨L, Nat.lt_succ_self L⟩ := fun hc ↦ Nat.lt_irrefl L hc.2.1
    have hLf := hprop L le_rfl hL_nc
    have hyb := hval_eq ((hy ⟨b, Set.mem_univ _⟩ (.inl (.inr hj_V2))).trans
      (patchConfig_of_mem x₁ x₀ (hv := hj_V2)))
    rw [SimpleGraph.Walk.getVert_length, congrArg Prod.fst hyb] at hLf
    exact Bool.noConfusion (hLf.symm.trans
      (decide_eq_true ⟨⟨L, Nat.lt_succ_self L⟩, SimpleGraph.Walk.getVert_length p, hL_nc⟩))
  rw [h123_zero, zero_mul]; exact (mul_pos h13_pos h23_pos).ne
end Completeness
/-! ### 4. Bell scenario $d$-separations and quantum non-signalling (`gencyclic.tex:1152-1177`) -/
section BellNonSignalling
private lemma isDSeparated_bellDigraph_Y_A_of_notMem_B {Z : Set BellVertex}
    (hB : BellVertex.B ∉ Z) : bellDigraph.IsDSeparated {.Y} {.A} Z := by
  have hsinkB : bellDigraph.IsSink .B := outEdges_eq_empty_iff.mp bell_outEdges_B
  rintro ⟨_, rfl, _, rfl, w, hw⟩; cases w with
  | consFwd h₁ rest =>
    rcases h₁ with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> try exact absurd h (by decide)
    cases rest with
    | consFwd h₂ _ => exact hsinkB.not_adj _ h₂
    | consBwd _ _ => obtain ⟨_, hzZ, hBz⟩ := hw.2.1; exact hB (hsinkB.eq_of_reflTransGen hBz ▸ hzZ)
  | consBwd h₁ _ => rcases h₁ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
private lemma isDSeparated_bellDigraph_X_B_of_notMem_A {Z : Set BellVertex}
    (hA : BellVertex.A ∉ Z) : bellDigraph.IsDSeparated {.X} {.B} Z := by
  have hsinkA : bellDigraph.IsSink .A := outEdges_eq_empty_iff.mp bell_outEdges_A
  rintro ⟨_, rfl, _, rfl, w, hw⟩; cases w with
  | consFwd h₁ rest =>
    rcases h₁ with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> try exact absurd h (by decide)
    cases rest with
    | consFwd h₂ _ => exact hsinkA.not_adj _ h₂
    | consBwd _ _ => obtain ⟨_, hzZ, hAz⟩ := hw.2.1; exact hA (hsinkA.eq_of_reflTransGen hAz ▸ hzZ)
  | consBwd h₁ _ => rcases h₁ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
/-- $(Y \perp^d A \mid X)_G$ in the Bell scenario digraph (`gencyclic.tex:1173`). -/
theorem isDSeparated_bellDigraph_Y_A_X : bellDigraph.IsDSeparated {.Y} {.A} {.X} :=
  isDSeparated_bellDigraph_Y_A_of_notMem_B (by simp)
/-- $(X \perp^d B \mid Y)_G$ in the Bell scenario digraph (`gencyclic.tex:1173`). -/
theorem isDSeparated_bellDigraph_X_B_Y : bellDigraph.IsDSeparated {.X} {.B} {.Y} :=
  isDSeparated_bellDigraph_X_B_of_notMem_A (by simp)
/-- Unconditional $d$-separation $(Y \perp^d A)_G$ in `bellDigraph`. -/
theorem isDSeparated_bellDigraph_Y_A_empty : bellDigraph.IsDSeparated {.Y} {.A} ∅ :=
  isDSeparated_bellDigraph_Y_A_of_notMem_B (by simp)
/-- Unconditional $d$-separation $(X \perp^d B)_G$ in `bellDigraph`. -/
theorem isDSeparated_bellDigraph_X_B_empty : bellDigraph.IsDSeparated {.X} {.B} ∅ :=
  isDSeparated_bellDigraph_X_B_of_notMem_A (by simp)
/-- Alice-side non-signalling conditional independence $(Y \indep A \mid X)$ on `bellQuantumGraph`
(`gencyclic.tex:1173-1175`), deduced from Theorem 12. -/
theorem bellQuantumGraph_configCondIndep_Y_A_X (CM : CausalModel bellQuantumGraph) :
    configCondIndep (CM.isProbDist_acyclicProb bellQuantumGraph_isAcyclic)
      (obsSubset bellQuantumGraph {.Y}) (obsSubset bellQuantumGraph {.A})
      (obsSubset bellQuantumGraph {.X}) :=
  acyclicProb_configCondIndep_of_isDSeparated bellQuantumGraph_isAcyclic CM
    (Set.disjoint_singleton.mpr (by decide)) (Set.disjoint_singleton.mpr (by decide))
    (Set.disjoint_singleton.mpr (by decide)) (Set.singleton_subset_iff.mpr bell_mem_Y_obs)
    (Set.singleton_subset_iff.mpr bell_mem_A_obs) (Set.singleton_subset_iff.mpr bell_mem_X_obs)
    isDSeparated_bellDigraph_Y_A_X
/-- Bob-side non-signalling conditional independence $(X \indep B \mid Y)$ on `bellQuantumGraph`
(`gencyclic.tex:1173-1176`), deduced from Theorem 12. -/
theorem bellQuantumGraph_configCondIndep_X_B_Y (CM : CausalModel bellQuantumGraph) :
    configCondIndep (CM.isProbDist_acyclicProb bellQuantumGraph_isAcyclic)
      (obsSubset bellQuantumGraph {.X}) (obsSubset bellQuantumGraph {.B})
      (obsSubset bellQuantumGraph {.Y}) :=
  acyclicProb_configCondIndep_of_isDSeparated bellQuantumGraph_isAcyclic CM
    (Set.disjoint_singleton.mpr (by decide)) (Set.disjoint_singleton.mpr (by decide))
    (Set.disjoint_singleton.mpr (by decide)) (Set.singleton_subset_iff.mpr bell_mem_X_obs)
    (Set.singleton_subset_iff.mpr bell_mem_B_obs) (Set.singleton_subset_iff.mpr bell_mem_Y_obs)
    isDSeparated_bellDigraph_X_B_Y
/-- Unconditional Alice-side independence $(Y \indep A)$ on `bellQuantumGraph`. -/
theorem bellQuantumGraph_configCondIndep_Y_A_empty (CM : CausalModel bellQuantumGraph) :
    configCondIndep (CM.isProbDist_acyclicProb bellQuantumGraph_isAcyclic)
      (obsSubset bellQuantumGraph {.Y}) (obsSubset bellQuantumGraph {.A})
      (obsSubset bellQuantumGraph ∅) :=
  acyclicProb_configCondIndep_of_isDSeparated bellQuantumGraph_isAcyclic CM
    (Set.disjoint_singleton.mpr (by decide)) (Set.disjoint_empty _) (Set.disjoint_empty _)
    (Set.singleton_subset_iff.mpr bell_mem_Y_obs) (Set.singleton_subset_iff.mpr bell_mem_A_obs)
    (Set.empty_subset _) isDSeparated_bellDigraph_Y_A_empty
/-- Unconditional Bob-side independence $(X \indep B)$ on `bellQuantumGraph`. -/
theorem bellQuantumGraph_configCondIndep_X_B_empty (CM : CausalModel bellQuantumGraph) :
    configCondIndep (CM.isProbDist_acyclicProb bellQuantumGraph_isAcyclic)
      (obsSubset bellQuantumGraph {.X}) (obsSubset bellQuantumGraph {.B})
      (obsSubset bellQuantumGraph ∅) :=
  acyclicProb_configCondIndep_of_isDSeparated bellQuantumGraph_isAcyclic CM
    (Set.disjoint_singleton.mpr (by decide)) (Set.disjoint_empty _) (Set.disjoint_empty _)
    (Set.singleton_subset_iff.mpr bell_mem_X_obs) (Set.singleton_subset_iff.mpr bell_mem_B_obs)
    (Set.empty_subset _) isDSeparated_bellDigraph_X_B_empty
private lemma bell_nonSignalling (CM : CausalModel bellQuantumGraph) (ev : CM.JointOutcome)
    {u a v : BellVertex} (hua : u ≠ a) (hvxy : ({v} : Set BellVertex) ⊆ {.X, .Y})
    (h1 : ({u} ∪ {a} ∪ {v} : Set BellVertex) = {a} ∪ {.X, .Y})
    (h2 : ({u} ∪ {v} : Set BellVertex) = {.X, .Y})
    (hci0 : configCondIndep (CM.isProbDist_acyclicProb bellQuantumGraph_isAcyclic)
      (obsSubset bellQuantumGraph {u}) (obsSubset bellQuantumGraph {a})
      (obsSubset bellQuantumGraph {v}))
    (hxy : 0 < cylinderMarginal (CM.acyclicProb bellQuantumGraph_isAcyclic)
      (obsSubset bellQuantumGraph {.X, .Y}) ev) :
    obsCondProb bellQuantumGraph_isAcyclic CM {a} {.X, .Y} ev =
      obsCondProb bellQuantumGraph_isAcyclic CM {a} {v} ev := by
  have hci := (acyclicProb_configCondIndep_iff_cylinderMarginal bellQuantumGraph_isAcyclic CM
    (Set.disjoint_singleton.mpr hua) {v}).mp hci0 ev
  have hv_pos : 0 < cylinderMarginal (CM.acyclicProb bellQuantumGraph_isAcyclic)
      (obsSubset bellQuantumGraph {v}) ev :=
    hxy.trans_le (cylinderMarginal_mono_subset (CM.acyclicProb_nonneg bellQuantumGraph_isAcyclic)
      (Set.preimage_mono hvxy) ev)
  rw [congrArg (obsSubset bellQuantumGraph) h1, congrArg (obsSubset bellQuantumGraph) h2] at hci
  rw [obsCondProb_def, obsCondProb_def, div_eq_div_iff hxy.ne' hv_pos.ne', hci, mul_comm]
/-- **Alice non-signalling equation** $\mathcal{P}_{\mathrm{acyc}}(a \mid x, y)_G =
\mathcal{P}_{\mathrm{acyc}}(a \mid x)_G$ whenever $\mathcal{P}_{\mathrm{acyc}}(x, y)_G > 0$
(`gencyclic.tex:1175`). -/
theorem bellQuantumGraph_nonSignalling_A (CM : CausalModel bellQuantumGraph) (ev : CM.JointOutcome)
    (hxy : 0 < cylinderMarginal (CM.acyclicProb bellQuantumGraph_isAcyclic)
      (obsSubset bellQuantumGraph {.X, .Y}) ev) :
    obsCondProb bellQuantumGraph_isAcyclic CM {.A} {.X, .Y} ev =
      obsCondProb bellQuantumGraph_isAcyclic CM {.A} {.X} ev :=
  bell_nonSignalling CM ev (by decide) (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    (by ext w; cases w <;> simp) (by ext w; cases w <;> simp)
    (bellQuantumGraph_configCondIndep_Y_A_X CM) hxy
/-- **Bob non-signalling equation** $\mathcal{P}_{\mathrm{acyc}}(b \mid x, y)_G =
\mathcal{P}_{\mathrm{acyc}}(b \mid y)_G$ whenever $\mathcal{P}_{\mathrm{acyc}}(x, y)_G > 0$
(`gencyclic.tex:1176`). -/
theorem bellQuantumGraph_nonSignalling_B (CM : CausalModel bellQuantumGraph) (ev : CM.JointOutcome)
    (hxy : 0 < cylinderMarginal (CM.acyclicProb bellQuantumGraph_isAcyclic)
      (obsSubset bellQuantumGraph {.X, .Y}) ev) :
    obsCondProb bellQuantumGraph_isAcyclic CM {.B} {.X, .Y} ev =
      obsCondProb bellQuantumGraph_isAcyclic CM {.B} {.Y} ev :=
  bell_nonSignalling CM ev (by decide) (Set.subset_insert _ _)
    (by ext w; cases w <;> simp) (by ext w; cases w <;> simp)
    (bellQuantumGraph_configCondIndep_X_B_Y CM) hxy
end BellNonSignalling
end Papers.arxiv_2502_04168
