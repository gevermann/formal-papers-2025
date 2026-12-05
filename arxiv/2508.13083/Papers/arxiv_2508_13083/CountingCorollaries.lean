module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Z. Sobel, "Congested Clique Counting
   for Local Gibbs Distributions", arXiv:2508.13083, https://arxiv.org/abs/2508.13083. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.MarkovChain.Mixing
public import Papers.arxiv_2508_13083.BatchCollect
public import Papers.arxiv_2508_13083.LocalGibbs
public import Papers.arxiv_2508_13083.ParallelAnnealing
public import Papers.arxiv_2508_13083.PottsMixing
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Congested Clique Counting Corollaries (Local Gibbs Distributions and `q`-Colorings)

This module proves Corollary 1 (Section 3.2, line 251) and Corollary 2 (`colorcount`, Section 1.1,
line 85 and Section 3.2, line 260) of Joshua Z. Sobel, *Congested Clique Counting for Local Gibbs
Distributions* (`arXiv:2508.13083`), unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2508_13083.CountMsg`: bounded message alphabet for general local Gibbs counting.
* `Papers.arxiv_2508_13083.ColorCountMsg`: bounded `O(n² + q²)`-sized message alphabet for
  `q`-coloring counting.

## Main results

* `Papers.arxiv_2508_13083.localGibbsCounting` (**Corollary 1**, Section 3.2, line 251):
  `Õ(n^{1/3} / ε²)`-round Congested Clique `(1 ± ε)`-approximation of `Z(β)` with probability
  `≥ 3 / 4` for any local Gibbs distribution with known `Z(β')` and fast mixing on
  `[min β β', max β β']`.
* `Papers.arxiv_2508_13083.colorcount` (**Corollary 2**, Section 1.1, line 85 & Section 3.2,
  line 260): `Õ(n^{1/3} / ε²)`-round Congested Clique `(1 ± ε)`-approximation of the number of
  proper `q`-colorings with probability `≥ 3 / 4` whenever `q > α * Δ` (`α > 2`).
-/

public section

open scoped BigOperators ENNReal NNReal
open Cslib.Probability Cslib.Probability.PMF Cslib.Probability.MarkovChain

namespace Papers.arxiv_2508_13083

/-! ### Bounded Message Alphabet for General Local Gibbs Counting -/

/-- Bounded message alphabet for general local Gibbs counting: combines initialization messages,
subcube simulation messages, Hamiltonian aggregation messages, and vertex annotations. -/
abbrev CountMsg (n h : ℕ) (InitMsg EInfo VInfo 𝒜 : Type) : Type :=
  InitMsg ⊕ SimMsg EInfo 𝒜 ⊕ HamMsg n h EInfo 𝒜 ⊕ VInfo

/-- Cardinality of the bounded message alphabet for general local Gibbs counting. -/
theorem card_countMsg (n h : ℕ) (InitMsg EInfo VInfo 𝒜 : Type)
    [Fintype InitMsg] [Fintype EInfo] [Fintype VInfo] [Fintype 𝒜] :
    Fintype.card (CountMsg n h InitMsg EInfo VInfo 𝒜) =
      Fintype.card InitMsg +
        ((Fintype.card EInfo + 1) + Fintype.card 𝒜 * (Fintype.card 𝒜 + 1) + 2) +
        ((Fintype.card EInfo + 1) + Fintype.card 𝒜 + (h * (n + n * n) + 1)) +
        Fintype.card VInfo := by
  simp only [CountMsg, Fintype.card_sum, Fintype.card_option, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin]
  ring

/-! ### Corollary 1: General Local Gibbs Counting (`localGibbsCounting`, Section 3.2, line 251) -/

section LocalGibbsCounting

/-- Exact `n + 1`-round Congested Clique fallback protocol for small `ε ≤ 1 / √n`: gathers all
local edge and vertex annotations at machine `0` and evaluates `Z(β)` exactly. -/
private noncomputable def exactGatherCountProt {n h : ℕ}
    {EInfo VInfo 𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Inhabited VInfo]
    (S : LocalGibbsSpec n h EInfo VInfo 𝒜) (β : ℝ) :
    RandCCProtocol.{0, 0, 0, 0, 0} n
      (fun _ ↦ ((Fin n → Option EInfo) × VInfo) × Option ℝ)
      (CountMsg n h S.InitMsg EInfo VInfo 𝒜) (fun _ ↦ ℝ) :=
  let encE : Option EInfo → CountMsg n h S.InitMsg EInfo VInfo 𝒜 :=
    fun e ↦ Sum.inr (Sum.inl (Sum.inl e))
  let decE : CountMsg n h S.InitMsg EInfo VInfo 𝒜 → Option EInfo := fun m ↦
    match m with
    | Sum.inr (Sum.inl (Sum.inl e)) => e
    | _ => none
  let encV : VInfo → CountMsg n h S.InitMsg EInfo VInfo 𝒜 :=
    fun vi ↦ Sum.inr (Sum.inr (Sum.inr vi))
  let decV : CountMsg n h S.InitMsg EInfo VInfo 𝒜 → VInfo := fun m ↦
    match m with
    | Sum.inr (Sum.inr (Sum.inr vi)) => vi
    | _ => default
  let p1 : CCProtocol.{0, 0, 0, 0} n
      (fun _ ↦ ((Fin n → Option EInfo) × VInfo) × Option ℝ)
      (CountMsg n h S.InitMsg EInfo VInfo 𝒜)
      (fun _ ↦ (((Fin n → Option EInfo) × VInfo) × Option ℝ) ×
        (Fin n → Fin n → Option EInfo)) :=
    ((gatherMatrixAtZero (n := n) (α := Option EInfo)).mapMsg encE decE).comapInput
      (fun _ x ↦ x.1.1) |>.withInput
  let p2 : CCProtocol.{0, 0, 0, 0} n
      (fun _ ↦ (((Fin n → Option EInfo) × VInfo) × Option ℝ) ×
        (Fin n → Fin n → Option EInfo))
      (CountMsg n h S.InitMsg EInfo VInfo 𝒜)
      (fun _ ↦ ℝ) :=
    ((((gatherAtZero (n := n) (α := VInfo)).mapMsg encV decV).comapInput
      (fun _ st ↦ st.1.1.2)).withInput).mapOut fun v st ↦
        if v.1 = 0 then
          match st.2 with
          | none => 0
          | some vInf =>
            let G' := reconstructGraph st.1.2
            let _ := Classical.decRel G'.Adj
            @dite _ (ValidEdgeInfo G' st.1.2) (Classical.propDecidable _)
              (fun hV ↦ (S.model G' st.1.2 hV vInf).partitionFunction β) (fun _ ↦ 0)
        else 0
  RandCCProtocol.ofDet (p1.seq p2)

private theorem exactGatherCountProt_rounds {n h : ℕ}
    {EInfo VInfo 𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Inhabited VInfo]
    (S : LocalGibbsSpec n h EInfo VInfo 𝒜) (β : ℝ) :
    (exactGatherCountProt S β).rounds = n + 1 := by
  unfold exactGatherCountProt
  dsimp only
  rw [RandCCProtocol.rounds_ofDet, CCProtocol.rounds_seq, CCProtocol.rounds_withInput,
    CCProtocol.rounds_comapInput, CCProtocol.rounds_mapMsg, gatherMatrixAtZero_rounds,
    CCProtocol.rounds_mapOut, CCProtocol.rounds_withInput, CCProtocol.rounds_comapInput,
    CCProtocol.rounds_mapMsg, gatherAtZero_rounds]

private theorem exactGatherCountProt_correct {n h : ℕ} (hn : 1 ≤ n)
    {EInfo VInfo 𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Inhabited VInfo]
    (S : LocalGibbsSpec n h EInfo VInfo 𝒜) (β : ℝ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (edgeInfo : Fin n → Fin n → Option EInfo) (hE : ValidEdgeInfo G edgeInfo)
    (vInfo : Fin n → VInfo) (zOpt : Fin n → Option ℝ) :
    ∃ out : Fin n → ℝ,
      (exactGatherCountProt S β).runPMF (fun v ↦ ((edgeInfo v, vInfo v), zOpt v)) =
        PMF.pure out ∧
      out ⟨0, hn⟩ = (S.model G edgeInfo hE vInfo).partitionFunction β := by
  classical
  unfold exactGatherCountProt
  dsimp only
  refine ⟨_, RandCCProtocol.runPMF_ofDet _ _, ?_⟩
  rw [CCProtocol.run_seq, CCProtocol.run_mapOut, CCProtocol.run_withInput,
    CCProtocol.run_comapInput, CCProtocol.run_mapMsg _ _ _ (fun _ ↦ rfl),
    CCProtocol.run_withInput, CCProtocol.run_comapInput,
    CCProtocol.run_mapMsg _ _ _ (fun _ ↦ rfl)]
  dsimp only
  rw [run_gatherAtZero hn vInfo]
  simp only [ite_true]
  have hfn : ∀ (mat : Fin n → Fin n → Option EInfo), mat = edgeInfo →
      (let _ := Classical.decRel (reconstructGraph mat).Adj
       @dite _ (ValidEdgeInfo (reconstructGraph mat) mat) (Classical.propDecidable _)
         (fun hV ↦ (S.model (reconstructGraph mat) mat hV vInfo).partitionFunction β)
         (fun _ ↦ 0)) =
      (S.model G edgeInfo hE vInfo).partitionFunction β := by
    intro mat hmat
    subst hmat
    have hGeq : reconstructGraph mat = G := reconstructGraph_eq G mat hE
    have hV : ValidEdgeInfo (reconstructGraph mat) mat := hGeq.symm ▸ hE
    dsimp only
    rw [dite_eq_left hV]
    subst hGeq
    have hModel : ∀ (d₁ d₂ : DecidableRel (reconstructGraph mat).Adj)
        (h₁ h₂ : ValidEdgeInfo (reconstructGraph mat) mat),
        @LocalGibbsSpec.model n h EInfo VInfo 𝒜 _ _ S (reconstructGraph mat) d₁ mat h₁ vInfo =
        @LocalGibbsSpec.model n h EInfo VInfo 𝒜 _ _ S (reconstructGraph mat) d₂ mat h₂ vInfo := by
      intro d₁ d₂ h₁ h₂
      cases Subsingleton.elim d₁ d₂
      rfl
    exact congrArg (fun M ↦ M.partitionFunction β) (hModel _ _ hV hE)
  exact hfn _ (run_gatherMatrixAtZero hn edgeInfo)

private def countDecInit {n h : ℕ} {InitMsg EInfo VInfo 𝒜 : Type} :
    CountMsg n h InitMsg EInfo VInfo 𝒜 → Option InitMsg
  | Sum.inl x => some x
  | _ => none

private def countDecSim {n h : ℕ} {InitMsg EInfo VInfo 𝒜 : Type} :
    CountMsg n h InitMsg EInfo VInfo 𝒜 → SimMsg EInfo 𝒜
  | Sum.inr (Sum.inl x) => x
  | _ => Sum.inl none

private def countDecHam {n h : ℕ} {InitMsg EInfo VInfo 𝒜 : Type} :
    CountMsg n h InitMsg EInfo VInfo 𝒜 → HamMsg n h EInfo 𝒜
  | Sum.inr (Sum.inr (Sum.inl x)) => x
  | _ => Sum.inl none

/-- Batched parallel simulated annealing Congested Clique protocol for `β ≠ β'`: initializes a
valid state once via `S.initProtocol`, executes `B = ⌈annealingSampleCount / n⌉` sequential
batches of `T`-step `simulateNChainsStep` + `aggregateHamiltonians`, and outputs the paired-product
partition-function estimate at machine `0`. -/
private noncomputable def batchedAnnealingProt {n h : ℕ} (hn : 1 ≤ n)
    {EInfo VInfo 𝒜 : Type} [Fintype EInfo] [Fintype VInfo] [Fintype 𝒜] [DecidableEq 𝒜] [Inhabited 𝒜]
    (S : LocalGibbsSpec n h EInfo VInfo 𝒜) (β β' ε : ℝ) (p : ℝ≥0) (T : ℕ) :
    RandCCProtocol.{0, 0, 0, 0, 0} n
      (fun _ ↦ ((Fin n → Option EInfo) × VInfo) × Option ℝ)
      (CountMsg n h S.InitMsg EInfo VInfo 𝒜) (fun _ ↦ ℝ) :=
  let H := h * (n + n * n)
  let A := Fintype.card 𝒜
  let β₁ := min β β'
  let β₂ := max β β'
  let εeff := if β' ≤ β then ε else ε / 3
  let B := batchCount (annealingSampleCount n H A εeff) n
  let _ : Inhabited (SimMsg EInfo 𝒜) := ⟨Sum.inl none⟩
  let initPhase : CCProtocol.{0, 0, 0, 0} n
      (fun _ ↦ ((Fin n → Option EInfo) × VInfo) × Option ℝ)
      (CountMsg n h S.InitMsg EInfo VInfo 𝒜)
      (fun _ ↦ SimInput n EInfo VInfo 𝒜 × Option ℝ) :=
    (((liftInitProtocol S.initProtocol Sum.inl countDecInit).comapInput (fun _ x ↦ x.1)).withInput)
      |>.mapOut fun _ pair ↦ ((pair.1.1.1, pair.1.1.2, fun _ : Fin n ↦ pair.2), pair.1.2)
  let batchProt (b : Fin B) :
      RandCCProtocol.{0, 0, 0, 0, 0} n
        (fun _ ↦ SimInput n EInfo VInfo 𝒜 × Option ℝ)
        (CountMsg n h S.InitMsg EInfo VInfo 𝒜)
        (fun _ ↦ Option (Fin n → ℕ)) :=
    let simPhase : RandCCProtocol.{0, 0, 0, 0, 0} n
        (fun _ ↦ SimInput n EInfo VInfo 𝒜 × Option ℝ)
        (CountMsg n h S.InitMsg EInfo VInfo 𝒜)
        (fun _ ↦ SimInput n EInfo VInfo 𝒜) :=
      (((simulateNChainsStep hn (S.mrfSpec (annealingBatchTemp n H A β₁ β₂ εeff b)
        (fun _ ↦ p))).iterate T).mapMsg (fun m ↦ Sum.inr (Sum.inl m)) countDecSim).comapInput
          (fun _ x ↦ x.1)
    let hamPhase : RandCCProtocol.{0, 0, 0, 0, 0} n
        (fun _ ↦ SimInput n EInfo VInfo 𝒜)
        (CountMsg n h S.InitMsg EInfo VInfo 𝒜)
        (fun _ ↦ Option (Fin n → ℕ)) :=
      RandCCProtocol.ofDet
        ((aggregateHamiltonians hn S).mapMsg (fun m ↦ Sum.inr (Sum.inr (Sum.inl m))) countDecHam)
    simPhase.seq hamPhase
  let postMap (_ : Fin n)
      (st : (SimInput n EInfo VInfo 𝒜 × Option ℝ) × (Fin B → Option (Fin n → ℕ))) : ℝ :=
    let hW (r : Fin (annealingTrials εeff)) (i : Fin (scheduleLen n H A)) : ℕ :=
      (st.2 (annealingBatchIdx hn false r i)).getD (fun _ ↦ 0) (annealingChainIdx hn false r i)
    let hV (r : Fin (annealingTrials εeff)) (i : Fin (scheduleLen n H A)) : ℕ :=
      (st.2 (annealingBatchIdx hn true r i)).getD (fun _ ↦ 0) (annealingChainIdx hn true r i)
    let ratio := pairedProductRatio n H A β₁ β₂ εeff hW hV
    if β' ≤ β then st.1.2.getD 0 * ratio else st.1.2.getD 0 / ratio
  (RandCCProtocol.ofDet initPhase).seq (((seqCollect B batchProt).withInput).mapOut postMap)

private theorem batchedAnnealingProt_rounds_le {n h : ℕ} (hn : 1 ≤ n)
    {EInfo VInfo 𝒜 : Type} [Fintype EInfo] [Fintype VInfo] [Fintype 𝒜] [DecidableEq 𝒜] [Inhabited 𝒜]
    (S : LocalGibbsSpec n h EInfo VInfo 𝒜) (β β' ε : ℝ) (p : ℝ≥0) (T : ℕ) :
    let H := h * (n + n * n)
    let εeff := if β' ≤ β then ε else ε / 3
    let B := batchCount (annealingSampleCount n H (Fintype.card 𝒜) εeff) n
    (batchedAnnealingProt hn S β β' ε p T).rounds ≤
      S.initProtocol.rounds + B * (T * (40 + 320 * cubeRoot n) + (34 + 256 * cubeRoot n)) := by
  let _ : Inhabited (SimMsg EInfo 𝒜) := ⟨Sum.inl none⟩
  dsimp only
  unfold batchedAnnealingProt
  dsimp only
  rw [RandCCProtocol.rounds_seq, RandCCProtocol.rounds_ofDet, RandCCProtocol.rounds_mapOut,
    RandCCProtocol.rounds_withInput, seqCollect_rounds, CCProtocol.rounds_mapOut,
    CCProtocol.rounds_withInput, CCProtocol.rounds_comapInput]
  have hinit := liftInitProtocol_rounds_le S.initProtocol
    (Sum.inl : S.InitMsg → CountMsg n h S.InitMsg EInfo VInfo 𝒜) countDecInit
  have hbatch : ∀ b : Fin (batchCount (annealingSampleCount n (h * (n + n * n)) (Fintype.card 𝒜)
      (if β' ≤ β then ε else ε / 3)) n),
      ((((((simulateNChainsStep hn (S.mrfSpec (annealingBatchTemp n (h * (n + n * n))
            (Fintype.card 𝒜) (min β β') (max β β') (if β' ≤ β then ε else ε / 3) b)
          (fun _ ↦ p))).iterate T).mapMsg
          (fun m : SimMsg EInfo 𝒜 ↦
            (Sum.inr (Sum.inl m) : CountMsg n h S.InitMsg EInfo VInfo 𝒜))
          (@countDecSim n h S.InitMsg EInfo VInfo 𝒜)).comapInput
          (fun _ (x : SimInput n EInfo VInfo 𝒜 × Option ℝ) ↦ x.1)).seq
        (RandCCProtocol.ofDet ((aggregateHamiltonians hn S).mapMsg
          (fun m : HamMsg n h EInfo 𝒜 ↦
            (Sum.inr (Sum.inr (Sum.inl m)) : CountMsg n h S.InitMsg EInfo VInfo 𝒜))
          (@countDecHam n h S.InitMsg EInfo VInfo 𝒜)))).rounds) =
      T * (40 + 320 * cubeRoot n) + (34 + 256 * cubeRoot n) := by
    intro b
    rw [RandCCProtocol.rounds_seq, RandCCProtocol.rounds_comapInput, RandCCProtocol.rounds_mapMsg,
      RandCCProtocol.rounds_iterate, simulateNChainsStep_rounds, RandCCProtocol.rounds_ofDet,
      CCProtocol.rounds_mapMsg, aggregateHamiltonians_rounds]
  simp_rw [hbatch, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact Nat.add_le_add_right hinit _

private theorem batchedAnnealingProt_correct {n h : ℕ} (hn : 1 ≤ n)
    {EInfo VInfo 𝒜 : Type} [Fintype EInfo] [Fintype VInfo] [Fintype 𝒜] [DecidableEq 𝒜] [Inhabited 𝒜]
    (S : LocalGibbsSpec n h EInfo VInfo 𝒜) {β β' ε : ℝ} {p : ℝ≥0} {T : ℕ}
    (hβ0 : 0 ≤ β) (hβ'0 : 0 ≤ β') (hne : β ≠ β') (hε : 0 < ε) (hε1 : ε ≤ 1) (hp : p ≤ 1)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (edgeInfo : Fin n → Fin n → Option EInfo) (hE : ValidEdgeInfo G edgeInfo)
    (vInfo : Fin n → VInfo)
    (hmix : ∀ (βvec : Fin n → ℝ), (∀ ch, βvec ch ∈ Set.Icc (min β β') (max β β')) →
      ∀ ch : Fin n,
        let spec := S.mrfSpec βvec (fun _ ↦ p)
        let σ₀ := S.initProtocol.run (fun v ↦ (edgeInfo v, vInfo v))
        dist (((distributedMH (spec.toPairwiseMRF edgeInfo hE vInfo ch)
          (spec.toPairwiseMRF_vertexWeight_pos edgeInfo hE vInfo ch) p) ^ T) σ₀)
          ((S.model G edgeInfo hE vInfo).gibbsPMF (βvec ch)) ≤
          1 / (8 * (annealingSampleCount n (h * (n + n * n)) (Fintype.card 𝒜)
            (if β' ≤ β then ε else ε / 3) : ℝ))) :
    (3 / 4 : ℝ) ≤
      (((batchedAnnealingProt hn S β β' ε p T).runPMF
        (fun v ↦ ((edgeInfo v, vInfo v),
          if v.1 = 0 then some ((S.model G edgeInfo hE vInfo).partitionFunction β')
          else none))).toOuterMeasure
        {out | let est := out ⟨0, hn⟩
               let Zβ := (S.model G edgeInfo hE vInfo).partitionFunction β
               (1 - ε) * Zβ ≤ est ∧ est ≤ (1 + ε) * Zβ}).toReal := by
  classical
  let _ : Inhabited (SimMsg EInfo 𝒜) := ⟨Sum.inl none⟩
  set H := h * (n + n * n)
  set A := Fintype.card 𝒜
  set β₁ := min β β'
  set β₂ := max β β'
  set εeff := if β' ≤ β then ε else ε / 3
  set B := batchCount (annealingSampleCount n H A εeff) n
  set M := S.model G edgeInfo hE vInfo
  set σ₀ := S.initProtocol.run (fun v ↦ (edgeInfo v, vInfo v))
  have hβ₁0 : 0 ≤ β₁ := le_min hβ0 hβ'0
  have hβlt : β₁ < β₂ := by
    dsimp only [β₁, β₂]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]; exact hlt
    · rw [min_eq_right hgt.le, max_eq_left hgt.le]; exact hgt
  have hεeff_pos : 0 < εeff := by dsimp only [εeff]; split_ifs <;> linarith
  have hεeff_le : εeff ≤ 1 := by dsimp only [εeff]; split_ifs <;> linarith
  set inp : Fin n → ((Fin n → Option EInfo) × VInfo) × Option ℝ :=
    fun v ↦ ((edgeInfo v, vInfo v), if v.1 = 0 then some (M.partitionFunction β') else none)
  set mid : Fin n → SimInput n EInfo VInfo 𝒜 × Option ℝ :=
    fun v ↦ ((edgeInfo v, vInfo v, fun _ : Fin n ↦ σ₀ v),
      if v.1 = 0 then some (M.partitionFunction β') else none)
  let μ (b : Fin B) (ch : Fin n) : PMF (Fin n → 𝒜) :=
    let spec := S.mrfSpec (annealingBatchTemp n H A β₁ β₂ εeff b) (fun _ ↦ p)
    ((distributedMH (spec.toPairwiseMRF edgeInfo hE vInfo ch)
      (spec.toPairwiseMRF_vertexWeight_pos edgeInfo hE vInfo ch) (spec.actProb ch)) ^ T) σ₀
  have hrunPMF :
      (batchedAnnealingProt hn S β β' ε p T).runPMF inp =
        (pi fun b : Fin B ↦ pi (μ b)).map (fun xs v ↦
          let hams : Fin B → Option (Fin n → ℕ) := fun b ↦
            (aggregateHamiltonians hn S).run
              (fun u ↦ (edgeInfo u, vInfo u, fun ch ↦ xs b ch u)) v
          let hW (r : Fin (annealingTrials εeff)) (i : Fin (scheduleLen n H A)) : ℕ :=
            (hams (annealingBatchIdx hn false r i)).getD (fun _ ↦ 0)
              (annealingChainIdx hn false r i)
          let hV (r : Fin (annealingTrials εeff)) (i : Fin (scheduleLen n H A)) : ℕ :=
            (hams (annealingBatchIdx hn true r i)).getD (fun _ ↦ 0)
              (annealingChainIdx hn true r i)
          let ratio := pairedProductRatio n H A β₁ β₂ εeff hW hV
          if β' ≤ β then (mid v).2.getD 0 * ratio else (mid v).2.getD 0 / ratio) := by
    unfold batchedAnnealingProt
    dsimp only
    rw [RandCCProtocol.runPMF_seq, RandCCProtocol.runPMF_ofDet, PMF.pure_bind]
    have hinitRun :
        (((liftInitProtocol S.initProtocol
            (Sum.inl : S.InitMsg → CountMsg n h S.InitMsg EInfo VInfo 𝒜) countDecInit).comapInput
            (fun _ (x : ((Fin n → Option EInfo) × VInfo) × Option ℝ) ↦ x.1)).withInput.mapOut
          fun _ pair ↦ ((pair.1.1.1, pair.1.1.2, fun _ : Fin n ↦ pair.2), pair.1.2)).run inp =
          mid := by
      rw [CCProtocol.run_mapOut, CCProtocol.run_withInput, CCProtocol.run_comapInput]
      have hlift := liftInitProtocol_run hn S.initProtocol
        (Sum.inl : S.InitMsg → CountMsg n h S.InitMsg EInfo VInfo 𝒜) countDecInit (fun _ ↦ rfl)
        (fun v ↦ (inp v).1)
      funext v
      dsimp only
      rw [hlift]
    rw [hinitRun, RandCCProtocol.runPMF_mapOut, RandCCProtocol.runPMF_withInput]
    have hbatchPMF : ∀ b : Fin B,
        (((((simulateNChainsStep hn (S.mrfSpec (annealingBatchTemp n H A β₁ β₂ εeff b)
              (fun _ ↦ p))).iterate T).mapMsg
            (fun m : SimMsg EInfo 𝒜 ↦
              (Sum.inr (Sum.inl m) : CountMsg n h S.InitMsg EInfo VInfo 𝒜))
            (@countDecSim n h S.InitMsg EInfo VInfo 𝒜)).comapInput
            (fun _ (x : SimInput n EInfo VInfo 𝒜 × Option ℝ) ↦ x.1)).seq
          (RandCCProtocol.ofDet ((aggregateHamiltonians hn S).mapMsg
            (fun m : HamMsg n h EInfo 𝒜 ↦
              (Sum.inr (Sum.inr (Sum.inl m)) : CountMsg n h S.InitMsg EInfo VInfo 𝒜))
            (@countDecHam n h S.InitMsg EInfo VInfo 𝒜)))).runPMF mid =
        (pi (μ b)).map (fun X' ↦
          (aggregateHamiltonians hn S).run (fun u ↦ (edgeInfo u, vInfo u, fun ch ↦ X' ch u))) := by
      intro b
      rw [RandCCProtocol.runPMF_seq, RandCCProtocol.runPMF_comapInput,
        RandCCProtocol.runPMF_mapMsg _ _ _ (fun _ ↦ rfl)]
      have hsim := simulateNChainsSteps_runPMF hn
        (S.mrfSpec (annealingBatchTemp n H A β₁ β₂ εeff b) (fun _ ↦ p))
        G edgeInfo hE vInfo (fun _ ↦ σ₀) T
      have hmid1 : (fun v : Fin n ↦ (mid v).1) = fun u ↦ (edgeInfo u, vInfo u, fun _ ↦ σ₀ u) := rfl
      rw [hmid1, hsim, PMF.bind_map]
      have hdet : ∀ X' : Fin n → Fin n → 𝒜,
          (RandCCProtocol.ofDet ((aggregateHamiltonians hn S).mapMsg
            (fun m : HamMsg n h EInfo 𝒜 ↦
              (Sum.inr (Sum.inr (Sum.inl m)) : CountMsg n h S.InitMsg EInfo VInfo 𝒜))
            (@countDecHam n h S.InitMsg EInfo VInfo 𝒜))).runPMF
            (fun u ↦ (edgeInfo u, vInfo u, fun ch ↦ X' ch u)) =
          PMF.pure ((aggregateHamiltonians hn S).run
            (fun u ↦ (edgeInfo u, vInfo u, fun ch ↦ X' ch u))) := by
        intro X'
        rw [RandCCProtocol.runPMF_ofDet, CCProtocol.run_mapMsg _ _ _ (fun _ ↦ rfl)]
      have hfn :
          ((RandCCProtocol.ofDet ((aggregateHamiltonians hn S).mapMsg
              (fun m : HamMsg n h EInfo 𝒜 ↦
                (Sum.inr (Sum.inr (Sum.inl m)) : CountMsg n h S.InitMsg EInfo VInfo 𝒜))
              (@countDecHam n h S.InitMsg EInfo VInfo 𝒜))).runPMF ∘
            fun (X' : Fin n → Fin n → 𝒜) u ↦ (edgeInfo u, vInfo u, fun ch ↦ X' ch u)) =
          PMF.pure ∘ fun X' ↦ (aggregateHamiltonians hn S).run
            (fun u ↦ (edgeInfo u, vInfo u, fun ch ↦ X' ch u)) :=
        funext hdet
      rw [hfn]
      exact PMF.bind_pure_comp _ _
    rw [seqCollect_runPMF_of_map B _ mid (fun b ↦ pi (μ b))
      (fun _ X' ↦ (aggregateHamiltonians hn S).run
        (fun u ↦ (edgeInfo u, vInfo u, fun ch ↦ X' ch u))) hbatchPMF,
      PMF.map_comp, PMF.map_comp]
    rfl
  let M' := tightenMaxEnergy M H (fun σ _ ↦ localGibbs_hamiltonian_le S G edgeInfo hE vInfo σ)
  let δ : ℝ := 1 / (8 * (annealingSampleCount n H A εeff : ℝ))
  have hδ0 : 0 ≤ δ := by positivity
  have hcard : (M'.states.card : ℝ) ≤ (max (A : ℝ) 2) ^ n := by
    rw [tightenMaxEnergy_states]
    have h1 : M.states.card ≤ Fintype.card (Fin n → 𝒜) := Finset.card_le_univ _
    have h2 : Fintype.card (Fin n → 𝒜) = A ^ n := by simp [A]
    calc
      (M.states.card : ℝ) ≤ ((A ^ n : ℕ) : ℝ) := by exact_mod_cast (h2 ▸ h1)
      _ = (A : ℝ) ^ n := by push_cast; rfl
      _ ≤ (max (A : ℝ) 2) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg A) (le_max_left _ _) n
  have hdist_all : ∀ (b : Fin B) (ch : Fin n),
      dist (μ b ch) (M'.gibbsPMF (annealingBatchTemp n H A β₁ β₂ εeff b ch)) ≤ δ := by
    intro b ch
    rw [tightenMaxEnergy_gibbsPMF]
    have hact : (S.mrfSpec (annealingBatchTemp n H A β₁ β₂ εeff b) (fun _ ↦ p)).actProb ch = p :=
      S.mrfSpec_actProb _ (fun _ ↦ p) (fun _ ↦ hp) ch
    have htemp : ∀ c : Fin n,
        annealingBatchTemp n H A β₁ β₂ εeff b c ∈ Set.Icc β₁ β₂ :=
      fun c ↦ annealingBatchTemp_mem_Icc n H A hβlt.le εeff b c
    simpa only [μ, hact] using hmix (annealingBatchTemp n H A β₁ β₂ εeff b) htemp ch
  have hνW : ∀ (r : Fin (annealingTrials εeff)) (i : Fin (scheduleLen n H A)),
      dist (μ (annealingBatchIdx hn false r i) (annealingChainIdx hn false r i))
        (M'.gibbsPMF (scheduleTemp n H A β₁ β₂ i.castSucc)) ≤ δ := by
    intro r i
    rw [← annealingBatchTemp_false hn β₁ β₂ εeff r i]
    exact hdist_all _ _
  have hνV : ∀ (r : Fin (annealingTrials εeff)) (i : Fin (scheduleLen n H A)),
      dist (μ (annealingBatchIdx hn true r i) (annealingChainIdx hn true r i))
        (M'.gibbsPMF (scheduleTemp n H A β₁ β₂ i.succ)) ≤ δ := by
    intro r i
    rw [← annealingBatchTemp_true hn β₁ β₂ εeff r i]
    exact hdist_all _ _
  have hδk : (annealingSampleCount n H A εeff : ℝ) * δ ≤ 1 / 8 := by
    have hpos : (0 : ℝ) < (annealingSampleCount n H A εeff : ℝ) := by
      exact_mod_cast annealingSampleCount_pos n H A hεeff_pos
    dsimp only [δ]
    field_simp
    exact le_rfl
  have hanneal := simulatedAnnealingTheorem_approx M' hβ₁0 hβlt hεeff_pos hεeff_le hδ0 hcard
    (le_of_eq (tightenMaxEnergy_maxEnergy M H _))
    (fun r i ↦ μ (annealingBatchIdx hn false r i) (annealingChainIdx hn false r i))
    (fun r i ↦ μ (annealingBatchIdx hn true r i) (annealingChainIdx hn true r i))
    hνW hνV hδk
  set goodRatio :
      Set ((Fin (annealingTrials εeff) → Fin (scheduleLen n H A) → Fin n → 𝒜) ×
        (Fin (annealingTrials εeff) → Fin (scheduleLen n H A) → Fin n → 𝒜)) :=
    {q | let est := pairedProductRatio n H A β₁ β₂ εeff
          (fun r i ↦ M'.hamiltonian (q.1 r i)) (fun r i ↦ M'.hamiltonian (q.2 r i))
         (1 - εeff) * (M'.partitionFunction β₂ / M'.partitionFunction β₁) ≤ est ∧
         est ≤ (1 + εeff) * (M'.partitionFunction β₂ / M'.partitionFunction β₁)}
  set goodOut : Set (Fin n → ℝ) :=
    {out | let est := out ⟨0, hn⟩
           (1 - ε) * M.partitionFunction β ≤ est ∧ est ≤ (1 + ε) * M.partitionFunction β}
  rw [hrunPMF, PMF.toOuterMeasure_map_apply]
  have hsub :
      (extractWV hn (h := H) (A := A) (ε := εeff) ⁻¹' goodRatio) ⊆
        (fun xs v ↦
          let hams : Fin B → Option (Fin n → ℕ) := fun b ↦
            (aggregateHamiltonians hn S).run
              (fun u ↦ (edgeInfo u, vInfo u, fun ch ↦ xs b ch u)) v
          let hW (r : Fin (annealingTrials εeff)) (i : Fin (scheduleLen n H A)) : ℕ :=
            (hams (annealingBatchIdx hn false r i)).getD (fun _ ↦ 0)
              (annealingChainIdx hn false r i)
          let hV (r : Fin (annealingTrials εeff)) (i : Fin (scheduleLen n H A)) : ℕ :=
            (hams (annealingBatchIdx hn true r i)).getD (fun _ ↦ 0)
              (annealingChainIdx hn true r i)
          let ratio := pairedProductRatio n H A β₁ β₂ εeff hW hV
          if β' ≤ β then (mid v).2.getD 0 * ratio else (mid v).2.getD 0 / ratio) ⁻¹' goodOut := by
    intro xs hxs
    rcases hxs with ⟨hlo, hhi⟩
    rw [tightenMaxEnergy_partitionFunction, tightenMaxEnergy_partitionFunction] at hlo hhi
    have hagg : ∀ b : Fin B,
        (aggregateHamiltonians hn S).run
          (fun u ↦ (edgeInfo u, vInfo u, fun ch ↦ xs b ch u)) ⟨0, hn⟩ =
          some (fun ch : Fin n ↦ M.hamiltonian (xs b ch)) :=
      fun b ↦ aggregateHamiltonians_correct hn S G edgeInfo hE vInfo (xs b)
    have hW_eq :
        (fun r i ↦
          ((aggregateHamiltonians hn S).run
            (fun u ↦ (edgeInfo u, vInfo u, fun ch ↦ xs (annealingBatchIdx hn false r i) ch u))
            ⟨0, hn⟩).getD (fun _ ↦ 0) (annealingChainIdx hn false r i)) =
        fun r i ↦ M'.hamiltonian ((extractWV hn (h := H) (A := A) (ε := εeff) xs).1 r i) := by
      funext r i
      rw [hagg, tightenMaxEnergy_hamiltonian, extractWV_fst]
      rfl
    have hV_eq :
        (fun r i ↦
          ((aggregateHamiltonians hn S).run
            (fun u ↦ (edgeInfo u, vInfo u, fun ch ↦ xs (annealingBatchIdx hn true r i) ch u))
            ⟨0, hn⟩).getD (fun _ ↦ 0) (annealingChainIdx hn true r i)) =
        fun r i ↦ M'.hamiltonian ((extractWV hn (h := H) (A := A) (ε := εeff) xs).2 r i) := by
      funext r i
      rw [hagg, tightenMaxEnergy_hamiltonian, extractWV_snd]
      rfl
    change let est :=
        let hams : Fin B → Option (Fin n → ℕ) := fun b ↦
          (aggregateHamiltonians hn S).run
            (fun u ↦ (edgeInfo u, vInfo u, fun ch ↦ xs b ch u)) ⟨0, hn⟩
        let hW (r : Fin (annealingTrials εeff)) (i : Fin (scheduleLen n H A)) : ℕ :=
          (hams (annealingBatchIdx hn false r i)).getD (fun _ ↦ 0)
            (annealingChainIdx hn false r i)
        let hV (r : Fin (annealingTrials εeff)) (i : Fin (scheduleLen n H A)) : ℕ :=
          (hams (annealingBatchIdx hn true r i)).getD (fun _ ↦ 0)
            (annealingChainIdx hn true r i)
        let ratio := pairedProductRatio n H A β₁ β₂ εeff hW hV
        if β' ≤ β then (mid ⟨0, hn⟩).2.getD 0 * ratio else (mid ⟨0, hn⟩).2.getD 0 / ratio
      (1 - ε) * M.partitionFunction β ≤ est ∧ est ≤ (1 + ε) * M.partitionFunction β
    dsimp only
    rw [hW_eq, hV_eq]
    have hmid0 : (mid ⟨0, hn⟩).2.getD 0 = M.partitionFunction β' := by simp [mid]
    rw [hmid0]
    set ratio := pairedProductRatio n H A β₁ β₂ εeff
      (fun r i ↦ M'.hamiltonian ((extractWV hn (h := H) (A := A) (ε := εeff) xs).1 r i))
      (fun r i ↦ M'.hamiltonian ((extractWV hn (h := H) (A := A) (ε := εeff) xs).2 r i))
    have hZβpos : 0 < M.partitionFunction β := M.partitionFunction_pos β
    have hZβ'pos : 0 < M.partitionFunction β' := M.partitionFunction_pos β'
    by_cases hle : β' ≤ β
    · rw [ite_eq_left hle]
      have hβ₁_eq : β₁ = β' := min_eq_right hle
      have hβ₂_eq : β₂ = β := max_eq_left hle
      have hε_eq : εeff = ε := ite_eq_left hle
      rw [hβ₁_eq, hβ₂_eq, hε_eq] at hlo hhi
      constructor
      · have h1 := mul_le_mul_of_nonneg_left hlo hZβ'pos.le
        have h2 : M.partitionFunction β' *
            ((1 - ε) * (M.partitionFunction β / M.partitionFunction β')) =
            (1 - ε) * M.partitionFunction β := by field_simp
        linarith
      · have h1 := mul_le_mul_of_nonneg_left hhi hZβ'pos.le
        have h2 : M.partitionFunction β' *
            ((1 + ε) * (M.partitionFunction β / M.partitionFunction β')) =
            (1 + ε) * M.partitionFunction β := by field_simp
        linarith
    · rw [ite_eq_right hle]
      have hlt : β < β' := lt_of_not_ge hle
      have hβ₁_eq : β₁ = β := min_eq_left hlt.le
      have hβ₂_eq : β₂ = β' := max_eq_right hlt.le
      have hε_eq : εeff = ε / 3 := ite_eq_right hle
      rw [hβ₁_eq, hβ₂_eq, hε_eq] at hlo hhi
      have hratio_pos : 0 < ratio := by
        have hpos1 : 0 < (1 - ε / 3) * (M.partitionFunction β' / M.partitionFunction β) :=
          mul_pos (by linarith) (div_pos hZβ'pos hZβpos)
        linarith
      constructor
      · rw [le_div_iff₀ hratio_pos]
        have h1 : (1 - ε) * (1 + ε / 3) ≤ 1 := by nlinarith
        have h2 : (1 - ε) * M.partitionFunction β * ratio ≤
            (1 - ε) * M.partitionFunction β *
              ((1 + ε / 3) * (M.partitionFunction β' / M.partitionFunction β)) :=
          mul_le_mul_of_nonneg_left hhi (mul_nonneg (by linarith) hZβpos.le)
        have h3 : (1 - ε) * M.partitionFunction β *
            ((1 + ε / 3) * (M.partitionFunction β' / M.partitionFunction β)) =
            ((1 - ε) * (1 + ε / 3)) * M.partitionFunction β' := by field_simp
        nlinarith
      · rw [div_le_iff₀ hratio_pos]
        have h1 : 1 ≤ (1 + ε) * (1 - ε / 3) := by nlinarith
        have h2 : (1 + ε) * M.partitionFunction β *
            ((1 - ε / 3) * (M.partitionFunction β' / M.partitionFunction β)) ≤
            (1 + ε) * M.partitionFunction β * ratio :=
          mul_le_mul_of_nonneg_left hlo (mul_nonneg (by linarith) hZβpos.le)
        have h3 : (1 + ε) * M.partitionFunction β *
            ((1 - ε / 3) * (M.partitionFunction β' / M.partitionFunction β)) =
            ((1 + ε) * (1 - ε / 3)) * M.partitionFunction β' := by field_simp
        nlinarith
  have hmono :
      ((pi fun b ↦ pi (μ b)).toOuterMeasure
        (extractWV hn (h := H) (A := A) (ε := εeff) ⁻¹' goodRatio)).toReal ≤
      ((pi fun b ↦ pi (μ b)).toOuterMeasure
        ((fun xs v ↦
          let hams : Fin B → Option (Fin n → ℕ) := fun b ↦
            (aggregateHamiltonians hn S).run
              (fun u ↦ (edgeInfo u, vInfo u, fun ch ↦ xs b ch u)) v
          let hW (r : Fin (annealingTrials εeff)) (i : Fin (scheduleLen n H A)) : ℕ :=
            (hams (annealingBatchIdx hn false r i)).getD (fun _ ↦ 0)
              (annealingChainIdx hn false r i)
          let hV (r : Fin (annealingTrials εeff)) (i : Fin (scheduleLen n H A)) : ℕ :=
            (hams (annealingBatchIdx hn true r i)).getD (fun _ ↦ 0)
              (annealingChainIdx hn true r i)
          let ratio := pairedProductRatio n H A β₁ β₂ εeff hW hV
          if β' ≤ β then (mid v).2.getD 0 * ratio
          else (mid v).2.getD 0 / ratio) ⁻¹' goodOut)).toReal :=
    ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((pi fun b ↦ pi (μ b)).toOuterMeasure.mono hsub)
  have heq_joint :
      (pi fun b ↦ pi (μ b)).toOuterMeasure
        (extractWV hn (h := H) (A := A) (ε := εeff) ⁻¹' goodRatio) =
      (((pi fun r ↦ pi fun i ↦
          μ (annealingBatchIdx hn false r i) (annealingChainIdx hn false r i)).bind
        fun xW ↦ (pi fun r ↦ pi fun i ↦ μ (annealingBatchIdx hn true r i)
          (annealingChainIdx hn true r i)).map (xW, ·)).toOuterMeasure goodRatio) := by
    rw [← PMF.toOuterMeasure_map_apply, pi_map_extractWV hn μ]
  rw [heq_joint] at hmono
  exact hanneal.trans hmono

/-- Pure real-arithmetic round bound for Case 2 (`1 / √n < ε ≤ 1`) of `localGibbsCounting`. -/
private theorem localGibbsCounting_round_bound {n h A tMix : ℕ} (hn : 1 ≤ n)
    {ε εeff : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hε_gt : 1 / Real.sqrt (n : ℝ) < ε)
    (hεeff_ge : ε / 3 ≤ εeff) (hεeff_le : εeff ≤ 1) :
    let H := h * (n + n * n)
    let k := annealingSampleCount n H A εeff
    let B := batchCount k n
    let T := ⌈Real.logb 2 (8 * (k : ℝ))⌉₊ * tMix
    ((B * (T * (40 + 320 * cubeRoot n) + (34 + 256 * cubeRoot n)) : ℕ) : ℝ) ≤
      (150000000000 : ℝ) * ((tMix : ℝ) + 1) *
        (Real.log ((max n 2 : ℝ) * (max h 1 : ℝ) * (max A 2 : ℝ))) ^ 3 *
        (n : ℝ) ^ ((1 : ℝ) / 3) / ε ^ 2 := by
  intro H k B T
  have hεeff_pos : 0 < εeff := by linarith
  set M : ℝ := (max n 2 : ℝ) * (max h 1 : ℝ) * (max A 2 : ℝ)
  set Mlog : ℝ := Real.log M
  have hn2 : (2 : ℝ) ≤ (max n 2 : ℝ) := by exact_mod_cast le_max_right n 2
  have hh1 : (1 : ℝ) ≤ (max h 1 : ℝ) := by exact_mod_cast le_max_right h 1
  have hA2 : (2 : ℝ) ≤ (max A 2 : ℝ) := by exact_mod_cast le_max_right A 2
  have hM4 : (4 : ℝ) ≤ M := by
    have h12 : (2 : ℝ) ≤ (max n 2 : ℝ) * (max h 1 : ℝ) := by nlinarith
    nlinarith
  have hMpos : 0 < M := by linarith
  have hMlog1 : 1 ≤ Mlog := by
    have hexp : Real.exp 1 ≤ M := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Mlog := Real.log_le_log (Real.exp_pos 1) hexp
  have hMlog0 : 0 ≤ Mlog := by linarith
  have hn13 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simpa using Real.rpow_le_rpow zero_le_one hnR (by positivity : (0 : ℝ) ≤ 1 / 3)
  have hMH : (max n 2 : ℝ) * (max H 1 : ℝ) * (max A 2 : ℝ) ≤ M ^ 4 := by
    have hHle : (max H 1 : ℝ) ≤ 2 * (max n 2 : ℝ) ^ 2 * (max h 1 : ℝ) := by
      refine max_le ?_ ?_
      · have hnle : (n : ℝ) ≤ (max n 2 : ℝ) := by exact_mod_cast le_max_left n 2
        have hhle : (h : ℝ) ≤ (max h 1 : ℝ) := by exact_mod_cast le_max_left h 1
        have hHcast : (H : ℝ) = (h : ℝ) * ((n : ℝ) + (n : ℝ) * (n : ℝ)) := by
          dsimp only [H]; push_cast; ring
        rw [hHcast]
        have hnn : (n : ℝ) + (n : ℝ) * (n : ℝ) ≤ 2 * (max n 2 : ℝ) ^ 2 := by nlinarith
        exact (mul_le_mul hhle hnn (by positivity) (by positivity)).trans (by linarith)
      · nlinarith
    have h1 : (max n 2 : ℝ) * (max H 1 : ℝ) * (max A 2 : ℝ) ≤
        2 * (max n 2 : ℝ) ^ 3 * (max h 1 : ℝ) * (max A 2 : ℝ) := by
      have ha := mul_le_mul_of_nonneg_left hHle (by positivity : (0 : ℝ) ≤ (max n 2 : ℝ))
      have hb := mul_le_mul_of_nonneg_right ha (by positivity : (0 : ℝ) ≤ (max A 2 : ℝ))
      linarith
    have hleM : (max n 2 : ℝ) ≤ M := by
      have h12 : (1 : ℝ) ≤ (max h 1 : ℝ) * (max A 2 : ℝ) := by nlinarith
      have hMeq : M = (max n 2 : ℝ) * ((max h 1 : ℝ) * (max A 2 : ℝ)) := by ring
      nlinarith
    have h2 : (max n 2 : ℝ) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) hleM 2
    have h3 : 2 * (max n 2 : ℝ) ^ 3 * (max h 1 : ℝ) * (max A 2 : ℝ) =
        2 * (max n 2 : ℝ) ^ 2 * M := by dsimp only [M]; ring
    have h4 : 2 * (max n 2 : ℝ) ^ 2 * M ≤ 2 * M ^ 2 * M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) hMpos.le
    have h5 : 2 * M ^ 2 * M ≤ M ^ 4 := by
      have hmul := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ M by linarith)
        (by positivity : (0 : ℝ) ≤ M ^ 3)
      linarith
    linarith
  have hlogMH_sq : (Real.log ((max n 2 : ℝ) * (max H 1 : ℝ) * (max A 2 : ℝ))) ^ 2 ≤
      16 * Mlog ^ 2 := by
    have hMH_ge1 : (1 : ℝ) ≤ (max n 2 : ℝ) * (max H 1 : ℝ) * (max A 2 : ℝ) := by
      have hH1 : (1 : ℝ) ≤ (max H 1 : ℝ) := by exact_mod_cast le_max_right H 1
      have h12 : (2 : ℝ) ≤ (max n 2 : ℝ) * (max H 1 : ℝ) := by nlinarith
      nlinarith
    have hlogMH : Real.log ((max n 2 : ℝ) * (max H 1 : ℝ) * (max A 2 : ℝ)) ≤ 4 * Mlog := by
      calc
        Real.log ((max n 2 : ℝ) * (max H 1 : ℝ) * (max A 2 : ℝ))
          ≤ Real.log (M ^ 4) := Real.log_le_log (by linarith only [hMH_ge1]) hMH
        _ = 4 * Mlog := by rw [Real.log_pow]; norm_num; rfl
    have hsq := pow_le_pow_left₀ (Real.log_nonneg hMH_ge1) hlogMH 2
    linarith only [hsq]
  have hk_le : (k : ℝ) ≤ 11212128 * (n : ℝ) * Mlog ^ 2 / ε ^ 2 := by
    have hbase := annealingSampleCount_le hn H A hεeff_pos hεeff_le
    have hdiv : 1 / εeff ^ 2 ≤ 9 / ε ^ 2 := by
      have hsq : (ε / 3) ^ 2 ≤ εeff ^ 2 := pow_le_pow_left₀ (by positivity) hεeff_ge 2
      have hinv := one_div_le_one_div_of_le (by positivity : 0 < (ε / 3) ^ 2) hsq
      have heq : 1 / (ε / 3) ^ 2 = 9 / ε ^ 2 := by field_simp; ring
      linarith only [hinv, heq]
    have hleft :
        77862 * (n : ℝ) * (Real.log ((max n 2 : ℝ) * (max H 1 : ℝ) * (max A 2 : ℝ))) ^ 2 ≤
          77862 * (n : ℝ) * (16 * Mlog ^ 2) :=
      mul_le_mul_of_nonneg_left hlogMH_sq (by positivity)
    have hmul := mul_le_mul hleft hdiv (by positivity) (by positivity)
    rw [mul_one_div] at hmul
    have hring : 77862 * (n : ℝ) * (16 * Mlog ^ 2) * (9 / ε ^ 2) =
        11212128 * (n : ℝ) * Mlog ^ 2 / ε ^ 2 := by ring
    linarith only [hbase, hmul, hring]
  have hB_le : (B : ℝ) ≤ 11212129 * Mlog ^ 2 / ε ^ 2 := by
    have h1 := batchCount_le_div_add_one k hn
    have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hdiv_k : (k : ℝ) / (n : ℝ) ≤ 11212128 * Mlog ^ 2 / ε ^ 2 := by
      rw [div_le_iff₀ hnPos]
      have hring : 11212128 * Mlog ^ 2 / ε ^ 2 * (n : ℝ) =
          11212128 * (n : ℝ) * Mlog ^ 2 / ε ^ 2 := by ring
      linarith only [hk_le, hring]
    have hone : (1 : ℝ) ≤ Mlog ^ 2 / ε ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hε)]
      have hM2 : 1 ≤ Mlog ^ 2 := one_le_pow₀ hMlog1
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith only [hε, hε1]
      linarith only [hM2, hε2]
    have hring : 11212128 * Mlog ^ 2 / ε ^ 2 + Mlog ^ 2 / ε ^ 2 =
        11212129 * Mlog ^ 2 / ε ^ 2 := by ring
    linarith only [h1, hdiv_k, hone, hring]
  have hinv_eps_lt : 1 / ε ^ 2 < (n : ℝ) := by
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsqrtPos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
    have h1 : 1 < ε * Real.sqrt (n : ℝ) := (div_lt_iff₀ hsqrtPos).mp hε_gt
    have h2 : 1 ^ 2 < (ε * Real.sqrt (n : ℝ)) ^ 2 := by nlinarith only [h1]
    have h3 : (ε * Real.sqrt (n : ℝ)) ^ 2 = ε ^ 2 * (n : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hnpos.le]
    rw [div_lt_iff₀ (sq_pos_of_pos hε)]
    nlinarith only [h2, h3]
  have hceil_le : (⌈Real.logb 2 (8 * (k : ℝ))⌉₊ : ℝ) ≤ 36 * Mlog := by
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast annealingSampleCount_pos n H A hεeff_pos
    have hlogM_le_M : Mlog ≤ M := (Real.log_le_sub_one_of_pos hMpos).trans (by linarith only)
    have hn_le_M : (n : ℝ) ≤ M := by
      have hnle : (n : ℝ) ≤ (max n 2 : ℝ) := by exact_mod_cast le_max_left n 2
      have h12 : (1 : ℝ) ≤ (max h 1 : ℝ) * (max A 2 : ℝ) := by nlinarith only [hh1, hA2]
      have hMeq : M = (max n 2 : ℝ) * ((max h 1 : ℝ) * (max A 2 : ℝ)) := by ring
      nlinarith only [hnle, hn2, h12, hMeq]
    have h8k_le : 8 * (k : ℝ) ≤ (2 : ℝ) ^ (27 : ℕ) * M ^ 4 := by
      have h1 : 8 * (k : ℝ) ≤ 8 * (11212128 * (n : ℝ) * Mlog ^ 2 / ε ^ 2) := by
        linarith only [hk_le]
      have h2 : 11212128 * (n : ℝ) * Mlog ^ 2 / ε ^ 2 ≤
          11212128 * (n : ℝ) * Mlog ^ 2 * (n : ℝ) := by
        rw [div_eq_mul_inv, ← one_div]
        exact mul_le_mul_of_nonneg_left hinv_eps_lt.le (by positivity)
      have h3 : (n : ℝ) * Mlog ^ 2 * (n : ℝ) ≤ M ^ 4 := by
        have hsq1 : Mlog ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hMlog0 hlogM_le_M 2
        have hnn : (n : ℝ) * (n : ℝ) ≤ M * M :=
          mul_le_mul hn_le_M hn_le_M (Nat.cast_nonneg _) hMpos.le
        have hm := mul_le_mul hnn hsq1 (by positivity) (by positivity)
        have hMeq4 : M * M * M ^ 2 = M ^ 4 := by ring
        linarith only [hm, hMeq4]
      have h4 : (8 : ℝ) * 11212128 * M ^ 4 ≤ (2 : ℝ) ^ (27 : ℕ) * M ^ 4 :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      linarith only [h1, h2, h3, h4]
    have hlog_8k : Real.log (8 * (k : ℝ)) ≤ 27 * Real.log 2 + 4 * Mlog := by
      calc
        Real.log (8 * (k : ℝ)) ≤ Real.log ((2 : ℝ) ^ (27 : ℕ) * M ^ 4) :=
          Real.log_le_log (by positivity) h8k_le
        _ = Real.log ((2 : ℝ) ^ (27 : ℕ)) + Real.log (M ^ 4) :=
          Real.log_mul (by positivity) (by positivity)
        _ = 27 * Real.log 2 + 4 * Mlog := by rw [Real.log_pow, Real.log_pow]; norm_num; rfl
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hlogb_le : Real.logb 2 (8 * (k : ℝ)) ≤ 35 * Mlog := by
      rw [Real.logb, div_le_iff₀ hlog2_pos]
      have hdiv4 : 4 * Mlog ≤ 8 * Mlog * Real.log 2 := by nlinarith only [hMlog0, hlog2_half]
      have h27 : 27 * Real.log 2 ≤ 27 * Mlog * Real.log 2 := by
        nlinarith only [hMlog1, hlog2_pos]
      linarith only [hlog_8k, hdiv4, h27]
    by_cases hnonneg : 0 ≤ Real.logb 2 (8 * (k : ℝ))
    · linarith only [(Nat.ceil_lt_add_one hnonneg).le, hlogb_le, hMlog1]
    · rw [Nat.ceil_eq_zero.mpr (le_of_not_ge hnonneg), Nat.cast_zero]; linarith only [hMlog1]
  have hT_le : (T : ℝ) ≤ 36 * Mlog * (tMix : ℝ) := by
    dsimp only [T]; push_cast; exact mul_le_mul_of_nonneg_right hceil_le (Nat.cast_nonneg _)
  have hbatch_rounds :
      ((T * (40 + 320 * cubeRoot n) + (34 + 256 * cubeRoot n) : ℕ) : ℝ) ≤
        13000 * ((tMix : ℝ) + 1) * Mlog * (n : ℝ) ^ ((1 : ℝ) / 3) := by
    push_cast
    have hcr := cubeRoot_le_rpow n
    have h1 : 40 + 320 * (cubeRoot n : ℝ) ≤ 360 * (n : ℝ) ^ ((1 : ℝ) / 3) := by
      linarith only [hn13, hcr]
    have h2 : 34 + 256 * (cubeRoot n : ℝ) ≤ 290 * (n : ℝ) ^ ((1 : ℝ) / 3) := by
      linarith only [hn13, hcr]
    have h3 : (T : ℝ) * (40 + 320 * (cubeRoot n : ℝ)) ≤
        (36 * Mlog * (tMix : ℝ)) * (360 * (n : ℝ) ^ ((1 : ℝ) / 3)) :=
      mul_le_mul hT_le h1 (by positivity) (by positivity)
    have h4 : 290 * (n : ℝ) ^ ((1 : ℝ) / 3) ≤ 13000 * Mlog * (n : ℝ) ^ ((1 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_right (by linarith only [hMlog1]) (by positivity)
    have h5 : (36 * Mlog * (tMix : ℝ)) * (360 * (n : ℝ) ^ ((1 : ℝ) / 3)) ≤
        13000 * (tMix : ℝ) * Mlog * (n : ℝ) ^ ((1 : ℝ) / 3) := by
      have hfac : 0 ≤ (tMix : ℝ) * Mlog * (n : ℝ) ^ ((1 : ℝ) / 3) := by positivity
      have hring : (36 * Mlog * (tMix : ℝ)) * (360 * (n : ℝ) ^ ((1 : ℝ) / 3)) =
          12960 * ((tMix : ℝ) * Mlog * (n : ℝ) ^ ((1 : ℝ) / 3)) := by ring
      have hring2 : 13000 * (tMix : ℝ) * Mlog * (n : ℝ) ^ ((1 : ℝ) / 3) =
          13000 * ((tMix : ℝ) * Mlog * (n : ℝ) ^ ((1 : ℝ) / 3)) := by ring
      linarith only [hfac, hring, hring2]
    have hring3 :
        13000 * (tMix : ℝ) * Mlog * (n : ℝ) ^ ((1 : ℝ) / 3) +
            13000 * Mlog * (n : ℝ) ^ ((1 : ℝ) / 3) =
          13000 * ((tMix : ℝ) + 1) * Mlog * (n : ℝ) ^ ((1 : ℝ) / 3) := by ring
    linarith only [h2, h3, h4, h5, hring3]
  have hcast :
      ((B * (T * (40 + 320 * cubeRoot n) + (34 + 256 * cubeRoot n)) : ℕ) : ℝ) =
        (B : ℝ) * ((T * (40 + 320 * cubeRoot n) + (34 + 256 * cubeRoot n) : ℕ) : ℝ) := by
    push_cast; rfl
  rw [hcast]
  have hprod := mul_le_mul hB_le hbatch_rounds (Nat.cast_nonneg _) (by positivity)
  have hring :
      (11212129 * Mlog ^ 2 / ε ^ 2) *
          (13000 * ((tMix : ℝ) + 1) * Mlog * (n : ℝ) ^ ((1 : ℝ) / 3)) =
        145757677000 * (((tMix : ℝ) + 1) * Mlog ^ 3 * (n : ℝ) ^ ((1 : ℝ) / 3) / ε ^ 2) := by
    ring
  have hring2 :
      (150000000000 : ℝ) * ((tMix : ℝ) + 1) * Mlog ^ 3 * (n : ℝ) ^ ((1 : ℝ) / 3) / ε ^ 2 =
        150000000000 * (((tMix : ℝ) + 1) * Mlog ^ 3 * (n : ℝ) ^ ((1 : ℝ) / 3) / ε ^ 2) := by
    ring
  have hfac : 0 ≤ ((tMix : ℝ) + 1) * Mlog ^ 3 * (n : ℝ) ^ ((1 : ℝ) / 3) / ε ^ 2 := by positivity
  linarith only [hprod, hring, hring2, hfac]

/-- **Corollary 1 (`localGibbsCounting`, Section 3.2, line 251)**:
For any local Gibbs distribution `S` on `n ≥ 1` vertices with subfunction bound `h`, any
inverse temperatures `β, β' ≥ 0`, any multiplicative error `0 < ε ≤ 1`, any activation
probability `p ≤ 1`, and any `1 / 4`-TV mixing time bound `tMix : ℕ`, there is a randomized
Congested Clique protocol `P` over message alphabet `CountMsg n h S.InitMsg EInfo VInfo 𝒜` running
in `S.initProtocol.rounds + O((tMix + 1) · (log(n · h · |𝒜|))^3 · n^{1/3} / ε²)` rounds that,
given `Z(β')` at machine `0`, outputs an `ε`-multiplicative approximation of `Z(β)` at machine `0`
with probability at least `3 / 4` on every graph `G` whose Distributed Metropolis-Hastings chain
mixes within `tMix` steps on `[min β β', max β β']`. -/
theorem localGibbsCounting {n h : ℕ} (hn : 1 ≤ n)
    {EInfo VInfo 𝒜 : Type} [Finite EInfo] [Finite VInfo] [Fintype 𝒜] [DecidableEq 𝒜]
    (S : LocalGibbsSpec n h EInfo VInfo 𝒜)
    {β β' ε : ℝ} (hβ : 0 ≤ β) (hβ' : 0 ≤ β') (hε : 0 < ε) (hε1 : ε ≤ 1)
    {p : ℝ≥0} (hp : p ≤ 1) (tMix : ℕ) :
    ∃ P : RandCCProtocol.{0, 0, 0, 0, 0} n
      (fun _ ↦ ((Fin n → Option EInfo) × VInfo) × Option ℝ)
      (CountMsg n h S.InitMsg EInfo VInfo 𝒜) (fun _ ↦ ℝ),
      (P.rounds : ℝ) ≤ (S.initProtocol.rounds : ℝ) +
        (150000000000 : ℝ) * ((tMix : ℝ) + 1) *
          (Real.log ((max n 2 : ℝ) * (max h 1 : ℝ) * (max (Fintype.card 𝒜) 2 : ℝ))) ^ 3 *
          (n : ℝ) ^ ((1 : ℝ) / 3) / ε ^ 2 ∧
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
        (edgeInfo : Fin n → Fin n → Option EInfo) (hE : ValidEdgeInfo G edgeInfo)
        (vInfo : Fin n → VInfo),
        (∀ (βvec : Fin n → ℝ), (∀ ch, βvec ch ∈ Set.Icc (min β β') (max β β')) →
          ∀ ch : Fin n,
            let spec := S.mrfSpec βvec (fun _ ↦ p)
            (distributedMH (spec.toPairwiseMRF edgeInfo hE vInfo ch)
              (spec.toPairwiseMRF_vertexWeight_pos edgeInfo hE vInfo ch) p).mixingTime
              ((S.model G edgeInfo hE vInfo).gibbsPMF (βvec ch)) (1 / 4) ≤ (tMix : ℕ∞)) →
        (3 / 4 : ℝ) ≤
          ((P.runPMF (fun v ↦ ((edgeInfo v, vInfo v),
              if v.1 = 0 then some ((S.model G edgeInfo hE vInfo).partitionFunction β')
              else none))).toOuterMeasure
            {out | let est := out ⟨0, hn⟩
                   let Zβ := (S.model G edgeInfo hE vInfo).partitionFunction β
                   (1 - ε) * Zβ ≤ est ∧ est ≤ (1 + ε) * Zβ}).toReal := by
  classical
  let _ := Fintype.ofFinite EInfo
  let _ := Fintype.ofFinite VInfo
  set Mlog : ℝ := Real.log ((max n 2 : ℝ) * (max h 1 : ℝ) * (max (Fintype.card 𝒜) 2 : ℝ))
  have hM4 : (4 : ℝ) ≤ (max n 2 : ℝ) * (max h 1 : ℝ) * (max (Fintype.card 𝒜) 2 : ℝ) := by
    have h1 : (2 : ℝ) ≤ (max n 2 : ℝ) := by exact_mod_cast le_max_right n 2
    have h2 : (1 : ℝ) ≤ (max h 1 : ℝ) := by exact_mod_cast le_max_right h 1
    have h3 : (2 : ℝ) ≤ (max (Fintype.card 𝒜) 2 : ℝ) := by
      exact_mod_cast le_max_right (Fintype.card 𝒜) 2
    have h12 : (2 : ℝ) ≤ (max n 2 : ℝ) * (max h 1 : ℝ) := by nlinarith
    nlinarith
  have hMlog1 : 1 ≤ Mlog := by
    have hexp : Real.exp 1 ≤ (max n 2 : ℝ) * (max h 1 : ℝ) * (max (Fintype.card 𝒜) 2 : ℝ) := by
      linarith [Real.exp_one_lt_d9]
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Mlog := Real.log_le_log (Real.exp_pos 1) hexp
  have hn13 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simpa using Real.rpow_le_rpow zero_le_one hnR (by positivity : (0 : ℝ) ≤ 1 / 3)
  have hbound_nonneg :
      0 ≤ (150000000000 : ℝ) * ((tMix : ℝ) + 1) * Mlog ^ 3 * (n : ℝ) ^ ((1 : ℝ) / 3) / ε ^ 2 := by
    have : 0 ≤ Mlog := by linarith
    positivity
  by_cases hVA : Nonempty VInfo ∧ Nonempty 𝒜
  · rcases hVA with ⟨hVne, hAne⟩
    let _ : Inhabited VInfo := ⟨Classical.choice hVne⟩
    let _ : Inhabited 𝒜 := ⟨Classical.choice hAne⟩
    by_cases hβeq : β = β'
    · subst hβeq
      let P0 : RandCCProtocol.{0, 0, 0, 0, 0} n
          (fun _ ↦ ((Fin n → Option EInfo) × VInfo) × Option ℝ)
          (CountMsg n h S.InitMsg EInfo VInfo 𝒜) (fun _ ↦ ℝ) :=
        RandCCProtocol.ofDet
          ((CCProtocol.localComp (fun _ (x : ((Fin n → Option EInfo) × VInfo) × Option ℝ) ↦
            x.2.getD 0)).mapMsg
            (fun _ ↦ Sum.inr (Sum.inl (Sum.inl none))) (fun _ ↦ PUnit.unit))
      refine ⟨P0, ?_, fun G _ edgeInfo hE vInfo _ ↦ ?_⟩
      · have hr : P0.rounds = 0 := by
          dsimp only [P0]
          rw [RandCCProtocol.rounds_ofDet, CCProtocol.rounds_mapMsg, CCProtocol.rounds_localComp]
        rw [hr, Nat.cast_zero]
        linarith [Nat.cast_nonneg (α := ℝ) S.initProtocol.rounds]
      · have hrun : P0.runPMF (fun v ↦ ((edgeInfo v, vInfo v),
            if v.1 = 0 then some ((S.model G edgeInfo hE vInfo).partitionFunction β) else none)) =
            PMF.pure (fun v ↦
              (if v.1 = 0 then some ((S.model G edgeInfo hE vInfo).partitionFunction β)
                else none).getD 0) := by
          dsimp only [P0]
          rw [RandCCProtocol.runPMF_ofDet, CCProtocol.run_mapMsg _ _ _ (fun u ↦ by cases u; rfl),
            CCProtocol.run_localComp]
        rw [hrun, PMF.toOuterMeasure_pure_apply]
        have hmem : (fun v : Fin n ↦
            (if v.1 = 0 then some ((S.model G edgeInfo hE vInfo).partitionFunction β)
              else none).getD 0) ∈
            {out : Fin n → ℝ |
              let est := out ⟨0, hn⟩
              let Zβ := (S.model G edgeInfo hE vInfo).partitionFunction β
              (1 - ε) * Zβ ≤ est ∧ est ≤ (1 + ε) * Zβ} := by
          change let est :=
              (if (⟨0, hn⟩ : Fin n).1 = 0 then
                some ((S.model G edgeInfo hE vInfo).partitionFunction β) else none).getD 0
            let Zβ := (S.model G edgeInfo hE vInfo).partitionFunction β
            (1 - ε) * Zβ ≤ est ∧ est ≤ (1 + ε) * Zβ
          simp only [ite_true, Option.getD_some]
          have hZpos := (S.model G edgeInfo hE vInfo).partitionFunction_pos β
          constructor <;> nlinarith
        rw [ite_eq_left hmem]
        norm_num
    · by_cases hsmall : ε ≤ 1 / Real.sqrt (n : ℝ)
      · refine ⟨exactGatherCountProt S β, ?_, fun G _ edgeInfo hE vInfo _ ↦ ?_⟩
        · rw [exactGatherCountProt_rounds]
          have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
          have hsqrtPos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
          have hsq : (n : ℝ) ≤ 1 / ε ^ 2 := by
            have h1 : ε * Real.sqrt (n : ℝ) ≤ 1 := (le_div_iff₀ hsqrtPos).mp hsmall
            have h2 : (ε * Real.sqrt (n : ℝ)) ^ 2 ≤ 1 ^ 2 :=
              pow_le_pow_left₀ (by positivity) h1 2
            have h3 : (ε * Real.sqrt (n : ℝ)) ^ 2 = ε ^ 2 * (n : ℝ) := by
              rw [mul_pow, Real.sq_sqrt hnpos.le]
            rw [le_div_iff₀ (sq_pos_of_pos hε)]
            nlinarith
          have hone : (1 : ℝ) ≤ 1 / ε ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos hε)]; nlinarith
          have h2eq : 1 / ε ^ 2 + 1 / ε ^ 2 = 2 / ε ^ 2 := by ring
          have hle2 : ((n + 1 : ℕ) : ℝ) ≤ 2 / ε ^ 2 := by push_cast; linarith
          have hbig : 2 / ε ^ 2 ≤
              (150000000000 : ℝ) * ((tMix : ℝ) + 1) * Mlog ^ 3 * (n : ℝ) ^ ((1 : ℝ) / 3) /
                ε ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ (sq_nonneg ε)
            have hM3 : 1 ≤ Mlog ^ 3 := one_le_pow₀ hMlog1
            have ht1 : (1 : ℝ) ≤ (tMix : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) tMix]
            have hprod1 : (1 : ℝ) ≤ ((tMix : ℝ) + 1) * Mlog ^ 3 := by nlinarith
            have hprod2 : (1 : ℝ) ≤ ((tMix : ℝ) + 1) * Mlog ^ 3 * (n : ℝ) ^ ((1 : ℝ) / 3) := by
              nlinarith
            nlinarith
          linarith [Nat.cast_nonneg (α := ℝ) S.initProtocol.rounds]
        · rcases exactGatherCountProt_correct hn S β G edgeInfo hE vInfo
            (fun v ↦ if v.1 = 0 then some ((S.model G edgeInfo hE vInfo).partitionFunction β')
              else none) with ⟨out, hpmf, hval⟩
          rw [hpmf, PMF.toOuterMeasure_pure_apply]
          have hmem : out ∈
              {out : Fin n → ℝ |
                let est := out ⟨0, hn⟩
                let Zβ := (S.model G edgeInfo hE vInfo).partitionFunction β
                (1 - ε) * Zβ ≤ est ∧ est ≤ (1 + ε) * Zβ} := by
            change (1 - ε) * (S.model G edgeInfo hE vInfo).partitionFunction β ≤ out ⟨0, hn⟩ ∧
              out ⟨0, hn⟩ ≤ (1 + ε) * (S.model G edgeInfo hE vInfo).partitionFunction β
            rw [hval]
            have hZpos := (S.model G edgeInfo hE vInfo).partitionFunction_pos β
            constructor <;> nlinarith
          rw [ite_eq_left hmem]
          norm_num
      · have hε_gt : 1 / Real.sqrt (n : ℝ) < ε := lt_of_not_ge hsmall
        set H := h * (n + n * n)
        set A := Fintype.card 𝒜
        set εeff := if β' ≤ β then ε else ε / 3
        set k := annealingSampleCount n H A εeff
        set B := batchCount k n
        set T := ⌈Real.logb 2 (8 * (k : ℝ))⌉₊ * tMix
        refine ⟨batchedAnnealingProt hn S β β' ε p T, ?_, fun G _ edgeInfo hE vInfo hmix ↦ ?_⟩
        · have hεeff_ge : ε / 3 ≤ εeff := by dsimp only [εeff]; split_ifs <;> linarith
          have hεeff_le : εeff ≤ 1 := by dsimp only [εeff]; split_ifs <;> linarith
          have hrounds_R :
              ((batchedAnnealingProt hn S β β' ε p T).rounds : ℝ) ≤
                (S.initProtocol.rounds : ℝ) +
                  ((B * (T * (40 + 320 * cubeRoot n) + (34 + 256 * cubeRoot n)) : ℕ) : ℝ) := by
            exact_mod_cast batchedAnnealingProt_rounds_le hn S β β' ε p T
          have hrb := localGibbsCounting_round_bound (h := h) (A := A) (tMix := tMix)
            hn hε hε1 hε_gt hεeff_ge hεeff_le
          linarith
        · refine batchedAnnealingProt_correct hn S hβ hβ' hβeq hε hε1 hp G edgeInfo hE vInfo ?_
          intro βvec hβvec ch
          set spec := S.mrfSpec βvec (fun _ ↦ p)
          set F := spec.toPairwiseMRF edgeInfo hE vInfo ch
          set hb := spec.toPairwiseMRF_vertexWeight_pos edgeInfo hE vInfo ch
          set M := S.model G edgeInfo hE vInfo
          have hβvec_nonneg : ∀ c, 0 ≤ βvec c := fun c ↦
            (le_min hβ hβ').trans (hβvec c).1
          have hrep := S.mrfSpec_represents G edgeInfo hE vInfo βvec hβvec_nonneg
            (fun _ ↦ p) (fun _ ↦ hp) ch
          have hZpos : 0 < F.partitionFunction := hrep.partitionFunction_pos
          have hstat : (distributedMH F hb p).IsStationary (M.gibbsPMF (βvec ch)) := by
            rw [← hrep.pmf_eq]
            exact isStationary_distributedMH F hb hp hZpos
          have hεeff_pos : 0 < εeff := by dsimp only [εeff]; split_ifs <;> linarith
          have hkpos : (0 : ℝ) < (k : ℝ) := by
            exact_mod_cast annealingSampleCount_pos n H A hεeff_pos
          set δ : ℝ := 1 / (8 * (k : ℝ))
          have hδpos : 0 < δ := by positivity
          have hδinv : δ⁻¹ = 8 * (k : ℝ) := by dsimp only [δ]; rw [one_div, inv_inv]
          have htmix_δ : (distributedMH F hb p).mixingTime (M.gibbsPMF (βvec ch)) δ ≤ (T : ℕ∞) := by
            have h1 := hstat.mixingTime_le_ceil_logb_mul hδpos
            rw [hδinv] at h1
            have h2 := hmix βvec hβvec ch
            calc
              (distributedMH F hb p).mixingTime (M.gibbsPMF (βvec ch)) δ
                ≤ (⌈Real.logb 2 (8 * (k : ℝ))⌉₊ : ℕ∞) *
                    (distributedMH F hb p).mixingTime (M.gibbsPMF (βvec ch)) (1 / 4) := h1
              _ ≤ (⌈Real.logb 2 (8 * (k : ℝ))⌉₊ : ℕ∞) * (tMix : ℕ∞) := by gcongr
              _ = (T : ℕ∞) := by dsimp only [T]; exact_mod_cast rfl
          have hdistT := (hstat.mixingTime_le_iff δ T).mp htmix_δ
          exact (dist_le_distToStationary (distributedMH F hb p) (M.gibbsPMF (βvec ch)) T _).trans
            hdistT
  · let Pempty : RandCCProtocol.{0, 0, 0, 0, 0} n
        (fun _ ↦ ((Fin n → Option EInfo) × VInfo) × Option ℝ)
        (CountMsg n h S.InitMsg EInfo VInfo 𝒜) (fun _ ↦ ℝ) :=
      RandCCProtocol.ofDet
        ((CCProtocol.localComp (fun _ _ ↦ (0 : ℝ))).mapMsg
          (fun _ ↦ Sum.inr (Sum.inl (Sum.inl none))) (fun _ ↦ PUnit.unit))
    refine ⟨Pempty, ?_, fun G _ edgeInfo hE vInfo _ ↦ ?_⟩
    · have hr : Pempty.rounds = 0 := by
        dsimp only [Pempty]
        rw [RandCCProtocol.rounds_ofDet, CCProtocol.rounds_mapMsg, CCProtocol.rounds_localComp]
      rw [hr, Nat.cast_zero]
      linarith [Nat.cast_nonneg (α := ℝ) S.initProtocol.rounds]
    · exfalso
      apply hVA
      refine ⟨⟨vInfo ⟨0, hn⟩⟩, ?_⟩
      rcases (S.model G edgeInfo hE vInfo).states_nonempty with ⟨σ, _⟩
      exact ⟨σ ⟨0, hn⟩⟩

end LocalGibbsCounting

/-! ### Corollary 2: Approximating the Number of `q`-Colorings (`colorcount`) -/

section ColorCount

/-- Bounded message alphabet for `q`-coloring approximate counting (`O(n² + q²)` messages, i.e.,
`O(log n)` bits whenever `q ≤ poly(n)`). -/
abbrev ColorCountMsg (n q : ℕ) : Type :=
  CountMsg n 1 PUnit PUnit PUnit (Fin q)

/-- Cardinality of the bounded message alphabet for `q`-coloring approximate counting. -/
theorem card_colorCountMsg (n q : ℕ) :
    Fintype.card (ColorCountMsg n q) = q * (q + 1) + q + (n + n * n) + 9 := by
  unfold ColorCountMsg
  rw [card_countMsg]
  simp only [Fintype.card_punit, Fintype.card_fin]
  ring

/-- **Corollary 2 (`colorcount`, Section 1.1, line 85 & Section 3.2, line 260)**:
Fix any constant `α > 2`, vertex count `n ≥ 1`, color count `q ≥ 1`, and error `0 < ε ≤ 1`.
There exists a randomized Congested Clique protocol `P` over message alphabet `ColorCountMsg n q`
(consuming only each vertex's local adjacency row `fun w ↦ decide (G.Adj v w)`) running in
`O((1 / pottsContractionRate α) · (log(n · q))^4 · n^{1/3} / ε²) = Õ(n^{1/3} / ε²)` rounds that
outputs an `ε`-multiplicative approximation of `|G.properColorings q|` at machine `0` with
probability at least `3 / 4` on every graph `G` with `q > α * Δ`. -/
theorem colorcount {n q : ℕ} (hn : 1 ≤ n) [NeZero q] {α ε : ℝ}
    (hα : 2 < α) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ P : RandCCProtocol.{0, 0, 0, 0, 0} n (fun _ ↦ Fin n → Bool)
      (ColorCountMsg n q) (fun _ ↦ ℝ),
      (P.rounds : ℝ) ≤
        (4050000000000 / pottsContractionRate α) *
          (Real.log ((max n 2 : ℝ) * (max q 2 : ℝ))) ^ 4 *
          (n : ℝ) ^ ((1 : ℝ) / 3) / ε ^ 2 ∧
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        α * (G.maxDegree : ℝ) < (q : ℝ) →
        (3 / 4 : ℝ) ≤
          ((P.runPMF (fun v w ↦ decide (G.Adj v w))).toOuterMeasure
            {out | let est := out ⟨0, hn⟩
                   let C := ((G.properColorings q).card : ℝ)
                   (1 - ε) * C ≤ est ∧ est ≤ (1 + ε) * C}).toReal := by
  classical
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set βinf : ℝ := max 1 (Real.log (4 * (q : ℝ) ^ n / ε))
  have hβinf0 : 0 ≤ βinf := le_trans zero_le_one (le_max_left _ _)
  set p := pottsActivationProb α
  have hp1 : p ≤ 1 := pottsActivationProb_le_one hα
  set tMix : ℕ := ⌈(Real.log (n : ℝ) - Real.log (1 / 4 : ℝ)) / pottsContractionRate α⌉₊
  have hε3_pos : 0 < ε / 3 := by linarith
  have hε3_le : ε / 3 ≤ 1 := by linarith
  obtain ⟨Pbase, hrounds, hcorrect⟩ :=
    localGibbsCounting hn (pottsLocalGibbs n q) hβinf0 le_rfl hε3_pos hε3_le hp1 tMix
  let eInit := Equiv.cast (pottsLocalGibbs_initMsg n q)
  let P : RandCCProtocol.{0, 0, 0, 0, 0} n (fun _ ↦ Fin n → Bool)
      (ColorCountMsg n q) (fun _ ↦ ℝ) :=
    (Pbase.mapMsg (Sum.map eInit id) (Sum.map eInit.symm id)).comapInput
      fun v (row : Fin n → Bool) ↦
        ((fun w ↦ if row w then some PUnit.unit else none, PUnit.unit),
          if v.1 = 0 then some ((q : ℝ) ^ n) else none)
  refine ⟨P, ?_, fun G _ hq ↦ ?_⟩
  · have hrP : P.rounds = Pbase.rounds := by
      dsimp only [P]
      rw [RandCCProtocol.rounds_comapInput, RandCCProtocol.rounds_mapMsg]
    rw [hrP]
    rw [pottsLocalGibbs_initProtocol_rounds, Nat.cast_zero, zero_add, Fintype.card_fin] at hrounds
    have hmax1 : (max (1 : ℕ) 1 : ℝ) = 1 := by norm_num
    set Mq : ℝ := Real.log ((max n 2 : ℝ) * (max q 2 : ℝ))
    have hMeq :
        Real.log ((max n 2 : ℝ) * (max (1 : ℕ) 1 : ℝ) * (max q 2 : ℝ)) = Mq := by
      dsimp only [Mq]; rw [hmax1, mul_one]
    rw [hMeq] at hrounds
    have hMq4 : (4 : ℝ) ≤ (max n 2 : ℝ) * (max q 2 : ℝ) := by
      have h1 : (2 : ℝ) ≤ (max n 2 : ℝ) := by exact_mod_cast le_max_right n 2
      have h2 : (2 : ℝ) ≤ (max q 2 : ℝ) := by exact_mod_cast le_max_right q 2
      nlinarith
    have hMq1 : 1 ≤ Mq := by
      have hexp : Real.exp 1 ≤ (max n 2 : ℝ) * (max q 2 : ℝ) := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Mq := Real.log_le_log (Real.exp_pos 1) hexp
    have hcPos : 0 < pottsContractionRate α := pottsContractionRate_pos hα
    have hcHalf : pottsContractionRate α ≤ 1 / 2 := pottsContractionRate_le_half hα
    have htMix_le : (tMix : ℝ) + 1 ≤ (3 / pottsContractionRate α) * Mq := by
      have hlogn : Real.log (n : ℝ) ≤ Mq := by
        refine Real.log_le_log (by exact_mod_cast hn) ?_
        have h1 : (n : ℝ) ≤ (max n 2 : ℝ) := by exact_mod_cast le_max_left n 2
        have h2 : (2 : ℝ) ≤ (max q 2 : ℝ) := by exact_mod_cast le_max_right q 2
        nlinarith
      have hlog4 : -Real.log (1 / 4 : ℝ) ≤ Mq := by
        rw [one_div, Real.log_inv, neg_neg]
        exact Real.log_le_log (by norm_num) hMq4
      have hnum_le : Real.log (n : ℝ) - Real.log (1 / 4 : ℝ) ≤ 2 * Mq := by linarith
      have hnum_nonneg : 0 ≤ Real.log (n : ℝ) - Real.log (1 / 4 : ℝ) := by
        have h1 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
        have h2 : Real.log (1 / 4 : ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
        linarith
      have hceil : (tMix : ℝ) ≤
          (Real.log (n : ℝ) - Real.log (1 / 4 : ℝ)) / pottsContractionRate α + 1 :=
        (Nat.ceil_lt_add_one (div_nonneg hnum_nonneg hcPos.le)).le
      have hdiv :
          (Real.log (n : ℝ) - Real.log (1 / 4 : ℝ)) / pottsContractionRate α ≤
            2 * Mq / pottsContractionRate α :=
        div_le_div_of_nonneg_right hnum_le hcPos.le
      have h2le : (2 : ℝ) ≤ Mq / pottsContractionRate α := by
        rw [le_div_iff₀ hcPos]
        nlinarith
      have hring : 2 * Mq / pottsContractionRate α + Mq / pottsContractionRate α =
          (3 / pottsContractionRate α) * Mq := by ring
      linarith
    have hdiv9 : (ε / 3) ^ 2 = ε ^ 2 / 9 := by ring
    rw [hdiv9] at hrounds
    have hmul :
        (150000000000 : ℝ) * ((tMix : ℝ) + 1) * Mq ^ 3 * (n : ℝ) ^ ((1 : ℝ) / 3) / (ε ^ 2 / 9) ≤
          (4050000000000 / pottsContractionRate α) * Mq ^ 4 * (n : ℝ) ^ ((1 : ℝ) / 3) / ε ^ 2 := by
      have hrew1 :
          (150000000000 : ℝ) * ((tMix : ℝ) + 1) * Mq ^ 3 * (n : ℝ) ^ ((1 : ℝ) / 3) / (ε ^ 2 / 9) =
            (1350000000000 * Mq ^ 3 * (n : ℝ) ^ ((1 : ℝ) / 3) / ε ^ 2) * ((tMix : ℝ) + 1) := by
        ring
      have hrew2 :
          (4050000000000 / pottsContractionRate α) * Mq ^ 4 * (n : ℝ) ^ ((1 : ℝ) / 3) / ε ^ 2 =
            (1350000000000 * Mq ^ 3 * (n : ℝ) ^ ((1 : ℝ) / 3) / ε ^ 2) *
              ((3 / pottsContractionRate α) * Mq) := by
        ring
      rw [hrew1, hrew2]
      refine mul_le_mul_of_nonneg_left htMix_le ?_
      have : 0 ≤ Mq := by linarith
      positivity
    exact hrounds.trans hmul
  · -- Correctness: combine `hcorrect`, `pottsMixing_gibbs`, and large-`β` bridge.
    have hinp :
        (fun v : Fin n ↦
          ((fun w ↦ if decide (G.Adj v w) then some PUnit.unit else none, PUnit.unit),
            if v.1 = 0 then some ((q : ℝ) ^ n) else none)) =
        (fun v : Fin n ↦
          ((plainEdgeInfo G v, PUnit.unit),
            if v.1 = 0 then
              some (((pottsLocalGibbs n q).model G (plainEdgeInfo G)
                (validEdgeInfo_plainEdgeInfo G) (fun _ ↦ PUnit.unit)).partitionFunction 0)
            else none)) := by
      funext v
      refine Prod.ext (Prod.ext (funext fun w ↦ ?_) rfl) ?_
      · dsimp only
        rw [plainEdgeInfo_apply]
        simp
      · dsimp only
        rw [pottsLocalGibbs_model, pottsModel_partitionFunction_zero, Fintype.card_fin]
    have hpmfEq :
        P.runPMF (fun v w ↦ decide (G.Adj v w)) =
          Pbase.runPMF (fun v ↦
            ((plainEdgeInfo G v, PUnit.unit),
              if v.1 = 0 then
                some (((pottsLocalGibbs n q).model G (plainEdgeInfo G)
                  (validEdgeInfo_plainEdgeInfo G) (fun _ ↦ PUnit.unit)).partitionFunction 0)
              else none)) := by
      dsimp only [P]
      rw [RandCCProtocol.runPMF_comapInput,
        RandCCProtocol.runPMF_mapMsg _ _ _ (fun m ↦ by cases m <;> simp), hinp]
    rw [hpmfEq]
    have hmix_potts :
        ∀ (βvec : Fin n → ℝ), (∀ ch, βvec ch ∈ Set.Icc (min βinf 0) (max βinf 0)) →
          ∀ ch : Fin n,
            let spec := (pottsLocalGibbs n q).mrfSpec βvec (fun _ ↦ p)
            (distributedMH (spec.toPairwiseMRF (plainEdgeInfo G) (validEdgeInfo_plainEdgeInfo G)
                (fun _ ↦ PUnit.unit) ch)
              (spec.toPairwiseMRF_vertexWeight_pos (plainEdgeInfo G) (validEdgeInfo_plainEdgeInfo G)
                (fun _ ↦ PUnit.unit) ch) p).mixingTime
              (((pottsLocalGibbs n q).model G (plainEdgeInfo G) (validEdgeInfo_plainEdgeInfo G)
                (fun _ ↦ PUnit.unit)).gibbsPMF (βvec ch)) (1 / 4) ≤ (tMix : ℕ∞) := by
      intro βvec hβvec ch
      dsimp only
      rw [pottsLocalGibbs_model]
      have hβc0 : 0 ≤ βvec ch := by
        have hmin : min βinf 0 = 0 := min_eq_right hβinf0
        linarith [(hβvec ch).1]
      have hchain :
          distributedMH
            (((pottsLocalGibbs n q).mrfSpec βvec (fun _ ↦ p)).toPairwiseMRF
              (plainEdgeInfo G) (validEdgeInfo_plainEdgeInfo G) (fun _ ↦ PUnit.unit) ch)
            (((pottsLocalGibbs n q).mrfSpec βvec (fun _ ↦ p)).toPairwiseMRF_vertexWeight_pos
              (plainEdgeInfo G) (validEdgeInfo_plainEdgeInfo G) (fun _ ↦ PUnit.unit) ch) p =
          pottsMH G q (Real.toNNReal (Real.exp (-(βvec ch)))) p := by
        rw [pottsMH_eq_distributedMH]
        refine distributedMH_congr _ _ _ _ hp1 ?_ ?_
        · intro v a
          rw [pottsLocalGibbs_mrfSpec_toPairwiseMRF_vertexWeight, pottsMRF_vertexWeight]
        · intro u w x y hadj
          rw [pottsLocalGibbs_mrfSpec_toPairwiseMRF_edgeWeight n q G (plainEdgeInfo G)
            (validEdgeInfo_plainEdgeInfo G) (fun _ ↦ PUnit.unit) βvec (fun _ ↦ p) ch u w hadj x y,
            pottsMRF_edgeWeight]
      rw [hchain]
      have hpm := pottsMixing_gibbs G hα hβc0 hq (by norm_num : (0 : ℝ) < 1 / 4)
      simpa only [Fintype.card_fin] using hpm
    have hbase := hcorrect G (plainEdgeInfo G) (validEdgeInfo_plainEdgeInfo G)
      (fun _ ↦ PUnit.unit) hmix_potts
    have hΔlt : G.maxDegree < q := by
      have : (G.maxDegree : ℝ) < (q : ℝ) := by nlinarith
      exact_mod_cast this
    have hZinf1 : 1 ≤ (pottsModel G q).partitionFunctionInfty := by
      rw [pottsModel_partitionFunctionInfty]
      have hpos0 := pottsMRF_partitionFunction_pos_of_lt_q G hΔlt 0
      have hcard_pos : 0 < (G.properColorings q).card := by
        by_contra h0
        have hempty : G.properColorings q = ∅ := Finset.card_eq_zero.mp (by omega)
        have hzero : (pottsMRF G q 0).partitionFunction = 0 := by
          rw [PairwiseMRF.partitionFunction_eq_sum]
          refine Finset.sum_eq_zero fun σ _ ↦ ?_
          rw [pottsMRF_configWeight]
          have hnot : σ ∉ G.properColorings q := by rw [hempty]; exact Finset.notMem_empty σ
          have hne0 : pottsHamiltonian G σ ≠ 0 := fun hH0 ↦
            hnot ((SimpleGraph.mem_properColorings (G := G)).mpr
              ((pottsHamiltonian_eq_zero_iff G σ).mp hH0))
          exact zero_pow hne0
        exact hpos0.ne' hzero
      exact_mod_cast hcard_pos
    have hsub :
        {out : Fin n → ℝ |
          let est := out ⟨0, hn⟩
          let Zβ := ((pottsLocalGibbs n q).model G (plainEdgeInfo G)
            (validEdgeInfo_plainEdgeInfo G) (fun _ ↦ PUnit.unit)).partitionFunction βinf
          (1 - ε / 3) * Zβ ≤ est ∧ est ≤ (1 + ε / 3) * Zβ} ⊆
        {out : Fin n → ℝ |
          let est := out ⟨0, hn⟩
          let C := ((G.properColorings q).card : ℝ)
          (1 - ε) * C ≤ est ∧ est ≤ (1 + ε) * C} := by
      intro out ⟨hlo, hhi⟩
      rw [pottsLocalGibbs_model] at hlo hhi
      have hcard : ((pottsModel G q).states.card : ℝ) = (q : ℝ) ^ n := by
        rw [pottsModel_states]; simp
      have hβle : Real.log (4 * ((pottsModel G q).states.card : ℝ) / ε) ≤ βinf := by
        rw [hcard]; exact le_max_right _ _
      have happ := approx_partitionFunctionInfty_of_large_beta (pottsModel G q) hZinf1 hε hε1
        hβinf0 hβle hlo hhi
      rwa [pottsModel_partitionFunctionInfty] at happ
    exact hbase.trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((Pbase.runPMF _).toOuterMeasure.mono hsub))

end ColorCount

end Papers.arxiv_2508_13083
