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

public import Papers.arxiv_2508_13083.CongestedClique
public import Papers.arxiv_2508_13083.HardcoreMixing
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Two-Hop Valiant Routing Protocol for `n` Hardcore Chains

This module constructs the deterministic and randomized two-hop Valiant routing Congested Clique
protocols underlying the Hardcore Fast `n`-Sampling Theorem (Section 3.2, line 263 of Joshua Z.
Sobel, *Congested Clique Counting for Local Gibbs Distributions*, `arXiv:2508.13083`).

## Main definitions

* `Papers.arxiv_2508_13083.hcPropPMF`, `Papers.arxiv_2508_13083.hardcoreDetSteps`:
  graph-independent hardcore activation/proposal distribution and deterministic `T`-step update.
* `Papers.arxiv_2508_13083.HardcoreFastMsg`: bounded `O(n³)`-sized (`O(log n)`-bit) message
  alphabet for two-hop hardcore routing.
* `Papers.arxiv_2508_13083.GoodRouting`: bounded Hop-1 and Hop-2 link-load event.
* `Papers.arxiv_2508_13083.hardcoreFastBatchProt`: `2 · T · M_cap`-round randomized Congested
  Clique protocol simulating `T` steps of `n` independent hardcore chains.

## Main results

* `Papers.arxiv_2508_13083.hardcoreMH_pow_eq_map_detSteps`: exact `T`-step hardcore MH
  distribution as a pushforward of independent proposal tapes.
* `Papers.arxiv_2508_13083.hardcoreFastBatchProt_rounds`,
  `Papers.arxiv_2508_13083.hardcoreFastBatchProt_runPMF_eq_joint`,
  `Papers.arxiv_2508_13083.hardcoreFastBatchProt_exact_on_goodRouting`: exactness on the good
  routing event.
-/

public section

open scoped BigOperators ENNReal NNReal
open Cslib.Probability Cslib.Probability.PMF Cslib.Probability.MarkovChain

namespace Papers.arxiv_2508_13083

/-! ### Graph-Independent Hardcore Proposal Distribution and `T`-Step Evolution -/

section HardcoreDetSteps

/-- Graph-independent per-vertex activation/proposal distribution for the hardcore model at
fugacity `lam` and activation probability `p`. -/
noncomputable def hcPropPMF (lam p : ℝ≥0) : PMF (Option Bool) :=
  optProposalPMF (hardcoreMRF (⊥ : SimpleGraph Unit) lam)
    (hardcore_vertexWeight_pos (⊥ : SimpleGraph Unit) lam) p ()

theorem hcPropPMF_eq_optProposalPMF {V : Type*} (G : SimpleGraph V) (lam : ℝ≥0)
    {p : ℝ≥0} (hp : p ≤ 1) (v : V) :
    hcPropPMF lam p =
      optProposalPMF (hardcoreMRF G lam) (hardcore_vertexWeight_pos G lam) p v := by
  ext opt
  cases opt with
  | none =>
    rw [hcPropPMF, optProposalPMF_hardcore_none _ _ hp, optProposalPMF_hardcore_none _ _ hp]
  | some b =>
    rw [hcPropPMF, optProposalPMF_some _ _ hp, optProposalPMF_some _ _ hp]
    simp [hardcoreMRF_vertexWeight]

theorem hcPropPMF_some_true_toReal_le (lam : ℝ≥0) {p : ℝ≥0} (hp : p ≤ 1) :
    (hcPropPMF lam p (some true)).toReal ≤ (lam : ℝ) := by
  rw [hcPropPMF, optProposalPMF_hardcore_some_true _ _ hp]
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_div, ENNReal.coe_toReal,
    ENNReal.coe_toReal]
  push_cast
  have h1 : (p : ℝ) ≤ 1 := by exact_mod_cast hp
  have h2 : (lam : ℝ) / ((lam : ℝ) + 1) ≤ (lam : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (lam : ℝ) + 1)]
    nlinarith [lam.coe_nonneg]
  calc
    (p : ℝ) * ((lam : ℝ) / ((lam : ℝ) + 1))
      ≤ 1 * ((lam : ℝ) / ((lam : ℝ) + 1)) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (lam : ℝ) / ((lam : ℝ) + 1) := one_mul _
    _ ≤ (lam : ℝ) := h2

/-- Deterministic `T`-step evolution of the hardcore Distributed Metropolis-Hastings chain from
initial state `X₀` under proposal sequence `σseq : Fin T → Fin n → Option Bool`. -/
def hardcoreDetSteps {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (X₀ : Fin n → Bool) : (T : ℕ) → (Fin T → Fin n → Option Bool) → (Fin n → Bool)
  | 0, _ => X₀
  | t + 1, σseq =>
      hardcoreDetUpdate G (hardcoreDetSteps G X₀ t (fun k ↦ σseq k.castSucc)) (σseq (Fin.last t))

private theorem hardcoreDetSteps_false_of_never_true {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (T : ℕ) (σseq : Fin T → Fin n → Option Bool) (v : Fin n)
    (hnever : ∀ t : Fin T, σseq t v ≠ some true) :
    hardcoreDetSteps G (fun _ ↦ false) T σseq v = false := by
  induction T with
  | zero => rfl
  | succ t ih =>
    have hprev := ih (fun k ↦ σseq k.castSucc) (fun k ↦ hnever k.castSucc)
    have hlast := hnever (Fin.last t)
    dsimp only [hardcoreDetSteps]
    cases hσ : σseq (Fin.last t) v with
    | none => rw [hardcoreDetUpdate_none G _ _ hσ]; exact hprev
    | some c =>
      cases c with
      | false =>
        rw [hardcoreDetUpdate_some G _ _ hσ]
        split_ifs <;> [rfl; exact hprev]
      | true => exact absurd hσ hlast

private theorem pi_fin_snoc_uniform {B : ℕ} {α : Type} [Finite α] (q : Fin (B + 1) → PMF α) :
    pi q =
      (pi fun b : Fin B ↦ q b.castSucc).bind fun xs ↦
        (q (Fin.last B)).map (Fin.snoc xs) := by
  classical
  ext y
  rw [pi_apply, Fin.prod_univ_castSucc, PMF.bind_apply]
  have hsnoc_iff : ∀ (xs : Fin B → α) (x : α),
      y = Fin.snoc xs x ↔ (xs = fun b : Fin B ↦ y b.castSucc) ∧ x = y (Fin.last B) := by
    intro xs x
    constructor
    · intro h; subst h; exact ⟨funext fun b ↦ by simp, by simp⟩
    · rintro ⟨rfl, rfl⟩
      funext b
      refine Fin.lastCases ?_ ?_ b <;> simp
  have hinner : ∀ xs : Fin B → α,
      ((q (Fin.last B)).map (Fin.snoc xs)) y =
        if xs = fun b : Fin B ↦ y b.castSucc then q (Fin.last B) (y (Fin.last B)) else 0 := by
    intro xs
    rw [PMF.map_apply]
    by_cases hxs : xs = fun b : Fin B ↦ y b.castSucc
    · rw [ite_eq_left hxs, tsum_eq_single (y (Fin.last B))]
      · rw [ite_eq_left ((hsnoc_iff xs (y (Fin.last B))).mpr ⟨hxs, rfl⟩)]
      · intro x hx
        rw [ite_eq_right]
        intro h; exact hx ((hsnoc_iff xs x).mp h).2
    · rw [ite_eq_right hxs]
      refine tsum_eq_zero_iff.mpr fun x ↦ ?_
      rw [ite_eq_right]
      intro h; exact hxs ((hsnoc_iff xs x).mp h).1
  simp_rw [hinner]
  rw [tsum_eq_single (fun b : Fin B ↦ y b.castSucc)]
  · rw [ite_eq_left rfl, pi_apply]
  · intro xs hxs; rw [ite_eq_right hxs, mul_zero]

theorem hardcoreMH_pow_eq_map_detSteps {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (lam : ℝ≥0) {p : ℝ≥0} (hp : p ≤ 1) (X₀ : Fin n → Bool) (T : ℕ) :
    ((hardcoreMH G lam p) ^ T) X₀ =
      (pi fun _ : Fin T ↦ pi fun _ : Fin n ↦ hcPropPMF lam p).map
        (hardcoreDetSteps G X₀ T) := by
  induction T with
  | zero =>
    rw [pow_zero, Cslib.Probability.MarkovChain.one_apply]
    have h0 : pi (fun _ : Fin 0 ↦ pi fun _ : Fin n ↦ hcPropPMF lam p) = PMF.pure Fin.elim0 := by
      ext f
      rw [pi_apply, PMF.pure_apply]
      have hf : f = Fin.elim0 := funext fun k ↦ Fin.elim0 k
      subst hf; simp
    rw [h0, PMF.pure_map]
    rfl
  | succ t ih =>
    rw [Cslib.Probability.MarkovChain.pow_succ_apply, ih, PMF.bind_map,
      pi_fin_snoc_uniform (fun _ : Fin (t + 1) ↦ pi fun _ : Fin n ↦ hcPropPMF lam p), PMF.map_bind]
    congr 1
    funext xs
    dsimp only [Function.comp_apply]
    rw [hardcoreMH_eq_map_detUpdate, PMF.map_comp]
    have hprop : optProposalPMF (hardcoreMRF G lam) (hardcore_vertexWeight_pos G lam) p =
        fun _ : Fin n ↦ hcPropPMF lam p :=
      funext fun v ↦ (hcPropPMF_eq_optProposalPMF G lam hp v).symm
    rw [hprop]
    refine congrArg (PMF.map · _) ?_
    funext σlast
    dsimp only [Function.comp_apply, hardcoreDetSteps]
    have hinit :
        (fun k : Fin t ↦ Fin.snoc (α := fun _ ↦ Fin n → Option Bool) xs σlast k.castSucc) = xs :=
      funext fun k ↦ by simp [Fin.snoc]
    rw [hinit, Fin.snoc_last]

private theorem hardcoreDetUpdate_eq_flagCheck {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (X : Fin n → Bool) (σ : Fin n → Option Bool) (w : Fin n) :
    hardcoreDetUpdate G X σ w =
      match σ w with
      | none => X w
      | some c =>
        if ∀ u : Fin n, G.Adj w u →
            (!(X w && decide (σ u = some true)) && !(c && X u) &&
              !(c && decide (σ u = some true))) = true
        then c else X w := by
  cases hσw : σ w with
  | none => exact hardcoreDetUpdate_none G X σ hσw
  | some c =>
    rw [hardcoreDetUpdate_some G X σ hσw]
    dsimp only
    congr 1
    refine propext (forall_congr' fun u ↦ imp_congr_right fun _ ↦ ?_)
    rw [hardcoreEdgeAccept_eq_flag, hσw]
    cases c <;> simp

end HardcoreDetSteps

/-! ### Explicit Two-Hop Valiant Routing Protocol for `n` Hardcore Chains -/

section ValiantProtocol

/-- Bounded message alphabet for fast two-hop Valiant routing of `n` hardcore chains:
either empty (`none`) or a packet `(src, dst, ch, X_{src, ch}, propTrue_{src, ch})` of size
`4 · n³ + 1` (`O(log n)` bits). -/
abbrev HardcoreFastMsg (n : ℕ) : Type :=
  Option (Fin n × Fin n × Fin n × Bool × Bool)

theorem card_hardcoreFastMsg (n : ℕ) :
    Fintype.card (HardcoreFastMsg n) = 4 * n ^ 3 + 1 := by
  simp only [HardcoreFastMsg, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  ring

/-- Local indicator of whether vertex `v` ever proposes `some true` in chain `ch` during steps
`0, ..., T - 1`. -/
def isActiveChain {n T : ℕ} (propTape : Fin T → Fin n → Option Bool) (ch : Fin n) : Bool :=
  decide (∃ t : Fin T, propTape t ch = some true)

theorem isActiveChain_eq_true_iff {n T : ℕ} (propTape : Fin T → Fin n → Option Bool)
    (ch : Fin n) :
    isActiveChain propTape ch = true ↔ ∃ t : Fin T, propTape t ch = some true := by
  simp [isActiveChain]

/-- Canonical duplicate-free list of `(dst, ch)` pairs routed by `src` through relay `r`. -/
def hop1Targets {n T : ℕ} (row : Fin n → Bool) (propTape : Fin T → Fin n → Option Bool)
    (relays : Fin n → Fin n → Fin n) (r : Fin n) : List (Fin n × Fin n) :=
  ((List.finRange n).flatMap fun w ↦ (List.finRange n).map fun ch ↦ (w, ch)).filter
    fun p ↦ row p.1 && isActiveChain propTape p.2 && decide (relays p.1 p.2 = r)

private theorem mem_hop1Targets_iff {n T : ℕ} (row : Fin n → Bool)
    (propTape : Fin T → Fin n → Option Bool) (relays : Fin n → Fin n → Fin n) (r : Fin n)
    (p : Fin n × Fin n) :
    p ∈ hop1Targets row propTape relays r ↔
      row p.1 = true ∧ isActiveChain propTape p.2 = true ∧ relays p.1 p.2 = r := by
  simp [hop1Targets, Bool.and_eq_true, and_assoc]

private theorem nodup_hop1Targets {n T : ℕ} (row : Fin n → Bool)
    (propTape : Fin T → Fin n → Option Bool) (relays : Fin n → Fin n → Fin n) (r : Fin n) :
    (hop1Targets row propTape relays r).Nodup := by
  unfold hop1Targets
  refine List.Nodup.filter _ ?_
  refine (List.nodup_flatMap).mpr ⟨fun w _ ↦ (List.nodup_finRange n).map (fun _ _ h ↦ by
    simpa using h), ?_⟩
  refine (List.nodup_finRange n).pairwise_of_forall_ne fun w₁ _ w₂ _ hne ↦ ?_
  intro p hp1 hp2
  rw [List.mem_map] at hp1 hp2
  rcases hp1 with ⟨c₁, _, rfl⟩
  rcases hp2 with ⟨c₂, _, h⟩
  exact hne (congrArg Prod.fst h).symm

private theorem length_hop1Targets_eq_card {n T : ℕ} (row : Fin n → Bool)
    (propTape : Fin T → Fin n → Option Bool) (relays : Fin n → Fin n → Fin n) (r : Fin n) :
    (hop1Targets row propTape relays r).length =
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        row p.1 = true ∧ isActiveChain propTape p.2 = true ∧ relays p.1 p.2 = r).card := by
  rw [← List.toFinset_card_of_nodup (nodup_hop1Targets row propTape relays r)]
  congr 1
  ext p
  rw [List.mem_toFinset, mem_hop1Targets_iff, Finset.mem_filter]
  simp

/-- Canonical list of Hop-1 buffered packets at relay `r` destined for machine `w`. -/
def hop2Msgs {n M_cap : ℕ} (buf : Fin M_cap → Fin n → HardcoreFastMsg n) (w : Fin n) :
    List (Fin n × Fin n × Fin n × Bool × Bool) :=
  (List.finRange M_cap).flatMap fun k ↦
    (List.finRange n).filterMap fun u ↦
      match buf k u with
      | some (src, dst, ch, xsrc, psrc) =>
          if dst = w then some (src, dst, ch, xsrc, psrc) else none
      | none => none

private theorem mem_hop2Msgs_iff {n M_cap : ℕ} (buf : Fin M_cap → Fin n → HardcoreFastMsg n)
    (w : Fin n) (msg : Fin n × Fin n × Fin n × Bool × Bool) :
    msg ∈ hop2Msgs buf w ↔
      msg.2.1 = w ∧ ∃ (k : Fin M_cap) (u : Fin n), buf k u = some msg := by
  unfold hop2Msgs
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
  constructor
  · rintro ⟨k, u, h⟩
    cases hb : buf k u with
    | none => simp [hb] at h
    | some m =>
      rcases m with ⟨src, dst, ch, xsrc, psrc⟩
      simp only [hb] at h
      split_ifs at h with hdst
      · injection h with hm
        subst hm
        exact ⟨hdst, k, u, hb⟩
  · rintro ⟨hdst, k, u, hb⟩
    refine ⟨k, u, ?_⟩
    rcases msg with ⟨src, dst, ch, xsrc, psrc⟩
    dsimp only at hdst
    simp [hb, hdst]

/-- Per-machine local data carried across macro-steps of fast hardcore simulation. -/
abbrev HcNodeState (n T : ℕ) : Type :=
  (Fin n → Bool) × (Fin T → Fin n → Option Bool) × (Fin n → Fin n → Fin n) × (Fin n → Bool)

private def hcHop1Prot {n T : ℕ} (t : Fin T) (M_cap : ℕ) :
    CCProtocol.{0, 0, 0, 0} n (fun _ ↦ HcNodeState n T) (HardcoreFastMsg n)
      (fun _ ↦ HcNodeState n T × (Fin M_cap → Fin n → HardcoreFastMsg n)) where
  rounds := M_cap
  State _ := HcNodeState n T × (Fin M_cap → Fin n → HardcoreFastMsg n)
  init _ st := (st, fun _ _ ↦ none)
  send k v st r :=
    match (hop1Targets st.1.1 st.1.2.1 st.1.2.2.1 r)[k.1]? with
    | none => none
    | some (w, ch) => some (v, w, ch, st.1.2.2.2 ch, decide (st.1.2.1 t ch = some true))
  step k _ st inbox :=
    (st.1, fun k' u ↦ if k' = k then inbox u else st.2 k' u)
  out _ st := st

private theorem hcHop1Prot_rounds {n T : ℕ} (t : Fin T) (M_cap : ℕ) :
    (hcHop1Prot (n := n) t M_cap).rounds = M_cap := by
  rfl

private theorem hcHop1Prot_run {n T : ℕ} (t : Fin T) (M_cap : ℕ) (inp : Fin n → HcNodeState n T) :
    (hcHop1Prot t M_cap).run inp = fun r ↦
      (inp r, fun k v ↦
        match (hop1Targets (inp v).1 (inp v).2.1 (inp v).2.2.1 r)[k.1]? with
        | none => none
        | some (w, ch) =>
            some (v, w, ch, (inp v).2.2.2 ch, decide ((inp v).2.1 t ch = some true))) := by
  have hAt : ∀ (j : ℕ) (hj : j ≤ (hcHop1Prot t M_cap).rounds),
      (∀ v, ((hcHop1Prot t M_cap).runAt inp j hj v).1 = inp v) ∧
      ∀ (r : Fin n) (k : Fin M_cap) (v : Fin n), k.1 < j →
        ((hcHop1Prot t M_cap).runAt inp j hj r).2 k v =
          match (hop1Targets (inp v).1 (inp v).2.1 (inp v).2.2.1 r)[k.1]? with
          | none => none
          | some (w, ch) =>
              some (v, w, ch, (inp v).2.2.2 ch, decide ((inp v).2.1 t ch = some true)) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨fun v ↦ ?_, fun _ _ _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
      rw [CCProtocol.runAt_zero]; rfl
    | succ j ih =>
      rcases ih (Nat.le_of_succ_le hj) with ⟨h1, h2⟩
      refine ⟨fun v ↦ ?_, fun r k v hk ↦ ?_⟩
      · rw [CCProtocol.runAt_succ]; exact h1 v
      · rw [CCProtocol.runAt_succ]
        generalize hprev : (hcHop1Prot t M_cap).runAt inp j (Nat.le_of_succ_le hj) = prev
        dsimp only [hcHop1Prot]
        by_cases hkj : k = ⟨j, hj⟩
        · rw [ite_eq_left hkj, ← hprev, h1 v, hkj]
        · rw [ite_eq_right hkj, ← hprev]
          have hlt : k.1 < j := by
            have hne : k.1 ≠ j := fun h ↦ hkj (Fin.ext h)
            omega
          exact h2 r k v hlt
  funext r
  rw [CCProtocol.run_eq]
  set st := (hcHop1Prot t M_cap).runAt inp (hcHop1Prot t M_cap).rounds le_rfl r
  have hst := hAt (hcHop1Prot t M_cap).rounds le_rfl
  refine Prod.ext (hst.1 r) ?_
  funext k v
  exact hst.2 r k v k.2

private def hcHop2Prot {n T : ℕ} (t : Fin T) (M_cap : ℕ) :
    CCProtocol.{0, 0, 0, 0} n
      (fun _ ↦ HcNodeState n T × (Fin M_cap → Fin n → HardcoreFastMsg n))
      (HardcoreFastMsg n) (fun _ ↦ HcNodeState n T) where
  rounds := M_cap
  State _ :=
    (HcNodeState n T × (Fin M_cap → Fin n → HardcoreFastMsg n)) ×
      (Fin M_cap → Fin n → HardcoreFastMsg n)
  init _ st := (st, fun _ _ ↦ none)
  send k _ st w := (hop2Msgs st.1.2 w)[k.1]?
  step k _ st inbox :=
    (st.1, fun k' r ↦ if k' = k then inbox r else st.2 k' r)
  out w st :=
    let node := st.1.1
    let row := node.1
    let propTape := node.2.1
    let relays := node.2.2.1
    let Xw := node.2.2.2
    let buf2 := st.2
    let nextX (ch : Fin n) : Bool :=
      match propTape t ch with
      | none => Xw ch
      | some c =>
        if ∀ u : Fin n, row u = true →
            ∀ (k : Fin M_cap) (r : Fin n) (xu pu : Bool),
              buf2 k r = some (u, w, ch, xu, pu) →
              (!(Xw ch && pu) && !(c && xu) && !(c && pu)) = true
        then c else Xw ch
    (row, propTape, relays, nextX)

private theorem hcHop2Prot_rounds {n T : ℕ} (t : Fin T) (M_cap : ℕ) :
    (hcHop2Prot (n := n) t M_cap).rounds = M_cap := by
  rfl

private theorem hcHop2Prot_out {n T : ℕ} (t : Fin T) (M_cap : ℕ) (w : Fin n)
    (st : (HcNodeState n T × (Fin M_cap → Fin n → HardcoreFastMsg n)) ×
      (Fin M_cap → Fin n → HardcoreFastMsg n)) :
    (hcHop2Prot t M_cap).out w st =
      (st.1.1.1, st.1.1.2.1, st.1.1.2.2.1, fun ch ↦
        match st.1.1.2.1 t ch with
        | none => st.1.1.2.2.2 ch
        | some c =>
          if ∀ u : Fin n, st.1.1.1 u = true →
              ∀ (k : Fin M_cap) (r : Fin n) (xu pu : Bool),
                st.2 k r = some (u, w, ch, xu, pu) →
                (!(st.1.1.2.2.2 ch && pu) && !(c && xu) && !(c && pu)) = true
          then c else st.1.1.2.2.2 ch) := by
  rfl

private theorem hcHop2Prot_runAt {n T : ℕ} (t : Fin T) (M_cap : ℕ)
    (inp : Fin n → HcNodeState n T × (Fin M_cap → Fin n → HardcoreFastMsg n)) :
    (∀ v, ((hcHop2Prot t M_cap).runAt inp (hcHop2Prot t M_cap).rounds le_rfl v).1 = inp v) ∧
    ∀ (w : Fin n) (k : Fin M_cap) (r : Fin n),
      ((hcHop2Prot t M_cap).runAt inp (hcHop2Prot t M_cap).rounds le_rfl w).2 k r =
        (hop2Msgs (inp r).2 w)[k.1]? := by
  have hAt : ∀ (j : ℕ) (hj : j ≤ (hcHop2Prot t M_cap).rounds),
      (∀ v, ((hcHop2Prot t M_cap).runAt inp j hj v).1 = inp v) ∧
      ∀ (w : Fin n) (k : Fin M_cap) (r : Fin n), k.1 < j →
        ((hcHop2Prot t M_cap).runAt inp j hj w).2 k r =
          (hop2Msgs (inp r).2 w)[k.1]? := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨fun v ↦ ?_, fun _ _ _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
      rw [CCProtocol.runAt_zero]; rfl
    | succ j ih =>
      rcases ih (Nat.le_of_succ_le hj) with ⟨h1, h2⟩
      refine ⟨fun v ↦ ?_, fun w k r hk ↦ ?_⟩
      · rw [CCProtocol.runAt_succ]; exact h1 v
      · rw [CCProtocol.runAt_succ]
        generalize hprev : (hcHop2Prot t M_cap).runAt inp j (Nat.le_of_succ_le hj) = prev
        dsimp only [hcHop2Prot]
        by_cases hkj : k = ⟨j, hj⟩
        · rw [ite_eq_left hkj, ← hprev, h1 r, hkj]
        · rw [ite_eq_right hkj, ← hprev]
          have hlt : k.1 < j := by
            have hne : k.1 ≠ j := fun h ↦ hkj (Fin.ext h)
            omega
          exact h2 w k r hlt
  exact ⟨(hAt _ le_rfl).1, fun w k r ↦ (hAt _ le_rfl).2 w k r k.2⟩

private def hcMacroStepProt {n T : ℕ} (t : Fin T) (M_cap : ℕ) :
    CCProtocol.{0, 0, 0, 0} n (fun _ ↦ HcNodeState n T) (HardcoreFastMsg n)
      (fun _ ↦ HcNodeState n T) :=
  (hcHop1Prot t M_cap).seq (hcHop2Prot t M_cap)

private def hcMultiStepProt {n T : ℕ} (M_cap : ℕ) :
    (k : ℕ) → k ≤ T →
      CCProtocol.{0, 0, 0, 0} n (fun _ ↦ HcNodeState n T) (HardcoreFastMsg n)
        (fun _ ↦ HcNodeState n T)
  | 0, _ =>
      { rounds := 0
        State := fun _ ↦ HcNodeState n T
        init := fun _ st ↦ st
        send := fun k ↦ Fin.elim0 k
        step := fun k ↦ Fin.elim0 k
        out := fun _ st ↦ st }
  | k + 1, hk =>
      (hcMultiStepProt M_cap k (Nat.le_of_succ_le hk)).seq (hcMacroStepProt ⟨k, hk⟩ M_cap)

private theorem hcMultiStepProt_rounds {n T : ℕ} (M_cap : ℕ) (k : ℕ) (hk : k ≤ T) :
    (hcMultiStepProt (n := n) (T := T) M_cap k hk).rounds = k * (2 * M_cap) := by
  induction k with
  | zero => simp [hcMultiStepProt]
  | succ k ih =>
    unfold hcMultiStepProt hcMacroStepProt
    rw [CCProtocol.rounds_seq, CCProtocol.rounds_seq, hcHop1Prot_rounds, hcHop2Prot_rounds,
      ih (Nat.le_of_succ_le hk)]
    ring

/-- Good routing event `GoodRouting G propTape relays M_cap`: every hop-1 link `(v, r)` and every
hop-2 link `(r, w)` carries at most `M_cap` active edge-chain triples. -/
def GoodRouting {n T : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (propTape : Fin n → Fin T → Fin n → Option Bool)
    (relays : Fin n → Fin n → Fin n → Fin n) (M_cap : ℕ) : Prop :=
  (∀ v r : Fin n,
    (Finset.univ.filter fun p : Fin n × Fin n ↦
      G.Adj v p.1 ∧ isActiveChain (propTape v) p.2 = true ∧ relays v p.1 p.2 = r).card ≤ M_cap) ∧
  (∀ r w : Fin n,
    (Finset.univ.filter fun p : Fin n × Fin n ↦
      G.Adj p.1 w ∧ isActiveChain (propTape p.1) p.2 = true ∧ relays p.1 w p.2 = r).card ≤ M_cap)

/-- Unfolding characterization of `GoodRouting` into Hop-1 and Hop-2 link load bounds. -/
theorem goodRouting_iff {n T : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (propTape : Fin n → Fin T → Fin n → Option Bool)
    (relays : Fin n → Fin n → Fin n → Fin n) (M_cap : ℕ) :
    GoodRouting G propTape relays M_cap ↔
      (∀ v r : Fin n,
        (Finset.univ.filter fun p : Fin n × Fin n ↦
          G.Adj v p.1 ∧ isActiveChain (propTape v) p.2 = true ∧
            relays v p.1 p.2 = r).card ≤ M_cap) ∧
      (∀ r w : Fin n,
        (Finset.univ.filter fun p : Fin n × Fin n ↦
          G.Adj p.1 w ∧ isActiveChain (propTape p.1) p.2 = true ∧
            relays p.1 w p.2 = r).card ≤ M_cap) :=
  Iff.rfl

private theorem hcMacroStepProt_exact {n T : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (propTape : Fin n → Fin T → Fin n → Option Bool)
    (relays : Fin n → Fin n → Fin n → Fin n) (M_cap : ℕ)
    (hGood : GoodRouting G propTape relays M_cap) (t : Fin T)
    (X : Fin n → Fin n → Bool)
    (hInactive : ∀ v ch, isActiveChain (propTape v) ch = false → X ch v = false) :
    (hcMacroStepProt t M_cap).run
        (fun v ↦ (fun w ↦ decide (G.Adj v w), propTape v, relays v, fun ch ↦ X ch v)) =
      fun v ↦ (fun w ↦ decide (G.Adj v w), propTape v, relays v,
        fun ch ↦ hardcoreDetUpdate G (X ch) (fun u ↦ propTape u t ch) v) := by
  set inp : Fin n → HcNodeState n T :=
    fun v ↦ (fun w ↦ decide (G.Adj v w), propTape v, relays v, fun ch ↦ X ch v)
  let rowOf (v : Fin n) : Fin n → Bool := fun w ↦ decide (G.Adj v w)
  unfold hcMacroStepProt
  rw [CCProtocol.run_seq, hcHop1Prot_run]
  set mid : Fin n → HcNodeState n T × (Fin M_cap → Fin n → HardcoreFastMsg n) :=
    fun r ↦ (inp r, fun k v ↦
      match (hop1Targets (inp v).1 (inp v).2.1 (inp v).2.2.1 r)[k.1]? with
      | none => none
      | some (w, ch) =>
          some (v, w, ch, (inp v).2.2.2 ch, decide ((inp v).2.1 t ch = some true)))
  rcases hcHop2Prot_runAt t M_cap mid with ⟨hmid1, hmid2⟩
  funext w
  rw [CCProtocol.run_eq]
  dsimp only
  set stW : (HcNodeState n T × (Fin M_cap → Fin n → HardcoreFastMsg n)) ×
      (Fin M_cap → Fin n → HardcoreFastMsg n) :=
    (hcHop2Prot t M_cap).runAt mid (hcHop2Prot t M_cap).rounds le_rfl w
  have hstW1 : stW.1 = mid w := hmid1 w
  have hstW2 : ∀ (k : Fin M_cap) (r : Fin n), stW.2 k r = (hop2Msgs (mid r).2 w)[k.1]? :=
    fun k r ↦ hmid2 w k r
  refine Eq.trans (hcHop2Prot_out t M_cap w stW) ?_
  rw [hstW1]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  funext ch
  dsimp only [mid, inp]
  rw [hardcoreDetUpdate_eq_flagCheck G (X ch) (fun u ↦ propTape u t ch) w]
  cases hσw : propTape w t ch with
  | none => rfl
  | some c =>
    have hiff :
        (∀ u : Fin n, decide (G.Adj w u) = true →
          ∀ (k : Fin M_cap) (r : Fin n) (xu pu : Bool),
            stW.2 k r = some (u, w, ch, xu, pu) →
            (!(X ch w && pu) && !(c && xu) && !(c && pu)) = true) ↔
        (∀ u : Fin n, G.Adj w u →
          (!(X ch w && decide (propTape u t ch = some true)) && !(c && X ch u) &&
            !(c && decide (propTape u t ch = some true))) = true) := by
      have hsound : ∀ (k : Fin M_cap) (r u : Fin n) (xu pu : Bool),
          stW.2 k r = some (u, w, ch, xu, pu) →
          xu = X ch u ∧ pu = decide (propTape u t ch = some true) := by
        intro k r u xu pu hbuf
        rw [hstW2 k r] at hbuf
        have hmem : (u, w, ch, xu, pu) ∈ hop2Msgs (mid r).2 w := List.mem_of_getElem? hbuf
        rcases (mem_hop2Msgs_iff (mid r).2 w (u, w, ch, xu, pu)).mp hmem with ⟨_, k1, v1, hv1⟩
        dsimp only [mid, inp] at hv1
        cases htarg : (hop1Targets (rowOf v1) (propTape v1) (relays v1) r)[k1.1]? with
        | none => simp [rowOf, htarg] at hv1
        | some p =>
          rcases p with ⟨w', ch'⟩
          simp only [rowOf, htarg, Option.some.injEq, Prod.mk.injEq] at hv1
          rcases hv1 with ⟨rfl, rfl, rfl, hxu, hpu⟩
          exact ⟨hxu.symm, hpu.symm⟩
      have hcompl : ∀ u : Fin n, G.Adj w u → isActiveChain (propTape u) ch = true →
          ∃ (k : Fin M_cap) (r : Fin n),
            stW.2 k r =
              some (u, w, ch, X ch u, decide (propTape u t ch = some true)) := by
        intro u hwu hact
        set r := relays u w ch
        have hmem1 : (w, ch) ∈ hop1Targets (rowOf u) (propTape u) (relays u) r :=
          (mem_hop1Targets_iff _ _ _ _ _).mpr ⟨decide_eq_true hwu.symm, hact, rfl⟩
        have hlen1 : (hop1Targets (rowOf u) (propTape u) (relays u) r).length ≤ M_cap := by
          rw [length_hop1Targets_eq_card]
          have hfeq :
              (Finset.univ.filter fun p : Fin n × Fin n ↦
                rowOf u p.1 = true ∧ isActiveChain (propTape u) p.2 = true ∧
                  relays u p.1 p.2 = r) =
              Finset.univ.filter fun p : Fin n × Fin n ↦
                G.Adj u p.1 ∧ isActiveChain (propTape u) p.2 = true ∧ relays u p.1 p.2 = r := by
            ext p; simp [rowOf]
          rw [hfeq]
          exact hGood.1 u r
        rcases List.mem_iff_getElem.mp hmem1 with ⟨i1, hi1lt, hi1eq⟩
        let k1 : Fin M_cap := ⟨i1, lt_of_lt_of_le hi1lt hlen1⟩
        have hmid_k1 :
            (mid r).2 k1 u = some (u, w, ch, X ch u, decide (propTape u t ch = some true)) := by
          dsimp only [mid, inp, k1]
          change (match (hop1Targets (rowOf u) (propTape u) (relays u) r)[i1]? with
            | none => none
            | some (w', ch') =>
                some (u, w', ch', X ch' u, decide (propTape u t ch' = some true))) = _
          rw [List.getElem?_eq_getElem hi1lt, hi1eq]
        have hmem2 : (u, w, ch, X ch u, decide (propTape u t ch = some true)) ∈
            hop2Msgs (mid r).2 w :=
          (mem_hop2Msgs_iff _ _ _).mpr ⟨rfl, k1, u, hmid_k1⟩
        have hlen2 : (hop2Msgs (mid r).2 w).length ≤ M_cap := by
          have hnodup2 : (hop2Msgs (mid r).2 w).Nodup := by
            let f : Fin M_cap × Fin n → Option (Fin n × Fin n × Fin n × Bool × Bool) := fun ku ↦
              match (mid r).2 ku.1 ku.2 with
              | some (src, dst, ch', xsrc, psrc) =>
                  if dst = w then some (src, dst, ch', xsrc, psrc) else none
              | none => none
            have hflat : hop2Msgs (mid r).2 w =
                ((List.finRange M_cap).flatMap fun k ↦
                  (List.finRange n).map fun u' ↦ (k, u')).filterMap f := by
              unfold hop2Msgs
              rw [List.filterMap_flatMap]
              congr 1; funext k
              rw [List.filterMap_map]
              rfl
            rw [hflat]
            have hnodupPairs :
                ((List.finRange M_cap).flatMap fun k ↦
                  (List.finRange n).map fun u' ↦ (k, u')).Nodup := by
              refine (List.nodup_flatMap).mpr ⟨fun k _ ↦ (List.nodup_finRange n).map
                (fun _ _ h ↦ by simpa using h), ?_⟩
              refine (List.nodup_finRange M_cap).pairwise_of_forall_ne fun k₁ _ k₂ _ hne ↦ ?_
              intro p hp1 hp2
              rw [List.mem_map] at hp1 hp2
              rcases hp1 with ⟨_, _, rfl⟩
              rcases hp2 with ⟨_, _, h⟩
              exact hne (congrArg Prod.fst h).symm
            refine List.Nodup.filterMap ?_ hnodupPairs
            intro ⟨k₁, u₁⟩ ⟨k₂, u₂⟩ m hm1 hm2
            dsimp only [f, mid, inp] at hm1 hm2
            cases h1 : (hop1Targets (rowOf u₁) (propTape u₁) (relays u₁) r)[k₁.1]? with
            | none => simp [rowOf, h1] at hm1
            | some p1 =>
              cases h2 : (hop1Targets (rowOf u₂) (propTape u₂) (relays u₂) r)[k₂.1]? with
              | none => simp [rowOf, h2] at hm2
              | some p2 =>
                simp only [rowOf, h1] at hm1
                simp only [rowOf, h2] at hm2
                by_cases hd1 : p1.1 = w
                swap
                · simp [hd1] at hm1
                by_cases hd2 : p2.1 = w
                swap
                · simp [hd2] at hm2
                simp only [hd1, ite_true] at hm1
                simp only [hd2, ite_true] at hm2
                injection hm1 with hm1'
                injection hm2 with hm2'
                have hmEq := hm1'.trans hm2'.symm
                have huEq : u₁ = u₂ := congrArg Prod.fst hmEq
                subst huEq
                have hpEq : p1 = p2 := Prod.ext (hd1.trans hd2.symm)
                  (congrArg (fun x ↦ x.2.2.1) hmEq)
                subst hpEq
                have hk1lt :
                    k₁.1 < (hop1Targets (rowOf u₁) (propTape u₁) (relays u₁) r).length := by
                  by_contra hge
                  rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h1
                  cases h1
                have hk2lt :
                    k₂.1 < (hop1Targets (rowOf u₁) (propTape u₁) (relays u₁) r).length := by
                  by_contra hge
                  rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h2
                  cases h2
                rw [List.getElem?_eq_getElem hk1lt, Option.some.injEq] at h1
                rw [List.getElem?_eq_getElem hk2lt, Option.some.injEq] at h2
                have hkEq : k₁.1 = k₂.1 :=
                  (List.Nodup.getElem_inj_iff (nodup_hop1Targets _ _ _ _)).mp (h1.trans h2.symm)
                exact Prod.ext (Fin.ext hkEq) rfl
          rw [← List.toFinset_card_of_nodup hnodup2]
          refine le_trans ?_ (hGood.2 r w)
          refine Finset.card_le_card_of_injOn (fun m ↦ (m.1, m.2.2.1)) ?_ ?_
          · intro m hm
            rw [Finset.mem_coe, List.mem_toFinset, mem_hop2Msgs_iff] at hm
            rcases hm with ⟨hdst, k', u', hu'⟩
            dsimp only [mid, inp] at hu'
            cases ht : (hop1Targets (rowOf u') (propTape u') (relays u') r)[k'.1]? with
            | none => simp [rowOf, ht] at hu'
            | some p =>
              simp only [rowOf, ht, Option.some.injEq] at hu'
              subst hu'
              dsimp only at hdst
              subst hdst
              have hpMem : p ∈ hop1Targets (rowOf u') (propTape u') (relays u') r :=
                List.mem_of_getElem? ht
              rcases (mem_hop1Targets_iff _ _ _ _ _).mp hpMem with ⟨hadj, hact', hrel'⟩
              exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, of_decide_eq_true hadj, hact', hrel'⟩)
          · intro m₁ hm₁ m₂ hm₂ hEq
            rw [Finset.mem_coe, List.mem_toFinset, mem_hop2Msgs_iff] at hm₁ hm₂
            rcases hm₁ with ⟨hd1, k₁, u₁, hu₁⟩
            rcases hm₂ with ⟨hd2, k₂, u₂, hu₂⟩
            dsimp only [mid, inp] at hu₁ hu₂
            cases h1 : (hop1Targets (rowOf u₁) (propTape u₁) (relays u₁) r)[k₁.1]? with
            | none => simp [rowOf, h1] at hu₁
            | some p1 =>
              cases h2 : (hop1Targets (rowOf u₂) (propTape u₂) (relays u₂) r)[k₂.1]? with
              | none => simp [rowOf, h2] at hu₂
              | some p2 =>
                simp only [rowOf, h1, Option.some.injEq] at hu₁
                simp only [rowOf, h2, Option.some.injEq] at hu₂
                subst hu₁; subst hu₂
                dsimp only at hd1 hd2 hEq
                rcases Prod.mk.inj hEq with ⟨rfl, hchEq⟩
                rw [hd1, hd2, hchEq]
        rcases List.mem_iff_getElem.mp hmem2 with ⟨i2, hi2lt, hi2eq⟩
        refine ⟨⟨i2, lt_of_lt_of_le hi2lt hlen2⟩, r, ?_⟩
        rw [hstW2 ⟨i2, lt_of_lt_of_le hi2lt hlen2⟩ r, List.getElem?_eq_getElem hi2lt, hi2eq]
      constructor
      · intro h u hwu
        by_cases hact : isActiveChain (propTape u) ch = true
        · rcases hcompl u hwu hact with ⟨k, r, hbuf⟩
          exact h u (decide_eq_true hwu) k r _ _ hbuf
        · have hactF : isActiveChain (propTape u) ch = false := by
            cases hb : isActiveChain (propTape u) ch <;> simp_all
          have hXu : X ch u = false := hInactive u ch hactF
          have hpu : decide (propTape u t ch = some true) = false := by
            rw [decide_eq_false_iff_not]
            intro htrue
            have hactT : isActiveChain (propTape u) ch = true :=
              (isActiveChain_eq_true_iff _ _).mpr ⟨t, htrue⟩
            rw [hactF] at hactT; cases hactT
          simp [hXu, hpu]
      · intro h u hwuD k r xu pu hbuf
        rcases hsound k r u xu pu hbuf with ⟨rfl, rfl⟩
        exact h u (of_decide_eq_true hwuD)
    dsimp only
    by_cases hcond : ∀ u : Fin n, G.Adj w u →
        (!(X ch w && decide (propTape u t ch = some true)) && !(c && X ch u) &&
          !(c && decide (propTape u t ch = some true))) = true
    · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond]
    · rw [ite_eq_right (fun h ↦ hcond (hiff.mp h)), ite_eq_right hcond]

private theorem hcMultiStepProt_exact {n T : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (propTape : Fin n → Fin T → Fin n → Option Bool)
    (relays : Fin n → Fin n → Fin n → Fin n) (M_cap : ℕ)
    (hGood : GoodRouting G propTape relays M_cap) (k : ℕ) (hk : k ≤ T) :
    (hcMultiStepProt M_cap k hk).run
        (fun v ↦ (fun w ↦ decide (G.Adj v w), propTape v, relays v, fun _ ↦ false)) =
      fun v ↦ (fun w ↦ decide (G.Adj v w), propTape v, relays v,
        fun ch ↦ hardcoreDetSteps G (fun _ ↦ false) k
          (fun j u ↦ propTape u ⟨j.1, by omega⟩ ch) v) := by
  induction k with
  | zero =>
    funext v
    unfold hcMultiStepProt
    rw [CCProtocol.run_eq, CCProtocol.runAt_zero]
    rfl
  | succ k ih =>
    unfold hcMultiStepProt
    rw [CCProtocol.run_seq, ih (Nat.le_of_succ_le hk)]
    have hInact : ∀ v ch, isActiveChain (propTape v) ch = false →
        hardcoreDetSteps G (fun _ ↦ false) k
          (fun j u ↦ propTape u ⟨j.1, by omega⟩ ch) v = false := by
      intro v ch hactF
      refine hardcoreDetSteps_false_of_never_true G k _ v fun j htrue ↦ ?_
      have hactT : isActiveChain (propTape v) ch = true :=
        (isActiveChain_eq_true_iff _ _).mpr ⟨⟨j.1, by omega⟩, htrue⟩
      rw [hactF] at hactT; cases hactT
    exact hcMacroStepProt_exact G propTape relays M_cap hGood ⟨k, hk⟩
      (fun ch u ↦ hardcoreDetSteps G (fun _ ↦ false) k
        (fun j u' ↦ propTape u' ⟨j.1, by omega⟩ ch) u)
      hInact

/-- Randomized `2 · T · M_cap`-round Congested Clique protocol simulating `T` steps of `n`
independent hardcore chains with per-chain fugacities `lamVec : Fin n → ℝ≥0` and activation
probability `p`, using independent per-machine proposal tapes and uniform Valiant relays. -/
noncomputable def hardcoreFastBatchProt {n : ℕ} (hn : 1 ≤ n) (T M_cap : ℕ)
    (lamVec : Fin n → ℝ≥0) (p : ℝ≥0) :
    RandCCProtocol.{0, 0, 0, 0, 0} n (fun _ ↦ Fin n → Bool)
      (HardcoreFastMsg n) (fun _ ↦ Fin n → Bool) where
  Rand _ := (Fin T → Fin n → Option Bool) × (Fin n → Fin n → Fin n)
  finiteRand _ := inferInstance
  randPMF _ :=
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    (pi fun _ : Fin T ↦ pi fun ch : Fin n ↦ hcPropPMF (lamVec ch) p).bind fun σv ↦
      (pi fun _ : Fin n ↦ pi fun _ : Fin n ↦ uniformOfFintype (Fin n)).map (σv, ·)
  protocol :=
    ((hcMultiStepProt M_cap T le_rfl).comapInput
      (fun _ x ↦ (x.1, x.2.1, x.2.2, fun _ ↦ false))).mapOut fun _ st ↦ st.2.2.2

theorem hardcoreFastBatchProt_rounds {n : ℕ} (hn : 1 ≤ n) (T M_cap : ℕ)
    (lamVec : Fin n → ℝ≥0) (p : ℝ≥0) :
    (hardcoreFastBatchProt hn T M_cap lamVec p).rounds = T * (2 * M_cap) := by
  unfold hardcoreFastBatchProt
  rw [RandCCProtocol.rounds_eq]
  dsimp only
  rw [CCProtocol.rounds_mapOut, CCProtocol.rounds_comapInput, hcMultiStepProt_rounds]

/-- Deterministic output function of `hardcoreFastBatchProt` on a global proposal/relay pair. -/
def hardcoreFastBatchEval {n : ℕ} (T M_cap : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (sr : (Fin n → Fin T → Fin n → Option Bool) × (Fin n → Fin n → Fin n → Fin n)) :
    Fin n → Fin n → Bool :=
  (((hcMultiStepProt M_cap T le_rfl).comapInput
    (fun _ x ↦ (x.1, x.2.1, x.2.2, fun _ ↦ false))).mapOut fun _ st ↦ st.2.2.2).run
      (fun v ↦ (fun w ↦ decide (G.Adj v w), (sr.1 v, sr.2 v)))

theorem hardcoreFastBatchProt_runPMF_eq_joint {n : ℕ} (hn : 1 ≤ n) (T M_cap : ℕ)
    (lamVec : Fin n → ℝ≥0) (p : ℝ≥0) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let propDist : PMF (Fin n → Fin T → Fin n → Option Bool) :=
      pi fun _ : Fin n ↦ pi fun _ : Fin T ↦ pi fun ch : Fin n ↦ hcPropPMF (lamVec ch) p
    let relDist : PMF (Fin n → Fin n → Fin n → Fin n) :=
      pi fun _ : Fin n ↦ pi fun _ : Fin n ↦ pi fun _ : Fin n ↦ uniformOfFintype (Fin n)
    (hardcoreFastBatchProt hn T M_cap lamVec p).runPMF (fun v w ↦ decide (G.Adj v w)) =
      (propDist.bind fun σ ↦ relDist.map (σ, ·)).map (hardcoreFastBatchEval T M_cap G) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  unfold hardcoreFastBatchProt
  rw [RandCCProtocol.runPMF_eq]
  dsimp only
  have hpi :
      (pi fun _ : Fin n ↦
          (pi fun _ : Fin T ↦ pi fun ch : Fin n ↦ hcPropPMF (lamVec ch) p).bind fun σv ↦
            (pi fun _ : Fin n ↦ pi fun _ : Fin n ↦ uniformOfFintype (Fin n)).map (σv, ·)) =
        ((pi fun _ : Fin n ↦ pi fun _ : Fin T ↦ pi fun ch : Fin n ↦ hcPropPMF (lamVec ch) p).bind
          fun σ ↦
            (pi fun _ : Fin n ↦ pi fun _ : Fin n ↦ pi fun _ : Fin n ↦
              uniformOfFintype (Fin n)).map (σ, ·)).map (fun sr v ↦ (sr.1 v, sr.2 v)) := by
    rw [Cslib.Probability.PMF.pi_bind, PMF.map_bind]
    congr 1; funext σ
    rw [Cslib.Probability.PMF.pi_map, PMF.map_comp]
    rfl
  rw [hpi, PMF.map_comp]
  rfl

theorem hardcoreFastBatchEval_exact_on_goodRouting {n T M_cap : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj]
    (σ : Fin n → Fin T → Fin n → Option Bool) (rel : Fin n → Fin n → Fin n → Fin n)
    (hGood : GoodRouting G σ rel M_cap) :
    hardcoreFastBatchEval T M_cap G (σ, rel) =
      fun v ch ↦ hardcoreDetSteps G (fun _ ↦ false) T (fun t u ↦ σ u t ch) v := by
  unfold hardcoreFastBatchEval
  rw [CCProtocol.run_mapOut, CCProtocol.run_comapInput]
  have hex := hcMultiStepProt_exact G σ rel M_cap hGood T le_rfl
  exact congrArg (fun f v ↦ (f v).2.2.2) hex

end ValiantProtocol

end Papers.arxiv_2508_13083
