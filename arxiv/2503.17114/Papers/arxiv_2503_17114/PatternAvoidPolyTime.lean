module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neha Kuntewar, Jayalal Sarma, "Range
   Avoidance in Boolean Circuits via Turan-type Bounds", arXiv:2503.17114,
   https://arxiv.org/abs/2503.17114. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Encoding.EvaluationTime
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2503_17114.CircuitSupportPolyTime
public import Papers.arxiv_2503_17114.CrownBound3
public import Papers.arxiv_2503_17114.Defs
public import Papers.arxiv_2503_17114.ExtremalBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Papers.arxiv_2503_17114.HypergraphColorings
import Papers.arxiv_2503_17114.WicketTheorem

/-!
# Pattern-Based Polynomial-Time Range Avoidance Algorithms

This module proves the paper's pattern-based deterministic polynomial-time (`FP`) range-avoidance
theorems using the support-extraction and small-input primitives from `CircuitSupportPolyTime`:

* `Papers.arxiv_2503_17114.cor_majcoloring` (`Corollary \ref{cor:majcoloring}`): deterministic
  polynomial-time range avoidance for `1-Inter_3` majority circuits with `m > n` and `m ≥ ε n^2`
  (`ε > 0`), combining `thm_wicket` (`[Sol23]`), constant-arity `5`-tuple wicket search, and
  `bruteForceAvoid` below the Solymosi threshold `N₀(ε)`.
* `Papers.arxiv_2503_17114.prop_warmup2_andOr_avoid` (Warm-up 2): deterministic polynomial-time
  range avoidance for linear `{And_k, Or_k}` circuits (`k ≥ 3`) above the crown threshold
  `k * (k - 2) * (n - s) < (k - 1) * m`.
* `Papers.arxiv_2503_17114.thm_oneinter_k_of_grid_embed` (Section 4.3 non-vacuous theorem):
  deterministic polynomial-time range avoidance for `1-Inter_k` circuits (`k ≥ 2`) whose circuit
  hypergraph embeds the `k × k` grid `gridHypergraph k`.
-/

public section

namespace Papers.arxiv_2503_17114

open Cslib Cslib.Circuits Finset TauCeti TauCeti.UniformHypergraph
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### 4. `Corollary \ref{cor:majcoloring}`: `1-Inter_3-Avoid` in `FP` for `m ≥ ε n^2` -/

/-- Decidable check that a `5`-tuple `[r0, r1, r2, c0, c1]` of output indices forms a wicket in
the support table `supps`. -/
@[expose]
def isWicketTuple (supps : List (List ℕ)) (t : List ℕ) : Bool :=
  let r0 := supps.getD (t.getD 0 0) []
  let r1 := supps.getD (t.getD 1 0) []
  let r2 := supps.getD (t.getD 2 0) []
  let c0 := supps.getD (t.getD 3 0) []
  let c1 := supps.getD (t.getD 4 0) []
  (r0.length == 3) && (r1.length == 3) && (r2.length == 3) &&
    (c0.length == 3) && (c1.length == 3) &&
    !listsMeet r0 r1 && !listsMeet r0 r2 && !listsMeet r1 r2 &&
    !listsMeet c0 c1 &&
    listsMeet r0 c0 && listsMeet r1 c0 && listsMeet r2 c0 &&
    listsMeet r0 c1 && listsMeet r1 c1 && listsMeet r2 c1

/-- Deterministic polynomial-time `1-Inter_3` wicket-based range-avoidance algorithm for
parameter threshold `N₀`. -/
@[expose]
def solveOneInter3Wicket (N₀ : ℕ) (c : MultiMonotoneCircuit) : List Bool :=
  if c.1 < N₀ then
    bruteForceAvoid N₀ Monotone.interpretation c
  else
    let supps := outputSupportsCode c.1 c.2.2.code
    let found := (tuplesOfLength 5 c.2.1).find? (isWicketTuple supps)
    match found with
    | some t =>
        boolListOfAssign c.2.1
          [(t.getD 0 0, false), (t.getD 1 0, false), (t.getD 2 0, false),
           (t.getD 3 0, true), (t.getD 4 0, true)]
    | none => List.replicate c.2.1 false

private theorem computableInPolyTime_isWicketTuple :
    ComputableInPolyTime (fun p : List (List ℕ) × List ℕ => isWicketTuple p.1 p.2)
      (encPair (encList (encList encNat)) (encList encNat)) encBool := by
  let encS := encList encNat
  let encSS := encList encS
  have getS (k : ℕ) : ComputableInPolyTime
      (fun p : List (List ℕ) × List ℕ => p.1.getD (p.2.getD k 0) [])
      (encPair encSS encS) encS :=
    listGetD_binary [] (fst encSS encS) (listGetDWithInput (snd encSS encS) (const k) 0)
  have len3 (k : ℕ) : ComputableInPolyTime
      (fun p : List (List ℕ) × List ℕ => (p.1.getD (p.2.getD k 0) []).length == 3)
      (encPair encSS encS) encBool :=
    ((length_list encNat).comp (getS k)).beq (const 3)
  have meet (a b : ℕ) : ComputableInPolyTime
      (fun p : List (List ℕ) × List ℕ =>
        listsMeet (p.1.getD (p.2.getD a 0) []) (p.1.getD (p.2.getD b 0) []))
      (encPair encSS encS) encBool :=
    computableInPolyTime_listsMeet.comp ((getS a).prod (getS b))
  unfold isWicketTuple
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and'
    (bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and'
      (len3 0) (len3 1)) (len3 2)) (len3 3)) (len3 4))
      (bool_not.comp (meet 0 1))) (bool_not.comp (meet 0 2))) (bool_not.comp (meet 1 2)))
      (bool_not.comp (meet 3 4)))
      (meet 0 3)) (meet 1 3)) (meet 2 3))
      (meet 0 4)) (meet 1 4)) (meet 2 4)

private theorem computableInPolyTime_solveOneInter3Wicket (N₀ : ℕ) :
    ComputableInPolyTime (solveOneInter3Wicket N₀) encMultiMonotoneCircuit encBits := by
  have hview := computableInPolyTime_multiCircuit_view (σ := Monotone.signature) Monotone.encOp
  have hn : ComputableInPolyTime (fun c : MultiMonotoneCircuit => c.1)
      encMultiMonotoneCircuit encUnary := hview.fst'
  have hm : ComputableInPolyTime (fun c : MultiMonotoneCircuit => c.2.1)
      encMultiMonotoneCircuit encUnary := hview.snd'.fst'
  have hcond : ComputableInPolyTime (fun c : MultiMonotoneCircuit => decide (c.1 < N₀))
      encMultiMonotoneCircuit encBool := unary_lt' hn (const N₀)
  have hbf := computableInPolyTime_bruteForceAvoid Monotone.encOp N₀ Monotone.interpretation
  have hsupps := computableInPolyTime_outputSupportsCode (σ := Monotone.signature) Monotone.encOp
  have htup := (computableInPolyTime_tuplesOfLength 5).comp hm
  have hfind : ComputableInPolyTime
      (fun c : MultiMonotoneCircuit =>
        (tuplesOfLength 5 c.2.1).find? (isWicketTuple (outputSupportsCode c.1 c.2.2.code)))
      encMultiMonotoneCircuit (encOption (encList encNat)) := by
    refine findWithInput htup ?_
    exact computableInPolyTime_isWicketTuple.comp ((hsupps.comp (fst _ _)).prod (snd _ _))
  have hsome : ComputableInPolyTime
      (fun p : MultiMonotoneCircuit × List ℕ =>
        boolListOfAssign p.1.2.1
          [(p.2.getD 0 0, false), (p.2.getD 1 0, false), (p.2.getD 2 0, false),
           (p.2.getD 3 0, true), (p.2.getD 4 0, true)])
      (encPair encMultiMonotoneCircuit (encList encNat)) encBits := by
    have getI (k : ℕ) : ComputableInPolyTime
        (fun p : MultiMonotoneCircuit × List ℕ => p.2.getD k 0)
        (encPair encMultiMonotoneCircuit (encList encNat)) encNat :=
      listGetDWithInput (snd _ _) (const k) 0
    have hassign : ComputableInPolyTime
        (fun p : MultiMonotoneCircuit × List ℕ =>
          [(p.2.getD 0 0, false), (p.2.getD 1 0, false), (p.2.getD 2 0, false),
           (p.2.getD 3 0, true), (p.2.getD 4 0, true)])
        (encPair encMultiMonotoneCircuit (encList encNat))
        (encList (encPair encNat encBool)) :=
      cons' ((getI 0).prod (const false))
        (cons' ((getI 1).prod (const false))
          (cons' ((getI 2).prod (const false))
            (cons' ((getI 3).prod (const true))
              (cons' ((getI 4).prod (const true)) (const [])))))
    exact computableInPolyTime_boolListOfAssign.comp ((hm.comp (fst _ _)).prod hassign)
  have hnone : ComputableInPolyTime
      (fun c : MultiMonotoneCircuit => List.replicate c.2.1 false)
      encMultiMonotoneCircuit encBits :=
    (bits_encList_polyTime encBool).2.comp (ComputableInPolyTime.replicate hm (const false))
  have hmain : ComputableInPolyTime
      (fun c : MultiMonotoneCircuit =>
        match (tuplesOfLength 5 c.2.1).find?
            (isWicketTuple (outputSupportsCode c.1 c.2.2.code)) with
        | some t =>
            boolListOfAssign c.2.1
              [(t.getD 0 0, false), (t.getD 1 0, false), (t.getD 2 0, false),
               (t.getD 3 0, true), (t.getD 4 0, true)]
        | none => List.replicate c.2.1 false)
      encMultiMonotoneCircuit encBits := by
    refine (optionElimWithInput (body := fun c t =>
      boolListOfAssign c.2.1
        [(t.getD 0 0, false), (t.getD 1 0, false), (t.getD 2 0, false),
         (t.getD 3 0, true), (t.getD 4 0, true)]) hfind hnone hsome).of_enc_eq fun c => ?_
    cases (tuplesOfLength 5 c.2.1).find? (isWicketTuple (outputSupportsCode c.1 c.2.2.code)) <;>
      rfl
  refine (hcond.ite hbf hmain).of_enc_eq fun c => ?_
  simp only [solveOneInter3Wicket, decide_eq_true_eq]

private theorem listsMeet_outputSupports_iff {σ : Signature} {n m : ℕ} (c : Circuit σ n m)
    (a b : Fin m) :
    listsMeet ((outputSupportsCode n c.code).getD a.val [])
        ((outputSupportsCode n c.code).getD b.val []) = true ↔
      (c.program.wireSupport (c.outputs a) ∩ c.program.wireSupport (c.outputs b)).Nonempty := by
  have hspec := outputSupportsCode_spec c
  rw [listsMeet_eq_true_iff]
  constructor
  · rintro ⟨v, hva, hvb⟩
    obtain ⟨ha, hma⟩ := (hspec.2.2.1 a v).mp hva
    obtain ⟨hb, hmb⟩ := (hspec.2.2.1 b v).mp hvb
    exact ⟨⟨v, ha⟩, Finset.mem_inter.mpr ⟨hma, hmb⟩⟩
  · rintro ⟨v, hv⟩
    obtain ⟨hva, hvb⟩ := Finset.mem_inter.mp hv
    exact ⟨v.val, (hspec.2.2.1 a v.val).mpr ⟨v.isLt, hva⟩,
      (hspec.2.2.1 b v.val).mpr ⟨v.isLt, hvb⟩⟩

/-- **Corollary (`cor:majcoloring`)**: For every `ε > 0`, range avoidance for `1-Inter_3`
majority circuits with `m > n` and `m ≥ ε n^2` is solvable in deterministic polynomial time `FP`
(and hence `FP^NP`). -/
theorem cor_majcoloring {ε : ℝ} (hε : 0 < ε) :
    SolvesAvoidOn
      (fun c : MultiMonotoneCircuit =>
        c.1 < c.2.1 ∧ IsOneIntersectMaj 3 c.2.2 ∧ ε * (c.1 : ℝ) ^ 2 ≤ (c.2.1 : ℝ))
      Monotone.interpretation Monotone.encOp := by
  classical
  obtain ⟨N₀, hN₀⟩ := thm_wicket ε hε
  refine ⟨solveOneInter3Wicket N₀, computableInPolyTime_solveOneInter3Wicket N₀, fun c hc => ?_⟩
  obtain ⟨hmn, ⟨hmaj, hlin⟩, hquad⟩ := hc
  dsimp only [solveOneInter3Wicket]
  split_ifs with hlt
  · exact bruteForceAvoid_avoids Monotone.interpretation c hlt hmn
  · have hNle : N₀ ≤ c.1 := Nat.le_of_not_lt hlt
    have hk : ∀ j : Fin c.2.1, #(c.2.2.program.wireSupport (c.2.2.outputs j)) = 3 :=
      fun j => (hmaj j).1
    have ⟨hHlin, hHcard⟩ := circuitHypergraph_isLinear_and_card c.2.2 hk (by decide) hlin
    have hHedges : ε * (c.1 : ℝ) ^ 2 ≤ (#(circuitHypergraph c.2.2 hk).edges : ℝ) := by
      rw [hHcard]; exact hquad
    have hemb := hN₀ c.1 (circuitHypergraph c.2.2 hk) hNle hHlin hHedges
    obtain ⟨φ, hφ⟩ := embeds_iff.mp hemb
    rcases isEmbed_iff.mp hφ with ⟨hφ_inj, hφ_hom⟩
    have hspec := outputSupportsCode_spec c.2.2
    set supps := outputSupportsCode c.1 c.2.2.code
    -- Extract the 5 output indices corresponding to the embedded wicket edges.
    have hex_idx : ∀ e ∈ wicketHypergraph.edges,
        ∃ j : Fin c.2.1, c.2.2.program.wireSupport (c.2.2.outputs j) = e.image φ := fun e he => by
      have hmem : e.image φ ∈ (circuitHypergraph c.2.2 hk).edges := (isHom_iff.mp hφ_hom) e he
      exact (mem_edges_circuitHypergraph_iff c.2.2 hk _).mp hmem
    obtain ⟨jr0, hjr0⟩ :=
      hex_idx (rowEdge 3 0) ((mem_edges_wicketHypergraph_iff _).mpr (Or.inl ⟨0, rfl⟩))
    obtain ⟨jr1, hjr1⟩ :=
      hex_idx (rowEdge 3 1) ((mem_edges_wicketHypergraph_iff _).mpr (Or.inl ⟨1, rfl⟩))
    obtain ⟨jr2, hjr2⟩ :=
      hex_idx (rowEdge 3 2) ((mem_edges_wicketHypergraph_iff _).mpr (Or.inl ⟨2, rfl⟩))
    obtain ⟨jc0, hjc0⟩ :=
      hex_idx (colEdge 3 0) ((mem_edges_wicketHypergraph_iff _).mpr (Or.inr (Or.inl rfl)))
    obtain ⟨jc1, hjc1⟩ :=
      hex_idx (colEdge 3 1) ((mem_edges_wicketHypergraph_iff _).mpr (Or.inr (Or.inr rfl)))
    let hmeet_iff := listsMeet_outputSupports_iff c.2.2
    have hnot_meet_of_disj : ∀ (a b : Fin c.2.1) (ea eb : Finset (Fin 3 × Fin 3)),
        c.2.2.program.wireSupport (c.2.2.outputs a) = ea.image φ →
        c.2.2.program.wireSupport (c.2.2.outputs b) = eb.image φ →
        Disjoint ea eb →
        (!listsMeet (supps.getD a.val []) (supps.getD b.val [])) = true := by
      intro a b ea eb ha hb hd
      rw [Bool.not_eq_true', Bool.eq_false_iff]
      intro hm'
      obtain ⟨v, hv⟩ := (hmeet_iff a b).mp hm'
      rw [ha, hb, Finset.mem_inter, Finset.mem_image, Finset.mem_image] at hv
      obtain ⟨⟨p, hp, rfl⟩, ⟨q, hq, hpq⟩⟩ := hv
      have := hφ_inj hpq
      subst this
      exact Finset.disjoint_left.mp hd hp hq
    have hmeet_of_pt : ∀ (a b : Fin c.2.1) (ea eb : Finset (Fin 3 × Fin 3)) (p : Fin 3 × Fin 3),
        c.2.2.program.wireSupport (c.2.2.outputs a) = ea.image φ →
        c.2.2.program.wireSupport (c.2.2.outputs b) = eb.image φ →
        p ∈ ea → p ∈ eb →
        listsMeet (supps.getD a.val []) (supps.getD b.val []) = true := by
      intro a b ea eb p ha hb hpa hpb
      rw [hmeet_iff]
      exact ⟨φ p, Finset.mem_inter.mpr
        ⟨ha ▸ Finset.mem_image_of_mem _ hpa, hb ▸ Finset.mem_image_of_mem _ hpb⟩⟩
    have hex_tup : ∃ t ∈ tuplesOfLength 5 c.2.1, isWicketTuple supps t = true := by
      refine ⟨[jr0.val, jr1.val, jr2.val, jc0.val, jc1.val], mem_tuplesOfLength.mpr ⟨rfl, ?_⟩, ?_⟩
      · intro j hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl <;> exact Fin.isLt _
      · unfold isWicketTuple
        have hl : ∀ j : Fin c.2.1, ((supps.getD j.val []).length == 3) = true := fun j =>
          beq_iff_eq.mpr ((hspec.2.2.2 j).trans (hk j))
        have hdisj_r : ∀ a b : Fin 3, a ≠ b → Disjoint (rowEdge 3 a) (rowEdge 3 b) := by
          intro a b hab; rw [Finset.disjoint_left]; intro p hp1 hp2
          exact hab ((mem_rowEdge_iff.mp hp1).symm.trans (mem_rowEdge_iff.mp hp2))
        have hdisj_c : Disjoint (colEdge 3 0) (colEdge 3 1) := by
          rw [Finset.disjoint_left]; intro p hp1 hp2
          have := (mem_colEdge_iff.mp hp1).symm.trans (mem_colEdge_iff.mp hp2)
          exact absurd this (by decide)
        simp only [List.getD_cons_zero, List.getD_cons_succ, hl,
          hnot_meet_of_disj jr0 jr1 _ _ hjr0 hjr1 (hdisj_r 0 1 (by decide)),
          hnot_meet_of_disj jr0 jr2 _ _ hjr0 hjr2 (hdisj_r 0 2 (by decide)),
          hnot_meet_of_disj jr1 jr2 _ _ hjr1 hjr2 (hdisj_r 1 2 (by decide)),
          hnot_meet_of_disj jc0 jc1 _ _ hjc0 hjc1 hdisj_c,
          hmeet_of_pt jr0 jc0 _ _ (0, 0) hjr0 hjc0
            (mem_rowEdge_iff.mpr rfl) (mem_colEdge_iff.mpr rfl),
          hmeet_of_pt jr1 jc0 _ _ (1, 0) hjr1 hjc0
            (mem_rowEdge_iff.mpr rfl) (mem_colEdge_iff.mpr rfl),
          hmeet_of_pt jr2 jc0 _ _ (2, 0) hjr2 hjc0
            (mem_rowEdge_iff.mpr rfl) (mem_colEdge_iff.mpr rfl),
          hmeet_of_pt jr0 jc1 _ _ (0, 1) hjr0 hjc1
            (mem_rowEdge_iff.mpr rfl) (mem_colEdge_iff.mpr rfl),
          hmeet_of_pt jr1 jc1 _ _ (1, 1) hjr1 hjc1
            (mem_rowEdge_iff.mpr rfl) (mem_colEdge_iff.mpr rfl),
          hmeet_of_pt jr2 jc1 _ _ (2, 1) hjr2 hjc1
            (mem_rowEdge_iff.mpr rfl) (mem_colEdge_iff.mpr rfl),
          Bool.and_self]
    obtain ⟨t, ht_find⟩ : ∃ t, (tuplesOfLength 5 c.2.1).find? (isWicketTuple supps) = some t := by
      cases h : (tuplesOfLength 5 c.2.1).find? (isWicketTuple supps) with
      | none =>
        obtain ⟨t, ht, hwt⟩ := hex_tup
        exact absurd hwt (by simpa using List.find?_eq_none.mp h t ht)
      | some t => exact ⟨t, rfl⟩
    rw [ht_find]
    dsimp only
    have ht_mem := mem_tuplesOfLength.mp (List.mem_of_find?_eq_some ht_find)
    have ht_ok := List.find?_some ht_find
    have hidx_lt : ∀ k : Fin 5, t.getD k.val 0 < c.2.1 := fun k => by
      have hk_lt : k.val < t.length := by rw [ht_mem.1]; exact k.isLt
      rw [List.getD_eq_getElem _ _ hk_lt]
      exact ht_mem.2 _ (List.getElem_mem hk_lt)
    let jR : Fin 3 → Fin c.2.1 := fun a => ⟨t.getD a.val 0, hidx_lt ⟨a.val, by omega⟩⟩
    let jC : Fin 2 → Fin c.2.1 := fun b => ⟨t.getD (3 + b.val) 0, hidx_lt ⟨3 + b.val, by omega⟩⟩
    let eR (a : Fin 3) : Finset (Fin c.1) := c.2.2.program.wireSupport (c.2.2.outputs (jR a))
    let eC (b : Fin 2) : Finset (Fin c.1) := c.2.2.program.wireSupport (c.2.2.outputs (jC b))
    simp only [isWicketTuple, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff] at ht_ok
    have hR_disj : ∀ a₁ a₂ : Fin 3, a₁ ≠ a₂ → Disjoint (eR a₁) (eR a₂) := by
      intro a₁ a₂ hne
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have hmt : listsMeet (supps.getD (jR a₁).val []) (supps.getD (jR a₂).val []) = true :=
        (hmeet_iff (jR a₁) (jR a₂)).mpr ⟨v, Finset.mem_inter.mpr ⟨hv1, hv2⟩⟩
      have hmt' : listsMeet (supps.getD (jR a₂).val []) (supps.getD (jR a₁).val []) = true :=
        (hmeet_iff (jR a₂) (jR a₁)).mpr ⟨v, Finset.mem_inter.mpr ⟨hv2, hv1⟩⟩
      fin_cases a₁ <;> fin_cases a₂ <;> first
        | exact absurd rfl hne
        | exact ht_ok.1.1.1.1.1.1.1.1.1.2 hmt
        | exact ht_ok.1.1.1.1.1.1.1.1.1.2 hmt'
        | exact ht_ok.1.1.1.1.1.1.1.1.2 hmt
        | exact ht_ok.1.1.1.1.1.1.1.1.2 hmt'
        | exact ht_ok.1.1.1.1.1.1.1.2 hmt
        | exact ht_ok.1.1.1.1.1.1.1.2 hmt'
    have hC_disj : Disjoint (eC 0) (eC 1) := by
      rw [Finset.disjoint_left]
      intro v hv0 hv1
      exact ht_ok.1.1.1.1.1.1.2 ((hmeet_iff (jC 0) (jC 1)).mpr ⟨v, Finset.mem_inter.mpr ⟨hv0, hv1⟩⟩)
    have hRC_meet : ∀ (a : Fin 3) (b : Fin 2), (eR a ∩ eC b).Nonempty := by
      intro a b
      rw [← hmeet_iff (jR a) (jC b)]
      fin_cases a <;> fin_cases b
      · exact ht_ok.1.1.1.1.1.2
      · exact ht_ok.1.1.2
      · exact ht_ok.1.1.1.1.2
      · exact ht_ok.1.2
      · exact ht_ok.1.1.1.2
      · exact ht_ok.2
    -- Build the 9-vertex wicket embedding `ψ : Fin 3 × Fin 3 → Fin c.1` from `eR, eC`.
    choose v01 hv01_mem using fun (a : Fin 3) (b : Fin 2) => hRC_meet a b
    have hv01_ne : ∀ a : Fin 3, v01 a 0 ≠ v01 a 1 := fun a heq =>
      Finset.disjoint_left.mp hC_disj (Finset.mem_inter.mp (hv01_mem a 0)).2
        (heq ▸ (Finset.mem_inter.mp (hv01_mem a 1)).2)
    have hex_third : ∀ a : Fin 3, ∃ u ∈ eR a, u ≠ v01 a 0 ∧ u ≠ v01 a 1 := fun a => by
      have hcard : #(eR a) = 3 := hk (jR a)
      have hsub : ({v01 a 0, v01 a 1} : Finset (Fin c.1)) ⊆ eR a := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact (Finset.mem_inter.mp (hv01_mem a 0)).1
        · exact (Finset.mem_inter.mp (hv01_mem a 1)).1
      have hlt' : ({v01 a 0, v01 a 1} : Finset (Fin c.1)).card < (eR a).card := by
        rw [Finset.card_pair (hv01_ne a), hcard]; omega
      obtain ⟨u, huR, huNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at huNot
      exact ⟨u, huR, huNot.1, huNot.2⟩
    choose v2 hv2_mem hv2_ne0 hv2_ne1 using hex_third
    let ψ : Fin 3 × Fin 3 → Fin c.1 := fun p =>
      match p.2 with
      | 0 => v01 p.1 0
      | 1 => v01 p.1 1
      | 2 => v2 p.1
    have hψ_row : ∀ a b : Fin 3, ψ (a, b) ∈ eR a := fun a b => by
      fin_cases b
      · exact (Finset.mem_inter.mp (hv01_mem a 0)).1
      · exact (Finset.mem_inter.mp (hv01_mem a 1)).1
      · exact hv2_mem a
    have hψ_inj : Function.Injective ψ := by
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
      have ha : a₁ = a₂ := by
        by_contra hne
        exact Finset.disjoint_left.mp (hR_disj a₁ a₂ hne) (hψ_row a₁ b₁) (heq ▸ hψ_row a₂ b₂)
      subst ha
      have hb : b₁ = b₂ := by
        fin_cases b₁ <;> fin_cases b₂ <;> first
          | rfl
          | exact absurd heq (hv01_ne a₁)
          | exact absurd heq.symm (hv01_ne a₁)
          | exact absurd heq (hv2_ne0 a₁)
          | exact absurd heq.symm (hv2_ne0 a₁)
          | exact absurd heq (hv2_ne1 a₁)
          | exact absurd heq.symm (hv2_ne1 a₁)
      subst hb; rfl
    have himg_row : ∀ a : Fin 3, (rowEdge 3 a).image ψ = eR a := fun a =>
      Finset.eq_of_subset_of_card_le
        (fun u hu => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
          have hp1 : p.1 = a := mem_rowEdge_iff.mp hp
          rw [← hp1]; exact hψ_row p.1 p.2)
        (by
          rw [Finset.card_image_of_injective _ hψ_inj, card_rowEdge, hk (jR a)])
    have himg_col : ∀ b : Fin 2, (colEdge 3 ⟨b.val, by omega⟩).image ψ = eC b := fun b =>
      Finset.eq_of_subset_of_card_le
        (fun u hu => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
          have hp2 : p.2 = ⟨b.val, by omega⟩ := mem_colEdge_iff.mp hp
          fin_cases b
          · have : p.2 = 0 := hp2; simpa [ψ, this] using (Finset.mem_inter.mp (hv01_mem p.1 0)).2
          · have : p.2 = 1 := hp2; simpa [ψ, this] using (Finset.mem_inter.mp (hv01_mem p.1 1)).2)
        (by
          rw [Finset.card_image_of_injective _ hψ_inj, card_colEdge, hk (jC b)])
    have hψ_emb : wicketHypergraph.IsEmbed (circuitHypergraph c.2.2 hk) ψ := by
      rw [isEmbed_iff]
      refine ⟨hψ_inj, isHom_iff.mpr fun e he => ?_⟩
      rw [mem_edges_wicketHypergraph_iff] at he
      rw [mem_edges_circuitHypergraph_iff]
      rcases he with ⟨a, rfl⟩ | rfl | rfl
      · exact ⟨jR a, (himg_row a).symm⟩
      · exact ⟨jC 0, (himg_col 0).symm⟩
      · exact ⟨jC 1, (himg_col 1).symm⟩
    -- Prove the returned bitstring agrees with `wicketColoring` on the 5 embedded edges!
    set out := boolListOfAssign c.2.1
      [(t.getD 0 0, false), (t.getD 1 0, false), (t.getD 2 0, false),
       (t.getD 3 0, true), (t.getD 4 0, true)]
    have hout_len : out.length = c.2.1 := length_boolListOfAssign _ _
    let y : Fin c.2.1 → Bool := fun j => out[j.val]'(by rw [hout_len]; exact j.isLt)
    have hout_eq : out = List.ofFn y := List.ext_getElem (by simp [hout_len]) fun i hi _ => by
      simp [y]
    rw [hout_eq, avoidsRange_ofFn_iff]
    refine maj_coloring_to_avoid c.2.2 hmaj wicketHypergraph hψ_emb wicketColoring
      wicket_not_maj_colorable y fun j e he heq => ?_
    have hj_inj : Function.Injective (fun idx : Fin c.2.1 =>
        c.2.2.program.wireSupport (c.2.2.outputs idx)) := by
      intro i₁ i₂ h
      dsimp only at h
      by_contra hne
      have hle := hlin i₁ i₂ hne
      rw [h, Finset.inter_self, hk i₂] at hle
      omega
    have hne_RC : ∀ (a : Fin 3) (b : Fin 2), (jR a).val ≠ (jC b).val := fun a b hval => by
      have hj : jR a = jC b := Fin.ext hval
      have hEq : eR a = eC b :=
        congrArg (fun idx => c.2.2.program.wireSupport (c.2.2.outputs idx)) hj
      -- Pick another row `a' ≠ a`; `eC b` meets `eR a'`, contradicting `Disjoint (eR a) (eR a')`.
      let a' : Fin 3 := if a = 0 then 1 else 0
      have ha' : a ≠ a' := by fin_cases a <;> decide
      obtain ⟨v, hv⟩ := hRC_meet a' b
      obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp hv
      exact Finset.disjoint_left.mp (hR_disj a a' ha') (hEq ▸ hv2) hv1
    rw [mem_edges_wicketHypergraph_iff] at he
    rcases he with ⟨a, rfl⟩ | rfl | rfl
    · have hj : j = jR a := hj_inj (heq.symm.trans (himg_row a))
      subst hj
      rw [wicketColoring_rowEdge a]
      dsimp only [y, out]
      rw [getElem_boolListOfAssign (jR a).isLt]
      fin_cases a
      · simp only [jR, List.find?_cons, beq_self_eq_true, Option.elim_some]
      · dsimp only [jR]
        cases h01 : (t.getD 0 0 == t.getD 1 0) <;>
          simp only [List.find?_cons, h01, beq_self_eq_true, Option.elim_some]
      · dsimp only [jR]
        cases h02 : (t.getD 0 0 == t.getD 2 0) <;> cases h12 : (t.getD 1 0 == t.getD 2 0) <;>
          simp only [List.find?_cons, h02, h12, beq_self_eq_true, Option.elim_some]
    · have hj : j = jC 0 := hj_inj (heq.symm.trans (himg_col 0))
      subst hj
      rw [wicketColoring_colEdge_zero]
      dsimp only [y, out]
      rw [getElem_boolListOfAssign (jC 0).isLt]
      have h0 : (t.getD 0 0 == (jC 0).val) = false := beq_eq_false_iff_ne.mpr (hne_RC 0 0)
      have h1 : (t.getD 1 0 == (jC 0).val) = false := beq_eq_false_iff_ne.mpr (hne_RC 1 0)
      have h2 : (t.getD 2 0 == (jC 0).val) = false := beq_eq_false_iff_ne.mpr (hne_RC 2 0)
      have h3 : (t.getD 3 0 == (jC 0).val) = true := beq_iff_eq.mpr rfl
      simp only [List.find?_cons, h0, h1, h2, h3, Option.elim_some]
    · have hj : j = jC 1 := hj_inj (heq.symm.trans (himg_col 1))
      subst hj
      rw [wicketColoring_colEdge_one]
      dsimp only [y, out]
      rw [getElem_boolListOfAssign (jC 1).isLt]
      have h0 : (t.getD 0 0 == (jC 1).val) = false := beq_eq_false_iff_ne.mpr (hne_RC 0 1)
      have h1 : (t.getD 1 0 == (jC 1).val) = false := beq_eq_false_iff_ne.mpr (hne_RC 1 1)
      have h2 : (t.getD 2 0 == (jC 1).val) = false := beq_eq_false_iff_ne.mpr (hne_RC 2 1)
      have h4 : (t.getD 4 0 == (jC 1).val) = true := beq_iff_eq.mpr rfl
      cases h3 : (t.getD 3 0 == (jC 1).val) <;>
        simp only [List.find?_cons, h0, h1, h2, h3, h4, Option.elim_some]

/-! ### 5. Warm-Up 2: Linear `{And_k, Or_k}` Circuits Above the Crown Threshold (`FP`) -/

/-- Decidable check that a `(k + 1)`-tuple `t = [j₀, p₀, …, p_{k-1}]` forms a `k`-crown in
`supps`. -/
@[expose]
def isCrownTuple (k : ℕ) (supps : List (List ℕ)) (t : List ℕ) : Bool :=
  let j0 := t.getD 0 0
  let e0 := supps.getD j0 []
  (e0.length == k) &&
  (List.range k).all fun a =>
    let pa := t.getD (a + 1) 0
    let sa := supps.getD pa []
    (pa != j0) && (sa.length == k) && listsMeet sa e0 &&
      (List.range k).all fun b =>
        (a == b) || !listsMeet sa (supps.getD (t.getD (b + 1) 0) [])

/-- Polynomial-time check deciding whether output `j` of a `{And_k, Or_k}` circuit (`k ≥ 2`)
computes `And_k` (`true`) or `Or_k` (`false`), by evaluating on the weight-1 input setting only the
first variable of `supps[j]` to `true`. -/
@[expose]
def detectIsAnd (c : MultiMonotoneCircuit) (supps : List (List ℕ)) (j : ℕ) : Bool :=
  let v0 := (supps.getD j []).headD 0
  let x := (List.range c.1).map fun i => i == v0
  !((evalOutputs Monotone.interpretation false c.2.2.code x).getD j false)

/-- Deterministic polynomial-time Warm-up 2 solver for fixed `k ≥ 3`. -/
@[expose]
def solveWarmup2AndOr (k : ℕ) (c : MultiMonotoneCircuit) : List Bool :=
  let supps := outputSupportsCode c.1 c.2.2.code
  match (tuplesOfLength (k + 1) c.2.1).find? (isCrownTuple k supps) with
  | some t =>
      let j0 := t.getD 0 0
      let isAnd0 := detectIsAnd c supps j0
      let petalAssign := (List.range k).map fun a =>
        let pa := t.getD (a + 1) 0
        (pa, detectIsAnd c supps pa)
      let e0Val := !(if isAnd0 then petalAssign.all Prod.snd else petalAssign.any Prod.snd)
      boolListOfAssign c.2.1 ((j0, e0Val) :: petalAssign)
  | none => List.replicate c.2.1 false

private theorem computableInPolyTime_isCrownTuple (k : ℕ) :
    ComputableInPolyTime (fun p : List (List ℕ) × List ℕ => isCrownTuple k p.1 p.2)
      (encPair (encList (encList encNat)) (encList encNat)) encBool := by
  let encS := encList encNat
  let encSS := encList encS
  have hj0 : ComputableInPolyTime (fun p : List (List ℕ) × List ℕ => p.2.getD 0 0)
      (encPair encSS encS) encNat := listGetDWithInput (snd _ _) (const 0) 0
  have he0 : ComputableInPolyTime (fun p : List (List ℕ) × List ℕ => p.1.getD (p.2.getD 0 0) [])
      (encPair encSS encS) encS := listGetD_binary [] (fst _ _) hj0
  have hlen0 : ComputableInPolyTime
      (fun p : List (List ℕ) × List ℕ => (p.1.getD (p.2.getD 0 0) []).length == k)
      (encPair encSS encS) encBool := ((length_list encNat).comp he0).beq (const k)
  have hall : ComputableInPolyTime
      (fun p : List (List ℕ) × List ℕ =>
        (List.range k).all fun a =>
          let pa := p.2.getD (a + 1) 0
          let sa := p.1.getD pa []
          (pa != p.2.getD 0 0) && (sa.length == k) && listsMeet sa (p.1.getD (p.2.getD 0 0) []) &&
            (List.range k).all fun b =>
              (a == b) || !listsMeet sa (p.1.getD (p.2.getD (b + 1) 0) []))
      (encPair encSS encS) encBool := by
    refine allWithInput (encA := encUnary) (const (List.range k)) ?_
    have hpa : ComputableInPolyTime
        (fun q : (List (List ℕ) × List ℕ) × ℕ => q.1.2.getD (q.2 + 1) 0)
        (encPair (encPair encSS encS) encUnary) encNat :=
      listGetDWithInput ((snd _ _).comp (fst _ _)) (unary_succ.comp (snd _ _)) 0
    have hsa : ComputableInPolyTime
        (fun q : (List (List ℕ) × List ℕ) × ℕ => q.1.1.getD (q.1.2.getD (q.2 + 1) 0) [])
        (encPair (encPair encSS encS) encUnary) encS :=
      listGetD_binary [] ((fst _ _).comp (fst _ _)) hpa
    have hne : ComputableInPolyTime
        (fun q : (List (List ℕ) × List ℕ) × ℕ => q.1.2.getD (q.2 + 1) 0 != q.1.2.getD 0 0)
        (encPair (encPair encSS encS) encUnary) encBool :=
      bool_not.comp (hpa.beq (hj0.comp (fst _ _)))
    have hlen : ComputableInPolyTime
        (fun q : (List (List ℕ) × List ℕ) × ℕ =>
          (q.1.1.getD (q.1.2.getD (q.2 + 1) 0) []).length == k)
        (encPair (encPair encSS encS) encUnary) encBool :=
      ((length_list encNat).comp hsa).beq (const k)
    have hmeet0 : ComputableInPolyTime
        (fun q : (List (List ℕ) × List ℕ) × ℕ =>
          listsMeet (q.1.1.getD (q.1.2.getD (q.2 + 1) 0) []) (q.1.1.getD (q.1.2.getD 0 0) []))
        (encPair (encPair encSS encS) encUnary) encBool :=
      computableInPolyTime_listsMeet.comp (hsa.prod (he0.comp (fst _ _)))
    have hinner : ComputableInPolyTime
        (fun q : (List (List ℕ) × List ℕ) × ℕ =>
          (List.range k).all fun b =>
            (q.2 == b) ||
              !listsMeet (q.1.1.getD (q.1.2.getD (q.2 + 1) 0) [])
                (q.1.1.getD (q.1.2.getD (b + 1) 0) []))
        (encPair (encPair encSS encS) encUnary) encBool := by
      refine allWithInput (encA := encUnary) (const (List.range k)) ?_
      have hpb : ComputableInPolyTime
          (fun r : ((List (List ℕ) × List ℕ) × ℕ) × ℕ => r.1.1.2.getD (r.2 + 1) 0)
          (encPair (encPair (encPair encSS encS) encUnary) encUnary) encNat :=
        listGetDWithInput ((snd _ _).comp ((fst _ _).comp (fst _ _))) (unary_succ.comp (snd _ _)) 0
      have hsb : ComputableInPolyTime
          (fun r : ((List (List ℕ) × List ℕ) × ℕ) × ℕ =>
            r.1.1.1.getD (r.1.1.2.getD (r.2 + 1) 0) [])
          (encPair (encPair (encPair encSS encS) encUnary) encUnary) encS :=
        listGetD_binary [] ((fst _ _).comp ((fst _ _).comp (fst _ _))) hpb
      exact bool_or' (((snd _ _).comp (fst _ _)).beq (snd _ _))
        (bool_not.comp (computableInPolyTime_listsMeet.comp ((hsa.comp (fst _ _)).prod hsb)))
    exact bool_and' (bool_and' (bool_and' hne hlen) hmeet0) hinner
  unfold isCrownTuple
  exact bool_and' hlen0 hall

private theorem polyTime_congrP {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encA encB) (heq : ∀ x, f x = g x) :
    ComputableInPolyTime g encA encB := by
  rwa [show g = f from funext fun x => (heq x).symm]

private theorem computableInPolyTime_detectIsAndCode :
    ComputableInPolyTime
      (fun p : ((ℕ × (List (Monotone.signature.Op × List ℕ) × List ℕ)) × List (List ℕ)) × ℕ =>
        let v0 := (p.1.2.getD p.2 []).headD 0
        let x := (List.range p.1.1.1).map fun i => i == v0
        !((evalOutputs Monotone.interpretation false p.1.1.2 x).getD p.2 false))
      (encPair (encPair (encPair encUnary (Circuit.encCode Monotone.encOp))
        (encList (encList encNat))) encNat) encBool := by
  let encNC := encPair encUnary (Circuit.encCode Monotone.encOp)
  let encSS := encList (encList encNat)
  let encP := encPair (encPair encNC encSS) encNat
  have hN := (fst encUnary (Circuit.encCode Monotone.encOp)).comp
    ((fst encNC encSS).comp (fst (encPair encNC encSS) encNat))
  have hCode := (snd encUnary (Circuit.encCode Monotone.encOp)).comp
    ((fst encNC encSS).comp (fst (encPair encNC encSS) encNat))
  have hSupps := (snd encNC encSS).comp (fst (encPair encNC encSS) encNat)
  have hJ := snd (encPair encNC encSS) encNat
  have hv0 := (headD (encA := encNat) (encL := encList encNat) 0).comp
    (listGetD_binary [] hSupps hJ)
  have hbit : ComputableInPolyTime
      (fun q : (((ℕ × (List (Monotone.signature.Op × List ℕ) × List ℕ)) × List (List ℕ)) × ℕ) ×
          ℕ =>
        q.2 == (q.1.1.2.getD q.1.2 []).headD 0)
      (encPair (encPair (encPair encNC encSS) encNat) encUnary) encBool :=
    polyTime_congrP
      ((unary_to_binary.comp (snd encP encUnary)).beq (hv0.comp (fst encP encUnary)))
      fun _ => rfl
  have hx := mapWithInput
    (f := fun p i => i == (p.1.2.getD p.2 []).headD 0) (range.comp hN) hbit
  have hev := Circuits.computableInPolyTime_evalOutputs (σ := Monotone.signature)
    (eOp := Monotone.encOp) (eU := encBool) Monotone.interpretation false hCode hx
  exact polyTime_congrP (bool_not.comp (listGetD_binary false hev hJ)) fun _ => rfl

private theorem computableInPolyTime_warmup2SomeBody (k : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × ((ℕ × (List (Monotone.signature.Op × List ℕ) × List ℕ)) × List (List ℕ))) ×
          List ℕ =>
        let supps := p.1.2.2
        let j0 := p.2.getD 0 0
        let petals : List (ℕ × Bool) := (List.range k).map fun a =>
          let ja := p.2.getD (a + 1) 0
          let v0 := (supps.getD ja []).headD 0
          let x := (List.range p.1.2.1.1).map fun i => i == v0
          (ja, !((evalOutputs Monotone.interpretation false p.1.2.1.2 x).getD ja false))
        let v00 := (supps.getD j0 []).headD 0
        let x0 := (List.range p.1.2.1.1).map fun i => i == v00
        let isAnd0 := !((evalOutputs Monotone.interpretation false p.1.2.1.2 x0).getD j0 false)
        let e0Val := !(if isAnd0 then petals.all Prod.snd else petals.any Prod.snd)
        boolListOfAssign p.1.1 ((j0, e0Val) :: petals))
      (encPair (encPair encUnary (encPair (encPair encUnary (Circuit.encCode Monotone.encOp))
        (encList (encList encNat)))) (encList encNat)) encBits := by
  have pM := (fst encUnary (encPair (encPair encUnary (Circuit.encCode Monotone.encOp))
    (encList (encList encNat)))).comp
    (fst (encPair encUnary (encPair (encPair encUnary (Circuit.encCode Monotone.encOp))
      (encList (encList encNat)))) (encList encNat))
  have pNCS := (snd encUnary (encPair (encPair encUnary (Circuit.encCode Monotone.encOp))
    (encList (encList encNat)))).comp
    (fst (encPair encUnary (encPair (encPair encUnary (Circuit.encCode Monotone.encOp))
      (encList (encList encNat)))) (encList encNat))
  have pT := snd (encPair encUnary (encPair (encPair encUnary (Circuit.encCode Monotone.encOp))
    (encList (encList encNat)))) (encList encNat)
  have pj0 := listGetDWithInput pT (const 0) 0
  have pisAnd0 := computableInPolyTime_detectIsAndCode.comp (pNCS.prod pj0)
  have q1 := fst (encPair (encPair encUnary (encPair (encPair encUnary
    (Circuit.encCode Monotone.encOp)) (encList (encList encNat)))) (encList encNat)) encUnary
  have q2 := snd (encPair (encPair encUnary (encPair (encPair encUnary
    (Circuit.encCode Monotone.encOp)) (encList (encList encNat)))) (encList encNat)) encUnary
  have qPa := listGetDWithInput (pT.comp q1) (unary_succ.comp q2) 0
  have qDet := computableInPolyTime_detectIsAndCode.comp ((pNCS.comp q1).prod qPa)
  have hpetBody : ComputableInPolyTime
      (fun q : ((ℕ × ((ℕ × (List (Monotone.signature.Op × List ℕ) × List ℕ)) × List (List ℕ))) ×
          List ℕ) × ℕ =>
        let ja := q.1.2.getD (q.2 + 1) 0
        let v0 := (q.1.1.2.2.getD ja []).headD 0
        let x := (List.range q.1.1.2.1.1).map fun i => i == v0
        (ja, !((evalOutputs Monotone.interpretation false q.1.1.2.1.2 x).getD ja false)))
      (encPair (encPair (encPair encUnary (encPair (encPair encUnary
        (Circuit.encCode Monotone.encOp)) (encList (encList encNat)))) (encList encNat)) encUnary)
      (encPair encNat encBool) :=
    polyTime_congrP (qPa.prod qDet) fun _ => rfl
  have hpetals := mapWithInput
    (f := fun
      (p : (ℕ × ((ℕ × (List (Monotone.signature.Op × List ℕ) × List ℕ)) × List (List ℕ))) ×
        List ℕ) (a : ℕ) =>
      let ja := p.2.getD (a + 1) 0
      let v0 := (p.1.2.2.getD ja []).headD 0
      let x := (List.range p.1.2.1.1).map fun i => i == v0
      (ja, !((evalOutputs Monotone.interpretation false p.1.2.1.2 x).getD ja false)))
    (encA := encUnary) (const (List.range k)) hpetBody
  have hall := allWithInput (test := fun _ r => r.2) hpetals
    ((snd encNat encBool).comp
      (snd (encPair (encPair encUnary (encPair (encPair encUnary
        (Circuit.encCode Monotone.encOp)) (encList (encList encNat)))) (encList encNat))
        (encPair encNat encBool)))
  have hany := anyWithInput (test := fun _ r => r.2) hpetals
    ((snd encNat encBool).comp
      (snd (encPair (encPair encUnary (encPair (encPair encUnary
        (Circuit.encCode Monotone.encOp)) (encList (encList encNat)))) (encList encNat))
        (encPair encNat encBool)))
  have he0Val := bool_not.comp (pisAnd0.ite hall hany)
  exact polyTime_congrP
    (computableInPolyTime_boolListOfAssign.comp (pM.prod (cons' (pj0.prod he0Val) hpetals)))
    fun _ => rfl

private theorem computableInPolyTime_findCrownTuple (k : ℕ) :
    ComputableInPolyTime
      (fun p : ℕ × List (List ℕ) => (tuplesOfLength (k + 1) p.1).find? (isCrownTuple k p.2))
      (encPair encUnary (encList (encList encNat))) (encOption (encList encNat)) := by
  have pM := fst encUnary (encList (encList encNat))
  have pS := snd encUnary (encList (encList encNat))
  have htup := (computableInPolyTime_tuplesOfLength (k + 1)).comp pM
  have hpred : ComputableInPolyTime
      (fun q : (ℕ × List (List ℕ)) × List ℕ => isCrownTuple k q.1.2 q.2)
      (encPair (encPair encUnary (encList (encList encNat))) (encList encNat)) encBool :=
    polyTime_congrP ((computableInPolyTime_isCrownTuple k).comp
      ((pS.comp (fst (encPair encUnary (encList (encList encNat))) (encList encNat))).prod
        (snd (encPair encUnary (encList (encList encNat))) (encList encNat)))) fun _ => rfl
  exact polyTime_congrP (findWithInput (test := fun p t => isCrownTuple k p.2 t) htup hpred)
    fun _ => rfl

private theorem computableInPolyTime_warmup2Run (k : ℕ) :
    ComputableInPolyTime
      (fun p : ℕ × ((ℕ × (List (Monotone.signature.Op × List ℕ) × List ℕ)) × List (List ℕ)) =>
        match (tuplesOfLength (k + 1) p.1).find? (isCrownTuple k p.2.2) with
        | none => List.replicate p.1 false
        | some t =>
          let supps := p.2.2
          let j0 := t.getD 0 0
          let petals : List (ℕ × Bool) := (List.range k).map fun a =>
            let ja := t.getD (a + 1) 0
            let v0 := (supps.getD ja []).headD 0
            let x := (List.range p.2.1.1).map fun i => i == v0
            (ja, !((evalOutputs Monotone.interpretation false p.2.1.2 x).getD ja false))
          let v00 := (supps.getD j0 []).headD 0
          let x0 := (List.range p.2.1.1).map fun i => i == v00
          let isAnd0 := !((evalOutputs Monotone.interpretation false p.2.1.2 x0).getD j0 false)
          let e0Val := !(if isAnd0 then petals.all Prod.snd else petals.any Prod.snd)
          boolListOfAssign p.1 ((j0, e0Val) :: petals))
      (encPair encUnary (encPair (encPair encUnary (Circuit.encCode Monotone.encOp))
        (encList (encList encNat)))) encBits := by
  have pM := fst encUnary (encPair (encPair encUnary (Circuit.encCode Monotone.encOp))
    (encList (encList encNat)))
  have pS := (snd (encPair encUnary (Circuit.encCode Monotone.encOp))
    (encList (encList encNat))).comp
    (snd encUnary (encPair (encPair encUnary (Circuit.encCode Monotone.encOp))
      (encList (encList encNat))))
  have hfind := (computableInPolyTime_findCrownTuple k).comp (pM.prod pS)
  have hnone := (bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.replicate pM (const false))
  have helim := optionElimWithInput
    (body := fun (p : ℕ × ((ℕ × (List (Monotone.signature.Op × List ℕ) × List ℕ)) × List (List ℕ)))
        (t : List ℕ) =>
      let supps := p.2.2
      let j0 := t.getD 0 0
      let petals : List (ℕ × Bool) := (List.range k).map fun a =>
        let ja := t.getD (a + 1) 0
        let v0 := (supps.getD ja []).headD 0
        let x := (List.range p.2.1.1).map fun i => i == v0
        (ja, !((evalOutputs Monotone.interpretation false p.2.1.2 x).getD ja false))
      let v00 := (supps.getD j0 []).headD 0
      let x0 := (List.range p.2.1.1).map fun i => i == v00
      let isAnd0 := !((evalOutputs Monotone.interpretation false p.2.1.2 x0).getD j0 false)
      let e0Val := !(if isAnd0 then petals.all Prod.snd else petals.any Prod.snd)
      boolListOfAssign p.1 ((j0, e0Val) :: petals))
    hfind hnone (computableInPolyTime_warmup2SomeBody k)
  refine polyTime_congrP helim fun p => ?_
  dsimp only [Function.comp_def]
  cases (tuplesOfLength (k + 1) p.1).find? (isCrownTuple k p.2.2) <;> rfl

private theorem computableInPolyTime_solveWarmup2AndOr (k : ℕ) :
    ComputableInPolyTime (solveWarmup2AndOr k) (encMultiCircuit Monotone.encOp) encBits := by
  have hview := computableInPolyTime_multiCircuit_view (σ := Monotone.signature) Monotone.encOp
  have hm := hview.snd'.fst'
  have hnc := hview.fst'.prod hview.snd'.snd'
  have hsupps := computableInPolyTime_outputSupportsCode (σ := Monotone.signature) Monotone.encOp
  refine polyTime_congrP ((computableInPolyTime_warmup2Run k).comp (hm.prod (hnc.prod hsupps)))
    fun c => ?_
  dsimp only [solveWarmup2AndOr, detectIsAnd, Function.comp_def]
  cases (tuplesOfLength (k + 1) c.2.1).find?
    (isCrownTuple k (outputSupportsCode c.1 c.2.2.code)) <;> rfl

/-- **Warm-up 2 (`FP` solver)**: For every fixed `k ≥ 3`, range avoidance for linear
`{And_k, Or_k}` circuits satisfying `k * (k - 2) * (n - s) < (k - 1) * m` (where `s` counts
vertices of degree at least `(k - 1)^2 + 2`) is solvable in deterministic polynomial time `FP`. -/
theorem prop_warmup2_andOr_avoid {k : ℕ} (hk : 3 ≤ k) :
    SolvesAvoidOn
      (fun c : MultiMonotoneCircuit =>
        ∃ ha : IsAndOrK k c.2.2,
          SharesAtMostInputs 1 c.2.2 ∧
          k * (k - 2) * (c.1 - #(crownHighDegVertices
            (circuitHypergraph c.2.2 fun j => (ha j).1))) < (k - 1) * c.2.1)
      Monotone.interpretation Monotone.encOp := by
  classical
  refine ⟨solveWarmup2AndOr k, computableInPolyTime_solveWarmup2AndOr k, fun c hc => ?_⟩
  obtain ⟨ha, hlin, hm⟩ := hc
  have hcard_j : ∀ j : Fin c.2.1, #(c.2.2.program.wireSupport (c.2.2.outputs j)) = k :=
    fun j => (ha j).1
  set H := circuitHypergraph c.2.2 hcard_j
  have ⟨hHlin, hHcard⟩ := circuitHypergraph_isLinear_and_card c.2.2 hcard_j (by omega) hlin
  have hmH : k * (k - 2) * (Fintype.card (Fin c.1) - #(crownHighDegVertices H)) <
      (k - 1) * #H.edges := by
    rw [Fintype.card_fin, hHcard]; exact hm
  obtain ⟨C⟩ := prop_crown_bound_nat hk H hHlin hmH
  have hspec := outputSupportsCode_spec c.2.2
  set supps := outputSupportsCode c.1 c.2.2.code
  let hmeet_iff := listsMeet_outputSupports_iff c.2.2
  -- Witness a valid `(k + 1)`-tuple from `C : KCrown H`.
  obtain ⟨j0, hj0⟩ := (mem_edges_circuitHypergraph_iff c.2.2 hcard_j C.e0).mp C.he0_mem
  choose jp hjp using fun i : Fin k =>
    (mem_edges_circuitHypergraph_iff c.2.2 hcard_j (C.petals i)).mp (C.hpetals_mem i)
  have hex_tup : ∃ t ∈ tuplesOfLength (k + 1) c.2.1, isCrownTuple k supps t = true := by
    let t : List ℕ := j0.val :: (List.ofFn fun i : Fin k => (jp i).val)
    refine ⟨t, mem_tuplesOfLength.mpr ⟨by simp [t], ?_⟩, ?_⟩
    · intro j hj
      simp only [t, List.mem_cons, List.mem_ofFn] at hj
      rcases hj with rfl | ⟨i, rfl⟩ <;> exact Fin.isLt _
    · dsimp only [isCrownTuple]
      have ht0 : t.getD 0 0 = j0.val := rfl
      have hta : ∀ a (ha' : a < k), t.getD (a + 1) 0 = (jp ⟨a, ha'⟩).val := fun a ha' => by
        rw [List.getD_eq_getElem _ _ (by simp [t, ha'])]; simp [t]
      rw [ht0, Bool.and_eq_true]
      refine ⟨beq_iff_eq.mpr ((hspec.2.2.2 j0).trans (hcard_j j0)), ?_⟩
      rw [List.all_eq_true]
      intro a ha_mem
      have ha_lt : a < k := List.mem_range.mp ha_mem
      rw [hta a ha_lt, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨⟨?_, beq_iff_eq.mpr ((hspec.2.2.2 (jp ⟨a, ha_lt⟩)).trans (hcard_j _))⟩, ?_⟩, ?_⟩
      · simp only [bne_iff_ne, ne_eq]
        intro hval
        have hjeq : jp ⟨a, ha_lt⟩ = j0 := Fin.ext hval
        exact C.hpetals_ne_e0 ⟨a, ha_lt⟩ (by rw [← hjp _, ← hj0, hjeq])
      · rw [hmeet_iff]
        exact ⟨C.attach ⟨a, ha_lt⟩, Finset.mem_inter.mpr
          ⟨hjp _ ▸ C.hattach_mem_petal _, hj0 ▸ C.hattach_mem_e0 _⟩⟩
      · rw [List.all_eq_true]
        intro b hb_mem
        have hb_lt : b < k := List.mem_range.mp hb_mem
        rw [hta b hb_lt, Bool.or_eq_true]
        by_cases hab : a = b
        · exact Or.inl (beq_iff_eq.mpr hab)
        · right
          rw [Bool.not_eq_true', Bool.eq_false_iff]
          intro hm'
          obtain ⟨v, hv⟩ := (hmeet_iff _ _).mp hm'
          rw [hjp _, hjp _] at hv
          obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp hv
          exact Finset.disjoint_left.mp (C.hpetals_disj (by
            intro h; exact hab (congrArg Fin.val h))) hv1 hv2
  obtain ⟨t, ht_find⟩ :
      ∃ t, (tuplesOfLength (k + 1) c.2.1).find? (isCrownTuple k supps) = some t := by
    cases h : (tuplesOfLength (k + 1) c.2.1).find? (isCrownTuple k supps) with
    | none =>
      obtain ⟨t, ht, hct⟩ := hex_tup
      exact absurd hct (by simpa using List.find?_eq_none.mp h t ht)
    | some t => exact ⟨t, rfl⟩
  dsimp only [solveWarmup2AndOr]
  rw [ht_find]
  dsimp only
  have ht_mem := mem_tuplesOfLength.mp (List.mem_of_find?_eq_some ht_find)
  have ht_ok := List.find?_some ht_find
  have hidx_lt : ∀ r : Fin (k + 1), t.getD r.val 0 < c.2.1 := fun r => by
    have hr : r.val < t.length := by rw [ht_mem.1]; exact r.isLt
    rw [List.getD_eq_getElem _ _ hr]
    exact ht_mem.2 _ (List.getElem_mem hr)
  let idx0 : Fin c.2.1 := ⟨t.getD 0 0, hidx_lt ⟨0, by omega⟩⟩
  let idxP : Fin k → Fin c.2.1 := fun i => ⟨t.getD (i.val + 1) 0, hidx_lt ⟨i.val + 1, by omega⟩⟩
  simp only [isCrownTuple, Bool.and_eq_true, List.all_eq_true, List.mem_range] at ht_ok
  -- Verify `detectIsAnd` accurately identifies `And_k` vs `Or_k` on every output `j`.
  have hdet_spec : ∀ j : Fin c.2.1, ∀ x : Fin c.1 → Bool,
      c.2.2.eval Monotone.interpretation x j =
        andOrEval (fun e => if h : ∃ j' : Fin c.2.1,
            c.2.2.program.wireSupport (c.2.2.outputs j') = e
          then detectIsAnd c supps h.choose.val else false)
          (c.2.2.program.wireSupport (c.2.2.outputs j)) x := by
    intro j x
    have hj_inj : Function.Injective (fun j' : Fin c.2.1 =>
        c.2.2.program.wireSupport (c.2.2.outputs j')) := by
      intro a b hab
      dsimp only at hab
      by_contra hne
      have hle := hlin a b hne
      rw [hab, Finset.inter_self, hcard_j b] at hle
      omega
    have hex_j : ∃ j' : Fin c.2.1,
        c.2.2.program.wireSupport (c.2.2.outputs j') =
          c.2.2.program.wireSupport (c.2.2.outputs j) := ⟨j, rfl⟩
    have hch : hex_j.choose = j := hj_inj hex_j.choose_spec
    have hsj_len : (supps.getD j.val []).length = k := (hspec.2.2.2 j).trans (hcard_j j)
    have hv0_mem : (supps.getD j.val []).headD 0 ∈ supps.getD j.val [] := by
      cases hls : supps.getD j.val [] with
      | nil => rw [hls] at hsj_len; simp at hsj_len; omega
      | cons v vs => simp
    obtain ⟨hv0_lt, hv0_supp⟩ := (hspec.2.2.1 j _).mp hv0_mem
    let x1 : Fin c.1 → Bool := fun i => i.val == (supps.getD j.val []).headD 0
    have hx1_list : ((List.range c.1).map fun i => i == (supps.getD j.val []).headD 0) =
        List.ofFn x1 := List.ext_getElem (by simp) fun i hi _ => by simp [x1]
    have hdet_eq : detectIsAnd c supps j.val = !(c.2.2.eval Monotone.interpretation x1 j) := by
      dsimp only [detectIsAnd]
      rw [hx1_list, Circuit.evalOutputs_code,
        List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_ofFn]
    let isAnd : Finset (Fin c.1) → Bool := fun e =>
      if h : ∃ j' : Fin c.2.1, c.2.2.program.wireSupport (c.2.2.outputs j') = e
      then detectIsAnd c supps h.choose.val else false
    have hval_eval : andOrEval isAnd (c.2.2.program.wireSupport (c.2.2.outputs j)) x =
        if detectIsAnd c supps j.val then
          decide (∀ i ∈ c.2.2.program.wireSupport (c.2.2.outputs j), x i = true)
        else
          decide (∃ i ∈ c.2.2.program.wireSupport (c.2.2.outputs j), x i = true) := by
      have hisA : isAnd (c.2.2.program.wireSupport (c.2.2.outputs j)) =
          detectIsAnd c supps j.val := by
        simp only [isAnd, dite_eq_left hex_j, hch]
      cases hdet : detectIsAnd c supps j.val
      · simp only [Bool.false_eq_true, ↓reduceIte]
        convert andOrEval_false (hisA.trans hdet) x
      · simp only [↓reduceIte]
        convert andOrEval_true (hisA.trans hdet) x
    rw [hval_eval]
    rcases (ha j).2 with hand | hor
    · have hx1_false : c.2.2.eval Monotone.interpretation x1 j = false := by
        rw [hand, decide_eq_false_iff_not]
        push Not
        have hlt1 : ({⟨(supps.getD j.val []).headD 0, hv0_lt⟩} : Finset (Fin c.1)).card <
            (c.2.2.program.wireSupport (c.2.2.outputs j)).card := by
          rw [Finset.card_singleton, hcard_j j]; omega
        obtain ⟨u, huS, huNe⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt1
        rw [Finset.mem_singleton] at huNe
        refine ⟨u, huS, ?_⟩
        simp only [x1]
        intro hval; exact huNe (Fin.ext (beq_iff_eq.mp hval))
      rw [hdet_eq, hx1_false]; exact hand x
    · have hx1_true : c.2.2.eval Monotone.interpretation x1 j = true := by
        rw [hor, decide_eq_true_eq]
        exact ⟨⟨(supps.getD j.val []).headD 0, hv0_lt⟩, hv0_supp, beq_iff_eq.mpr rfl⟩
      rw [hdet_eq, hx1_true]; exact hor x
  -- Construct `C' : KCrown H` from the found tuple `t`.
  have hp_ne : ∀ i : Fin k, idxP i ≠ idx0 := fun i h => by
    have h1 := ((ht_ok.2 i.val i.isLt).1.1.1)
    simp only [bne_iff_ne, ne_eq] at h1
    exact h1 (congrArg Fin.val h)
  have hp_meet : ∀ i : Fin k,
      (c.2.2.program.wireSupport (c.2.2.outputs (idxP i)) ∩
        c.2.2.program.wireSupport (c.2.2.outputs idx0)).Nonempty := fun i =>
    (hmeet_iff (idxP i) idx0).mp (ht_ok.2 i.val i.isLt).1.2
  have hp_disj : Pairwise fun a b : Fin k =>
      Disjoint (c.2.2.program.wireSupport (c.2.2.outputs (idxP a)))
        (c.2.2.program.wireSupport (c.2.2.outputs (idxP b))) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro v hva hvb
    have h1 := (ht_ok.2 a.val a.isLt).2 b.val b.isLt
    rw [Bool.or_eq_true, beq_iff_eq] at h1
    rcases h1 with heq | hnm
    · exact hab (Fin.ext heq)
    · rw [Bool.not_eq_true', Bool.eq_false_iff] at hnm
      exact hnm ((hmeet_iff (idxP a) (idxP b)).mpr ⟨v, Finset.mem_inter.mpr ⟨hva, hvb⟩⟩)
  choose att hatt using hp_meet
  let C' : KCrown H :=
    { e0 := c.2.2.program.wireSupport (c.2.2.outputs idx0)
      petals := fun i => c.2.2.program.wireSupport (c.2.2.outputs (idxP i))
      attach := att
      he0_mem := (mem_edges_circuitHypergraph_iff c.2.2 hcard_j _).mpr ⟨idx0, rfl⟩
      hpetals_mem := fun i => (mem_edges_circuitHypergraph_iff c.2.2 hcard_j _).mpr ⟨idxP i, rfl⟩
      hpetals_ne_e0 := fun i heq => by
        have hle := hlin (idxP i) idx0 (hp_ne i)
        rw [heq, Finset.inter_self, hcard_j idx0] at hle
        omega
      hpetals_disj := hp_disj
      hattach_inj := fun a b hab => by
        by_contra hne
        exact Finset.disjoint_left.mp (hp_disj hne)
          (Finset.mem_inter.mp (hatt a)).1 (hab ▸ (Finset.mem_inter.mp (hatt b)).1)
      hattach_mem_e0 := fun i => (Finset.mem_inter.mp (hatt i)).2
      hattach_mem_petal := fun i => (Finset.mem_inter.mp (hatt i)).1 }
  let isAndFn : Finset (Fin c.1) → Bool := fun e =>
    if h : ∃ j' : Fin c.2.1, c.2.2.program.wireSupport (c.2.2.outputs j') = e
    then detectIsAnd c supps h.choose.val else false
  have hisAnd_idx : ∀ j : Fin c.2.1,
      isAndFn (c.2.2.program.wireSupport (c.2.2.outputs j)) = detectIsAnd c supps j.val := by
    intro j
    have hj_inj : Function.Injective (fun j' : Fin c.2.1 =>
        c.2.2.program.wireSupport (c.2.2.outputs j')) := by
      intro a b hab
      dsimp only at hab
      by_contra hne
      have hle := hlin a b hne
      rw [hab, Finset.inter_self, hcard_j b] at hle
      omega
    have hex_j : ∃ j' : Fin c.2.1,
        c.2.2.program.wireSupport (c.2.2.outputs j') =
          c.2.2.program.wireSupport (c.2.2.outputs j) := ⟨j, rfl⟩
    simp only [isAndFn, dite_eq_left hex_j, hj_inj hex_j.choose_spec]
  have hnot := andOr_kCrown_not_phi_colorable C' isAndFn
  let petalAssign := (List.range k).map fun a =>
    let pa := t.getD (a + 1) 0
    (pa, detectIsAnd c supps pa)
  let e0Val := !(if detectIsAnd c supps (t.getD 0 0) then
      petalAssign.all Prod.snd else petalAssign.any Prod.snd)
  set out := boolListOfAssign c.2.1 ((t.getD 0 0, e0Val) :: petalAssign)
  have hout_len : out.length = c.2.1 := length_boolListOfAssign _ _
  refine ⟨hout_len, fun x hx => hnot ⟨x, fun e he => ?_⟩⟩
  have hidxP_inj : Function.Injective idxP := fun a b hab => by
    by_contra hne
    have hdisj := hp_disj hne
    dsimp only at hdisj
    rw [hab] at hdisj
    have hemp : c.2.2.program.wireSupport (c.2.2.outputs (idxP b)) = ∅ :=
      disjoint_self.mp hdisj
    have := hcard_j (idxP b)
    rw [hemp] at this; simp at this; omega
  have hget_out : ∀ j : Fin c.2.1,
      c.2.2.eval Monotone.interpretation x j = out[j.val]'(by rw [hout_len]; exact j.isLt) := by
    intro j
    have h1 := congrArg (fun l : List Bool => l[j.val]?) hx
    simp only [List.getElem?_ofFn, j.isLt, ↓reduceDIte] at h1
    have h2 : out[j.val]? = some (out[j.val]'(by rw [hout_len]; exact j.isLt)) :=
      List.getElem?_eq_getElem (by rw [hout_len]; exact j.isLt)
    rw [h2] at h1
    exact Option.some.inj h1
  rw [Finset.mem_insert, Finset.mem_image] at he
  rcases he with rfl | ⟨i, -, rfl⟩
  · rw [← hdet_spec idx0 x, hget_out idx0]
    dsimp only [out]
    rw [getElem_boolListOfAssign idx0.isLt]
    have hfind0 : (((t.getD 0 0, e0Val) :: petalAssign).find? fun p => p.1 == idx0.val) =
        some (t.getD 0 0, e0Val) := List.find?_cons_of_pos (beq_iff_eq.mpr rfl)
    rw [hfind0]
    dsimp only [Option.elim_some, e0Val]
    have hall_eq : petalAssign.all Prod.snd =
        decide (∀ i : Fin k, isAndFn (C'.petals i) = true) := by
      rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq]
      constructor
      · intro h i
        rw [hisAnd_idx (idxP i)]
        exact h _ (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩)
      · intro h p hp
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
        have ha' : a < k := List.mem_range.mp ha
        have h1 := h ⟨a, ha'⟩
        rw [show C'.petals ⟨a, ha'⟩ =
          c.2.2.program.wireSupport (c.2.2.outputs (idxP ⟨a, ha'⟩)) from rfl,
          hisAnd_idx (idxP ⟨a, ha'⟩)] at h1
        exact h1
    have hany_eq : petalAssign.any Prod.snd =
        decide (∃ i : Fin k, isAndFn (C'.petals i) = true) := by
      rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨p, hp, hps⟩
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
        have ha' : a < k := List.mem_range.mp ha
        refine ⟨⟨a, ha'⟩, ?_⟩
        rw [show C'.petals ⟨a, ha'⟩ =
          c.2.2.program.wireSupport (c.2.2.outputs (idxP ⟨a, ha'⟩)) from rfl,
          hisAnd_idx (idxP ⟨a, ha'⟩)]
        exact hps
      · rintro ⟨i, hi⟩
        rw [show C'.petals i =
          c.2.2.program.wireSupport (c.2.2.outputs (idxP i)) from rfl,
          hisAnd_idx (idxP i)] at hi
        exact ⟨((idxP i).val, detectIsAnd c supps (idxP i).val),
          List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩, hi⟩
    rw [hall_eq, hany_eq]
    have he0_eq : isAndFn C'.e0 = detectIsAnd c supps (t.getD 0 0) := hisAnd_idx idx0
    simp [he0_eq]
  · rw [← hdet_spec (idxP i) x, hget_out (idxP i)]
    dsimp only
    rw [ite_eq_right fun h => absurd h (C'.hpetals_ne_e0 i)]
    dsimp only [out]
    rw [getElem_boolListOfAssign (idxP i).isLt]
    have hne0 : (t.getD 0 0 == (idxP i).val) = false :=
      beq_eq_false_iff_ne.mpr (fun h => hp_ne i (Fin.ext h.symm))
    simp only [List.find?_cons, hne0]
    have hmem_p : ((idxP i).val, detectIsAnd c supps (idxP i).val) ∈ petalAssign :=
      List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩
    cases hf : petalAssign.find? fun p => p.1 == (idxP i).val with
    | none =>
      exfalso
      have := List.find?_eq_none.mp hf _ hmem_p
      simp at this
    | some p =>
      have hp_mem := List.mem_of_find?_eq_some hf
      have hp_eq : p.1 = (idxP i).val := beq_iff_eq.mp (by simpa using List.find?_some hf)
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp_mem
      have ha' : a < k := List.mem_range.mp ha
      have ha_eq : (⟨a, ha'⟩ : Fin k) = i := hidxP_inj (Fin.ext hp_eq)
      subst ha_eq
      exact (hisAnd_idx (idxP ⟨a, ha'⟩)).symm

/-! ### 6. Section 4.3 Non-Vacuous Grid-Embedding Solver for `1-Inter_k` (`FP`) -/

/-- Decidable check that a `2 * k`-tuple `[r_0, …, r_{k-1}, c_0, …, c_{k-1}]` embeds the `k × k`
grid into `supps`. -/
@[expose]
def isGridTuple (k : ℕ) (supps : List (List ℕ)) (t : List ℕ) : Bool :=
  (List.range k).all (fun a =>
    let ra := supps.getD (t.getD a 0) []
    let ca := supps.getD (t.getD (k + a) 0) []
    (ra.length == k) && (ca.length == k) &&
      (List.range k).all (fun b =>
        ((a == b) || (!listsMeet ra (supps.getD (t.getD b 0) []) &&
          !listsMeet ca (supps.getD (t.getD (k + b) 0) []))) &&
        listsMeet ra (supps.getD (t.getD (k + b) 0) [])))

/-- Deterministic polynomial-time `1-Inter_k` grid-embedding range-avoidance solver. -/
@[expose]
def solveOneInterKGrid (k : ℕ) (c : MultiMonotoneCircuit) : List Bool :=
  let supps := outputSupportsCode c.1 c.2.2.code
  match (tuplesOfLength (2 * k) c.2.1).find? (isGridTuple k supps) with
  | some t =>
      let assigns :=
        (List.range k).map (fun a => (t.getD a 0, false)) ++
        (List.range k).map (fun b => (t.getD (k + b) 0, true))
      boolListOfAssign c.2.1 assigns
  | none => List.replicate c.2.1 false

private theorem computableInPolyTime_isGridTuple (k : ℕ) :
    ComputableInPolyTime (fun p : List (List ℕ) × List ℕ => isGridTuple k p.1 p.2)
      (encPair (encList (encList encNat)) (encList encNat)) encBool := by
  let encS := encList encNat
  let encSS := encList encS
  unfold isGridTuple
  refine allWithInput (encA := encUnary) (const (List.range k)) ?_
  have hra : ComputableInPolyTime
      (fun q : (List (List ℕ) × List ℕ) × ℕ => q.1.1.getD (q.1.2.getD q.2 0) [])
      (encPair (encPair encSS encS) encUnary) encS :=
    listGetD_binary [] ((fst _ _).comp (fst _ _))
      (listGetDWithInput ((snd _ _).comp (fst _ _)) (snd _ _) 0)
  have hca : ComputableInPolyTime
      (fun q : (List (List ℕ) × List ℕ) × ℕ => q.1.1.getD (q.1.2.getD (k + q.2) 0) [])
      (encPair (encPair encSS encS) encUnary) encS :=
    listGetD_binary [] ((fst _ _).comp (fst _ _))
      (listGetDWithInput ((snd _ _).comp (fst _ _)) (unary_add' (const k) (snd _ _)) 0)
  have hinner : ComputableInPolyTime
      (fun q : (List (List ℕ) × List ℕ) × ℕ =>
        (List.range k).all fun b =>
          ((q.2 == b) ||
            (!listsMeet (q.1.1.getD (q.1.2.getD q.2 0) []) (q.1.1.getD (q.1.2.getD b 0) []) &&
             !listsMeet (q.1.1.getD (q.1.2.getD (k + q.2) 0) [])
               (q.1.1.getD (q.1.2.getD (k + b) 0) []))) &&
          listsMeet (q.1.1.getD (q.1.2.getD q.2 0) []) (q.1.1.getD (q.1.2.getD (k + b) 0) []))
      (encPair (encPair encSS encS) encUnary) encBool := by
    refine allWithInput (encA := encUnary) (const (List.range k)) ?_
    have hrb : ComputableInPolyTime
        (fun r : ((List (List ℕ) × List ℕ) × ℕ) × ℕ => r.1.1.1.getD (r.1.1.2.getD r.2 0) [])
        (encPair (encPair (encPair encSS encS) encUnary) encUnary) encS :=
      listGetD_binary [] ((fst _ _).comp ((fst _ _).comp (fst _ _)))
        (listGetDWithInput ((snd _ _).comp ((fst _ _).comp (fst _ _))) (snd _ _) 0)
    have hcb : ComputableInPolyTime
        (fun r : ((List (List ℕ) × List ℕ) × ℕ) × ℕ => r.1.1.1.getD (r.1.1.2.getD (k + r.2) 0) [])
        (encPair (encPair (encPair encSS encS) encUnary) encUnary) encS :=
      listGetD_binary [] ((fst _ _).comp ((fst _ _).comp (fst _ _)))
        (listGetDWithInput ((snd _ _).comp ((fst _ _).comp (fst _ _)))
          (unary_add' (const k) (snd _ _)) 0)
    exact bool_and'
      (bool_or' (((snd _ _).comp (fst _ _)).beq (snd _ _))
        (bool_and'
          (bool_not.comp (computableInPolyTime_listsMeet.comp ((hra.comp (fst _ _)).prod hrb)))
          (bool_not.comp (computableInPolyTime_listsMeet.comp ((hca.comp (fst _ _)).prod hcb)))))
      (computableInPolyTime_listsMeet.comp ((hra.comp (fst _ _)).prod hcb))
  exact bool_and' (bool_and' (((length_list encNat).comp hra).beq (const k))
    (((length_list encNat).comp hca).beq (const k))) hinner

private theorem computableInPolyTime_solveOneInterKGrid (k : ℕ) :
    ComputableInPolyTime (solveOneInterKGrid k) encMultiMonotoneCircuit encBits := by
  have hview := computableInPolyTime_multiCircuit_view (σ := Monotone.signature) Monotone.encOp
  have hm : ComputableInPolyTime (fun c : MultiMonotoneCircuit => c.2.1)
      encMultiMonotoneCircuit encUnary := hview.snd'.fst'
  have hsupps := computableInPolyTime_outputSupportsCode (σ := Monotone.signature) Monotone.encOp
  have htup := (computableInPolyTime_tuplesOfLength (2 * k)).comp hm
  have hfind : ComputableInPolyTime
      (fun c : MultiMonotoneCircuit =>
        (tuplesOfLength (2 * k) c.2.1).find? (isGridTuple k (outputSupportsCode c.1 c.2.2.code)))
      encMultiMonotoneCircuit (encOption (encList encNat)) := by
    refine findWithInput htup ?_
    exact (computableInPolyTime_isGridTuple k).comp ((hsupps.comp (fst _ _)).prod (snd _ _))
  have hsome : ComputableInPolyTime
      (fun p : MultiMonotoneCircuit × List ℕ =>
        boolListOfAssign p.1.2.1
          ((List.range k).map (fun a => (p.2.getD a 0, false)) ++
           (List.range k).map (fun b => (p.2.getD (k + b) 0, true))))
      (encPair encMultiMonotoneCircuit (encList encNat)) encBits := by
    have hrows : ComputableInPolyTime
        (fun p : MultiMonotoneCircuit × List ℕ =>
          (List.range k).map (fun a => (p.2.getD a 0, false)))
        (encPair encMultiMonotoneCircuit (encList encNat)) (encList (encPair encNat encBool)) := by
      refine mapWithInput (encA := encUnary) (const (List.range k)) ?_
      exact (listGetDWithInput ((snd _ _).comp (fst _ _)) (snd _ _) 0).prod (const false)
    have hcols : ComputableInPolyTime
        (fun p : MultiMonotoneCircuit × List ℕ =>
          (List.range k).map (fun b => (p.2.getD (k + b) 0, true)))
        (encPair encMultiMonotoneCircuit (encList encNat)) (encList (encPair encNat encBool)) := by
      refine mapWithInput (encA := encUnary) (const (List.range k)) ?_
      exact (listGetDWithInput ((snd _ _).comp (fst _ _))
        (unary_add' (const k) (snd _ _)) 0).prod (const true)
    exact computableInPolyTime_boolListOfAssign.comp
      ((hm.comp (fst _ _)).prod ((listAppend (encPair encNat encBool)).comp (hrows.prod hcols)))
  have hnone : ComputableInPolyTime
      (fun c : MultiMonotoneCircuit => List.replicate c.2.1 false)
      encMultiMonotoneCircuit encBits :=
    (bits_encList_polyTime encBool).2.comp (ComputableInPolyTime.replicate hm (const false))
  refine (optionElimWithInput (body := fun c t =>
      boolListOfAssign c.2.1
        ((List.range k).map (fun a => (t.getD a 0, false)) ++
         (List.range k).map (fun b => (t.getD (k + b) 0, true)))) hfind hnone hsome).of_enc_eq
    fun c => ?_
  dsimp only [solveOneInterKGrid]
  cases (tuplesOfLength (2 * k) c.2.1).find?
    (isGridTuple k (outputSupportsCode c.1 c.2.2.code)) <;> rfl

/-- **Non-vacuous Section 4.3 Grid-Embedding Theorem (`FP` solver)**: For every fixed `k ≥ 2`,
range avoidance for `1-Inter_k` circuits whose circuit hypergraph embeds the `k × k` grid
`gridHypergraph k` is solvable in deterministic polynomial time `FP`. -/
theorem thm_oneinter_k_of_grid_embed {k : ℕ} (hk : 2 ≤ k) :
    SolvesAvoidOn
      (fun c : MultiMonotoneCircuit =>
        ∃ hm : IsOneIntersectMaj k c.2.2,
          (gridHypergraph k).Embeds (circuitHypergraph c.2.2 fun j => (hm.1 j).1))
      Monotone.interpretation Monotone.encOp := by
  classical
  refine ⟨solveOneInterKGrid k, computableInPolyTime_solveOneInterKGrid k, fun c hc => ?_⟩
  obtain ⟨⟨hmaj, hlin⟩, hemb⟩ := hc
  have hcard_j : ∀ j : Fin c.2.1, #(c.2.2.program.wireSupport (c.2.2.outputs j)) = k :=
    fun j => (hmaj j).1
  obtain ⟨φ, hφ⟩ := embeds_iff.mp hemb
  rcases isEmbed_iff.mp hφ with ⟨hφ_inj, hφ_hom⟩
  have hspec := outputSupportsCode_spec c.2.2
  set supps := outputSupportsCode c.1 c.2.2.code
  let hmeet_iff := listsMeet_outputSupports_iff c.2.2
  choose jr hjr using fun a : Fin k =>
    (mem_edges_circuitHypergraph_iff c.2.2 hcard_j _).mp
      ((isHom_iff.mp hφ_hom) (rowEdge k a) (mem_edges_gridHypergraph_iff.mpr (Or.inl ⟨a, rfl⟩)))
  choose jc hjc using fun b : Fin k =>
    (mem_edges_circuitHypergraph_iff c.2.2 hcard_j _).mp
      ((isHom_iff.mp hφ_hom) (colEdge k b) (mem_edges_gridHypergraph_iff.mpr (Or.inr ⟨b, rfl⟩)))
  have hex_tup : ∃ t ∈ tuplesOfLength (2 * k) c.2.1, isGridTuple k supps t = true := by
    let t : List ℕ :=
      (List.ofFn fun a : Fin k => (jr a).val) ++ (List.ofFn fun b : Fin k => (jc b).val)
    refine ⟨t, mem_tuplesOfLength.mpr ⟨by simp [t]; omega, ?_⟩, ?_⟩
    · intro j hj
      simp only [t, List.mem_append, List.mem_ofFn] at hj
      rcases hj with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> exact Fin.isLt _
    · dsimp only [isGridTuple]
      rw [List.all_eq_true]
      intro a ha_mem
      have ha : a < k := List.mem_range.mp ha_mem
      have hta : t.getD a 0 = (jr ⟨a, ha⟩).val := by
        rw [List.getD_eq_getElem _ _ (by simp [t]; omega)]
        simp [t, List.getElem_append_left, ha]
      have htka : t.getD (k + a) 0 = (jc ⟨a, ha⟩).val := by
        rw [List.getD_eq_getElem _ _ (by simp [t]; omega)]
        simp [t, List.getElem_append_right]
      rw [hta, htka, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨beq_iff_eq.mpr ((hspec.2.2.2 _).trans (hcard_j _)),
        beq_iff_eq.mpr ((hspec.2.2.2 _).trans (hcard_j _))⟩, ?_⟩
      rw [List.all_eq_true]
      intro b hb_mem
      have hb : b < k := List.mem_range.mp hb_mem
      have htb : t.getD b 0 = (jr ⟨b, hb⟩).val := by
        rw [List.getD_eq_getElem _ _ (by simp [t]; omega)]
        simp [t, List.getElem_append_left, hb]
      have htkb : t.getD (k + b) 0 = (jc ⟨b, hb⟩).val := by
        rw [List.getD_eq_getElem _ _ (by simp [t]; omega)]
        simp [t, List.getElem_append_right]
      rw [htb, htkb, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · rw [Bool.or_eq_true]
        by_cases hab : a = b
        · exact Or.inl (beq_iff_eq.mpr hab)
        · right
          rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', Bool.eq_false_iff,
            Bool.eq_false_iff]
          constructor
          · intro hm'
            obtain ⟨v, hv⟩ := (hmeet_iff _ _).mp hm'
            rw [hjr _, hjr _, Finset.mem_inter, Finset.mem_image, Finset.mem_image] at hv
            obtain ⟨⟨p, hp, rfl⟩, ⟨q, hq, hpq⟩⟩ := hv
            have := hφ_inj hpq; subst this
            have := (mem_rowEdge_iff.mp hp).symm.trans (mem_rowEdge_iff.mp hq)
            exact hab (congrArg Fin.val this)
          · intro hm'
            obtain ⟨v, hv⟩ := (hmeet_iff _ _).mp hm'
            rw [hjc _, hjc _, Finset.mem_inter, Finset.mem_image, Finset.mem_image] at hv
            obtain ⟨⟨p, hp, rfl⟩, ⟨q, hq, hpq⟩⟩ := hv
            have := hφ_inj hpq; subst this
            have := (mem_colEdge_iff.mp hp).symm.trans (mem_colEdge_iff.mp hq)
            exact hab (congrArg Fin.val this)
      · rw [hmeet_iff]
        exact ⟨φ (⟨a, ha⟩, ⟨b, hb⟩), Finset.mem_inter.mpr
          ⟨hjr _ ▸ Finset.mem_image_of_mem _ (mem_rowEdge_iff.mpr rfl),
           hjc _ ▸ Finset.mem_image_of_mem _ (mem_colEdge_iff.mpr rfl)⟩⟩
  obtain ⟨t, ht_find⟩ :
      ∃ t, (tuplesOfLength (2 * k) c.2.1).find? (isGridTuple k supps) = some t := by
    cases h : (tuplesOfLength (2 * k) c.2.1).find? (isGridTuple k supps) with
    | none =>
      obtain ⟨t, ht, hgt⟩ := hex_tup
      exact absurd hgt (by simpa using List.find?_eq_none.mp h t ht)
    | some t => exact ⟨t, rfl⟩
  dsimp only [solveOneInterKGrid]
  rw [ht_find]
  dsimp only
  have ht_mem := mem_tuplesOfLength.mp (List.mem_of_find?_eq_some ht_find)
  have ht_ok := List.find?_some ht_find
  have hidx_lt : ∀ r : Fin (2 * k), t.getD r.val 0 < c.2.1 := fun r => by
    have hr : r.val < t.length := by rw [ht_mem.1]; exact r.isLt
    rw [List.getD_eq_getElem _ _ hr]
    exact ht_mem.2 _ (List.getElem_mem hr)
  let jR : Fin k → Fin c.2.1 := fun a => ⟨t.getD a.val 0, hidx_lt ⟨a.val, by omega⟩⟩
  let jC : Fin k → Fin c.2.1 := fun b => ⟨t.getD (k + b.val) 0, hidx_lt ⟨k + b.val, by omega⟩⟩
  let eR (a : Fin k) : Finset (Fin c.1) := c.2.2.program.wireSupport (c.2.2.outputs (jR a))
  let eC (b : Fin k) : Finset (Fin c.1) := c.2.2.program.wireSupport (c.2.2.outputs (jC b))
  simp only [isGridTuple, List.all_eq_true, List.mem_range, Bool.and_eq_true] at ht_ok
  have hR_disj : ∀ a₁ a₂ : Fin k, a₁ ≠ a₂ → Disjoint (eR a₁) (eR a₂) := by
    intro a₁ a₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have h1 := ((ht_ok a₁.val a₁.isLt).2 a₂.val a₂.isLt).1
    rw [Bool.or_eq_true, beq_iff_eq] at h1
    rcases h1 with heq | hdisj
    · exact hne (Fin.ext heq)
    · rw [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff] at hdisj
      exact hdisj.1 ((hmeet_iff (jR a₁) (jR a₂)).mpr ⟨v, Finset.mem_inter.mpr ⟨hv1, hv2⟩⟩)
  have hC_disj : ∀ b₁ b₂ : Fin k, b₁ ≠ b₂ → Disjoint (eC b₁) (eC b₂) := by
    intro b₁ b₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have h1 := ((ht_ok b₁.val b₁.isLt).2 b₂.val b₂.isLt).1
    rw [Bool.or_eq_true, beq_iff_eq] at h1
    rcases h1 with heq | hdisj
    · exact hne (Fin.ext heq)
    · rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', Bool.eq_false_iff,
        Bool.eq_false_iff] at hdisj
      exact hdisj.2 ((hmeet_iff (jC b₁) (jC b₂)).mpr ⟨v, Finset.mem_inter.mpr ⟨hv1, hv2⟩⟩)
  have hRC_meet : ∀ a b : Fin k, (eR a ∩ eC b).Nonempty := fun a b =>
    (hmeet_iff (jR a) (jC b)).mp ((ht_ok a.val a.isLt).2 b.val b.isLt).2
  choose ψ hψ_mem using fun p : Fin k × Fin k => hRC_meet p.1 p.2
  have hψ_inj : Function.Injective ψ := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
    have ha : a₁ = a₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hR_disj a₁ a₂ hne)
        (Finset.mem_inter.mp (hψ_mem (a₁, b₁))).1 (heq ▸ (Finset.mem_inter.mp (hψ_mem (a₂, b₂))).1)
    have hb : b₁ = b₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hC_disj b₁ b₂ hne)
        (Finset.mem_inter.mp (hψ_mem (a₁, b₁))).2 (heq ▸ (Finset.mem_inter.mp (hψ_mem (a₂, b₂))).2)
    subst ha; subst hb; rfl
  have himg_row : ∀ a : Fin k, (rowEdge k a).image ψ = eR a := fun a =>
    Finset.eq_of_subset_of_card_le
      (fun u hu => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
        have hp1 : p.1 = a := mem_rowEdge_iff.mp hp
        rw [← hp1]; exact (Finset.mem_inter.mp (hψ_mem p)).1)
      (by rw [Finset.card_image_of_injective _ hψ_inj, card_rowEdge, hcard_j (jR a)])
  have himg_col : ∀ b : Fin k, (colEdge k b).image ψ = eC b := fun b =>
    Finset.eq_of_subset_of_card_le
      (fun u hu => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
        have hp2 : p.2 = b := mem_colEdge_iff.mp hp
        rw [← hp2]; exact (Finset.mem_inter.mp (hψ_mem p)).2)
      (by rw [Finset.card_image_of_injective _ hψ_inj, card_colEdge, hcard_j (jC b)])
  have hψ_emb : (gridHypergraph k).IsEmbed (circuitHypergraph c.2.2 hcard_j) ψ := by
    rw [isEmbed_iff]
    refine ⟨hψ_inj, isHom_iff.mpr fun e he => ?_⟩
    rw [mem_edges_gridHypergraph_iff] at he
    rw [mem_edges_circuitHypergraph_iff]
    rcases he with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨jR a, (himg_row a).symm⟩
    · exact ⟨jC b, (himg_col b).symm⟩
  let assigns :=
    (List.range k).map (fun a => (t.getD a 0, false)) ++
    (List.range k).map (fun b => (t.getD (k + b) 0, true))
  set out := boolListOfAssign c.2.1 assigns
  have hout_len : out.length = c.2.1 := length_boolListOfAssign _ _
  let y : Fin c.2.1 → Bool := fun j => out[j.val]'(by rw [hout_len]; exact j.isLt)
  have hout_eq : out = List.ofFn y := List.ext_getElem (by simp [hout_len]) fun i hi _ => by
    simp [y]
  rw [hout_eq, avoidsRange_ofFn_iff]
  refine maj_coloring_to_avoid c.2.2 hmaj (gridHypergraph k) hψ_emb (gridColoring k)
    (grid_not_maj_colorable hk) y fun j e he heq => ?_
  have hj_inj : Function.Injective (fun idx : Fin c.2.1 =>
      c.2.2.program.wireSupport (c.2.2.outputs idx)) := by
    intro i₁ i₂ h
    dsimp only at h
    by_contra hne
    have hle := hlin i₁ i₂ hne
    rw [h, Finset.inter_self, hcard_j i₂] at hle
    omega
  have hne_RC : ∀ a b : Fin k, (jR a).val ≠ (jC b).val := fun a b hval => by
    have hj : jR a = jC b := Fin.ext hval
    have hEq : eR a = eC b := congrArg (fun idx => c.2.2.program.wireSupport (c.2.2.outputs idx)) hj
    let a' : Fin k := if a.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have ha' : a ≠ a' := by
      intro h; have h1 := congrArg Fin.val h; dsimp only [a'] at h1
      split_ifs at h1 with h0 <;> simp at h1 <;> omega
    obtain ⟨v, hv⟩ := hRC_meet a' b
    obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp hv
    exact Finset.disjoint_left.mp (hR_disj a a' ha') (hEq ▸ hv2) hv1
  rw [mem_edges_gridHypergraph_iff] at he
  rcases he with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · have hj : j = jR a := hj_inj (heq.symm.trans (himg_row a))
    subst hj
    rw [gridColoring_rowEdge hk a]
    dsimp only [y, out]
    rw [getElem_boolListOfAssign (jR a).isLt]
    have hmem_l : ((jR a).val, false) ∈ (List.range k).map (fun r => (t.getD r 0, false)) :=
      List.mem_map.mpr ⟨a.val, List.mem_range.mpr a.isLt, rfl⟩
    cases hf : ((List.range k).map (fun r => (t.getD r 0, false))).find?
        (fun p => p.1 == (jR a).val) with
    | none =>
      exfalso; have := List.find?_eq_none.mp hf _ hmem_l; simp at this
    | some p =>
      have hp_mem := List.mem_of_find?_eq_some hf
      obtain ⟨r, -, rfl⟩ := List.mem_map.mp hp_mem
      rw [show assigns = _ from rfl, List.find?_append, hf]; rfl
  · have hj : j = jC b := hj_inj (heq.symm.trans (himg_col b))
    subst hj
    rw [gridColoring_colEdge b]
    dsimp only [y, out]
    rw [getElem_boolListOfAssign (jC b).isLt]
    have hleft_none : ((List.range k).map (fun r => (t.getD r 0, false))).find?
        (fun p => p.1 == (jC b).val) = none := by
      rw [List.find?_eq_none]
      intro p hp
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
      have hr' : r < k := List.mem_range.mp hr
      intro heq
      exact hne_RC ⟨r, hr'⟩ b (beq_iff_eq.mp heq)
    have hmem_r : ((jC b).val, true) ∈ (List.range k).map (fun c' => (t.getD (k + c') 0, true)) :=
      List.mem_map.mpr ⟨b.val, List.mem_range.mpr b.isLt, rfl⟩
    cases hf : ((List.range k).map (fun c' => (t.getD (k + c') 0, true))).find?
        (fun p => p.1 == (jC b).val) with
    | none =>
      exfalso; have := List.find?_eq_none.mp hf _ hmem_r; simp at this
    | some p =>
      have hp_mem := List.mem_of_find?_eq_some hf
      obtain ⟨c', -, rfl⟩ := List.mem_map.mp hp_mem
      rw [show assigns = _ from rfl, List.find?_append, hleft_none, hf]; rfl

end Papers.arxiv_2503_17114
