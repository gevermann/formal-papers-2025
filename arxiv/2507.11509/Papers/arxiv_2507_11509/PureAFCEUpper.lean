module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Cheval, Florian Horn, Soumyajit
   Paul, Mahsa Shirmohammadi, "On the Complexity of the Optimal Correlated Equilibria in
   Extensive-Form Games", arXiv:2507.11509, https://arxiv.org/abs/2507.11509. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11509.PolyTimeEFGValid
public import Papers.arxiv_2507_11509.AFCEHardness
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Raw Pure Profiles and NP-Completeness of Pure AFCE / AFCCE

Provides concrete encodable witnesses `RawProfile := List (List ℕ)` for pure strategy profiles of
an extensive-form game, proves polynomial-time verification of pure AFCE/AFCCE equilibria, and
establishes the pure half of **Proposition 2 (`prop:AFCE`)**:

* `PureAFCEAnyTwoPlayerNoChance_mem_NP` and `PureAFCEAnyTwoPlayerNoChance_npComplete`
* `PureAFCCEAnyTwoPlayerNoChance_mem_NP` and `PureAFCCEAnyTwoPlayerNoChance_npComplete`

The `RawProfile` primitives (`rawProfileValid`, `rawAction`, `rawMatchesNode`, `rawToPureProfile`,
`pureProfileToRaw`, and the polynomial witness-size bound) are also reused by the Carathéodory
support-guessing LP verifier in `CorrelatedUpperBound`.
-/

public section

namespace Papers.arxiv_2507_11509

open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Raw Encodable Pure Strategy Profiles -/

/-- Concrete encodable representation of a pure strategy profile: `raw[p][k]` stores the action
index played by player `p` at its `k`-th information set in `G.infoSetsDedup p`. -/
abbrev RawProfile : Type := List (List ℕ)

/-- Framing encoding of `RawProfile` with unary action indices. -/
abbrev encRawProfile : RawProfile ↪ List Bool :=
  encList (encList encUnary)

/-- Total polynomial-time decoder for `encRawProfile`. -/
def decoder_rawProfile : Decoder encRawProfile :=
  Decoder.list (Decoder.list Decoder.unary)

/-- Decidable validity check for a raw pure strategy profile of `G`. -/
@[expose] def rawProfileValid (G : EFG) (raw : RawProfile) : Bool :=
  decide (raw.length = G.numPlayers) &&
  (List.range G.numPlayers).all fun p =>
    let Is := G.infoSetsDedup p
    let row := raw.getD p []
    decide (row.length = Is.length) &&
    (List.range Is.length).all fun idx =>
      decide (row.getD idx 0 < G.arityFast p (Is.getD idx 0))

/-- Action selected by player `p` at information set `I` in a raw pure profile `raw`. -/
@[expose] def rawAction (G : EFG) (raw : RawProfile) (p I : ℕ) : ℕ :=
  (raw.getD p []).getD ((G.infoSetsDedup p).idxOf I) 0

/-- Convert a validated `RawProfile` into an `EFG.PureProfile`. -/
@[expose] def rawToPureProfile {G : EFG} (hG : G.Valid) (raw : RawProfile)
    (hraw : rawProfileValid G raw = true) : G.PureProfile :=
  fun p I =>
    ⟨rawAction G raw p.1 I.1, by
      unfold rawProfileValid at hraw
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hraw
      have hrow := hraw.2 p.1 p.2
      have hI_dedup : I.1 ∈ G.infoSetsDedup p.1 := (G.mem_infoSetsDedup_iff p.1 I.1).mpr I.2
      have hidx_lt : (G.infoSetsDedup p.1).idxOf I.1 < (G.infoSetsDedup p.1).length :=
        List.idxOf_lt_length_iff.mpr hI_dedup
      have hact_lt := hrow.2 ((G.infoSetsDedup p.1).idxOf I.1) hidx_lt
      have hgetI : (G.infoSetsDedup p.1).getD ((G.infoSetsDedup p.1).idxOf I.1) 0 = I.1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some,
          List.getElem_idxOf hidx_lt]
      rw [hgetI, G.arityFast_eq_arity hG I.2] at hact_lt
      exact hact_lt⟩

/-- Convert an `EFG.PureProfile` into its canonical `RawProfile` representation. -/
@[expose] def pureProfileToRaw (G : EFG) (σ : G.PureProfile) : RawProfile :=
  (List.range G.numPlayers).map fun p =>
    (G.infoSetsDedup p).map fun I =>
      if h : p < G.numPlayers ∧ I ∈ G.infoSetsList p then (σ ⟨p, h.1⟩ ⟨I, h.2⟩).1 else 0

theorem rawProfileValid_pureProfileToRaw {G : EFG} (hG : G.Valid) (σ : G.PureProfile) :
    rawProfileValid G (pureProfileToRaw G σ) = true := by
  unfold rawProfileValid pureProfileToRaw
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    List.length_map, List.length_range]
  refine ⟨trivial, fun p hp => ?_⟩
  have hgetRow : ((List.range G.numPlayers).map fun p' =>
      (G.infoSetsDedup p').map fun I =>
        if h : p' < G.numPlayers ∧ I ∈ G.infoSetsList p' then (σ ⟨p', h.1⟩ ⟨I, h.2⟩).1
        else 0).getD p [] =
      (G.infoSetsDedup p).map fun I =>
        if h : p < G.numPlayers ∧ I ∈ G.infoSetsList p then (σ ⟨p, h.1⟩ ⟨I, h.2⟩).1 else 0 := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [hp]), Option.getD_some,
      List.getElem_map, List.getElem_range]
  rw [hgetRow]
  refine ⟨by simp, fun idx hidx => ?_⟩
  have hI_mem : (G.infoSetsDedup p)[idx] ∈ G.infoSetsList p :=
    (G.mem_infoSetsDedup_iff p _).mp (List.getElem_mem hidx)
  have hgetI : (G.infoSetsDedup p).getD idx 0 = (G.infoSetsDedup p)[idx] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
  have hgetA : ((G.infoSetsDedup p).map fun I =>
      if h : p < G.numPlayers ∧ I ∈ G.infoSetsList p then (σ ⟨p, h.1⟩ ⟨I, h.2⟩).1 else 0).getD
        idx 0 = (σ ⟨p, hp⟩ ⟨(G.infoSetsDedup p)[idx], hI_mem⟩).1 := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [hidx]), Option.getD_some, List.getElem_map]
    simp [hp, hI_mem]
  rw [hgetI, hgetA, G.arityFast_eq_arity hG hI_mem]
  exact (σ ⟨p, hp⟩ ⟨(G.infoSetsDedup p)[idx], hI_mem⟩).2

theorem rawAction_pureProfileToRaw (G : EFG) (σ : G.PureProfile)
    (p : Fin G.numPlayers) (I : G.InfoSet p) :
    rawAction G (pureProfileToRaw G σ) p.1 I.1 = (σ p I).1 := by
  unfold rawAction pureProfileToRaw
  have hI_dedup : I.1 ∈ G.infoSetsDedup p.1 := (G.mem_infoSetsDedup_iff p.1 I.1).mpr I.2
  have hidx_lt : (G.infoSetsDedup p.1).idxOf I.1 < (G.infoSetsDedup p.1).length :=
    List.idxOf_lt_length_iff.mpr hI_dedup
  have hgetRow : ((List.range G.numPlayers).map fun p' =>
      (G.infoSetsDedup p').map fun J =>
        if h : p' < G.numPlayers ∧ J ∈ G.infoSetsList p' then (σ ⟨p', h.1⟩ ⟨J, h.2⟩).1
        else 0).getD p.1 [] =
      (G.infoSetsDedup p.1).map fun J =>
        if h : p.1 < G.numPlayers ∧ J ∈ G.infoSetsList p.1 then (σ ⟨p.1, h.1⟩ ⟨J, h.2⟩).1
        else 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [p.2]), Option.getD_some,
      List.getElem_map, List.getElem_range]
  rw [hgetRow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hidx_lt]),
    Option.getD_some, List.getElem_map, List.getElem_idxOf hidx_lt]
  simp [p.2, I.2]

theorem rawToPureProfile_pureProfileToRaw {G : EFG} (hG : G.Valid) (σ : G.PureProfile) :
    rawToPureProfile hG (pureProfileToRaw G σ) (rawProfileValid_pureProfileToRaw hG σ) = σ := by
  funext p I
  apply Fin.ext
  exact rawAction_pureProfileToRaw G σ p I

/-! ### Polynomial Encoding Size Bounds for `pureProfileToRaw` -/

theorem numPlayers_le_length_encEFG (G : EFG) : G.numPlayers ≤ (encEFG G).length := by
  have h : (encEFG G).length =
      (frame (encUnary G.numPlayers)).length + (encList encNodeSpec G.nodes).length := by
    change (frame (encUnary G.numPlayers) ++ encList encNodeSpec G.nodes).length = _
    rw [List.length_append]
  have hf : (frame (encUnary G.numPlayers)).length = 2 * G.numPlayers + 1 := by
    rw [length_frame]; simp [encUnary_apply]
  omega

theorem nodes_length_le_length_encEFG (G : EFG) : G.nodes.length ≤ (encEFG G).length := by
  have h : (encEFG G).length =
      (frame (encUnary G.numPlayers)).length + (encList encNodeSpec G.nodes).length := by
    change (frame (encUnary G.numPlayers) ++ encList encNodeSpec G.nodes).length = _
    rw [List.length_append]
  have hl := length_le_length_encList encNodeSpec G.nodes
  omega

theorem length_infoSetsDedup_le_nodes (G : EFG) (p : ℕ) :
    (G.infoSetsDedup p).length ≤ G.nodes.length := by
  simp only [EFG.infoSetsDedup_eq]
  have h1 : ((G.nodes.flatMap (infoSetOfNode p)).eraseDupsBy (fun a b => decide (a = b))).length ≤
      (G.nodes.flatMap (infoSetOfNode p)).length :=
    List.Sublist.length_le (List.eraseDupsBy_sublist _)
  have h2 : ∀ ns : List NodeSpec, (ns.flatMap (infoSetOfNode p)).length ≤ ns.length := by
    intro ns
    induction ns with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have ha : (infoSetOfNode p a).length ≤ 1 := by
        cases a with
        | leaf _ => simp [infoSetOfNode_leaf]
        | chance _ => simp [infoSetOfNode_chance]
        | decision p' I _ => rw [infoSetOfNode_decision]; split_ifs <;> simp
      omega
  exact h1.trans (h2 G.nodes)

theorem arity_le_length_encEFG {G : EFG} (hG : G.Valid) {p I : ℕ}
    (hI : I ∈ G.infoSetsList p) : G.arity p I ≤ (encEFG G).length := by
  rw [G.mem_infoSetsList_iff] at hI
  obtain ⟨v, edges, hv⟩ := hI
  rw [G.arity_eq_of_decision hG hv]
  have h1 : edges.length ≤ (encList encNat edges).length := length_le_length_encList encNat edges
  have h2 : (encList encNat edges).length ≤ (encNodeSpec (.decision p I edges)).length := by
    change (encList encNat edges).length ≤
      ([false, false] ++ frame (encNat p) ++ (frame (encNat I) ++ encList encNat edges)).length
    simp only [List.length_append]
    omega
  have h3 : (encNodeSpec (.decision p I edges)).length ≤ (encList encNodeSpec G.nodes).length := by
    have hmem : NodeSpec.decision p I edges ∈ G.nodes := hv ▸ List.getElem_mem v.2
    exact length_le_encList_of_mem encNodeSpec hmem
  have h4 : (encList encNodeSpec G.nodes).length ≤ (encEFG G).length := by
    change (encList encNodeSpec G.nodes).length ≤
      (frame (encUnary G.numPlayers) ++ encList encNodeSpec G.nodes).length
    simp only [List.length_append]
    omega
  exact h1.trans (h2.trans (h3.trans h4))

theorem length_encRawProfile_pureProfileToRaw_le {G : EFG} (hG : G.Valid) (σ : G.PureProfile) :
    (encRawProfile (pureProfileToRaw G σ)).length ≤
      (encEFG G).length * (2 * ((encEFG G).length * (2 * (encEFG G).length + 1)) + 1) := by
  set N := (encEFG G).length
  have hnp : G.numPlayers ≤ N := numPlayers_le_length_encEFG G
  have hnd : G.nodes.length ≤ N := nodes_length_le_length_encEFG G
  have hrow : ∀ row ∈ pureProfileToRaw G σ,
      (encList encUnary row).length ≤ N * (2 * N + 1) := by
    intro row hrow
    unfold pureProfileToRaw at hrow
    rw [List.mem_map] at hrow
    obtain ⟨p, hp_mem, rfl⟩ := hrow
    have hp : p < G.numPlayers := List.mem_range.mp hp_mem
    have hlen : (G.infoSetsDedup p).length ≤ N :=
      (length_infoSetsDedup_le_nodes G p).trans hnd
    have hbound := length_encList_le encUnary
      ((G.infoSetsDedup p).map fun I =>
        if h : p < G.numPlayers ∧ I ∈ G.infoSetsList p then (σ ⟨p, h.1⟩ ⟨I, h.2⟩).1 else 0)
      (b := N) (fun a ha => by
        rw [List.mem_map] at ha
        obtain ⟨I, hI_dedup, rfl⟩ := ha
        have hI : I ∈ G.infoSetsList p := (G.mem_infoSetsDedup_iff p I).mp hI_dedup
        simp only [hp, hI, and_self, ↓reduceDIte, encUnary_apply, List.length_replicate]
        exact le_trans (le_of_lt (σ ⟨p, hp⟩ ⟨I, hI⟩).2) (arity_le_length_encEFG hG hI))
    simp only [List.length_map] at hbound
    exact hbound.trans (Nat.mul_le_mul_right _ hlen)
  have houter := length_encList_le (encList encUnary) (pureProfileToRaw G σ)
    (b := N * (2 * N + 1)) hrow
  have hlen_outer : (pureProfileToRaw G σ).length = G.numPlayers := by
    simp [pureProfileToRaw]
  rw [hlen_outer] at houter
  exact houter.trans (Nat.mul_le_mul_right _ hnp)

/-! ### Polynomial-Time Computability of Raw Profile Operations -/

/-- `rawProfileValid` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_rawProfileValid :
    ComputableInPolyTime (fun x : EFG × RawProfile => rawProfileValid x.1 x.2)
      (encPair encEFG encRawProfile) encBool := by
  let encIn := encPair encEFG encRawProfile
  have hG : ComputableInPolyTime (fun x : EFG × RawProfile => x.1) encIn encEFG := fst _ _
  have hraw : ComputableInPolyTime (fun x : EFG × RawProfile => x.2) encIn encRawProfile := snd _ _
  have hnp : ComputableInPolyTime (fun x : EFG × RawProfile => x.1.numPlayers) encIn encUnary :=
    encEFG_numPlayers_polyTime hG
  have hlen : ComputableInPolyTime (fun x : EFG × RawProfile => x.2.length) encIn encUnary :=
    (length (encList encUnary)).comp hraw
  have hc1 : ComputableInPolyTime (fun x : EFG × RawProfile => decide (x.2.length = x.1.numPlayers))
      encIn encBool := decide_eq' hlen hnp
  have hrangeP : ComputableInPolyTime (fun x : EFG × RawProfile => List.range x.1.numPlayers)
      encIn (encList encUnary) := range.comp hnp
  have hstepP : ComputableInPolyTime
      (fun q : (EFG × RawProfile) × ℕ =>
        let Is := q.1.1.infoSetsDedup q.2
        let row := q.1.2.getD q.2 []
        decide (row.length = Is.length) &&
        (List.range Is.length).all fun idx =>
          decide (row.getD idx 0 < q.1.1.arityFast q.2 (Is.getD idx 0)))
      (encPair encIn encUnary) encBool := by
    let encQ := encPair encIn encUnary
    have hqG : ComputableInPolyTime (fun q : (EFG × RawProfile) × ℕ => q.1.1) encQ encEFG :=
      hG.comp (fst _ _)
    have hqraw : ComputableInPolyTime (fun q : (EFG × RawProfile) × ℕ => q.1.2)
        encQ encRawProfile := hraw.comp (fst _ _)
    have hqp : ComputableInPolyTime (fun q : (EFG × RawProfile) × ℕ => q.2) encQ encUnary :=
      snd _ _
    have hqpBin : ComputableInPolyTime (fun q : (EFG × RawProfile) × ℕ => q.2) encQ encNat :=
      unary_to_binary.comp hqp
    have hIs : ComputableInPolyTime (fun q : (EFG × RawProfile) × ℕ => q.1.1.infoSetsDedup q.2)
        encQ (encList encNat) := computableInPolyTime_infoSetsDedup.comp (hqG.prod hqpBin)
    have hrow : ComputableInPolyTime (fun q : (EFG × RawProfile) × ℕ => q.1.2.getD q.2 [])
        encQ (encList encUnary) := listGetDWithInput hqraw hqp []
    have hrowLen : ComputableInPolyTime
        (fun q : (EFG × RawProfile) × ℕ => (q.1.2.getD q.2 []).length)
        encQ encUnary := (length encUnary).comp hrow
    have hIsLen : ComputableInPolyTime
        (fun q : (EFG × RawProfile) × ℕ => (q.1.1.infoSetsDedup q.2).length) encQ encUnary :=
      (length encNat).comp hIs
    have hlenEq := decide_eq' hrowLen hIsLen
    have hrangeIdx : ComputableInPolyTime
        (fun q : (EFG × RawProfile) × ℕ => List.range (q.1.1.infoSetsDedup q.2).length)
        encQ (encList encUnary) := range.comp hIsLen
    have hstepIdx : ComputableInPolyTime
        (fun r : ((EFG × RawProfile) × ℕ) × ℕ =>
          decide ((r.1.1.2.getD r.1.2 []).getD r.2 0 <
            r.1.1.1.arityFast r.1.2 ((r.1.1.1.infoSetsDedup r.1.2).getD r.2 0)))
        (encPair encQ encUnary) encBool := by
      let encR := encPair encQ encUnary
      have hr1 := fst encQ encUnary
      have hridx := snd encQ encUnary
      have hact : ComputableInPolyTime
          (fun r : ((EFG × RawProfile) × ℕ) × ℕ => (r.1.1.2.getD r.1.2 []).getD r.2 0)
          encR encUnary := listGetDWithInput (hrow.comp hr1) hridx 0
      have hIval : ComputableInPolyTime
          (fun r : ((EFG × RawProfile) × ℕ) × ℕ => (r.1.1.1.infoSetsDedup r.1.2).getD r.2 0)
          encR encNat := listGetDWithInput (hIs.comp hr1) hridx 0
      have har : ComputableInPolyTime
          (fun r : ((EFG × RawProfile) × ℕ) × ℕ =>
            r.1.1.1.arityFast r.1.2 ((r.1.1.1.infoSetsDedup r.1.2).getD r.2 0))
          encR encUnary :=
        computableInPolyTime_arityFast.comp
          ((hqG.comp hr1).prod ((hqpBin.comp hr1).prod hIval))
      exact unary_lt.comp (hact.prod har)
    exact bool_and' hlenEq (allWithInput hrangeIdx hstepIdx)
  exact bool_and' hc1 (allWithInput hrangeP hstepP)

/-- `rawAction` is computable in polynomial time (unary `p`, binary `I`, unary output). -/
@[fun_prop]
theorem computableInPolyTime_rawAction :
    ComputableInPolyTime
      (fun x : (EFG × RawProfile) × (ℕ × ℕ) => rawAction x.1.1 x.1.2 x.2.1 x.2.2)
      (encPair (encPair encEFG encRawProfile) (encPair encUnary encNat)) encUnary := by
  let encGR := encPair encEFG encRawProfile
  let encPI := encPair encUnary encNat
  let encIn := encPair encGR encPI
  have hG : ComputableInPolyTime (fun x : (EFG × RawProfile) × (ℕ × ℕ) => x.1.1) encIn encEFG :=
    (fst encEFG encRawProfile).comp (fst encGR encPI)
  have hraw : ComputableInPolyTime (fun x : (EFG × RawProfile) × (ℕ × ℕ) => x.1.2)
      encIn encRawProfile := (snd encEFG encRawProfile).comp (fst encGR encPI)
  have hp : ComputableInPolyTime (fun x : (EFG × RawProfile) × (ℕ × ℕ) => x.2.1)
      encIn encUnary := (fst encUnary encNat).comp (snd encGR encPI)
  have hI : ComputableInPolyTime (fun x : (EFG × RawProfile) × (ℕ × ℕ) => x.2.2)
      encIn encNat := (snd encUnary encNat).comp (snd encGR encPI)
  have hrow : ComputableInPolyTime (fun x : (EFG × RawProfile) × (ℕ × ℕ) => x.1.2.getD x.2.1 [])
      encIn (encList encUnary) := listGetDWithInput hraw hp []
  have hIs : ComputableInPolyTime
      (fun x : (EFG × RawProfile) × (ℕ × ℕ) => x.1.1.infoSetsDedup x.2.1)
      encIn (encList encNat) :=
    computableInPolyTime_infoSetsDedup.comp (hG.prod (unary_to_binary.comp hp))
  have hidx : ComputableInPolyTime
      (fun x : (EFG × RawProfile) × (ℕ × ℕ) => (x.1.1.infoSetsDedup x.2.1).idxOf x.2.2)
      encIn encUnary := idxOfWithInput hIs hI
  exact listGetDWithInput hrow hidx 0

/-! ### Raw Profile Node Matching and Single-Info-Set Deviation Matching -/

/-- Polynomial-time check whether raw pure profile `raw` matches the path to node `v`. -/
@[expose] def rawMatchesNode (G : EFG) (raw : RawProfile) (v : ℕ) : Bool :=
  (List.range G.numPlayers).all fun p =>
    (G.playerHistoryFast p v).all fun pair =>
      decide (rawAction G raw p pair.1 = pair.2)

/-- Polynomial-time check whether `raw` overridden at `(p₀, I₀) ↦ a'` matches node `v`. -/
@[expose] def rawMatchesNodeSingleDev (G : EFG) (raw : RawProfile)
    (p₀ I₀ a' v : ℕ) : Bool :=
  (List.range G.numPlayers).all fun p =>
    (G.playerHistoryFast p v).all fun pair =>
      decide ((if decide (p = p₀) && decide (pair.1 = I₀) then a'
        else rawAction G raw p pair.1) = pair.2)

private theorem mem_infoSetsList_of_mem_playerHistory {G : EFG} (_hT : G.TreeValid)
    {p v I a : ℕ} (hv : v < G.nodes.length) (hmem : (I, a) ∈ G.playerHistory p v) :
    I ∈ G.infoSetsList p := by
  simp only [EFG.playerHistory_eq] at hmem
  rw [List.mem_filterMap] at hmem
  obtain ⟨⟨u, b⟩, hub, hsome⟩ := hmem
  have hult : u < G.nodes.length := lt_trans (G.lt_of_mem_rootPath hub) hv
  dsimp only at hsome
  rw [List.getElem?_eq_getElem hult] at hsome
  cases hnu : G.nodes[u] with
  | leaf _ => simp [hnu] at hsome
  | chance _ => simp [hnu] at hsome
  | decision p' I' edges =>
    simp only [hnu] at hsome
    split_ifs at hsome with hp
    · simp only [Option.some.injEq, Prod.mk.injEq] at hsome
      rcases hsome with ⟨rfl, _⟩
      exact (G.mem_infoSetsList_iff p I').mpr ⟨⟨u, hult⟩, edges, by simpa [hp] using hnu⟩

theorem rawMatchesNode_eq_true_iff {G : EFG} (hG : G.Valid) {raw : RawProfile}
    (hraw : rawProfileValid G raw = true) {v : ℕ} (hv : v < G.nodes.length) :
    rawMatchesNode G raw v = true ↔ G.matchesNode (rawToPureProfile hG raw hraw) v := by
  unfold rawMatchesNode
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h i pair hp hI
    have h1 := h i.1 i.2 pair (by rwa [G.playerHistoryFast_eq_playerHistory hG.1 hv])
    exact h1
  · intro h p hp pair hpair
    rw [G.playerHistoryFast_eq_playerHistory hG.1 hv] at hpair
    have hI : pair.1 ∈ G.infoSetsList p := mem_infoSetsList_of_mem_playerHistory hG.1 hv hpair
    exact h ⟨p, hp⟩ pair hpair hI

theorem rawMatchesNodeSingleDev_eq_true_iff {G : EFG} (hG : G.Valid) {raw : RawProfile}
    (hraw : rawProfileValid G raw = true) {p₀ : Fin G.numPlayers} {I₀ : G.InfoSet p₀}
    {a' : G.Actions p₀ I₀} {v : ℕ} (hv : v < G.nodes.length) :
    rawMatchesNodeSingleDev G raw p₀.1 I₀.1 a'.1 v = true ↔
      G.matchesNode (G.overrideProfile (rawToPureProfile hG raw hraw) (G.singleDev I₀ a')) v := by
  unfold rawMatchesNodeSingleDev; simp only [EFG.matchesNode_iff, EFG.matchesNodePlayer_iff,
    EFG.matchesHistory_iff]
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  have hact : ∀ (i : Fin G.numPlayers) (I : G.InfoSet i),
      (G.overrideProfile (rawToPureProfile hG raw hraw) (G.singleDev I₀ a') i I).1 =
        if decide (i.1 = p₀.1) && decide (I.1 = I₀.1) then a'.1
        else rawAction G raw i.1 I.1 := by
    intro i I
    by_cases hi : i = p₀
    · subst hi
      simp only [EFG.overrideProfile_eq, Function.update_self, EFG.overrideStrategy_eq,
        EFG.singleDev_eq,
        decide_true, Bool.true_and]
      by_cases hI : I = I₀
      · subst hI; simp
      · have hIval : I.1 ≠ I₀.1 := fun h => hI (Subtype.ext h)
        simp [hI, hIval, rawToPureProfile]
    · have hival : i.1 ≠ p₀.1 := fun h => hi (Fin.ext h)
      simp [EFG.overrideProfile_eq, Function.update_of_ne hi, hival, rawToPureProfile]
  constructor
  · intro h i pair hp hI
    rw [hact i ⟨pair.1, hI⟩]
    exact h i.1 i.2 pair (by rwa [G.playerHistoryFast_eq_playerHistory hG.1 hv])
  · intro h p hp pair hpair
    rw [G.playerHistoryFast_eq_playerHistory hG.1 hv] at hpair
    have hI : pair.1 ∈ G.infoSetsList p := mem_infoSetsList_of_mem_playerHistory hG.1 hv hpair
    have h1 := h ⟨p, hp⟩ pair hpair hI
    rwa [hact ⟨p, hp⟩ ⟨pair.1, hI⟩] at h1

/-- `rawMatchesNode` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_rawMatchesNode :
    ComputableInPolyTime (fun x : (EFG × RawProfile) × ℕ => rawMatchesNode x.1.1 x.1.2 x.2)
      (encPair (encPair encEFG encRawProfile) encUnary) encBool := by
  let encGR := encPair encEFG encRawProfile
  let encIn := encPair encGR encUnary
  have hG : ComputableInPolyTime (fun x : (EFG × RawProfile) × ℕ => x.1.1) encIn encEFG :=
    (fst encEFG encRawProfile).comp (fst encGR encUnary)
  have hrangeP : ComputableInPolyTime
      (fun x : (EFG × RawProfile) × ℕ => List.range x.1.1.numPlayers) encIn (encList encUnary) :=
    range.comp (encEFG_numPlayers_polyTime hG)
  have hstepP : ComputableInPolyTime
      (fun q : ((EFG × RawProfile) × ℕ) × ℕ =>
        (q.1.1.1.playerHistoryFast q.2 q.1.2).all fun pair =>
          decide (rawAction q.1.1.1 q.1.1.2 q.2 pair.1 = pair.2))
      (encPair encIn encUnary) encBool := by
    let encQ := encPair encIn encUnary
    have hqG : ComputableInPolyTime (fun q : ((EFG × RawProfile) × ℕ) × ℕ => q.1.1.1)
        encQ encEFG := hG.comp (fst encIn encUnary)
    have hqGR : ComputableInPolyTime (fun q : ((EFG × RawProfile) × ℕ) × ℕ => q.1.1)
        encQ encGR := (fst encGR encUnary).comp (fst encIn encUnary)
    have hqv : ComputableInPolyTime (fun q : ((EFG × RawProfile) × ℕ) × ℕ => q.1.2)
        encQ encUnary := (snd encGR encUnary).comp (fst encIn encUnary)
    have hqp : ComputableInPolyTime (fun q : ((EFG × RawProfile) × ℕ) × ℕ => q.2)
        encQ encUnary := snd encIn encUnary
    have hhist : ComputableInPolyTime
        (fun q : ((EFG × RawProfile) × ℕ) × ℕ => q.1.1.1.playerHistoryFast q.2 q.1.2)
        encQ (encList (encPair encNat encUnary)) :=
      computableInPolyTime_playerHistoryFast.comp
        (hqG.prod ((unary_to_binary.comp hqp).prod hqv))
    have hpair : ComputableInPolyTime
        (fun r : (((EFG × RawProfile) × ℕ) × ℕ) × (ℕ × ℕ) =>
          decide (rawAction r.1.1.1.1 r.1.1.1.2 r.1.2 r.2.1 = r.2.2))
        (encPair encQ (encPair encNat encUnary)) encBool := by
      let encP := encPair encNat encUnary
      have hr1 := fst encQ encP
      have hr2 := snd encQ encP
      have hact := computableInPolyTime_rawAction.comp
        ((hqGR.comp hr1).prod ((hqp.comp hr1).prod ((fst encNat encUnary).comp hr2)))
      exact decide_eq' hact ((snd encNat encUnary).comp hr2)
    exact allWithInput hhist hpair
  exact allWithInput hrangeP hstepP

/-- `rawMatchesNodeSingleDev` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_rawMatchesNodeSingleDev :
    ComputableInPolyTime
      (fun x : ((EFG × RawProfile) × (ℕ × (ℕ × ℕ))) × ℕ =>
        rawMatchesNodeSingleDev x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
      (encPair (encPair (encPair encEFG encRawProfile)
        (encPair encUnary (encPair encNat encUnary))) encUnary) encBool := by
  let encGR := encPair encEFG encRawProfile
  let encDev := encPair encUnary (encPair encNat encUnary)
  let encA := encPair encGR encDev
  let encIn := encPair encA encUnary
  have hGR : ComputableInPolyTime
      (fun x : ((EFG × RawProfile) × (ℕ × (ℕ × ℕ))) × ℕ => x.1.1) encIn encGR :=
    (fst encGR encDev).comp (fst encA encUnary)
  have hG : ComputableInPolyTime
      (fun x : ((EFG × RawProfile) × (ℕ × (ℕ × ℕ))) × ℕ => x.1.1.1) encIn encEFG :=
    (fst encEFG encRawProfile).comp hGR
  have hDev : ComputableInPolyTime
      (fun x : ((EFG × RawProfile) × (ℕ × (ℕ × ℕ))) × ℕ => x.1.2) encIn encDev :=
    (snd encGR encDev).comp (fst encA encUnary)
  have hp₀ : ComputableInPolyTime
      (fun x : ((EFG × RawProfile) × (ℕ × (ℕ × ℕ))) × ℕ => x.1.2.1) encIn encUnary :=
    (fst encUnary (encPair encNat encUnary)).comp hDev
  have hI₀ : ComputableInPolyTime
      (fun x : ((EFG × RawProfile) × (ℕ × (ℕ × ℕ))) × ℕ => x.1.2.2.1) encIn encNat :=
    (fst encNat encUnary).comp ((snd encUnary (encPair encNat encUnary)).comp hDev)
  have ha' : ComputableInPolyTime
      (fun x : ((EFG × RawProfile) × (ℕ × (ℕ × ℕ))) × ℕ => x.1.2.2.2) encIn encUnary :=
    (snd encNat encUnary).comp ((snd encUnary (encPair encNat encUnary)).comp hDev)
  have hv : ComputableInPolyTime
      (fun x : ((EFG × RawProfile) × (ℕ × (ℕ × ℕ))) × ℕ => x.2) encIn encUnary :=
    snd encA encUnary
  have hrangeP : ComputableInPolyTime
      (fun x : ((EFG × RawProfile) × (ℕ × (ℕ × ℕ))) × ℕ => List.range x.1.1.1.numPlayers)
      encIn (encList encUnary) := range.comp (encEFG_numPlayers_polyTime hG)
  have hstepP : ComputableInPolyTime
      (fun q : (((EFG × RawProfile) × (ℕ × (ℕ × ℕ))) × ℕ) × ℕ =>
        (q.1.1.1.1.playerHistoryFast q.2 q.1.2).all fun pair =>
          decide ((if decide (q.2 = q.1.1.2.1) && decide (pair.1 = q.1.1.2.2.1) then q.1.1.2.2.2
            else rawAction q.1.1.1.1 q.1.1.1.2 q.2 pair.1) = pair.2))
      (encPair encIn encUnary) encBool := by
    let encQ := encPair encIn encUnary
    have hq1 := fst encIn encUnary
    have hqp := snd encIn encUnary
    have hhist : ComputableInPolyTime
        (fun q : (((EFG × RawProfile) × (ℕ × (ℕ × ℕ))) × ℕ) × ℕ =>
          q.1.1.1.1.playerHistoryFast q.2 q.1.2)
        encQ (encList (encPair encNat encUnary)) :=
      computableInPolyTime_playerHistoryFast.comp
        ((hG.comp hq1).prod ((unary_to_binary.comp hqp).prod (hv.comp hq1)))
    have hpair : ComputableInPolyTime
        (fun r : ((((EFG × RawProfile) × (ℕ × (ℕ × ℕ))) × ℕ) × ℕ) × (ℕ × ℕ) =>
          decide ((if decide (r.1.2 = r.1.1.1.2.1) && decide (r.2.1 = r.1.1.1.2.2.1) then
              r.1.1.1.2.2.2
            else rawAction r.1.1.1.1.1 r.1.1.1.1.2 r.1.2 r.2.1) = r.2.2))
        (encPair encQ (encPair encNat encUnary)) encBool := by
      let encP := encPair encNat encUnary
      have hr1 := fst encQ encP
      have hr2 := snd encQ encP
      have hcond := bool_and'
        (decide_eq' (hqp.comp hr1) (hp₀.comp (hq1.comp hr1)))
        (decide_eq' ((fst encNat encUnary).comp hr2) (hI₀.comp (hq1.comp hr1)))
      have hact0 := computableInPolyTime_rawAction.comp
        ((hGR.comp (hq1.comp hr1)).prod ((hqp.comp hr1).prod ((fst encNat encUnary).comp hr2)))
      have hact := ite hcond (ha'.comp (hq1.comp hr1)) hact0
      exact decide_eq' hact ((snd encNat encUnary).comp hr2)
    exact allWithInput hhist hpair
  exact allWithInput hrangeP hstepP

/-! ### Pure AFCE = Pure AFCCE and Polynomial-Time Verifier -/

/-- On a pure correlation plan `G.purePlan σ`, AFCE and AFCCE coincide. -/
theorem EFG.isAFCE_purePlan_iff_isAFCCE_purePlan {G : EFG} (hG : G.Valid) (σ : G.PureProfile) :
    G.IsAFCE (G.purePlan σ) ↔ G.IsAFCCE (G.purePlan σ) := by
  classical
  constructor
  · exact G.isAFCCE_of_isAFCE hG
  · intro hAFCCE
    rw [G.isAFCCE_iff_unnormalized hG] at hAFCCE
    rw [G.isAFCE_iff_unnormalized hG]
    refine ⟨hAFCCE.1, fun i I a a' => ?_⟩
    have hI := hAFCCE.2 i I a'
    by_cases ha : σ i I = a
    · have h1 : ∀ v ∈ G.leaves,
          G.purePlan σ σ * (G.chanceReach v.1 : ℝ) * G.indNode σ v.1 * G.indAction σ I a *
            G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ) =
          G.purePlan σ σ * (G.chanceReach v.1 : ℝ) * G.indNode σ v.1 * G.indInfoSet I v.1 *
            (G.payoff v.1 i.1 : ℝ) := fun v _ => by simp [EFG.indAction_eq, ha]
      have h2 : ∀ v ∈ G.leaves,
          G.purePlan σ σ * (G.chanceReach v.1 : ℝ) *
            G.indNode (G.overrideProfile σ (G.singleDev I a')) v.1 * G.indAction σ I a *
            G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ) =
          G.purePlan σ σ * (G.chanceReach v.1 : ℝ) *
            G.indNode (G.overrideProfile σ (G.singleDev I a')) v.1 * G.indInfoSet I v.1 *
            (G.payoff v.1 i.1 : ℝ) := fun v _ => by simp [EFG.indAction_eq, ha]
      have hcollapse : ∀ (f : G.PureProfile → Fin G.nodes.length → ℝ),
          (∑ τ : G.PureProfile, ∑ v ∈ G.leaves, G.purePlan σ τ * f τ v) =
          ∑ v ∈ G.leaves, G.purePlan σ σ * f σ v := fun f => by
        rw [Finset.sum_eq_single σ]
        · intro τ _ hne; simp [EFG.purePlan_apply, hne]
        · intro h; exact absurd (Finset.mem_univ σ) h
      have hL : (∑ τ : G.PureProfile, ∑ v ∈ G.leaves,
            G.purePlan σ τ * (G.chanceReach v.1 : ℝ) * G.indNode τ v.1 * G.indAction τ I a *
              G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)) =
          ∑ τ : G.PureProfile, ∑ v ∈ G.leaves,
            G.purePlan σ τ * (G.chanceReach v.1 : ℝ) * G.indNode τ v.1 * G.indInfoSet I v.1 *
              (G.payoff v.1 i.1 : ℝ) := by
        simp_rw [mul_assoc]
        rw [hcollapse, hcollapse]
        refine Finset.sum_congr rfl fun v hv => by
          have := h1 v hv; linarith
      have hR : (∑ τ : G.PureProfile, ∑ v ∈ G.leaves,
            G.purePlan σ τ * (G.chanceReach v.1 : ℝ) *
              G.indNode (G.overrideProfile τ (G.singleDev I a')) v.1 * G.indAction τ I a *
              G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)) =
          ∑ τ : G.PureProfile, ∑ v ∈ G.leaves,
            G.purePlan σ τ * (G.chanceReach v.1 : ℝ) *
              G.indNode (G.overrideProfile τ (G.singleDev I a')) v.1 * G.indInfoSet I v.1 *
              (G.payoff v.1 i.1 : ℝ) := by
        simp_rw [mul_assoc]
        rw [hcollapse, hcollapse]
        refine Finset.sum_congr rfl fun v hv => by
          have := h2 v hv; linarith
      rw [hL, hR]; exact hI
    · have hzero1 : (∑ τ : G.PureProfile, ∑ v ∈ G.leaves,
          G.purePlan σ τ * (G.chanceReach v.1 : ℝ) * G.indNode τ v.1 * G.indAction τ I a *
            G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)) = 0 := by
        apply Finset.sum_eq_zero; intro τ _
        apply Finset.sum_eq_zero; intro v _
        by_cases hτ : τ = σ
        · subst hτ; simp [EFG.indAction_eq, ha]
        · simp [EFG.purePlan_apply, hτ]
      have hzero2 : (∑ τ : G.PureProfile, ∑ v ∈ G.leaves,
          G.purePlan σ τ * (G.chanceReach v.1 : ℝ) *
            G.indNode (G.overrideProfile τ (G.singleDev I a')) v.1 * G.indAction τ I a *
            G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)) = 0 := by
        apply Finset.sum_eq_zero; intro τ _
        apply Finset.sum_eq_zero; intro v _
        by_cases hτ : τ = σ
        · subst hτ; simp [EFG.indAction_eq, ha]
        · simp [EFG.purePlan_apply, hτ]
      rw [hzero1, hzero2]

/-- Check one single-information-set AFCCE inequality `(p, I, a')` for a raw pure profile `raw`. -/
@[expose] def rawPureAFCEDevLe (G : EFG) (raw : RawProfile) (p I a' : ℕ) : Bool :=
  let follow := ((List.range G.nodes.length).map fun v =>
    if G.isLeaf v && rawMatchesNode G raw v && G.descendantOfInfoSetFast p I v then
      G.chanceReachFast v * G.payoff v p
    else 0).sum
  let dev := ((List.range G.nodes.length).map fun v =>
    if G.isLeaf v && rawMatchesNodeSingleDev G raw p I a' v &&
        G.descendantOfInfoSetFast p I v then
      G.chanceReachFast v * G.payoff v p
    else 0).sum
  decide (dev ≤ follow)

/-- Full polynomial-time NP verifier for `PureAFCEAnyTwoPlayerNoChance` and
`PureAFCCEAnyTwoPlayerNoChance`. -/
@[expose] def pureAFCEVerifier (x : EFG × RawProfile) : Bool :=
  let G := x.1
  let raw := x.2
  G.validBool && G.isTwoPlayerNoChanceBool && rawProfileValid G raw &&
  (List.range G.numPlayers).all fun p =>
    (G.infoSetsDedup p).all fun I =>
      (List.range (G.arityFast p I)).all fun a' =>
        rawPureAFCEDevLe G raw p I a'

private theorem rat_list_sum_map_range_eq_sum_fin (n : ℕ) (f : ℕ → ℚ) :
    (((List.range n).map f).sum : ℝ) = ∑ v : Fin n, (f v.1 : ℝ) := by
  have hgo : ∀ k : ℕ, (((List.range k).map f).sum : ℝ) = ∑ v ∈ Finset.range k, (f v : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, Rat.cast_add, ih, Finset.sum_range_succ]
  rw [hgo n, ← Fin.sum_univ_eq_sum_range]

private theorem rawPureAFCEDevLe_eq_true_iff {G : EFG} (hG : G.Valid) {raw : RawProfile}
    (hraw : rawProfileValid G raw = true) (p : Fin G.numPlayers) (I : G.InfoSet p)
    (a' : G.Actions p I) :
    rawPureAFCEDevLe G raw p.1 I.1 a'.1 = true ↔
      (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        G.purePlan (rawToPureProfile hG raw hraw) σ * (G.chanceReach v.1 : ℝ) *
          G.indNode σ v.1 * G.indInfoSet I v.1 * (G.payoff v.1 p.1 : ℝ)) ≥
      (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        G.purePlan (rawToPureProfile hG raw hraw) σ * (G.chanceReach v.1 : ℝ) *
          G.indNode (G.overrideProfile σ (G.singleDev I a')) v.1 *
          G.indInfoSet I v.1 * (G.payoff v.1 p.1 : ℝ)) := by
  classical
  set σ₀ := rawToPureProfile hG raw hraw
  have hfol : ((((List.range G.nodes.length).map fun v =>
      if G.isLeaf v && rawMatchesNode G raw v && G.descendantOfInfoSetFast p.1 I.1 v then
        G.chanceReachFast v * G.payoff v p.1 else 0).sum : ℚ) : ℝ) =
      ∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        G.purePlan σ₀ σ * (G.chanceReach v.1 : ℝ) * G.indNode σ v.1 * G.indInfoSet I v.1 *
          (G.payoff v.1 p.1 : ℝ) := by
    rw [rat_list_sum_map_range_eq_sum_fin, Finset.sum_eq_single σ₀]
    · simp only [EFG.purePlan_apply, ↓reduceIte, one_mul, EFG.leaves_eq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [G.descendantOfInfoSetFast_eq hG.1 v.2, G.chanceReachFast_eq_chanceReach hG.1 v.2]
      by_cases hleaf : G.isLeaf v.1 = true
      · by_cases hm : rawMatchesNode G raw v.1 = true
        · have hm' : G.matchesNode σ₀ v.1 := (rawMatchesNode_eq_true_iff hG hraw v.2).mp hm
          by_cases hd : G.descendantOfInfoSet p.1 I.1 v.1 = true
          · simp [hleaf, hm, hd, G.indNode_of_matches hm', EFG.indInfoSet_eq]
          · simp [hleaf, hm, hd, EFG.indInfoSet_eq]
        · have hm' : ¬ G.matchesNode σ₀ v.1 := fun h =>
            hm ((rawMatchesNode_eq_true_iff hG hraw v.2).mpr h)
          simp [hleaf, hm, G.indNode_of_not_matches hm']
      · simp [hleaf]
    · intro τ _ hne; apply Finset.sum_eq_zero; intro v _; simp [EFG.purePlan_apply, hne]
    · intro h; exact absurd (Finset.mem_univ σ₀) h
  have hdev : ((((List.range G.nodes.length).map fun v =>
      if G.isLeaf v && rawMatchesNodeSingleDev G raw p.1 I.1 a'.1 v &&
          G.descendantOfInfoSetFast p.1 I.1 v then
        G.chanceReachFast v * G.payoff v p.1 else 0).sum : ℚ) : ℝ) =
      ∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        G.purePlan σ₀ σ * (G.chanceReach v.1 : ℝ) *
          G.indNode (G.overrideProfile σ (G.singleDev I a')) v.1 *
          G.indInfoSet I v.1 * (G.payoff v.1 p.1 : ℝ) := by
    rw [rat_list_sum_map_range_eq_sum_fin, Finset.sum_eq_single σ₀]
    · simp only [EFG.purePlan_apply, ↓reduceIte, one_mul, EFG.leaves_eq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [G.descendantOfInfoSetFast_eq hG.1 v.2, G.chanceReachFast_eq_chanceReach hG.1 v.2]
      by_cases hleaf : G.isLeaf v.1 = true
      · by_cases hm : rawMatchesNodeSingleDev G raw p.1 I.1 a'.1 v.1 = true
        · have hm' : G.matchesNode (G.overrideProfile σ₀ (G.singleDev I a')) v.1 :=
            (rawMatchesNodeSingleDev_eq_true_iff hG hraw v.2).mp hm
          by_cases hd : G.descendantOfInfoSet p.1 I.1 v.1 = true
          · simp [hleaf, hm, hd, G.indNode_of_matches hm', EFG.indInfoSet_eq]
          · simp [hleaf, hm, hd, EFG.indInfoSet_eq]
        · have hm' : ¬ G.matchesNode (G.overrideProfile σ₀ (G.singleDev I a')) v.1 := fun h =>
            hm ((rawMatchesNodeSingleDev_eq_true_iff hG hraw v.2).mpr h)
          simp [hleaf, hm, G.indNode_of_not_matches hm']
      · simp [hleaf]
    · intro τ _ hne; apply Finset.sum_eq_zero; intro v _; simp [EFG.purePlan_apply, hne]
    · intro h; exact absurd (Finset.mem_univ σ₀) h
  unfold rawPureAFCEDevLe
  rw [decide_eq_true_eq, ← Rat.cast_le (K := ℝ), hfol, hdev]

theorem pureAFCEVerifier_sound (G : EFG) (raw : RawProfile)
    (h : pureAFCEVerifier (G, raw) = true) : G ∈ PureAFCEAnyTwoPlayerNoChance := by
  unfold pureAFCEVerifier at h
  simp only [Bool.and_eq_true, EFG.validBool_eq_true_iff, EFG.isTwoPlayerNoChanceBool_eq_true_iff,
    List.all_eq_true, List.mem_range] at h
  rcases h with ⟨⟨⟨hG, h2p⟩, hraw⟩, hall⟩
  refine ⟨hG, h2p, rawToPureProfile hG raw hraw, ?_⟩
  rw [G.isAFCE_purePlan_iff_isAFCCE_purePlan hG, G.isAFCCE_iff_unnormalized hG]
  refine ⟨G.isMixedStrategy_purePlan _, fun p I a' => ?_⟩
  have hI_dedup : I.1 ∈ G.infoSetsDedup p.1 := (G.mem_infoSetsDedup_iff p.1 I.1).mpr I.2
  have ha'_lt : a'.1 < G.arityFast p.1 I.1 := by
    rw [G.arityFast_eq_arity hG I.2]; exact a'.2
  exact (rawPureAFCEDevLe_eq_true_iff hG hraw p I a').mp (hall p.1 p.2 I.1 hI_dedup a'.1 ha'_lt)

theorem pureAFCEVerifier_complete (G : EFG) (h : G ∈ PureAFCEAnyTwoPlayerNoChance) :
    ∃ raw : RawProfile, pureAFCEVerifier (G, raw) = true ∧
      (encRawProfile raw).length ≤
        (encEFG G).length * (2 * ((encEFG G).length * (2 * (encEFG G).length + 1)) + 1) := by
  rcases h with ⟨hG, h2p, σ, hAFCE⟩
  refine ⟨pureProfileToRaw G σ, ?_, length_encRawProfile_pureProfileToRaw_le hG σ⟩
  have hraw := rawProfileValid_pureProfileToRaw hG σ
  have hAFCCE := (G.isAFCE_purePlan_iff_isAFCCE_purePlan hG σ).mp hAFCE
  rw [G.isAFCCE_iff_unnormalized hG] at hAFCCE
  unfold pureAFCEVerifier
  simp only [Bool.and_eq_true, EFG.validBool_eq_true_iff, EFG.isTwoPlayerNoChanceBool_eq_true_iff,
    List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨hG, h2p⟩, hraw⟩, fun p hp I hI_dedup a' ha' => ?_⟩
  have hI : I ∈ G.infoSetsList p := (G.mem_infoSetsDedup_iff p I).mp hI_dedup
  have ha'_lt : a' < G.arity p I := by rwa [G.arityFast_eq_arity hG hI] at ha'
  rw [rawPureAFCEDevLe_eq_true_iff hG hraw ⟨p, hp⟩ ⟨I, hI⟩ ⟨a', ha'_lt⟩,
    rawToPureProfile_pureProfileToRaw hG σ]
  exact hAFCCE.2 ⟨p, hp⟩ ⟨I, hI⟩ ⟨a', ha'_lt⟩

private abbrev rawDevIn := (EFG × RawProfile) × (ℕ × (ℕ × ℕ))

private abbrev encRawDevIn : rawDevIn ↪ List Bool :=
  encPair (encPair encEFG encRawProfile) (encPair encUnary (encPair encNat encUnary))

private theorem rat_mul_comp {α : Type} {enc : α ↪ List Bool} {f g : α → ℚ}
    (hf : ComputableInPolyTime f enc encRat) (hg : ComputableInPolyTime g enc encRat) :
    ComputableInPolyTime (fun x => f x * g x) enc encRat := by
  refine (rat_mul' hf hg).of_enc_eq fun x => congrArg encRat ?_
  generalize f x = a
  generalize g x = b
  rfl

private theorem computableInPolyTime_rawDevChance :
    ComputableInPolyTime (fun q : rawDevIn × ℕ => q.1.1.1.chanceReachFast q.2)
      (encPair encRawDevIn encUnary) encRat := by
  have hq1 : ComputableInPolyTime (fun q : rawDevIn × ℕ => q.1)
      (encPair encRawDevIn encUnary) encRawDevIn := fst encRawDevIn encUnary
  have hqv : ComputableInPolyTime (fun q : rawDevIn × ℕ => q.2)
      (encPair encRawDevIn encUnary) encUnary := snd encRawDevIn encUnary
  have hGR : ComputableInPolyTime (fun q : rawDevIn × ℕ => q.1.1)
      (encPair encRawDevIn encUnary) (encPair encEFG encRawProfile) :=
    (fst (encPair encEFG encRawProfile) (encPair encUnary (encPair encNat encUnary))).comp hq1
  have hG : ComputableInPolyTime (fun q : rawDevIn × ℕ => q.1.1.1)
      (encPair encRawDevIn encUnary) encEFG := (fst encEFG encRawProfile).comp hGR
  exact (computableInPolyTime_chanceReachFast.comp (hG.prod hqv)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_rawDevPay :
    ComputableInPolyTime (fun q : rawDevIn × ℕ => q.1.1.1.payoff q.2 q.1.2.1)
      (encPair encRawDevIn encUnary) encRat := by
  have hq1 : ComputableInPolyTime (fun q : rawDevIn × ℕ => q.1)
      (encPair encRawDevIn encUnary) encRawDevIn := fst encRawDevIn encUnary
  have hqv : ComputableInPolyTime (fun q : rawDevIn × ℕ => q.2)
      (encPair encRawDevIn encUnary) encUnary := snd encRawDevIn encUnary
  have hGR : ComputableInPolyTime (fun q : rawDevIn × ℕ => q.1.1)
      (encPair encRawDevIn encUnary) (encPair encEFG encRawProfile) :=
    (fst (encPair encEFG encRawProfile) (encPair encUnary (encPair encNat encUnary))).comp hq1
  have hG : ComputableInPolyTime (fun q : rawDevIn × ℕ => q.1.1.1)
      (encPair encRawDevIn encUnary) encEFG := (fst encEFG encRawProfile).comp hGR
  have hDev : ComputableInPolyTime (fun q : rawDevIn × ℕ => q.1.2)
      (encPair encRawDevIn encUnary) (encPair encUnary (encPair encNat encUnary)) :=
    (snd (encPair encEFG encRawProfile) (encPair encUnary (encPair encNat encUnary))).comp hq1
  have hp : ComputableInPolyTime (fun q : rawDevIn × ℕ => q.1.2.1)
      (encPair encRawDevIn encUnary) encUnary :=
    (fst encUnary (encPair encNat encUnary)).comp hDev
  exact (computableInPolyTime_payoff.comp (hG.prod (hqv.prod hp))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_rawDevVal :
    ComputableInPolyTime
      (fun q : rawDevIn × ℕ => q.1.1.1.chanceReachFast q.2 * q.1.1.1.payoff q.2 q.1.2.1)
      (encPair encRawDevIn encUnary) encRat :=
  rat_mul_comp computableInPolyTime_rawDevChance computableInPolyTime_rawDevPay

private theorem computableInPolyTime_rawDevCondFol :
    ComputableInPolyTime
      (fun q : rawDevIn × ℕ =>
        q.1.1.1.isLeaf q.2 && rawMatchesNode q.1.1.1 q.1.1.2 q.2 &&
          q.1.1.1.descendantOfInfoSetFast q.1.2.1 q.1.2.2.1 q.2)
      (encPair encRawDevIn encUnary) encBool := by
  have hq1 : ComputableInPolyTime (fun q : rawDevIn × ℕ => q.1)
      (encPair encRawDevIn encUnary) encRawDevIn := fst _ _
  have hqv : ComputableInPolyTime (fun q : rawDevIn × ℕ => q.2)
      (encPair encRawDevIn encUnary) encUnary := snd _ _
  have hGR : ComputableInPolyTime (fun q : rawDevIn × ℕ => q.1.1)
      (encPair encRawDevIn encUnary) (encPair encEFG encRawProfile) :=
    (fst (encPair encEFG encRawProfile) _).comp hq1
  have hG : ComputableInPolyTime (fun q : rawDevIn × ℕ => q.1.1.1)
      (encPair encRawDevIn encUnary) encEFG := (fst encEFG encRawProfile).comp hGR
  have hDev : ComputableInPolyTime (fun q : rawDevIn × ℕ => q.1.2)
      (encPair encRawDevIn encUnary) (encPair encUnary (encPair encNat encUnary)) :=
    (snd (encPair encEFG encRawProfile) _).comp hq1
  have hp : ComputableInPolyTime (fun q : rawDevIn × ℕ => q.1.2.1)
      (encPair encRawDevIn encUnary) encUnary := (fst encUnary _).comp hDev
  have hI : ComputableInPolyTime (fun q : rawDevIn × ℕ => q.1.2.2.1)
      (encPair encRawDevIn encUnary) encNat :=
    (fst encNat encUnary).comp ((snd encUnary _).comp hDev)
  have hleaf := computableInPolyTime_isLeaf.comp (hG.prod hqv)
  have hmFol := computableInPolyTime_rawMatchesNode.comp (hGR.prod hqv)
  have hdesc := computableInPolyTime_descendantOfInfoSetFast.comp
    (hG.prod ((unary_to_binary.comp hp).prod (hI.prod hqv)))
  exact bool_and' (bool_and' hleaf hmFol) hdesc

private theorem computableInPolyTime_rawDevCondDev :
    ComputableInPolyTime
      (fun q : rawDevIn × ℕ =>
        q.1.1.1.isLeaf q.2 &&
          rawMatchesNodeSingleDev q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 &&
          q.1.1.1.descendantOfInfoSetFast q.1.2.1 q.1.2.2.1 q.2)
      (encPair encRawDevIn encUnary) encBool := by
  have hq1 : ComputableInPolyTime (fun q : rawDevIn × ℕ => q.1)
      (encPair encRawDevIn encUnary) encRawDevIn := fst _ _
  have hqv : ComputableInPolyTime (fun q : rawDevIn × ℕ => q.2)
      (encPair encRawDevIn encUnary) encUnary := snd _ _
  have hG : ComputableInPolyTime (fun q : rawDevIn × ℕ => q.1.1.1)
      (encPair encRawDevIn encUnary) encEFG :=
    (fst encEFG encRawProfile).comp ((fst (encPair encEFG encRawProfile) _).comp hq1)
  have hDev : ComputableInPolyTime (fun q : rawDevIn × ℕ => q.1.2)
      (encPair encRawDevIn encUnary) (encPair encUnary (encPair encNat encUnary)) :=
    (snd (encPair encEFG encRawProfile) _).comp hq1
  have hp : ComputableInPolyTime (fun q : rawDevIn × ℕ => q.1.2.1)
      (encPair encRawDevIn encUnary) encUnary := (fst encUnary _).comp hDev
  have hI : ComputableInPolyTime (fun q : rawDevIn × ℕ => q.1.2.2.1)
      (encPair encRawDevIn encUnary) encNat :=
    (fst encNat encUnary).comp ((snd encUnary _).comp hDev)
  have hleaf := computableInPolyTime_isLeaf.comp (hG.prod hqv)
  have hdesc := computableInPolyTime_descendantOfInfoSetFast.comp
    (hG.prod ((unary_to_binary.comp hp).prod (hI.prod hqv)))
  exact bool_and' (bool_and' hleaf computableInPolyTime_rawMatchesNodeSingleDev) hdesc

private theorem computableInPolyTime_rawPureAFCEDevLe_fol :
    ComputableInPolyTime
      (fun x : rawDevIn =>
        ((List.range x.1.1.nodes.length).map fun v =>
          if x.1.1.isLeaf v && rawMatchesNode x.1.1 x.1.2 v &&
              x.1.1.descendantOfInfoSetFast x.2.1 x.2.2.1 v then
            x.1.1.chanceReachFast v * x.1.1.payoff v x.2.1 else 0).sum)
      encRawDevIn encRat := by
  have hG : ComputableInPolyTime (fun x : rawDevIn => x.1.1) encRawDevIn encEFG :=
    (fst encEFG encRawProfile).comp (fst (encPair encEFG encRawProfile) _)
  have hrangeV : ComputableInPolyTime (fun x : rawDevIn => List.range x.1.1.nodes.length)
      encRawDevIn (encList encUnary) :=
    range.comp ((length encNodeSpec).comp (encEFG_nodes_polyTime hG))
  have hterm := ite computableInPolyTime_rawDevCondFol computableInPolyTime_rawDevVal
    (const (0 : ℚ))
  have hmap := mapWithInput
    (f := fun (x : rawDevIn) (v : ℕ) =>
      if (x.1.1.isLeaf v && rawMatchesNode x.1.1 x.1.2 v &&
          x.1.1.descendantOfInfoSetFast x.2.1 x.2.2.1 v) = true then
        x.1.1.chanceReachFast v * x.1.1.payoff v x.2.1 else 0)
    hrangeV hterm
  exact (computableInPolyTime_rat_sum.comp hmap).of_enc_eq fun _ => congrArg encRat rfl

private theorem computableInPolyTime_rawPureAFCEDevLe_dev :
    ComputableInPolyTime
      (fun x : rawDevIn =>
        ((List.range x.1.1.nodes.length).map fun v =>
          if x.1.1.isLeaf v && rawMatchesNodeSingleDev x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2 v &&
              x.1.1.descendantOfInfoSetFast x.2.1 x.2.2.1 v then
            x.1.1.chanceReachFast v * x.1.1.payoff v x.2.1 else 0).sum)
      encRawDevIn encRat := by
  have hG : ComputableInPolyTime (fun x : rawDevIn => x.1.1) encRawDevIn encEFG :=
    (fst encEFG encRawProfile).comp (fst (encPair encEFG encRawProfile) _)
  have hrangeV : ComputableInPolyTime (fun x : rawDevIn => List.range x.1.1.nodes.length)
      encRawDevIn (encList encUnary) :=
    range.comp ((length encNodeSpec).comp (encEFG_nodes_polyTime hG))
  have hterm := ite computableInPolyTime_rawDevCondDev computableInPolyTime_rawDevVal
    (const (0 : ℚ))
  have hmap := mapWithInput
    (f := fun (x : rawDevIn) (v : ℕ) =>
      if (x.1.1.isLeaf v && rawMatchesNodeSingleDev x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2 v &&
          x.1.1.descendantOfInfoSetFast x.2.1 x.2.2.1 v) = true then
        x.1.1.chanceReachFast v * x.1.1.payoff v x.2.1 else 0)
    hrangeV hterm
  exact (computableInPolyTime_rat_sum.comp hmap).of_enc_eq fun _ => congrArg encRat rfl

/-- `rawPureAFCEDevLe` is computable in polynomial time. -/
theorem computableInPolyTime_rawPureAFCEDevLe :
    ComputableInPolyTime
      (fun x : (EFG × RawProfile) × (ℕ × (ℕ × ℕ)) =>
        rawPureAFCEDevLe x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2)
      (encPair (encPair encEFG encRawProfile)
        (encPair encUnary (encPair encNat encUnary))) encBool := by
  refine (rat_le' computableInPolyTime_rawPureAFCEDevLe_dev
    computableInPolyTime_rawPureAFCEDevLe_fol).of_enc_eq fun x => congrArg encBool ?_
  unfold rawPureAFCEDevLe
  rfl

private theorem computableInPolyTime_pureAFCEVerifier_allA :
    ComputableInPolyTime
      (fun r : ((EFG × RawProfile) × ℕ) × ℕ =>
        (List.range (r.1.1.1.arityFast r.1.2 r.2)).all fun a' =>
          rawPureAFCEDevLe r.1.1.1 r.1.1.2 r.1.2 r.2 a')
      (encPair (encPair (encPair encEFG encRawProfile) encUnary) encNat) encBool := by
  let encIn := encPair encEFG encRawProfile
  let encQ := encPair encIn encUnary
  let encR := encPair encQ encNat
  have hG_r : ComputableInPolyTime (fun r : ((EFG × RawProfile) × ℕ) × ℕ => r.1.1.1)
      encR encEFG :=
    (fst encEFG encRawProfile).comp ((fst encIn encUnary).comp (fst encQ encNat))
  have hp_r : ComputableInPolyTime (fun r : ((EFG × RawProfile) × ℕ) × ℕ => r.1.2)
      encR encUnary :=
    (snd encIn encUnary).comp (fst encQ encNat)
  have hI_r : ComputableInPolyTime (fun r : ((EFG × RawProfile) × ℕ) × ℕ => r.2)
      encR encNat :=
    snd encQ encNat
  have hrangeA : ComputableInPolyTime
      (fun r : ((EFG × RawProfile) × ℕ) × ℕ => List.range (r.1.1.1.arityFast r.1.2 r.2))
      encR (encList encUnary) :=
    range.comp (computableInPolyTime_arityFast.comp
      (hG_r.prod ((unary_to_binary.comp hp_r).prod hI_r)))
  have hstepA : ComputableInPolyTime
      (fun s : (((EFG × RawProfile) × ℕ) × ℕ) × ℕ =>
        rawPureAFCEDevLe s.1.1.1.1 s.1.1.1.2 s.1.1.2 s.1.2 s.2)
      (encPair encR encUnary) encBool := by
    have hs1 : ComputableInPolyTime
        (fun s : (((EFG × RawProfile) × ℕ) × ℕ) × ℕ => s.1) (encPair encR encUnary) encR :=
      fst encR encUnary
    have hsa' : ComputableInPolyTime
        (fun s : (((EFG × RawProfile) × ℕ) × ℕ) × ℕ => s.2) (encPair encR encUnary) encUnary :=
      snd encR encUnary
    have hGR : ComputableInPolyTime
        (fun s : (((EFG × RawProfile) × ℕ) × ℕ) × ℕ => s.1.1.1) (encPair encR encUnary) encIn :=
      ((fst encIn encUnary).comp (fst encQ encNat)).comp hs1
    have hsp : ComputableInPolyTime
        (fun s : (((EFG × RawProfile) × ℕ) × ℕ) × ℕ => s.1.1.2)
        (encPair encR encUnary) encUnary :=
      hp_r.comp hs1
    have hsI : ComputableInPolyTime
        (fun s : (((EFG × RawProfile) × ℕ) × ℕ) × ℕ => s.1.2) (encPair encR encUnary) encNat :=
      hI_r.comp hs1
    refine (computableInPolyTime_rawPureAFCEDevLe.comp
      (hGR.prod (hsp.prod (hsI.prod hsa')))).of_enc_eq fun _ => congrArg encBool rfl
  exact allWithInput
    (test := fun (r : ((EFG × RawProfile) × ℕ) × ℕ) (a' : ℕ) =>
      rawPureAFCEDevLe r.1.1.1 r.1.1.2 r.1.2 r.2 a')
    hrangeA hstepA

/-- `pureAFCEVerifier` is computable in polynomial time. -/
theorem computableInPolyTime_pureAFCEVerifier :
    ComputableInPolyTime pureAFCEVerifier (encPair encEFG encRawProfile) encBool := by
  let encIn := encPair encEFG encRawProfile
  have hG : ComputableInPolyTime (fun x : EFG × RawProfile => x.1) encIn encEFG := fst _ _
  have h1 := computableInPolyTime_validBool.comp hG
  have h2 := computableInPolyTime_isTwoPlayerNoChanceBool.comp hG
  have h3 := computableInPolyTime_rawProfileValid
  have hrangeP : ComputableInPolyTime (fun x : EFG × RawProfile => List.range x.1.numPlayers)
      encIn (encList encUnary) := range.comp (encEFG_numPlayers_polyTime hG)
  have hstepP : ComputableInPolyTime
      (fun q : (EFG × RawProfile) × ℕ =>
        (q.1.1.infoSetsDedup q.2).all fun I =>
          (List.range (q.1.1.arityFast q.2 I)).all fun a' =>
            rawPureAFCEDevLe q.1.1 q.1.2 q.2 I a')
      (encPair encIn encUnary) encBool := by
    let encQ := encPair encIn encUnary
    have hq1 : ComputableInPolyTime (fun q : (EFG × RawProfile) × ℕ => q.1) encQ encIn :=
      fst encIn encUnary
    have hqp : ComputableInPolyTime (fun q : (EFG × RawProfile) × ℕ => q.2) encQ encUnary :=
      snd encIn encUnary
    have hIs : ComputableInPolyTime (fun q : (EFG × RawProfile) × ℕ => q.1.1.infoSetsDedup q.2)
        encQ (encList encNat) :=
      computableInPolyTime_infoSetsDedup.comp ((hG.comp hq1).prod (unary_to_binary.comp hqp))
    exact allWithInput
      (test := fun (q : (EFG × RawProfile) × ℕ) (I : ℕ) =>
        (List.range (q.1.1.arityFast q.2 I)).all fun a' =>
          rawPureAFCEDevLe q.1.1 q.1.2 q.2 I a')
      hIs computableInPolyTime_pureAFCEVerifier_allA
  have hallP := allWithInput
    (test := fun (x : EFG × RawProfile) (p : ℕ) =>
      (x.1.infoSetsDedup p).all fun I =>
        (List.range (x.1.arityFast p I)).all fun a' =>
          rawPureAFCEDevLe x.1 x.2 p I a')
    hrangeP hstepP
  refine (bool_and' (bool_and' (bool_and' h1 h2) h3) hallP).of_enc_eq fun x => congrArg encBool ?_
  unfold pureAFCEVerifier
  rfl

/-! ### NP Membership and NP-Completeness of Pure AFCE / AFCCE (Proposition 2) -/

/-- `PureAFCEAnyTwoPlayerNoChance` is in `NP`. -/
theorem PureAFCEAnyTwoPlayerNoChance_mem_NP :
    PureAFCEAnyTwoPlayerNoChance ∈ NP encEFG := by
  let p : Polynomial ℕ := 4 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + Polynomial.X
  refine mem_NP_of_check (p := p) decoder_rawProfile computableInPolyTime_pureAFCEVerifier
    pureAFCEVerifier_sound fun G hG => ?_
  obtain ⟨raw, hcheck, hlen⟩ := pureAFCEVerifier_complete G hG
  refine ⟨raw, hcheck, hlen.trans ?_⟩
  have heval : p.eval (encEFG G).length =
      4 * (encEFG G).length ^ 3 + 2 * (encEFG G).length ^ 2 + (encEFG G).length := by
    simp [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow]
  rw [heval]
  ring_nf
  omega

/-- `PureAFCCEAnyTwoPlayerNoChance` coincides with `PureAFCEAnyTwoPlayerNoChance`. -/
theorem PureAFCCEAnyTwoPlayerNoChance_eq :
    PureAFCCEAnyTwoPlayerNoChance = PureAFCEAnyTwoPlayerNoChance := by
  ext G
  constructor
  · rintro ⟨hG, h2p, σ, h⟩
    exact ⟨hG, h2p, σ, (G.isAFCE_purePlan_iff_isAFCCE_purePlan hG σ).mpr h⟩
  · rintro ⟨hG, h2p, σ, h⟩
    exact ⟨hG, h2p, σ, (G.isAFCE_purePlan_iff_isAFCCE_purePlan hG σ).mp h⟩

/-- `PureAFCCEAnyTwoPlayerNoChance` is in `NP`. -/
theorem PureAFCCEAnyTwoPlayerNoChance_mem_NP :
    PureAFCCEAnyTwoPlayerNoChance ∈ NP encEFG :=
  PureAFCCEAnyTwoPlayerNoChance_eq ▸ PureAFCEAnyTwoPlayerNoChance_mem_NP

/-- **Proposition 2 (pure AFCE part, `prop:AFCE`)**: Deciding whether a two-player extensive-form
game without chance nodes admits a pure AFCE is `NP`-complete. -/
theorem PureAFCEAnyTwoPlayerNoChance_npComplete :
    NPComplete encEFG PureAFCEAnyTwoPlayerNoChance :=
  ⟨PureAFCEAnyTwoPlayerNoChance_mem_NP, PureAFCEAnyTwoPlayerNoChance_npHard⟩

/-- **Proposition 2 (pure AFCCE part, `prop:AFCE`)**: Deciding whether a two-player extensive-form
game without chance nodes admits a pure AFCCE is `NP`-complete. -/
theorem PureAFCCEAnyTwoPlayerNoChance_npComplete :
    NPComplete encEFG PureAFCCEAnyTwoPlayerNoChance :=
  ⟨PureAFCCEAnyTwoPlayerNoChance_mem_NP, PureAFCCEAnyTwoPlayerNoChance_npHard⟩

/-- Action-index value of `rawToPureProfile`. -/
theorem rawToPureProfile_val {G : EFG} (hG : G.Valid) (raw : RawProfile)
    (hraw : rawProfileValid G raw = true) (p : Fin G.numPlayers) (I : G.InfoSet p) :
    (rawToPureProfile hG raw hraw p I).1 = rawAction G raw p.1 I.1 := rfl

end Papers.arxiv_2507_11509
