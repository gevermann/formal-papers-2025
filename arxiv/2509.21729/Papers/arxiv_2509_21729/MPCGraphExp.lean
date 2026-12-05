module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Mitrović, Theodore Pan, Mahdi
   Qaempanah, Mohammad Amin Raeisi, "New Parallel and Streaming Algorithms for Directed Densest
   Subgraph", arXiv:2509.21729, https://arxiv.org/abs/2509.21729. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2509_21729.MPCRadixSort
public import Papers.arxiv_2509_21729.MPCLocalPeel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded MPC Graph Exponentiation (`mpcGraphExp`)

Implements `k`-step bounded graph exponentiation built on `mpcRadixSort`,
`mpcSegBroadcast`, and 1 direct delivery round per doubling step (`O(k H)` rounds), strictly
`ValidOn` unconditionally via truncation at `M_cap` and recovering exact `(2^k - 1)`-hop
out-balls on bounded-ball dependency graphs (`mpcGraphExp_spec`).
-/

public section

namespace Papers.arxiv_2509_21729

section GraphExponentiation

/-- `WordCodec` for per-machine graph-exponentiation state `(carry, ballsForEachGuess)`. -/
def graphExpStateCodec : WordCodec (List ℕ × List (List BallEntry)) where
  encode x := encPair x.1 (encWordLists (x.2.map ballCodec.encode))
  decode raw :=
    let p := decPair raw
    (p.1, (decWordLists p.2).map ballCodec.decode)
  left_inv x := by
    cases x with
    | mk car bs =>
      simp only [decPair_encPair, decWordLists_encWordLists, List.map_map]
      congr 1
      induction bs with
      | nil => rfl
      | cons b rest ih => rw [List.map_cons, Function.comp_apply, ballCodec.left_inv, ih]

/-- Word-length upper bound for `graphExpStateCodec`. -/
theorem graphExpStateCodec_length_le (W_carry K_z M_cap t d_cap : ℕ)
    (carry : List ℕ) (bs : List (List BallEntry))
    (hc : carry.length ≤ W_carry) (hk : bs.length ≤ K_z)
    (hb : ∀ b ∈ bs, b.length ≤ M_cap ∧
      ∀ e ∈ b, e.frozenCounts.length ≤ t ∧ e.adj.length ≤ d_cap) :
    (graphExpStateCodec.encode (carry, bs)).length ≤
      W_carry + 1 + K_z * (M_cap * (t + 2 * d_cap + 3) + 1) := by
  dsimp only [graphExpStateCodec]
  rw [encPair_length, encWordLists_length]
  have hsum : ∀ l : List (List BallEntry),
      (∀ b ∈ l, b.length ≤ M_cap ∧
        ∀ e ∈ b, e.frozenCounts.length ≤ t ∧ e.adj.length ≤ d_cap) →
      ((l.map ballCodec.encode).map fun w ↦ w.length + 1).sum ≤
        l.length * (M_cap * (t + 2 * d_cap + 3) + 1) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons b rest ih =>
      intro hl
      rw [List.map_cons, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 := hl b (List.mem_cons_self ..)
      have h2 := ballCodec_length_le M_cap t d_cap b h1.1 h1.2
      have h3 := ih fun x hx ↦ hl x (List.mem_cons_of_mem b hx)
      omega
  have hsum_b := hsum bs hb
  have hmul : bs.length * (M_cap * (t + 2 * d_cap + 3) + 1) ≤
      K_z * (M_cap * (t + 2 * d_cap + 3) + 1) := Nat.mul_le_mul_right _ hk
  omega

/-- Extract unique frontier neighbor IDs `< n_tot` from a ball, capped at `M_cap`. -/
def ballFrontier (n_tot M_cap : ℕ) (b : List BallEntry) : List ℕ :=
  (((b.flatMap fun e ↦ e.adj.map Prod.fst).filter fun y ↦ decide (y < n_tot)).dedup).take M_cap

/-- One synchronous doubling step of bounded MPC graph exponentiation (`D_key * (2 H + 1) + 2 H + 1`
rounds): emits headers `(2*(g*n_tot+p), 0 :: ball)` and frontier requests
`(2*(g*n_tot+y)+1, [1, g, p])`, sorts via `mpcRadixSort`, attaches headers via `mpcSegBroadcast`,
and routes fulfilled balls directly back to requester `p` in `1` round. -/
def mpcGraphExpStep {N S : ℕ} (H B D_key n_tot K_z M_cap t d_cap : ℕ) :
    MPCProtocol N S (D_key * (H + H + 1) + (H + H) + 1) (Fin N → List ℕ) :=
  let W_ball := M_cap * (t + 2 * d_cap + 3)
  let R_cap := K_z * (M_cap + 1)
  let prepP : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun p raw ↦
      let st := graphExpStateCodec.decode raw
      let recs : List (ℕ × List ℕ) :=
        if p.val < n_tot then
          (List.finRange K_z).flatMap fun g ↦
            let b := ((st.2.getD g.val []).map (trimBallEntry t d_cap)).take M_cap
            let hdr : ℕ × List ℕ := (2 * (g.val * n_tot + p.val), 0 :: ballCodec.encode b)
            let reqs : List (ℕ × List ℕ) :=
              (ballFrontier n_tot M_cap b).map fun y ↦
                (2 * (g.val * n_tot + y) + 1, [1, g.val, p.val])
            hdr :: reqs
        else []
      carryRecsCodec.encode (raw, recs)
  let sortP := mpcRadixSort (N := N) (S := S) H B R_cap D_key
  let bcastP := mpcSegBroadcast (N := N) (S := S) H B (W_ball + 1)
  let cId : WordCodec (List ℕ) := ⟨id, id, fun _ ↦ rfl⟩
  let deliverP : MPCProtocol N S 1 (Fin N → List ℕ) :=
    typedRound cId cId
      (fun _ raw ↦
        let pair := decPair raw
        let items := decWordLists pair.2
        let msgs : List (Fin N × List ℕ) := items.filterMap fun item ↦
          match item with
          | _ :: 1 :: rest =>
            let p2 := decPair rest
            match p2.1, p2.2 with
            | [1, g, req], 0 :: ballWords =>
              if hreq : req < N then some (⟨req, hreq⟩, g :: ballWords) else none
            | _, _ => none
          | _ => none
        (pair.1, msgs))
      (fun p keptRaw inbox ↦
        let st := graphExpStateCodec.decode keptRaw
        if p.val < n_tot then
          let newBalls := (List.finRange K_z).map fun g ↦
            let base := ((st.2.getD g.val []).map (trimBallEntry t d_cap)).take M_cap
            let extras := inbox.filterMap fun m ↦
              match m.2 with
              | g' :: ballWords => if g' = g.val then some (ballCodec.decode ballWords) else none
              | _ => none
            mergeBalls M_cap t d_cap base extras
          graphExpStateCodec.encode (st.1, newBalls)
        else keptRaw)
  (((prepP.seq sortP).seq bcastP).seq deliverP).castRounds (by omega)

/-- `k`-step bounded MPC graph exponentiation (`k * (D_key * (2 H + 1) + 2 H + 1)` rounds). -/
def mpcGraphExp {N S : ℕ} (H B D_key n_tot K_z M_cap t d_cap k : ℕ) :
    MPCProtocol N S (k * (D_key * (H + H + 1) + (H + H) + 1)) (Fin N → List ℕ) :=
  MPCProtocol.iter k fun _ ↦ mpcGraphExpStep (N := N) (S := S) H B D_key n_tot K_z M_cap t d_cap

/-- A single doubling step `mpcGraphExpStep` is strictly `ValidOn` unconditionally (via trimming
and capping), preserves `carry`, preserves ball size/entry bounds on all guesses, and doubles the
exact recovered reachability radius from `r` to `2 * r + 1` on any guess `g₀` whose `(2*r+1)`-hop
balls have size `≤ M_cap`. -/
theorem mpcGraphExpStep_spec {N S H B D_key n_tot K_z M_cap t d_cap W_carry : ℕ}
    (hH : 1 ≤ H) (hB : 2 ≤ B) (hN : N ≤ B ^ H) (hn_tot : n_tot ≤ N)
    (hKz : 1 ≤ K_z) (hM : 1 ≤ M_cap)
    (hkey_bound : 2 * K_z * n_tot ≤ B ^ D_key)
    (carry : Fin N → List ℕ) (balls : Fin N → List (List BallEntry))
    (hcarry : ∀ p, (carry p).length ≤ W_carry)
    (hballs_len : ∀ p, (balls p).length ≤ K_z)
    (hballs_ok : ∀ p, ∀ b ∈ balls p, b.length ≤ M_cap ∧
      ∀ e ∈ b, e.frozenCounts.length ≤ t ∧ e.adj.length ≤ d_cap)
    (hS1 :
      let W_ball := M_cap * (t + 2 * d_cap + 3)
      let W_st := W_carry + 1 + K_z * (W_ball + 1)
      let R_cap := K_z * (M_cap + 1)
      let W_pay := max 3 (W_ball + 1)
      W_st + 2 + R_cap * (W_pay + W_ball + 6) + (3 + H * B) * (max (B + 1) (W_ball + 4)) ≤ S)
    (hS2 :
      let W_ball := M_cap * (t + 2 * d_cap + 3)
      B * (2 * max B (W_ball + 3) + 2) ≤ S)
    (hS3 :
      let W_ball := M_cap * (t + 2 * d_cap + 3)
      let R_cap := K_z * (M_cap + 1)
      R_cap * (max 3 (W_ball + 1) + 3) ≤ S) :
    let input := fun p ↦ graphExpStateCodec.encode (carry p, balls p)
    let P := mpcGraphExpStep (N := N) (S := S) H B D_key n_tot K_z M_cap t d_cap
    P.ValidOn input ∧
    ∃ nextBalls : Fin N → List (List BallEntry),
      (∀ p, P.finalState input p = graphExpStateCodec.encode (carry p, nextBalls p)) ∧
      (∀ p, (nextBalls p).length ≤ K_z) ∧
      (∀ p, ∀ b ∈ nextBalls p, b.length ≤ M_cap ∧
        ∀ e ∈ b, e.frozenCounts.length ≤ t ∧ e.adj.length ≤ d_cap) ∧
      ∀ (g₀ : Fin K_z) (trueEntry : Fin n_tot → BallEntry) (r : ℕ),
        (∀ x, (trueEntry x).vid = x.val ∧ (trueEntry x).frozenCounts.length ≤ t ∧
          (trueEntry x).adj.length ≤ d_cap ∧ ∀ y ∈ (trueEntry x).adj, y.1 < n_tot) →
        (∀ x : Fin n_tot,
          ∀ e, e ∈ (balls ⟨x.val, lt_of_lt_of_le x.isLt hn_tot⟩).getD g₀.val [] ↔
            ∃ y : Fin n_tot, DepReach trueEntry r x y ∧ e = trueEntry y) →
        (∀ x : Fin n_tot,
          (@Finset.filter (Fin n_tot) (DepReach trueEntry (2 * r + 1) x) (Classical.decPred _)
            Finset.univ).card ≤ M_cap) →
        ∀ x : Fin n_tot,
          ∀ e, e ∈ (nextBalls ⟨x.val, lt_of_lt_of_le x.isLt hn_tot⟩).getD g₀.val [] ↔
            ∃ y : Fin n_tot, DepReach trueEntry (2 * r + 1) x y ∧ e = trueEntry y := by
  intro input P
  set W_ball := M_cap * (t + 2 * d_cap + 3)
  set W_st := W_carry + 1 + K_z * (W_ball + 1)
  set R_cap := K_z * (M_cap + 1)
  set W_pay := max 3 (W_ball + 1)
  change W_st + 2 + R_cap * (W_pay + W_ball + 6) +
    (3 + H * B) * max (B + 1) (W_ball + 4) ≤ S at hS1
  change B * (2 * max B (W_ball + 3) + 2) ≤ S at hS2
  change R_cap * (W_pay + 3) ≤ S at hS3
  have hR_pos : 1 ≤ R_cap := Nat.mul_pos hKz (by omega)
  have hin_le : ∀ p, (input p).length ≤ W_st := fun p ↦
    graphExpStateCodec_length_le W_carry K_z M_cap t d_cap (carry p) (balls p)
      (hcarry p) (hballs_len p) (hballs_ok p)
  set initRecs : Fin N → List (ℕ × List ℕ) := fun p ↦
    if p.val < n_tot then
      (List.finRange K_z).flatMap fun g ↦
        let b := ((balls p).getD g.val [] |>.map (trimBallEntry t d_cap)).take M_cap
        (2 * (g.val * n_tot + p.val), 0 :: ballCodec.encode b) ::
          (ballFrontier n_tot M_cap b).map fun y ↦
            (2 * (g.val * n_tot + y) + 1, [1, g.val, p.val])
    else []
  have htrim_b : ∀ (b : List BallEntry),
      let b' := (b.map (trimBallEntry t d_cap)).take M_cap
      b'.length ≤ M_cap ∧
        ∀ e ∈ b', e.frozenCounts.length ≤ t ∧ e.adj.length ≤ d_cap := by
    intro b
    refine ⟨List.length_take_le M_cap _, fun e he ↦ ?_⟩
    obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take he)
    exact trimBallEntry_length_le t d_cap e₀
  have hinitRecs_len : ∀ p, (initRecs p).length ≤ R_cap := by
    intro p
    dsimp only [initRecs]
    split_ifs
    · have h1 : ∀ g : Fin K_z,
          (((balls p).getD g.val [] |>.map (trimBallEntry t d_cap)).take M_cap |>
            fun b ↦ ((2 * (g.val * n_tot + p.val), 0 :: ballCodec.encode b) ::
              (ballFrontier n_tot M_cap b).map fun y ↦
                (2 * (g.val * n_tot + y) + 1, [1, g.val, p.val])).length) ≤ M_cap + 1 := by
        intro g
        simp only [List.length_cons, List.length_map, ballFrontier]
        have := List.length_take_le M_cap
          (((List.take M_cap (((balls p).getD g.val []).map (trimBallEntry t d_cap))).flatMap
            fun e ↦ e.adj.map Prod.fst).filter (fun y ↦ decide (y < n_tot))).dedup
        omega
      have hfm : ∀ (l : List (Fin K_z)) (f : Fin K_z → List (ℕ × List ℕ)),
          (∀ x ∈ l, (f x).length ≤ M_cap + 1) →
          (l.flatMap f).length ≤ l.length * (M_cap + 1) := by
        intro l f
        induction l with
        | nil => intro _; simp
        | cons x xs ih =>
          intro hf
          rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
          have := hf x (List.mem_cons_self ..)
          have := ih fun y hy ↦ hf y (List.mem_cons_of_mem x hy)
          omega
      simpa [R_cap] using hfm (List.finRange K_z) _ fun g _ ↦ h1 g
    · simp
  have hinitRecs_pay : ∀ p, ∀ r ∈ initRecs p, r.2.length ≤ W_pay := by
    intro p r hr
    dsimp only [initRecs] at hr
    split_ifs at hr with hp
    · rw [List.mem_flatMap] at hr
      obtain ⟨g, _, hrg⟩ := hr
      rcases List.mem_cons.mp hrg with rfl | hreq
      · simp only [List.length_cons]
        have ht := htrim_b ((balls p).getD g.val [])
        have hb := ballCodec_length_le M_cap t d_cap _ ht.1 ht.2
        omega
      · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hreq
        simp only [List.length_cons, List.length_nil]
        omega
    · simp at hr
  have hinitRecs_keys : ∀ p, ∀ r ∈ initRecs p, r.1 < B ^ D_key := by
    intro p r hr
    dsimp only [initRecs] at hr
    split_ifs at hr with hp
    · rw [List.mem_flatMap] at hr
      obtain ⟨g, _, hrg⟩ := hr
      rcases List.mem_cons.mp hrg with rfl | hreq
      · have h1 : g.val * n_tot + p.val < K_z * n_tot := by
          have hmul : (g.val + 1) * n_tot ≤ K_z * n_tot := Nat.mul_le_mul_right _ g.isLt
          have : (g.val + 1) * n_tot = g.val * n_tot + n_tot := by ring
          omega
        have h2 : 2 * (K_z * n_tot) = 2 * K_z * n_tot := by ring
        omega
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hreq
        have hyn : y < n_tot := by
          dsimp only [ballFrontier] at hy
          have h1 := List.mem_dedup.mp (List.mem_of_mem_take hy)
          exact of_decide_eq_true (List.mem_filter.mp h1).2
        have h1 : g.val * n_tot + y < K_z * n_tot := by
          have hmul : (g.val + 1) * n_tot ≤ K_z * n_tot := Nat.mul_le_mul_right _ g.isLt
          have : (g.val + 1) * n_tot = g.val * n_tot + n_tot := by ring
          omega
        have h2 : 2 * (K_z * n_tot) = 2 * K_z * n_tot := by ring
        omega
    · simp at hr
  -- Stage 1: `prepP`
  let prepP : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun p raw ↦
      let st := graphExpStateCodec.decode raw
      let recs : List (ℕ × List ℕ) :=
        if p.val < n_tot then
          (List.finRange K_z).flatMap fun g ↦
            let b := ((st.2.getD g.val []).map (trimBallEntry t d_cap)).take M_cap
            (2 * (g.val * n_tot + p.val), 0 :: ballCodec.encode b) ::
              (ballFrontier n_tot M_cap b).map fun y ↦
                (2 * (g.val * n_tot + y) + 1, [1, g.val, p.val])
        else []
      carryRecsCodec.encode (raw, recs)
  have hprep_st :
      prepP.finalState input = fun p ↦ carryRecsCodec.encode (input p, initRecs p) := by
    funext p
    simp [prepP, MPCProtocol.localStep_finalState, input, graphExpStateCodec.left_inv, initRecs]
  have hprep_valid : prepP.ValidOn input := by
    apply MPCProtocol.localStep_validOn _ _ (fun p ↦ (hin_le p).trans (by omega))
    intro p
    have hst := congrFun hprep_st p
    rw [MPCProtocol.localStep_finalState] at hst
    dsimp only at hst
    rw [hst]
    have h1 := carryRecsCodec_length_le (input p) (initRecs p) W_st R_cap W_pay (hin_le p)
      (hinitRecs_len p) (hinitRecs_pay p)
    have h2 : R_cap * (W_pay + 2) ≤ R_cap * (W_pay + W_ball + 6) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  -- Stage 2: `sortP`
  let sortP := mpcRadixSort (N := N) (S := S) H B R_cap D_key
  have hsort_S1 : W_st + 2 + R_cap * (W_pay + 2) + (3 + H * B) * (B + 1) ≤ S := by
    have h1 : R_cap * (W_pay + 2) ≤ R_cap * (W_pay + W_ball + 6) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : (3 + H * B) * (B + 1) ≤ (3 + H * B) * max (B + 1) (W_ball + 4) :=
      Nat.mul_le_mul_left _ (le_max_left _ _)
    omega
  have hsort_S2 : B * (2 * B + 2) ≤ S := by
    have : 2 * B + 2 ≤ 2 * max B (W_ball + 3) + 2 := by omega
    exact (Nat.mul_le_mul_left B this).trans hS2
  have hsort_spec := mpcRadixSort_spec (N := N) (S := S) hH hB hN hR_pos input initRecs
    hin_le hinitRecs_len hinitRecs_pay hinitRecs_keys hsort_S1 hsort_S2 hS3
  obtain ⟨hsort_valid, sortedRecs, hsort_fin, hsort_len, hsort_pay, hsort_perm, hsort_pw⟩ :=
    hsort_spec
  -- Stage 3: `bcastP`
  let bcastP := mpcSegBroadcast (N := N) (S := S) H B (W_ball + 1)
  have hbcast_S1 : W_st + 2 + R_cap * (W_pay + (W_ball + 1) + 5) +
      (3 + H * B) * ((W_ball + 1) + 3) ≤ S := by
    have h1 : (3 + H * B) * (W_ball + 4) ≤ (3 + H * B) * max (B + 1) (W_ball + 4) :=
      Nat.mul_le_mul_left _ (le_max_right _ _)
    have h2 : W_pay + (W_ball + 1) + 5 = W_pay + W_ball + 6 := by omega
    have h3 : W_ball + 1 + 3 = W_ball + 4 := by omega
    rw [h2, h3]
    omega
  have hbcast_S2 : B * (2 * ((W_ball + 1) + 2) + 2) ≤ S := by
    have : 2 * (W_ball + 3) + 2 ≤ 2 * max B (W_ball + 3) + 2 := by omega
    exact (Nat.mul_le_mul_left B this).trans hS2
  have hbcast_spec := mpcSegBroadcast_spec (N := N) (S := S) (W := W_ball + 1) hH hB hN
    input sortedRecs hin_le hsort_len hsort_pay hbcast_S1 hbcast_S2
  set mon := lastKeyValMonoid (W_ball + 1)
  set excl : Fin N → Option (ℕ × BoundedWords (W_ball + 1)) := fun p ↦
    blockFold mon (fun q ↦ localLastHeader (W_ball + 1) (sortedRecs q)) 0 p.val
  set bcastState : Fin N → List ℕ := fun p ↦
    encPair (input p) (encWordLists ((scanKeyBroadcast (W_ball + 1) (excl p) (sortedRecs p)).map
      fun item ↦ match item.2.2 with
        | none => item.1 :: 0 :: encPair item.2.1 []
        | some bw => item.1 :: 1 :: encPair item.2.1 bw.words))
  have hbcast_fin : bcastP.finalState (fun p ↦ carryRecsCodec.encode (input p, sortedRecs p)) =
      bcastState := by
    funext p
    rw [show bcastP = mpcSegBroadcast H B (W_ball + 1) from rfl, hbcast_spec.2 p]
    dsimp only [bcastState, excl, mon]
    congr 2
    apply List.map_congr_left
    intro item _
    cases item.2.2 <;> rfl
  -- Stage 4: `deliverP`
  let cId : WordCodec (List ℕ) := ⟨id, id, fun _ ↦ rfl⟩
  let sendFn : Fin N → List ℕ → List ℕ × List (Fin N × List ℕ) := fun _ raw ↦
    let pair := decPair raw
    let items := decWordLists pair.2
    let msgs : List (Fin N × List ℕ) := items.filterMap fun item ↦
      match item with
      | _ :: 1 :: rest =>
        let p2 := decPair rest
        match p2.1, p2.2 with
        | [1, g, req], 0 :: ballWords =>
          if hreq : req < N then some (⟨req, hreq⟩, g :: ballWords) else none
        | _, _ => none
      | _ => none
    (pair.1, msgs)
  let recvFn : Fin N → List ℕ → List (Fin N × List ℕ) → List ℕ :=
    fun p keptRaw inbox ↦
    let st := graphExpStateCodec.decode keptRaw
    if p.val < n_tot then
      let newBalls := (List.finRange K_z).map fun g ↦
        let base := ((st.2.getD g.val []).map (trimBallEntry t d_cap)).take M_cap
        let extras := inbox.filterMap fun m ↦
          match m.2 with
          | g' :: ballWords => if g' = g.val then some (ballCodec.decode ballWords) else none
          | _ => none
        mergeBalls M_cap t d_cap base extras
      graphExpStateCodec.encode (st.1, newBalls)
    else keptRaw
  let deliverP : MPCProtocol N S 1 (Fin N → List ℕ) := typedRound cId cId sendFn recvFn
  -- Decode `sendFn` on `bcastState p`
  have hsend_decode : ∀ p, sendFn p (bcastState p) =
      (input p, (scanKeyBroadcast (W_ball + 1) (excl p) (sortedRecs p)).filterMap fun item ↦
        match item.2.2 with
        | some bw =>
          match item.2.1, bw.words with
          | [1, g, req], 0 :: ballWords =>
            if hreq : req < N then some (⟨req, hreq⟩, g :: ballWords) else none
          | _, _ => none
        | none => none) := by
    intro p
    simp only [sendFn, bcastState, decPair_encPair, decWordLists_encWordLists, List.filterMap_map]
    congr 1
    apply List.filterMap_congr
    intro item _
    rcases item with ⟨k, pay, mbw⟩
    cases mbw with
    | none => simp
    | some bw => simp [decPair_encPair]
  -- Count messages sent by machine `p` and received by machine `q`
  have hsend_len : ∀ p,
      ((sendFn p (bcastState p)).2.map fun m ↦ m.2.length + 1).sum ≤ R_cap * (W_ball + 2) := by
    intro p
    rw [hsend_decode p]
    let fItem (item : ℕ × List ℕ × Option (BoundedWords (W_ball + 1))) :
        Option (Fin N × List ℕ) :=
      match item.2.2 with
      | some bw =>
        match item.2.1, bw.words with
        | [1, g, req], 0 :: ballWords =>
          if hreq : req < N then some ((⟨req, hreq⟩ : Fin N), g :: ballWords) else none
        | _, _ => none
      | none => none
    have hf_bd : ∀ item m, fItem item = some m → m.2.length + 1 ≤ W_ball + 2 := by
      rintro ⟨k, pay, mbw⟩ m hm
      dsimp only [fItem] at hm
      cases mbw with
      | none => simp at hm
      | some bw =>
        have hbw := bw.length_le
        cases pay with
        | nil => simp at hm
        | cons a as =>
          cases a with
          | zero => simp at hm
          | succ a' =>
            cases a' with
            | succ _ => simp at hm
            | zero =>
              cases as with
              | nil => simp at hm
              | cons g gs =>
                cases gs with
                | nil => simp at hm
                | cons req rs =>
                  cases rs with
                  | cons _ _ => simp at hm
                  | nil =>
                    cases hbw_eq : bw.words with
                    | nil => simp [hbw_eq] at hm
                    | cons tag bwRest =>
                      cases tag with
                      | succ _ => simp [hbw_eq] at hm
                      | zero =>
                        rw [hbw_eq, List.length_cons] at hbw
                        simp only [hbw_eq] at hm
                        by_cases hreq : req < N
                        · rw [dite_eq_left hreq, Option.some.injEq] at hm
                          rw [← hm]; simp only [List.length_cons]; omega
                        · rw [dite_eq_right hreq] at hm; simp at hm
    have hgen : ∀ (l : List (ℕ × List ℕ × Option (BoundedWords (W_ball + 1)))),
        ((l.filterMap fItem).map fun m ↦ m.2.length + 1).sum ≤ l.length * (W_ball + 2) := by
      intro l
      induction l with
      | nil => simp
      | cons item rest ih =>
        rw [List.filterMap_cons, List.length_cons, Nat.succ_mul]
        cases hfi : fItem item with
        | none => dsimp only; omega
        | some m =>
          have hmb := hf_bd item m hfi
          simp only [List.map_cons, List.sum_cons]
          omega
    exact (hgen _).trans
      (by rw [scanKeyBroadcast_length]; exact Nat.mul_le_mul_right _ (hsort_len p))
  -- Every message sent to `q` came from a record `(_, [1, g, q.val])` in `sortedRecs`, which is a
  -- permutation of `initRecs`, where only machine `q` emitted `≤ K_z * M_cap ≤ R_cap` records!
  let inQ (q : Fin N) : List (Fin N × List ℕ) :=
    (List.finRange N).flatMap fun p ↦
      (sendFn p (bcastState p)).2.filterMap fun msg ↦ if msg.1 = q then some (p, msg.2) else none
  have hrecv_len : ∀ q,
      (inQ q).length ≤ R_cap ∧ ∀ m ∈ inQ q, m.2.length + 1 ≤ W_ball + 2 := by
    intro q
    have hmsg_bd : ∀ m ∈ inQ q, m.2.length + 1 ≤ W_ball + 2 := by
      intro m hm
      dsimp only [inQ] at hm
      rw [List.mem_flatMap] at hm
      obtain ⟨p, _, hp⟩ := hm
      rw [hsend_decode p, List.mem_filterMap] at hp
      obtain ⟨msg, hmsg, hif⟩ := hp
      by_cases hmq : msg.1 = q
      · rw [ite_eq_left hmq, Option.some.injEq] at hif
        rw [← hif]
        rw [List.mem_filterMap] at hmsg
        obtain ⟨⟨k, pay, mbw⟩, _, hitem⟩ := hmsg
        cases mbw with
        | none => simp at hitem
        | some bw =>
          have hbw := bw.length_le
          dsimp only at hitem
          cases pay with
          | nil => simp at hitem
          | cons a as =>
            cases a with
            | zero => simp at hitem
            | succ a' =>
              cases a' with
              | succ _ => simp at hitem
              | zero =>
                cases as with
                | nil => simp at hitem
                | cons g gs =>
                  cases gs with
                  | nil => simp at hitem
                  | cons req rs =>
                    cases rs with
                    | cons _ _ => simp at hitem
                    | nil =>
                      cases hbw_eq : bw.words with
                      | nil => simp [hbw_eq] at hitem
                      | cons tag bwRest =>
                        cases tag with
                        | succ _ => simp [hbw_eq] at hitem
                        | zero =>
                          rw [hbw_eq, List.length_cons] at hbw
                          simp only [hbw_eq] at hitem
                          by_cases hreq : req < N
                          · rw [dite_eq_left hreq, Option.some.injEq] at hitem
                            rw [← hitem]; simp only [List.length_cons]; omega
                          · rw [dite_eq_right hreq] at hitem; simp at hitem
      · rw [ite_eq_right hmq] at hif; simp at hif
    refine ⟨?_, hmsg_bd⟩
    -- Count messages sent to `q` by bounding each `p`'s contribution by records for `q.val`
    let isReqForQ (r : ℕ × List ℕ) : Bool :=
      match r.2 with
      | [1, _, req] => decide (req = q.val)
      | _ => false
    have hper_p : ∀ p,
        ((sendFn p (bcastState p)).2.filterMap fun msg ↦
          if msg.1 = q then some (p, msg.2) else none).length ≤
        ((sortedRecs p).filter isReqForQ).length := by
      intro p
      rw [hsend_decode p]
      rw [List.filterMap_filterMap]
      let fQ (item : ℕ × List ℕ × Option (BoundedWords (W_ball + 1))) :
          Option (Fin N × List ℕ) :=
        Option.bind
          (match item.2.2 with
          | some bw =>
            match item.2.1, bw.words with
            | [1, g, req], 0 :: ballWords =>
              if hreq : req < N then some ((⟨req, hreq⟩ : Fin N), g :: ballWords) else none
            | _, _ => none
          | none => none)
          fun msg ↦ if msg.1 = q then some (p, msg.2) else none
      have hfm_le : ∀ (xs : List (ℕ × List ℕ × Option (BoundedWords (W_ball + 1))))
          (ys : List (ℕ × List ℕ)),
          xs.length = ys.length →
          (∀ i (hi : i < xs.length) (hi' : i < ys.length), (xs[i]'hi).2.1 = (ys[i]'hi').2) →
          (xs.filterMap fQ).length ≤ (ys.filter isReqForQ).length := by
        intro xs
        induction xs with
        | nil => intro ys hlen _; simp
        | cons x xs ih =>
          intro ys hlen hpay_eq
          cases ys with
          | nil => simp at hlen
          | cons y ys =>
            have h0 : x.2.1 = y.2 := hpay_eq 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
            have hrest := ih ys (by simpa using hlen) fun i hi hi' ↦
              hpay_eq (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hi')
            rw [List.filterMap_cons, List.filter_cons]
            cases hfx : fQ x with
            | none => split_ifs <;> simp <;> omega
            | some m =>
              have hyq : isReqForQ y = true := by
                rcases x with ⟨k, pay, mbw⟩
                dsimp only [fQ] at hfx
                cases mbw with
                | none => simp at hfx
                | some bw =>
                  cases pay with
                  | nil => simp at hfx
                  | cons a as =>
                    cases a with
                    | zero => simp at hfx
                    | succ a' =>
                      cases a' with
                      | succ _ => simp at hfx
                      | zero =>
                        cases as with
                        | nil => simp at hfx
                        | cons g gs =>
                          cases gs with
                          | nil => simp at hfx
                          | cons req rs =>
                            cases rs with
                            | cons _ _ => simp at hfx
                            | nil =>
                              cases hbw_eq : bw.words with
                              | nil => simp [hbw_eq] at hfx
                              | cons tag rest =>
                                cases tag with
                                | succ _ => simp [hbw_eq] at hfx
                                | zero =>
                                  simp only [hbw_eq] at hfx
                                  by_cases hreq : req < N
                                  · rw [dite_eq_left hreq, Option.bind_some] at hfx
                                    by_cases hmq : (⟨req, hreq⟩ : Fin N) = q
                                    · have hreq_q : req = q.val := congrArg Fin.val hmq
                                      dsimp only [isReqForQ]
                                      rw [← h0]; simp [hreq_q]
                                    · rw [ite_eq_right hmq] at hfx; simp at hfx
                                  · rw [dite_eq_right hreq] at hfx; simp at hfx
              rw [ite_eq_left hyq, List.length_cons, List.length_cons]
              omega
      exact hfm_le _ (sortedRecs p) (scanKeyBroadcast_length _ _ _)
        (scanKeyBroadcast_getElem_pay (W_ball + 1) (excl p) (sortedRecs p))
    have hsum_inQ :
        (inQ q).length ≤ (((List.finRange N).flatMap sortedRecs).filter isReqForQ).length := by
      dsimp only [inQ]
      rw [List.filter_flatMap, List.length_flatMap, List.length_flatMap]
      exact List.sum_le_sum fun p _ ↦ hper_p p
    have hperm_len : (((List.finRange N).flatMap sortedRecs).filter isReqForQ).length =
        (((List.finRange N).flatMap initRecs).filter isReqForQ).length :=
      (hsort_perm.filter isReqForQ).length_eq
    have hinit_q : (((List.finRange N).flatMap initRecs).filter isReqForQ).length ≤ R_cap := by
      rw [List.filter_flatMap, List.length_flatMap]
      have hzero : ∀ p : Fin N, p ≠ q → ((initRecs p).filter isReqForQ).length = 0 := by
        intro p hpq
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro r hr
        dsimp only [initRecs] at hr
        split_ifs at hr with hpn
        · rw [List.mem_flatMap] at hr
          obtain ⟨g, _, hrg⟩ := hr
          rcases List.mem_cons.mp hrg with rfl | hreq
          · simp [isReqForQ]
          · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hreq
            simp only [isReqForQ, decide_eq_true_eq]
            exact fun h ↦ hpq (Fin.ext h)
        · simp at hr
      have hsum_single : ∀ (l : List (Fin N)) (f : Fin N → ℕ),
          l.Nodup → (∀ p ∈ l, p ≠ q → f p = 0) → (l.map f).sum ≤ f q := by
        intro l f
        induction l with
        | nil => intro _ _; simp
        | cons x xs ih =>
          intro hnd hz
          rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.sum_cons]
          by_cases hxq : x = q
          · subst hxq
            have hrest : (xs.map f).sum = 0 := by
              rw [List.sum_eq_zero_iff]
              intro v hv
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
              exact hz y (List.mem_cons_of_mem x hy) (fun h ↦ hnd.1 (h ▸ hy))
            omega
          · rw [hz x (List.mem_cons_self ..) hxq, zero_add]
            exact ih hnd.2 fun y hy ↦ hz y (List.mem_cons_of_mem x hy)
      calc ((List.finRange N).map fun p ↦ ((initRecs p).filter isReqForQ).length).sum
          ≤ ((initRecs q).filter isReqForQ).length :=
            hsum_single (List.finRange N) _ (List.nodup_finRange N) fun p _ ↦ hzero p
        _ ≤ (initRecs q).length := List.length_filter_le _ _
        _ ≤ R_cap := hinitRecs_len q
    omega
  -- Define `nextBalls` and check `deliverP` validity
  set nextBalls : Fin N → List (List BallEntry) := fun p ↦
    if p.val < n_tot then
      (List.finRange K_z).map fun g ↦
        let base := ((balls p).getD g.val [] |>.map (trimBallEntry t d_cap)).take M_cap
        let extras := (inQ p).filterMap fun m ↦
          match m.2 with
          | g' :: ballWords => if g' = g.val then some (ballCodec.decode ballWords) else none
          | _ => none
        mergeBalls M_cap t d_cap base extras
    else balls p
  have hnext_len : ∀ p, (nextBalls p).length ≤ K_z := fun p ↦ by
    dsimp only [nextBalls]; split_ifs
    · simp
    · exact hballs_len p
  have hnext_ok : ∀ p, ∀ b ∈ nextBalls p, b.length ≤ M_cap ∧
      ∀ e ∈ b, e.frozenCounts.length ≤ t ∧ e.adj.length ≤ d_cap := fun p b hb ↦ by
    dsimp only [nextBalls] at hb
    split_ifs at hb
    · obtain ⟨g, _, rfl⟩ := List.mem_map.mp hb
      rw [mergeBalls_eq]
      exact htrim_b _
    · exact hballs_ok p b hb
  have hdel_fin : ∀ q, deliverP.finalState bcastState q =
      graphExpStateCodec.encode (carry q, nextBalls q) := by
    intro q
    have h1 := typedRound_finalState (S := S) cId cId sendFn recvFn bcastState q
    have hkept : (sendFn q (bcastState q)).1 = input q := by rw [hsend_decode q]
    dsimp only [deliverP]
    change (typedRound cId cId sendFn recvFn).finalState (fun p ↦ cId.encode (bcastState p)) q = _
    rw [h1, hkept]
    dsimp only [cId, id_eq, recvFn, nextBalls]
    rw [show graphExpStateCodec.decode (input q) = (carry q, balls q) from
      graphExpStateCodec.left_inv _]
    split_ifs <;> rfl
  have hdel_valid : deliverP.ValidOn bcastState := by
    change (typedRound cId cId sendFn recvFn).ValidOn (fun p ↦ cId.encode (bcastState p))
    apply typedRound_validOn cId cId sendFn recvFn bcastState
    · intro p
      dsimp only [cId, id_eq]
      rw [← hbcast_fin]
      exact hbcast_spec.1.finalState_le p
    · intro p
      dsimp only [cId, id_eq]
      have h1 := hsend_len p
      have h2 : R_cap * (W_ball + 2) ≤ R_cap * (W_pay + 3) := Nat.mul_le_mul_left _ (by omega)
      omega
    · intro q
      dsimp only [cId, id_eq]
      obtain ⟨hlen, hbd⟩ := hrecv_len q
      have hsum : ((inQ q).map fun m ↦ m.2.length + 1).sum ≤ (inQ q).length * (W_ball + 2) := by
        have hgen : ∀ (l : List (Fin N × List ℕ)),
            (∀ m ∈ l, m.2.length + 1 ≤ W_ball + 2) →
            (l.map fun m ↦ m.2.length + 1).sum ≤ l.length * (W_ball + 2) := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons m ms ih =>
            intro hm
            rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            have := hm m (List.mem_cons_self ..)
            have := ih fun x hx ↦ hm x (List.mem_cons_of_mem m hx)
            omega
        exact hgen (inQ q) hbd
      have hmul : (inQ q).length * (W_ball + 2) ≤ R_cap * (W_pay + 3) :=
        Nat.mul_le_mul hlen (by omega)
      have hgoal : (List.map (fun m : Fin N × List ℕ ↦ m.2.length + 1)
          (List.flatMap (fun p ↦ List.filterMap
            (fun msg ↦ if msg.1 = q then some (p, msg.2) else none)
            (sendFn p (bcastState p)).2) (List.finRange N))).sum =
          ((inQ q).map fun m ↦ m.2.length + 1).sum := rfl
      omega
    · intro q
      have h1 := hdel_fin q
      have h2 := typedRound_finalState (S := S) cId cId sendFn recvFn bcastState q
      change (typedRound cId cId sendFn recvFn).finalState
          (fun p ↦ cId.encode (bcastState p)) q = _ at h1
      rw [h2] at h1
      dsimp only [cId, id_eq] at h1 ⊢
      rw [h1]
      have hlen_next := graphExpStateCodec_length_le W_carry K_z M_cap t d_cap (carry q)
        (nextBalls q) (hcarry q) (hnext_len q) (hnext_ok q)
      change (graphExpStateCodec.encode (carry q, nextBalls q)).length ≤ W_st at hlen_next
      omega
  have hP_eq : P = (((prepP.seq sortP).seq bcastP).seq deliverP).castRounds (by omega) := rfl
  refine ⟨?_, nextBalls, ?_, hnext_len, hnext_ok, ?_⟩
  · rw [hP_eq]
    apply MPCProtocol.castRounds_validOn
    apply MPCProtocol.seq_validOn
    · apply MPCProtocol.seq_validOn
      · apply MPCProtocol.seq_validOn hprep_valid
        rw [hprep_st]; exact hsort_valid
      · rw [MPCProtocol.seq_finalState, hprep_st,
          show sortP.finalState _ = _ from funext hsort_fin]
        exact hbcast_spec.1
    · rw [MPCProtocol.seq_finalState, MPCProtocol.seq_finalState, hprep_st,
        show sortP.finalState _ = _ from funext hsort_fin, hbcast_fin]
      exact hdel_valid
  · intro q
    rw [hP_eq, MPCProtocol.castRounds_finalState, MPCProtocol.seq_finalState,
      MPCProtocol.seq_finalState, MPCProtocol.seq_finalState, hprep_st,
      show sortP.finalState _ = _ from funext hsort_fin, hbcast_fin]
    exact hdel_fin q
  -- Exact ball doubling correctness for guess `g₀`!
  · intro g₀ trueEntry r hte hball_r hcap_2r x e
    set px : Fin N := ⟨x.val, lt_of_lt_of_le x.isLt hn_tot⟩
    have htrim_id : ∀ y : Fin n_tot,
        trimBallEntry t d_cap (trueEntry y) = trueEntry y := fun y ↦
      trimBallEntry_eq_self (hte y).2.1 (hte y).2.2.1
    -- Show `base` on any vertex `z` equals `(balls pz).getD g₀.val []`
    have hbase_eq : ∀ z : Fin n_tot,
        let pz : Fin N := ⟨z.val, lt_of_lt_of_le z.isLt hn_tot⟩
        (((balls pz).getD g₀.val []).map (trimBallEntry t d_cap)).take M_cap =
          (balls pz).getD g₀.val [] := by
      intro z pz
      have hmap : ((balls pz).getD g₀.val []).map (trimBallEntry t d_cap) =
          (balls pz).getD g₀.val [] := by
        conv_rhs => rw [← List.map_id (l := (balls pz).getD g₀.val [])]
        apply List.map_congr_left
        intro e' he'
        obtain ⟨y, _, rfl⟩ := (hball_r z e').mp he'
        exact htrim_id y
      rw [hmap]
      apply List.take_of_length_le
      by_cases hg : g₀.val < (balls pz).length
      · have hmem : (balls pz).getD g₀.val [] ∈ balls pz := by
          simp [List.getD_eq_getElem?_getD, hg]
        exact (hballs_ok pz _ hmem).1
      · simp [List.getD_eq_getElem?_getD, Nat.le_of_not_lt hg]
    -- Unique header characterization for every `(g₀, y)` in `flatSorted`
    have hhdr_in_init : ∀ y : Fin n_tot,
        let py : Fin N := ⟨y.val, lt_of_lt_of_le y.isLt hn_tot⟩
        (2 * (g₀.val * n_tot + y.val), 0 :: ballCodec.encode ((balls py).getD g₀.val [])) ∈
          (List.finRange N).flatMap sortedRecs := by
      intro y py
      rw [hsort_perm.mem_iff, List.mem_flatMap]
      refine ⟨py, List.mem_finRange py, ?_⟩
      dsimp only [initRecs]
      rw [ite_eq_left y.isLt, List.mem_flatMap]
      refine ⟨g₀, List.mem_finRange g₀, ?_⟩
      rw [hbase_eq y]
      exact List.mem_cons_self ..
    have hhdr_uniq : ∀ y : Fin n_tot, ∀ hdr',
        (2 * (g₀.val * n_tot + y.val), hdr') ∈ (List.finRange N).flatMap sortedRecs →
        hdr' = 0 :: ballCodec.encode
          ((balls ⟨y.val, lt_of_lt_of_le y.isLt hn_tot⟩).getD g₀.val []) := by
      intro y hdr' hmem
      rw [hsort_perm.mem_iff, List.mem_flatMap] at hmem
      obtain ⟨p', _, hp'⟩ := hmem
      dsimp only [initRecs] at hp'
      split_ifs at hp' with hp'n
      · rw [List.mem_flatMap] at hp'
        obtain ⟨g', _, hrg'⟩ := hp'
        rcases List.mem_cons.mp hrg' with hhd | hreq
        · simp only [Prod.mk.injEq] at hhd
          have hk_eq : g'.val * n_tot + p'.val = g₀.val * n_tot + y.val := by omega
          have hp_eq : p'.val = y.val := by
            have h1 : (g'.val * n_tot + p'.val) % n_tot = p'.val := by
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hp'n]
            have h2 : (g₀.val * n_tot + y.val) % n_tot = y.val := by
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt y.isLt]
            rw [← h1, hk_eq, h2]
          have hg_eq : g'.val = g₀.val := by
            have hn_pos : 0 < n_tot := Nat.lt_of_le_of_lt (Nat.zero_le _) y.isLt
            exact Nat.eq_of_mul_eq_mul_right hn_pos (by omega)
          have hpf : p' = ⟨y.val, lt_of_lt_of_le y.isLt hn_tot⟩ := Fin.ext hp_eq
          subst hpf
          rw [hhd.2, hg_eq, hbase_eq y]
        · obtain ⟨_, _, hreq_eq⟩ := List.mem_map.mp hreq
          have : 2 * (g'.val * n_tot + _) + 1 = 2 * (g₀.val * n_tot + y.val) :=
            congrArg Prod.fst hreq_eq
          omega
      · simp at hp'
    -- Any received ball in `extras` for `(g₀, x)` equals `(balls py).getD g₀.val []` for some
    -- `y` reachable from `x` in `r + 1` hops!
    set extrasX : List (List BallEntry) := (inQ px).filterMap fun m ↦
      match m.2 with
      | g' :: ballWords => if g' = g₀.val then some (ballCodec.decode ballWords) else none
      | _ => none
    have hextras_sound : ∀ b ∈ extrasX,
        ∃ y : Fin n_tot, DepReach trueEntry (r + 1) x y ∧
          b = (balls ⟨y.val, lt_of_lt_of_le y.isLt hn_tot⟩).getD g₀.val [] := by
      intro b hb
      dsimp only [extrasX] at hb
      rw [List.mem_filterMap] at hb
      obtain ⟨m, hm, hbm⟩ := hb
      dsimp only [inQ] at hm
      rw [List.mem_flatMap] at hm
      obtain ⟨p, _, hp⟩ := hm
      rw [hsend_decode p, List.mem_filterMap] at hp
      obtain ⟨msg, hmsg, hif⟩ := hp
      by_cases hmq : msg.1 = px
      · rw [ite_eq_left hmq, Option.some.injEq] at hif
        rw [← hif] at hbm
        rw [List.mem_filterMap] at hmsg
        obtain ⟨item, hitem, hmsg_eq⟩ := hmsg
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hitem
        have hj_rec : j < (sortedRecs p).length := by rwa [scanKeyBroadcast_length] at hj
        have hitem_pay : ((scanKeyBroadcast (W_ball + 1) (excl p) (sortedRecs p))[j]'hj).2.1 =
            ((sortedRecs p)[j]'hj_rec).2 :=
          scanKeyBroadcast_getElem_pay (W_ball + 1) (excl p) (sortedRecs p) j hj hj_rec
        -- Extract `g = g₀.val` and `req = px.val = x.val`
        rcases hcur_it : (scanKeyBroadcast (W_ball + 1) (excl p) (sortedRecs p))[j]'hj with
          ⟨k_it, pay_it, mbw_it⟩
        rw [hcur_it] at hmsg_eq hitem_pay
        cases mbw_it with
        | none => simp at hmsg_eq
        | some bw =>
          dsimp only at hmsg_eq
          cases pay_it with
          | nil => simp at hmsg_eq
          | cons a as =>
            cases a with
            | zero => simp at hmsg_eq
            | succ a' =>
              cases a' with
              | succ _ => simp at hmsg_eq
              | zero =>
                cases as with
                | nil => simp at hmsg_eq
                | cons g gs =>
                  cases gs with
                  | nil => simp at hmsg_eq
                  | cons req rs =>
                    cases rs with
                    | cons _ _ => simp at hmsg_eq
                    | nil =>
                      cases hbw_eq : bw.words with
                      | nil => simp [hbw_eq] at hmsg_eq
                      | cons tag bwRest =>
                        cases tag with
                        | succ _ => simp [hbw_eq] at hmsg_eq
                        | zero =>
                          simp only [hbw_eq] at hmsg_eq
                          by_cases hreq : req < N
                          · rw [dite_eq_left hreq, Option.some.injEq] at hmsg_eq
                            rw [← hmsg_eq] at hmq hbm
                            dsimp only at hmq hbm
                            by_cases hgg : g = g₀.val
                            · rw [ite_eq_left hgg, Option.some.injEq] at hbm
                              have hreq_x : req = x.val := congrArg Fin.val hmq
                              subst hgg; subst hreq_x
                              -- Locate `((sortedRecs p)[j]'hj_rec)` in `initRecs`!
                              have hrec_mem : (sortedRecs p)[j]'hj_rec ∈
                                  (List.finRange N).flatMap initRecs := by
                                rw [← hsort_perm.mem_iff, List.mem_flatMap]
                                exact ⟨p, List.mem_finRange p, List.getElem_mem hj_rec⟩
                              rw [List.mem_flatMap] at hrec_mem
                              obtain ⟨p₀, _, hp₀⟩ := hrec_mem
                              dsimp only [initRecs] at hp₀
                              split_ifs at hp₀ with hp₀n
                              · rw [List.mem_flatMap] at hp₀
                                obtain ⟨g', _, hrg'⟩ := hp₀
                                rcases List.mem_cons.mp hrg' with hhd | hreq_m
                                · have := congrArg Prod.snd hhd
                                  rw [← hitem_pay] at this; simp at this
                                · obtain ⟨y_val, hy_fr, hy_eq⟩ := List.mem_map.mp hreq_m
                                  have hpay_eq := congrArg Prod.snd hy_eq
                                  rw [← hitem_pay] at hpay_eq
                                  simp only [List.cons.injEq, and_true] at hpay_eq
                                  rcases hpay_eq with ⟨_, hg'_eq, hp₀_eq⟩
                                  have hp₀x : p₀ = px := Fin.ext hp₀_eq
                                  subst hp₀x
                                  have hyn : y_val < n_tot := by
                                    dsimp only [ballFrontier] at hy_fr
                                    have hfilt := List.mem_filter.mp
                                      (List.mem_dedup.mp (List.mem_of_mem_take hy_fr))
                                    exact of_decide_eq_true hfilt.2
                                  let y : Fin n_tot := ⟨y_val, hyn⟩
                                  have hy_reach : DepReach trueEntry (r + 1) x y := by
                                    dsimp only [ballFrontier] at hy_fr
                                    have h1 := (List.mem_filter.mp (List.mem_dedup.mp
                                      (List.mem_of_mem_take hy_fr))).1
                                    rw [List.mem_flatMap] at h1
                                    obtain ⟨ez, hez, hye⟩ := h1
                                    rw [hg'_eq, hbase_eq x] at hez
                                    obtain ⟨z, hz, rfl⟩ := (hball_r x ez).mp hez
                                    obtain ⟨⟨yv, msk⟩, hm_adj, rfl⟩ := List.mem_map.mp hye
                                    exact depReach_succ_iff.mpr (Or.inr ⟨z, hz, msk, hm_adj⟩)
                                  -- `scanKeyBroadcast_exact` gives the `(g₀, y)` header.
                                  have hkey_rec : (sortedRecs p)[j]'hj_rec =
                                      (2 * (g₀.val * n_tot + y.val) + 1,
                                        [1, g₀.val, x.val]) := by
                                    rw [← hy_eq, hg'_eq]
                                  have hhdr_len : (0 :: ballCodec.encode
                                      ((balls ⟨y.val, lt_of_lt_of_le y.isLt hn_tot⟩).getD
                                        g₀.val [])).length ≤ W_ball + 1 := by
                                    simp only [List.length_cons]
                                    by_cases hg_lt : g₀.val <
                                        (balls ⟨y.val, lt_of_lt_of_le y.isLt hn_tot⟩).length
                                    · have hmem' :
                                          (balls ⟨y.val, lt_of_lt_of_le y.isLt hn_tot⟩).getD
                                            g₀.val [] ∈
                                          balls ⟨y.val, lt_of_lt_of_le y.isLt hn_tot⟩ := by
                                        simp [List.getD_eq_getElem?_getD, hg_lt]
                                      have hok' := hballs_ok _ _ hmem'
                                      have := ballCodec_length_le M_cap t d_cap _ hok'.1 hok'.2
                                      omega
                                    · rw [List.getD_eq_getElem?_getD,
                                        List.getElem?_eq_none (Nat.le_of_not_lt hg_lt),
                                        Option.getD_none, ballCodec_encode_nil]
                                      simp
                                  obtain ⟨hj', hexact⟩ :=
                                    scanKeyBroadcast_exact (W := W_ball + 1)
                                      sortedRecs hsort_pw p j hj_rec (g₀.val * n_tot + y.val)
                                      [1, g₀.val, x.val] hkey_rec
                                      (0 :: ballCodec.encode
                                        ((balls ⟨y.val, lt_of_lt_of_le y.isLt hn_tot⟩).getD
                                          g₀.val []))
                                      hhdr_len (hhdr_in_init y) (hhdr_uniq y)
                                  rw [hcur_it] at hexact
                                  simp only [Prod.mk.injEq, Option.some.injEq] at hexact
                                  have hbw_val : bw.words =
                                      0 :: ballCodec.encode
                                        ((balls ⟨y.val, lt_of_lt_of_le y.isLt hn_tot⟩).getD
                                          g₀.val []) :=
                                    congrArg BoundedWords.words hexact.2.2
                                  rw [hbw_eq] at hbw_val
                                  simp only [List.cons.injEq, true_and] at hbw_val
                                  refine ⟨y, hy_reach, ?_⟩
                                  rw [← hbm, hbw_val, ballCodec.left_inv]
                              · simp at hp₀
                            · rw [ite_eq_right hgg] at hbm; simp at hbm
                          · rw [dite_eq_right hreq] at hmsg_eq; simp at hmsg_eq
      · rw [ite_eq_right hmq] at hif; simp at hif
    -- Every `y` in the 1-hop frontier of `Ball_r(x)` IS requested and delivered into `extrasX`!
    have hfrontier_no_drop : ∀ z : Fin n_tot, DepReach trueEntry r x z →
        ∀ (y : Fin n_tot) (msk : ℕ), (y.val, msk) ∈ (trueEntry z).adj →
        y.val ∈ ballFrontier n_tot M_cap ((balls px).getD g₀.val []) := by
      intro z hz y msk hadj
      dsimp only [ballFrontier]
      set allY := ((((balls px).getD g₀.val []).flatMap fun e ↦ e.adj.map Prod.fst).filter
        fun w ↦ decide (w < n_tot)).dedup
      have hlen_allY : allY.length ≤ M_cap := by
        let _ : DecidablePred (DepReach trueEntry (2 * r + 1) x) := Classical.decPred _
        have hnd : allY.Nodup := List.nodup_dedup _
        have hsub : allY.toFinset ⊆ (Finset.univ.filter fun w : Fin n_tot ↦
            DepReach trueEntry (2 * r + 1) x w).image Fin.val := by
          intro w hw
          rw [List.mem_toFinset] at hw
          have h1 := List.mem_filter.mp (List.mem_dedup.mp hw)
          have hwn : w < n_tot := of_decide_eq_true h1.2
          rw [List.mem_flatMap] at h1
          obtain ⟨ez, hez, hwe⟩ := h1.1
          obtain ⟨z', hz', rfl⟩ := (hball_r x ez).mp hez
          obtain ⟨⟨wv, mk⟩, hmk, rfl⟩ := List.mem_map.mp hwe
          rw [Finset.mem_image]
          refine ⟨⟨wv, hwn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          exact depReach_mono (by omega : r + 1 ≤ 2 * r + 1)
            (depReach_succ_iff.mpr (Or.inr ⟨z', hz', mk, hmk⟩))
        calc allY.length = allY.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
          _ ≤ ((Finset.univ.filter fun w : Fin n_tot ↦
                DepReach trueEntry (2 * r + 1) x w).image Fin.val).card := Finset.card_le_card hsub
          _ ≤ (Finset.univ.filter fun w : Fin n_tot ↦
                DepReach trueEntry (2 * r + 1) x w).card := Finset.card_image_le
          _ ≤ M_cap := hcap_2r x
      rw [List.take_of_length_le hlen_allY, List.mem_dedup, List.mem_filter]
      refine ⟨List.mem_flatMap.mpr ⟨trueEntry z, (hball_r x _).mpr ⟨z, hz, rfl⟩,
        List.mem_map.mpr ⟨(y.val, msk), hadj, rfl⟩⟩, decide_eq_true y.isLt⟩
    have hextras_complete : ∀ z : Fin n_tot, DepReach trueEntry r x z →
        ∀ (y : Fin n_tot) (msk : ℕ), (y.val, msk) ∈ (trueEntry z).adj →
        (balls ⟨y.val, lt_of_lt_of_le y.isLt hn_tot⟩).getD g₀.val [] ∈ extrasX := by
      intro z hz y msk hadj
      have hy_fr := hfrontier_no_drop z hz y msk hadj
      have hreq_mem : (2 * (g₀.val * n_tot + y.val) + 1, [1, g₀.val, x.val]) ∈
          (List.finRange N).flatMap sortedRecs := by
        rw [hsort_perm.mem_iff, List.mem_flatMap]
        refine ⟨px, List.mem_finRange px, ?_⟩
        dsimp only [initRecs]
        rw [ite_eq_left x.isLt, List.mem_flatMap]
        refine ⟨g₀, List.mem_finRange g₀, List.mem_cons_of_mem _ ?_⟩
        rw [hbase_eq x]
        exact List.mem_map.mpr ⟨y.val, hy_fr, rfl⟩
      rw [List.mem_flatMap] at hreq_mem
      obtain ⟨p, _, hp⟩ := hreq_mem
      obtain ⟨j, hj, hrec⟩ := List.getElem_of_mem hp
      have hhdr_len : (0 :: ballCodec.encode
          ((balls ⟨y.val, lt_of_lt_of_le y.isLt hn_tot⟩).getD g₀.val [])).length ≤
          W_ball + 1 := by
        simp only [List.length_cons]
        by_cases hg_lt : g₀.val < (balls ⟨y.val, lt_of_lt_of_le y.isLt hn_tot⟩).length
        · have hmem' : (balls ⟨y.val, lt_of_lt_of_le y.isLt hn_tot⟩).getD g₀.val [] ∈
              balls ⟨y.val, lt_of_lt_of_le y.isLt hn_tot⟩ := by
            simp [List.getD_eq_getElem?_getD, hg_lt]
          have hok' := hballs_ok _ _ hmem'
          have := ballCodec_length_le M_cap t d_cap _ hok'.1 hok'.2
          omega
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hg_lt),
            Option.getD_none, ballCodec_encode_nil]
          simp
      obtain ⟨hj', hexact⟩ :=
        scanKeyBroadcast_exact (W := W_ball + 1) sortedRecs hsort_pw p j hj
          (g₀.val * n_tot + y.val) [1, g₀.val, x.val] hrec
          (0 :: ballCodec.encode
            ((balls ⟨y.val, lt_of_lt_of_le y.isLt hn_tot⟩).getD g₀.val []))
          hhdr_len (hhdr_in_init y) (hhdr_uniq y)
      dsimp only [extrasX]
      rw [List.mem_filterMap]
      refine ⟨(p, g₀.val :: ballCodec.encode
          ((balls ⟨y.val, lt_of_lt_of_le y.isLt hn_tot⟩).getD g₀.val [])), ?_, ?_⟩
      · dsimp only [inQ]
        rw [List.mem_flatMap]
        refine ⟨p, List.mem_finRange p, ?_⟩
        rw [hsend_decode p, List.mem_filterMap]
        refine ⟨(px, g₀.val :: ballCodec.encode
            ((balls ⟨y.val, lt_of_lt_of_le y.isLt hn_tot⟩).getD g₀.val [])), ?_, by simp⟩
        rw [List.mem_filterMap]
        refine ⟨_, List.getElem_mem hj', ?_⟩
        rw [hexact]
        simp [px, lt_of_lt_of_le x.isLt hn_tot]
      · simp [ballCodec.left_inv]
    -- Now characterize `mergeBalls` for `(px, g₀)`!
    have hget_next : (nextBalls px).getD g₀.val [] =
        mergeBalls M_cap t d_cap ((balls px).getD g₀.val []) extrasX := by
      dsimp only [nextBalls]
      rw [ite_eq_left x.isLt, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by simp [g₀.isLt])]
      simp only [Option.map_some, Option.getD_some, List.getElem_finRange, Fin.cast_mk]
      exact congrArg (fun b ↦ mergeBalls M_cap t d_cap b extrasX) (hbase_eq x)
    rw [hget_next, mergeBalls_eq]
    set rawUnion := (balls px).getD g₀.val [] ++ extrasX.flatten
    have hraw_sound : ∀ e' ∈ rawUnion,
        ∃ w : Fin n_tot, DepReach trueEntry (2 * r + 1) x w ∧ e' = trueEntry w := by
      intro e' he'
      rcases List.mem_append.mp he' with h1 | h2
      · obtain ⟨w, hw, rfl⟩ := (hball_r x e').mp h1
        exact ⟨w, depReach_mono (by omega : r ≤ 2 * r + 1) hw, rfl⟩
      · rw [List.mem_flatten] at h2
        obtain ⟨b, hb, heb⟩ := h2
        obtain ⟨y, hy, rfl⟩ := hextras_sound b hb
        obtain ⟨w, hw, rfl⟩ := (hball_r y e').mp heb
        exact ⟨w, by simpa [show r + 1 + r = 2 * r + 1 by omega] using depReach_trans hy hw,
          rfl⟩
    have hdedup_len : (dedupByVid rawUnion).length ≤ M_cap := by
      let _ : DecidablePred (DepReach trueEntry (2 * r + 1) x) := Classical.decPred _
      have hnd := nodup_vid_dedupByVid rawUnion
      have hsub : ((dedupByVid rawUnion).map BallEntry.vid).toFinset ⊆
          (Finset.univ.filter fun w : Fin n_tot ↦ DepReach trueEntry (2 * r + 1) x w).image
            Fin.val := by
        intro v hv
        rw [List.mem_toFinset] at hv
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp hv
        obtain ⟨w, hw, rfl⟩ := hraw_sound e' (mem_of_mem_dedupByVid he')
        rw [(hte w).1, Finset.mem_image]
        exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
      calc (dedupByVid rawUnion).length
          = ((dedupByVid rawUnion).map BallEntry.vid).length := (List.length_map _).symm
        _ = ((dedupByVid rawUnion).map BallEntry.vid).toFinset.card :=
            (List.toFinset_card_of_nodup hnd).symm
        _ ≤ ((Finset.univ.filter fun w : Fin n_tot ↦
              DepReach trueEntry (2 * r + 1) x w).image Fin.val).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ.filter fun w : Fin n_tot ↦
              DepReach trueEntry (2 * r + 1) x w).card := Finset.card_image_le
        _ ≤ M_cap := hcap_2r x
    have hmap_id : (dedupByVid rawUnion).map (trimBallEntry t d_cap) = dedupByVid rawUnion := by
      conv_rhs => rw [← List.map_id (l := dedupByVid rawUnion)]
      apply List.map_congr_left
      intro e' he'
      obtain ⟨w, _, rfl⟩ := hraw_sound e' (mem_of_mem_dedupByVid he')
      exact htrim_id w
    rw [hmap_id, List.take_of_length_le hdedup_len]
    constructor
    · intro he
      exact hraw_sound e (mem_of_mem_dedupByVid he)
    · rintro ⟨w, hw, rfl⟩
      have hex_raw : ∃ e' ∈ rawUnion, e'.vid = w.val := by
        -- Split `2 * r + 1 = (r + 1) + r`
        have hw' : DepReach trueEntry ((r + 1) + r) x w := by
          simpa [show r + 1 + r = 2 * r + 1 by omega] using hw
        obtain ⟨y, hy, hyw⟩ := (depReach_add_iff (r₁ := r + 1) (r₂ := r)).mp hw'
        rcases depReach_succ_iff.mp hy with hy_r | ⟨z, hz, msk, hadj⟩
        · -- Check whether `DepReach r x w` holds; otherwise take the first step past `r`.
          by_cases hwr : DepReach trueEntry r x w
          · exact ⟨trueEntry w, List.mem_append_left _ ((hball_r x _).mpr ⟨w, hwr, rfl⟩),
              (hte w).1⟩
          · -- Since `¬ DepReach r x w` and `DepReach (2*r+1) x w`, split at first step past `r`.
            have hex_edge : ∀ k, DepReach trueEntry (r + k) x w → ¬DepReach trueEntry r x w →
                ∃ z y : Fin n_tot, DepReach trueEntry r x z ∧
                  (∃ msk, (y.val, msk) ∈ (trueEntry z).adj) ∧ DepReach trueEntry r y w := by
              -- Actually just generalize on `w` and `k ≤ r + 1`!
              intro k hk hnot
              have haux : ∀ m (u : Fin n_tot), m ≤ r + 1 → DepReach trueEntry (r + m) x u →
                  ¬DepReach trueEntry r x u →
                  ∃ z y : Fin n_tot, DepReach trueEntry r x z ∧
                    (∃ msk, (y.val, msk) ∈ (trueEntry z).adj) ∧
                    DepReach trueEntry (m - 1) y u := by
                intro m
                induction m with
                | zero => intro u _ h1 h2; exact absurd h1 h2
                | succ m ihm =>
                  intro u hm hreach hnotu
                  rcases depReach_succ_iff.mp hreach with hprev | ⟨v, hv, mk, hmk⟩
                  · obtain ⟨z, y, hz, hzy, hyu⟩ := ihm u (by omega) hprev hnotu
                    exact ⟨z, y, hz, hzy, depReach_mono (by omega) hyu⟩
                  · by_cases hvr : DepReach trueEntry r x v
                    · exact ⟨v, u, hvr, ⟨mk, hmk⟩,
                        depReach_mono (Nat.zero_le _) (depReach_zero_iff.mpr rfl)⟩
                    · obtain ⟨z, y, hz, hzy, hyv⟩ := ihm v (by omega) hv hvr
                      have hm1 : 1 ≤ m := by
                        rcases Nat.eq_zero_or_pos m with rfl | hpos
                        · exact absurd hv hvr
                        · exact hpos
                      have hyu : DepReach trueEntry (m - 1 + 1) y u :=
                        depReach_succ_iff.mpr (Or.inr ⟨v, hyv, mk, hmk⟩)
                      simpa [Nat.sub_add_cancel hm1] using
                        (⟨z, y, hz, hzy, hyu⟩ : ∃ z y, DepReach trueEntry r x z ∧
                          (∃ msk, (y.val, msk) ∈ (trueEntry z).adj) ∧
                          DepReach trueEntry (m - 1 + 1) y u)
              obtain ⟨z, y, hz, hzy, hyw'⟩ := haux (r + 1) w le_rfl
                (by simpa [show r + (r + 1) = 2 * r + 1 by omega] using hw) hnot
              exact ⟨z, y, hz, hzy, by simpa using hyw'⟩
            obtain ⟨z, y', hz, ⟨msk, hadj⟩, hy'w⟩ := hex_edge (r + 1)
              (by simpa [show r + (r + 1) = 2 * r + 1 by omega] using hw) hwr
            refine ⟨trueEntry w, List.mem_append_right _ (List.mem_flatten.mpr ?_), (hte w).1⟩
            exact ⟨(balls ⟨y'.val, lt_of_lt_of_le y'.isLt hn_tot⟩).getD g₀.val [],
              hextras_complete z hz y' msk hadj, (hball_r y' _).mpr ⟨w, hy'w, rfl⟩⟩
        · refine ⟨trueEntry w, List.mem_append_right _ (List.mem_flatten.mpr ?_), (hte w).1⟩
          exact ⟨(balls ⟨y.val, lt_of_lt_of_le y.isLt hn_tot⟩).getD g₀.val [],
            hextras_complete z hz y msk hadj, (hball_r y _).mpr ⟨w, hyw, rfl⟩⟩
      obtain ⟨e', he', hv'⟩ := (exists_vid_mem_dedupByVid_iff rawUnion w.val).mpr hex_raw
      obtain ⟨w', _, rfl⟩ := hraw_sound e' (mem_of_mem_dedupByVid he')
      have hw_eq : w' = w := Fin.ext ((hte w').1.symm.trans hv')
      exact hw_eq ▸ he'

/-- Full specification of `k`-step `mpcGraphExp`: strict `ValidOn` unconditionally and exact
`(2^k - 1)`-hop out-ball recovery on any guess `g₀` whose `(2^k - 1)`-hop balls have size
`≤ M_cap`. -/
theorem mpcGraphExp_spec {N S H B D_key n_tot K_z M_cap t d_cap k W_carry : ℕ}
    (hH : 1 ≤ H) (hB : 2 ≤ B) (hN : N ≤ B ^ H) (hn_tot : n_tot ≤ N)
    (hKz : 1 ≤ K_z) (hM : 1 ≤ M_cap)
    (hkey_bound : 2 * K_z * n_tot ≤ B ^ D_key)
    (carry : Fin N → List ℕ) (initBalls : Fin N → List (List BallEntry))
    (hcarry : ∀ p, (carry p).length ≤ W_carry)
    (hballs_len : ∀ p, (initBalls p).length ≤ K_z)
    (hballs_ok : ∀ p, ∀ b ∈ initBalls p, b.length ≤ M_cap ∧
      ∀ e ∈ b, e.frozenCounts.length ≤ t ∧ e.adj.length ≤ d_cap)
    (hS1 :
      let W_ball := M_cap * (t + 2 * d_cap + 3)
      let W_st := W_carry + 1 + K_z * (W_ball + 1)
      let R_cap := K_z * (M_cap + 1)
      let W_pay := max 3 (W_ball + 1)
      W_st + 2 + R_cap * (W_pay + W_ball + 6) + (3 + H * B) * (max (B + 1) (W_ball + 4)) ≤ S)
    (hS2 :
      let W_ball := M_cap * (t + 2 * d_cap + 3)
      B * (2 * max B (W_ball + 3) + 2) ≤ S)
    (hS3 :
      let W_ball := M_cap * (t + 2 * d_cap + 3)
      let R_cap := K_z * (M_cap + 1)
      R_cap * (max 3 (W_ball + 1) + 3) ≤ S) :
    let input := fun p ↦ graphExpStateCodec.encode (carry p, initBalls p)
    let P := mpcGraphExp (N := N) (S := S) H B D_key n_tot K_z M_cap t d_cap k
    P.ValidOn input ∧
    ∃ finalBalls : Fin N → List (List BallEntry),
      (∀ p, P.finalState input p = graphExpStateCodec.encode (carry p, finalBalls p)) ∧
      (∀ p, (finalBalls p).length ≤ K_z) ∧
      (∀ p, ∀ b ∈ finalBalls p, b.length ≤ M_cap ∧
        ∀ e ∈ b, e.frozenCounts.length ≤ t ∧ e.adj.length ≤ d_cap) ∧
      ∀ (g₀ : Fin K_z) (trueEntry : Fin n_tot → BallEntry),
        (∀ x, (trueEntry x).vid = x.val ∧ (trueEntry x).frozenCounts.length ≤ t ∧
          (trueEntry x).adj.length ≤ d_cap ∧ ∀ y ∈ (trueEntry x).adj, y.1 < n_tot) →
        (∀ x : Fin n_tot,
          (initBalls ⟨x.val, lt_of_lt_of_le x.isLt hn_tot⟩).getD g₀.val [] =
            [trueEntry x]) →
        (∀ x : Fin n_tot,
          (@Finset.filter (Fin n_tot) (DepReach trueEntry (2 ^ k - 1) x) (Classical.decPred _)
            Finset.univ).card ≤ M_cap) →
        ∀ x : Fin n_tot,
          ∀ e, e ∈ (finalBalls ⟨x.val, lt_of_lt_of_le x.isLt hn_tot⟩).getD g₀.val [] ↔
            ∃ y : Fin n_tot, DepReach trueEntry (2 ^ k - 1) x y ∧ e = trueEntry y := by
  intro input P
  set stepP := mpcGraphExpStep (N := N) (S := S) H B D_key n_tot K_z M_cap t d_cap
  have hinv : ∀ s ≤ k,
      ∃ curBalls : Fin N → List (List BallEntry),
        (∀ p, (List.finRange s).foldl (fun raw _ ↦ stepP.finalState raw) input p =
          graphExpStateCodec.encode (carry p, curBalls p)) ∧
        (∀ p, (curBalls p).length ≤ K_z) ∧
        (∀ p, ∀ b ∈ curBalls p, b.length ≤ M_cap ∧
          ∀ e ∈ b, e.frozenCounts.length ≤ t ∧ e.adj.length ≤ d_cap) ∧
        ∀ (g₀ : Fin K_z) (trueEntry : Fin n_tot → BallEntry),
          (∀ x, (trueEntry x).vid = x.val ∧ (trueEntry x).frozenCounts.length ≤ t ∧
            (trueEntry x).adj.length ≤ d_cap ∧ ∀ y ∈ (trueEntry x).adj, y.1 < n_tot) →
          (∀ x : Fin n_tot,
            (initBalls ⟨x.val, lt_of_lt_of_le x.isLt hn_tot⟩).getD g₀.val [] =
              [trueEntry x]) →
          (∀ x : Fin n_tot,
            (@Finset.filter (Fin n_tot) (DepReach trueEntry (2 ^ k - 1) x) (Classical.decPred _)
              Finset.univ).card ≤ M_cap) →
          ∀ x : Fin n_tot,
            ∀ e, e ∈ (curBalls ⟨x.val, lt_of_lt_of_le x.isLt hn_tot⟩).getD g₀.val [] ↔
              ∃ y : Fin n_tot, DepReach trueEntry (2 ^ s - 1) x y ∧ e = trueEntry y := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨initBalls, fun _ ↦ rfl, hballs_len, hballs_ok,
        fun g₀ trueEntry _ hinit _ x e ↦ ?_⟩
      simp only [pow_zero, Nat.sub_self, depReach_zero_iff, hinit x, List.mem_singleton]
      exact ⟨fun h ↦ ⟨x, rfl, h⟩, fun ⟨y, hxy, he⟩ ↦ hxy ▸ he⟩
    | succ s ih =>
      intro hs
      obtain ⟨cur, hfold, hlen, hok, hreach⟩ := ih (Nat.le_of_succ_le hs)
      have hst := mpcGraphExpStep_spec (N := N) (S := S) hH hB hN hn_tot hKz hM hkey_bound
        carry cur hcarry hlen hok hS1 hS2 hS3
      obtain ⟨_, next, hnext_fin, hnext_len, hnext_ok, hnext_reach⟩ := hst
      refine ⟨next, ?_, hnext_len, hnext_ok, ?_⟩
      · intro p
        rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_map]
        have hprev : (List.finRange s).foldl (fun raw _ ↦ stepP.finalState raw) input =
            fun q ↦ graphExpStateCodec.encode (carry q, cur q) := funext hfold
        rw [hprev]
        exact hnext_fin p
      · intro g₀ trueEntry hte hinit hcap x e
        have hrad : 2 * (2 ^ s - 1) + 1 = 2 ^ (s + 1) - 1 := by
          have hpow : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
          rw [pow_succ]; omega
        have hcap_s : ∀ z : Fin n_tot,
            (@Finset.filter (Fin n_tot) (DepReach trueEntry (2 * (2 ^ s - 1) + 1) z)
              (Classical.decPred _) Finset.univ).card ≤ M_cap := by
          intro z
          classical
          have hpow_le : 2 ^ (s + 1) - 1 ≤ 2 ^ k - 1 :=
            Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hs) 1
          have hsub :
              @Finset.filter (Fin n_tot) (fun y ↦ DepReach trueEntry (2 * (2 ^ s - 1) + 1) z y)
                (Classical.decPred _) Finset.univ ⊆
              @Finset.filter (Fin n_tot) (fun y ↦ DepReach trueEntry (2 ^ k - 1) z y)
                (Classical.decPred _) Finset.univ := by
            intro y hy
            rw [Finset.mem_filter] at hy ⊢
            exact ⟨Finset.mem_univ _, depReach_mono (hrad ▸ hpow_le) hy.2⟩
          exact (Finset.card_le_card hsub).trans (hcap z)
        have hnr := hnext_reach g₀ trueEntry (2 ^ s - 1) hte
          (hreach g₀ trueEntry hte hinit hcap) hcap_s x e
        simpa [hrad] using hnr
  have hvalid : P.ValidOn input := by
    apply MPCProtocol.iter_validOn k _ _ fun p ↦ by
      have h1 := graphExpStateCodec_length_le W_carry K_z M_cap t d_cap (carry p) (initBalls p)
        (hcarry p) (hballs_len p) (hballs_ok p)
      change (input p).length ≤ _ at h1
      dsimp only at hS1
      omega
    intro s
    obtain ⟨cur, hfold, hlen, hok, _⟩ := hinv s.val s.isLt.le
    have hprev : (List.finRange s.val).foldl (fun raw _ ↦ stepP.finalState raw) input =
        fun q ↦ graphExpStateCodec.encode (carry q, cur q) := funext hfold
    rw [hprev]
    exact (mpcGraphExpStep_spec (N := N) (S := S) hH hB hN hn_tot hKz hM hkey_bound
      carry cur hcarry hlen hok hS1 hS2 hS3).1
  obtain ⟨finalBalls, hfoldK, hflen, hfok, hfreach⟩ := hinv k le_rfl
  refine ⟨hvalid, finalBalls, ?_, hflen, hfok, hfreach⟩
  intro p
  dsimp only [P, mpcGraphExp]
  rw [MPCProtocol.iter_finalState]
  exact hfoldK p

end GraphExponentiation

end Papers.arxiv_2509_21729

end
