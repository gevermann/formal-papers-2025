module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Becker, Fabian Frank, "On Minimal
   Achievable Quotas in Multiwinner Voting", arXiv:2510.19620, https://arxiv.org/abs/2510.19620.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19620.PartyListHeap
public import CslibFrontier.Algorithms.Lean.Query.Select.Cost

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Party-List Linear-Time Selection and Polynomial-Time Algorithms (Section 6.1, Theorem 6.2)

This module completes the formalization of Section 6.1 and Theorem 6.2 (`theorem:party_domain_ejr`,
`arxiv_v2.tex:685-704, 1717-1759`) of Becker and Frank (`arXiv:2510.19620`):
- Linear-time computation of `α_JR^*(I)` via `Cslib.Query.select` (Blum–Floyd–Pratt–Rivest–Tarjan
  1973) with proved `≤ 37 * |P|` comparison bound (`partyListSelectJR_comparisons_le`) and exactness
  (`theorem_party_domain_jr`).
- Polynomial-time computability (`ComputableInPolyTime`) and exactness on `EncodedElection` for
  both `α_JR^*(I)` (`computePartyListAlphaJR`) and `α_EJR+^*(I) = α_EJR^*(I)`
  (`computePartyListAlphaEJRPlus`).
- Public non-degenerate party-list witness (`partyList_nonvacuity_witness`).
-/

public section

namespace Papers.arxiv_2510_19620

open PaperLib.ApprovalVoting
open Turing.MultiTapeTM ComputableInPolyTime Cslib.Query
open scoped BigOperators

/-! ### Linear-Time `α_JR^*(I)` via `Cslib.Query.select` (BFPRT 1973) -/

/-- Descending comparison oracle for `Cslib.Query.select`: answers `b ≤ a`. -/
def descOracle : {ι : Type} → LEQuery ℕ ι → ι
  | _, .le a b => decide (b ≤ a)

/-- Linear-time `O(|P|)` computation of `α_JR^*(I)` on party-list instances using
`Cslib.Query.select` (Blum–Floyd–Pratt–Rivest–Tarjan 1973): selects the `(k + 1)`-th largest
party size (`0` if `|P| ≤ k`) and multiplies by `k / n`. -/
def partyListSelectJR (partySizes : List ℕ) (k n : ℕ) : ℚ :=
  let s := ((Cslib.Query.select k partySizes).eval descOracle).getD 0
  (s : ℚ) * ((k : ℚ) / (n : ℚ))

/-- Theorem 6.2 (`O(|P|)` comparison bound for `α_JR^*(I)`): `Cslib.Query.select` makes at most
`37 * |P|` comparisons. -/
theorem partyListSelectJR_comparisons_le (partySizes : List ℕ) (k : ℕ) :
    (Cslib.Query.select k partySizes).countQueries descOracle ≤ 37 * partySizes.length :=
  Cslib.Query.select_countQueries_le descOracle k partySizes

/-- Theorem 6.2 (exactness for `α_JR^*(I)`, `arxiv_v2.tex:700, 1756-1758`):
for every party-list instance `E`, `partyListSelectJR` returns `E.optAlphaJR`. -/
theorem theorem_party_domain_jr {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {E : ApprovalElection V C} (hPL : E.IsPartyListInstance) (partyList : List (Finset C))
    (hnd : partyList.Nodup) (hmem : ∀ p, p ∈ partyList ↔ p ∈ partySet E) :
    (partyListSelectJR (partyList.map (partySupport E)) E.size (Fintype.card V) : ℝ) =
      E.optAlphaJR := by
  have hPL' := (ApprovalElection.isPartyListInstance_iff E).mp hPL
  let r : ℕ → ℕ → Prop := fun a b ↦ b ≤ a
  have : Std.Total r := ⟨fun a b ↦ le_total b a⟩
  have : IsTrans ℕ r := ⟨fun _ _ _ h1 h2 ↦ le_trans h2 h1⟩
  have horacle : ∀ a b, descOracle (.le a b) = decide (r a b) := fun _ _ ↦ rfl
  set partySizes := partyList.map (partySupport E)
  have hcard_P : partyList.length = (partySet E).card := by
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext p; simp [hmem p]
  by_cases hle : partyList.length ≤ E.size
  · have hnone : (Cslib.Query.select E.size partySizes).eval descOracle = none :=
      Cslib.Query.eval_select_eq_none r descOracle horacle (by simpa [partySizes] using hle)
    simp only [partyListSelectJR, hnone, Option.getD_none, Nat.cast_zero, zero_mul, Rat.cast_zero]
    symm
    have hchoose : ∀ p ∈ partySet E, ∃ c, c ∈ p := fun p hp ↦ by
      rcases Finset.mem_image.mp hp with ⟨v, _, rfl⟩
      exact Finset.card_pos.mp (lt_of_lt_of_le E.size_pos (hPL'.2 v))
    classical
    let rep : Finset C → C := fun p ↦
      if hp : p ∈ partySet E then Classical.choose (hchoose p hp)
      else Classical.choose (Finset.card_pos.mp (lt_of_lt_of_le E.size_pos E.size_le))
    let W₀ : Finset C := (partySet E).image rep
    have hW₀_card : W₀.card ≤ E.size := by
      calc W₀.card ≤ (partySet E).card := Finset.card_image_le
        _ = partyList.length := hcard_P.symm
        _ ≤ E.size := hle
    obtain ⟨W, hW₀W, _, hWcard⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ W₀) hW₀_card (by simpa [Finset.card_univ] using E.size_le)
    have hW_zero : E.alphaValueJR W = 0 := by
      rcases (partyList_alphaValueJR_eq_max hPL W).2 with h0 | ⟨p, hp, hemp, _⟩
      · exact h0
      · exfalso
        have hcp : rep p ∈ p := by
          simp only [rep, hp, ↓reduceDIte]; exact Classical.choose_spec (hchoose p hp)
        have hcW : rep p ∈ W := hW₀W (Finset.mem_image_of_mem _ hp)
        exact Finset.notMem_empty _ (hemp ▸ Finset.mem_inter.mpr ⟨hcp, hcW⟩)
    exact le_antisymm (hW_zero ▸ E.optAlphaJR_le hWcard) E.optAlphaJR_nonneg
  · push Not at hle
    have hle_sz : E.size < partySizes.length := by rw [List.length_map]; exact hle
    obtain ⟨y, hy, hos⟩ := Cslib.Query.select_isOrderStatistic r descOracle horacle hle_sz
    dsimp only [partyListSelectJR]
    rw [hy, Option.getD_some, Rat.cast_mul, Rat.cast_natCast, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_natCast]
    have hgt_le : ((partySet E).filter (fun p ↦ y < partySupport E p)).card ≤ E.size := by
      have h1 := hos.countP_lt_le
      have h2 : partySizes.countP (fun x ↦ ¬r y x) =
          ((partySet E).filter (fun p ↦ y < partySupport E p)).card := by
        simp only [partySizes, List.countP_map, Function.comp_def, r, not_le]
        rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
        congr 1; ext p; simp [hmem p]
      omega
    have hge_gt : E.size < ((partySet E).filter (fun p ↦ y ≤ partySupport E p)).card := by
      have h1 := hos.lt_countP_le
      have h2 : partySizes.countP (fun x ↦ r x y) =
          ((partySet E).filter (fun p ↦ y ≤ partySupport E p)).card := by
        simp only [partySizes, List.countP_map, Function.comp_def, r]
        rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
        congr 1; ext p; simp [hmem p]
      omega
    symm
    apply le_antisymm
    · let Big := (partySet E).filter (fun p ↦ y < partySupport E p)
      have hchoose : ∀ p ∈ Big, ∃ c, c ∈ p := fun p hp ↦ by
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hp).1 with ⟨v, _, rfl⟩
        exact Finset.card_pos.mp (lt_of_lt_of_le E.size_pos (hPL'.2 v))
      classical
      let rep : Finset C → C := fun p ↦
        if hp : p ∈ Big then Classical.choose (hchoose p hp)
        else Classical.choose (Finset.card_pos.mp (lt_of_lt_of_le E.size_pos E.size_le))
      let W₀ : Finset C := Big.image rep
      obtain ⟨W, hW₀W, _, hWcard⟩ := Finset.exists_subsuperset_card_eq
        (Finset.subset_univ W₀) (Finset.card_image_le.trans hgt_le)
        (by simpa [Finset.card_univ] using E.size_le)
      refine (E.optAlphaJR_le hWcard).trans ?_
      rcases (partyList_alphaValueJR_eq_max hPL W).2 with h0 | ⟨p, hp, hemp, hEq⟩
      · rw [h0]; positivity
      · rw [hEq]
        have hp_le : partySupport E p ≤ y := by
          by_contra hgt; push Not at hgt
          have hpB : p ∈ Big := Finset.mem_filter.mpr ⟨hp, hgt⟩
          have hcp : rep p ∈ p := by
            simp only [rep, hpB, ↓reduceDIte]; exact Classical.choose_spec (hchoose p hpB)
          exact Finset.notMem_empty _
            (hemp ▸ Finset.mem_inter.mpr ⟨hcp, hW₀W (Finset.mem_image_of_mem _ hpB)⟩)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp_le) (by positivity)
    · obtain ⟨W, hWcard, hWeq⟩ := E.exists_committee_alphaValueJR_eq_optAlphaJR
      rw [← hWeq]
      let Ge := (partySet E).filter (fun p ↦ y ≤ partySupport E p)
      have hex : ∃ p ∈ Ge, p ∩ W = ∅ := by
        by_contra hall; push Not at hall
        have hcov_card : Ge.card ≤ ∑ p ∈ partySet E, (p ∩ W).card := by
          calc Ge.card = ∑ _p ∈ Ge, 1 := by simp
            _ ≤ ∑ p ∈ Ge, (p ∩ W).card :=
              Finset.sum_le_sum fun p hp ↦ Finset.card_pos.mpr (hall p hp)
            _ ≤ ∑ p ∈ partySet E, (p ∩ W).card :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        have hle_k := hcov_card.trans (hWcard ▸ sum_card_inter_partySet_le hPL'.1 W)
        change E.size < Ge.card at hge_gt
        omega
      rcases hex with ⟨p, hp, hemp⟩
      have hpP : p ∈ partySet E := (Finset.mem_filter.mp hp).1
      have hpy : y ≤ partySupport E p := (Finset.mem_filter.mp hp).2
      exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hpy) (by positivity))
        ((partyList_alphaValueJR_eq_max hPL W).1 p hpP hemp)

/-! ### Polynomial-Time Computability on `EncodedElection` -/

/-- Extract the support sizes of all distinct ballot patterns in an `EncodedElection`. -/
def extractPartySizes (x : EncodedElection) : List ℕ :=
  let distinctBallots : List (List Bool) :=
    (List.range x.ballots.length).foldl (fun acc i ↦
      let b := x.ballots.getD i []
      if acc.any (fun b' ↦ b' == b) then acc else acc ++ [b]) []
  distinctBallots.map (fun b ↦ x.ballots.countP (fun b' ↦ b' == b))

/-- Polynomial-time computation of `α_JR^*(I)` on encoded party-list elections. -/
def computePartyListAlphaJR (x : EncodedElection) : ℚ :=
  let sizes := extractPartySizes x
  let k := min x.numCandidates x.k
  let s := (sizes.find? (fun y ↦
    decide (sizes.countP (fun z ↦ decide (y < z)) ≤ k) &&
      decide (k < sizes.countP (fun z ↦ decide (y ≤ z))))).getD 0
  (s : ℚ) * ((k : ℚ) / (x.ballots.length : ℚ))

/-- Polynomial-time computation of `α_EJR+^*(I) = α_EJR^*(I)` on encoded party-list elections
via `k` d'Hondt rounds. -/
def computePartyListAlphaEJRPlus (x : EncodedElection) : ℚ :=
  let sizes := extractPartySizes x
  let k := min x.numCandidates x.k
  let init : List (ℕ × ℕ) := sizes.map (fun s ↦ (s, 0))
  let step : List (ℕ × ℕ) → List (ℕ × ℕ) := fun st ↦
    let bestIdx := (List.range st.length).foldl (fun best i ↦
      let ei := st.getD i (0, 0)
      let eb := st.getD best (0, 0)
      if decide ((if eb.2 < k then eb.1 else 0) * (ei.2 + 1) <
          (if ei.2 < k then ei.1 else 0) * (eb.2 + 1))
      then i else best) 0
    (List.range st.length).map (fun i ↦
      let e := st.getD i (0, 0)
      if i == bestIdx then (e.1, e.2 + 1) else e)
  let finalSt := step^[k] init
  let bestScore : ℚ := finalSt.foldl (fun acc e ↦
    let sc : ℚ := ((if e.2 < k then e.1 else 0 : ℕ) : ℚ) / ((e.2 + 1 : ℕ) : ℚ)
    if acc ≤ sc then sc else acc) 0
  bestScore * ((k : ℚ) / (x.ballots.length : ℚ))

private theorem list_countP_eq_range_local {α : Type*} (l : List α) (p : α → Bool) (d : α) :
    l.countP p = (List.range l.length).countP (fun i ↦ p (l.getD i d)) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.countP_cons, List.length_cons, List.range_succ_eq_map, List.countP_cons,
      List.countP_map]
    simp only [List.getD_cons_zero, Function.comp_def, List.getD_cons_succ]
    rw [ih]

private theorem encList_length_perm {α : Type*} (enc : α ↪ List Bool) :
    ∀ (l₁ l₂ : List α), l₁.Perm l₂ → (encList enc l₁).length = (encList enc l₂).length := by
  intro l₁ l₂ hp
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [encList_cons, ih]
  | swap x y l => simp [encList_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem computableInPolyTime_extractPartySizes :
    ComputableInPolyTime extractPartySizes encEncodedElection (encList encUnary) := by
  unfold extractPartySizes
  have hB := encEncodedElection_ballots_polyTime id'
  have hN := (length_list encBits).comp hB
  have hDist : ComputableInPolyTime
      (fun x : EncodedElection ↦
        (List.range x.ballots.length).foldl (fun acc i ↦
          let b := x.ballots.getD i []
          if acc.any (fun b' ↦ b' == b) then acc else acc ++ [b]) [])
      encEncodedElection (encList encBits) := by
    have hstep : ComputableInPolyTime
        (fun q : (EncodedElection × List (List Bool)) × ℕ ↦
          let b := q.1.1.ballots.getD q.2 []
          if q.1.2.any (fun b' ↦ b' == b) then q.1.2 else q.1.2 ++ [b])
        (encPair (encPair encEncodedElection (encList encBits)) encUnary) (encList encBits) := by
      have hget : ComputableInPolyTime
          (fun q : (EncodedElection × List (List Bool)) × ℕ ↦ q.1.1.ballots.getD q.2 [])
          (encPair (encPair encEncodedElection (encList encBits)) encUnary) encBits :=
        listGetDWithInput (hB.comp ((fst _ _).comp (fst _ _))) (snd _ _) []
      have hany : ComputableInPolyTime
          (fun q : (EncodedElection × List (List Bool)) × ℕ ↦
            q.1.2.any (fun b' ↦ b' == q.1.1.ballots.getD q.2 []))
          (encPair (encPair encEncodedElection (encList encBits)) encUnary) encBool := by
        refine anyWithInput ((snd _ _).comp (fst _ _)) ?_
        exact ComputableInPolyTime.beq (snd _ _) (hget.comp (fst _ _))
      have happ : ComputableInPolyTime
          (fun q : (EncodedElection × List (List Bool)) × ℕ ↦
            q.1.2 ++ [q.1.1.ballots.getD q.2 []])
          (encPair (encPair encEncodedElection (encList encBits)) encUnary) (encList encBits) :=
        (listAppend encBits).comp
          (ComputableInPolyTime.pair (enc₁ := encList encBits) (enc₂ := encList encBits)
            ((snd _ _).comp (fst _ _))
            ((cons encBits).comp (ComputableInPolyTime.pair (enc₁ := encBits)
              (enc₂ := encList encBits) hget (const []))))
      exact ite' hany ((snd _ _).comp (fst _ _)) happ
    refine foldlWith (step := fun x acc i ↦
        let b := x.ballots.getD i []
        if acc.any (fun b' ↦ b' == b) then acc else acc ++ [b])
      id' (range.comp hN) (const []) hstep
      ((encoding_length (encList encBits)).comp hB).polyBounded ?_
    intro x i _
    have hbound : ∀ (l : List ℕ) (acc : List (List Bool)),
        (∀ j ∈ l, j < x.ballots.length) →
        (∀ b ∈ acc, b ∈ x.ballots) → acc.Nodup →
        (encList encBits (l.foldl (fun acc j ↦
          let b := x.ballots.getD j []
          if acc.any (fun b' ↦ b' == b) then acc else acc ++ [b]) acc)).length ≤
          (encList encBits x.ballots).length := by
      have hinv_l : ∀ (l : List ℕ) (acc : List (List Bool)),
          (∀ j ∈ l, j < x.ballots.length) →
          (∀ b ∈ acc, b ∈ x.ballots) → acc.Nodup →
          let res := l.foldl (fun acc j ↦
            let b := x.ballots.getD j []
            if acc.any (fun b' ↦ b' == b) then acc else acc ++ [b]) acc
          (∀ b ∈ res, b ∈ x.ballots) ∧ res.Nodup := by
        intro l
        induction l with
        | nil => intro acc _ h1 h2; exact ⟨h1, h2⟩
        | cons j t ih =>
          intro acc hlt h1 h2
          simp only [List.foldl_cons]
          have hj : j < x.ballots.length := hlt j List.mem_cons_self
          have ht : ∀ r ∈ t, r < x.ballots.length := fun r hr ↦ hlt r (List.mem_cons_of_mem _ hr)
          split_ifs with hany
          · exact ih acc ht h1 h2
          · apply ih _ ht
            · intro b hb
              rcases List.mem_append.mp hb with ha | hs
              · exact h1 b ha
              · rw [List.mem_singleton.mp hs]
                have hgj : x.ballots.getD j [] = x.ballots[j] := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
                rw [hgj]; exact List.getElem_mem hj
            · rw [List.nodup_append]
              refine ⟨h2, List.nodup_singleton _, fun b hb b' hs hEq ↦ ?_⟩
              rw [List.mem_singleton.mp hs] at hEq
              exact hany (List.any_eq_true.mpr ⟨b, hb, by rw [hEq]; simp⟩)
      intro l acc hlt h1 h2
      obtain ⟨hsub_m, hnd_m⟩ := hinv_l l acc hlt h1 h2
      have hlen_nd : ∀ (u v : List (List Bool)), u.Nodup → (∀ b ∈ u, b ∈ v) →
          (encList encBits u).length ≤ (encList encBits v).length := by
        intro u
        induction u with
        | nil => intro v _ _; simp [encList_nil]
        | cons a u ih =>
          intro v hnd hsub
          have ha : a ∈ v := hsub a List.mem_cons_self
          have hnd_u : u.Nodup := (List.nodup_cons.mp hnd).2
          have ha_not : a ∉ u := (List.nodup_cons.mp hnd).1
          have hsub_erase : ∀ b ∈ u, b ∈ v.erase a := fun b hb ↦ by
            have hne : b ≠ a := fun hEq ↦ ha_not (hEq ▸ hb)
            exact (List.mem_erase_of_ne hne).mpr (hsub b (List.mem_cons_of_mem _ hb))
          have hih := ih (v.erase a) hnd_u hsub_erase
          have hperm := encList_length_perm encBits _ _ (List.perm_cons_erase ha)
          rw [hperm, encList_cons, encList_cons, List.length_append, List.length_append]
          omega
      exact hlen_nd _ x.ballots hnd_m hsub_m
    exact hbound ((List.range x.ballots.length).take i) []
      (fun j hj ↦ List.mem_range.mp (List.mem_of_mem_take hj)) (fun _ h ↦ by cases h)
      List.nodup_nil
  refine mapWithInput hDist ?_
  refine countPWithInput (hB.comp (fst encEncodedElection encBits)) ?_
  exact ComputableInPolyTime.beq (snd (encPair encEncodedElection encBits) encBits)
    ((snd encEncodedElection encBits).comp (fst (encPair encEncodedElection encBits) encBits))

/-- Polynomial-time computability of `computePartyListAlphaJR` on `EncodedElection`. -/
theorem computableInPolyTime_computePartyListAlphaJR :
    ComputableInPolyTime computePartyListAlphaJR encEncodedElection encRat := by
  have hSizes := computableInPolyTime_extractPartySizes
  have hM := encEncodedElection_numCandidates_polyTime id'
  have hK_bin := encEncodedElection_k_polyTime id'
  have hK := binary_min_unary' hM hK_bin
  have hN := (length_list encBits).comp (encEncodedElection_ballots_polyTime id')
  have hFind : ComputableInPolyTime
      (fun x : EncodedElection ↦
        (extractPartySizes x).find? (fun y ↦
          decide ((extractPartySizes x).countP (fun z ↦ decide (y < z)) ≤
            min x.numCandidates x.k) &&
          decide (min x.numCandidates x.k <
            (extractPartySizes x).countP (fun z ↦ decide (y ≤ z)))))
      encEncodedElection (encOption encUnary) := by
    refine findWithInput hSizes ?_
    have hgt : ComputableInPolyTime
        (fun p : EncodedElection × ℕ ↦
          (extractPartySizes p.1).countP (fun z ↦ decide (p.2 < z)))
        (encPair encEncodedElection encUnary) encUnary := by
      refine countPWithInput (hSizes.comp (fst encEncodedElection encUnary)) ?_
      exact unary_lt' ((snd encEncodedElection encUnary).comp
        (fst (encPair encEncodedElection encUnary) encUnary))
        (snd (encPair encEncodedElection encUnary) encUnary)
    have hge : ComputableInPolyTime
        (fun p : EncodedElection × ℕ ↦
          (extractPartySizes p.1).countP (fun z ↦ decide (p.2 ≤ z)))
        (encPair encEncodedElection encUnary) encUnary := by
      refine countPWithInput (hSizes.comp (fst encEncodedElection encUnary)) ?_
      exact unary_le' ((snd encEncodedElection encUnary).comp
        (fst (encPair encEncodedElection encUnary) encUnary))
        (snd (encPair encEncodedElection encUnary) encUnary)
    exact bool_and' (unary_le' hgt (hK.comp (fst encEncodedElection encUnary)))
      (unary_lt' (hK.comp (fst encEncodedElection encUnary)) hge)
  have hS : ComputableInPolyTime
      (fun x : EncodedElection ↦
        ((extractPartySizes x).find? (fun y ↦
          decide ((extractPartySizes x).countP (fun z ↦ decide (y < z)) ≤
            min x.numCandidates x.k) &&
          decide (min x.numCandidates x.k <
            (extractPartySizes x).countP (fun z ↦ decide (y ≤ z))))).getD 0)
      encEncodedElection encUnary := optionGetDWithInput hFind (const 0)
  have hQ : ComputableInPolyTime
      (fun x : EncodedElection ↦
        (((min x.numCandidates x.k : ℕ) : ℚ) / (x.ballots.length : ℚ)))
      encEncodedElection encRat :=
    rat_div' (rat_natCast.comp (unary_to_binary.comp hK))
      (rat_natCast.comp (unary_to_binary.comp hN))
  exact (rat_mul' (rat_natCast.comp (unary_to_binary.comp hS)) hQ).of_enc_eq fun x ↦
    congrArg encRat (by
      dsimp only [computePartyListAlphaJR, Function.comp_def, id_eq])

private theorem extractPartySizes_spec (x : EncodedElection) (hx : x.WellFormed) :
    ∃ (partyList : List (Finset (Fin x.numCandidates))),
      partyList.Nodup ∧
      (∀ p, p ∈ partyList ↔ p ∈ partySet (x.toElection hx)) ∧
      extractPartySizes x = partyList.map (partySupport (x.toElection hx)) := by
  let E := x.toElection hx
  let distinctB : List (List Bool) :=
    (List.range x.ballots.length).foldl (fun acc i ↦
      let b := x.ballots.getD i []
      if acc.any (fun b' ↦ b' == b) then acc else acc ++ [b]) []
  have hdist_spec : (∀ b, b ∈ distinctB ↔ b ∈ x.ballots) ∧ distinctB.Nodup := by
    have hinv : ∀ (l : List ℕ) (acc : List (List Bool)),
        (∀ j ∈ l, j < x.ballots.length) → acc.Nodup →
        let res := l.foldl (fun acc i ↦
          let b := x.ballots.getD i []
          if acc.any (fun b' ↦ b' == b) then acc else acc ++ [b]) acc
        (∀ b, b ∈ res ↔ b ∈ acc ∨ ∃ j ∈ l, x.ballots.getD j [] = b) ∧ res.Nodup := by
      intro l
      induction l with
      | nil => intro acc _ hnd; exact ⟨fun _ ↦ by simp, hnd⟩
      | cons j t ih =>
        intro acc hlt hnd
        simp only [List.foldl_cons]
        have hj := hlt j List.mem_cons_self
        have ht : ∀ r ∈ t, r < x.ballots.length := fun r hr ↦ hlt r (List.mem_cons_of_mem _ hr)
        split_ifs with hany
        · obtain ⟨b', hb', hbeq⟩ := List.any_eq_true.mp hany
          have hb_eq : b' = x.ballots.getD j [] := by simpa using hbeq
          obtain ⟨hmem_ih, hnd_ih⟩ := ih acc ht hnd
          refine ⟨fun b ↦ ?_, hnd_ih⟩
          rw [hmem_ih]
          constructor
          · rintro (h | ⟨r, hr, hr_eq⟩)
            · exact Or.inl h
            · exact Or.inr ⟨r, List.mem_cons_of_mem _ hr, hr_eq⟩
          · rintro (h | ⟨r, hr, hr_eq⟩)
            · exact Or.inl h
            · rcases List.mem_cons.mp hr with rfl | hrt
              · exact Or.inl (hr_eq ▸ hb_eq ▸ hb')
              · exact Or.inr ⟨r, hrt, hr_eq⟩
        · have hnd' : (acc ++ [x.ballots.getD j []]).Nodup := by
            rw [List.nodup_append]
            refine ⟨hnd, List.nodup_singleton _, fun b hb b' hs hEq ↦ ?_⟩
            rw [List.mem_singleton.mp hs] at hEq
            exact hany (List.any_eq_true.mpr ⟨b, hb, by rw [hEq]; simp⟩)
          obtain ⟨hmem_ih, hnd_ih⟩ := ih _ ht hnd'
          refine ⟨fun b ↦ ?_, hnd_ih⟩
          rw [hmem_ih]
          simp only [List.mem_append, List.mem_cons, exists_eq_or_imp]
          tauto
    obtain ⟨hm, hnd⟩ := hinv (List.range x.ballots.length) [] (fun _ h ↦ List.mem_range.mp h)
      List.nodup_nil
    refine ⟨fun b ↦ ?_, hnd⟩
    rw [hm]
    simp only [List.not_mem_nil, false_or, List.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hgj : x.ballots.getD j [] = x.ballots[j] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      rw [hgj]; exact List.getElem_mem hj
    · intro hb
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
      exact ⟨j, hj, by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]⟩
  let ballotToParty (b : List Bool) : Finset (Fin x.numCandidates) :=
    Finset.univ.filter (fun c ↦ b.getD c.val false = true)
  have hbtp_approvals : ∀ v : Fin x.ballots.length,
      E.approvals v = ballotToParty (x.ballots.getD v.val []) := fun v ↦ by
    ext c; simp [E, ballotToParty, mem_toElection_approvals_iff]
  have hbtp_inj : ∀ b₁ ∈ x.ballots, ∀ b₂ ∈ x.ballots,
      ballotToParty b₁ = ballotToParty b₂ → b₁ = b₂ := by
    intro b₁ hb₁ b₂ hb₂ hEq
    apply List.ext_getElem (by rw [hx.ballot_length hb₁, hx.ballot_length hb₂])
    intro i hi₁ hi₂
    have him : i < x.numCandidates := by rw [← hx.ballot_length hb₁]; exact hi₁
    have hmem_iff := Finset.ext_iff.mp hEq ⟨i, him⟩
    simp only [ballotToParty, Finset.mem_filter, Finset.mem_univ, true_and,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
      Option.getD_some] at hmem_iff
    cases h1 : b₁[i] <;> cases h2 : b₂[i] <;> simp_all
  let partyList := distinctB.map ballotToParty
  have hpl_nd : partyList.Nodup :=
    List.Nodup.map_on (fun b₁ hb₁ b₂ hb₂ hEq ↦
      hbtp_inj b₁ ((hdist_spec.1 b₁).mp hb₁) b₂ ((hdist_spec.1 b₂).mp hb₂) hEq) hdist_spec.2
  have hpl_mem : ∀ p, p ∈ partyList ↔ p ∈ partySet E := by
    intro p
    simp only [partyList, List.mem_map, mem_partySet_iff]
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hdist_spec.1 b).mp hb)
      exact ⟨⟨i, hi⟩, by
        rw [hbtp_approvals, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
          Option.getD_some]⟩
    · rintro ⟨v, rfl⟩
      refine ⟨x.ballots.getD v.val [], (hdist_spec.1 _).mpr ?_, (hbtp_approvals v).symm⟩
      have hgv : x.ballots.getD v.val [] = x.ballots[v.val] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem v.isLt, Option.getD_some]
      rw [hgv]; exact List.getElem_mem v.isLt
  refine ⟨partyList, hpl_nd, hpl_mem, ?_⟩
  dsimp only [extractPartySizes, partyList]
  rw [List.map_map]
  refine List.map_congr_left fun b hb ↦ ?_
  dsimp only [Function.comp_def]
  rw [list_countP_eq_range_local _ _ []]
  symm
  rw [partySupport_eq_card_of_iff (q := fun v ↦ (x.ballots.getD v.val [] == b) = true) fun v ↦ ?_]
  · exact card_filter_fin_eq_countP_range_iff _ _ fun _ ↦ Iff.rfl
  · rw [hbtp_approvals v]
    simp only [beq_iff_eq]
    constructor
    · intro hEq
      have hv_mem : x.ballots.getD v.val [] ∈ x.ballots := by
        have hgv : x.ballots.getD v.val [] = x.ballots[v.val] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem v.isLt, Option.getD_some]
        rw [hgv]; exact List.getElem_mem v.isLt
      exact hbtp_inj _ hv_mem b ((hdist_spec.1 b).mp hb) hEq
    · intro h; rw [h]

/-- Exactness of `computePartyListAlphaJR` on well-formed party-list instances. -/
theorem computePartyListAlphaJR_eq (x : EncodedElection) (hx : x.WellFormed)
    (hPL : (x.toElection hx).IsPartyListInstance) :
    (computePartyListAlphaJR x : ℝ) = (x.toElection hx).optAlphaJR := by
  let E := x.toElection hx
  obtain ⟨partyList, hpl_nd, hpl_mem, hsizes_eq⟩ := extractPartySizes_spec x hx
  rw [← theorem_party_domain_jr hPL partyList hpl_nd hpl_mem]
  have hk_min : min x.numCandidates x.k = x.k := Nat.min_eq_right hx.k_le
  have hE_size : E.size = x.k := x.toElection_size hx
  dsimp only [computePartyListAlphaJR, partyListSelectJR]
  rw [hsizes_eq, hk_min, hE_size, Fintype.card_fin]
  set sizes := partyList.map (partySupport E)
  let r : ℕ → ℕ → Prop := fun a b ↦ b ≤ a
  have : Std.Total r := ⟨fun a b ↦ le_total b a⟩
  have : IsTrans ℕ r := ⟨fun _ _ _ h1 h2 ↦ le_trans h2 h1⟩
  have horacle : ∀ a b, descOracle (.le a b) = decide (r a b) := fun _ _ ↦ rfl
  have hsel_eq : (sizes.find? (fun y ↦
      decide (sizes.countP (fun z ↦ decide (y < z)) ≤ x.k) &&
        decide (x.k < sizes.countP (fun z ↦ decide (y ≤ z))))).getD 0 =
      ((Cslib.Query.select x.k sizes).eval descOracle).getD 0 := by
    by_cases hlt : x.k < sizes.length
    · obtain ⟨y, hy, hos⟩ := Cslib.Query.select_isOrderStatistic r descOracle horacle hlt
      rw [hy, Option.getD_some]
      have hy_pred : (decide (sizes.countP (fun z ↦ decide (y < z)) ≤ x.k) &&
          decide (x.k < sizes.countP (fun z ↦ decide (y ≤ z)))) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by simpa [r, not_le] using hos.countP_lt_le, by simpa [r] using hos.lt_countP_le⟩
      cases hf : sizes.find? (fun y' ↦
          decide (sizes.countP (fun z ↦ decide (y' < z)) ≤ x.k) &&
            decide (x.k < sizes.countP (fun z ↦ decide (y' ≤ z)))) with
      | none =>
        exfalso; exact (List.find?_eq_none.mp hf y hos.mem) hy_pred
      | some y' =>
        simp only [Option.getD_some]
        have hp' := List.find?_some hf
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp'
        by_contra hne
        rcases lt_or_gt_of_ne hne with h1 | h2
        · have hsub : sizes.countP (fun z ↦ decide (y ≤ z)) ≤
              sizes.countP (fun z ↦ decide (y' < z)) :=
            List.countP_mono_left fun z hz ↦ by simp only [decide_eq_true_eq] at hz ⊢; omega
          have := hos.lt_countP_le
          simp only [r] at this; omega
        · have hsub : sizes.countP (fun z ↦ decide (y' ≤ z)) ≤
              sizes.countP (fun z ↦ decide (y < z)) :=
            List.countP_mono_left fun z hz ↦ by simp only [decide_eq_true_eq] at hz ⊢; omega
          have := hos.countP_lt_le
          simp only [r, not_le] at this; omega
    · rw [Cslib.Query.eval_select_eq_none r descOracle horacle (not_lt.mp hlt), Option.getD_none]
      cases hf : sizes.find? (fun y' ↦
          decide (sizes.countP (fun z ↦ decide (y' < z)) ≤ x.k) &&
            decide (x.k < sizes.countP (fun z ↦ decide (y' ≤ z)))) with
      | none => rfl
      | some y' =>
        exfalso
        have hp' := List.find?_some hf
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp'
        have := List.countP_le_length (p := fun z ↦ decide (y' ≤ z)) (l := sizes)
        omega
  rw [hsel_eq]

/-- Exactness of `computePartyListAlphaEJRPlus` on well-formed party-list instances. -/
theorem computePartyListAlphaEJRPlus_eq (x : EncodedElection) (hx : x.WellFormed)
    (hPL : (x.toElection hx).IsPartyListInstance) :
    (computePartyListAlphaEJRPlus x : ℝ) = (x.toElection hx).optAlphaEJRPlus ∧
    (x.toElection hx).optAlphaEJRPlus = (x.toElection hx).optAlphaEJR := by
  refine ⟨?_, partyList_optAlphaEJRPlus_eq_ejr hPL⟩
  let E := x.toElection hx
  obtain ⟨partyList, hpl_nd, hpl_mem, hsizes_eq⟩ := extractPartySizes_spec x hx
  have hk_min : min x.numCandidates x.k = x.k := Nat.min_eq_right hx.k_le
  have hE_size : E.size = x.k := x.toElection_size hx
  dsimp only [computePartyListAlphaEJRPlus]
  rw [hsizes_eq, hk_min]
  set sizes := partyList.map (partySupport E)
  set k := x.k
  let step : List (ℕ × ℕ) → List (ℕ × ℕ) := fun st ↦
    let bestIdx := (List.range st.length).foldl (fun best i ↦
      let ei := st.getD i (0, 0)
      let eb := st.getD best (0, 0)
      if decide ((if eb.2 < k then eb.1 else 0) * (ei.2 + 1) <
          (if ei.2 < k then ei.1 else 0) * (eb.2 + 1))
      then i else best) 0
    (List.range st.length).map (fun i ↦
      let e := st.getD i (0, 0)
      if i == bestIdx then (e.1, e.2 + 1) else e)
  -- List-state invariant matching `partyList_dhondt_optimality_of_inv`.
  let Inv (t : ℕ) (st : List (ℕ × ℕ)) : Prop :=
    st.length = sizes.length ∧
    (∀ i, i < sizes.length → (st.getD i (0, 0)).1 = sizes.getD i 0) ∧
    (st.map Prod.snd).sum = t ∧
    (∀ i, i < sizes.length → 0 < (st.getD i (0, 0)).2 → ∀ j, j < sizes.length →
      dhondtScore k (0, (st.getD j (0, 0)).1, (st.getD j (0, 0)).2) ≤
        ((st.getD i (0, 0)).1 : ℚ) / ((st.getD i (0, 0)).2 : ℚ))
  have hne_sz : 0 < sizes.length := by
    obtain ⟨v₀⟩ := E.voters_nonempty
    have hp : E.approvals v₀ ∈ partyList :=
      (hpl_mem _).mpr (Finset.mem_image_of_mem _ (Finset.mem_univ v₀))
    simpa [sizes] using List.length_pos_of_mem hp
  have hstep_inv : ∀ t st, t < k → Inv t st → Inv (t + 1) (step st) := by
    intro t st htk ⟨hlen, hfst, hsum, hopt⟩
    set bestIdx := (List.range st.length).foldl (fun best i ↦
      let ei := st.getD i (0, 0)
      let eb := st.getD best (0, 0)
      if decide ((if eb.2 < k then eb.1 else 0) * (ei.2 + 1) <
          (if ei.2 < k then ei.1 else 0) * (eb.2 + 1))
      then i else best) 0
    -- Prove `bestIdx < st.length` and `bestIdx` maximizes `dhondtScore`.
    have hbest_spec : ∀ (l : List ℕ) (b₀ : ℕ), b₀ < st.length →
        (∀ j ∈ l, j < st.length) →
        let b := l.foldl (fun best i ↦
          let ei := st.getD i (0, 0)
          let eb := st.getD best (0, 0)
          if decide ((if eb.2 < k then eb.1 else 0) * (ei.2 + 1) <
              (if ei.2 < k then ei.1 else 0) * (eb.2 + 1))
          then i else best) b₀
        b < st.length ∧
        dhondtScore k (0, (st.getD b₀ (0, 0)).1, (st.getD b₀ (0, 0)).2) ≤
          dhondtScore k (0, (st.getD b (0, 0)).1, (st.getD b (0, 0)).2) ∧
        (∀ j ∈ l, dhondtScore k (0, (st.getD j (0, 0)).1, (st.getD j (0, 0)).2) ≤
          dhondtScore k (0, (st.getD b (0, 0)).1, (st.getD b (0, 0)).2)) := by
      intro l
      induction l with
      | nil => intro b₀ hb₀ _; exact ⟨hb₀, le_rfl, fun _ h ↦ by cases h⟩
      | cons i tl ih =>
        intro b₀ hb₀ hlt
        simp only [List.foldl_cons]
        have hi : i < st.length := hlt i List.mem_cons_self
        have htl : ∀ j ∈ tl, j < st.length := fun j hj ↦ hlt j (List.mem_cons_of_mem _ hj)
        set ei := st.getD i (0, 0)
        set eb := st.getD b₀ (0, 0)
        have hcmp : dhondtScore k (0, eb.1, eb.2) < dhondtScore k (0, ei.1, ei.2) ↔
            (if eb.2 < k then eb.1 else 0) * (ei.2 + 1) <
              (if ei.2 < k then ei.1 else 0) * (eb.2 + 1) :=
          dhondtScore_lt_iff k 0 eb.1 eb.2 0 ei.1 ei.2
        by_cases hlt_sc : (if eb.2 < k then eb.1 else 0) * (ei.2 + 1) <
            (if ei.2 < k then ei.1 else 0) * (eb.2 + 1)
        · simp only [hlt_sc, decide_true, ↓reduceIte]
          obtain ⟨hb, hge_i, hall⟩ := ih i hi htl
          have hlt_q : dhondtScore k (0, eb.1, eb.2) < dhondtScore k (0, ei.1, ei.2) :=
            hcmp.mpr hlt_sc
          refine ⟨hb, le_trans (le_of_lt hlt_q) hge_i, fun j hj ↦ ?_⟩
          rcases List.mem_cons.mp hj with rfl | hjt
          · exact hge_i
          · exact hall j hjt
        · simp only [hlt_sc, decide_false, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hb, hge_b, hall⟩ := ih b₀ hb₀ htl
          have hle_q : dhondtScore k (0, ei.1, ei.2) ≤ dhondtScore k (0, eb.1, eb.2) :=
            not_lt.mp (fun h ↦ hlt_sc (hcmp.mp h))
          refine ⟨hb, hge_b, fun j hj ↦ ?_⟩
          rcases List.mem_cons.mp hj with rfl | hjt
          · exact le_trans hle_q hge_b
          · exact hall j hjt
    obtain ⟨hb_lt, _, hb_max⟩ := hbest_spec (List.range st.length) 0 (by omega)
      (fun _ h ↦ List.mem_range.mp h)
    have hstep_get : ∀ i < st.length, (step st).getD i (0, 0) =
        if i = bestIdx then ((st.getD i (0, 0)).1, (st.getD i (0, 0)).2 + 1)
        else st.getD i (0, 0) := by
      intro i hi
      dsimp only [step]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
        Option.getD_some]
      change (if (i == bestIdx) = true then ((st.getD i (0, 0)).1, (st.getD i (0, 0)).2 + 1)
        else st.getD i (0, 0)) = _
      simp only [beq_iff_eq]
    have hsum_step : ((step st).map Prod.snd).sum = (st.map Prod.snd).sum + 1 := by
      have h1 : ((step st).map Prod.snd).sum =
          ((List.range st.length).map (fun i ↦
            if i = bestIdx then (st.getD i (0, 0)).2 + 1 else (st.getD i (0, 0)).2)).sum := by
        dsimp only [step]; rw [List.map_map]; congr 1
        refine List.map_congr_left fun i _ ↦ ?_
        change (if (i == bestIdx) = true then ((st.getD i (0, 0)).1, (st.getD i (0, 0)).2 + 1)
          else st.getD i (0, 0)).2 = _
        simp only [beq_iff_eq]; split_ifs <;> rfl
      have h2 : (st.map Prod.snd).sum =
          ((List.range st.length).map (fun i ↦ (st.getD i (0, 0)).2)).sum := by
        have hEq : st = (List.range st.length).map (fun i ↦ st.getD i (0, 0)) := by
          apply List.ext_getElem (by simp)
          intro i hi₁ hi₂
          rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hi₁, Option.getD_some]
        conv_lhs => rw [hEq]
        rw [List.map_map]; rfl
      rw [h1, h2]
      have hsplit : ∀ (l : List ℕ) (target : ℕ), l.Nodup → target ∈ l →
          (l.map (fun i ↦ if i = target then (st.getD i (0, 0)).2 + 1
            else (st.getD i (0, 0)).2)).sum =
          (l.map (fun i ↦ (st.getD i (0, 0)).2)).sum + 1 := by
        intro l target hnd hm
        induction l with
        | nil => cases hm
        | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hm with rfl | hmt
          · have hnot : ∀ j ∈ tl, j ≠ target := fun j hj hEq ↦
              (List.nodup_cons.mp hnd).1 (hEq ▸ hj)
            have htl_eq : tl.map (fun i ↦ if i = target then (st.getD i (0, 0)).2 + 1
                else (st.getD i (0, 0)).2) = tl.map (fun i ↦ (st.getD i (0, 0)).2) :=
              List.map_congr_left fun j hj ↦ by simp only [hnot j hj, ↓reduceIte]
            simp only [↓reduceIte, htl_eq]; omega
          · have hne : a ≠ target := fun hEq ↦ (List.nodup_cons.mp hnd).1 (hEq ▸ hmt)
            simp only [hne, ↓reduceIte, ih (List.nodup_cons.mp hnd).2 hmt]; omega
      exact hsplit (List.range st.length) bestIdx List.nodup_range (List.mem_range.mpr hb_lt)
    have hbest_w_lt : (st.getD bestIdx (0, 0)).2 < k := by
      have hw_le : (st.getD bestIdx (0, 0)).2 ≤ (st.map Prod.snd).sum := by
        have hmem_b : st.getD bestIdx (0, 0) ∈ st := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb_lt, Option.getD_some]
          exact List.getElem_mem hb_lt
        exact List.le_sum_of_mem (List.mem_map.mpr ⟨_, hmem_b, rfl⟩)
      omega
    refine ⟨by dsimp [step]; simp [hlen], fun i hi ↦ ?_, by rw [hsum_step, hsum], ?_⟩
    · rw [hstep_get i (hlen ▸ hi)]; split_ifs <;> exact hfst i hi
    · intro i hi hpos j hj
      rw [hstep_get i (hlen ▸ hi)] at hpos ⊢
      rw [hstep_get j (hlen ▸ hj)]
      have hsc_step : dhondtScore k (0, (st.getD bestIdx (0, 0)).1,
          (st.getD bestIdx (0, 0)).2 + 1) ≤
          ((st.getD bestIdx (0, 0)).1 : ℚ) / (((st.getD bestIdx (0, 0)).2 + 1 : ℕ) : ℚ) :=
        dhondtScore_succ_le k 0 _ _
      by_cases h1 : i = bestIdx <;> by_cases h2 : j = bestIdx
      · subst h1; subst h2; simp only [↓reduceIte]; exact hsc_step
      · subst h1; simp only [↓reduceIte, h2]
        have hdom := hb_max j (List.mem_range.mpr (hlen ▸ hj))
        change dhondtScore k (0, (st.getD j (0, 0)).1, (st.getD j (0, 0)).2) ≤
          dhondtScore k (0, (st.getD bestIdx (0, 0)).1, (st.getD bestIdx (0, 0)).2) at hdom
        rwa [dhondtScore_of_lt hbest_w_lt] at hdom
      · subst h2; simp only [h1, ↓reduceIte] at hpos ⊢
        have hdom := hopt i hi hpos bestIdx (hlen ▸ hb_lt)
        change dhondtScore k (0, (st.getD bestIdx (0, 0)).1, (st.getD bestIdx (0, 0)).2) ≤
          ((st.getD i (0, 0)).1 : ℚ) / ((st.getD i (0, 0)).2 : ℚ) at hdom
        rw [dhondtScore_of_lt hbest_w_lt] at hdom
        exact le_trans hsc_step hdom
      · simp only [h1, h2, ↓reduceIte] at hpos ⊢
        exact hopt i hi hpos j hj
  have hinv_k : Inv k (step^[k] (sizes.map (fun s ↦ (s, 0)))) := by
    have hgen : ∀ t ≤ k, Inv t (step^[t] (sizes.map (fun s ↦ (s, 0)))) := by
      intro t
      induction t with
      | zero =>
        intro _
        dsimp only [Inv, Function.iterate_zero_apply]
        refine ⟨by simp, fun i hi ↦ ?_, ?_, fun i hi hpos ↦ ?_⟩
        · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
            Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hi, Option.getD_some]
        · simp [List.map_map, Function.comp_def]
        · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
            Option.map_some, Option.getD_some] at hpos
          omega
      | succ t ih =>
        intro htk
        rw [Function.iterate_succ_apply']
        exact hstep_inv t _ (by omega) (ih (by omega))
    exact hgen k le_rfl
  set finalSt := step^[k] (sizes.map (fun s ↦ (s, 0)))
  rcases hinv_k with ⟨hlen_f, hfst_f, hsum_f, hopt_f⟩
  -- Foldl maximum property.
  let scOf (e : ℕ × ℕ) : ℚ := ((if e.2 < k then e.1 else 0 : ℕ) : ℚ) / ((e.2 + 1 : ℕ) : ℚ)
  have hfold_spec : ∀ (l : List (ℕ × ℕ)) (a₀ : ℚ),
      let res := l.foldl (fun acc e ↦ if acc ≤ scOf e then scOf e else acc) a₀
      a₀ ≤ res ∧ (∀ e ∈ l, scOf e ≤ res) ∧ (res = a₀ ∨ ∃ e ∈ l, scOf e = res) := by
    intro l
    induction l with
    | nil =>
      intro a₀; simp only [List.foldl_nil]; exact ⟨le_rfl, (fun _ h ↦ by cases h), Or.inl trivial⟩
    | cons e tl ih =>
      intro a₀
      simp only [List.foldl_cons]
      split_ifs with hle
      · obtain ⟨h1, h2, h3⟩ := ih (scOf e)
        refine ⟨le_trans hle h1, fun y hy ↦ ?_, ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hyt
          · exact h1
          · exact h2 y hyt
        · rcases h3 with hEq | ⟨y, hyt, hEq⟩
          · exact Or.inr ⟨e, List.mem_cons_self, hEq.symm⟩
          · exact Or.inr ⟨y, List.mem_cons_of_mem _ hyt, hEq⟩
      · obtain ⟨h1, h2, h3⟩ := ih a₀
        refine ⟨h1, fun y hy ↦ ?_, ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hyt
          · exact le_trans (le_of_not_ge hle) h1
          · exact h2 y hyt
        · rcases h3 with hEq | ⟨y, hyt, hEq⟩
          · exact Or.inl hEq
          · exact Or.inr ⟨y, List.mem_cons_of_mem _ hyt, hEq⟩
  obtain ⟨_, hbest_ge_l, hbest_att_l⟩ := hfold_spec finalSt 0
  set bestScore := finalSt.foldl (fun acc e ↦ if acc ≤ scOf e then scOf e else acc) 0
  let w (p : Finset (Fin x.numCandidates)) : ℕ :=
    (finalSt.getD (partyList.idxOf p) (0, 0)).2
  have hfst_p : ∀ p ∈ partySet E,
      (finalSt.getD (partyList.idxOf p) (0, 0)).1 = partySupport E p := by
    intro p hp
    have hi : partyList.idxOf p < sizes.length := by
      simpa [sizes] using List.idxOf_lt_length_iff.mpr ((hpl_mem p).mpr hp)
    rw [hfst_f _ hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    simp [sizes, List.getElem_idxOf]
  have hsum_w : ∑ p ∈ partySet E, w p = E.size := by
    rw [hE_size, ← hsum_f]
    have hnd_r : (List.range finalSt.length).Nodup := List.nodup_range
    have hmap_sum : (finalSt.map Prod.snd).sum =
        ∑ i ∈ (List.range finalSt.length).toFinset, (finalSt.getD i (0, 0)).2 := by
      rw [List.sum_toFinset _ hnd_r]
      have hEq : finalSt = (List.range finalSt.length).map (fun i ↦ finalSt.getD i (0, 0)) := by
        apply List.ext_getElem (by simp)
        intro i hi₁ hi₂
        rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi₁, Option.getD_some]
      conv_lhs => rw [hEq]
      rw [List.map_map]; rfl
    rw [hmap_sum]
    refine Finset.sum_bij (fun p _ ↦ partyList.idxOf p)
      (fun p hp ↦ List.mem_toFinset.mpr (List.mem_range.mpr
        (by rw [hlen_f]; simpa [sizes] using List.idxOf_lt_length_iff.mpr ((hpl_mem p).mpr hp))))
      (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
    · have hl1 := List.idxOf_lt_length_iff.mpr ((hpl_mem p₁).mpr hp₁)
      have hl2 := List.idxOf_lt_length_iff.mpr ((hpl_mem p₂).mpr hp₂)
      rw [← List.getElem_idxOf hl1, ← List.getElem_idxOf hl2]; simp [hEq]
    · have hi_lt : i < partyList.length := by
        have := List.mem_range.mp (List.mem_toFinset.mp hi); simpa [sizes, hlen_f] using this
      exact ⟨partyList[i], (hpl_mem _).mp (List.getElem_mem hi_lt),
        List.Nodup.idxOf_getElem hpl_nd i hi_lt⟩
  have hopt_w : ∀ p ∈ partySet E, 0 < w p → ∀ q ∈ partySet E,
      dhondtScore E.size (0, partySupport E q, w q) ≤ (partySupport E p : ℚ) / (w p : ℚ) := by
    intro p hp hpos q hq
    have hi : partyList.idxOf p < sizes.length := by
      simpa [sizes] using List.idxOf_lt_length_iff.mpr ((hpl_mem p).mpr hp)
    have hj : partyList.idxOf q < sizes.length := by
      simpa [sizes] using List.idxOf_lt_length_iff.mpr ((hpl_mem q).mpr hq)
    have h1 := hopt_f _ hi hpos _ hj
    rw [hfst_p p hp, hfst_p q hq] at h1
    rw [hE_size]
    exact h1
  have hbest_ge_w : ∀ p ∈ partySet E,
      dhondtScore E.size (0, partySupport E p, w p) ≤ bestScore := by
    intro p hp
    have hi : partyList.idxOf p < finalSt.length := by
      rw [hlen_f]; simpa [sizes] using List.idxOf_lt_length_iff.mpr ((hpl_mem p).mpr hp)
    have hmem_e : finalSt.getD (partyList.idxOf p) (0, 0) ∈ finalSt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    have hle := hbest_ge_l _ hmem_e
    dsimp only [scOf, w] at hle ⊢
    rw [hE_size, ← hfst_p p hp]
    by_cases hlt : (finalSt.getD (partyList.idxOf p) (0, 0)).2 < k
    · rw [dhondtScore_of_lt hlt]
      simp only [hlt, ↓reduceIte] at hle; exact hle
    · rw [dhondtScore_of_ge (Nat.not_lt.mp hlt)]
      simp only [hlt, ↓reduceIte, Nat.cast_zero, zero_div] at hle; exact hle
  have hbest_att_w : bestScore = 0 ∨
      ∃ p ∈ partySet E, dhondtScore E.size (0, partySupport E p, w p) = bestScore := by
    rcases hbest_att_l with h0 | ⟨e, he, hEq⟩
    · exact Or.inl h0
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
      have hi_pl : i < partyList.length := by simpa [sizes, hlen_f] using hi
      let p := partyList[i]
      have hp : p ∈ partySet E := (hpl_mem p).mp (List.getElem_mem hi_pl)
      refine Or.inr ⟨p, hp, ?_⟩
      have hidx : partyList.idxOf p = i := List.Nodup.idxOf_getElem hpl_nd i hi_pl
      have hget : finalSt.getD i (0, 0) = finalSt[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      have hsup : (finalSt[i]).1 = partySupport E p := by
        have := hfst_p p hp; rwa [hidx, hget] at this
      have hwp : w p = (finalSt[i]).2 := by dsimp only [w]; rw [hidx, hget]
      rw [← hEq, hE_size, hwp, ← hsup]
      dsimp only [scOf]
      by_cases hlt : (finalSt[i]).2 < k
      · rw [dhondtScore_of_lt hlt]; simp [hlt]
      · rw [dhondtScore_of_ge (Nat.not_lt.mp hlt)]; simp [hlt]
  have hmain := partyList_dhondt_optimality_of_inv hPL w hsum_w hopt_w bestScore hbest_ge_w
    hbest_att_w
  rw [hmain, hE_size, Fintype.card_fin]
  push_cast; rfl

/-- Polynomial-time computability of `computePartyListAlphaEJRPlus` on `EncodedElection`. -/
theorem computableInPolyTime_computePartyListAlphaEJRPlus :
    ComputableInPolyTime computePartyListAlphaEJRPlus encEncodedElection encRat := by
  have hSizes := computableInPolyTime_extractPartySizes
  have hM := encEncodedElection_numCandidates_polyTime id'
  have hK_bin := encEncodedElection_k_polyTime id'
  have hK := binary_min_unary' hM hK_bin
  have hN := (length_list encBits).comp (encEncodedElection_ballots_polyTime id')
  let encPairU := encPair encUnary encUnary
  let encState := encList encPairU
  have hInit : ComputableInPolyTime
      (fun x : EncodedElection ↦ (extractPartySizes x).map (fun s ↦ (s, 0)))
      encEncodedElection encState :=
    mapWithInput hSizes
      (ComputableInPolyTime.pair (enc₁ := encUnary) (enc₂ := encUnary) (snd _ _) (const 0))
  -- Step function `(k, st) ↦ step k st` is computable in polynomial time.
  let stepFn : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) := fun k st ↦
    let bestIdx := (List.range st.length).foldl (fun best i ↦
      let ei := st.getD i (0, 0)
      let eb := st.getD best (0, 0)
      if decide ((if eb.2 < k then eb.1 else 0) * (ei.2 + 1) <
          (if ei.2 < k then ei.1 else 0) * (eb.2 + 1))
      then i else best) 0
    (List.range st.length).map (fun i ↦
      let e := st.getD i (0, 0)
      if i == bestIdx then (e.1, e.2 + 1) else e)
  have hStepFn : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) ↦ stepFn p.1 p.2)
      (encPair encUnary encState) encState := by
    dsimp only [stepFn]
    have hK_p : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) ↦ p.1)
        (encPair encUnary encState) encUnary := fst _ _
    have hSt_p : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) ↦ p.2)
        (encPair encUnary encState) encState := snd _ _
    have hLen_p : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) ↦ p.2.length)
        (encPair encUnary encState) encUnary := (length_list encPairU).comp hSt_p
    have hBest : ComputableInPolyTime
        (fun p : ℕ × List (ℕ × ℕ) ↦
          (List.range p.2.length).foldl (fun best i ↦
            let ei := p.2.getD i (0, 0)
            let eb := p.2.getD best (0, 0)
            if decide ((if eb.2 < p.1 then eb.1 else 0) * (ei.2 + 1) <
                (if ei.2 < p.1 then ei.1 else 0) * (eb.2 + 1))
            then i else best) 0)
        (encPair encUnary encState) encUnary := by
      have hfoldStep : ComputableInPolyTime
          (fun q : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ ↦
            let ei := q.1.1.2.getD q.2 (0, 0)
            let eb := q.1.1.2.getD q.1.2 (0, 0)
            if decide ((if eb.2 < q.1.1.1 then eb.1 else 0) * (ei.2 + 1) <
                (if ei.2 < q.1.1.1 then ei.1 else 0) * (eb.2 + 1))
            then q.2 else q.1.2)
          (encPair (encPair (encPair encUnary encState) encUnary) encUnary) encUnary := by
        have hKp := hK_p.comp ((fst (encPair encUnary encState) encUnary).comp
          (fst (encPair (encPair encUnary encState) encUnary) encUnary))
        have hStp := hSt_p.comp ((fst (encPair encUnary encState) encUnary).comp
          (fst (encPair (encPair encUnary encState) encUnary) encUnary))
        have hEi : ComputableInPolyTime
            (fun q : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ ↦ q.1.1.2.getD q.2 (0, 0))
            (encPair (encPair (encPair encUnary encState) encUnary) encUnary) encPairU :=
          listGetDWithInput hStp (snd _ _) (0, 0)
        have hEb : ComputableInPolyTime
            (fun q : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ ↦ q.1.1.2.getD q.1.2 (0, 0))
            (encPair (encPair (encPair encUnary encState) encUnary) encUnary) encPairU :=
          listGetDWithInput hStp ((snd _ _).comp (fst _ _)) (0, 0)
        have hEi1 := (fst encUnary encUnary).comp hEi
        have hEi2 := (snd encUnary encUnary).comp hEi
        have hEb1 := (fst encUnary encUnary).comp hEb
        have hEb2 := (snd encUnary encUnary).comp hEb
        have hNumB : ComputableInPolyTime
            (fun q : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ ↦
              if (q.1.1.2.getD q.1.2 (0, 0)).2 < q.1.1.1 then
                (q.1.1.2.getD q.1.2 (0, 0)).1 else 0)
            (encPair (encPair (encPair encUnary encState) encUnary) encUnary) encUnary :=
          (ite' (unary_lt' hEb2 hKp) hEb1 (const 0)).of_enc_eq fun q ↦ by
            simp only [Function.comp_def, decide_eq_true_eq]
        have hNumI : ComputableInPolyTime
            (fun q : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ ↦
              if (q.1.1.2.getD q.2 (0, 0)).2 < q.1.1.1 then
                (q.1.1.2.getD q.2 (0, 0)).1 else 0)
            (encPair (encPair (encPair encUnary encState) encUnary) encUnary) encUnary :=
          (ite' (unary_lt' hEi2 hKp) hEi1 (const 0)).of_enc_eq fun q ↦ by
            simp only [Function.comp_def, decide_eq_true_eq]
        have hCmp := unary_lt'
          (unary_mul' hNumB (unary_add' hEi2 (const 1)))
          (unary_mul' hNumI (unary_add' hEb2 (const 1)))
        exact ite' hCmp (snd _ _) ((snd _ _).comp (fst _ _))
      refine foldlWith (step := fun (p : ℕ × List (ℕ × ℕ)) best i ↦
          let ei := p.2.getD i (0, 0)
          let eb := p.2.getD best (0, 0)
          if decide ((if eb.2 < p.1 then eb.1 else 0) * (ei.2 + 1) <
              (if ei.2 < p.1 then ei.1 else 0) * (eb.2 + 1))
          then i else best)
        id' (range.comp hLen_p) (const 0) hfoldStep
        ((encoding_length encUnary).comp hLen_p).polyBounded ?_
      intro p i _
      have hle_len : ∀ (l : List ℕ) (b₀ : ℕ), b₀ ≤ p.2.length →
          (∀ j ∈ l, j < p.2.length) →
          l.foldl (fun best j ↦
            let ei := p.2.getD j (0, 0)
            let eb := p.2.getD best (0, 0)
            if decide ((if eb.2 < p.1 then eb.1 else 0) * (ei.2 + 1) <
                (if ei.2 < p.1 then ei.1 else 0) * (eb.2 + 1))
            then j else best) b₀ ≤ p.2.length := by
        intro l
        induction l with
        | nil => intro b₀ hb₀ _; exact hb₀
        | cons j tl ih =>
          intro b₀ hb₀ hlt
          simp only [List.foldl_cons]
          have hj := hlt j List.mem_cons_self
          have htl : ∀ r ∈ tl, r < p.2.length := fun r hr ↦ hlt r (List.mem_cons_of_mem _ hr)
          by_cases hcmp :
              (if (p.2.getD b₀ (0, 0)).2 < p.1 then (p.2.getD b₀ (0, 0)).1 else 0) *
                ((p.2.getD j (0, 0)).2 + 1) <
              (if (p.2.getD j (0, 0)).2 < p.1 then (p.2.getD j (0, 0)).1 else 0) *
                ((p.2.getD b₀ (0, 0)).2 + 1)
          · simp only [hcmp, decide_true, ↓reduceIte]; exact ih j (le_of_lt hj) htl
          · simp only [hcmp, decide_false, Bool.false_eq_true, ↓reduceIte]; exact ih b₀ hb₀ htl
      have hbd := hle_len ((List.range p.2.length).take i) 0 (Nat.zero_le _)
        (fun j hj ↦ List.mem_range.mp (List.mem_of_mem_take hj))
      simp only [encUnary_apply, List.length_replicate, Function.comp_def]; omega
    refine mapWithInput (range.comp hLen_p) ?_
    have hE := listGetDWithInput (hSt_p.comp (fst _ _)) (snd _ _) (0, 0)
    have hE1 := (fst encUnary encUnary).comp hE
    have hE2 := (snd encUnary encUnary).comp hE
    exact ite' (unary_beq (snd _ _) (hBest.comp (fst _ _)))
      (ComputableInPolyTime.pair hE1 (unary_add' hE2 (const 1))) hE
  -- Iterate `stepFn` `k` times using `iterateWith` with a polynomial state-size bound.
  have hIter : ComputableInPolyTime
      (fun x : EncodedElection ↦
        (stepFn (min x.numCandidates x.k))^[min x.numCandidates x.k]
          ((extractPartySizes x).map (fun s ↦ (s, 0))))
      encEncodedElection encState := by
    have hbound_poly : PolyBounded (fun x : EncodedElection ↦ (encEncodedElection x).length)
        (fun x : EncodedElection ↦
          let n := x.ballots.length
          let k := min x.numCandidates x.k
          n * (4 * (n + k + 2) + 8)) := by
      have h1 : ComputableInPolyTime
          (fun x : EncodedElection ↦
            x.ballots.length * (4 * (x.ballots.length + min x.numCandidates x.k + 2) + 8))
          encEncodedElection encUnary :=
        unary_mul' hN (unary_add'
          (unary_mul' (const 4) (unary_add' (unary_add' hN hK) (const 2))) (const 8))
      have h2 := ((encoding_length encUnary).comp h1).polyBounded
      simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using h2
    refine iterateWith (step := stepFn) hK hK hInit hStepFn hbound_poly ?_
    intro x i hi
    -- Prove every iterate preserves length, first component `≤ n`, and second component `≤ i`.
    have hstate_bd : ∀ j,
        let st := (stepFn (min x.numCandidates x.k))^[j]
          ((extractPartySizes x).map (fun s ↦ (s, 0)))
        st.length = (extractPartySizes x).length ∧
        (∀ e ∈ st, e.1 ≤ x.ballots.length ∧ e.2 ≤ j) := by
      intro j
      induction j with
      | zero =>
        refine ⟨by simp, fun e he ↦ ?_⟩
        rcases List.mem_map.mp he with ⟨s, hs, rfl⟩
        refine ⟨?_, le_rfl⟩
        dsimp only [extractPartySizes] at hs
        rcases List.mem_map.mp hs with ⟨_, _, rfl⟩
        exact List.countP_le_length
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        rcases ih with ⟨hlen_j, hmem_j⟩
        refine ⟨by dsimp only [stepFn]; rw [List.length_map, List.length_range, hlen_j],
          fun e he ↦ ?_⟩
        dsimp only [stepFn] at he
        rcases List.mem_map.mp he with ⟨idx, hidx, rfl⟩
        have hidx_lt : idx < ((stepFn (min x.numCandidates x.k))^[j]
            ((extractPartySizes x).map (fun s ↦ (s, 0)))).length := List.mem_range.mp hidx
        have hget_mem : ((stepFn (min x.numCandidates x.k))^[j]
            ((extractPartySizes x).map (fun s ↦ (s, 0)))).getD idx (0, 0) ∈
            ((stepFn (min x.numCandidates x.k))^[j]
              ((extractPartySizes x).map (fun s ↦ (s, 0)))) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
          exact List.getElem_mem hidx_lt
        have hbd_e := hmem_j _ hget_mem
        dsimp only [stepFn] at hbd_e
        split_ifs <;> exact ⟨hbd_e.1, by omega⟩
    obtain ⟨hlen_i, hmem_i⟩ := hstate_bd i
    -- Bound `(encList encPairU st).length` from `st.length ≤ n` and `e.1 ≤ n, e.2 ≤ k`.
    have henc_bd : ∀ (l : List (ℕ × ℕ)),
        (∀ e ∈ l, e.1 ≤ x.ballots.length ∧ e.2 ≤ min x.numCandidates x.k) →
        (encList encPairU l).length ≤
          l.length * (4 * (x.ballots.length + min x.numCandidates x.k + 2) + 8) := by
      intro l
      induction l with
      | nil => intro _; simp [encList_nil]
      | cons e tl ih =>
        intro hm
        have he := hm e List.mem_cons_self
        have htl := ih (fun y hy ↦ hm y (List.mem_cons_of_mem _ hy))
        rw [encList_cons, List.length_append, List.length_cons, Nat.succ_mul]
        have hframe : (frame (encPairU e)).length = 2 * (encPairU e).length + 1 :=
          length_frame _
        have hpair : (encPairU e).length = 2 * e.1 + 1 + e.2 := by
          simp [encPairU, encUnary_apply]
        omega
    have hlen_sizes : (extractPartySizes x).length ≤ x.ballots.length := by
      have hnd_inv : ∀ (l : List ℕ) (acc : List (List Bool)),
          (∀ j ∈ l, j < x.ballots.length) → (∀ b ∈ acc, b ∈ x.ballots) → acc.Nodup →
          let res := l.foldl (fun acc j ↦
            let b := x.ballots.getD j []
            if acc.any (fun b' ↦ b' == b) then acc else acc ++ [b]) acc
          (∀ b ∈ res, b ∈ x.ballots) ∧ res.Nodup := by
        intro l
        induction l with
        | nil => intro acc _ h1 h2; exact ⟨h1, h2⟩
        | cons j t ih =>
          intro acc hlt h1 h2
          simp only [List.foldl_cons]
          have hj := hlt j List.mem_cons_self
          have ht : ∀ r ∈ t, r < x.ballots.length := fun r hr ↦ hlt r (List.mem_cons_of_mem _ hr)
          split_ifs with hany
          · exact ih acc ht h1 h2
          · apply ih _ ht
            · intro b hb
              rcases List.mem_append.mp hb with ha | hs
              · exact h1 b ha
              · rw [List.mem_singleton.mp hs]
                have hgj : x.ballots.getD j [] = x.ballots[j] := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
                rw [hgj]; exact List.getElem_mem hj
            · rw [List.nodup_append]
              refine ⟨h2, List.nodup_singleton _, fun b hb b' hs hEq ↦ ?_⟩
              rw [List.mem_singleton.mp hs] at hEq
              exact hany (List.any_eq_true.mpr ⟨b, hb, by rw [hEq]; simp⟩)
      obtain ⟨hsub_d, hnd_d⟩ := hnd_inv (List.range x.ballots.length) []
        (fun _ h ↦ List.mem_range.mp h) (fun _ h ↦ by cases h) List.nodup_nil
      dsimp only [extractPartySizes]
      rw [List.length_map]
      have hcard_le : ∀ (u v : List (List Bool)), u.Nodup → (∀ b ∈ u, b ∈ v) →
          u.length ≤ v.length := by
        intro u
        induction u with
        | nil => intro _ _ _; exact Nat.zero_le _
        | cons a u ih =>
          intro v hnd hsub
          have ha := hsub a List.mem_cons_self
          have hih := ih (v.erase a) (List.nodup_cons.mp hnd).2 fun b hb ↦ by
            have hne : b ≠ a := fun hEq ↦ (List.nodup_cons.mp hnd).1 (hEq ▸ hb)
            exact (List.mem_erase_of_ne hne).mpr (hsub b (List.mem_cons_of_mem _ hb))
          have hlen_v := (List.perm_cons_erase ha).length_eq
          simp only [List.length_cons] at hlen_v ⊢; omega
      exact hcard_le _ x.ballots hnd_d hsub_d
    have h1 := henc_bd _ (fun e he ↦ ⟨(hmem_i e he).1, le_trans (hmem_i e he).2 hi⟩)
    rw [hlen_i] at h1
    exact le_trans h1 (Nat.mul_le_mul_right _ hlen_sizes)
  -- Final foldl computing `bestScore` in polynomial time.
  let scFn : ℕ → ℕ × ℕ → ℚ := fun k e ↦
    ((if e.2 < k then e.1 else 0 : ℕ) : ℚ) / ((e.2 + 1 : ℕ) : ℚ)
  have hBestScore : ComputableInPolyTime
      (fun x : EncodedElection ↦
        ((stepFn (min x.numCandidates x.k))^[min x.numCandidates x.k]
          ((extractPartySizes x).map (fun s ↦ (s, 0)))).foldl
          (fun acc e ↦ if acc ≤ scFn (min x.numCandidates x.k) e then
            scFn (min x.numCandidates x.k) e else acc) 0)
      encEncodedElection encRat := by
    have hSc : ComputableInPolyTime (fun q : (ℕ × ℚ) × (ℕ × ℕ) ↦ scFn q.1.1 q.2)
        (encPair (encPair encUnary encRat) encPairU) encRat := by
      dsimp only [scFn]
      have hKq := (fst encUnary encRat).comp (fst (encPair encUnary encRat) encPairU)
      have hE1 := (fst encUnary encUnary).comp (snd (encPair encUnary encRat) encPairU)
      have hE2 := (snd encUnary encUnary).comp (snd (encPair encUnary encRat) encPairU)
      have hNum : ComputableInPolyTime (fun q : (ℕ × ℚ) × (ℕ × ℕ) ↦
          if q.2.2 < q.1.1 then q.2.1 else 0)
          (encPair (encPair encUnary encRat) encPairU) encUnary :=
        (ite' (unary_lt' hE2 hKq) hE1 (const 0)).of_enc_eq fun q ↦ by
          simp only [Function.comp_def, decide_eq_true_eq]
      exact rat_div' (rat_natCast.comp (unary_to_binary.comp hNum))
        (rat_natCast.comp (unary_to_binary.comp (unary_add' hE2 (const 1))))
    have hFoldStep : ComputableInPolyTime
        (fun q : (ℕ × ℚ) × (ℕ × ℕ) ↦
          if q.1.2 ≤ scFn q.1.1 q.2 then scFn q.1.1 q.2 else q.1.2)
        (encPair (encPair encUnary encRat) encPairU) encRat :=
      (ite' (rat_le' ((snd encUnary encRat).comp (fst (encPair encUnary encRat) encPairU)) hSc)
        hSc ((snd encUnary encRat).comp (fst (encPair encUnary encRat) encPairU))).of_enc_eq
        fun q ↦ by simp only [Function.comp_def, decide_eq_true_eq]
    have hSc_x : ComputableInPolyTime
        (fun p : EncodedElection × (ℕ × ℕ) ↦ scFn (min p.1.numCandidates p.1.k) p.2)
        (encPair encEncodedElection encPairU) encRat := by
      dsimp only [scFn]
      have hKp := hK.comp (fst encEncodedElection encPairU)
      have hE1 := (fst encUnary encUnary).comp (snd encEncodedElection encPairU)
      have hE2 := (snd encUnary encUnary).comp (snd encEncodedElection encPairU)
      have hNum : ComputableInPolyTime (fun p : EncodedElection × (ℕ × ℕ) ↦
          if p.2.2 < min p.1.numCandidates p.1.k then p.2.1 else 0)
          (encPair encEncodedElection encPairU) encUnary :=
        (ite' (unary_lt' hE2 hKp) hE1 (const 0)).of_enc_eq fun p ↦ by
          simp only [Function.comp_def, decide_eq_true_eq]
      exact rat_div' (rat_natCast.comp (unary_to_binary.comp hNum))
        (rat_natCast.comp (unary_to_binary.comp (unary_add' hE2 (const 1))))
    have hMapLen : ComputableInPolyTime
        (fun x : EncodedElection ↦
          ((stepFn (min x.numCandidates x.k))^[min x.numCandidates x.k]
            ((extractPartySizes x).map (fun s ↦ (s, 0)))).map
            (fun e ↦ (encRat (scFn (min x.numCandidates x.k) e)).length))
        encEncodedElection (encList encUnary) :=
      mapWithInput hIter ((encoding_length encRat).comp hSc_x)
    have hSumLe : ∀ (l : List ℕ), l.sum ≤ (encList encUnary l).length := by
      intro l
      induction l with
      | nil => simp [encList_nil]
      | cons a tl ih =>
        rw [List.sum_cons, encList_cons, List.length_append]
        have : (frame (encUnary a)).length = 2 * a + 1 := by
          simp [length_frame, encUnary_apply]
        omega
    have hB_poly : PolyBounded (fun x : EncodedElection ↦ (encEncodedElection x).length)
        (fun x : EncodedElection ↦
          (encUnary ((encRat 0).length +
            (encList encUnary (((stepFn (min x.numCandidates x.k))^[min x.numCandidates x.k]
              ((extractPartySizes x).map (fun s ↦ (s, 0)))).map
              (fun e ↦ (encRat (scFn (min x.numCandidates x.k) e)).length))).length)).length) :=
      ((encoding_length encUnary).comp
        (unary_add' (const (encRat 0).length)
          ((encoding_length (encList encUnary)).comp hMapLen))).polyBounded
    refine foldlWith (step := fun k acc e ↦ if acc ≤ scFn k e then scFn k e else acc)
      hK hIter (const 0) hFoldStep hB_poly ?_
    intro x i _
    have hinv_f : ∀ (l : List (ℕ × ℕ)) (a₀ : ℚ),
        (encRat (l.foldl (fun acc e ↦ if acc ≤ scFn (min x.numCandidates x.k) e then
          scFn (min x.numCandidates x.k) e else acc) a₀)).length ≤
        (encRat a₀).length +
          (l.map (fun e ↦ (encRat (scFn (min x.numCandidates x.k) e)).length)).sum := by
      intro l
      induction l with
      | nil => intro a₀; simp
      | cons e tl ih =>
        intro a₀
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        split_ifs
        · have := ih (scFn (min x.numCandidates x.k) e); omega
        · have := ih a₀; omega
    have htake := hinv_f (((stepFn (min x.numCandidates x.k))^[min x.numCandidates x.k]
      ((extractPartySizes x).map (fun s ↦ (s, 0)))).take i) 0
    have hpre : ∀ (l : List (ℕ × ℕ)) (j : ℕ),
        ((l.take j).map (fun e ↦ (encRat (scFn (min x.numCandidates x.k) e)).length)).sum ≤
        (l.map (fun e ↦ (encRat (scFn (min x.numCandidates x.k) e)).length)).sum := by
      intro l j
      have := List.take_append_drop j l
      conv_rhs => rw [← this, List.map_append, List.sum_append]
      omega
    have hsum_bd := hSumLe (((stepFn (min x.numCandidates x.k))^[min x.numCandidates x.k]
      ((extractPartySizes x).map (fun s ↦ (s, 0)))).map
      (fun e ↦ (encRat (scFn (min x.numCandidates x.k) e)).length))
    have hlen_u : (encUnary ((encRat 0).length +
        (encList encUnary (((stepFn (min x.numCandidates x.k))^[min x.numCandidates x.k]
          ((extractPartySizes x).map (fun s ↦ (s, 0)))).map
          (fun e ↦ (encRat (scFn (min x.numCandidates x.k) e)).length))).length)).length =
        (encRat 0).length +
        (encList encUnary (((stepFn (min x.numCandidates x.k))^[min x.numCandidates x.k]
          ((extractPartySizes x).map (fun s ↦ (s, 0)))).map
          (fun e ↦ (encRat (scFn (min x.numCandidates x.k) e)).length))).length := by
      simp [encUnary_apply]
    have hpre_i := hpre ((stepFn (min x.numCandidates x.k))^[min x.numCandidates x.k]
      ((extractPartySizes x).map (fun s ↦ (s, 0)))) i
    omega
  have hQ : ComputableInPolyTime
      (fun x : EncodedElection ↦
        (((min x.numCandidates x.k : ℕ) : ℚ) / (x.ballots.length : ℚ)))
      encEncodedElection encRat :=
    rat_div' (rat_natCast.comp (unary_to_binary.comp hK))
      (rat_natCast.comp (unary_to_binary.comp hN))
  exact (rat_mul' hBestScore hQ).of_enc_eq fun x ↦
    congrArg encRat (by
      dsimp only [computePartyListAlphaEJRPlus, stepFn, scFn, Function.comp_def])

/-- Non-degenerate party-list joint-hypothesis witness (`n = 5, m = 4, k = 2`, two parties of
sizes `3` and `2`, verifying `IsPartyListInstance`, `optAlphaJR`, and `optAlphaEJRPlus`). -/
theorem partyList_nonvacuity_witness :
    let x : EncodedElection :=
      ⟨4, [[true, true, false, false], [true, true, false, false], [true, true, false, false],
           [false, false, true, true], [false, false, true, true]], 2⟩
    ∃ hx : x.WellFormed,
      (x.toElection hx).IsPartyListInstance ∧
      (computePartyListAlphaJR x : ℝ) = (x.toElection hx).optAlphaJR ∧
      (computePartyListAlphaEJRPlus x : ℝ) = (x.toElection hx).optAlphaEJRPlus ∧
      (x.toElection hx).optAlphaEJRPlus = (x.toElection hx).optAlphaEJR := by
  let x : EncodedElection :=
    ⟨4, [[true, true, false, false], [true, true, false, false], [true, true, false, false],
         [false, false, true, true], [false, false, true, true]], 2⟩
  have hx : x.WellFormed := by
    rw [EncodedElection.wellFormed_iff]
    refine ⟨by simp [x], by simp [x], by simp [x], fun b hb ↦ ?_⟩
    simp only [x, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hPL : (x.toElection hx).IsPartyListInstance := by
    rw [ApprovalElection.isPartyListInstance_iff, ApprovalElection.isPartyListProfile_iff]
    refine ⟨fun u v ↦ ?_, fun v ↦ ?_⟩
    · have hA : ∀ w : Fin 5, (x.toElection hx).approvals w =
          if w.val < 3 then ({0, 1} : Finset (Fin 4)) else {2, 3} := fun w ↦ by
        ext c; rw [mem_toElection_approvals_iff]; fin_cases w <;> fin_cases c <;> simp [x]
      rw [hA u, hA v]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr (by decide)
      · exact Or.inr (by decide)
      · exact Or.inl rfl
    · rw [x.toElection_size hx]
      have hA : ∀ w : Fin 5, (x.toElection hx).approvals w =
          if w.val < 3 then ({0, 1} : Finset (Fin 4)) else {2, 3} := fun w ↦ by
        ext c; rw [mem_toElection_approvals_iff]; fin_cases w <;> fin_cases c <;> simp [x]
      rw [hA v]; split_ifs <;> decide
  have hEP := computePartyListAlphaEJRPlus_eq x hx hPL
  exact ⟨hx, hPL, computePartyListAlphaJR_eq x hx hPL, hEP.1, hEP.2⟩

end Papers.arxiv_2510_19620
