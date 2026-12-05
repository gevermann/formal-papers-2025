module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Jaehn, Niklas Jost, "Approximation
   guarantees for Hub Covering Problems", arXiv:2503.02566, https://arxiv.org/abs/2503.02566.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_02566/README.md.
-/

public import Papers.arxiv_2503_02566.SAMA3SetCover
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.List.GetD

/-!
# Inapproximability of Capacitated Hub Covering Problems (Lemma 6)

Formalizes **Lemma 6 (`\label{lem5}`, `main.tex:999–1007`)** of Florian Jaehn and Niklas Jost,
*Approximation guarantees for Hub Covering Problems* (`arXiv:2503.02566`) and its hierarchy
corollaries across all capacitated variants (`main.tex:176, 1013`):

* Given any polynomial-time `ρ`-approximation algorithm `A` for capacitated SA/MA 3
  (`minCapSAMA3`), querying `A (I, p)` for `p = 0, 1, …, |H|` on an unweighted SA/MA 3 instance
  finds `p = OPT` and yields an exact (`1`-approximate) polynomial-time solver `exactOfCapSAMA3 A`
  for unweighted SA/MA 3, which contradicts `P ≠ NP` via Lemma 5.
* Unconditional `NP`-completeness of the capacitated SA/MA 3 feasibility decision problem
  (`CapSAMA3FeasibleLang_npComplete`).
* Corollaries ruling out any polynomial-time approximation algorithm (with arbitrary ratio `ρ`)
  unless `P = NP` for all four higher capacitated variants:
  - Capacitated MA 2 (`corollary_cap_ma2_no_polytime_approx`),
  - Capacitated SA 2 (`corollary_cap_sa2_no_polytime_approx`),
  - Capacitated MA 1 (`corollary_cap_ma1_no_polytime_approx`),
  - Capacitated SA 1 (`corollary_cap_sa1_no_polytime_approx`).

## Main definitions

* `Papers.arxiv_2503_02566.minCapBudget`, `Papers.arxiv_2503_02566.exactOfCapSAMA3`:
  exact polynomial-time unweighted SA/MA 3 solver built from a capacitated SA/MA 3 algorithm.
* `Papers.arxiv_2503_02566.CapSAMA3FeasibleLang`: decision language of feasible capacitated
  SA/MA 3 instances `(I, p)`.

## Main results

* `Papers.arxiv_2503_02566.exactOfCapSAMA3_isApprox_one`: `exactOfCapSAMA3 A` is an exact
  (`1`-approximate) solver for unweighted SA/MA 3.
* `Papers.arxiv_2503_02566.lemma6_cap_sama3_no_polytime_approx`: Lemma 6.
* `Papers.arxiv_2503_02566.CapSAMA3FeasibleLang_npComplete`: `NP`-completeness of capacitated
  SA/MA 3 feasibility.
* `Papers.arxiv_2503_02566.corollary_cap_ma2_no_polytime_approx`,
  `Papers.arxiv_2503_02566.corollary_cap_sa2_no_polytime_approx`,
  `Papers.arxiv_2503_02566.corollary_cap_ma1_no_polytime_approx`,
  `Papers.arxiv_2503_02566.corollary_cap_sa1_no_polytime_approx`: inapproximability of all
  capacitated variants.
-/

public section

namespace Papers.arxiv_2503_02566

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

/-! ### Part 1: Exact Solver for Unweighted SA/MA 3 from Capacitated SA/MA 3 -/

/-- Find the smallest hub budget `p ∈ {0, …, |H|}` for which `A (I, p)` returns a feasible hub
cover of size at most `p` (returning `|H| + 1` if none succeeds). -/
@[expose] def minCapBudget (A : SAMA3Instance × ℕ → List ℕ) (I : SAMA3Instance) : ℕ :=
  (List.range (I.hubCosts.length + 1)).foldl
    (fun acc p =>
      if acc ≤ I.hubCosts.length then acc
      else if I.isFeasibleList (A (I, p)) && decide ((A (I, p)).length ≤ p) then p
      else acc)
    (I.hubCosts.length + 1)

/-- Exact solver for unweighted SA/MA 3 constructed from a capacitated SA/MA 3 approximation
algorithm `A` by testing budgets `p = 0, 1, …, |H|` (`main.tex:1005`). -/
@[expose] def exactOfCapSAMA3 (A : SAMA3Instance × ℕ → List ℕ) (I : SAMA3Instance) : List ℕ :=
  A (I, minCapBudget A I)

private theorem foldl_minCapBudget_keep {m : ℕ} (test : ℕ → Bool) (l : List ℕ) {acc : ℕ}
    (hle : acc ≤ m) :
    l.foldl (fun a p => if a ≤ m then a else if test p then p else a) acc = acc := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, hle, ↓reduceIte]
    exact ih

private theorem foldl_minCapBudget_eq {m : ℕ} (test : ℕ → Bool) {k : ℕ} (hkm : k ≤ m)
    (hprev : ∀ p < k, test p = false) (htk : test k = true) :
    (List.range (m + 1)).foldl
      (fun a p => if a ≤ m then a else if test p then p else a) (m + 1) = k := by
  have hsplit : List.range (m + 1) = List.range k ++ k :: (List.range (m - k)).map (k + 1 + ·) := by
    have h1 : m + 1 = k + (1 + (m - k)) := by omega
    rw [h1, List.range_add, List.range_add, List.range_one]
    simp [List.map_map, Function.comp_def, Nat.add_assoc]
  rw [hsplit, List.foldl_append]
  have hpref : (List.range k).foldl
      (fun a p => if a ≤ m then a else if test p then p else a) (m + 1) = m + 1 := by
    suffices ∀ l : List ℕ, (∀ p ∈ l, p < k) →
        l.foldl (fun a p => if a ≤ m then a else if test p then p else a) (m + 1) = m + 1 from
      this (List.range k) fun p hp => List.mem_range.1 hp
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a t ih =>
      intro hall
      have ha : a < k := hall a (List.mem_cons_self ..)
      simp only [List.foldl_cons, Nat.not_le.2 (Nat.lt_succ_self m), ↓reduceIte, hprev a ha,
        Bool.false_eq_true]
      exact ih fun p hp => hall p (List.mem_cons_of_mem _ hp)
  rw [hpref, List.foldl_cons]
  simp only [Nat.not_le.2 (Nat.lt_succ_self m), ↓reduceIte, htk]
  exact foldl_minCapBudget_keep test _ hkm

/-- `minCapBudget A` is computable in polynomial time whenever `A` is. -/
theorem computableInPolyTime_minCapBudget {A : SAMA3Instance × ℕ → List ℕ}
    (hA : ComputableInPolyTime A (encPair encSAMA3 encNat) (encList encNat)) :
    ComputableInPolyTime (minCapBudget A) encSAMA3 encUnary := by
  unfold minCapBudget
  have hlen_u : ComputableInPolyTime (fun I : SAMA3Instance => I.hubCosts.length)
      encSAMA3 encUnary := (length_list encNat).comp (encSAMA3_hubCosts_polyTime id')
  have hlen1_u : ComputableInPolyTime (fun I : SAMA3Instance => I.hubCosts.length + 1)
      encSAMA3 encUnary := ComputableInPolyTime.unary_succ.comp hlen_u
  have hrange : ComputableInPolyTime (fun I : SAMA3Instance => List.range (I.hubCosts.length + 1))
      encSAMA3 (encList encUnary) := ComputableInPolyTime.range.comp hlen1_u
  have hstep : ComputableInPolyTime
      (fun q : (SAMA3Instance × ℕ) × ℕ =>
        if q.1.2 ≤ q.1.1.hubCosts.length then q.1.2
        else if q.1.1.isFeasibleList (A (q.1.1, q.2)) && decide ((A (q.1.1, q.2)).length ≤ q.2)
          then q.2
        else q.1.2)
      (encPair (encPair encSAMA3 encUnary) encUnary) encUnary := by
    let T := (SAMA3Instance × ℕ) × ℕ
    let E := encPair (encPair encSAMA3 encUnary) encUnary
    have hI : ComputableInPolyTime (fun q : T => q.1.1) E encSAMA3 := (fst _ _).comp (fst _ _)
    have hacc_u : ComputableInPolyTime (fun q : T => q.1.2) E encUnary := (snd _ _).comp (fst _ _)
    have hp_u : ComputableInPolyTime (fun q : T => q.2) E encUnary := snd _ _
    have hacc_b : ComputableInPolyTime (fun q : T => q.1.2) E encNat :=
      ComputableInPolyTime.unary_to_binary.comp hacc_u
    have hp_b : ComputableInPolyTime (fun q : T => q.2) E encNat :=
      ComputableInPolyTime.unary_to_binary.comp hp_u
    have hlen_b : ComputableInPolyTime (fun q : T => q.1.1.hubCosts.length) E encNat :=
      ComputableInPolyTime.unary_to_binary.comp (hlen_u.comp hI)
    have hAq : ComputableInPolyTime (fun q : T => A (q.1.1, q.2)) E (encList encNat) :=
      hA.comp (hI.prod hp_b)
    have hfeas : ComputableInPolyTime (fun q : T => q.1.1.isFeasibleList (A (q.1.1, q.2)))
        E encBool :=
      SAMA3Instance.computableInPolyTime_isFeasibleList.comp (hI.prod hAq)
    have hAlen : ComputableInPolyTime (fun q : T => (A (q.1.1, q.2)).length) E encNat :=
      ComputableInPolyTime.unary_to_binary.comp ((length_list encNat).comp hAq)
    have htest := ComputableInPolyTime.bool_and' hfeas (binary_le' hAlen hp_b)
    have hite : ComputableInPolyTime
        (fun q : T =>
          if decide (q.1.2 ≤ q.1.1.hubCosts.length) = true then q.1.2
          else if (q.1.1.isFeasibleList (A (q.1.1, q.2)) &&
              decide ((A (q.1.1, q.2)).length ≤ q.2)) = true
            then q.2 else q.1.2) E encUnary :=
      (binary_le' hacc_b hlen_b).ite hacc_u (htest.ite hp_u hacc_u)
    exact hite.of_enc_eq fun q => by simp
  refine foldlWith id' hrange hlen1_u hstep (B := fun I => I.hubCosts.length + 1) ?_ ?_
  · refine PolyBounded.of_forall_le 1 1 fun I => ?_
    have hhc : I.hubCosts.length ≤ (encSAMA3 I).length :=
      (length_le_length_encList encNat I.hubCosts).trans (encSAMA3_hubCosts_length_le I)
    simp only [one_mul, pow_one]
    omega
  · intro I i _
    simp only [encUnary_apply, List.length_replicate]
    suffices ∀ l : List ℕ, (∀ p ∈ l, p ≤ I.hubCosts.length) →
        ∀ init ≤ I.hubCosts.length + 1,
          l.foldl (fun acc p =>
            if acc ≤ I.hubCosts.length then acc
            else if I.isFeasibleList (A (I, p)) && decide ((A (I, p)).length ≤ p) then p
            else acc) init ≤ I.hubCosts.length + 1 from
      this ((List.range (I.hubCosts.length + 1)).take i)
        (fun p hp => Nat.lt_succ_iff.1 (List.mem_range.1 (List.mem_of_mem_take hp))) _ le_rfl
    intro l
    induction l with
    | nil => intro _ init hi; exact hi
    | cons a t ih =>
      intro hall init hi
      refine ih (fun p hp => hall p (List.mem_cons_of_mem _ hp)) _ ?_
      have ha : a ≤ I.hubCosts.length := hall a (List.mem_cons_self ..)
      dsimp only
      split_ifs <;> omega

/-- `exactOfCapSAMA3 A` is computable in polynomial time whenever `A` is. -/
theorem computableInPolyTime_exactOfCapSAMA3 {A : SAMA3Instance × ℕ → List ℕ}
    (hA : ComputableInPolyTime A (encPair encSAMA3 encNat) (encList encNat)) :
    ComputableInPolyTime (exactOfCapSAMA3 A) encSAMA3 (encList encNat) :=
  hA.comp (id'.prod (ComputableInPolyTime.unary_to_binary.comp
    (computableInPolyTime_minCapBudget hA)))

/-- **Key step of Lemma 6 (`main.tex:1005`)**: if `A` is ANY `ρ`-approximation algorithm for
capacitated SA/MA 3, then `exactOfCapSAMA3 A` is an exact (`1`-approximate) algorithm for
unweighted SA/MA 3 (`c_H = 1`). -/
theorem exactOfCapSAMA3_isApprox_one {ρ : SAMA3Instance × ℕ → ℝ}
    {A : SAMA3Instance × ℕ → List ℕ}
    (happrox : minCapSAMA3.IsApprox ρ A) :
    minUnweightedSAMA3.IsApprox (fun _ => 1) (exactOfCapSAMA3 A) := by
  rintro I ⟨hU, hF⟩
  obtain ⟨Copt, hCopt, hcostOpt⟩ := SAMA3Instance.exists_optCost hF
  have hcardOpt : Copt.card = I.optCost :=
    (hubSetCost_eq_card_of_unweighted hU Copt).symm.trans hcostOpt
  have hoptLe : I.optCost ≤ I.hubCosts.length :=
    hcardOpt ▸ (Finset.card_le_univ Copt).trans_eq (Fintype.card_fin _)
  have hcapOpt : I.CapFeasible I.optCost := ⟨Copt, hCopt, hcardOpt.le⟩
  have hAopt := (happrox (I, I.optCost) hcapOpt).1
  rw [minCapSAMA3_feasible] at hAopt
  have hbudget : minCapBudget A I = I.optCost := by
    refine foldl_minCapBudget_eq
      (fun p => I.isFeasibleList (A (I, p)) && decide ((A (I, p)).length ≤ p)) hoptLe ?_ ?_
    · intro p hp
      refine Bool.eq_false_iff.2 fun htrue => ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htrue
      obtain ⟨hfeas, hlen⟩ := htrue
      let C' : Finset (Fin I.hubCosts.length) :=
        Finset.univ.filter fun h => h.1 ∈ (A (I, p)).toFinset
      have hC' : I.IsMA3Cover C' := SAMA3Instance.isMA3Cover_of_isFeasibleList hfeas
      have hle1 : I.optCost ≤ hubSetCost I.hubCosts C' := SAMA3Instance.optCost_le hC'
      have hle2 : C'.card ≤ (A (I, p)).length :=
        (card_filter_mem_le_card _).trans (List.toFinset_card_le _)
      rw [hubSetCost_eq_card_of_unweighted hU C'] at hle1
      omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact hAopt
  rw [minUnweightedSAMA3_feasible, minUnweightedSAMA3_cost, minUnweightedSAMA3_opt,
    exactOfCapSAMA3, hbudget]
  refine ⟨hAopt.1, ?_⟩
  have hlt : ∀ h ∈ A (I, I.optCost), h < I.hubCosts.length :=
    (I.isFeasibleList_eq_true_iff _).1 hAopt.1 |>.1
  rw [hubListCost_eq_length_of_unweighted hU hlt, one_mul]
  exact_mod_cast hAopt.2

/-- **Lemma 6 (`\label{lem5}`, `main.tex:999–1007`)**: capacitated SA/MA 3 admits no polynomial-time
approximation algorithm with **any** approximation ratio `ρ : SAMA3Instance × ℕ → ℝ` unless
`P = NP`. -/
theorem lemma6_cap_sama3_no_polytime_approx {ρ : SAMA3Instance × ℕ → ℝ}
    {A : SAMA3Instance × ℕ → List ℕ}
    (hA : ComputableInPolyTime A (encPair encSAMA3 encNat) (encList encNat))
    (happrox : minCapSAMA3.IsApprox ρ A)
    {α : Type} (enc : α ↪ List Bool) :
    Cslib.Complexity.P enc = Cslib.Complexity.NP enc :=
  lemma5_unweighted_sama3_no_const_approx zero_le_one
    (computableInPolyTime_exactOfCapSAMA3 hA)
    (exactOfCapSAMA3_isApprox_one happrox) enc

/-! ### Part 2: NP-Completeness of Capacitated SA/MA 3 Feasibility -/

/-- Decision language of feasible capacitated SA/MA 3 instances `(I, p)`. -/
@[expose] def CapSAMA3FeasibleLang : Set (SAMA3Instance × ℕ) :=
  {q | q.1.CapFeasible q.2}

/-- Unweighted Set Cover reduces in polynomial time to `CapSAMA3FeasibleLang`. -/
theorem polyTimeReducible_setCover_capSAMA3 :
    PolyTimeReducible encSetCover (encPair encSAMA3 encNat) SetCover CapSAMA3FeasibleLang := by
  refine ⟨fun q => (setCoverToUnweightedSAMA3 q.1, q.2),
    (computableInPolyTime_setCoverToUnweightedSAMA3.comp (fst _ _)).prod (snd _ _), ?_⟩
  intro ⟨S, k⟩
  simp only [CapSAMA3FeasibleLang, Set.mem_ofPred_eq, mem_SetCover_iff_optCoverSize]
  constructor
  · rintro ⟨hS, hk⟩
    obtain ⟨C, hC, hcost⟩ := SAMA3Instance.exists_optCost
      ((setCoverToUnweightedSAMA3_feasible_iff S).2 hS)
    have hcard : C.card = S.optCoverSize := by
      rw [← hubSetCost_eq_card_of_unweighted (setCoverToUnweightedSAMA3_isUnweighted S) C, hcost,
        setCoverToUnweightedSAMA3_optCost_eq S]
    exact ⟨C, hC, hcard ▸ hk⟩
  · rintro ⟨C, hC, hcard⟩
    have hF : (setCoverToUnweightedSAMA3 S).Feasible := ⟨C, hC⟩
    have hS : S.Coverable := (setCoverToUnweightedSAMA3_feasible_iff S).1 hF
    refine ⟨hS, ?_⟩
    rw [← setCoverToUnweightedSAMA3_optCost_eq S]
    have hle := SAMA3Instance.optCost_le hC
    rw [hubSetCost_eq_card_of_unweighted (setCoverToUnweightedSAMA3_isUnweighted S) C] at hle
    exact hle.trans hcard

/-- `CapSAMA3FeasibleLang` is `NP`-hard (via `GapSetCover 2` / `SetCover`). -/
theorem CapSAMA3FeasibleLang_npHard :
    NPHard (encPair encSAMA3 encNat) CapSAMA3FeasibleLang := by
  have hSC_hard : NPHard encSetCover SetCover := by
    have hred : PromiseProblem.PolyTimeReducible encSetCover encSetCover
        (GapSetCover 2) (PromiseProblem.ofSet SetCover) := by
      refine ⟨id, id', fun ⟨S, k⟩ hp => ?_, fun ⟨S, k⟩ hp => ?_⟩
      · rw [GapSetCover, mem_yes_GapSetCoverFn] at hp
        exact mem_SetCover_iff_optCoverSize.2 hp
      · rw [GapSetCover, mem_no_GapSetCoverFn] at hp
        simp only [PromiseProblem.ofSet, Set.mem_compl_iff, id_eq, mem_SetCover_iff_optCoverSize]
        rintro ⟨_, hle⟩
        have h1 : (k : ℝ) < (S.optCoverSize : ℝ) := hp.2.2.trans_le hp.2.1
        have h2 : (S.optCoverSize : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
        linarith
    exact PromiseProblem.npHard_ofSet_iff.1
      ((GapSetCover_npHard (by norm_num : (1 : ℝ) < 2)).trans hred)
  exact hSC_hard.trans polyTimeReducible_setCover_capSAMA3

/-- `CapSAMA3FeasibleLang` lies in `NP` via subset witnesses over `List.range I.hubCosts.length`. -/
theorem CapSAMA3FeasibleLang_mem_NP :
    CapSAMA3FeasibleLang ∈ NP (encPair encSAMA3 encNat) := by
  let vs : SAMA3Instance × ℕ → List ℕ := fun q => List.range q.1.hubCosts.length
  let check : (SAMA3Instance × ℕ) × List ℕ → Bool := fun x =>
    decide (x.2.length ≤ x.1.2) && x.1.1.isFeasibleList x.2
  have hvs : ComputableInPolyTime vs (encPair encSAMA3 encNat) (encList encUnary) :=
    ComputableInPolyTime.range.comp
      ((length_list encNat).comp (encSAMA3_hubCosts_polyTime (fst _ _)))
  have hcheck : ComputableInPolyTime check
      (encPair (encPair encSAMA3 encNat) (encList encUnary)) encBool := by
    have hlen : ComputableInPolyTime (fun x : (SAMA3Instance × ℕ) × List ℕ => x.2.length)
        (encPair (encPair encSAMA3 encNat) (encList encUnary)) encNat :=
      ComputableInPolyTime.unary_to_binary.comp ((length_list encUnary).comp (snd _ _))
    have htobin : ComputableInPolyTime (fun x : (SAMA3Instance × ℕ) × List ℕ => x.2)
        (encPair (encPair encSAMA3 encNat) (encList encUnary)) (encList encNat) :=
      ((ComputableInPolyTime.map (encA := encUnary) (encB := encNat)
        ComputableInPolyTime.unary_to_binary).comp (snd _ _)).of_enc_eq fun x => by simp
    exact ComputableInPolyTime.bool_and'
      (binary_le' hlen ((snd _ _).comp (fst _ _)))
      (SAMA3Instance.computableInPolyTime_isFeasibleList.comp
        (((fst _ _).comp (fst _ _)).prod htobin))
  let P : SAMA3Instance × ℕ → Finset ℕ → Prop := fun q C =>
    q.1.IsMA3Cover (Finset.univ.filter fun h : Fin q.1.hubCosts.length => (h : ℕ) ∈ C) ∧
      C.card ≤ q.2
  have hP : ∀ (q : SAMA3Instance × ℕ) (l : List ℕ), l.Nodup → (∀ i ∈ l, i ∈ vs q) →
      (check (q, l) = true ↔ P q l.toFinset) := by
    intro q l hnd hmem
    have hlt : ∀ i ∈ l, i < q.1.hubCosts.length := fun i hi => List.mem_range.1 (hmem i hi)
    simp only [check, P, Bool.and_eq_true, decide_eq_true_eq, List.toFinset_card_of_nodup hnd]
    rw [and_comm]
    refine and_congr ?_ Iff.rfl
    rw [SAMA3Instance.isFeasibleList_eq_true_iff]
    constructor
    · rintro ⟨_, hcov⟩ b
      obtain ⟨h, hhL, hbh⟩ := hcov b
      exact ⟨⟨h, hlt h hhL⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, List.mem_toFinset.2 hhL⟩, hbh⟩
    · intro hcov
      refine ⟨hlt, fun b => ?_⟩
      obtain ⟨h, hhC, hbh⟩ := hcov b
      exact ⟨h.1, List.mem_toFinset.1 (Finset.mem_filter.1 hhC).2, hbh⟩
  have hmem := mem_NP_of_subsetWitness (encγ := encUnary) (P := P) hvs hcheck hP
  have hEq : CapSAMA3FeasibleLang = {q | ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ vs q) ∧ P q S} := by
    ext ⟨I, p⟩
    simp only [CapSAMA3FeasibleLang, Set.mem_ofPred_eq, P, vs]
    constructor
    · rintro ⟨C, hC, hcard⟩
      refine ⟨C.image Fin.val, fun v hv => ?_, ?_, Finset.card_image_le.trans hcard⟩
      · obtain ⟨h, _, rfl⟩ := Finset.mem_image.1 hv
        exact List.mem_range.2 h.isLt
      · convert hC using 1
        ext h
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_image, true_and]
        exact ⟨fun ⟨j, hj, e⟩ => Fin.ext e ▸ hj, fun hh => ⟨h, hh, rfl⟩⟩
    · rintro ⟨S, _, hC, hcard⟩
      exact ⟨_, hC, (card_filter_mem_le_card S).trans hcard⟩
  rwa [hEq]

/-- **Unconditional `NP`-completeness of capacitated SA/MA 3 feasibility**. -/
theorem CapSAMA3FeasibleLang_npComplete :
    NPComplete (encPair encSAMA3 encNat) CapSAMA3FeasibleLang :=
  ⟨CapSAMA3FeasibleLang_mem_NP, CapSAMA3FeasibleLang_npHard⟩

/-! ### Part 3: Hierarchy Corollaries for All Capacitated Variants (`main.tex:176, 1013`) -/

/-- **Corollary (Section 1 / Conclusion)**: capacitated MA 2 admits no polynomial-time
approximation algorithm with any ratio `ρ` unless `P = NP`. -/
theorem corollary_cap_ma2_no_polytime_approx {ρ : HCP2Instance × ℕ → ℝ}
    {A : HCP2Instance × ℕ → List ℕ}
    (hA : ComputableInPolyTime A (encPair encHCP2 encNat) (encList encNat))
    (happrox : minCapMA2.IsApprox ρ A)
    {α : Type} (enc : α ↪ List Bool) :
    Cslib.Complexity.P enc = Cslib.Complexity.NP enc := by
  obtain ⟨A', hA', happrox'⟩ := lemma4_cap_sama3_le_cap_ma2.comp_isApprox hA happrox
  exact lemma6_cap_sama3_no_polytime_approx hA' happrox' enc

/-- **Corollary (Section 1 / Conclusion)**: capacitated SA 2 admits no polynomial-time
approximation algorithm with any ratio `ρ` unless `P = NP`. -/
theorem corollary_cap_sa2_no_polytime_approx {ρ : HCP2Instance × ℕ → ℝ}
    {A : HCP2Instance × ℕ → List ℕ × List ℕ}
    (hA : ComputableInPolyTime A (encPair encHCP2 encNat) encSASolution)
    (happrox : minCapSA2.IsApprox ρ A)
    {α : Type} (enc : α ↪ List Bool) :
    Cslib.Complexity.P enc = Cslib.Complexity.NP enc := by
  obtain ⟨A', hA', happrox'⟩ := lemma4_cap_sama3_le_cap_sa2.comp_isApprox hA happrox
  exact lemma6_cap_sama3_no_polytime_approx hA' happrox' enc

/-- **Corollary (Section 1 / Conclusion)**: capacitated MA 1 admits no polynomial-time
approximation algorithm with any ratio `ρ` unless `P = NP`. -/
theorem corollary_cap_ma1_no_polytime_approx {ρ : HCP1Instance × ℕ → ℝ}
    {A : HCP1Instance × ℕ → List ℕ}
    (hA : ComputableInPolyTime A (encPair encHCP1 encNat) (encList encNat))
    (happrox : minCapMA1.IsApprox ρ A)
    {α : Type} (enc : α ↪ List Bool) :
    Cslib.Complexity.P enc = Cslib.Complexity.NP enc := by
  obtain ⟨A', hA', happrox'⟩ := hierarchy_cap_sama3_le_cap_ma1.comp_isApprox hA happrox
  exact lemma6_cap_sama3_no_polytime_approx hA' happrox' enc

/-- **Corollary (Section 1 / Conclusion)**: capacitated SA 1 admits no polynomial-time
approximation algorithm with any ratio `ρ` unless `P = NP`. -/
theorem corollary_cap_sa1_no_polytime_approx {ρ : HCP1Instance × ℕ → ℝ}
    {A : HCP1Instance × ℕ → List ℕ × List ℕ}
    (hA : ComputableInPolyTime A (encPair encHCP1 encNat) encSASolution)
    (happrox : minCapSA1.IsApprox ρ A)
    {α : Type} (enc : α ↪ List Bool) :
    Cslib.Complexity.P enc = Cslib.Complexity.NP enc := by
  obtain ⟨A', hA', happrox'⟩ := hierarchy_cap_sama3_le_cap_sa1.comp_isApprox hA happrox
  exact lemma6_cap_sama3_no_polytime_approx hA' happrox' enc

end Papers.arxiv_2503_02566
