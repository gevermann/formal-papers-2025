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

public import Papers.arxiv_2503_02566.HCP1Defs
public import Papers.arxiv_2503_02566.MetricModel

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Approximation Guarantees for MA 1 (Lemma 1 / `\label{lem2}`)

Formalizes Lemma 1 (`\label{lem2}`, `main.tex`, lines 397–416) of
*Approximation guarantees for Hub Covering Problems* (`arXiv:2503.02566`):

1. **Polynomial-time `|B|²`-approximation for MA 1** (`ma1PairwiseApprox`,
   `computableInPolyTime_ma1PairwiseApprox`, `lemma1_ma1_sq_approx`, plus real-valued
   `metric_ma1_sq_approx`): solves each distinct delivery task `(b, b') ∈ τ` optimally by testing
   all `|H|²` hub pairs `(h, h')` and opening the union of the resulting hub pairs.
2. **Polynomial-time `|H|/(k+1) ≤ |H|/k`-approximation for unweighted MA 1** for every fixed
   constant `k` (`ma1BruteForceApprox`, `computableInPolyTime_ma1BruteForceApprox`,
   `lemma1_unweighted_ma1_brute_force_approx`, `lemma1_unweighted_ma1_div_k_approx`, plus
   real-valued `metric_unweighted_ma1_brute_force_approx`): enumerates all hub subsets of size at
   most `k` in polynomial time and opens all hubs if none is feasible.
-/

public section

namespace Papers.arxiv_2503_02566

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Part 1: Polynomial-time `|B|²`-approximation for MA 1 (`main.tex:407–408`) -/

/-- Opening cost of the hub set `{h, h'}` (counting `c_h` once when `h = h'`). -/
@[expose] def pairCost (hubCosts : List ℕ) (h h' : ℕ) : ℕ :=
  if h = h' then hubCosts.getD h 0 else hubCosts.getD h 0 + hubCosts.getD h' 0

/-- All valid hub pairs `(h, h') ∈ [0, |H|)²` serving task `(b, b')`. -/
@[expose] def validPairs (I : HCP1Instance) (b b' : ℕ) : List (ℕ × ℕ) :=
  ((List.range I.hubCosts.length).flatMap fun h =>
    (List.range I.hubCosts.length).map fun h' => (h, h')).filter fun p =>
      I.tourValidBool b p.1 p.2 b'

/-- A minimum-cost valid hub pair for task `(b, b')`, selected by scanning `validPairs`. -/
@[expose] def bestPair (I : HCP1Instance) (b b' : ℕ) : Option (ℕ × ℕ) :=
  let ps := validPairs I b b'
  ps.find? fun p => ps.all fun q =>
    decide (pairCost I.hubCosts p.1 p.2 ≤ pairCost I.hubCosts q.1 q.2)

/-- Open hub list contributed by task `t = (b, b')`: `{h, h'}` when
`bestPair I b b' = some (h, h')`, or empty if no valid pair exists. -/
@[expose] def pairHubs (I : HCP1Instance) (t : ℕ × ℕ) : List ℕ :=
  match bestPair I t.1 t.2 with
  | none => []
  | some p => if p.1 = p.2 then [p.1] else [p.1, p.2]

/-- Distinct tasks appearing in `I.tasks` (preserving membership, removing duplicates). -/
@[expose] def distinctTasks (I : HCP1Instance) : List (ℕ × ℕ) :=
  selectDistinct I.tasks (List.replicate I.tasks.length true)

/-- **Polynomial-time `|B|²`-approximation algorithm for MA 1** (`main.tex:407–408`): solves each
distinct delivery task optimally over all `|H|²` hub pairs and opens the union of chosen hubs. -/
@[expose] def ma1PairwiseApprox (I : HCP1Instance) : List ℕ :=
  (distinctTasks I).flatMap (pairHubs I)

private theorem exists_min_by {α : Type*} (f : α → ℕ) :
    ∀ l : List α, l ≠ [] → ∃ x ∈ l, ∀ y ∈ l, f x ≤ f y
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.mem_singleton_self a, fun y hy => by
      rw [List.mem_singleton.1 hy]⟩
  | a :: b :: t, _ => by
    obtain ⟨m, hm, hmin⟩ := exists_min_by f (b :: t) (List.cons_ne_nil _ _)
    by_cases h : f a ≤ f m
    · refine ⟨a, List.mem_cons_self .., fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy'
      · exact le_rfl
      · exact h.trans (hmin y hy')
    · refine ⟨m, List.mem_cons_of_mem _ hm, fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy'
      · exact Nat.le_of_not_ge h
      · exact hmin y hy'

private theorem mem_validPairs_iff (I : HCP1Instance) (b b' h h' : ℕ) :
    (h, h') ∈ validPairs I b b' ↔
      h < I.hubCosts.length ∧ h' < I.hubCosts.length ∧ I.tourValidBool b h h' b' = true := by
  simp only [validPairs, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x, hx, y, hy, rfl, rfl⟩, hvt⟩
    exact ⟨hx, hy, hvt⟩
  · rintro ⟨hh, hh', hvt⟩
    exact ⟨⟨h, hh, h', hh', rfl, rfl⟩, hvt⟩

private theorem bestPair_spec {I : HCP1Instance} {b b' h₀ h'₀ : ℕ}
    (hh₀ : h₀ < I.hubCosts.length) (hh'₀ : h'₀ < I.hubCosts.length)
    (hvt₀ : I.tourValidBool b h₀ h'₀ b' = true) :
    ∃ h h', bestPair I b b' = some (h, h') ∧
      h < I.hubCosts.length ∧ h' < I.hubCosts.length ∧
      I.tourValidBool b h h' b' = true ∧
      pairCost I.hubCosts h h' ≤ pairCost I.hubCosts h₀ h'₀ := by
  have hmem₀ : (h₀, h'₀) ∈ validPairs I b b' :=
    (mem_validPairs_iff I b b' h₀ h'₀).2 ⟨hh₀, hh'₀, hvt₀⟩
  have hne : validPairs I b b' ≠ [] := List.ne_nil_of_mem hmem₀
  obtain ⟨m, hm, hmin⟩ := exists_min_by (fun p : ℕ × ℕ => pairCost I.hubCosts p.1 p.2)
    (validPairs I b b') hne
  have hex : ∃ p ∈ validPairs I b b',
      ((validPairs I b b').all fun q =>
        decide (pairCost I.hubCosts p.1 p.2 ≤ pairCost I.hubCosts q.1 q.2)) = true :=
    ⟨m, hm, List.all_eq_true.2 fun q hq => decide_eq_true (hmin q hq)⟩
  have hsome : (bestPair I b b').isSome = true := List.find?_isSome.2 hex
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hsome
  have hp_mem := List.mem_of_find?_eq_some hp
  have hp_all := List.find?_some hp
  have hp_min : ∀ q ∈ validPairs I b b',
      pairCost I.hubCosts p.1 p.2 ≤ pairCost I.hubCosts q.1 q.2 := fun q hq =>
    of_decide_eq_true (List.all_eq_true.1 hp_all q hq)
  obtain ⟨h1, h2, hvt⟩ := (mem_validPairs_iff I b b' p.1 p.2).1 hp_mem
  exact ⟨p.1, p.2, hp, h1, h2, hvt, hp_min (h₀, h'₀) hmem₀⟩

private theorem pairCost_le_hubSetCost {I : HCP1Instance} {C : Finset (Fin I.hubCosts.length)}
    {h h' : Fin I.hubCosts.length} (hh : h ∈ C) (hh' : h' ∈ C) :
    pairCost I.hubCosts h.1 h'.1 ≤ hubSetCost I.hubCosts C := by
  rw [pairCost]
  by_cases heq : h.1 = h'.1
  · rw [ite_eq_left heq, List.getD_eq_getElem _ _ h.isLt]
    calc I.hubCosts[h]
        = hubSetCost I.hubCosts {h} := (hubSetCost_singleton I.hubCosts h).symm
      _ ≤ hubSetCost I.hubCosts C :=
            hubSetCost_mono I.hubCosts (Finset.singleton_subset_iff.2 hh)
  · rw [ite_eq_right heq, List.getD_eq_getElem _ _ h.isLt, List.getD_eq_getElem _ _ h'.isLt]
    have hne : h ≠ h' := fun e => heq (congrArg Fin.val e)
    have hsub : ({h, h'} : Finset (Fin I.hubCosts.length)) ⊆ C := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc I.hubCosts[h] + I.hubCosts[h']
        = hubSetCost I.hubCosts {h, h'} := (hubSetCost_pair I.hubCosts hne).symm
      _ ≤ hubSetCost I.hubCosts C := hubSetCost_mono I.hubCosts hsub

private theorem hubListCost_pairHubs_eq (I : HCP1Instance) (t : ℕ × ℕ) {h h' : ℕ}
    (hb : bestPair I t.1 t.2 = some (h, h')) :
    hubListCost I.hubCosts (pairHubs I t) = pairCost I.hubCosts h h' := by
  simp only [pairHubs, hb, pairCost]
  by_cases heq : h = h'
  · rw [ite_eq_left heq, ite_eq_left heq]; simp
  · rw [ite_eq_right heq, ite_eq_right heq]; simp

private theorem hubListCost_flatMap (c : List ℕ) {α : Type*} (l : List α) (f : α → List ℕ) :
    hubListCost c (l.flatMap f) = (l.map fun x => hubListCost c (f x)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, hubListCost_append, ih]

private theorem distinctTasks_length_le_sq {I : HCP1Instance}
    (hT : ∀ p ∈ I.tasks, p.1 < I.numBranches ∧ p.2 < I.numBranches) :
    (distinctTasks I).length ≤ I.numBranches ^ 2 := by
  rw [distinctTasks, length_selectDistinct_replicate]
  let box : Finset (ℕ × ℕ) := (Finset.range I.numBranches) ×ˢ (Finset.range I.numBranches)
  have hsub : I.tasks.toFinset ⊆ box := by
    intro p hp
    have hmem := List.mem_toFinset.1 hp
    exact Finset.mem_product.2 ⟨Finset.mem_range.2 (hT p hmem).1, Finset.mem_range.2 (hT p hmem).2⟩
  calc I.tasks.toFinset.card
      ≤ box.card := Finset.card_le_card hsub
    _ = I.numBranches ^ 2 := by simp [box, sq]

/-- `pairCost` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_pairCost {γ : Type} {enc : γ ↪ List Bool}
    {c : γ → List ℕ} {h h' : γ → ℕ}
    (hc : ComputableInPolyTime c enc (encList encNat))
    (hh : ComputableInPolyTime h enc encNat)
    (hh' : ComputableInPolyTime h' enc encNat) :
    ComputableInPolyTime (fun x => pairCost (c x) (h x) (h' x)) enc encNat := by
  unfold pairCost
  have hg1 := listGetD_binary (encA := encNat) 0 hc hh
  have hg2 := listGetD_binary (encA := encNat) 0 hc hh'
  exact ((decide_eq' hh hh').ite hg1 (binary_add' hg1 hg2)).of_enc_eq fun x => by simp

/-- `validPairs` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_validPairs :
    ComputableInPolyTime (fun p : HCP1Instance × (ℕ × ℕ) => validPairs p.1 p.2.1 p.2.2)
      (encPair encHCP1 (encPair encNat encNat)) (encList (encPair encNat encNat)) := by
  unfold validPairs
  have hrange : ComputableInPolyTime
      (fun p : HCP1Instance × (ℕ × ℕ) => List.range p.1.hubCosts.length)
      (encPair encHCP1 (encPair encNat encNat)) (encList encUnary) :=
    ComputableInPolyTime.range.comp
      ((length_list encNat).comp (encHCP1_hubCosts_polyTime (fst _ _)))
  have hgrid : ComputableInPolyTime
      (fun p : HCP1Instance × (ℕ × ℕ) =>
        (List.range p.1.hubCosts.length).flatMap fun h =>
          (List.range p.1.hubCosts.length).map fun h' => (h, h'))
      (encPair encHCP1 (encPair encNat encNat)) (encList (encPair encNat encNat)) := by
    refine flatMapWithInput hrange ?_
    refine mapWithInput (hrange.comp (fst _ _)) ?_
    exact (ComputableInPolyTime.unary_to_binary.comp ((snd _ _).comp (fst _ _))).prod
      (ComputableInPolyTime.unary_to_binary.comp (snd _ _))
  refine filterWithInput hgrid ?_
  exact HCP1Instance.computableInPolyTime_tourValidBool
    ((fst _ _).comp (fst _ _))
    ((fst _ _).comp ((snd _ _).comp (fst _ _)))
    ((fst _ _).comp (snd _ _))
    ((snd _ _).comp (snd _ _))
    ((snd _ _).comp ((snd _ _).comp (fst _ _)))

/-- `bestPair` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_bestPair :
    ComputableInPolyTime (fun p : HCP1Instance × (ℕ × ℕ) => bestPair p.1 p.2.1 p.2.2)
      (encPair encHCP1 (encPair encNat encNat)) (encOption (encPair encNat encNat)) := by
  unfold bestPair
  refine findWithInput computableInPolyTime_validPairs ?_
  refine allWithInput (computableInPolyTime_validPairs.comp (fst _ _)) ?_
  have hc : ComputableInPolyTime
      (fun q : ((HCP1Instance × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.1.1.hubCosts)
      (encPair (encPair (encPair encHCP1 (encPair encNat encNat)) (encPair encNat encNat))
        (encPair encNat encNat))
      (encList encNat) :=
    encHCP1_hubCosts_polyTime ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hp := computableInPolyTime_pairCost hc
    ((fst _ _).comp ((snd _ _).comp (fst _ _))) ((snd _ _).comp ((snd _ _).comp (fst _ _)))
  have hq := computableInPolyTime_pairCost hc ((fst _ _).comp (snd _ _)) ((snd _ _).comp (snd _ _))
  exact binary_le' hp hq

/-- `ma1PairwiseApprox` runs in polynomial time on multi-tape Turing machines. -/
@[fun_prop] theorem computableInPolyTime_ma1PairwiseApprox :
    ComputableInPolyTime ma1PairwiseApprox encHCP1 (encList encNat) := by
  unfold ma1PairwiseApprox distinctTasks
  have hdt : ComputableInPolyTime
      (fun I : HCP1Instance => selectDistinct I.tasks (List.replicate I.tasks.length true))
      encHCP1 (encList (encPair encNat encNat)) := by
    have hrep : ComputableInPolyTime
        (fun I : HCP1Instance => List.replicate I.tasks.length true) encHCP1 encBits := by
      have hlen : ComputableInPolyTime (fun I : HCP1Instance => I.tasks.length) encHCP1 encUnary :=
        (length_list (encPair encNat encNat)).comp (encHCP1_tasks_polyTime id')
      exact (ComputableInPolyTime.of_eq (encIn := encUnary) (encOut := encBits) fun _ => rfl).comp
        hlen
    exact (computableInPolyTime_selectDistinct (encPair encNat encNat)).comp
      ((encHCP1_tasks_polyTime id').prod hrep)
  refine flatMapWithInput hdt ?_
  have hph : ComputableInPolyTime
      (fun p : HCP1Instance × (ℕ × ℕ) =>
        Option.elim (bestPair p.1 p.2.1 p.2.2) ([] : List ℕ)
          fun q => if q.1 = q.2 then [q.1] else [q.1, q.2])
      (encPair encHCP1 (encPair encNat encNat)) (encList encNat) := by
    refine ComputableInPolyTime.optionElimWithInput computableInPolyTime_bestPair (const []) ?_
    have hq1 : ComputableInPolyTime
        (fun x : (HCP1Instance × (ℕ × ℕ)) × (ℕ × ℕ) => x.2.1)
        (encPair (encPair encHCP1 (encPair encNat encNat)) (encPair encNat encNat)) encNat :=
      (fst _ _).comp (snd _ _)
    have hq2 : ComputableInPolyTime
        (fun x : (HCP1Instance × (ℕ × ℕ)) × (ℕ × ℕ) => x.2.2)
        (encPair (encPair encHCP1 (encPair encNat encNat)) (encPair encNat encNat)) encNat :=
      (snd _ _).comp (snd _ _)
    have hs1 := (ComputableInPolyTime.cons encNat).comp (hq1.prod (const []))
    have hs2 := (ComputableInPolyTime.cons encNat).comp
      (hq1.prod ((ComputableInPolyTime.cons encNat).comp (hq2.prod (const []))))
    exact ((decide_eq' hq1 hq2).ite hs1 hs2).of_enc_eq fun x => by simp
  exact hph.of_enc_eq fun p => by
    unfold pairHubs
    cases bestPair p.1 p.2.1 p.2.2 <;> rfl

/-- **Lemma 1 (`\label{lem2}`, Part 1, `main.tex:397–408`)**: `ma1PairwiseApprox` is a
polynomial-time `|B|²`-approximation algorithm for MA 1. -/
theorem lemma1_ma1_sq_approx :
    minMA1.IsApprox (fun I => (I.numBranches : ℝ) ^ 2) ma1PairwiseApprox := by
  intro I ⟨hWF, hFeas⟩
  obtain ⟨C, hC, hCcost⟩ := HCP1Instance.exists_optMA1 hFeas
  have hT : ∀ p ∈ I.tasks, p.1 < I.numBranches ∧ p.2 < I.numBranches := hWF.2.2.2.2
  have hpair_task : ∀ t ∈ I.tasks, ∃ h h', bestPair I t.1 t.2 = some (h, h') ∧
      h < I.hubCosts.length ∧ h' < I.hubCosts.length ∧
      I.tourValidBool t.1 h h' t.2 = true ∧
      pairCost I.hubCosts h h' ≤ I.optMA1 := by
    intro t ht
    obtain ⟨h₀, hh₀C, h'₀, hh'₀C, hvt₀⟩ := hC t ht
    obtain ⟨h, h', hbp, hh, hh', hvt, hle⟩ := bestPair_spec h₀.isLt h'₀.isLt hvt₀
    exact ⟨h, h', hbp, hh, hh', hvt,
      hle.trans ((pairCost_le_hubSetCost hh₀C hh'₀C).trans hCcost.le)⟩
  constructor
  · refine (I.isFeasibleMA1List_eq_true_iff _).2 ⟨?_, ?_⟩
    · intro x hx
      rw [ma1PairwiseApprox, List.mem_flatMap] at hx
      obtain ⟨t, ht, hxt⟩ := hx
      have ht_mem : t ∈ I.tasks := mem_selectDistinct_replicate.1 ht
      obtain ⟨h, h', hbp, hh, hh', _, _⟩ := hpair_task t ht_mem
      simp only [pairHubs, hbp] at hxt
      by_cases heq : h = h'
      · rw [ite_eq_left heq, List.mem_singleton] at hxt
        exact hxt ▸ hh
      · rw [ite_eq_right heq, List.mem_cons, List.mem_singleton] at hxt
        rcases hxt with rfl | rfl <;> assumption
    · intro t ht
      have ht_dt : t ∈ distinctTasks I := mem_selectDistinct_replicate.2 ht
      obtain ⟨h, h', hbp, _, _, hvt, _⟩ := hpair_task t ht
      have hh_mem : h ∈ pairHubs I t := by
        simp only [pairHubs, hbp]
        by_cases heq : h = h'
        · rw [ite_eq_left heq]; exact List.mem_singleton_self h
        · rw [ite_eq_right heq]; exact List.mem_cons_self ..
      have hh'_mem : h' ∈ pairHubs I t := by
        simp only [pairHubs, hbp]
        by_cases heq : h = h'
        · rw [ite_eq_left heq, heq]; exact List.mem_singleton_self h'
        · rw [ite_eq_right heq]; exact List.mem_cons_of_mem _ (List.mem_singleton_self h')
      exact ⟨h, List.mem_flatMap.2 ⟨t, ht_dt, hh_mem⟩,
        h', List.mem_flatMap.2 ⟨t, ht_dt, hh'_mem⟩, hvt⟩
  · change (hubListCost I.hubCosts (ma1PairwiseApprox I) : ℝ) ≤
      (I.numBranches : ℝ) ^ 2 * (I.optMA1 : ℝ)
    have hnat : hubListCost I.hubCosts (ma1PairwiseApprox I) ≤ I.numBranches ^ 2 * I.optMA1 := by
      rw [ma1PairwiseApprox, hubListCost_flatMap]
      have hterm : ∀ t ∈ distinctTasks I, hubListCost I.hubCosts (pairHubs I t) ≤ I.optMA1 := by
        intro t ht
        obtain ⟨h, h', hbp, _, _, _, hle⟩ := hpair_task t (mem_selectDistinct_replicate.1 ht)
        rwa [hubListCost_pairHubs_eq I t hbp]
      calc ((distinctTasks I).map fun t => hubListCost I.hubCosts (pairHubs I t)).sum
          ≤ ((distinctTasks I).map fun _ => I.optMA1).sum := by
              have hle_sum : ∀ l : List (ℕ × ℕ),
                  (∀ x ∈ l, hubListCost I.hubCosts (pairHubs I x) ≤ I.optMA1) →
                  (l.map fun t => hubListCost I.hubCosts (pairHubs I t)).sum ≤
                    (l.map fun _ => I.optMA1).sum := by
                intro l hl
                induction l with
                | nil => simp
                | cons a l ih =>
                  simp only [List.map_cons, List.sum_cons]
                  exact Nat.add_le_add (hl a (List.mem_cons_self ..))
                    (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
              exact hle_sum _ hterm
        _ = (distinctTasks I).length * I.optMA1 := by
              simp [List.map_const', List.sum_replicate]
        _ ≤ I.numBranches ^ 2 * I.optMA1 :=
              Nat.mul_le_mul_right _ (distinctTasks_length_le_sq hT)
    exact_mod_cast hnat

/-! ### Part 2: Brute-force `|H|/k` approximation for unweighted MA 1 (`main.tex:411–415`) -/

/-- All length-`j` lists of hub indices in `[0, m)`. -/
@[expose] def listsOfLen : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | j + 1, m => (List.range m).flatMap fun h => (listsOfLen j m).map fun s => h :: s

/-- All hub-index lists of length `0, 1, …, k` in nondecreasing order of length. -/
@[expose] def candidatesUpTo : ℕ → ℕ → List (List ℕ)
  | 0, m => listsOfLen 0 m
  | k + 1, m => candidatesUpTo k m ++ listsOfLen (k + 1) m

/-- **Brute-force `|H|/(k+1)`-approximation algorithm for unweighted MA 1** (`main.tex:411–415`):
tests all hub subsets of cardinality `≤ k` in increasing size order, and opens all hubs if no
subset of size `≤ k` is feasible. -/
@[expose] def ma1BruteForceApprox (k : ℕ) (I : HCP1Instance) : List ℕ :=
  ((candidatesUpTo k I.hubCosts.length).find? fun Y => I.isFeasibleMA1List Y).getD
    (List.range I.hubCosts.length)

private theorem mem_listsOfLen_iff {j m : ℕ} {s : List ℕ} :
    s ∈ listsOfLen j m ↔ s.length = j ∧ ∀ h ∈ s, h < m := by
  induction j generalizing s with
  | zero =>
    simp only [listsOfLen, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ j ih =>
    simp only [listsOfLen, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨h, hh, t, ht, rfl⟩
      obtain ⟨htlen, htb⟩ := ih.1 ht
      refine ⟨by simp [htlen], fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hxt
      · exact hh
      · exact htb x hxt
    · rintro ⟨hlen, hb⟩
      cases s with
      | nil => simp at hlen
      | cons h t =>
        refine ⟨h, hb h (List.mem_cons_self ..), t, ih.2 ⟨by simpa using hlen,
          fun x hx => hb x (List.mem_cons_of_mem _ hx)⟩, rfl⟩

private theorem mem_candidatesUpTo_iff {k m : ℕ} {s : List ℕ} :
    s ∈ candidatesUpTo k m ↔ s.length ≤ k ∧ ∀ h ∈ s, h < m := by
  induction k with
  | zero =>
    simp only [candidatesUpTo, mem_listsOfLen_iff, Nat.le_zero]
  | succ k ih =>
    simp only [candidatesUpTo, List.mem_append, ih, mem_listsOfLen_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨Nat.le_succ_of_le h1, h2⟩
      · exact ⟨h1.le, h2⟩
    · rintro ⟨hle, hb⟩
      rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl ⟨Nat.lt_succ_iff.1 hlt, hb⟩
      · exact Or.inr ⟨heq, hb⟩

private theorem candidatesUpTo_pairwise_length_le (k m : ℕ) :
    (candidatesUpTo k m).Pairwise fun s t => s.length ≤ t.length := by
  induction k with
  | zero => simp [candidatesUpTo, listsOfLen]
  | succ k ih =>
    rw [candidatesUpTo, List.pairwise_append]
    refine ⟨ih, ?_, ?_⟩
    · refine List.pairwise_iff_forall_sublist.2 fun {a b} hsub => ?_
      have ha := mem_listsOfLen_iff.1 (hsub.subset (List.mem_cons_self ..))
      have hb := mem_listsOfLen_iff.1
        (hsub.subset (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
      omega
    · intro a ha b hb
      have hal := (mem_candidatesUpTo_iff.1 ha).1
      have hbl := (mem_listsOfLen_iff.1 hb).1
      omega

private theorem find?_length_le_of_pairwise {l : List (List ℕ)}
    (hpw : l.Pairwise fun s t => s.length ≤ t.length) {p : List ℕ → Bool} {s t : List ℕ}
    (hs : l.find? p = some s) (ht : t ∈ l) (hpt : p t = true) :
    s.length ≤ t.length := by
  induction l with
  | nil => simp at hs
  | cons a l ih =>
    rw [List.pairwise_cons] at hpw
    simp only [List.find?_cons] at hs
    cases hpa : p a
    · simp only [hpa] at hs
      rcases List.mem_cons.1 ht with rfl | htl
      · exact absurd (hpa.symm.trans hpt) (by decide)
      · exact ih hpw.2 hs htl
    · simp only [hpa, Option.some.injEq] at hs
      subst hs
      rcases List.mem_cons.1 ht with rfl | htl
      · exact le_rfl
      · exact hpw.1 t htl

private theorem computableInPolyTime_listsOfLen (j : ℕ) :
    ComputableInPolyTime (listsOfLen j) encUnary (encList (encList encNat)) := by
  induction j with
  | zero => exact const [[]]
  | succ j ih =>
    have hstep : ComputableInPolyTime
        (fun m : ℕ => (List.range m).flatMap fun h => (listsOfLen j m).map fun s => h :: s)
        encUnary (encList (encList encNat)) := by
      refine flatMapWithInput ComputableInPolyTime.range ?_
      refine mapWithInput (ih.comp (fst _ _)) ?_
      exact (ComputableInPolyTime.cons encNat).comp
        ((ComputableInPolyTime.unary_to_binary.comp ((snd _ _).comp (fst _ _))).prod (snd _ _))
    exact hstep.of_enc_eq fun _ => rfl

private theorem computableInPolyTime_candidatesUpTo (k : ℕ) :
    ComputableInPolyTime (candidatesUpTo k) encUnary (encList (encList encNat)) := by
  induction k with
  | zero => exact computableInPolyTime_listsOfLen 0
  | succ k ih =>
    exact ((ComputableInPolyTime.listAppend (encList encNat)).comp
      (ih.prod (computableInPolyTime_listsOfLen (k + 1)))).of_enc_eq fun _ => rfl

/-- For every fixed constant `k : ℕ`, `ma1BruteForceApprox k` runs in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_ma1BruteForceApprox (k : ℕ) :
    ComputableInPolyTime (ma1BruteForceApprox k) encHCP1 (encList encNat) := by
  unfold ma1BruteForceApprox
  have hcand : ComputableInPolyTime (fun I : HCP1Instance => candidatesUpTo k I.hubCosts.length)
      encHCP1 (encList (encList encNat)) :=
    (computableInPolyTime_candidatesUpTo k).comp
      ((length_list encNat).comp (encHCP1_hubCosts_polyTime id'))
  have hfind : ComputableInPolyTime
      (fun I : HCP1Instance =>
        (candidatesUpTo k I.hubCosts.length).find? fun Y => I.isFeasibleMA1List Y)
      encHCP1 (encOption (encList encNat)) :=
    findWithInput hcand HCP1Instance.computableInPolyTime_isFeasibleMA1List
  have hfallback : ComputableInPolyTime (fun I : HCP1Instance => List.range I.hubCosts.length)
      encHCP1 (encList encNat) :=
    ((ComputableInPolyTime.map (encA := encUnary) (encB := encNat)
      ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.range.comp
        ((length_list encNat).comp (encHCP1_hubCosts_polyTime id')))).of_enc_eq fun I => by
      simp
  exact ComputableInPolyTime.optionGetDWithInput hfind hfallback

/-- **Lemma 1 (`\label{lem2}`, Part 2, exact case `OPT ≤ k`, `main.tex:413`)**: when the unweighted
MA 1 optimum is at most `k`, `ma1BruteForceApprox k` returns an exact optimal solution. -/
theorem ma1BruteForceApprox_eq_opt_of_le (k : ℕ) {I : HCP1Instance}
    (hu : IsUnweighted I.hubCosts) (hFeas : I.MA1Feasible) (hopt : I.optMA1 ≤ k) :
    I.isFeasibleMA1List (ma1BruteForceApprox k I) = true ∧
      hubListCost I.hubCosts (ma1BruteForceApprox k I) = I.optMA1 := by
  obtain ⟨C, hC, hCcost⟩ := HCP1Instance.exists_optMA1 hFeas
  let Yopt : List ℕ := (C.image Fin.val).toList
  have hYopt_lt : ∀ h ∈ Yopt, h < I.hubCosts.length := fun h hh => by
    rw [Finset.mem_toList] at hh
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hh
    exact j.isLt
  have hYopt_len : Yopt.length = I.optMA1 := by
    have hcard : C.card = I.optMA1 := (hubSetCost_eq_card_of_unweighted hu C).symm.trans hCcost
    simpa [Yopt, Finset.length_toList,
      Finset.card_image_of_injective _ Fin.val_injective] using hcard
  have hYopt_mem : Yopt ∈ candidatesUpTo k I.hubCosts.length :=
    mem_candidatesUpTo_iff.2 ⟨hYopt_len.symm ▸ hopt, hYopt_lt⟩
  have hYopt_feas : I.isFeasibleMA1List Yopt = true := (I.isFeasibleMA1List_eq_true_iff Yopt).2
    ⟨hYopt_lt, fun p hp => by
      obtain ⟨h, hhC, h', hh'C, hvt⟩ := hC p hp
      exact ⟨h.1, Finset.mem_toList.2 (Finset.mem_image.2 ⟨h, hhC, rfl⟩),
        h'.1, Finset.mem_toList.2 (Finset.mem_image.2 ⟨h', hh'C, rfl⟩), hvt⟩⟩
  have hsome : ((candidatesUpTo k I.hubCosts.length).find? fun Y => I.isFeasibleMA1List Y).isSome :=
    List.find?_isSome.2 ⟨Yopt, hYopt_mem, hYopt_feas⟩
  obtain ⟨Y, hfind⟩ := Option.isSome_iff_exists.1 hsome
  have hbf : ma1BruteForceApprox k I = Y := by simp [ma1BruteForceApprox, hfind]
  rw [hbf]
  have hYfeas : I.isFeasibleMA1List Y = true := List.find?_some hfind
  have hYlt : ∀ h ∈ Y, h < I.hubCosts.length := (I.isFeasibleMA1List_eq_true_iff Y).1 hYfeas |>.1
  have hYle : Y.length ≤ I.optMA1 :=
    (find?_length_le_of_pairwise (candidatesUpTo_pairwise_length_le k I.hubCosts.length)
      hfind hYopt_mem hYopt_feas).trans_eq hYopt_len
  have hYge : I.optMA1 ≤ Y.length := by
    have h1 := HCP1Instance.optMA1_le (HCP1Instance.isMA1Cover_of_isFeasibleMA1List hYfeas)
    have h2 := hubSetCost_filter_le_hubListCost I.hubCosts Y
    rw [hubListCost_eq_length_of_unweighted hu hYlt] at h2
    exact h1.trans h2
  exact ⟨hYfeas, (hubListCost_eq_length_of_unweighted hu hYlt).trans (le_antisymm hYle hYge)⟩

/-- **Lemma 1 (`\label{lem2}`, Part 2, `main.tex:398, 411–415`)**: for every fixed constant `k`,
`ma1BruteForceApprox k` is a polynomial-time `max 1 (|H| / (k + 1))`-approximation algorithm for
unweighted MA 1 (exact when `OPT ≤ k`, and achieving ratio `|H| / (k + 1)` when `OPT > k`). -/
theorem lemma1_unweighted_ma1_brute_force_approx (k : ℕ) :
    minUnweightedMA1.IsApprox
      (fun I => max 1 ((I.hubCosts.length : ℝ) / (k + 1 : ℝ)))
      (ma1BruteForceApprox k) := by
  intro I ⟨_, hu, hFeas⟩
  by_cases hle : I.optMA1 ≤ k
  · obtain ⟨hfeas, hcost⟩ := ma1BruteForceApprox_eq_opt_of_le k hu hFeas hle
    refine ⟨hfeas, ?_⟩
    change (hubListCost I.hubCosts (ma1BruteForceApprox k I) : ℝ) ≤
      max 1 ((I.hubCosts.length : ℝ) / (k + 1 : ℝ)) * (I.optMA1 : ℝ)
    rw [hcost]
    calc (I.optMA1 : ℝ)
        = 1 * (I.optMA1 : ℝ) := (one_mul _).symm
      _ ≤ max 1 ((I.hubCosts.length : ℝ) / (k + 1 : ℝ)) * (I.optMA1 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
  · have hgt : k < I.optMA1 := Nat.lt_of_not_ge hle
    have hnone :
        ((candidatesUpTo k I.hubCosts.length).find? fun Y => I.isFeasibleMA1List Y) = none := by
      rw [List.find?_eq_none]
      intro Y hYmem hYfeas
      have hYlen : Y.length ≤ k := (mem_candidatesUpTo_iff.1 hYmem).1
      have hYlt : ∀ h ∈ Y, h < I.hubCosts.length := (mem_candidatesUpTo_iff.1 hYmem).2
      have hopt_le : I.optMA1 ≤ Y.length := by
        have h1 := HCP1Instance.optMA1_le (HCP1Instance.isMA1Cover_of_isFeasibleMA1List hYfeas)
        have h2 := hubSetCost_filter_le_hubListCost I.hubCosts Y
        rw [hubListCost_eq_length_of_unweighted hu hYlt] at h2
        exact h1.trans h2
      omega
    have hbf : ma1BruteForceApprox k I = List.range I.hubCosts.length := by
      simp [ma1BruteForceApprox, hnone]
    rw [hbf]
    obtain ⟨C, hC⟩ := hFeas
    have hall_feas : I.isFeasibleMA1List (List.range I.hubCosts.length) = true := by
      refine (I.isFeasibleMA1List_eq_true_iff _).2 ⟨fun h hh => List.mem_range.1 hh, fun p hp => ?_⟩
      obtain ⟨h, _, h', _, hvt⟩ := hC p hp
      exact ⟨h.1, List.mem_range.2 h.isLt, h'.1, List.mem_range.2 h'.isLt, hvt⟩
    refine ⟨hall_feas, ?_⟩
    change (hubListCost I.hubCosts (List.range I.hubCosts.length) : ℝ) ≤
      max 1 ((I.hubCosts.length : ℝ) / (k + 1 : ℝ)) * (I.optMA1 : ℝ)
    rw [hubListCost_eq_length_of_unweighted hu (fun h hh => List.mem_range.1 hh), List.length_range]
    have hkp1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have hopt_ge : (k + 1 : ℝ) ≤ (I.optMA1 : ℝ) := by exact_mod_cast hgt
    calc (I.hubCosts.length : ℝ)
        = ((I.hubCosts.length : ℝ) / (k + 1 : ℝ)) * (k + 1 : ℝ) := by
            field_simp [hkp1_pos.ne']
      _ ≤ ((I.hubCosts.length : ℝ) / (k + 1 : ℝ)) * (I.optMA1 : ℝ) :=
            mul_le_mul_of_nonneg_left hopt_ge (by positivity)
      _ ≤ max 1 ((I.hubCosts.length : ℝ) / (k + 1 : ℝ)) * (I.optMA1 : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)

/-- **Lemma 1 (`\label{lem2}`, Part 2, explicit `|H|/k` corollary, `main.tex:398`)**: for any
constant `1 ≤ k` and any feasible unweighted MA 1 instance with `k ≤ |H|`, `ma1BruteForceApprox k`
achieves cost at most `(|H| / k) · OPT`. -/
theorem lemma1_unweighted_ma1_div_k_approx {k : ℕ} (hk : 1 ≤ k) {I : HCP1Instance}
    (hValid : minUnweightedMA1.IsValid I) (hkH : k ≤ I.hubCosts.length) :
    minUnweightedMA1.Feasible I (ma1BruteForceApprox k I) ∧
      minUnweightedMA1.cost I (ma1BruteForceApprox k I) ≤
        ((I.hubCosts.length : ℝ) / k) * minUnweightedMA1.opt I := by
  obtain ⟨hfeas, hcost⟩ := lemma1_unweighted_ma1_brute_force_approx k I hValid
  refine ⟨hfeas, hcost.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))⟩
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (1 : ℝ) ≤ (I.hubCosts.length : ℝ) / k :=
    (one_le_div hkpos).2 (by exact_mod_cast hkH)
  have h2 : (I.hubCosts.length : ℝ) / (k + 1 : ℝ) ≤ (I.hubCosts.length : ℝ) / k :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hkpos (by linarith)
  exact max_le h1 h2

/-! ### Part 3: Real-valued `MetricHCPInstance` counterparts of Lemma 1 -/

/-- Real-valued `|B|²`-approximation theorem for `MetricHCPInstance`: if a finite metric MA 1
instance has a feasible hub set `Y*`, then opening a cheapest valid hub pair for each task yields a
feasible hub set `Y` of cost at most `|B|² · openCost Y*`. -/
theorem metric_ma1_sq_approx {B H : Type*} [Fintype B]
    (I : MetricHCPInstance B H) {Y_opt : Finset H}
    (hopt : I.MA1CombFeasible Y_opt) :
    ∃ Y : Finset H, I.MA1CombFeasible Y ∧
      I.openCost Y ≤ ((Fintype.card B : ℝ) ^ 2) * I.openCost Y_opt := by
  classical
  have htask : ∀ p ∈ I.tasks, ∃ h h' : H, I.ValidTour p.1 p.2 h h' ∧
      I.openCost ({h, h'} : Finset H) ≤ I.openCost Y_opt := by
    intro p hp
    obtain ⟨h, hh, h', hh', hvt⟩ := hopt p hp
    refine ⟨h, h', hvt, Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => I.cost_nonneg x)⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  let chosenPair (p : B × B) : Finset H :=
    if hp : p ∈ I.tasks then {(htask p hp).choose, (htask p hp).choose_spec.choose} else ∅
  let Y : Finset H := I.tasks.biUnion chosenPair
  refine ⟨Y, fun p hp => ?_, ?_⟩
  · let h := (htask p hp).choose
    let h' := (htask p hp).choose_spec.choose
    refine ⟨h, Finset.mem_biUnion.2 ⟨p, hp, by simp [chosenPair, hp, h]⟩,
      h', Finset.mem_biUnion.2 ⟨p, hp, by simp [chosenPair, hp, h']⟩,
      (htask p hp).choose_spec.choose_spec.1⟩
  · have hcard : I.tasks.card ≤ Fintype.card B ^ 2 := by
      calc I.tasks.card ≤ Fintype.card (B × B) := Finset.card_le_univ _
        _ = Fintype.card B ^ 2 := by rw [Fintype.card_prod, sq]
    calc I.openCost Y
        ≤ ∑ p ∈ I.tasks, I.openCost (chosenPair p) := I.openCost_biUnion_le I.tasks chosenPair
      _ ≤ ∑ _p ∈ I.tasks, I.openCost Y_opt := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [chosenPair, dite_eq_left hp]
          exact (htask p hp).choose_spec.choose_spec.2
      _ = (I.tasks.card : ℝ) * I.openCost Y_opt := by simp
      _ ≤ ((Fintype.card B : ℝ) ^ 2) * I.openCost Y_opt :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (I.openCost_nonneg Y_opt)

/-- Real-valued unweighted `|H|/(k+1)`-approximation theorem for `MetricHCPInstance`. -/
theorem metric_unweighted_ma1_brute_force_approx {B H : Type*} [Fintype H]
    (I : MetricHCPInstance B H) (hu : ∀ h, I.cost h = 1)
    (k : ℕ) {Y_opt : Finset H} (hopt : I.MA1CombFeasible Y_opt) :
    ∃ Y : Finset H, I.MA1CombFeasible Y ∧
      I.openCost Y ≤ max 1 ((Fintype.card H : ℝ) / (k + 1 : ℝ)) * I.openCost Y_opt := by
  have hcost_card : ∀ S : Finset H, I.openCost S = (S.card : ℝ) :=
    I.openCost_eq_card_of_const_one hu
  by_cases hle : Y_opt.card ≤ k
  · refine ⟨Y_opt, hopt, ?_⟩
    rw [hcost_card]
    calc (Y_opt.card : ℝ)
        = 1 * (Y_opt.card : ℝ) := (one_mul _).symm
      _ ≤ max 1 ((Fintype.card H : ℝ) / (k + 1 : ℝ)) * (Y_opt.card : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
  · refine ⟨Finset.univ, fun p hp => ?_, ?_⟩
    · obtain ⟨h, _, h', _, hvt⟩ := hopt p hp
      exact ⟨h, Finset.mem_univ h, h', Finset.mem_univ h', hvt⟩
    · rw [hcost_card, hcost_card, Finset.card_univ]
      have hgt : k + 1 ≤ Y_opt.card := by omega
      have hkp1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      calc (Fintype.card H : ℝ)
          = ((Fintype.card H : ℝ) / (k + 1 : ℝ)) * (k + 1 : ℝ) := by
              field_simp [hkp1_pos.ne']
        _ ≤ ((Fintype.card H : ℝ) / (k + 1 : ℝ)) * (Y_opt.card : ℝ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hgt) (by positivity)
        _ ≤ max 1 ((Fintype.card H : ℝ) / (k + 1 : ℝ)) * (Y_opt.card : ℝ) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)

end Papers.arxiv_2503_02566
