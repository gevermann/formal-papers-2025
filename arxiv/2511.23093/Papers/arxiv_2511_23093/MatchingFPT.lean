module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Čertík, Andreas Emil Feldmann,
   Jaroslav Nešetřil, Paweł Rzążewski, "On Computational Aspects of Ordered Matching Problems",
   arXiv:2511.23093, https://arxiv.org/abs/2511.23093. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized
public import Papers.arxiv_2511_23093.ColoredMatchingCore
public import Papers.arxiv_2511_23093.Defs
public import Papers.arxiv_2511_23093.MatchingCore
public import Papers.arxiv_2511_23093.SubgraphNPC
import CslibFrontier.Computability.Complexity.FineGrained.ExhaustiveSearch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Foundations.Data.Nat.Bits
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Bitwise

/-!
# Fixed-Parameter Tractability of Ordered Matching Homomorphism Problems

Formalizes Section 5 Theorem 3 (`thm:matchfpt`) and Corollary 3 (`cor:colhomommFPT`) of Čertík,
Feldmann, Nešetřil, and Rzążewski, *On Computational Aspects of Ordered Matching Problems*
(`arXiv:2511.23093`).

## Main definitions

* `encColoredOrderedGraphPair`: pair encoding for colored ordered graph instances.
* `checkMatchingHomMask`: polynomial-time check verifying a subset mask `r : ℕ` on `M` against the
  canonical core of `G` (uncolored).
* `checkColoredMatchingHomMask`: colored analogue for `ColoredOrderedGraphToMatchingHom`.

## Main results

* `orderedGraphToMatchingHom_decidableInExpTime_one`: `OrderedGraphToMatchingHom` is decidable
  in time `2 ^ |V(M)| · poly(|(G, M)|)`.
* `orderedGraphToMatchingHom_mem_FPT`: **Theorem 3 (`thm:matchfpt`)**,
  `OrderedGraphToMatchingHom ∈ FPT encOrderedGraphPair (fun p => p.2.numVertices)`.
* `coloredOrderedGraphToMatchingHom_decidableInExpTime_one`: colored exponential-time bound.
* `coloredOrderedGraphToMatchingHom_mem_FPT`: **Corollary 3 (`cor:colhomommFPT`)**,
  `ColoredOrderedGraphToMatchingHom ∈ FPT encColoredOrderedGraphPair (fun p => p.2.numVertices)`.
-/

public section

namespace Papers.arxiv_2511_23093

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- Pair encoding for two encoded colored ordered graphs. -/
abbrev encColoredOrderedGraphPair : ColoredOrderedGraph × ColoredOrderedGraph ↪ List Bool :=
  encPair encColoredOrderedGraph encColoredOrderedGraph

/-! ### Theorem 3 (`thm:matchfpt`): FPT for `OrderedGraphToMatchingHom` -/

/-- Candidate check for `(G, M, r)`: verifies `M` is an ordered matching, handles edgeless `G`,
and otherwise checks whether the bitmask `r` selects an ordered subgraph copy of the canonical
matching core `G'` inside `M`. -/
@[expose]
def checkMatchingHomMask (p : (OrderedGraph × OrderedGraph) × ℕ) : Bool :=
  let G := p.1.1
  let M := p.1.2
  let r := p.2
  M.isMatchingBool &&
    if G.removeIsolated.numVertices == 0 then
      decide (G.numVertices = 0) || decide (0 < M.numVertices)
    else
      (matchingCoreOpt G).elim false fun G' =>
        let idxs := (List.range M.numVertices).filter fun j => r.testBit j
        decide (idxs.length = G'.numVertices) &&
          (List.range G'.numVertices).all fun u =>
            (List.range G'.numVertices).all fun v =>
              !G'.adjBool u v || M.adjBool (idxs.getD u 0) (idxs.getD v 0)

private theorem foldr_bit_lt : ∀ bs : List Bool, bs.foldr Nat.bit 0 < 2 ^ bs.length
  | [] => by simp
  | b :: bs => by
    have ih := foldr_bit_lt bs
    cases b <;> simp [Nat.pow_succ] <;> omega

private theorem testBit_foldr_bit (bs : List Bool) (j : ℕ) :
    (bs.foldr Nat.bit 0).testBit j = bs.getD j false := by
  induction bs generalizing j with
  | nil => simp
  | cons b bs ih =>
    cases j with
    | zero => simp
    | succ j => simp [Nat.testBit_bit_succ, ih]

private theorem exists_mask_iff_hasOrderedSubgraph (G' M : OrderedGraph) :
    (∃ r < 2 ^ M.numVertices,
      let idxs := (List.range M.numVertices).filter fun j => r.testBit j
      idxs.length = G'.numVertices ∧
        ∀ u < G'.numVertices, ∀ v < G'.numVertices,
          G'.adjBool u v = true → M.adjBool (idxs.getD u 0) (idxs.getD v 0) = true) ↔
      HasOrderedSubgraph G'.toSimpleGraph M.toSimpleGraph := by
  constructor
  · rintro ⟨r, -, hlen, hall⟩
    let idxs := (List.range M.numVertices).filter fun j => r.testBit j
    have hlen' : idxs.length = G'.numVertices := hlen
    have hsorted : idxs.Pairwise (· < ·) := List.pairwise_lt_range.filter _
    have hlt : ∀ i : Fin G'.numVertices, idxs[i.val]'(by omega) < M.numVertices := fun i =>
      List.mem_range.mp (List.mem_filter.mp (List.getElem_mem _)).1
    let f : Fin G'.numVertices → Fin M.numVertices := fun i => ⟨idxs[i.val]'(by omega), hlt i⟩
    refine ⟨⟨f, fun a b hab =>
        List.pairwise_iff_getElem.mp hsorted a.val b.val (by omega) (by omega) hab,
      fun {u v} huv => ?_⟩⟩
    have h := hall u.val u.isLt v.val v.isLt ((G'.adjBool_eq_true_iff u v).mpr huv)
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h
    exact (M.adjBool_eq_true_iff (f u) (f v)).mp h
  · rintro ⟨f⟩
    let bs : List Bool := (List.range M.numVertices).map fun j =>
      (List.range G'.numVertices).any fun i =>
        if hi : i < G'.numVertices then decide ((f ⟨i, hi⟩).val = j) else false
    let r : ℕ := bs.foldr Nat.bit 0
    have hr_lt : r < 2 ^ M.numVertices := (foldr_bit_lt bs).trans_eq (by simp [bs])
    have hr_bit : ∀ j, r.testBit j = bs.getD j false := testBit_foldr_bit bs
    let idxs := (List.range M.numVertices).filter fun j => r.testBit j
    have hidxs : idxs = List.ofFn (fun i : Fin G'.numVertices => (f i).val) := by
      apply list_eq_of_perm_of_pairwise_lt
      · dsimp only [idxs]
        refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _)
          (List.nodup_ofFn.mpr fun a b h => f.strictMono'.injective (Fin.ext h))).mpr fun j => ?_
        simp only [List.mem_filter, List.mem_range, List.mem_ofFn]
        constructor
        · rintro ⟨hj, hbit⟩
          rw [hr_bit j] at hbit
          simp only [bs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
            Option.map_some, Option.getD_some, List.any_eq_true, List.mem_range] at hbit
          obtain ⟨i, hi, hfi⟩ := hbit
          simp only [hi, ↓reduceDIte, decide_eq_true_eq] at hfi
          exact ⟨⟨i, hi⟩, hfi⟩
        · rintro ⟨i, rfl⟩
          refine ⟨(f i).isLt, ?_⟩
          have hiL : (f.toFun i).val < M.numVertices := (f i).isLt
          rw [hr_bit (f.toFun i).val]
          simp only [bs, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range hiL, Option.map_some, Option.getD_some,
            List.any_eq_true, List.mem_range]
          exact ⟨i.val, i.isLt, by simp [i.isLt]; rfl⟩
      · exact List.pairwise_lt_range.filter _
      · exact List.pairwise_ofFn.mpr fun a b hab => f.strictMono' hab
    refine ⟨r, hr_lt, by simp [idxs, hidxs], fun u hu v hv hadj => ?_⟩
    change M.adjBool (idxs.getD u 0) (idxs.getD v 0) = true
    rw [hidxs, List.getD_eq_getElem _ _ (by simp [hu]), List.getD_eq_getElem _ _ (by simp [hv]),
      List.getElem_ofFn, List.getElem_ofFn]
    exact (M.adjBool_eq_true_iff _ _).mpr
      (f.map_rel' ((G'.adjBool_eq_true_iff ⟨u, hu⟩ ⟨v, hv⟩).mp hadj))

private theorem mem_orderedGraphToMatchingHom_iff_exists_mask (p : OrderedGraph × OrderedGraph) :
    p ∈ OrderedGraphToMatchingHom ↔
      ∃ r < 2 ^ p.2.numVertices, checkMatchingHomMask (p, r) = true := by
  rcases p with ⟨G, M⟩
  rw [mem_orderedGraphToMatchingHom_iff]
  simp only [checkMatchingHomMask, Bool.and_eq_true, OrderedGraph.isMatchingBool_eq_true_iff]
  constructor
  · rintro ⟨hM, hhom⟩
    by_cases h1 : G.removeIsolated.numVertices = 0
    · refine ⟨0, Nat.pow_pos (by decide : 0 < 2), hM, ?_⟩
      simp only [h1, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
      by_cases h0 : G.numVertices = 0
      · exact Or.inl h0
      · right
        obtain ⟨f⟩ := hhom
        by_contra hM0
        have hM0' : M.numVertices = 0 := by omega
        exact (hM0' ▸ f ⟨0, Nat.pos_of_ne_zero h0⟩).elim0
    · have h1b : (G.removeIsolated.numVertices == 0) = false := beq_false_of_ne h1
      -- Since `G → M` and `G.removeIsolated` has edges, `matchingCoreOpt G = some G'`!
      have hG0 : G.numVertices ≠ 0 := by
        intro hz
        have : G.removeIsolated.numVertices = 0 := by
          rw [OrderedGraph.removeIsolated_numVertices,
            OrderedGraph.nonIsolatedVertices_of_numVertices_zero hz, List.length_nil]
        exact h1 this
      have hind : eqvIsIndependent G.removeIsolated (finestMatchingEqv G.removeIsolated) =
        true := by
        rw [eqvIsIndependent_eq_true_iff]
        intro u v huv
        obtain ⟨f⟩ := hhom
        have hf₁ := f.comp G.removeIsolatedEmb.toOrderedHom
        by_contra hnot
        have heq := finestMatchingEqv_kernel_bound G.removeIsolated hM hf₁ u v
          (Bool.eq_true_of_not_eq_false hnot)
        have hadj : M.toSimpleGraph.Adj (hf₁ u) (hf₁ v) := hf₁.map_rel' huv
        rw [heq] at hadj
        exact M.toSimpleGraph.loopless.irrefl _ hadj
      let G₁ := quotientGraph G.removeIsolated (finestMatchingEqv G.removeIsolated)
      let G' := quotientGraph G₁ (matchingCoreEqv G₁)
      have hsome : matchingCoreOpt G = some G' := matchingCoreOpt_of_valid hG0 h1 hind
      obtain ⟨_, _, hiff⟩ := matchingCoreOpt_spec hsome
      obtain ⟨r, hr, hlen, hall⟩ :=
        (exists_mask_iff_hasOrderedSubgraph G' M).mpr ((hiff M hM).mp hhom)
      refine ⟨r, hr, hM, ?_⟩
      simp only [h1b, Bool.false_eq_true, ↓reduceIte, hsome, Option.elim_some, Bool.and_eq_true,
        decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
      refine ⟨hlen, fun u hu v hv => ?_⟩
      by_cases hadj : G'.adjBool u v = true
      · exact Or.inr (hall u hu v hv hadj)
      · exact Or.inl (Bool.eq_false_iff.mpr hadj)
  · rintro ⟨r, hr, hM, hchk⟩
    refine ⟨hM, ?_⟩
    by_cases h1 : G.removeIsolated.numVertices = 0
    · simp only [h1, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hchk
      have hnoedge : ∀ u v : Fin G.numVertices, ¬G.toSimpleGraph.Adj u v := by
        intro u v huv
        have hmem : u.val ∈ G.nonIsolatedVertices :=
          OrderedGraph.mem_nonIsolatedVertices_iff.mpr ⟨u.isLt, v, huv⟩
        rw [List.length_eq_zero_iff.mp h1] at hmem; simp at hmem
      rcases hchk with h0 | hMpos
      · exact ⟨⟨fun v => (h0 ▸ v).elim0, fun {u} => (h0 ▸ u).elim0, fun u => (h0 ▸ u).elim0⟩⟩
      · exact ⟨⟨fun _ => ⟨0, hMpos⟩, fun {u v} huv => absurd huv (hnoedge u v),
          fun _ _ _ => le_rfl⟩⟩
    · have h1b : (G.removeIsolated.numVertices == 0) = false := beq_false_of_ne h1
      simp only [h1b, Bool.false_eq_true, ↓reduceIte] at hchk
      cases hsome : matchingCoreOpt G with
      | none => simp [hsome] at hchk
      | some G' =>
        simp only [hsome, Option.elim_some, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at hchk
        obtain ⟨_, _, hiff⟩ := matchingCoreOpt_spec hsome
        apply (hiff M hM).mpr
        apply (exists_mask_iff_hasOrderedSubgraph G' M).mp
        refine ⟨r, hr, hchk.1, fun u hu v hv hadj => ?_⟩
        have := hchk.2 u hu v hv
        simp only [hadj, Bool.true_eq_false, false_or] at this
        exact this

@[fun_prop]
private theorem computableInPolyTime_checkMatchingHomMask :
    ComputableInPolyTime checkMatchingHomMask
      (encPair encOrderedGraphPair encNat) encBool := by
  unfold checkMatchingHomMask
  have hM : ComputableInPolyTime
      (fun p : (OrderedGraph × OrderedGraph) × ℕ => p.1.2.isMatchingBool)
      (encPair encOrderedGraphPair encNat) encBool := by fun_prop
  have hc1 : ComputableInPolyTime
      (fun p : (OrderedGraph × OrderedGraph) × ℕ => p.1.1.removeIsolated.numVertices == 0)
      (encPair encOrderedGraphPair encNat) encBool :=
    unary_beq (encOrderedGraph_numVertices_polyTime
      (computableInPolyTime_removeIsolated.comp ((fst _ _).comp (fst _ _)))) (const 0)
  have hbr1 : ComputableInPolyTime
      (fun p : (OrderedGraph × OrderedGraph) × ℕ =>
        decide (p.1.1.numVertices = 0) || decide (0 < p.1.2.numVertices))
      (encPair encOrderedGraphPair encNat) encBool :=
    bool_or'
      ((unary_beq (encOrderedGraph_numVertices_polyTime ((fst _ _).comp (fst _ _)))
        (const 0)).of_enc_eq fun _ => by simp [beq_eq_decide])
      (unary_lt' (const 0) (by fun_prop))
  have hcore : ComputableInPolyTime
      (fun p : (OrderedGraph × OrderedGraph) × ℕ => matchingCoreOpt p.1.1)
      (encPair encOrderedGraphPair encNat) (encOption encOrderedGraph) :=
    computableInPolyTime_matchingCoreOpt.comp ((fst _ _).comp (fst _ _))
  have hbr2 : ComputableInPolyTime
      (fun p : (OrderedGraph × OrderedGraph) × ℕ =>
        (matchingCoreOpt p.1.1).elim false fun G' =>
          let idxs := (List.range p.1.2.numVertices).filter fun j => p.2.testBit j
          decide (idxs.length = G'.numVertices) &&
            (List.range G'.numVertices).all fun u =>
              (List.range G'.numVertices).all fun v =>
                !G'.adjBool u v || p.1.2.adjBool (idxs.getD u 0) (idxs.getD v 0))
      (encPair encOrderedGraphPair encNat) encBool := by
    refine optionElimWithInput hcore (const false) ?_
    have hidxs : ComputableInPolyTime
        (fun q : ((OrderedGraph × OrderedGraph) × ℕ) × OrderedGraph =>
          (List.range q.1.1.2.numVertices).filter fun j => q.1.2.testBit j)
        (encPair (encPair encOrderedGraphPair encNat) encOrderedGraph) (encList encUnary) :=
      filterWithInput (by fun_prop) (binary_testBit (by fun_prop) (snd _ _))
    have hpair : ComputableInPolyTime
        (fun q : ((OrderedGraph × OrderedGraph) × ℕ) × OrderedGraph =>
          ((q.1.1.2, q.2), (List.range q.1.1.2.numVertices).filter fun j => q.1.2.testBit j))
        (encPair (encPair encOrderedGraphPair encNat) encOrderedGraph)
        (encPair (encPair encOrderedGraph encOrderedGraph) (encList encUnary)) :=
      (((snd _ _).comp ((fst _ _).comp (fst _ _))).prod (snd _ _)).prod hidxs
    have hcheck : ComputableInPolyTime
        (fun s : (OrderedGraph × OrderedGraph) × List ℕ =>
          decide (s.2.length = s.1.2.numVertices) &&
            (List.range s.1.2.numVertices).all fun u =>
              (List.range s.1.2.numVertices).all fun v =>
                !s.1.2.adjBool u v || s.1.1.adjBool (s.2.getD u 0) (s.2.getD v 0))
        (encPair (encPair encOrderedGraph encOrderedGraph) (encList encUnary)) encBool := by
      refine bool_and'
        ((unary_beq ((length_list encUnary).comp (snd _ _))
          (encOrderedGraph_numVertices_polyTime ((snd _ _).comp (fst _ _)))).of_enc_eq
          fun _ => by simp [beq_eq_decide])
        (allWithInput (by fun_prop) (allWithInput (by fun_prop) ?_))
      exact bool_or'
        (bool_not.comp (OrderedGraph.computableInPolyTime_adjBool_unary
          (by fun_prop) (by fun_prop) (by fun_prop)))
        (OrderedGraph.computableInPolyTime_adjBool_unary
          (by fun_prop) (by fun_prop) (by fun_prop))
    exact hcheck.comp hpair
  exact bool_and' hM (hc1.ite hbr1 hbr2)

/-- `OrderedGraphToMatchingHom` is decidable in time `2 ^ |V(M)| · poly(|(G, M)|)`. -/
theorem orderedGraphToMatchingHom_decidableInExpTime_one :
    DecidableInExpTime OrderedGraphToMatchingHom encOrderedGraphPair
      (fun p => p.2.numVertices) 1 := by
  have hB : DecidableInExpTime
      {q : (OrderedGraph × OrderedGraph) × ℕ | checkMatchingHomMask q = true}
      (encPair encOrderedGraphPair encNat) (fun _ => 0) 0 :=
    .of_computableInPolyTime computableInPolyTime_checkMatchingHomMask (fun _ => Iff.rfl)
  have hν : ComputableInPolyTime (fun p : OrderedGraph × OrderedGraph => p.2.numVertices)
      encOrderedGraphPair encUnary := by fun_prop
  simpa using hB.of_exhaustiveSearch id' hν mem_orderedGraphToMatchingHom_iff_exists_mask
    (c := 0) (fun _ _ => Nat.zero_le _) (M := 1) (K := 0)
    (fun _ => by simp) le_rfl

/-- **Theorem 3 (`thm:matchfpt`)**: Deciding whether an ordered graph `G` admits an ordered
homomorphism to an ordered matching `M` is fixed-parameter tractable with respect to `|V(M)|`. -/
theorem orderedGraphToMatchingHom_mem_FPT :
    OrderedGraphToMatchingHom ∈ FPT encOrderedGraphPair (fun p => p.2.numVertices) :=
  orderedGraphToMatchingHom_decidableInExpTime_one.mem_FPT

/-! ### Corollary 3 (`cor:colhomommFPT`): FPT for `ColoredOrderedGraphToMatchingHom` -/

/-- Candidate check for colored ordered graphs `(G, M, r)`. -/
@[expose]
def checkColoredMatchingHomMask (p : (ColoredOrderedGraph × ColoredOrderedGraph) × ℕ) : Bool :=
  let G := p.1.1
  let M := p.1.2
  let r := p.2
  M.toOrderedGraph.isMatchingBool &&
    if G.removeIsolated.numVertices == 0 then
      decide (G.numVertices = 0) || decide (0 < M.numVertices)
    else
      (coloredMatchingCoreOpt G).elim false fun G' =>
        let idxs := (List.range M.numVertices).filter fun j => r.testBit j
        decide (idxs.length = G'.numVertices) &&
          (List.range G'.numVertices).all fun u =>
            (List.range G'.numVertices).all fun v =>
              (G'.colorOpt u v).elim true fun c =>
                (M.colorOpt (idxs.getD u 0) (idxs.getD v 0)).elim false fun c' =>
                  decide (c = c')

private theorem exists_mask_iff_hasColoredOrderedSubgraph (G' M : ColoredOrderedGraph) :
    (∃ r < 2 ^ M.numVertices,
      let idxs := (List.range M.numVertices).filter fun j => r.testBit j
      idxs.length = G'.numVertices ∧
        ∀ u < G'.numVertices, ∀ v < G'.numVertices, ∀ c : ℕ,
          G'.colorOpt u v = some c → M.colorOpt (idxs.getD u 0) (idxs.getD v 0) = some c) ↔
      HasColoredOrderedSubgraph G' M := by
  constructor
  · rintro ⟨r, -, hlen, hall⟩
    let idxs := (List.range M.numVertices).filter fun j => r.testBit j
    have hlen' : idxs.length = G'.numVertices := hlen
    have hsorted : idxs.Pairwise (· < ·) := List.pairwise_lt_range.filter _
    have hlt : ∀ i : Fin G'.numVertices, idxs[i.val]'(by omega) < M.numVertices := fun i =>
      List.mem_range.mp (List.mem_filter.mp (List.getElem_mem _)).1
    let f : Fin G'.numVertices → Fin M.numVertices := fun i => ⟨idxs[i.val]'(by omega), hlt i⟩
    refine ⟨⟨f, fun a b hab =>
        List.pairwise_iff_getElem.mp hsorted a.val b.val (by omega) (by omega) hab,
      fun {u v c} hc => ?_⟩⟩
    have h := hall u.val u.isLt v.val v.isLt c hc
    rwa [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h
  · rintro ⟨f⟩
    let bs : List Bool := (List.range M.numVertices).map fun j =>
      (List.range G'.numVertices).any fun i =>
        if hi : i < G'.numVertices then decide ((f ⟨i, hi⟩).val = j) else false
    let r : ℕ := bs.foldr Nat.bit 0
    have hr_lt : r < 2 ^ M.numVertices := (foldr_bit_lt bs).trans_eq (by simp [bs])
    have hr_bit : ∀ j, r.testBit j = bs.getD j false := testBit_foldr_bit bs
    let idxs := (List.range M.numVertices).filter fun j => r.testBit j
    have hidxs : idxs = List.ofFn (fun i : Fin G'.numVertices => (f i).val) := by
      apply list_eq_of_perm_of_pairwise_lt
      · dsimp only [idxs]
        refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _)
          (List.nodup_ofFn.mpr fun a b h => f.strictMono'.injective (Fin.ext h))).mpr fun j => ?_
        simp only [List.mem_filter, List.mem_range, List.mem_ofFn]
        constructor
        · rintro ⟨hj, hbit⟩
          rw [hr_bit j] at hbit
          simp only [bs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
            Option.map_some, Option.getD_some, List.any_eq_true, List.mem_range] at hbit
          obtain ⟨i, hi, hfi⟩ := hbit
          simp only [hi, ↓reduceDIte, decide_eq_true_eq] at hfi
          exact ⟨⟨i, hi⟩, hfi⟩
        · rintro ⟨i, rfl⟩
          refine ⟨(f i).isLt, ?_⟩
          have hiL : (f.toFun i).val < M.numVertices := (f i).isLt
          rw [hr_bit (f.toFun i).val]
          simp only [bs, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range hiL, Option.map_some, Option.getD_some,
            List.any_eq_true, List.mem_range]
          exact ⟨i.val, i.isLt, by simp [i.isLt]; rfl⟩
      · exact List.pairwise_lt_range.filter _
      · exact List.pairwise_ofFn.mpr fun a b hab => f.strictMono' hab
    refine ⟨r, hr_lt, by simp [idxs, hidxs], fun u hu v hv c hc => ?_⟩
    change M.colorOpt (idxs.getD u 0) (idxs.getD v 0) = some c
    rw [hidxs, List.getD_eq_getElem _ _ (by simp [hu]), List.getD_eq_getElem _ _ (by simp [hv]),
      List.getElem_ofFn, List.getElem_ofFn]
    exact f.map_color' hc

private theorem mem_coloredOrderedGraphToMatchingHom_iff_exists_mask
    (p : ColoredOrderedGraph × ColoredOrderedGraph) :
    p ∈ ColoredOrderedGraphToMatchingHom ↔
      ∃ r < 2 ^ p.2.numVertices, checkColoredMatchingHomMask (p, r) = true := by
  rcases p with ⟨G, M⟩
  rw [mem_coloredOrderedGraphToMatchingHom_iff]
  simp only [checkColoredMatchingHomMask, Bool.and_eq_true,
    OrderedGraph.isMatchingBool_eq_true_iff]
  constructor
  · rintro ⟨hM, hhom⟩
    by_cases h1 : G.removeIsolated.numVertices = 0
    · refine ⟨0, Nat.pow_pos (by decide : 0 < 2), hM, ?_⟩
      simp only [h1, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
      by_cases h0 : G.numVertices = 0
      · exact Or.inl h0
      · right; obtain ⟨f⟩ := hhom; by_contra hM0
        have hM0' : M.numVertices = 0 := by omega
        exact (hM0' ▸ f ⟨0, Nat.pos_of_ne_zero h0⟩).elim0
    · have h1b : (G.removeIsolated.numVertices == 0) = false := beq_false_of_ne h1
      have hG0 : G.numVertices ≠ 0 := by
        intro hz; apply h1
        rw [ColoredOrderedGraph.removeIsolated_numVertices,
          OrderedGraph.nonIsolatedVertices_of_numVertices_zero (by simpa using hz),
          List.length_nil]
      have hvalid : coloredEqvValid G.removeIsolated
          (finestMatchingEqv G.removeIsolated.toOrderedGraph) = true := by
        rw [coloredEqvValid_eq_true_iff]
        obtain ⟨f⟩ := hhom
        have hf₁ := f.comp G.removeIsolatedEmb.toColoredOrderedHom
        refine ⟨?_, ?_⟩
        · rw [eqvIsIndependent_eq_true_iff]
          intro u v huv; by_contra hnot
          let u' : Fin G.removeIsolated.numVertices := u
          let v' : Fin G.removeIsolated.numVertices := v
          have huv' : G.removeIsolated.toSimpleGraph.Adj u' v' := huv
          have heq : hf₁ u' = hf₁ v' := finestMatchingEqv_kernel_bound
            G.removeIsolated.toOrderedGraph hM hf₁.toOrderedHom u' v'
            (Bool.eq_true_of_not_eq_false hnot)
          have hadj : M.toSimpleGraph.Adj (hf₁ u') (hf₁ v') :=
            hf₁.toOrderedHom.map_rel' huv'
          rw [heq] at hadj
          exact M.toSimpleGraph.loopless.irrefl _ hadj
        · intro u a v b c₁ c₂ heq hc1 hc2
          have hfa : hf₁ u = hf₁ a := finestMatchingEqv_kernel_bound
            G.removeIsolated.toOrderedGraph hM hf₁.toOrderedHom u a heq
          have hm1 : M.colorOpt (hf₁ u).val (hf₁ v).val = some c₁ := hf₁.map_color' hc1
          have hm2 : M.colorOpt (hf₁ a).val (hf₁ b).val = some c₂ := hf₁.map_color' hc2
          have huv : M.toSimpleGraph.Adj (hf₁ u) (hf₁ v) :=
            (M.colorOpt_isSome_iff _ _).mp (by rw [hm1]; rfl)
          have hab : M.toSimpleGraph.Adj (hf₁ u) (hf₁ b) := by
            have h' : M.toSimpleGraph.Adj (hf₁ a) (hf₁ b) :=
              (M.colorOpt_isSome_iff _ _).mp (by rw [hm2]; rfl)
            rwa [← hfa] at h'
          have hvb : hf₁ v = hf₁ b := ((hM (hf₁ u)).choose_spec.2 _ huv).trans
            ((hM (hf₁ u)).choose_spec.2 _ hab).symm
          rw [hfa, hvb] at hm1; exact Option.some.inj (hm1.symm.trans hm2)
      let G₁ := coloredQuotientGraph G.removeIsolated
        (finestMatchingEqv G.removeIsolated.toOrderedGraph)
      let G' := coloredQuotientGraph G₁ (coloredMatchingCoreEqv G₁)
      have hsome : coloredMatchingCoreOpt G = some G' :=
        coloredMatchingCoreOpt_of_valid hG0 h1 hvalid
      obtain ⟨_, _, hiff⟩ := coloredMatchingCoreOpt_spec hsome
      obtain ⟨r, hr, hlen, hall⟩ :=
        (exists_mask_iff_hasColoredOrderedSubgraph G' M).mpr ((hiff M hM).mp hhom)
      refine ⟨r, hr, hM, ?_⟩
      simp only [h1b, Bool.false_eq_true, ↓reduceIte, hsome, Option.elim_some, Bool.and_eq_true,
        decide_eq_true_eq, List.all_eq_true, List.mem_range]
      refine ⟨hlen, fun u hu v hv => ?_⟩
      cases hc : G'.colorOpt u v with
      | none => simp
      | some c =>
        simp only [Option.elim_some]
        rw [hall u hu v hv c hc]; simp
  · rintro ⟨r, hr, hM, hchk⟩
    refine ⟨hM, ?_⟩
    by_cases h1 : G.removeIsolated.numVertices = 0
    · simp only [h1, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hchk
      have hnoedge : ∀ u v : Fin G.numVertices, ∀ c, G.colorOpt u.val v.val ≠ some c := by
        intro u v c hc
        have huv := (G.colorOpt_isSome_iff u v).mp (by rw [hc]; rfl)
        have hmem : u.val ∈ G.toOrderedGraph.nonIsolatedVertices :=
          OrderedGraph.mem_nonIsolatedVertices_iff.mpr ⟨u.isLt, v, huv⟩
        have hlen : G.toOrderedGraph.nonIsolatedVertices.length = 0 := h1
        rw [List.length_eq_zero_iff.mp hlen] at hmem; simp at hmem
      rcases hchk with h0 | hMpos
      · exact ⟨⟨fun v => (h0 ▸ v).elim0, fun u => (h0 ▸ u).elim0, fun {u} => (h0 ▸ u).elim0⟩⟩
      · exact ⟨⟨fun _ => ⟨0, hMpos⟩, fun _ _ _ => le_rfl,
          fun {u v c} hc => absurd hc (hnoedge u v c)⟩⟩
    · have h1b : (G.removeIsolated.numVertices == 0) = false := beq_false_of_ne h1
      simp only [h1b, Bool.false_eq_true, ↓reduceIte] at hchk
      cases hsome : coloredMatchingCoreOpt G with
      | none => simp [hsome] at hchk
      | some G' =>
        simp only [hsome, Option.elim_some, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          List.mem_range] at hchk
        obtain ⟨_, _, hiff⟩ := coloredMatchingCoreOpt_spec hsome
        apply (hiff M hM).mpr
        apply (exists_mask_iff_hasColoredOrderedSubgraph G' M).mp
        refine ⟨r, hr, hchk.1, fun u hu v hv c hc => ?_⟩
        have h := hchk.2 u hu v hv
        rw [hc] at h; simp only [Option.elim_some] at h
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at h ⊢
        cases hc' : M.colorOpt _ _ with
        | none => simp [hc'] at h
        | some c' =>
          simp only [hc', Option.elim_some, decide_eq_true_eq] at h
          rw [h]

@[fun_prop]
private theorem computableInPolyTime_checkColoredMatchingHomMask :
    ComputableInPolyTime checkColoredMatchingHomMask
      (encPair encColoredOrderedGraphPair encNat) encBool := by
  unfold checkColoredMatchingHomMask
  have hM : ComputableInPolyTime
      (fun p : (ColoredOrderedGraph × ColoredOrderedGraph) × ℕ =>
        p.1.2.toOrderedGraph.isMatchingBool)
      (encPair encColoredOrderedGraphPair encNat) encBool := by fun_prop
  have hc1 : ComputableInPolyTime
      (fun p : (ColoredOrderedGraph × ColoredOrderedGraph) × ℕ =>
        p.1.1.removeIsolated.numVertices == 0)
      (encPair encColoredOrderedGraphPair encNat) encBool :=
    unary_beq (encColoredOrderedGraph_numVertices_polyTime
      (computableInPolyTime_coloredRemoveIsolated.comp ((fst _ _).comp (fst _ _)))) (const 0)
  have hbr1 : ComputableInPolyTime
      (fun p : (ColoredOrderedGraph × ColoredOrderedGraph) × ℕ =>
        decide (p.1.1.numVertices = 0) || decide (0 < p.1.2.numVertices))
      (encPair encColoredOrderedGraphPair encNat) encBool :=
    bool_or'
      ((unary_beq (encColoredOrderedGraph_numVertices_polyTime ((fst _ _).comp (fst _ _)))
        (const 0)).of_enc_eq fun _ => by simp [beq_eq_decide])
      (unary_lt' (const 0) (by fun_prop))
  have hcore : ComputableInPolyTime
      (fun p : (ColoredOrderedGraph × ColoredOrderedGraph) × ℕ => coloredMatchingCoreOpt p.1.1)
      (encPair encColoredOrderedGraphPair encNat) (encOption encColoredOrderedGraph) :=
    computableInPolyTime_coloredMatchingCoreOpt.comp ((fst _ _).comp (fst _ _))
  have hbr2 : ComputableInPolyTime
      (fun p : (ColoredOrderedGraph × ColoredOrderedGraph) × ℕ =>
        (coloredMatchingCoreOpt p.1.1).elim false fun G' =>
          let idxs := (List.range p.1.2.numVertices).filter fun j => p.2.testBit j
          decide (idxs.length = G'.numVertices) &&
            (List.range G'.numVertices).all fun u =>
              (List.range G'.numVertices).all fun v =>
                (G'.colorOpt u v).elim true fun c =>
                  (p.1.2.colorOpt (idxs.getD u 0) (idxs.getD v 0)).elim false fun c' =>
                    decide (c = c'))
      (encPair encColoredOrderedGraphPair encNat) encBool := by
    refine optionElimWithInput hcore (const false) ?_
    have hidxs : ComputableInPolyTime
        (fun q : ((ColoredOrderedGraph × ColoredOrderedGraph) × ℕ) × ColoredOrderedGraph =>
          (List.range q.1.1.2.numVertices).filter fun j => q.1.2.testBit j)
        (encPair (encPair encColoredOrderedGraphPair encNat) encColoredOrderedGraph)
        (encList encUnary) :=
      filterWithInput (by fun_prop) (binary_testBit (by fun_prop) (snd _ _))
    have hpair : ComputableInPolyTime
        (fun q : ((ColoredOrderedGraph × ColoredOrderedGraph) × ℕ) × ColoredOrderedGraph =>
          ((q.1.1.2, q.2), (List.range q.1.1.2.numVertices).filter fun j => q.1.2.testBit j))
        (encPair (encPair encColoredOrderedGraphPair encNat) encColoredOrderedGraph)
        (encPair (encPair encColoredOrderedGraph encColoredOrderedGraph) (encList encUnary)) :=
      (((snd _ _).comp ((fst _ _).comp (fst _ _))).prod (snd _ _)).prod hidxs
    have hcheck : ComputableInPolyTime
        (fun s : (ColoredOrderedGraph × ColoredOrderedGraph) × List ℕ =>
          decide (s.2.length = s.1.2.numVertices) &&
            (List.range s.1.2.numVertices).all fun u =>
              (List.range s.1.2.numVertices).all fun v =>
                (s.1.2.colorOpt u v).elim true fun c =>
                  (s.1.1.colorOpt (s.2.getD u 0) (s.2.getD v 0)).elim false fun c' =>
                    decide (c = c'))
        (encPair (encPair encColoredOrderedGraph encColoredOrderedGraph) (encList encUnary))
        encBool := by
      exact bool_and'
        ((unary_beq ((length_list encUnary).comp (snd _ _))
          (encColoredOrderedGraph_numVertices_polyTime ((snd _ _).comp (fst _ _)))).of_enc_eq
          fun _ => by simp [beq_eq_decide])
        (allWithInput (by fun_prop) (allWithInput (by fun_prop)
          (optionElimWithInput
            (ColoredOrderedGraph.computableInPolyTime_colorOpt_unary
              (by fun_prop) (by fun_prop) (by fun_prop))
            (const true)
            (optionElimWithInput
              (ColoredOrderedGraph.computableInPolyTime_colorOpt_unary
                (by fun_prop) (by fun_prop) (by fun_prop))
              (const false)
              ((((snd _ _).comp (fst _ _)).beq (snd _ _)).of_enc_eq
                fun _ => by simp [beq_eq_decide])))))
    exact hcheck.comp hpair
  exact bool_and' hM (hc1.ite hbr1 hbr2)

/-- `ColoredOrderedGraphToMatchingHom` is decidable in time `2 ^ |V(M)| · poly(|(G, M)|)`. -/
theorem coloredOrderedGraphToMatchingHom_decidableInExpTime_one :
    DecidableInExpTime ColoredOrderedGraphToMatchingHom encColoredOrderedGraphPair
      (fun p => p.2.numVertices) 1 := by
  have hB : DecidableInExpTime
      {q : (ColoredOrderedGraph × ColoredOrderedGraph) × ℕ |
        checkColoredMatchingHomMask q = true}
      (encPair encColoredOrderedGraphPair encNat) (fun _ => 0) 0 :=
    .of_computableInPolyTime computableInPolyTime_checkColoredMatchingHomMask (fun _ => Iff.rfl)
  have hν : ComputableInPolyTime
      (fun p : ColoredOrderedGraph × ColoredOrderedGraph => p.2.numVertices)
      encColoredOrderedGraphPair encUnary := by fun_prop
  simpa using hB.of_exhaustiveSearch id' hν mem_coloredOrderedGraphToMatchingHom_iff_exists_mask
    (c := 0) (fun _ _ => Nat.zero_le _) (M := 1) (K := 0)
    (fun _ => by simp) le_rfl

/-- **Corollary 3 (`cor:colhomommFPT`)**: Deciding whether a colored ordered graph `G` admits a
colored ordered homomorphism to a colored ordered matching `M` is fixed-parameter tractable with
respect to `|V(M)|`. -/
theorem coloredOrderedGraphToMatchingHom_mem_FPT :
    ColoredOrderedGraphToMatchingHom ∈
      FPT encColoredOrderedGraphPair (fun p => p.2.numVertices) :=
  coloredOrderedGraphToMatchingHom_decidableInExpTime_one.mem_FPT

end Papers.arxiv_2511_23093
