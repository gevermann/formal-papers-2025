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

public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.PCP.Approximation.SetCover.ApproxReduction

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# Encoded Computational Models for Hub Covering Variants 2 and 3

Defines the Turing-machine encoded instances, polynomial-time feasibility verifiers, and
`Cslib.Complexity.MinOptProblem` interfaces for Hub Covering Problem Variant 3 (`SAMA3Instance`,
`minSAMA3`, `minUnweightedSAMA3`, `minCapSAMA3`) and Variant 2 (`HCP2Instance`, `minMA2`,
`minCapMA2`, `minSA2`, `minCapSA2`) from Section 2 (`main.tex`,
lines 188–351).

Also proves:
* `SAMA3Instance.sa3_iff_ma3`: equivalence of SA 3 and MA 3 (`main.tex:323`).
* `exists_ma2_feasible_not_sa2_feasible`: counterexample to the reversed passing remark at
  `main.tex:266`.
* `P_eq_NP_of_feasible_npHard_of_approx`: general principle showing any polynomial-time
  approximation algorithm for a minimization problem with NP-hard feasibility and a polynomial-time
  feasibility verifier implies `P = NP`.
-/

public section

namespace Papers.arxiv_2503_02566

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Shared hub-cost utilities -/

/-- Total cost of a list of hub indices under `hubCosts`. -/
@[expose] def hubListCost (hubCosts : List ℕ) (Y : List ℕ) : ℕ :=
  (Y.map fun h => hubCosts.getD h 0).sum

/-- Total cost of a `Finset` of hub indices under `hubCosts`. -/
@[expose] def hubSetCost (hubCosts : List ℕ) (C : Finset (Fin hubCosts.length)) : ℕ :=
  ∑ h ∈ C, hubCosts[h]

/-- `ComputableInPolyTime` for `hubListCost`. -/
@[fun_prop] theorem computableInPolyTime_hubListCost {γ : Type} {enc : γ ↪ List Bool}
    {c : γ → List ℕ} {Y : γ → List ℕ}
    (hc : ComputableInPolyTime c enc (encList encNat))
    (hY : ComputableInPolyTime Y enc (encList encNat)) :
    ComputableInPolyTime (fun x => hubListCost (c x) (Y x)) enc encNat := by
  unfold hubListCost
  exact binary_sum.comp (mapWithInput hY (listGetD_binary 0
    (hc.comp (fst enc encNat)) (snd enc encNat)))

/-- Sum over `I.toFinset` is bounded above by the list sum over `I`. -/
theorem sum_toFinset_le_list_sum (I : List ℕ) (f : ℕ → ℕ) :
    ∑ x ∈ I.toFinset, f x ≤ (I.map f).sum := by
  rw [← List.toFinset_dedup, List.sum_toFinset f (List.nodup_dedup I)]
  exact ((List.dedup_sublist I).map f).sum_le_sum (fun _ _ => Nat.zero_le _)

/-- Filtering `Fin hubCosts.length` by membership in `Y.toFinset` has cost at most
`hubListCost hubCosts Y`. -/
theorem hubSetCost_filter_le_hubListCost (hubCosts Y : List ℕ) :
    hubSetCost hubCosts
      (Finset.univ.filter fun h : Fin hubCosts.length => (h : ℕ) ∈ Y.toFinset) ≤
      hubListCost hubCosts Y := by
  rw [hubSetCost, hubListCost]
  let f (i : ℕ) := hubCosts.getD i 0
  calc ∑ i ∈ Finset.univ.filter (fun h : Fin hubCosts.length => (h : ℕ) ∈ Y.toFinset),
        hubCosts[i]
      = ∑ x ∈ Finset.image Fin.val
          (Finset.univ.filter fun h : Fin hubCosts.length => (h : ℕ) ∈ Y.toFinset), f x := by
        rw [Finset.sum_image fun _ _ _ _ h => Fin.ext h]
        exact Finset.sum_congr rfl fun i _ => (List.getD_eq_getElem hubCosts 0 i.isLt).symm
    _ ≤ ∑ x ∈ Y.toFinset, f x :=
        Finset.sum_le_sum_of_subset fun x hx => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
          exact (Finset.mem_filter.1 hi).2
    _ ≤ (Y.map f).sum := sum_toFinset_le_list_sum Y f

/-- `hubListCost` of `(C.image Fin.val).toList` equals `hubSetCost hubCosts C`. -/
theorem hubListCost_finset_toList (hubCosts : List ℕ) (C : Finset (Fin hubCosts.length)) :
    hubListCost hubCosts (C.image Fin.val).toList = hubSetCost hubCosts C := by
  rw [hubListCost, ← List.sum_toFinset _ (Finset.nodup_toList _)]
  have hset : (C.image Fin.val).toList.toFinset = C.image Fin.val := by ext x; simp
  rw [hset, Finset.sum_image (fun _ _ _ _ h => Fin.ext h), hubSetCost]
  exact Finset.sum_congr rfl fun i _ => List.getD_eq_getElem hubCosts 0 i.isLt

/-- All hub costs equal `1` (the unweighted HCP special case). -/
@[expose] def IsUnweighted (hubCosts : List ℕ) : Prop :=
  ∀ c ∈ hubCosts, c = 1

/-- Under `IsUnweighted hubCosts`, `hubListCost` equals `Y.length` whenever all indices in `Y` are
in range. -/
theorem hubListCost_eq_length_of_unweighted {hubCosts Y : List ℕ} (hu : IsUnweighted hubCosts)
    (hlt : ∀ h ∈ Y, h < hubCosts.length) :
    hubListCost hubCosts Y = Y.length := by
  rw [hubListCost]
  calc (Y.map fun h => hubCosts.getD h 0).sum
      = (Y.map fun _ => 1).sum := congrArg List.sum <| List.map_congr_left fun h hh => by
          rw [List.getD_eq_getElem hubCosts 0 (hlt h hh)]
          exact hu _ (List.getElem_mem _)
    _ = Y.length := by simp

/-- Under `IsUnweighted hubCosts`, `hubSetCost` equals `C.card`. -/
theorem hubSetCost_eq_card_of_unweighted {hubCosts : List ℕ} (hu : IsUnweighted hubCosts)
    (C : Finset (Fin hubCosts.length)) :
    hubSetCost hubCosts C = C.card := by
  rw [hubSetCost]
  calc ∑ h ∈ C, hubCosts[h]
      = ∑ _h ∈ C, 1 := Finset.sum_congr rfl fun h _ => hu _ (List.getElem_mem h.isLt)
    _ = C.card := by simp

@[simp] theorem hubListCost_nil (hubCosts : List ℕ) : hubListCost hubCosts [] = 0 := by
  simp [hubListCost]

@[simp] theorem hubListCost_cons (hubCosts : List ℕ) (h : ℕ) (Y : List ℕ) :
    hubListCost hubCosts (h :: Y) = hubCosts.getD h 0 + hubListCost hubCosts Y := by
  simp [hubListCost]

@[simp] theorem hubListCost_append (hubCosts Y₁ Y₂ : List ℕ) :
    hubListCost hubCosts (Y₁ ++ Y₂) = hubListCost hubCosts Y₁ + hubListCost hubCosts Y₂ := by
  simp [hubListCost]

/-- Congruence of `hubListCost` with an arbitrary weight function `f` on entries of `Y`. -/
theorem hubListCost_map_congr {hubCosts Y : List ℕ} {f : ℕ → ℕ}
    (hf : ∀ h ∈ Y, hubCosts.getD h 0 = f h) :
    hubListCost hubCosts Y = (Y.map f).sum := by
  rw [hubListCost]
  exact congrArg List.sum (List.map_congr_left hf)

/-- `hubListCost` on a list of `Fin` hub indices equals the sum of their `getD` costs. -/
theorem hubListCost_map_fin_val (hubCosts : List ℕ) (l : List (Fin hubCosts.length)) :
    hubListCost hubCosts (l.map Fin.val) = (l.map fun h => hubCosts.getD h.1 0).sum := by
  rw [hubListCost, List.map_map]
  rfl

/-- Cost of opening a singleton hub set `{h}` equals `hubCosts[h]`. -/
@[simp] theorem hubSetCost_singleton (hubCosts : List ℕ) (h : Fin hubCosts.length) :
    hubSetCost hubCosts {h} = hubCosts[h] := by
  simp [hubSetCost]

/-- Cost of opening a pair `{h, h'}` of distinct hubs equals `hubCosts[h] + hubCosts[h']`. -/
theorem hubSetCost_pair (hubCosts : List ℕ) {h h' : Fin hubCosts.length} (hne : h ≠ h') :
    hubSetCost hubCosts {h, h'} = hubCosts[h] + hubCosts[h'] := by
  simp [hubSetCost, Finset.sum_pair hne]

/-- Monotonicity of `hubSetCost` under subset inclusion. -/
theorem hubSetCost_mono (hubCosts : List ℕ) {C₁ C₂ : Finset (Fin hubCosts.length)}
    (hsub : C₁ ⊆ C₂) :
    hubSetCost hubCosts C₁ ≤ hubSetCost hubCosts C₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _

/-- Cost of opening a pair `{h, h'}` of hubs is at most `hubCosts[h] + hubCosts[h']`. -/
theorem hubSetCost_pair_le (hubCosts : List ℕ) (h h' : Fin hubCosts.length) :
    hubSetCost hubCosts {h, h'} ≤ hubCosts[h] + hubCosts[h'] := by
  by_cases heq : h = h'
  · subst heq; simp [hubSetCost]
  · simp [hubSetCost, Finset.sum_pair heq]

/-- Congruence of `hubSetCost` with any function `f` agreeing with `hubCosts` on `C`. -/
theorem hubSetCost_congr_sum {hubCosts : List ℕ} {C : Finset (Fin hubCosts.length)}
    {f : Fin hubCosts.length → ℕ} (hf : ∀ h ∈ C, hubCosts[h] = f h) :
    hubSetCost hubCosts C = ∑ h ∈ C, f h :=
  Finset.sum_congr rfl hf

/-- Indicator-sum expansion of `hubSetCost` over `Finset.univ`. -/
theorem hubSetCost_eq_sum_ite (hubCosts : List ℕ) (C : Finset (Fin hubCosts.length)) :
    hubSetCost hubCosts C = ∑ h : Fin hubCosts.length, if h ∈ C then hubCosts[h] else 0 := by
  have hsub : Finset.univ.filter (· ∈ C) = C := by ext x; simp
  rw [hubSetCost, ← Finset.sum_filter, hsub]

/-- Solution encoding `(openHubs, branchAssign)` for Single Allocation variants (SA 1 / SA 2). -/
abbrev encSASolution : List ℕ × List ℕ ↪ List Bool :=
  encPair (encList encNat) (encList encNat)

/-! ### Variant 3: SA/MA 3 -/

/-- Encoded instance of Hub Covering Problem Variant 3 (SA/MA 3) on a bipartite unweighted graph:
`numBranches` branches `0, …, numBranches - 1`, potential hubs `0, …, hubCosts.length - 1` with
setup costs `hubCosts`, and branch-to-hub edges `bhEdges` (`main.tex:319–341`). -/
@[ext]
structure SAMA3Instance where
  /-- Number of branches `|B|` (encoded in unary). -/
  numBranches : ℕ
  /-- Setup costs of potential hubs `H = Fin hubCosts.length`. -/
  hubCosts : List ℕ
  /-- Bipartite branch-to-hub edges `(b, h)`. -/
  bhEdges : List (ℕ × ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Framed Turing-machine encoding of `SAMA3Instance`. -/
enc_structure encSAMA3 : SAMA3Instance where
  numBranches : encUnary,
  hubCosts : (encList encNat),
  bhEdges : (encList (encPair encNat encNat))

namespace SAMA3Instance

/-- Boolean adjacency test for branch `b` and hub `h`. -/
@[expose] def bhAdjBool (I : SAMA3Instance) (b h : ℕ) : Bool :=
  decide ((b, h) ∈ I.bhEdges)

/-- Characterization of `SAMA3Instance.bhAdjBool`. -/
theorem bhAdjBool_eq_true_iff (I : SAMA3Instance) (b h : ℕ) :
    I.bhAdjBool b h = true ↔ (b, h) ∈ I.bhEdges :=
  decide_eq_true_iff

/-- `bhAdjBool` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_bhAdjBool :
    ComputableInPolyTime (fun p : SAMA3Instance × (ℕ × ℕ) => p.1.bhAdjBool p.2.1 p.2.2)
      (encPair encSAMA3 (encPair encNat encNat)) encBool := by
  unfold bhAdjBool
  fun_prop

/-- Combinatorial SA 3 feasibility: open hub set `C` admits a single-allocation assignment
`a : Fin I.numBranches → Fin I.hubCosts.length` into `C`. -/
@[expose] def IsSA3Cover (I : SAMA3Instance) (C : Finset (Fin I.hubCosts.length)) : Prop :=
  ∃ a : Fin I.numBranches → Fin I.hubCosts.length,
    ∀ b, a b ∈ C ∧ (b.1, (a b).1) ∈ I.bhEdges

/-- Combinatorial MA 3 feasibility: every branch `b < I.numBranches` is connected to at least one
open hub in `C`. -/
@[expose] def IsMA3Cover (I : SAMA3Instance) (C : Finset (Fin I.hubCosts.length)) : Prop :=
  ∀ b : Fin I.numBranches, ∃ h ∈ C, (b.1, h.1) ∈ I.bhEdges

/-- Equivalence of SA 3 and MA 3 (`main.tex:323`). -/
theorem sa3_iff_ma3 (I : SAMA3Instance) (C : Finset (Fin I.hubCosts.length)) :
    I.IsSA3Cover C ↔ I.IsMA3Cover C := by
  constructor
  · rintro ⟨a, ha⟩ b
    exact ⟨a b, (ha b).1, (ha b).2⟩
  · intro h
    classical
    exact ⟨fun b => (h b).choose, fun b => (h b).choose_spec⟩

/-- `I` admits a feasible SA/MA 3 hub set. -/
@[expose] def Feasible (I : SAMA3Instance) : Prop :=
  ∃ C : Finset (Fin I.hubCosts.length), I.IsMA3Cover C

/-- Capacitated SA/MA 3 feasibility with hub budget `p`: admits a cover of cardinality `≤ p`. -/
@[expose] def CapFeasible (I : SAMA3Instance) (p : ℕ) : Prop :=
  ∃ C : Finset (Fin I.hubCosts.length), I.IsMA3Cover C ∧ C.card ≤ p

/-- Executable feasibility check for an open-hub list `Y` in SA/MA 3. -/
@[expose] def isFeasibleList (I : SAMA3Instance) (Y : List ℕ) : Bool :=
  Y.all (fun h => decide (h < I.hubCosts.length)) &&
    (List.range I.numBranches).all fun b => Y.any fun h => I.bhAdjBool b h

/-- Specification of `isFeasibleList`. -/
theorem isFeasibleList_eq_true_iff (I : SAMA3Instance) (Y : List ℕ) :
    I.isFeasibleList Y = true ↔
      (∀ h ∈ Y, h < I.hubCosts.length) ∧
        ∀ b : Fin I.numBranches, ∃ h ∈ Y, (b.1, h) ∈ I.bhEdges := by
  simp only [isFeasibleList, bhAdjBool, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, List.mem_range]
  refine ⟨fun ⟨hb, hcov⟩ => ⟨hb, fun b => hcov b.1 b.isLt⟩,
    fun ⟨hb, hcov⟩ => ⟨hb, fun b hblt => hcov ⟨b, hblt⟩⟩⟩

/-- `isFeasibleList` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_isFeasibleList :
    ComputableInPolyTime (fun p : SAMA3Instance × List ℕ => p.1.isFeasibleList p.2)
      (encPair encSAMA3 (encList encNat)) encBool := by
  unfold isFeasibleList bhAdjBool
  have h1 : ComputableInPolyTime
      (fun p : SAMA3Instance × List ℕ => p.2.all fun h => decide (h < p.1.hubCosts.length))
      (encPair encSAMA3 (encList encNat)) encBool := by
    refine ComputableInPolyTime.allWithInput (snd _ _) ?_
    exact binary_lt' (snd _ _)
      (ComputableInPolyTime.unary_to_binary.comp
        ((length_list encNat).comp (encSAMA3_hubCosts_polyTime ((fst _ _).comp (fst _ _)))))
  have h2 : ComputableInPolyTime
      (fun p : SAMA3Instance × List ℕ =>
        (List.range p.1.numBranches).all fun b => p.2.any fun h => decide ((b, h) ∈ p.1.bhEdges))
      (encPair encSAMA3 (encList encNat)) encBool := by
    have hrange : ComputableInPolyTime
        (fun p : SAMA3Instance × List ℕ => List.range p.1.numBranches)
        (encPair encSAMA3 (encList encNat)) (encList encUnary) :=
      ComputableInPolyTime.range.comp (encSAMA3_numBranches_polyTime (fst _ _))
    refine ComputableInPolyTime.allWithInput hrange ?_
    refine ComputableInPolyTime.anyWithInput ((snd _ _).comp (fst _ _)) ?_
    have hpair : ComputableInPolyTime
        (fun q : ((SAMA3Instance × List ℕ) × ℕ) × ℕ => (q.1.2, q.2))
        (encPair (encPair (encPair encSAMA3 (encList encNat)) encUnary) encNat)
        (encPair encNat encNat) :=
      (ComputableInPolyTime.unary_to_binary.comp
        ((snd (encPair encSAMA3 (encList encNat)) encUnary).comp (fst _ _))).prod (snd _ _)
    have hedges : ComputableInPolyTime
        (fun q : ((SAMA3Instance × List ℕ) × ℕ) × ℕ => q.1.1.1.bhEdges)
        (encPair (encPair (encPair encSAMA3 (encList encNat)) encUnary) encNat)
        (encList (encPair encNat encNat)) :=
      encSAMA3_bhEdges_polyTime ((fst _ _).comp ((fst _ _).comp (fst _ _)))
    exact decide_mem hedges hpair
  exact ComputableInPolyTime.bool_and' h1 h2

/-- Minimum hub-opening cost of a feasible SA/MA 3 cover (or `0` if infeasible). -/
noncomputable def optCost (I : SAMA3Instance) : ℕ :=
  by
  classical
  exact if h : I.Feasible then
    Nat.find (⟨hubSetCost I.hubCosts h.choose, h.choose, h.choose_spec, le_rfl⟩ :
      ∃ w : ℕ, ∃ C : Finset (Fin I.hubCosts.length), I.IsMA3Cover C ∧ hubSetCost I.hubCosts C ≤ w)
  else 0

/-- Lower bound property of `optCost`. -/
theorem optCost_le {I : SAMA3Instance} {C : Finset (Fin I.hubCosts.length)}
    (hC : I.IsMA3Cover C) : I.optCost ≤ hubSetCost I.hubCosts C := by
  classical
  have hF : I.Feasible := ⟨C, hC⟩
  rw [optCost, dite_eq_left hF]
  exact Nat.find_min' _ ⟨C, hC, le_rfl⟩

/-- `optCost` is `0` when infeasible. -/
theorem optCost_eq_zero_of_not_feasible {I : SAMA3Instance} (h : ¬ I.Feasible) :
    I.optCost = 0 := by
  classical
  rw [optCost, dite_eq_right h]

/-- Attainment of `optCost` on feasible instances. -/
theorem exists_optCost {I : SAMA3Instance} (hI : I.Feasible) :
    ∃ C : Finset (Fin I.hubCosts.length), I.IsMA3Cover C ∧ hubSetCost I.hubCosts C = I.optCost := by
  classical
  rw [optCost, dite_eq_left hI]
  generalize_proofs h
  obtain ⟨C, hC, hle⟩ := Nat.find_spec h
  exact ⟨C, hC, le_antisymm hle (Nat.find_min' h ⟨C, hC, le_rfl⟩)⟩

/-- Minimum hub-opening cost of a capacitated SA/MA 3 cover of size `≤ p` (or `0` if infeasible). -/
noncomputable def capOptCost (I : SAMA3Instance) (p : ℕ) : ℕ :=
  by
  classical
  exact if h : I.CapFeasible p then
    Nat.find (⟨hubSetCost I.hubCosts h.choose, h.choose, h.choose_spec.1, h.choose_spec.2, le_rfl⟩ :
      ∃ w : ℕ, ∃ C : Finset (Fin I.hubCosts.length),
        I.IsMA3Cover C ∧ C.card ≤ p ∧ hubSetCost I.hubCosts C ≤ w)
  else 0

/-- Lower bound property of `capOptCost`. -/
theorem capOptCost_le {I : SAMA3Instance} {p : ℕ} {C : Finset (Fin I.hubCosts.length)}
    (hC : I.IsMA3Cover C) (hcard : C.card ≤ p) :
    I.capOptCost p ≤ hubSetCost I.hubCosts C := by
  classical
  have hF : I.CapFeasible p := ⟨C, hC, hcard⟩
  rw [capOptCost, dite_eq_left hF]
  exact Nat.find_min' _ ⟨C, hC, hcard, le_rfl⟩

/-- `capOptCost` is `0` when infeasible. -/
theorem capOptCost_eq_zero_of_not_feasible {I : SAMA3Instance} {p : ℕ} (h : ¬ I.CapFeasible p) :
    I.capOptCost p = 0 := by
  classical
  rw [capOptCost, dite_eq_right h]

/-- Attainment of `capOptCost` on feasible capacitated instances. -/
theorem exists_capOptCost {I : SAMA3Instance} {p : ℕ} (hI : I.CapFeasible p) :
    ∃ C : Finset (Fin I.hubCosts.length),
      I.IsMA3Cover C ∧ C.card ≤ p ∧ hubSetCost I.hubCosts C = I.capOptCost p := by
  classical
  rw [capOptCost, dite_eq_left hI]
  generalize_proofs h
  obtain ⟨C, hC, hcard, hle⟩ := Nat.find_spec h
  exact ⟨C, hC, hcard, le_antisymm hle (Nat.find_min' h ⟨C, hC, hcard, le_rfl⟩)⟩

/-- Convert a feasible list `Y` into a covering `Finset (Fin I.hubCosts.length)`. -/
theorem isMA3Cover_of_isFeasibleList {I : SAMA3Instance} {Y : List ℕ}
    (hY : I.isFeasibleList Y = true) :
    I.IsMA3Cover (Finset.univ.filter fun h : Fin I.hubCosts.length => (h : ℕ) ∈ Y.toFinset) := by
  obtain ⟨hlt, hcov⟩ := (I.isFeasibleList_eq_true_iff Y).1 hY
  intro b
  obtain ⟨h, hhY, hbh⟩ := hcov b
  exact ⟨⟨h, hlt h hhY⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, List.mem_toFinset.2 hhY⟩, hbh⟩

end SAMA3Instance

/-- `MinOptProblem` for weighted SA/MA 3. -/
@[expose, simps cost opt] noncomputable def minSAMA3 : MinOptProblem SAMA3Instance (List ℕ) where
  IsValid := SAMA3Instance.Feasible
  Feasible I Y := I.isFeasibleList Y = true
  cost I Y := (hubListCost I.hubCosts Y : ℝ)
  opt I := (I.optCost : ℝ)
  opt_le I Y _ hY := by
    exact_mod_cast (SAMA3Instance.optCost_le
      (SAMA3Instance.isMA3Cover_of_isFeasibleList hY)).trans
      (hubSetCost_filter_le_hubListCost I.hubCosts Y)
  exists_opt I hI := by
    obtain ⟨C, hC, hcost⟩ := SAMA3Instance.exists_optCost hI
    refine ⟨(C.image Fin.val).toList, (I.isFeasibleList_eq_true_iff _).2 ⟨?_, ?_⟩, ?_⟩
    · intro h hh
      rw [Finset.mem_toList] at hh
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hh
      exact j.isLt
    · intro b
      obtain ⟨j, hjC, hbj⟩ := hC b
      exact ⟨j.1, Finset.mem_toList.2 (Finset.mem_image.2 ⟨j, hjC, rfl⟩), hbj⟩
    · exact_mod_cast (hubListCost_finset_toList I.hubCosts C).trans hcost

theorem minSAMA3_feasible (I : SAMA3Instance) (Y : List ℕ) :
    minSAMA3.Feasible I Y ↔ I.isFeasibleList Y = true := Iff.rfl

/-- `MinOptProblem` for unweighted SA/MA 3 (`c_h = 1` for every hub `h`). -/
@[expose, simps cost opt] noncomputable def minUnweightedSAMA3 :
    MinOptProblem SAMA3Instance (List ℕ) where
  IsValid I := IsUnweighted I.hubCosts ∧ I.Feasible
  Feasible I Y := I.isFeasibleList Y = true
  cost I Y := (hubListCost I.hubCosts Y : ℝ)
  opt I := (I.optCost : ℝ)
  opt_le I Y hI hY := minSAMA3.opt_le I Y hI.2 hY
  exists_opt I hI := minSAMA3.exists_opt I hI.2

theorem minUnweightedSAMA3_feasible (I : SAMA3Instance) (Y : List ℕ) :
    minUnweightedSAMA3.Feasible I Y ↔ I.isFeasibleList Y = true := Iff.rfl

/-- `MinOptProblem` for capacitated SA/MA 3 (instance `(I, p)` with `|Y| ≤ p`). -/
@[expose, simps cost opt] noncomputable def minCapSAMA3 :
    MinOptProblem (SAMA3Instance × ℕ) (List ℕ) where
  IsValid q := q.1.CapFeasible q.2
  Feasible q Y := q.1.isFeasibleList Y = true ∧ Y.length ≤ q.2
  cost q Y := (hubListCost q.1.hubCosts Y : ℝ)
  opt q := (q.1.capOptCost q.2 : ℝ)
  opt_le q Y _ hY := by
    have hcard : (Finset.univ.filter fun h : Fin q.1.hubCosts.length =>
        (h : ℕ) ∈ Y.toFinset).card ≤ q.2 :=
      ((card_filter_mem_le_card Y.toFinset).trans (List.toFinset_card_le Y)).trans hY.2
    exact_mod_cast (SAMA3Instance.capOptCost_le
      (SAMA3Instance.isMA3Cover_of_isFeasibleList hY.1) hcard).trans
      (hubSetCost_filter_le_hubListCost q.1.hubCosts Y)
  exists_opt q hq := by
    obtain ⟨C, hC, hcard, hcost⟩ := SAMA3Instance.exists_capOptCost hq
    refine ⟨(C.image Fin.val).toList, ⟨(q.1.isFeasibleList_eq_true_iff _).2 ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro h hh
      rw [Finset.mem_toList] at hh
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hh
      exact j.isLt
    · intro b
      obtain ⟨j, hjC, hbj⟩ := hC b
      exact ⟨j.1, Finset.mem_toList.2 (Finset.mem_image.2 ⟨j, hjC, rfl⟩), hbj⟩
    · simpa [Finset.length_toList, Finset.card_image_of_injective _ Fin.val_injective] using hcard
    · exact_mod_cast (hubListCost_finset_toList q.1.hubCosts C).trans hcost

theorem minCapSAMA3_feasible (q : SAMA3Instance × ℕ) (Y : List ℕ) :
    minCapSAMA3.Feasible q Y ↔ q.1.isFeasibleList Y = true ∧ Y.length ≤ q.2 := Iff.rfl

/-! ### Variant 2: MA 2 and SA 2 -/

/-- Encoded instance of Hub Covering Problem Variant 2 (SA 2 / MA 2) on an unweighted graph
(`main.tex:289–316`). Hub-to-hub edges `hhEdges` are treated symmetrically, and single-hub tours
(`h = h'`) are always valid (`d_{hh} = 0`). -/
@[ext]
structure HCP2Instance where
  /-- Number of branches `|B|` (encoded in unary). -/
  numBranches : ℕ
  /-- Setup costs of potential hubs `H = Fin hubCosts.length`. -/
  hubCosts : List ℕ
  /-- Branch-to-hub edges `(b, h)`. -/
  bhEdges : List (ℕ × ℕ)
  /-- Undirected hub-to-hub edges `(h, h')`. -/
  hhEdges : List (ℕ × ℕ)
  /-- Delivery tasks `(b, b') ∈ τ`. -/
  tasks : List (ℕ × ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Framed Turing-machine encoding of `HCP2Instance`. -/
enc_structure encHCP2 : HCP2Instance where
  numBranches : encUnary,
  hubCosts : (encList encNat),
  bhEdges : (encList (encPair encNat encNat)),
  hhEdges : (encList (encPair encNat encNat)),
  tasks : (encList (encPair encNat encNat))

namespace HCP2Instance

/-- Boolean branch-to-hub adjacency test in Variant 2. -/
@[expose] def bhAdjBool (I : HCP2Instance) (b h : ℕ) : Bool :=
  decide ((b, h) ∈ I.bhEdges)

/-- Boolean symmetric hub-to-hub adjacency test in Variant 2. -/
@[expose] def hhAdjBool (I : HCP2Instance) (h h' : ℕ) : Bool :=
  decide ((h, h') ∈ I.hhEdges) || decide ((h', h) ∈ I.hhEdges)

/-- Boolean hub-to-hub tour validity (1-hub tour `h = h'` or undirected hub-to-hub edge). -/
@[expose] def hhTourValidBool (I : HCP2Instance) (h h' : ℕ) : Bool :=
  decide (h = h') || I.hhAdjBool h h'

/-- Boolean full tour validity `(b, h, h', b')` in Variant 2. -/
@[expose] def tourValidBool (I : HCP2Instance) (b h h' b' : ℕ) : Bool :=
  I.bhAdjBool b h && I.bhAdjBool b' h' && I.hhTourValidBool h h'

/-- Symmetry of `hhAdjBool`. -/
theorem hhAdjBool_symm (I : HCP2Instance) (h h' : ℕ) : I.hhAdjBool h h' = I.hhAdjBool h' h := by
  simp [hhAdjBool, Bool.or_comm]

/-- Characterization of `HCP2Instance.bhAdjBool`. -/
theorem bhAdjBool_eq_true_iff (I : HCP2Instance) (b h : ℕ) :
    I.bhAdjBool b h = true ↔ (b, h) ∈ I.bhEdges :=
  decide_eq_true_iff

/-- Characterization of `HCP2Instance.hhAdjBool`. -/
theorem hhAdjBool_eq_true_iff (I : HCP2Instance) (h h' : ℕ) :
    I.hhAdjBool h h' = true ↔ (h, h') ∈ I.hhEdges ∨ (h', h) ∈ I.hhEdges := by
  simp [hhAdjBool]

/-- Characterization of `HCP2Instance.hhTourValidBool`. -/
theorem hhTourValidBool_eq_true_iff (I : HCP2Instance) (h h' : ℕ) :
    I.hhTourValidBool h h' = true ↔ h = h' ∨ (h, h') ∈ I.hhEdges ∨ (h', h) ∈ I.hhEdges := by
  simp [hhTourValidBool, hhAdjBool]

/-- Boolean expansion of `HCP2Instance.hhTourValidBool`. -/
theorem hhTourValidBool_eq_or (I : HCP2Instance) (h h' : ℕ) :
    I.hhTourValidBool h h' = (decide (h = h') || I.hhAdjBool h h') := rfl

/-- Boolean expansion of `HCP2Instance.tourValidBool`. -/
theorem tourValidBool_eq_and (I : HCP2Instance) (b h h' b' : ℕ) :
    I.tourValidBool b h h' b' = (I.bhAdjBool b h && I.bhAdjBool b' h' && I.hhTourValidBool h h') :=
  rfl

/-- Characterization of `HCP2Instance.tourValidBool`. -/
theorem tourValidBool_eq_true_iff (I : HCP2Instance) (b h h' b' : ℕ) :
    I.tourValidBool b h h' b' = true ↔
      I.bhAdjBool b h = true ∧ I.bhAdjBool b' h' = true ∧ I.hhTourValidBool h h' = true := by
  simp [tourValidBool, and_assoc]

/-- Well-formedness of tasks: every task endpoint is a valid branch `< I.numBranches`. -/
@[expose] def TasksInRange (I : HCP2Instance) : Prop :=
  ∀ p ∈ I.tasks, p.1 < I.numBranches ∧ p.2 < I.numBranches

/-- Standing assumption of Section 2 (`main.tex:232`): every branch appears in at least one task. -/
@[expose] def EveryBranchInTask (I : HCP2Instance) : Prop :=
  ∀ b < I.numBranches, ∃ b', (b, b') ∈ I.tasks ∨ (b', b) ∈ I.tasks

/-- Combinatorial MA 2 feasibility for an open hub set `C`. -/
@[expose] def IsMA2Cover (I : HCP2Instance) (C : Finset (Fin I.hubCosts.length)) : Prop :=
  ∀ p ∈ I.tasks, ∃ h ∈ C, ∃ h' ∈ C, I.tourValidBool p.1 h.1 h'.1 p.2 = true

/-- Combinatorial SA 2 feasibility for open hub set `C` and branch assignment `a`. -/
@[expose] def IsSA2Solution (I : HCP2Instance) (C : Finset (Fin I.hubCosts.length))
    (a : Fin I.numBranches → Fin I.hubCosts.length) : Prop :=
  (∀ b, a b ∈ C ∧ I.bhAdjBool b.1 (a b).1 = true) ∧
    ∀ p ∈ I.tasks, ∀ (h1 : p.1 < I.numBranches) (h2 : p.2 < I.numBranches),
      I.hhTourValidBool (a ⟨p.1, h1⟩).1 (a ⟨p.2, h2⟩).1 = true

/-- `I` admits a feasible MA 2 solution. -/
@[expose] def MA2Feasible (I : HCP2Instance) : Prop :=
  ∃ C : Finset (Fin I.hubCosts.length), I.IsMA2Cover C

/-- `I` admits a feasible capacitated MA 2 solution with at most `p` hubs. -/
@[expose] def CapMA2Feasible (I : HCP2Instance) (p : ℕ) : Prop :=
  ∃ C : Finset (Fin I.hubCosts.length), I.IsMA2Cover C ∧ C.card ≤ p

/-- `I` admits a feasible SA 2 solution. -/
@[expose] def SA2Feasible (I : HCP2Instance) : Prop :=
  ∃ (C : Finset (Fin I.hubCosts.length)) (a : Fin I.numBranches → Fin I.hubCosts.length),
    I.IsSA2Solution C a

/-- `I` admits a feasible capacitated SA 2 solution with at most `p` hubs. -/
@[expose] def CapSA2Feasible (I : HCP2Instance) (p : ℕ) : Prop :=
  ∃ (C : Finset (Fin I.hubCosts.length)) (a : Fin I.numBranches → Fin I.hubCosts.length),
    I.IsSA2Solution C a ∧ C.card ≤ p

/-- Executable MA 2 feasibility verifier for an open-hub list `Y`. -/
@[expose] def isFeasibleMA2List (I : HCP2Instance) (Y : List ℕ) : Bool :=
  Y.all (fun h => decide (h < I.hubCosts.length)) &&
    I.tasks.all fun p => Y.any fun h => Y.any fun h' => I.tourValidBool p.1 h h' p.2

/-- Executable SA 2 feasibility verifier for `(openHubs, assign)`. -/
@[expose] def isFeasibleSA2List (I : HCP2Instance) (sol : List ℕ × List ℕ) : Bool :=
  sol.1.all (fun h => decide (h < I.hubCosts.length)) &&
    decide (sol.2.length = I.numBranches) &&
    ((List.range I.numBranches).all fun b =>
      decide (sol.2.getD b 0 ∈ sol.1) && I.bhAdjBool b (sol.2.getD b 0)) &&
    (I.tasks.all fun p => I.hhTourValidBool (sol.2.getD p.1 0) (sol.2.getD p.2 0))

/-- Specification of `isFeasibleMA2List`. -/
theorem isFeasibleMA2List_eq_true_iff (I : HCP2Instance) (Y : List ℕ) :
    I.isFeasibleMA2List Y = true ↔
      (∀ h ∈ Y, h < I.hubCosts.length) ∧
        ∀ p ∈ I.tasks, ∃ h ∈ Y, ∃ h' ∈ Y, I.tourValidBool p.1 h h' p.2 = true := by
  simp only [isFeasibleMA2List, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq]

/-- Specification of `isFeasibleSA2List`. -/
theorem isFeasibleSA2List_eq_true_iff (I : HCP2Instance) (sol : List ℕ × List ℕ) :
    I.isFeasibleSA2List sol = true ↔
      (∀ h ∈ sol.1, h < I.hubCosts.length) ∧
      sol.2.length = I.numBranches ∧
      (∀ b < I.numBranches, sol.2.getD b 0 ∈ sol.1 ∧ I.bhAdjBool b (sol.2.getD b 0) = true) ∧
      (∀ p ∈ I.tasks, I.hhTourValidBool (sol.2.getD p.1 0) (sol.2.getD p.2 0) = true) := by
  simp only [isFeasibleSA2List, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range, and_assoc]

/-- `isFeasibleMA2List` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_isFeasibleMA2List :
    ComputableInPolyTime (fun p : HCP2Instance × List ℕ => p.1.isFeasibleMA2List p.2)
      (encPair encHCP2 (encList encNat)) encBool := by
  unfold isFeasibleMA2List tourValidBool bhAdjBool hhTourValidBool hhAdjBool
  have h1 : ComputableInPolyTime
      (fun p : HCP2Instance × List ℕ => p.2.all fun h => decide (h < p.1.hubCosts.length))
      (encPair encHCP2 (encList encNat)) encBool := by
    refine ComputableInPolyTime.allWithInput (snd _ _) ?_
    exact binary_lt' (snd _ _)
      (ComputableInPolyTime.unary_to_binary.comp
        ((length_list encNat).comp (encHCP2_hubCosts_polyTime ((fst _ _).comp (fst _ _)))))
  have h2 : ComputableInPolyTime
      (fun p : HCP2Instance × List ℕ =>
        p.1.tasks.all fun t => p.2.any fun h => p.2.any fun h' =>
          decide ((t.1, h) ∈ p.1.bhEdges) && decide ((t.2, h') ∈ p.1.bhEdges) &&
            (decide (h = h') || (decide ((h, h') ∈ p.1.hhEdges) ||
              decide ((h', h) ∈ p.1.hhEdges))))
      (encPair encHCP2 (encList encNat)) encBool := by
    refine ComputableInPolyTime.allWithInput (encHCP2_tasks_polyTime (fst _ _)) ?_
    refine ComputableInPolyTime.anyWithInput ((snd _ _).comp (fst _ _)) ?_
    refine ComputableInPolyTime.anyWithInput ((snd _ _).comp ((fst _ _).comp (fst _ _))) ?_
    fun_prop
  exact ComputableInPolyTime.bool_and' h1 h2

/-- `isFeasibleSA2List` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_isFeasibleSA2List :
    ComputableInPolyTime (fun p : HCP2Instance × (List ℕ × List ℕ) => p.1.isFeasibleSA2List p.2)
      (encPair encHCP2 encSASolution) encBool := by
  unfold isFeasibleSA2List bhAdjBool hhTourValidBool hhAdjBool
  have h1 : ComputableInPolyTime
      (fun p : HCP2Instance × (List ℕ × List ℕ) =>
        p.2.1.all fun h => decide (h < p.1.hubCosts.length))
      (encPair encHCP2 encSASolution) encBool := by
    refine ComputableInPolyTime.allWithInput ((fst _ _).comp (snd _ _)) ?_
    exact binary_lt' (snd _ _)
      (ComputableInPolyTime.unary_to_binary.comp
        ((length_list encNat).comp (encHCP2_hubCosts_polyTime ((fst _ _).comp (fst _ _)))))
  have h2 : ComputableInPolyTime
      (fun p : HCP2Instance × (List ℕ × List ℕ) => decide (p.2.2.length = p.1.numBranches))
      (encPair encHCP2 encSASolution) encBool :=
    decide_eq' ((length_list encNat).comp ((snd _ _).comp (snd _ _)))
      (encHCP2_numBranches_polyTime (fst _ _))
  have h3 : ComputableInPolyTime
      (fun p : HCP2Instance × (List ℕ × List ℕ) =>
        (List.range p.1.numBranches).all fun b =>
          decide (p.2.2.getD b 0 ∈ p.2.1) && decide ((b, p.2.2.getD b 0) ∈ p.1.bhEdges))
      (encPair encHCP2 encSASolution) encBool := by
    have hrange : ComputableInPolyTime
        (fun p : HCP2Instance × (List ℕ × List ℕ) => List.range p.1.numBranches)
        (encPair encHCP2 encSASolution) (encList encUnary) :=
      ComputableInPolyTime.range.comp (encHCP2_numBranches_polyTime (fst _ _))
    refine ComputableInPolyTime.allWithInput hrange ?_
    have hget : ComputableInPolyTime
        (fun q : (HCP2Instance × (List ℕ × List ℕ)) × ℕ => q.1.2.2.getD q.2 0)
        (encPair (encPair encHCP2 encSASolution) encUnary) encNat :=
      (ComputableInPolyTime.listGetD 0).comp
        (((snd _ _).comp ((snd _ _).comp (fst _ _))).prod (snd _ _))
    have hmem1 : ComputableInPolyTime
        (fun q : (HCP2Instance × (List ℕ × List ℕ)) × ℕ => decide (q.1.2.2.getD q.2 0 ∈ q.1.2.1))
        (encPair (encPair encHCP2 encSASolution) encUnary) encBool :=
      decide_mem ((fst _ _).comp ((snd _ _).comp (fst _ _))) hget
    have hmem2 : ComputableInPolyTime
        (fun q : (HCP2Instance × (List ℕ × List ℕ)) × ℕ =>
          decide ((q.2, q.1.2.2.getD q.2 0) ∈ q.1.1.bhEdges))
        (encPair (encPair encHCP2 encSASolution) encUnary) encBool :=
      decide_mem (encHCP2_bhEdges_polyTime ((fst _ _).comp (fst _ _)))
        ((ComputableInPolyTime.unary_to_binary.comp (snd _ _)).prod hget)
    exact ComputableInPolyTime.bool_and' hmem1 hmem2
  have h4 : ComputableInPolyTime
      (fun p : HCP2Instance × (List ℕ × List ℕ) =>
        p.1.tasks.all fun t =>
          decide (p.2.2.getD t.1 0 = p.2.2.getD t.2 0) ||
            (decide ((p.2.2.getD t.1 0, p.2.2.getD t.2 0) ∈ p.1.hhEdges) ||
              decide ((p.2.2.getD t.2 0, p.2.2.getD t.1 0) ∈ p.1.hhEdges)))
      (encPair encHCP2 encSASolution) encBool := by
    refine ComputableInPolyTime.allWithInput (encHCP2_tasks_polyTime (fst _ _)) ?_
    have hg1 : ComputableInPolyTime
        (fun q : (HCP2Instance × (List ℕ × List ℕ)) × (ℕ × ℕ) => q.1.2.2.getD q.2.1 0)
        (encPair (encPair encHCP2 encSASolution) (encPair encNat encNat)) encNat :=
      listGetD_binary 0 ((snd _ _).comp ((snd _ _).comp (fst _ _))) ((fst _ _).comp (snd _ _))
    have hg2 : ComputableInPolyTime
        (fun q : (HCP2Instance × (List ℕ × List ℕ)) × (ℕ × ℕ) => q.1.2.2.getD q.2.2 0)
        (encPair (encPair encHCP2 encSASolution) (encPair encNat encNat)) encNat :=
      listGetD_binary 0 ((snd _ _).comp ((snd _ _).comp (fst _ _))) ((snd _ _).comp (snd _ _))
    have hhh : ComputableInPolyTime
        (fun q : (HCP2Instance × (List ℕ × List ℕ)) × (ℕ × ℕ) => q.1.1.hhEdges)
        (encPair (encPair encHCP2 encSASolution) (encPair encNat encNat))
        (encList (encPair encNat encNat)) :=
      encHCP2_hhEdges_polyTime ((fst _ _).comp (fst _ _))
    exact ComputableInPolyTime.bool_or' (decide_eq' hg1 hg2)
      (ComputableInPolyTime.bool_or' (decide_mem hhh (hg1.prod hg2))
        (decide_mem hhh (hg2.prod hg1)))
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3) h4

/-- Optimal MA 2 cost (or `0` if infeasible). -/
noncomputable def optMA2 (I : HCP2Instance) : ℕ :=
  by
  classical
  exact if h : I.MA2Feasible then
    Nat.find (⟨hubSetCost I.hubCosts h.choose, h.choose, h.choose_spec, le_rfl⟩ :
      ∃ w : ℕ, ∃ C : Finset (Fin I.hubCosts.length), I.IsMA2Cover C ∧ hubSetCost I.hubCosts C ≤ w)
  else 0

/-- Lower bound for `optMA2`. -/
theorem optMA2_le {I : HCP2Instance} {C : Finset (Fin I.hubCosts.length)} (hC : I.IsMA2Cover C) :
    I.optMA2 ≤ hubSetCost I.hubCosts C := by
  classical
  rw [optMA2, dite_eq_left ⟨C, hC⟩]
  exact Nat.find_min' _ ⟨C, hC, le_rfl⟩

/-- `optMA2` is `0` when infeasible. -/
theorem optMA2_eq_zero_of_not_feasible {I : HCP2Instance} (h : ¬ I.MA2Feasible) :
    I.optMA2 = 0 := by
  classical
  rw [optMA2, dite_eq_right h]

/-- Attainment of `optMA2`. -/
theorem exists_optMA2 {I : HCP2Instance} (hI : I.MA2Feasible) :
    ∃ C : Finset (Fin I.hubCosts.length), I.IsMA2Cover C ∧ hubSetCost I.hubCosts C = I.optMA2 := by
  classical
  rw [optMA2, dite_eq_left hI]
  generalize_proofs h
  obtain ⟨C, hC, hle⟩ := Nat.find_spec h
  exact ⟨C, hC, le_antisymm hle (Nat.find_min' h ⟨C, hC, le_rfl⟩)⟩

/-- Optimal capacitated MA 2 cost (or `0` if infeasible). -/
noncomputable def capOptMA2 (I : HCP2Instance) (p : ℕ) : ℕ :=
  by
  classical
  exact if h : I.CapMA2Feasible p then
    Nat.find (⟨hubSetCost I.hubCosts h.choose, h.choose, h.choose_spec.1, h.choose_spec.2, le_rfl⟩ :
      ∃ w : ℕ, ∃ C : Finset (Fin I.hubCosts.length),
        I.IsMA2Cover C ∧ C.card ≤ p ∧ hubSetCost I.hubCosts C ≤ w)
  else 0

/-- Lower bound for `capOptMA2`. -/
theorem capOptMA2_le {I : HCP2Instance} {p : ℕ} {C : Finset (Fin I.hubCosts.length)}
    (hC : I.IsMA2Cover C) (hcard : C.card ≤ p) :
    I.capOptMA2 p ≤ hubSetCost I.hubCosts C := by
  classical
  rw [capOptMA2, dite_eq_left ⟨C, hC, hcard⟩]
  exact Nat.find_min' _ ⟨C, hC, hcard, le_rfl⟩

/-- `capOptMA2` is `0` when infeasible. -/
theorem capOptMA2_eq_zero_of_not_feasible {I : HCP2Instance} {p : ℕ} (h : ¬ I.CapMA2Feasible p) :
    I.capOptMA2 p = 0 := by
  classical
  rw [capOptMA2, dite_eq_right h]

/-- Attainment of `capOptMA2`. -/
theorem exists_capOptMA2 {I : HCP2Instance} {p : ℕ} (hI : I.CapMA2Feasible p) :
    ∃ C : Finset (Fin I.hubCosts.length),
      I.IsMA2Cover C ∧ C.card ≤ p ∧ hubSetCost I.hubCosts C = I.capOptMA2 p := by
  classical
  rw [capOptMA2, dite_eq_left hI]
  generalize_proofs h
  obtain ⟨C, hC, hcard, hle⟩ := Nat.find_spec h
  exact ⟨C, hC, hcard, le_antisymm hle (Nat.find_min' h ⟨C, hC, hcard, le_rfl⟩)⟩

/-- Optimal SA 2 cost (or `0` if infeasible). -/
noncomputable def optSA2 (I : HCP2Instance) : ℕ :=
  by
  classical
  exact if h : I.SA2Feasible then
    Nat.find (⟨hubSetCost I.hubCosts h.choose, h.choose, h.choose_spec.choose,
      h.choose_spec.choose_spec, le_rfl⟩ :
      ∃ w : ℕ, ∃ (C : Finset (Fin I.hubCosts.length))
        (a : Fin I.numBranches → Fin I.hubCosts.length),
        I.IsSA2Solution C a ∧ hubSetCost I.hubCosts C ≤ w)
  else 0

/-- Lower bound for `optSA2`. -/
theorem optSA2_le {I : HCP2Instance} {C : Finset (Fin I.hubCosts.length)}
    {a : Fin I.numBranches → Fin I.hubCosts.length} (h : I.IsSA2Solution C a) :
    I.optSA2 ≤ hubSetCost I.hubCosts C := by
  classical
  rw [optSA2, dite_eq_left ⟨C, a, h⟩]
  exact Nat.find_min' _ ⟨C, a, h, le_rfl⟩

/-- `optSA2` is `0` when infeasible. -/
theorem optSA2_eq_zero_of_not_feasible {I : HCP2Instance} (h : ¬ I.SA2Feasible) :
    I.optSA2 = 0 := by
  classical
  rw [optSA2, dite_eq_right h]

/-- Attainment of `optSA2`. -/
theorem exists_optSA2 {I : HCP2Instance} (hI : I.SA2Feasible) :
    ∃ (C : Finset (Fin I.hubCosts.length)) (a : Fin I.numBranches → Fin I.hubCosts.length),
      I.IsSA2Solution C a ∧ hubSetCost I.hubCosts C = I.optSA2 := by
  classical
  rw [optSA2, dite_eq_left hI]
  generalize_proofs h
  obtain ⟨C, a, hsol, hle⟩ := Nat.find_spec h
  exact ⟨C, a, hsol, le_antisymm hle (Nat.find_min' h ⟨C, a, hsol, le_rfl⟩)⟩

/-- Optimal capacitated SA 2 cost (or `0` if infeasible). -/
noncomputable def capOptSA2 (I : HCP2Instance) (p : ℕ) : ℕ :=
  by
  classical
  exact if h : I.CapSA2Feasible p then
    Nat.find (⟨hubSetCost I.hubCosts h.choose, h.choose, h.choose_spec.choose,
      h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2, le_rfl⟩ :
      ∃ w : ℕ, ∃ (C : Finset (Fin I.hubCosts.length))
        (a : Fin I.numBranches → Fin I.hubCosts.length),
        I.IsSA2Solution C a ∧ C.card ≤ p ∧ hubSetCost I.hubCosts C ≤ w)
  else 0

/-- Lower bound for `capOptSA2`. -/
theorem capOptSA2_le {I : HCP2Instance} {p : ℕ} {C : Finset (Fin I.hubCosts.length)}
    {a : Fin I.numBranches → Fin I.hubCosts.length} (h : I.IsSA2Solution C a) (hcard : C.card ≤ p) :
    I.capOptSA2 p ≤ hubSetCost I.hubCosts C := by
  classical
  rw [capOptSA2, dite_eq_left ⟨C, a, h, hcard⟩]
  exact Nat.find_min' _ ⟨C, a, h, hcard, le_rfl⟩

/-- `capOptSA2` is `0` when infeasible. -/
theorem capOptSA2_eq_zero_of_not_feasible {I : HCP2Instance} {p : ℕ} (h : ¬ I.CapSA2Feasible p) :
    I.capOptSA2 p = 0 := by
  classical
  rw [capOptSA2, dite_eq_right h]

/-- Attainment of `capOptSA2`. -/
theorem exists_capOptSA2 {I : HCP2Instance} {p : ℕ} (hI : I.CapSA2Feasible p) :
    ∃ (C : Finset (Fin I.hubCosts.length)) (a : Fin I.numBranches → Fin I.hubCosts.length),
      I.IsSA2Solution C a ∧ C.card ≤ p ∧ hubSetCost I.hubCosts C = I.capOptSA2 p := by
  classical
  rw [capOptSA2, dite_eq_left hI]
  generalize_proofs h
  obtain ⟨C, a, hsol, hcard, hle⟩ := Nat.find_spec h
  exact ⟨C, a, hsol, hcard, le_antisymm hle (Nat.find_min' h ⟨C, a, hsol, hcard, le_rfl⟩)⟩

/-- Convert a feasible MA 2 list into a `Finset` cover. -/
theorem isMA2Cover_of_isFeasibleMA2List {I : HCP2Instance} {Y : List ℕ}
    (hY : I.isFeasibleMA2List Y = true) :
    I.IsMA2Cover (Finset.univ.filter fun h : Fin I.hubCosts.length => (h : ℕ) ∈ Y.toFinset) := by
  obtain ⟨hlt, hcov⟩ := (I.isFeasibleMA2List_eq_true_iff Y).1 hY
  intro p hp
  obtain ⟨h, hhY, h', hh'Y, hvt⟩ := hcov p hp
  exact ⟨⟨h, hlt h hhY⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, List.mem_toFinset.2 hhY⟩,
    ⟨h', hlt h' hh'Y⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, List.mem_toFinset.2 hh'Y⟩, hvt⟩

/-- Convert a feasible SA 2 pair `(Y, assign)` into a combinatorial SA 2 solution. -/
theorem exists_isSA2Solution_of_isFeasibleSA2List {I : HCP2Instance} {sol : List ℕ × List ℕ}
    (hsol : I.isFeasibleSA2List sol = true) :
    ∃ a : Fin I.numBranches → Fin I.hubCosts.length,
      I.IsSA2Solution
        (Finset.univ.filter fun h : Fin I.hubCosts.length => (h : ℕ) ∈ sol.1.toFinset) a := by
  obtain ⟨hlt, _, hbr, htk⟩ := (I.isFeasibleSA2List_eq_true_iff sol).1 hsol
  refine ⟨fun b => ⟨sol.2.getD b.1 0, hlt _ (hbr b.1 b.isLt).1⟩, fun b => ?_, fun p hp h1 h2 => ?_⟩
  · exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, List.mem_toFinset.2 (hbr b.1 b.isLt).1⟩,
      (hbr b.1 b.isLt).2⟩
  · exact htk p hp

/-- Convert a combinatorial SA 2 solution into an executable list pair `(Y, assign)` of the same
cost and hub count. -/
theorem isFeasibleSA2List_of_isSA2Solution {I : HCP2Instance} (hT : I.TasksInRange)
    {C : Finset (Fin I.hubCosts.length)} {a : Fin I.numBranches → Fin I.hubCosts.length}
    (h : I.IsSA2Solution C a) :
    let sol : List ℕ × List ℕ :=
      ((C.image Fin.val).toList, (List.finRange I.numBranches).map fun b => (a b).1)
    I.isFeasibleSA2List sol = true ∧
      sol.1.length = C.card ∧
      hubListCost I.hubCosts sol.1 = hubSetCost I.hubCosts C := by
  intro sol
  have hget : ∀ (b : ℕ) (hb : b < I.numBranches), sol.2.getD b 0 = (a ⟨b, hb⟩).1 := fun b hb => by
    have hlt : b < sol.2.length := by simp [sol, hb]
    rw [List.getD_eq_getElem _ _ hlt]
    simp [sol]
  refine ⟨(I.isFeasibleSA2List_eq_true_iff sol).2 ⟨?_, ?_, ?_, ?_⟩, ?_,
    hubListCost_finset_toList I.hubCosts C⟩
  · intro x hx
    rw [Finset.mem_toList] at hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    exact j.isLt
  · simp [sol]
  · intro b hb
    rw [hget b hb]
    exact ⟨Finset.mem_toList.2 (Finset.mem_image.2 ⟨a ⟨b, hb⟩, (h.1 ⟨b, hb⟩).1, rfl⟩),
      (h.1 ⟨b, hb⟩).2⟩
  · intro p hp
    obtain ⟨h1, h2⟩ := hT p hp
    rw [hget p.1 h1, hget p.2 h2]
    exact h.2 p hp h1 h2
  · simp [sol, Finset.card_image_of_injective _ Fin.val_injective]

end HCP2Instance

/-- `MinOptProblem` for MA 2. -/
@[expose, simps cost opt] noncomputable def minMA2 : MinOptProblem HCP2Instance (List ℕ) where
  IsValid I := I.TasksInRange ∧ I.MA2Feasible
  Feasible I Y := I.isFeasibleMA2List Y = true
  cost I Y := (hubListCost I.hubCosts Y : ℝ)
  opt I := (I.optMA2 : ℝ)
  opt_le I Y _ hY := by
    exact_mod_cast (HCP2Instance.optMA2_le
      (HCP2Instance.isMA2Cover_of_isFeasibleMA2List hY)).trans
      (hubSetCost_filter_le_hubListCost I.hubCosts Y)
  exists_opt I hI := by
    obtain ⟨C, hC, hcost⟩ := HCP2Instance.exists_optMA2 hI.2
    refine ⟨(C.image Fin.val).toList, (I.isFeasibleMA2List_eq_true_iff _).2 ⟨?_, ?_⟩, ?_⟩
    · intro h hh
      rw [Finset.mem_toList] at hh
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hh
      exact j.isLt
    · intro p hp
      obtain ⟨h, hhC, h', hh'C, hvt⟩ := hC p hp
      exact ⟨h.1, Finset.mem_toList.2 (Finset.mem_image.2 ⟨h, hhC, rfl⟩),
        h'.1, Finset.mem_toList.2 (Finset.mem_image.2 ⟨h', hh'C, rfl⟩), hvt⟩
    · exact_mod_cast (hubListCost_finset_toList I.hubCosts C).trans hcost

theorem minMA2_feasible (I : HCP2Instance) (Y : List ℕ) :
    minMA2.Feasible I Y ↔ I.isFeasibleMA2List Y = true := Iff.rfl

/-- `MinOptProblem` for capacitated MA 2. -/
@[expose, simps cost opt] noncomputable def minCapMA2 :
    MinOptProblem (HCP2Instance × ℕ) (List ℕ) where
  IsValid q := q.1.TasksInRange ∧ q.1.CapMA2Feasible q.2
  Feasible q Y := q.1.isFeasibleMA2List Y = true ∧ Y.length ≤ q.2
  cost q Y := (hubListCost q.1.hubCosts Y : ℝ)
  opt q := (q.1.capOptMA2 q.2 : ℝ)
  opt_le q Y _ hY := by
    have hcard : (Finset.univ.filter fun h : Fin q.1.hubCosts.length =>
        (h : ℕ) ∈ Y.toFinset).card ≤ q.2 :=
      ((card_filter_mem_le_card Y.toFinset).trans (List.toFinset_card_le Y)).trans hY.2
    exact_mod_cast (HCP2Instance.capOptMA2_le
      (HCP2Instance.isMA2Cover_of_isFeasibleMA2List hY.1) hcard).trans
      (hubSetCost_filter_le_hubListCost q.1.hubCosts Y)
  exists_opt q hq := by
    obtain ⟨C, hC, hcard, hcost⟩ := HCP2Instance.exists_capOptMA2 hq.2
    refine ⟨(C.image Fin.val).toList, ⟨(q.1.isFeasibleMA2List_eq_true_iff _).2 ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro h hh
      rw [Finset.mem_toList] at hh
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hh
      exact j.isLt
    · intro p hp
      obtain ⟨h, hhC, h', hh'C, hvt⟩ := hC p hp
      exact ⟨h.1, Finset.mem_toList.2 (Finset.mem_image.2 ⟨h, hhC, rfl⟩),
        h'.1, Finset.mem_toList.2 (Finset.mem_image.2 ⟨h', hh'C, rfl⟩), hvt⟩
    · simpa [Finset.length_toList, Finset.card_image_of_injective _ Fin.val_injective] using hcard
    · exact_mod_cast (hubListCost_finset_toList q.1.hubCosts C).trans hcost

theorem minCapMA2_feasible (q : HCP2Instance × ℕ) (Y : List ℕ) :
    minCapMA2.Feasible q Y ↔ q.1.isFeasibleMA2List Y = true ∧ Y.length ≤ q.2 := Iff.rfl

/-- `MinOptProblem` for SA 2. -/
@[expose, simps cost opt] noncomputable def minSA2 :
    MinOptProblem HCP2Instance (List ℕ × List ℕ) where
  IsValid I := I.TasksInRange ∧ I.EveryBranchInTask ∧ I.SA2Feasible
  Feasible I sol := I.isFeasibleSA2List sol = true
  cost I sol := (hubListCost I.hubCosts sol.1 : ℝ)
  opt I := (I.optSA2 : ℝ)
  opt_le I sol _ hsol := by
    obtain ⟨a, ha⟩ := HCP2Instance.exists_isSA2Solution_of_isFeasibleSA2List hsol
    exact_mod_cast (HCP2Instance.optSA2_le ha).trans
      (hubSetCost_filter_le_hubListCost I.hubCosts sol.1)
  exists_opt I hI := by
    obtain ⟨C, a, hsol, hcost⟩ := HCP2Instance.exists_optSA2 hI.2.2
    obtain ⟨hfeas, _, hlist⟩ := HCP2Instance.isFeasibleSA2List_of_isSA2Solution hI.1 hsol
    exact ⟨_, hfeas, by exact_mod_cast hlist.trans hcost⟩

theorem minSA2_feasible (I : HCP2Instance) (sol : List ℕ × List ℕ) :
    minSA2.Feasible I sol ↔ I.isFeasibleSA2List sol = true := Iff.rfl

/-- `MinOptProblem` for capacitated SA 2. -/
@[expose, simps cost opt] noncomputable def minCapSA2 :
    MinOptProblem (HCP2Instance × ℕ) (List ℕ × List ℕ) where
  IsValid q := q.1.TasksInRange ∧ q.1.EveryBranchInTask ∧ q.1.CapSA2Feasible q.2
  Feasible q sol := q.1.isFeasibleSA2List sol = true ∧ sol.1.length ≤ q.2
  cost q sol := (hubListCost q.1.hubCosts sol.1 : ℝ)
  opt q := (q.1.capOptSA2 q.2 : ℝ)
  opt_le q sol _ hsol := by
    obtain ⟨a, ha⟩ := HCP2Instance.exists_isSA2Solution_of_isFeasibleSA2List hsol.1
    have hcard : (Finset.univ.filter fun h : Fin q.1.hubCosts.length =>
        (h : ℕ) ∈ sol.1.toFinset).card ≤ q.2 :=
      ((card_filter_mem_le_card sol.1.toFinset).trans (List.toFinset_card_le sol.1)).trans hsol.2
    exact_mod_cast (HCP2Instance.capOptSA2_le ha hcard).trans
      (hubSetCost_filter_le_hubListCost q.1.hubCosts sol.1)
  exists_opt q hq := by
    obtain ⟨C, a, hsol, hcard, hcost⟩ := HCP2Instance.exists_capOptSA2 hq.2.2
    obtain ⟨hfeas, hlen, hlist⟩ := HCP2Instance.isFeasibleSA2List_of_isSA2Solution hq.1 hsol
    exact ⟨_, ⟨hfeas, hlen.symm ▸ hcard⟩, by exact_mod_cast hlist.trans hcost⟩

theorem minCapSA2_feasible (q : HCP2Instance × ℕ) (sol : List ℕ × List ℕ) :
    minCapSA2.Feasible q sol ↔ q.1.isFeasibleSA2List sol = true ∧ sol.1.length ≤ q.2 := Iff.rfl

/-- Counterexample to the reversed passing remark in Section 2 (`main.tex:266`, "Since any MA
solution is valid for SA"): on 3 branches and 2 hubs with no hub-to-hub edges, opening both hubs is
MA 2-feasible (using single-hub tours `(0,0,0,1)` and `(0,1,1,2)`) while no SA 2 solution exists. -/
theorem exists_ma2_feasible_not_sa2_feasible :
    ∃ I : HCP2Instance, I.TasksInRange ∧ I.EveryBranchInTask ∧ I.MA2Feasible ∧ ¬ I.SA2Feasible := by
  let I : HCP2Instance :=
    { numBranches := 3
      hubCosts := [1, 1]
      bhEdges := [(0, 0), (0, 1), (1, 0), (2, 1)]
      hhEdges := []
      tasks := [(0, 1), (0, 2)] }
  refine ⟨I, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [I, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> decide
  · intro b hb
    interval_cases b
    · exact ⟨1, Or.inl (by simp [I])⟩
    · exact ⟨0, Or.inr (by simp [I])⟩
    · exact ⟨0, Or.inr (by simp [I])⟩
  · refine ⟨Finset.univ, fun p hp => ?_⟩
    simp only [I, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨0, Finset.mem_univ _, 0, Finset.mem_univ _, by decide⟩
    · exact ⟨1, Finset.mem_univ _, 1, Finset.mem_univ _, by decide⟩
  · rintro ⟨C, a, hbr, htk⟩
    have ha1 : (a ⟨1, by decide⟩).1 = 0 := by
      have h1 := (hbr ⟨1, by decide⟩).2
      have hlt : (a ⟨1, by decide⟩).1 < 2 := (a ⟨1, by decide⟩).isLt
      interval_cases h : (a ⟨1, by decide⟩).1
      · rfl
      · simp [I, HCP2Instance.bhAdjBool] at h1
    have ha2 : (a ⟨2, by decide⟩).1 = 1 := by
      have h2 := (hbr ⟨2, by decide⟩).2
      have hlt : (a ⟨2, by decide⟩).1 < 2 := (a ⟨2, by decide⟩).isLt
      interval_cases h : (a ⟨2, by decide⟩).1
      · simp [I, HCP2Instance.bhAdjBool] at h2
      · rfl
    have h01 := htk (0, 1) (by simp [I]) (by decide) (by decide)
    have h02 := htk (0, 2) (by simp [I]) (by decide) (by decide)
    have hlt0 : (a ⟨0, by decide⟩).1 < 2 := (a ⟨0, by decide⟩).isLt
    interval_cases h0 : (a ⟨0, by decide⟩).1
    · simp only [I, HCP2Instance.hhTourValidBool, HCP2Instance.hhAdjBool,
        List.not_mem_nil, decide_false, Bool.or_false, decide_eq_true_eq] at h02
      omega
    · simp only [I, HCP2Instance.hhTourValidBool, HCP2Instance.hhAdjBool,
        List.not_mem_nil, decide_false, Bool.or_false, decide_eq_true_eq] at h01
      omega

/-! ### General inapproximability principle from NP-hard feasibility -/

/-- If a minimization problem `P` has a polynomial-time feasibility verifier `feasBool` and its
feasibility language `L` is NP-hard, then **no** polynomial-time `ρ`-approximation algorithm exists
for **any** ratio function `ρ : ι → ℝ` unless `P = NP`. -/
theorem P_eq_NP_of_feasible_npHard_of_approx {ι σ : Type} {encι : ι ↪ List Bool}
    {encσ : σ ↪ List Bool} {P : MinOptProblem ι σ} {L : Set ι}
    (hhard : NPHard encι L)
    (hL_valid : ∀ x ∈ L, P.IsValid x)
    (feasBool : ι × σ → Bool)
    (hfeas_pt : ComputableInPolyTime feasBool (encPair encι encσ) encBool)
    (hfeas_complete : ∀ x y, P.Feasible x y → feasBool (x, y) = true)
    (hfeas_sound : ∀ x y, feasBool (x, y) = true → x ∈ L)
    {ρ : ι → ℝ} {A : ι → σ}
    (hA : ComputableInPolyTime A encι encσ)
    (happrox : P.IsApprox ρ A)
    {α : Type} (enc : α ↪ List Bool) :
    Cslib.Complexity.P enc = Cslib.Complexity.NP enc := by
  have hmemP : L ∈ Cslib.Complexity.P encι :=
    mem_P.2 ⟨fun x => feasBool (x, A x), hfeas_pt.comp (id'.prod hA), fun x =>
      ⟨fun hx => hfeas_complete x (A x) (happrox x (hL_valid x hx)).1,
        fun ht => hfeas_sound x (A x) ht⟩⟩
  exact Set.Subset.antisymm P_subset_NP (fun B hB => (hhard enc B hB).mem_P hmemP)

end Papers.arxiv_2503_02566
