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

public import Papers.arxiv_2503_02566.Hierarchy
public import CslibFrontier.Computability.PCP.Approximation.SetCover.LundYannakakis
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.List.GetD
import Mathlib.Data.List.MinMax
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SA/MA 3 Equivalence with (Weighted) Set Cover (Lemma 5)

Formalizes **Lemma 5 (`\label{lem1}`, `main.tex:910–996`)** of Florian Jaehn and Niklas Jost,
*Approximation guarantees for Hub Covering Problems* (`arXiv:2503.02566`):

* Bidirectional polynomial-time approximation-preserving reductions (with exact cost and ratio
  preservation and `|B| = |E|`) between:
  - weighted SA/MA 3 (`minSAMA3`) and Weighted Set Cover (`Cslib.Complexity.minWeightedSetCover`),
  - unweighted SA/MA 3 (`minUnweightedSAMA3`) and Set Cover (`Cslib.Complexity.minSetCover`).
* A certified multi-tape polynomial-time Chvátal greedy algorithm (`greedySAMA3`) proved equal
  to `Cslib.Algorithms.Lean.SetCover.greedy` on the corresponding set system, yielding the
  `H_{|B|}` and `1 + log |B|` approximation upper bounds for both weighted and unweighted SA/MA 3.
* Unconditional `NP`-hardness of `GapUnweightedSAMA3 c` and `GapSAMA3 c` for every constant
  `c > 1`, ruling out constant-factor polynomial-time approximation algorithms for unweighted
  SA/MA 3, weighted SA/MA 3, MA 2, and MA 1 unless `P = NP` (via
  `Cslib.Complexity.GapSetCover_npHard` and `Cslib.Complexity.GapWeightedSetCover_npHard`).
* Exact transfer of the per-instance `c * Real.log |B|` Lund–Yannakakis gap
  (`Cslib.Complexity.exists_setCover_log_gap` and `exists_weightedSetCover_log_gap`) and arbitrary
  `|B|`-dependent approximation ratios between Set Cover and SA/MA 3 (and MA 2 / MA 1).

## Main definitions

* `Papers.arxiv_2503_02566.sama3ToWeightedSetCover`,
  `Papers.arxiv_2503_02566.sama3ToSetCover`: SA/MA 3 to (Weighted) Set Cover transformations.
* `Papers.arxiv_2503_02566.weightedSetCoverToSAMA3`,
  `Papers.arxiv_2503_02566.setCoverToUnweightedSAMA3`: (Weighted) Set Cover to SA/MA 3.
* `Papers.arxiv_2503_02566.greedySAMA3`: polynomial-time Chvátal greedy algorithm for SA/MA 3.
* `Papers.arxiv_2503_02566.GapSAMA3Fn`, `Papers.arxiv_2503_02566.GapSAMA3`,
  `Papers.arxiv_2503_02566.GapUnweightedSAMA3Fn`,
  `Papers.arxiv_2503_02566.GapUnweightedSAMA3`: gap promise problems for SA/MA 3.

## Main results

* `Papers.arxiv_2503_02566.lemma5_sama3_le_weightedSetCover`,
  `Papers.arxiv_2503_02566.lemma5_weightedSetCover_le_sama3`,
  `Papers.arxiv_2503_02566.lemma5_unweighted_sama3_le_setCover`,
  `Papers.arxiv_2503_02566.lemma5_setCover_le_unweighted_sama3`: bidirectional exact
  approximation-preserving reductions.
* `Papers.arxiv_2503_02566.computableInPolyTime_greedySAMA3`,
  `Papers.arxiv_2503_02566.lemma5_sama3_greedy_harmonic_approx`,
  `Papers.arxiv_2503_02566.lemma5_sama3_greedy_log_approx`,
  `Papers.arxiv_2503_02566.lemma5_unweighted_sama3_greedy_log_approx`: `O(log |B|)` upper bound.
* `Papers.arxiv_2503_02566.GapUnweightedSAMA3_npHard`,
  `Papers.arxiv_2503_02566.GapSAMA3_npHard`,
  `Papers.arxiv_2503_02566.lemma5_unweighted_sama3_no_const_approx`,
  `Papers.arxiv_2503_02566.lemma5_sama3_no_const_approx`,
  `Papers.arxiv_2503_02566.corollary_ma2_no_const_approx`,
  `Papers.arxiv_2503_02566.corollary_ma1_no_const_approx`: constant-factor hardness.
* `Papers.arxiv_2503_02566.lemma5_unweighted_sama3_log_gap`,
  `Papers.arxiv_2503_02566.lemma5_sama3_log_gap`: per-instance `c * Real.log |B|` gap transfer.
-/

public section

namespace Papers.arxiv_2503_02566

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity Cslib.Algorithms.Lean.SetCover
  Cslib.PCP Cslib.PCP.Encoded

/-! ### Part 1: SA/MA 3 → (Weighted) Set Cover -/

/-- Transform an SA/MA 3 instance into an equivalent Weighted Set Cover instance
(`main.tex:933–996`): ground set `0 .. |B|-1`, one weighted set per hub `h` containing all
branches adjacent to `h` with weight `c_h`. -/
@[expose] def sama3ToWeightedSetCover (I : SAMA3Instance) : WeightedSetSystem where
  ground := List.range I.numBranches
  sets := (List.range I.hubCosts.length).map fun h =>
    ⟨(List.range I.numBranches).filter fun b => I.bhAdjBool b h, I.hubCosts.getD h 0⟩

/-- Transform an SA/MA 3 instance into an unweighted Set Cover instance by forgetting weights. -/
@[expose] def sama3ToSetCover (I : SAMA3Instance) : SetSystem :=
  (sama3ToWeightedSetCover I).toSetSystem

@[simp] theorem sama3ToWeightedSetCover_ground (I : SAMA3Instance) :
    (sama3ToWeightedSetCover I).ground = List.range I.numBranches := rfl

@[simp] theorem sama3ToWeightedSetCover_sets_length (I : SAMA3Instance) :
    (sama3ToWeightedSetCover I).sets.length = I.hubCosts.length := by
  simp [sama3ToWeightedSetCover]

@[simp] theorem sama3ToSetCover_ground (I : SAMA3Instance) :
    (sama3ToSetCover I).ground = List.range I.numBranches := rfl

@[simp] theorem sama3ToSetCover_sets_length (I : SAMA3Instance) :
    (sama3ToSetCover I).sets.length = I.hubCosts.length := by
  simp [sama3ToSetCover, WeightedSetSystem.toSetSystem, sama3ToWeightedSetCover]

theorem sama3ToWeightedSetCover_getElem (I : SAMA3Instance) {h : ℕ} (hh : h < I.hubCosts.length) :
    (sama3ToWeightedSetCover I).sets[h]'(by simp [hh]) =
      ⟨(List.range I.numBranches).filter fun b => I.bhAdjBool b h, I.hubCosts.getD h 0⟩ := by
  simp [sama3ToWeightedSetCover]

theorem sama3ToWeightedSetCover_isCover_iff (I : SAMA3Instance)
    (C : Finset (Fin I.hubCosts.length)) :
    (sama3ToWeightedSetCover I).IsCover
        (C.map ⟨fun h => ⟨h.1, by simp [h.isLt]⟩, fun _ _ e => Fin.ext (Fin.mk.inj e)⟩) ↔
      I.IsMA3Cover C := by
  constructor
  · intro hcov b
    obtain ⟨h', hh', hb'⟩ := hcov b.1 (List.mem_range.2 b.isLt)
    obtain ⟨h, hhC, rfl⟩ := Finset.mem_map.1 hh'
    have hmem : b.1 ∈ (List.range I.numBranches).filter fun x => I.bhAdjBool x h.1 := by
      have hb'' : b.1 ∈ (sama3ToWeightedSetCover I).sets[h.1].elements := hb'
      simpa [sama3ToWeightedSetCover] using hb''
    exact ⟨h, hhC, of_decide_eq_true (List.mem_filter.1 hmem).2⟩
  · intro hcov u hu
    have hu' : u < I.numBranches := List.mem_range.1 hu
    obtain ⟨h, hhC, hbh⟩ := hcov ⟨u, hu'⟩
    refine ⟨⟨h.1, by simp [h.isLt]⟩, Finset.mem_map.2 ⟨h, hhC, rfl⟩, ?_⟩
    simp only [sama3ToWeightedSetCover, Fin.getElem_fin, List.getElem_map, List.getElem_range,
      List.mem_filter, List.mem_range, SAMA3Instance.bhAdjBool_eq_true_iff]
    exact ⟨hu', hbh⟩

theorem sama3ToWeightedSetCover_coverWeight (I : SAMA3Instance)
    (C : Finset (Fin I.hubCosts.length)) :
    (sama3ToWeightedSetCover I).coverWeight
        (C.map ⟨fun h => ⟨h.1, by simp [h.isLt]⟩, fun _ _ e => Fin.ext (Fin.mk.inj e)⟩) =
      hubSetCost I.hubCosts C := by
  rw [WeightedSetSystem.coverWeight, Finset.sum_map]
  symm
  refine hubSetCost_congr_sum fun h _ => ?_
  change I.hubCosts[h.1] = ((sama3ToWeightedSetCover I).sets[h.1]'(by simp [h.isLt])).weight
  simp [sama3ToWeightedSetCover, h.isLt]

theorem sama3ToWeightedSetCover_coverable_iff (I : SAMA3Instance) :
    (sama3ToWeightedSetCover I).Coverable ↔ I.Feasible := by
  let emb : Fin I.hubCosts.length ↪ Fin (sama3ToWeightedSetCover I).sets.length :=
    ⟨fun h => ⟨h.1, by simp [h.isLt]⟩, fun _ _ e => Fin.ext (Fin.mk.inj e)⟩
  constructor
  · rintro ⟨C, hC⟩
    let C' : Finset (Fin I.hubCosts.length) := Finset.univ.filter fun h => emb h ∈ C
    refine ⟨C', fun b => ?_⟩
    obtain ⟨h', hh', hb'⟩ := hC b.1 (List.mem_range.2 b.isLt)
    have hlt : h'.1 < I.hubCosts.length := by simpa using h'.isLt
    have hmem : b.1 ∈ (List.range I.numBranches).filter fun x => I.bhAdjBool x h'.1 := by
      have hb'' : b.1 ∈ (sama3ToWeightedSetCover I).sets[h'.1].elements := hb'
      simpa [sama3ToWeightedSetCover] using hb''
    have hemb : emb ⟨h'.1, hlt⟩ = h' := Fin.ext rfl
    exact ⟨⟨h'.1, hlt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [hemb]⟩,
      of_decide_eq_true (List.mem_filter.1 hmem).2⟩
  · rintro ⟨C, hC⟩
    exact ⟨C.map emb, (sama3ToWeightedSetCover_isCover_iff I C).2 hC⟩

theorem sama3ToWeightedSetCover_optCoverWeight_eq (I : SAMA3Instance) :
    (sama3ToWeightedSetCover I).optCoverWeight = I.optCost := by
  let emb : Fin I.hubCosts.length ↪ Fin (sama3ToWeightedSetCover I).sets.length :=
    ⟨fun h => ⟨h.1, by simp [h.isLt]⟩, fun _ _ e => Fin.ext (Fin.mk.inj e)⟩
  by_cases hF : I.Feasible
  · have hCov : (sama3ToWeightedSetCover I).Coverable :=
      (sama3ToWeightedSetCover_coverable_iff I).2 hF
    refine le_antisymm ?_ ?_
    · obtain ⟨C, hC, hcost⟩ := SAMA3Instance.exists_optCost hF
      have h1 := WeightedSetSystem.optCoverWeight_le
        ((sama3ToWeightedSetCover_isCover_iff I C).2 hC)
      rw [sama3ToWeightedSetCover_coverWeight] at h1
      exact h1.trans_eq hcost
    · obtain ⟨C, hC, hwt⟩ := WeightedSetSystem.exists_isCover_optCoverWeight hCov
      let C' : Finset (Fin I.hubCosts.length) := Finset.univ.filter fun h => emb h ∈ C
      have hmap : C'.map emb = C := by
        ext h'
        simp only [Finset.mem_map, C', Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h, hh, rfl⟩; exact hh
        · intro hh
          have hlt : h'.1 < I.hubCosts.length := by simpa using h'.isLt
          have hemb : emb ⟨h'.1, hlt⟩ = h' := Fin.ext rfl
          exact ⟨⟨h'.1, hlt⟩, by rwa [hemb], hemb⟩
      have hC' : I.IsMA3Cover C' := (sama3ToWeightedSetCover_isCover_iff I C').1 (hmap.symm ▸ hC)
      have hcost : hubSetCost I.hubCosts C' = (sama3ToWeightedSetCover I).coverWeight C := by
        rw [← sama3ToWeightedSetCover_coverWeight, hmap]
      exact (SAMA3Instance.optCost_le hC').trans_eq (hcost.trans hwt)
  · rw [WeightedSetSystem.optCoverWeight_eq_zero_of_not_coverable
      (mt (sama3ToWeightedSetCover_coverable_iff I).1 hF),
      SAMA3Instance.optCost_eq_zero_of_not_feasible hF]

theorem sama3ToSetCover_coverable_iff (I : SAMA3Instance) :
    (sama3ToSetCover I).Coverable ↔ I.Feasible := by
  rw [sama3ToSetCover, ← WeightedSetSystem.coverable_iff_toSetSystem,
    sama3ToWeightedSetCover_coverable_iff]

theorem sama3ToSetCover_optCoverSize_eq {I : SAMA3Instance} (hU : IsUnweighted I.hubCosts) :
    (sama3ToSetCover I).optCoverSize = I.optCost := by
  rw [← optCoverWeight_toWeighted, ← sama3ToWeightedSetCover_optCoverWeight_eq I]
  have heq : (sama3ToSetCover I).toWeighted = sama3ToWeightedSetCover I := by
    simp only [sama3ToSetCover, SetSystem.toWeighted, WeightedSetSystem.toSetSystem,
      sama3ToWeightedSetCover, List.map_map]
    congr 1
    refine List.map_congr_left fun h hh => ?_
    have hlt : h < I.hubCosts.length := List.mem_range.1 hh
    have hc : I.hubCosts.getD h 0 = 1 := by
      rw [List.getD_eq_getElem _ _ hlt]
      exact hU _ (List.getElem_mem hlt)
    change WeightedSet.mk _ 1 = WeightedSet.mk _ (I.hubCosts.getD h 0)
    rw [hc]
    rfl
  rw [heq]

theorem sama3ToSetCover_isCoverList_iff (I : SAMA3Instance) (C : List ℕ) :
    (sama3ToSetCover I).isCoverList C = true ↔ I.isFeasibleList C = true := by
  rw [SetSystem.isCoverList_eq_true_iff, SAMA3Instance.isFeasibleList_eq_true_iff]
  simp only [sama3ToSetCover_sets_length, sama3ToSetCover_ground, List.mem_range]
  constructor
  · rintro ⟨hlt, hcov⟩
    refine ⟨hlt, fun b => ?_⟩
    obtain ⟨h, hhC, hh, hmem⟩ := hcov b.1 b.isLt
    simp only [sama3ToSetCover, WeightedSetSystem.toSetSystem, sama3ToWeightedSetCover,
      List.getElem_map, List.getElem_range, List.mem_filter, List.mem_range,
      SAMA3Instance.bhAdjBool_eq_true_iff] at hmem
    exact ⟨h, hhC, hmem.2⟩
  · rintro ⟨hlt, hcov⟩
    refine ⟨hlt, fun b hb => ?_⟩
    obtain ⟨h, hhC, hbh⟩ := hcov ⟨b, hb⟩
    refine ⟨h, hhC, hlt h hhC, ?_⟩
    simp only [sama3ToSetCover, WeightedSetSystem.toSetSystem, sama3ToWeightedSetCover,
      List.getElem_map, List.getElem_range, List.mem_filter, List.mem_range,
      SAMA3Instance.bhAdjBool_eq_true_iff]
    exact ⟨hb, hbh⟩

theorem sama3ToWeightedSetCover_listCost_eq (I : SAMA3Instance) {C : List ℕ}
    (hC : ∀ h ∈ C, h < I.hubCosts.length) :
    (C.map fun h => ((sama3ToWeightedSetCover I).sets.getD h ⟨[], 0⟩).weight).sum =
      hubListCost I.hubCosts C := by
  symm
  refine hubListCost_map_congr fun h hh => ?_
  have hlt := hC h hh
  rw [List.getD_eq_getElem (sama3ToWeightedSetCover I).sets _ (by simp [hlt]),
    sama3ToWeightedSetCover_getElem I hlt]

/-- `sama3ToWeightedSetCover` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_sama3ToWeightedSetCover :
    ComputableInPolyTime sama3ToWeightedSetCover encSAMA3 encWeightedSetSystem := by
  unfold sama3ToWeightedSetCover
  have hnb : ComputableInPolyTime SAMA3Instance.numBranches encSAMA3 encUnary :=
    encSAMA3_numBranches_polyTime id'
  have hhc : ComputableInPolyTime SAMA3Instance.hubCosts encSAMA3 (encList encNat) :=
    encSAMA3_hubCosts_polyTime id'
  have hground : ComputableInPolyTime (fun I : SAMA3Instance => List.range I.numBranches)
      encSAMA3 (encList encNat) :=
    (ComputableInPolyTime.map (encA := encUnary) (encB := encNat)
      ComputableInPolyTime.unary_to_binary).comp (ComputableInPolyTime.range.comp hnb) |>.of_enc_eq
      fun I => by simp
  have hhrange : ComputableInPolyTime (fun I : SAMA3Instance => List.range I.hubCosts.length)
      encSAMA3 (encList encUnary) :=
    ComputableInPolyTime.range.comp ((length_list encNat).comp hhc)
  have hbrange : ComputableInPolyTime (fun I : SAMA3Instance => List.range I.numBranches)
      encSAMA3 (encList encUnary) :=
    ComputableInPolyTime.range.comp hnb
  have hsets : ComputableInPolyTime
      (fun I : SAMA3Instance => (List.range I.hubCosts.length).map fun h =>
        WeightedSet.mk ((List.range I.numBranches).filter fun b => I.bhAdjBool b h)
          (I.hubCosts.getD h 0))
      encSAMA3 (encList encWeightedSet) := by
    refine mapWithInput hhrange ?_
    have helem_u : ComputableInPolyTime
        (fun p : SAMA3Instance × ℕ =>
          (List.range p.1.numBranches).filter fun b => p.1.bhAdjBool b p.2)
        (encPair encSAMA3 encUnary) (encList encUnary) := by
      refine filterWithInput (hbrange.comp (fst _ _)) ?_
      let E := encPair (encPair encSAMA3 encUnary) encUnary
      have hI : ComputableInPolyTime (fun q : (SAMA3Instance × ℕ) × ℕ => q.1.1) E encSAMA3 :=
        (fst _ _).comp (fst _ _)
      have hbh := encSAMA3_bhEdges_polyTime hI
      have hb_b : ComputableInPolyTime (fun q : (SAMA3Instance × ℕ) × ℕ => q.2) E encNat :=
        ComputableInPolyTime.unary_to_binary.comp (snd _ _)
      have hh_b : ComputableInPolyTime (fun q : (SAMA3Instance × ℕ) × ℕ => q.1.2) E encNat :=
        ComputableInPolyTime.unary_to_binary.comp ((snd _ _).comp (fst _ _))
      exact decide_mem hbh (hb_b.prod hh_b)
    have helem : ComputableInPolyTime
        (fun p : SAMA3Instance × ℕ =>
          (List.range p.1.numBranches).filter fun b => p.1.bhAdjBool b p.2)
        (encPair encSAMA3 encUnary) (encList encNat) :=
      ((ComputableInPolyTime.map (encA := encUnary) (encB := encNat)
        ComputableInPolyTime.unary_to_binary).comp helem_u).of_enc_eq fun p => by simp
    have hwt : ComputableInPolyTime (fun p : SAMA3Instance × ℕ => p.1.hubCosts.getD p.2 0)
        (encPair encSAMA3 encUnary) encNat :=
      (listGetD 0).comp ((hhc.comp (fst _ _)).prod (snd _ _))
    exact computableInPolyTime_weightedSetMk helem hwt
  exact computableInPolyTime_weightedSetSystemMk hground hsets

/-- `sama3ToSetCover` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_sama3ToSetCover :
    ComputableInPolyTime sama3ToSetCover encSAMA3 encSetSystem :=
  WeightedSetSystem.computableInPolyTime_toSetSystem.comp
    computableInPolyTime_sama3ToWeightedSetCover

/-- **Lemma 5 (`\label{lem1}`, weighted forward direction)**: SA/MA 3 reduces to Weighted Set Cover
in polynomial time preserving validity, feasibility, costs, and approximation ratios identically. -/
theorem lemma5_sama3_le_weightedSetCover :
    ApproxPreservingReducible minSAMA3 minWeightedSetCover encSAMA3 encWeightedSetSystem
      (encList encNat) (encList encNat) (fun _ ρ => ρ) := by
  refine ⟨sama3ToWeightedSetCover, fun _ C => C, computableInPolyTime_sama3ToWeightedSetCover,
    snd _ _, fun I hI => (sama3ToWeightedSetCover_coverable_iff I).2 hI,
    fun I C _ hC => (sama3ToSetCover_isCoverList_iff I C).1 hC, ?_⟩
  intro I ρ C _ hC hcost
  have hlt : ∀ h ∈ C, h < I.hubCosts.length :=
    ((I.isFeasibleList_eq_true_iff C).1 ((sama3ToSetCover_isCoverList_iff I C).1 hC)).1
  simp only [minSAMA3_cost, minSAMA3_opt, minWeightedSetCover] at hcost ⊢
  rwa [sama3ToWeightedSetCover_listCost_eq I hlt, sama3ToWeightedSetCover_optCoverWeight_eq I]
    at hcost

/-- **Lemma 5 (`\label{lem1}`, unweighted forward direction)**: unweighted SA/MA 3 reduces to
unweighted Set Cover in polynomial time preserving approximation ratios identically. -/
theorem lemma5_unweighted_sama3_le_setCover :
    ApproxPreservingReducible minUnweightedSAMA3 minSetCover encSAMA3 encSetSystem
      (encList encNat) (encList encNat) (fun _ ρ => ρ) := by
  refine ⟨sama3ToSetCover, fun _ C => C, computableInPolyTime_sama3ToSetCover,
    snd _ _, fun I hI => (sama3ToSetCover_coverable_iff I).2 hI.2,
    fun I C _ hC => (sama3ToSetCover_isCoverList_iff I C).1 hC, ?_⟩
  rintro I ρ C ⟨hU, _⟩ hC hcost
  have hlt : ∀ h ∈ C, h < I.hubCosts.length :=
    ((I.isFeasibleList_eq_true_iff C).1 ((sama3ToSetCover_isCoverList_iff I C).1 hC)).1
  have hlen : hubListCost I.hubCosts C = C.length :=
    hubListCost_eq_length_of_unweighted hU hlt
  simp only [minUnweightedSAMA3_cost, minUnweightedSAMA3_opt, minSetCover] at hcost ⊢
  rw [hlen, ← sama3ToSetCover_optCoverSize_eq hU]
  exact hcost

/-! ### Part 2: (Weighted) Set Cover → SA/MA 3 -/

/-- Transform a Weighted Set Cover instance into an equivalent SA/MA 3 instance
(`main.tex:923–930`): one branch per ground element `j < W.ground.length` (so `|B| = |E|`),
one hub per candidate set with opening cost equal to its weight, and edge `(j, h)` iff
`W.ground[j] ∈ W.sets[h].elements`. -/
@[expose] def weightedSetCoverToSAMA3 (W : WeightedSetSystem) : SAMA3Instance where
  numBranches := W.ground.length
  hubCosts := W.sets.map WeightedSet.weight
  bhEdges :=
    (List.range W.ground.length).flatMap fun j =>
      ((List.range W.sets.length).filter fun h =>
        decide (W.ground.getD j 0 ∈ (W.sets.getD h ⟨[], 0⟩).elements)).map fun h => (j, h)

/-- Transform an unweighted Set Cover instance into an unweighted SA/MA 3 instance
(`main.tex:932`): every hub receives opening cost `1`. -/
@[expose] def setCoverToUnweightedSAMA3 (S : SetSystem) : SAMA3Instance :=
  weightedSetCoverToSAMA3 S.toWeighted

@[simp] theorem weightedSetCoverToSAMA3_numBranches (W : WeightedSetSystem) :
    (weightedSetCoverToSAMA3 W).numBranches = W.ground.length := rfl

@[simp] theorem weightedSetCoverToSAMA3_hubCosts_length (W : WeightedSetSystem) :
    (weightedSetCoverToSAMA3 W).hubCosts.length = W.sets.length := by
  simp [weightedSetCoverToSAMA3]

@[simp] theorem setCoverToUnweightedSAMA3_numBranches (S : SetSystem) :
    (setCoverToUnweightedSAMA3 S).numBranches = S.ground.length := rfl

theorem setCoverToUnweightedSAMA3_isUnweighted (S : SetSystem) :
    IsUnweighted (setCoverToUnweightedSAMA3 S).hubCosts := by
  intro c hc
  simp only [setCoverToUnweightedSAMA3, weightedSetCoverToSAMA3, SetSystem.toWeighted,
    List.mem_map] at hc
  obtain ⟨_, ⟨_, _, rfl⟩, rfl⟩ := hc
  rfl

private theorem mem_weightedSetCoverToSAMA3_bhEdges (W : WeightedSetSystem) (j h : ℕ) :
    (j, h) ∈ (weightedSetCoverToSAMA3 W).bhEdges ↔
      j < W.ground.length ∧ h < W.sets.length ∧
        W.ground.getD j 0 ∈ (W.sets.getD h ⟨[], 0⟩).elements := by
  simp only [weightedSetCoverToSAMA3, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨j', hj', h', ⟨hh', hmem⟩, rfl, rfl⟩
    exact ⟨hj', hh', hmem⟩
  · rintro ⟨hj, hh, hmem⟩
    exact ⟨j, hj, h, ⟨hh, hmem⟩, rfl, rfl⟩

theorem weightedSetCoverToSAMA3_isMA3Cover_iff (W : WeightedSetSystem)
    (C : Finset (Fin W.sets.length)) :
    (weightedSetCoverToSAMA3 W).IsMA3Cover
        (C.map ⟨fun h => ⟨h.1, by simp [h.isLt]⟩, fun _ _ e => Fin.ext (Fin.mk.inj e)⟩) ↔
      W.IsCover C := by
  constructor
  · intro hcov u hu
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hu
    obtain ⟨h', hh', hbh⟩ := hcov ⟨j, hj⟩
    obtain ⟨h, hhC, rfl⟩ := Finset.mem_map.1 hh'
    obtain ⟨_, _, hmem⟩ := (mem_weightedSetCoverToSAMA3_bhEdges W j h.1).1 hbh
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ h.isLt] at hmem
    exact ⟨h, hhC, hmem⟩
  · intro hcov b
    obtain ⟨h, hhC, hmem⟩ := hcov W.ground[b.1] (List.getElem_mem b.isLt)
    refine ⟨⟨h.1, by simp [h.isLt]⟩, Finset.mem_map.2 ⟨h, hhC, rfl⟩, ?_⟩
    rw [mem_weightedSetCoverToSAMA3_bhEdges]
    refine ⟨b.isLt, h.isLt, ?_⟩
    rwa [List.getD_eq_getElem _ _ b.isLt, List.getD_eq_getElem _ _ h.isLt]

theorem weightedSetCoverToSAMA3_setCost (W : WeightedSetSystem) (C : Finset (Fin W.sets.length)) :
    hubSetCost (weightedSetCoverToSAMA3 W).hubCosts
        (C.map ⟨fun h => ⟨h.1, by simp [h.isLt]⟩, fun _ _ e => Fin.ext (Fin.mk.inj e)⟩) =
      W.coverWeight C := by
  rw [WeightedSetSystem.coverWeight,
    hubSetCost_congr_sum (f := fun h => (weightedSetCoverToSAMA3 W).hubCosts[h]) (fun _ _ => rfl),
    Finset.sum_map]
  refine Finset.sum_congr rfl fun h _ => ?_
  change (weightedSetCoverToSAMA3 W).hubCosts[h.1]'(by simp [h.isLt]) = W.sets[h.1].weight
  simp [weightedSetCoverToSAMA3]

theorem weightedSetCoverToSAMA3_feasible_iff (W : WeightedSetSystem) :
    (weightedSetCoverToSAMA3 W).Feasible ↔ W.Coverable := by
  let emb : Fin W.sets.length ↪ Fin (weightedSetCoverToSAMA3 W).hubCosts.length :=
    ⟨fun h => ⟨h.1, by simp [h.isLt]⟩, fun _ _ e => Fin.ext (Fin.mk.inj e)⟩
  constructor
  · rintro ⟨C, hC⟩
    let C' : Finset (Fin W.sets.length) := Finset.univ.filter fun h => emb h ∈ C
    have hmap : C'.map emb = C := by
      ext h'
      simp only [Finset.mem_map, C', Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h, hh, rfl⟩; exact hh
      · intro hh
        have hlt : h'.1 < W.sets.length := by simpa using h'.isLt
        have hemb : emb ⟨h'.1, hlt⟩ = h' := Fin.ext rfl
        exact ⟨⟨h'.1, hlt⟩, by rwa [hemb], hemb⟩
    exact ⟨C', (weightedSetCoverToSAMA3_isMA3Cover_iff W C').1 (hmap.symm ▸ hC)⟩
  · rintro ⟨C, hC⟩
    exact ⟨C.map emb, (weightedSetCoverToSAMA3_isMA3Cover_iff W C).2 hC⟩

theorem weightedSetCoverToSAMA3_optCost_eq (W : WeightedSetSystem) :
    (weightedSetCoverToSAMA3 W).optCost = W.optCoverWeight := by
  let emb : Fin W.sets.length ↪ Fin (weightedSetCoverToSAMA3 W).hubCosts.length :=
    ⟨fun h => ⟨h.1, by simp [h.isLt]⟩, fun _ _ e => Fin.ext (Fin.mk.inj e)⟩
  by_cases hW : W.Coverable
  · have hF := (weightedSetCoverToSAMA3_feasible_iff W).2 hW
    refine le_antisymm ?_ ?_
    · obtain ⟨C, hC, hwt⟩ := WeightedSetSystem.exists_isCover_optCoverWeight hW
      have h1 := SAMA3Instance.optCost_le ((weightedSetCoverToSAMA3_isMA3Cover_iff W C).2 hC)
      rw [weightedSetCoverToSAMA3_setCost] at h1
      exact h1.trans_eq hwt
    · obtain ⟨C, hC, hcost⟩ := SAMA3Instance.exists_optCost hF
      let C' : Finset (Fin W.sets.length) := Finset.univ.filter fun h => emb h ∈ C
      have hmap : C'.map emb = C := by
        ext h'
        simp only [Finset.mem_map, C', Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h, hh, rfl⟩; exact hh
        · intro hh
          have hlt : h'.1 < W.sets.length := by simpa using h'.isLt
          have hemb : emb ⟨h'.1, hlt⟩ = h' := Fin.ext rfl
          exact ⟨⟨h'.1, hlt⟩, by rwa [hemb], hemb⟩
      have hC' := (weightedSetCoverToSAMA3_isMA3Cover_iff W C').1 (hmap.symm ▸ hC)
      have hwt : W.coverWeight C' = hubSetCost (weightedSetCoverToSAMA3 W).hubCosts C := by
        rw [← weightedSetCoverToSAMA3_setCost, hmap]
      exact (WeightedSetSystem.optCoverWeight_le hC').trans_eq (hwt.trans hcost)
  · rw [SAMA3Instance.optCost_eq_zero_of_not_feasible
      (mt (weightedSetCoverToSAMA3_feasible_iff W).1 hW),
      WeightedSetSystem.optCoverWeight_eq_zero_of_not_coverable hW]

theorem setCoverToUnweightedSAMA3_feasible_iff (S : SetSystem) :
    (setCoverToUnweightedSAMA3 S).Feasible ↔ S.Coverable := by
  rw [setCoverToUnweightedSAMA3, weightedSetCoverToSAMA3_feasible_iff, coverable_toWeighted_iff]

theorem setCoverToUnweightedSAMA3_optCost_eq (S : SetSystem) :
    (setCoverToUnweightedSAMA3 S).optCost = S.optCoverSize := by
  rw [setCoverToUnweightedSAMA3, weightedSetCoverToSAMA3_optCost_eq, optCoverWeight_toWeighted]

theorem weightedSetCoverToSAMA3_isFeasibleList_iff (W : WeightedSetSystem) (C : List ℕ) :
    (weightedSetCoverToSAMA3 W).isFeasibleList C = true ↔
      W.toSetSystem.isCoverList C = true := by
  rw [SAMA3Instance.isFeasibleList_eq_true_iff, SetSystem.isCoverList_eq_true_iff]
  simp only [weightedSetCoverToSAMA3_hubCosts_length, weightedSetCoverToSAMA3_numBranches,
    WeightedSetSystem.toSetSystem, List.length_map]
  constructor
  · rintro ⟨hlt, hcov⟩
    refine ⟨hlt, fun u hu => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hu
    obtain ⟨i, hiC, hbh⟩ := hcov ⟨j, hj⟩
    obtain ⟨_, hi, hmem⟩ := (mem_weightedSetCoverToSAMA3_bhEdges W j i).1 hbh
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hi] at hmem
    exact ⟨i, hiC, hi, by simpa using hmem⟩
  · rintro ⟨hlt, hcov⟩
    refine ⟨hlt, fun b => ?_⟩
    obtain ⟨i, hiC, hi, hmem⟩ := hcov W.ground[b.1] (List.getElem_mem b.isLt)
    refine ⟨i, hiC, (mem_weightedSetCoverToSAMA3_bhEdges W b.1 i).2 ⟨b.isLt, hi, ?_⟩⟩
    rw [List.getD_eq_getElem _ _ b.isLt, List.getD_eq_getElem _ _ hi]
    simpa using hmem

theorem weightedSetCoverToSAMA3_listCost_eq (W : WeightedSetSystem) {C : List ℕ}
    (hC : ∀ i ∈ C, i < W.sets.length) :
    hubListCost (weightedSetCoverToSAMA3 W).hubCosts C =
      (C.map fun i => (W.sets.getD i ⟨[], 0⟩).weight).sum := by
  refine hubListCost_map_congr fun i hi => ?_
  have hlt := hC i hi
  simp only [weightedSetCoverToSAMA3]
  rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getD_eq_getElem _ _ hlt]
  simp

/-- `weightedSetCoverToSAMA3` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_weightedSetCoverToSAMA3 :
    ComputableInPolyTime weightedSetCoverToSAMA3 encWeightedSetSystem encSAMA3 := by
  unfold weightedSetCoverToSAMA3
  have hG := computableInPolyTime_weightedSetSystemGround
  have hS := computableInPolyTime_weightedSetSystemSets
  have hnb : ComputableInPolyTime (fun W : WeightedSetSystem => W.ground.length)
      encWeightedSetSystem encUnary := (length_list encNat).comp hG
  have hnh : ComputableInPolyTime (fun W : WeightedSetSystem => W.sets.length)
      encWeightedSetSystem encUnary := (length_list encWeightedSet).comp hS
  have hcosts : ComputableInPolyTime
      (fun W : WeightedSetSystem => W.sets.map WeightedSet.weight)
      encWeightedSetSystem (encList encNat) :=
    (ComputableInPolyTime.map computableInPolyTime_weightedSetWeight).comp hS
  have hgrange : ComputableInPolyTime (fun W : WeightedSetSystem => List.range W.ground.length)
      encWeightedSetSystem (encList encUnary) :=
    ComputableInPolyTime.range.comp hnb
  have hsrange : ComputableInPolyTime (fun W : WeightedSetSystem => List.range W.sets.length)
      encWeightedSetSystem (encList encUnary) :=
    ComputableInPolyTime.range.comp hnh
  have hbh : ComputableInPolyTime
      (fun W : WeightedSetSystem =>
        (List.range W.ground.length).flatMap fun j =>
          ((List.range W.sets.length).filter fun h =>
            decide (W.ground.getD j 0 ∈ (W.sets.getD h ⟨[], 0⟩).elements)).map fun h => (j, h))
      encWeightedSetSystem (encList (encPair encNat encNat)) := by
    refine flatMapWithInput hgrange ?_
    have hfilt : ComputableInPolyTime
        (fun p : WeightedSetSystem × ℕ =>
          (List.range p.1.sets.length).filter fun h =>
            decide (p.1.ground.getD p.2 0 ∈ (p.1.sets.getD h ⟨[], 0⟩).elements))
        (encPair encWeightedSetSystem encUnary) (encList encUnary) := by
      refine filterWithInput (hsrange.comp (fst _ _)) ?_
      let E := encPair (encPair encWeightedSetSystem encUnary) encUnary
      have hW : ComputableInPolyTime (fun q : (WeightedSetSystem × ℕ) × ℕ => q.1.1)
          E encWeightedSetSystem := (fst _ _).comp (fst _ _)
      have hj : ComputableInPolyTime (fun q : (WeightedSetSystem × ℕ) × ℕ => q.1.2)
          E encUnary := (snd _ _).comp (fst _ _)
      have hh : ComputableInPolyTime (fun q : (WeightedSetSystem × ℕ) × ℕ => q.2)
          E encUnary := snd _ _
      have helem : ComputableInPolyTime
          (fun q : (WeightedSetSystem × ℕ) × ℕ => q.1.1.ground.getD q.1.2 0) E encNat :=
        (listGetD 0).comp ((hG.comp hW).prod hj)
      have hset : ComputableInPolyTime
          (fun q : (WeightedSetSystem × ℕ) × ℕ => (q.1.1.sets.getD q.2 ⟨[], 0⟩).elements)
          E (encList encNat) :=
        computableInPolyTime_weightedSetElements.comp
          ((listGetD (⟨[], 0⟩ : WeightedSet)).comp ((hS.comp hW).prod hh))
      exact decide_mem hset helem
    refine mapWithInput hfilt ?_
    let E := encPair (encPair encWeightedSetSystem encUnary) encUnary
    have hj_b : ComputableInPolyTime (fun q : (WeightedSetSystem × ℕ) × ℕ => q.1.2) E encNat :=
      ComputableInPolyTime.unary_to_binary.comp ((snd _ _).comp (fst _ _))
    have hh_b : ComputableInPolyTime (fun q : (WeightedSetSystem × ℕ) × ℕ => q.2) E encNat :=
      ComputableInPolyTime.unary_to_binary.comp (snd _ _)
    exact hj_b.prod hh_b
  exact encSAMA3_mk_polyTime hnb hcosts hbh

/-- `setCoverToUnweightedSAMA3` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_setCoverToUnweightedSAMA3 :
    ComputableInPolyTime setCoverToUnweightedSAMA3 encSetSystem encSAMA3 :=
  computableInPolyTime_weightedSetCoverToSAMA3.comp computableInPolyTime_toWeighted

/-- **Lemma 5 (`\label{lem1}`, weighted reverse direction)**: Weighted Set Cover reduces to SA/MA 3
in polynomial time preserving validity, feasibility, costs, and approximation ratios identically. -/
theorem lemma5_weightedSetCover_le_sama3 :
    ApproxPreservingReducible minWeightedSetCover minSAMA3 encWeightedSetSystem encSAMA3
      (encList encNat) (encList encNat) (fun _ ρ => ρ) := by
  refine ⟨weightedSetCoverToSAMA3, fun _ C => C, computableInPolyTime_weightedSetCoverToSAMA3,
    snd _ _, fun W hW => (weightedSetCoverToSAMA3_feasible_iff W).2 hW,
    fun W C _ hC => (weightedSetCoverToSAMA3_isFeasibleList_iff W C).1 hC, ?_⟩
  intro W ρ C _ hC hcost
  have hlt : ∀ i ∈ C, i < W.sets.length := by
    intro i hi
    simpa [weightedSetCoverToSAMA3] using ((weightedSetCoverToSAMA3 W).isFeasibleList_eq_true_iff C
      |>.1 hC).1 i hi
  simp only [minWeightedSetCover, minSAMA3_cost, minSAMA3_opt] at hcost ⊢
  rwa [weightedSetCoverToSAMA3_listCost_eq W hlt, weightedSetCoverToSAMA3_optCost_eq W] at hcost

/-- **Lemma 5 (`\label{lem1}`, unweighted reverse direction)**: unweighted Set Cover reduces to
unweighted SA/MA 3 in polynomial time preserving approximation ratios identically. -/
theorem lemma5_setCover_le_unweighted_sama3 :
    ApproxPreservingReducible minSetCover minUnweightedSAMA3 encSetSystem encSAMA3
      (encList encNat) (encList encNat) (fun _ ρ => ρ) := by
  refine ⟨setCoverToUnweightedSAMA3, fun _ C => C, computableInPolyTime_setCoverToUnweightedSAMA3,
    snd _ _, fun S hS => ⟨setCoverToUnweightedSAMA3_isUnweighted S,
      (setCoverToUnweightedSAMA3_feasible_iff S).2 hS⟩,
    fun S C _ hC => by
      have h := (weightedSetCoverToSAMA3_isFeasibleList_iff S.toWeighted C).1 hC
      simpa [minSetCover, toSetSystem_toWeighted] using h, ?_⟩
  intro S ρ C _ hC hcost
  have hlt : ∀ i ∈ C, i < S.sets.length := by
    intro i hi
    have h := ((weightedSetCoverToSAMA3 S.toWeighted).isFeasibleList_eq_true_iff C).1 hC |>.1 i hi
    simpa [setCoverToUnweightedSAMA3, weightedSetCoverToSAMA3, SetSystem.toWeighted] using h
  have hlist : hubListCost (setCoverToUnweightedSAMA3 S).hubCosts C = C.length := by
    rw [setCoverToUnweightedSAMA3,
      weightedSetCoverToSAMA3_listCost_eq S.toWeighted (fun i hi => by
        simpa [SetSystem.toWeighted] using hlt i hi)]
    calc (C.map fun i => (S.toWeighted.sets.getD i ⟨[], 0⟩).weight).sum
        = (C.map fun _ => 1).sum := congrArg List.sum <| List.map_congr_left fun i hi => by
            rw [List.getD_eq_getElem _ _ (by simp [SetSystem.toWeighted, hlt i hi])]
            simp [SetSystem.toWeighted]
      _ = C.length := by simp
  simp only [minSetCover, minUnweightedSAMA3_cost, minUnweightedSAMA3_opt] at hcost ⊢
  rwa [hlist, setCoverToUnweightedSAMA3_optCost_eq S] at hcost

/-! ### Part 3: Certified Polynomial-Time Chvátal Greedy Algorithm (`O(log |B|)`) -/

/-- Number of currently uncovered branches covered by hub `h`. -/
@[expose] def hubGain (I : SAMA3Instance) (uncov : List ℕ) (h : ℕ) : ℕ :=
  uncov.countP fun b => I.bhAdjBool b h

/-- Single comparison step of Chvátal's minimum cost-per-newly-covered-branch hub selection, using
exact integer cross-multiplication and sentinel `I.hubCosts.length` for "no hub yet". -/
@[expose] def bestHubStep (I : SAMA3Instance) (uncov : List ℕ) (best h : ℕ) : ℕ :=
  let g := hubGain I uncov h
  if g = 0 then best
  else if best = I.hubCosts.length then h
  else if I.hubCosts.getD h 0 * hubGain I uncov best < I.hubCosts.getD best 0 * g then h
  else best

/-- Select the earliest hub minimizing `c_h / |N(h) ∩ uncov|` among hubs covering at least one
branch in `uncov` (or `I.hubCosts.length` if none does). -/
@[expose] def bestHub (I : SAMA3Instance) (uncov : List ℕ) : ℕ :=
  (List.range I.hubCosts.length).foldl (bestHubStep I uncov) I.hubCosts.length

/-- One iteration of Chvátal's greedy algorithm on state `(chosen, uncovered)`. -/
@[expose] def greedyStep (I : SAMA3Instance) (st : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let h := bestHub I st.2
  if h < I.hubCosts.length then
    (st.1 ++ [h], st.2.filter fun b => !I.bhAdjBool b h)
  else st

/-- **Chvátal's greedy algorithm for SA/MA 3** (`main.tex:919`): iteratively selects the hub
minimizing opening cost per newly covered branch for `|B|` rounds. -/
@[expose] def greedySAMA3 (I : SAMA3Instance) : List ℕ :=
  ((greedyStep I)^[I.numBranches] ([], List.range I.numBranches)).1

/-- Branch neighborhood finset of hub `h` in SA/MA 3 instance `I`. -/
@[expose] def hubSetFinset (I : SAMA3Instance) (h : Fin I.hubCosts.length) : Finset ℕ :=
  ((List.range I.numBranches).filter fun b => I.bhAdjBool b h.1).toFinset

private theorem mem_hubSetFinset (I : SAMA3Instance) (h : Fin I.hubCosts.length) (b : ℕ) :
    b ∈ hubSetFinset I h ↔ b < I.numBranches ∧ I.bhAdjBool b h.1 = true := by
  simp [hubSetFinset]

private theorem hubGain_eq_card_inter (I : SAMA3Instance) {uncov : List ℕ}
    (hnd : uncov.Nodup) (hlt : ∀ b ∈ uncov, b < I.numBranches) (h : Fin I.hubCosts.length) :
    hubGain I uncov h.1 = (hubSetFinset I h ∩ uncov.toFinset).card := by
  rw [hubGain, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext b
  simp only [List.mem_toFinset, List.mem_filter, Finset.mem_inter, mem_hubSetFinset]
  exact ⟨fun ⟨hb, hadj⟩ => ⟨⟨hlt b hb, hadj⟩, hb⟩, fun ⟨⟨_, hadj⟩, hb⟩ => ⟨hb, hadj⟩⟩

private theorem bestHub_foldl_eq (I : SAMA3Instance) {uncov : List ℕ}
    (hnd : uncov.Nodup) (hlt : ∀ b ∈ uncov, b < I.numBranches)
    (l : List (Fin I.hubCosts.length)) (acc : Option (Fin I.hubCosts.length))
    (hacc : ∀ j, acc = some j → (hubSetFinset I j ∩ uncov.toFinset).Nonempty) :
    (l.map Fin.val).foldl (bestHubStep I uncov) (acc.elim I.hubCosts.length Fin.val) =
      ((l.filter fun j => decide (hubSetFinset I j ∩ uncov.toFinset).Nonempty).foldl
        (List.argAux fun b c =>
          costPerUncovered (hubSetFinset I) (fun j => (I.hubCosts.getD j.1 0 : ℝ))
              uncov.toFinset b <
            costPerUncovered (hubSetFinset I) (fun j => (I.hubCosts.getD j.1 0 : ℝ))
              uncov.toFinset c)
        acc).elim I.hubCosts.length Fin.val := by
  induction l generalizing acc with
  | nil => rfl
  | cons j l ih =>
    simp only [List.map_cons, List.foldl_cons, List.filter_cons]
    have hgain : hubGain I uncov j.1 = (hubSetFinset I j ∩ uncov.toFinset).card :=
      hubGain_eq_card_inter I hnd hlt j
    by_cases hne : (hubSetFinset I j ∩ uncov.toFinset).Nonempty
    · have hgpos : 0 < hubGain I uncov j.1 := hgain ▸ hne.card_pos
      simp only [decide_eq_true hne, ↓reduceIte, List.foldl_cons]
      cases acc with
      | none =>
        have hstep : bestHubStep I uncov I.hubCosts.length j.1 = j.1 := by
          simp [bestHubStep, hgpos.ne']
        simpa only [Option.elim, List.argAux, hstep] using
          ih (some j) (fun _ e => Option.some.inj e ▸ hne)
      | some k =>
        have hkne : (hubSetFinset I k ∩ uncov.toFinset).Nonempty := hacc k rfl
        have hkpos : 0 < hubGain I uncov k.1 := (hubGain_eq_card_inter I hnd hlt k) ▸ hkne.card_pos
        have hcross : I.hubCosts.getD j.1 0 * hubGain I uncov k.1 <
            I.hubCosts.getD k.1 0 * hubGain I uncov j.1 ↔
            costPerUncovered (hubSetFinset I) (fun x => (I.hubCosts.getD x.1 0 : ℝ))
                uncov.toFinset j <
              costPerUncovered (hubSetFinset I) (fun x => (I.hubCosts.getD x.1 0 : ℝ))
                uncov.toFinset k := by
          simp only [costPerUncovered, ← hubGain_eq_card_inter I hnd hlt j,
            ← hubGain_eq_card_inter I hnd hlt k]
          have h1 : (0 : ℝ) < hubGain I uncov j.1 := by exact_mod_cast hgpos
          have h2 : (0 : ℝ) < hubGain I uncov k.1 := by exact_mod_cast hkpos
          rw [div_lt_div_iff₀ h1 h2]
          exact_mod_cast Iff.rfl
        have hstep : bestHubStep I uncov k.1 j.1 =
            if costPerUncovered (hubSetFinset I) (fun x => (I.hubCosts.getD x.1 0 : ℝ))
                uncov.toFinset j <
              costPerUncovered (hubSetFinset I) (fun x => (I.hubCosts.getD x.1 0 : ℝ))
                uncov.toFinset k
            then j.1 else k.1 := by
          simp only [bestHubStep, hgpos.ne', ↓reduceIte, k.isLt.ne, hcross]
        by_cases hlt' : costPerUncovered (hubSetFinset I) (fun x => (I.hubCosts.getD x.1 0 : ℝ))
            uncov.toFinset j <
          costPerUncovered (hubSetFinset I) (fun x => (I.hubCosts.getD x.1 0 : ℝ)) uncov.toFinset k
        · simpa only [Option.elim, List.argAux, hstep, hlt', ↓reduceIte] using
            ih (some j) (fun _ e => Option.some.inj e ▸ hne)
        · simpa only [Option.elim, List.argAux, hstep, hlt', ↓reduceIte] using
            ih (some k) (fun _ e => Option.some.inj e ▸ hkne)
    · have hg0 : hubGain I uncov j.1 = 0 := hgain.trans (Finset.not_nonempty_iff_eq_empty.1 hne
        ▸ Finset.card_empty)
      simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte, bestHubStep, hg0]
      exact ih acc hacc

private theorem bestHub_eq_bestSet (I : SAMA3Instance) {uncov : List ℕ}
    (hnd : uncov.Nodup) (hlt : ∀ b ∈ uncov, b < I.numBranches) :
    bestHub I uncov =
      (bestSet (hubSetFinset I) (fun j => (I.hubCosts.getD j.1 0 : ℝ))
        (List.finRange I.hubCosts.length) uncov.toFinset).elim I.hubCosts.length Fin.val := by
  have hrange : List.range I.hubCosts.length = (List.finRange I.hubCosts.length).map Fin.val :=
    List.ext_getElem (by simp) fun i h1 h2 => by simp
  rw [bestHub, hrange]
  simpa [bestSet, List.argmin] using
    bestHub_foldl_eq I hnd hlt (List.finRange I.hubCosts.length) none (by simp)

private theorem greedyStep_iterate_of_not_lt (I : SAMA3Instance) (st : List ℕ × List ℕ)
    (h : ¬ bestHub I st.2 < I.hubCosts.length) :
    ∀ k, (greedyStep I)^[k] st = st
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply]
    have h1 : greedyStep I st = st := by simp [greedyStep, h]
    rw [h1]
    exact greedyStep_iterate_of_not_lt I st h k

private theorem greedyStep_iterate_eq_greedyLoop (I : SAMA3Instance) :
    ∀ k (chosen uncov : List ℕ), uncov.Nodup → (∀ b ∈ uncov, b < I.numBranches) →
      ((greedyStep I)^[k] (chosen, uncov)).1 =
        chosen ++ (greedyLoop (hubSetFinset I) (fun j => (I.hubCosts.getD j.1 0 : ℝ))
          (List.finRange I.hubCosts.length) k uncov.toFinset).map Fin.val
  | 0, chosen, _, _, _ => by simp [greedyLoop]
  | k + 1, chosen, uncov, hnd, hlt => by
    rw [Function.iterate_succ_apply, greedyLoop]
    have hb := bestHub_eq_bestSet I hnd hlt
    cases hbest : bestSet (hubSetFinset I) (fun j => (I.hubCosts.getD j.1 0 : ℝ))
        (List.finRange I.hubCosts.length) uncov.toFinset with
    | none =>
      rw [hbest, Option.elim] at hb
      have hst : greedyStep I (chosen, uncov) = (chosen, uncov) := by simp [greedyStep, hb]
      rw [hst, greedyStep_iterate_of_not_lt I (chosen, uncov) (by dsimp only; omega) k]
      simp
    | some j =>
      rw [hbest, Option.elim] at hb
      have hst : greedyStep I (chosen, uncov) =
          (chosen ++ [j.1], uncov.filter fun b => !I.bhAdjBool b j.1) := by
        simp [greedyStep, hb, j.isLt]
      rw [hst]
      have hnd' : (uncov.filter fun b => !I.bhAdjBool b j.1).Nodup := hnd.filter _
      have hlt' : ∀ b ∈ uncov.filter (fun b => !I.bhAdjBool b j.1), b < I.numBranches :=
        fun b hb' => hlt b (List.mem_filter.1 hb').1
      have hset : (uncov.filter fun b => !I.bhAdjBool b j.1).toFinset =
          uncov.toFinset \ hubSetFinset I j := by
        ext b
        simp only [List.mem_toFinset, List.mem_filter, Bool.not_eq_true', Finset.mem_sdiff,
          mem_hubSetFinset]
        constructor
        · rintro ⟨hbu, hfalse⟩
          exact ⟨hbu, fun ⟨_, ht⟩ => by simp [hfalse] at ht⟩
        · rintro ⟨hbu, hnot⟩
          refine ⟨hbu, Bool.eq_false_iff.2 fun ht => hnot ⟨hlt b hbu, ht⟩⟩
      rw [greedyStep_iterate_eq_greedyLoop I k _ _ hnd' hlt', hset]
      simp

/-- **Exact identity**: the computable `greedySAMA3 I` produces the exact same sequence of hubs
as `Cslib.Algorithms.Lean.SetCover.greedy` on the SA/MA 3 set system. -/
theorem greedySAMA3_eq_greedy (I : SAMA3Instance) :
    greedySAMA3 I =
      (greedy (hubSetFinset I) (fun j => (I.hubCosts.getD j.1 0 : ℝ))
        (List.finRange I.hubCosts.length) (List.range I.numBranches).toFinset).map Fin.val := by
  have hcard : (List.range I.numBranches).toFinset.card = I.numBranches := by
    rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]
  rw [greedySAMA3, greedy, hcard]
  simpa using greedyStep_iterate_eq_greedyLoop I I.numBranches [] (List.range I.numBranches)
    List.nodup_range (fun b hb => List.mem_range.1 hb)

private theorem bestHubStep_le (I : SAMA3Instance) (uncov : List ℕ) (best h : ℕ)
    (hb : best ≤ I.hubCosts.length) (hh : h < I.hubCosts.length) :
    bestHubStep I uncov best h ≤ I.hubCosts.length := by
  dsimp only [bestHubStep]
  split_ifs <;> omega

private theorem bestHub_le (I : SAMA3Instance) (uncov : List ℕ) :
    bestHub I uncov ≤ I.hubCosts.length := by
  unfold bestHub
  suffices ∀ l : List ℕ, (∀ h ∈ l, h < I.hubCosts.length) →
      ∀ init ≤ I.hubCosts.length, l.foldl (bestHubStep I uncov) init ≤ I.hubCosts.length from
    this (List.range I.hubCosts.length) (fun h hh => List.mem_range.1 hh) _ le_rfl
  intro l
  induction l with
  | nil => intro _ init hi; exact hi
  | cons a t ih =>
    intro hall init hi
    exact ih (fun h hh => hall h (List.mem_cons_of_mem _ hh)) _
      (bestHubStep_le I uncov init a hi (hall a (List.mem_cons_self ..)))

private theorem length_encList_unary_le_sama3 {l : List ℕ} {M : ℕ} (hM : ∀ x ∈ l, x ≤ M) :
    (encList encUnary l).length ≤ l.length * (2 * M + 2) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : (encUnary a).length ≤ M := by
      simpa [encUnary_apply] using hM a (List.mem_cons_self ..)
    have ht := ih fun x hx => hM x (List.mem_cons_of_mem _ hx)
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    have hmul : (t.length + 1) * (2 * M + 2) = t.length * (2 * M + 2) + (2 * M + 2) := by ring
    omega

private theorem greedyStep_iterate_inv (I : SAMA3Instance) :
    ∀ i, ((greedyStep I)^[i] ([], List.range I.numBranches)).1.length ≤ i ∧
      (∀ h ∈ ((greedyStep I)^[i] ([], List.range I.numBranches)).1, h < I.hubCosts.length) ∧
      ((greedyStep I)^[i] ([], List.range I.numBranches)).2.length ≤ I.numBranches ∧
      (∀ b ∈ ((greedyStep I)^[i] ([], List.range I.numBranches)).2, b < I.numBranches)
  | 0 => ⟨by simp, by simp, by simp, fun b hb => List.mem_range.1 hb⟩
  | i + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := greedyStep_iterate_inv I i
    rw [Function.iterate_succ_apply']
    set st := (greedyStep I)^[i] ([], List.range I.numBranches)
    dsimp only [greedyStep]
    split_ifs with hlt
    · refine ⟨by simp; omega, fun h hh => ?_, (List.length_filter_le ..).trans h3,
        fun b hb => h4 b (List.mem_filter.1 hb).1⟩
      rcases List.mem_append.1 hh with hm | hm
      · exact h2 h hm
      · exact (List.mem_singleton.1 hm) ▸ hlt
    · exact ⟨by omega, h2, h3, h4⟩

/-- `greedySAMA3` is computable in multi-tape polynomial time. -/
@[fun_prop] theorem computableInPolyTime_greedySAMA3 :
    ComputableInPolyTime greedySAMA3 encSAMA3 (encList encNat) := by
  have hgain : ComputableInPolyTime
      (fun q : (SAMA3Instance × List ℕ) × ℕ => hubGain q.1.1 q.1.2 q.2)
      (encPair (encPair encSAMA3 (encList encUnary)) encUnary) encNat := by
    unfold hubGain
    have hcnt : ComputableInPolyTime
        (fun q : (SAMA3Instance × List ℕ) × ℕ => q.1.2.countP fun b => q.1.1.bhAdjBool b q.2)
        (encPair (encPair encSAMA3 (encList encUnary)) encUnary) encUnary := by
      refine countPWithInput ((snd _ _).comp (fst _ _)) ?_
      let E := encPair (encPair (encPair encSAMA3 (encList encUnary)) encUnary) encUnary
      have hI : ComputableInPolyTime (fun x : ((SAMA3Instance × List ℕ) × ℕ) × ℕ => x.1.1.1)
          E encSAMA3 := (fst _ _).comp ((fst _ _).comp (fst _ _))
      have hbh := encSAMA3_bhEdges_polyTime hI
      have hb : ComputableInPolyTime (fun x : ((SAMA3Instance × List ℕ) × ℕ) × ℕ => x.2)
          E encNat := ComputableInPolyTime.unary_to_binary.comp (snd _ _)
      have hh : ComputableInPolyTime (fun x : ((SAMA3Instance × List ℕ) × ℕ) × ℕ => x.1.2)
          E encNat := ComputableInPolyTime.unary_to_binary.comp ((snd _ _).comp (fst _ _))
      exact decide_mem hbh (hb.prod hh)
    exact ComputableInPolyTime.unary_to_binary.comp hcnt
  have hbest : ComputableInPolyTime
      (fun p : SAMA3Instance × List ℕ => bestHub p.1 p.2)
      (encPair encSAMA3 (encList encUnary)) encUnary := by
    unfold bestHub
    have hhrange : ComputableInPolyTime
        (fun p : SAMA3Instance × List ℕ => List.range p.1.hubCosts.length)
        (encPair encSAMA3 (encList encUnary)) (encList encUnary) :=
      ComputableInPolyTime.range.comp ((length_list encNat).comp
        (encSAMA3_hubCosts_polyTime (fst _ _)))
    have hinit : ComputableInPolyTime (fun p : SAMA3Instance × List ℕ => p.1.hubCosts.length)
        (encPair encSAMA3 (encList encUnary)) encUnary :=
      (length_list encNat).comp (encSAMA3_hubCosts_polyTime (fst _ _))
    have hstep : ComputableInPolyTime
        (fun q : ((SAMA3Instance × List ℕ) × ℕ) × ℕ => bestHubStep q.1.1.1 q.1.1.2 q.1.2 q.2)
        (encPair (encPair (encPair encSAMA3 (encList encUnary)) encUnary) encUnary) encUnary := by
      let T := ((SAMA3Instance × List ℕ) × ℕ) × ℕ
      let E := encPair (encPair (encPair encSAMA3 (encList encUnary)) encUnary) encUnary
      have hpar : ComputableInPolyTime (fun q : T => q.1.1) E
          (encPair encSAMA3 (encList encUnary)) :=
        (fst _ _).comp (fst _ _)
      have hI : ComputableInPolyTime (fun q : T => q.1.1.1) E encSAMA3 :=
        (fst _ _).comp hpar
      have hbest_u : ComputableInPolyTime (fun q : T => q.1.2) E encUnary :=
        (snd _ _).comp (fst _ _)
      have hh_u : ComputableInPolyTime (fun q : T => q.2) E encUnary := snd _ _
      have hg : ComputableInPolyTime (fun q : T => hubGain q.1.1.1 q.1.1.2 q.2) E encNat :=
        hgain.comp (hpar.prod hh_u)
      have hgb : ComputableInPolyTime (fun q : T => hubGain q.1.1.1 q.1.1.2 q.1.2) E encNat :=
        hgain.comp (hpar.prod hbest_u)
      have hhc := encSAMA3_hubCosts_polyTime hI
      have hlen_b : ComputableInPolyTime (fun q : T => q.1.1.1.hubCosts.length) E encNat :=
        ComputableInPolyTime.unary_to_binary.comp ((length_list encNat).comp hhc)
      have hbest_b : ComputableInPolyTime (fun q : T => q.1.2) E encNat :=
        ComputableInPolyTime.unary_to_binary.comp hbest_u
      have hch : ComputableInPolyTime (fun q : T => q.1.1.1.hubCosts.getD q.2 0) E encNat :=
        (listGetD 0).comp (hhc.prod hh_u)
      have hcb : ComputableInPolyTime (fun q : T => q.1.1.1.hubCosts.getD q.1.2 0) E encNat :=
        (listGetD 0).comp (hhc.prod hbest_u)
      have hite : ComputableInPolyTime
          (fun q : T =>
            if decide (hubGain q.1.1.1 q.1.1.2 q.2 = 0) = true then q.1.2
            else if decide (q.1.2 = q.1.1.1.hubCosts.length) = true then q.2
            else if decide (q.1.1.1.hubCosts.getD q.2 0 * hubGain q.1.1.1 q.1.1.2 q.1.2 <
              q.1.1.1.hubCosts.getD q.1.2 0 * hubGain q.1.1.1 q.1.1.2 q.2) = true then q.2
            else q.1.2) E encUnary :=
        (decide_eq' hg (const 0)).ite hbest_u
          ((decide_eq' hbest_b hlen_b).ite hh_u
            ((binary_lt' (binary_mul' hch hgb) (binary_mul' hcb hg)).ite hh_u hbest_u))
      exact hite.of_enc_eq fun q => by simp [bestHubStep]
    refine foldlWith id' hhrange hinit hstep (B := fun p => p.1.hubCosts.length) ?_ ?_
    · refine PolyBounded.of_forall_le 1 1 fun p => ?_
      have h1 : p.1.hubCosts.length ≤ (encSAMA3 p.1).length :=
        (length_le_length_encList encNat p.1.hubCosts).trans (encSAMA3_hubCosts_length_le p.1)
      have h2 : (encSAMA3 p.1).length ≤ (encPair encSAMA3 (encList encUnary) p).length := by
        simp only [length_encPair]; omega
      simp only [one_mul, pow_one]
      omega
    · intro p i _
      simp only [encUnary_apply, List.length_replicate]
      suffices ∀ l : List ℕ, (∀ h ∈ l, h < p.1.hubCosts.length) →
          ∀ init ≤ p.1.hubCosts.length,
            l.foldl (bestHubStep p.1 p.2) init ≤ p.1.hubCosts.length from
        this ((List.range p.1.hubCosts.length).take i)
          (fun h hh => List.mem_range.1 (List.mem_of_mem_take hh)) _ le_rfl
      intro l
      induction l with
      | nil => intro _ init hi; exact hi
      | cons a t ih =>
        intro hall init hi
        exact ih (fun h hh => hall h (List.mem_cons_of_mem _ hh)) _
          (bestHubStep_le p.1 p.2 init a hi (hall a (List.mem_cons_self ..)))
  let encSt := encPair (encList encUnary) (encList encUnary)
  have hgstep : ComputableInPolyTime
      (fun q : SAMA3Instance × (List ℕ × List ℕ) => greedyStep q.1 q.2)
      (encPair encSAMA3 encSt) encSt := by
    let T := SAMA3Instance × (List ℕ × List ℕ)
    let E := encPair encSAMA3 encSt
    have hI : ComputableInPolyTime (fun q : T => q.1) E encSAMA3 := fst _ _
    have hch : ComputableInPolyTime (fun q : T => q.2.1) E (encList encUnary) :=
      (fst _ _).comp (snd _ _)
    have hunc : ComputableInPolyTime (fun q : T => q.2.2) E (encList encUnary) :=
      (snd _ _).comp (snd _ _)
    have hh : ComputableInPolyTime (fun q : T => bestHub q.1 q.2.2) E encUnary :=
      hbest.comp (hI.prod hunc)
    have hh_b : ComputableInPolyTime (fun q : T => bestHub q.1 q.2.2) E encNat :=
      ComputableInPolyTime.unary_to_binary.comp hh
    have hlen_b : ComputableInPolyTime (fun q : T => q.1.hubCosts.length) E encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((length_list encNat).comp (encSAMA3_hubCosts_polyTime hI))
    have hch' : ComputableInPolyTime (fun q : T => q.2.1 ++ [bestHub q.1 q.2.2])
        E (encList encUnary) :=
      hch.listAppend' (hh.cons' (const []))
    have hunc' : ComputableInPolyTime
        (fun q : T => q.2.2.filter fun b => !q.1.bhAdjBool b (bestHub q.1 q.2.2))
        E (encList encUnary) := by
      refine filterWithInput hunc ?_
      have hI' : ComputableInPolyTime (fun x : T × ℕ => x.1.1) (encPair E encUnary) encSAMA3 :=
        hI.comp (fst _ _)
      have hbh := encSAMA3_bhEdges_polyTime hI'
      have hb_b : ComputableInPolyTime (fun x : T × ℕ => x.2) (encPair E encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (snd _ _)
      have hh_b' : ComputableInPolyTime (fun x : T × ℕ => bestHub x.1.1 x.1.2.2)
          (encPair E encUnary) encNat := hh_b.comp (fst _ _)
      exact ComputableInPolyTime.bool_not.comp (decide_mem hbh (hb_b.prod hh_b'))
    have hite : ComputableInPolyTime
        (fun q : T => if decide (bestHub q.1 q.2.2 < q.1.hubCosts.length) = true then
          (q.2.1 ++ [bestHub q.1 q.2.2],
            q.2.2.filter fun b => !q.1.bhAdjBool b (bestHub q.1 q.2.2))
          else q.2) E encSt :=
      (binary_lt' hh_b hlen_b).ite (hch'.prod hunc') (snd _ _)
    exact hite.of_enc_eq fun q => by simp [greedyStep]
  have hiter : ComputableInPolyTime
      (fun I : SAMA3Instance => (greedyStep I)^[I.numBranches] ([], List.range I.numBranches))
      encSAMA3 encSt := by
    refine iterateWith id' (encSAMA3_numBranches_polyTime id')
      ((const ([] : List ℕ)).prod
        (ComputableInPolyTime.range.comp (encSAMA3_numBranches_polyTime id')))
      hgstep (bound := fun I => 13 * ((encSAMA3 I).length + 1) ^ 2)
      (PolyBounded.of_forall_le 13 2 fun _ => le_rfl) ?_
    intro I i hi
    obtain ⟨h1, h2, h3, h4⟩ := greedyStep_iterate_inv I i
    have hnb : I.numBranches ≤ (encSAMA3 I).length := by
      simpa [encUnary_apply] using encSAMA3_numBranches_length_le I
    have hhc : I.hubCosts.length ≤ (encSAMA3 I).length :=
      (length_le_length_encList encNat I.hubCosts).trans (encSAMA3_hubCosts_length_le I)
    set N := (encSAMA3 I).length
    have ha : (encList encUnary ((greedyStep I)^[i] ([], List.range I.numBranches)).1).length ≤
        N * (2 * N + 2) :=
      (length_encList_unary_le_sama3 (M := N) fun h hh => (h2 h hh).le.trans hhc).trans
        (Nat.mul_le_mul_right _ (h1.trans (hi.trans hnb)))
    have hb : (encList encUnary ((greedyStep I)^[i] ([], List.range I.numBranches)).2).length ≤
        N * (2 * N + 2) :=
      (length_encList_unary_le_sama3 (M := N) fun b hb' => (h4 b hb').le.trans hnb).trans
        (Nat.mul_le_mul_right _ (h3.trans hnb))
    simp only [encSt, length_encPair]
    have hbound : 2 * (N * (2 * N + 2)) + 1 + N * (2 * N + 2) ≤ 13 * (N + 1) ^ 2 := by
      nlinarith
    omega
  have hfst : ComputableInPolyTime greedySAMA3 encSAMA3 (encList encUnary) :=
    (fst _ _).comp hiter
  exact ((ComputableInPolyTime.map (encA := encUnary) (encB := encNat)
    ComputableInPolyTime.unary_to_binary).comp hfst).of_enc_eq fun I => by simp

/-- On every feasible SA/MA 3 instance, `greedySAMA3` produces a feasible hub cover. -/
theorem greedySAMA3_isFeasibleList {I : SAMA3Instance} (hF : I.Feasible) :
    I.isFeasibleList (greedySAMA3 I) = true := by
  rw [greedySAMA3_eq_greedy, SAMA3Instance.isFeasibleList_eq_true_iff]
  refine ⟨fun h hh => ?_, fun b => ?_⟩
  · obtain ⟨j, _, rfl⟩ := List.mem_map.1 hh
    exact j.isLt
  · have hcov := greedy_covers (S := hubSetFinset I) (w := fun j => (I.hubCosts.getD j.1 0 : ℝ))
      (J := List.finRange I.hubCosts.length) (U := (List.range I.numBranches).toFinset)
      (fun a ha => by
        have ha' : a < I.numBranches := List.mem_range.1 (List.mem_toFinset.1 ha)
        obtain ⟨C, hC⟩ := hF
        obtain ⟨j, -, hbh⟩ := hC ⟨a, ha'⟩
        exact ⟨j, List.mem_finRange j, (mem_hubSetFinset I j a).2 ⟨ha', decide_eq_true hbh⟩⟩)
      b.1 (List.mem_toFinset.2 (List.mem_range.2 b.isLt))
    obtain ⟨j, hj, hbj⟩ := hcov
    exact ⟨j.1, List.mem_map.2 ⟨j, hj, rfl⟩,
      of_decide_eq_true ((mem_hubSetFinset I j b.1).1 hbj).2⟩

/-- **Lemma 5 (`\label{lem1}`, harmonic upper bound, Chvátal 1979)**: `greedySAMA3` is a
polynomial-time `H_{|B|}`-approximation algorithm for weighted SA/MA 3. -/
theorem lemma5_sama3_greedy_harmonic_approx :
    minSAMA3.IsApprox (fun I => (harmonic I.numBranches : ℝ)) greedySAMA3 := by
  intro I hF
  refine ⟨greedySAMA3_isFeasibleList hF, ?_⟩
  obtain ⟨C, hC, hcost⟩ := SAMA3Instance.exists_optCost hF
  have hcard : (List.range I.numBranches).toFinset.card = I.numBranches := by
    rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]
  have hchv := sum_greedy_le_harmonic_card_mul (S := hubSetFinset I)
    (w := fun j => (I.hubCosts.getD j.1 0 : ℝ)) (J := List.finRange I.hubCosts.length)
    (U := (List.range I.numBranches).toFinset) (C := C)
    (fun _ _ => Nat.cast_nonneg _) (fun j _ => List.mem_finRange j)
    (fun a ha => by
      have ha' : a < I.numBranches := List.mem_range.1 (List.mem_toFinset.1 ha)
      obtain ⟨j, hjC, hbh⟩ := hC ⟨a, ha'⟩
      exact ⟨j, hjC, (mem_hubSetFinset I j a).2 ⟨ha', decide_eq_true hbh⟩⟩)
  rw [hcard] at hchv
  have hlhs : (hubListCost I.hubCosts (greedySAMA3 I) : ℝ) =
      ((greedy (hubSetFinset I) (fun j => (I.hubCosts.getD j.1 0 : ℝ))
        (List.finRange I.hubCosts.length) (List.range I.numBranches).toFinset).map
          fun j => (I.hubCosts.getD j.1 0 : ℝ)).sum := by
    rw [greedySAMA3_eq_greedy, hubListCost_map_fin_val, Nat.cast_list_sum, List.map_map]
    rfl
  have hrhs : (∑ j ∈ C, (I.hubCosts.getD j.1 0 : ℝ)) = (I.optCost : ℝ) := by
    rw [← hcost, hubSetCost_congr_sum (f := fun j => I.hubCosts.getD j.1 0)
      (fun j _ => (List.getD_eq_getElem _ _ j.isLt).symm), Nat.cast_sum]
  rw [minSAMA3_cost, minSAMA3_opt, hlhs, ← hrhs]
  exact hchv

/-- **Lemma 5 (`\label{lem1}`, logarithmic upper bound, `main.tex:911, 919`)**: `greedySAMA3` is a
polynomial-time `(1 + log |B|)`-approximation algorithm for weighted SA/MA 3. -/
theorem lemma5_sama3_greedy_log_approx :
    minSAMA3.IsApprox (fun I => 1 + Real.log I.numBranches) greedySAMA3 := by
  intro I hF
  obtain ⟨hfeas, hharm⟩ := lemma5_sama3_greedy_harmonic_approx I hF
  refine ⟨hfeas, hharm.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (harmonic_le_one_add_log I.numBranches) (Nat.cast_nonneg _)

/-- **Lemma 5 (`\label{lem1}`, unweighted logarithmic upper bound)**: `greedySAMA3` is a
polynomial-time `(1 + log |B|)`-approximation algorithm for unweighted SA/MA 3 (`c_H = 1`). -/
theorem lemma5_unweighted_sama3_greedy_log_approx :
    minUnweightedSAMA3.IsApprox (fun I => 1 + Real.log I.numBranches) greedySAMA3 :=
  fun I hI => lemma5_sama3_greedy_log_approx I hI.2

/-! ### Part 4: Hardness, Gap Problems & Lund–Yannakakis Logarithmic Gap Transfer -/

/-- Weighted SA/MA 3 gap promise problem with instance-dependent threshold ratio `r`. -/
@[expose] noncomputable def GapSAMA3Fn (r : SAMA3Instance → ℝ) :
    PromiseProblem (SAMA3Instance × ℕ) :=
  (PromiseProblem.gapMin (fun p => (p.1.optCost : ℝ)) (fun p => (p.2 : ℝ))
    (fun p => r p.1 * p.2)).restrict {p | p.1.Feasible}

/-- Weighted SA/MA 3 gap promise problem at constant ratio `r`. -/
@[expose] noncomputable def GapSAMA3 (r : ℝ) : PromiseProblem (SAMA3Instance × ℕ) :=
  GapSAMA3Fn (fun _ => r)

/-- Unweighted SA/MA 3 (`c_H = 1`) gap promise problem with instance-dependent threshold `r`. -/
@[expose] noncomputable def GapUnweightedSAMA3Fn (r : SAMA3Instance → ℝ) :
    PromiseProblem (SAMA3Instance × ℕ) :=
  (PromiseProblem.gapMin (fun p => (p.1.optCost : ℝ)) (fun p => (p.2 : ℝ))
    (fun p => r p.1 * p.2)).restrict {p | IsUnweighted p.1.hubCosts ∧ p.1.Feasible}

/-- Unweighted SA/MA 3 (`c_H = 1`) gap promise problem at constant ratio `r`. -/
@[expose] noncomputable def GapUnweightedSAMA3 (r : ℝ) : PromiseProblem (SAMA3Instance × ℕ) :=
  GapUnweightedSAMA3Fn (fun _ => r)

/-- Framing encoding for `(SAMA3Instance, k)` gap problem inputs. -/
abbrev encSAMA3Gap : SAMA3Instance × ℕ ↪ List Bool := encPair encSAMA3 encNat

theorem mem_yes_GapSAMA3Fn {r : SAMA3Instance → ℝ} {I : SAMA3Instance} {k : ℕ} :
    (I, k) ∈ (GapSAMA3Fn r).yes ↔ I.Feasible ∧ I.optCost ≤ k := by
  simp [GapSAMA3Fn, Nat.cast_le, and_comm]

theorem mem_no_GapSAMA3Fn {r : SAMA3Instance → ℝ} {I : SAMA3Instance} {k : ℕ} :
    (I, k) ∈ (GapSAMA3Fn r).no ↔
      I.Feasible ∧ r I * k ≤ I.optCost ∧ (k : ℝ) < r I * k := by
  simp [GapSAMA3Fn, and_comm, and_left_comm]

theorem mem_yes_GapUnweightedSAMA3Fn {r : SAMA3Instance → ℝ} {I : SAMA3Instance} {k : ℕ} :
    (I, k) ∈ (GapUnweightedSAMA3Fn r).yes ↔
      IsUnweighted I.hubCosts ∧ I.Feasible ∧ I.optCost ≤ k := by
  simp [GapUnweightedSAMA3Fn, Nat.cast_le, and_comm, and_assoc]

theorem mem_no_GapUnweightedSAMA3Fn {r : SAMA3Instance → ℝ} {I : SAMA3Instance} {k : ℕ} :
    (I, k) ∈ (GapUnweightedSAMA3Fn r).no ↔
      IsUnweighted I.hubCosts ∧ I.Feasible ∧ r I * k ≤ I.optCost ∧ (k : ℝ) < r I * k := by
  simp [GapUnweightedSAMA3Fn, and_comm, and_left_comm, and_assoc]

/-- Polynomial-time gap reduction from `GapSetCover r` to `GapUnweightedSAMA3 r`. -/
theorem polyTimeReducible_GapSetCover_GapUnweightedSAMA3 (r : ℝ) :
    PromiseProblem.PolyTimeReducible encSetCover encSAMA3Gap
      (GapSetCover r) (GapUnweightedSAMA3 r) := by
  refine ⟨fun p => (setCoverToUnweightedSAMA3 p.1, p.2),
    (computableInPolyTime_setCoverToUnweightedSAMA3.comp (fst _ _)).prod (snd _ _),
    fun ⟨S, k⟩ hp => ?_, fun ⟨S, k⟩ hp => ?_⟩
  · rw [GapSetCover, mem_yes_GapSetCoverFn] at hp
    rw [GapUnweightedSAMA3, mem_yes_GapUnweightedSAMA3Fn, setCoverToUnweightedSAMA3_feasible_iff,
      setCoverToUnweightedSAMA3_optCost_eq]
    exact ⟨setCoverToUnweightedSAMA3_isUnweighted S, hp⟩
  · rw [GapSetCover, mem_no_GapSetCoverFn] at hp
    rw [GapUnweightedSAMA3, mem_no_GapUnweightedSAMA3Fn, setCoverToUnweightedSAMA3_feasible_iff,
      setCoverToUnweightedSAMA3_optCost_eq]
    exact ⟨setCoverToUnweightedSAMA3_isUnweighted S, hp⟩

/-- Polynomial-time gap reduction from `GapWeightedSetCover r` to `GapSAMA3 r`. -/
theorem polyTimeReducible_GapWeightedSetCover_GapSAMA3 (r : ℝ) :
    PromiseProblem.PolyTimeReducible encWeightedSetCover encSAMA3Gap
      (GapWeightedSetCover r) (GapSAMA3 r) := by
  refine ⟨fun p => (weightedSetCoverToSAMA3 p.1, p.2),
    (computableInPolyTime_weightedSetCoverToSAMA3.comp (fst _ _)).prod (snd _ _),
    fun ⟨W, k⟩ hp => ?_, fun ⟨W, k⟩ hp => ?_⟩
  · rw [GapWeightedSetCover, mem_yes_GapWeightedSetCoverFn] at hp
    rwa [GapSAMA3, mem_yes_GapSAMA3Fn, weightedSetCoverToSAMA3_feasible_iff,
      weightedSetCoverToSAMA3_optCost_eq]
  · rw [GapWeightedSetCover, mem_no_GapWeightedSetCoverFn] at hp
    rwa [GapSAMA3, mem_no_GapSAMA3Fn, weightedSetCoverToSAMA3_feasible_iff,
      weightedSetCoverToSAMA3_optCost_eq]

/-- **Unconditional `NP`-hardness of `GapUnweightedSAMA3 c`** for every constant `c > 1`. -/
theorem GapUnweightedSAMA3_npHard {c : ℝ} (hc : 1 < c) :
    PromiseProblem.NPHard encSAMA3Gap (GapUnweightedSAMA3 c) :=
  (GapSetCover_npHard hc).trans (polyTimeReducible_GapSetCover_GapUnweightedSAMA3 c)

/-- **Unconditional `NP`-hardness of `GapSAMA3 c`** for every constant `c > 1`. -/
theorem GapSAMA3_npHard {c : ℝ} (hc : 1 < c) :
    PromiseProblem.NPHard encSAMA3Gap (GapSAMA3 c) :=
  (GapWeightedSetCover_npHard hc).trans (polyTimeReducible_GapWeightedSetCover_GapSAMA3 c)

/-- **Lemma 5 (`\label{lem1}`, unweighted constant-factor inapproximability)**: no polynomial-time
constant-factor approximation algorithm exists for unweighted SA/MA 3 (`c_H = 1`) unless `P = NP`.
-/
theorem lemma5_unweighted_sama3_no_const_approx {A : SAMA3Instance → List ℕ} {c : ℝ} (hc0 : 0 ≤ c)
    (hA : ComputableInPolyTime A encSAMA3 (encList encNat))
    (happrox : minUnweightedSAMA3.IsApprox (fun _ => c) A) {α : Type} (enc : α ↪ List Bool) :
    Cslib.Complexity.P enc = Cslib.Complexity.NP enc := by
  obtain ⟨A', hA', happrox'⟩ := lemma5_setCover_le_unweighted_sama3.comp_isApprox hA happrox
  exact P_eq_NP_of_setCover_approx_const hc0 hA' happrox' enc

/-- **Lemma 5 (`\label{lem1}`, weighted constant-factor inapproximability)**: no polynomial-time
constant-factor approximation algorithm exists for weighted SA/MA 3 unless `P = NP`. -/
theorem lemma5_sama3_no_const_approx {A : SAMA3Instance → List ℕ} {c : ℝ} (hc0 : 0 ≤ c)
    (hA : ComputableInPolyTime A encSAMA3 (encList encNat))
    (happrox : minSAMA3.IsApprox (fun _ => c) A) {α : Type} (enc : α ↪ List Bool) :
    Cslib.Complexity.P enc = Cslib.Complexity.NP enc := by
  obtain ⟨A', hA', happrox'⟩ := lemma5_weightedSetCover_le_sama3.comp_isApprox hA happrox
  exact P_eq_NP_of_weightedSetCover_approx_const hc0 hA' happrox' enc

/-- **Corollary (Section 1, `main.tex:175`)**: no polynomial-time constant-factor approximation
algorithm exists for MA 2 unless `P = NP`. -/
theorem corollary_ma2_no_const_approx {A : HCP2Instance → List ℕ} {c : ℝ} (hc0 : 0 ≤ c)
    (hA : ComputableInPolyTime A encHCP2 (encList encNat))
    (happrox : minMA2.IsApprox (fun _ => c) A) {α : Type} (enc : α ↪ List Bool) :
    Cslib.Complexity.P enc = Cslib.Complexity.NP enc := by
  obtain ⟨A', hA', happrox'⟩ := lemma4_sama3_le_ma2.comp_isApprox hA happrox
  exact lemma5_sama3_no_const_approx hc0 hA' happrox' enc

/-- **Corollary (Section 1, `main.tex:175`)**: no polynomial-time constant-factor approximation
algorithm exists for MA 1 unless `P = NP`. -/
theorem corollary_ma1_no_const_approx {A : HCP1Instance → List ℕ} {c : ℝ} (hc0 : 0 ≤ c)
    (hA : ComputableInPolyTime A encHCP1 (encList encNat))
    (happrox : minMA1.IsApprox (fun _ => c) A) {α : Type} (enc : α ↪ List Bool) :
    Cslib.Complexity.P enc = Cslib.Complexity.NP enc := by
  obtain ⟨A', hA', happrox'⟩ := hierarchy_sama3_le_ma1.comp_isApprox hA happrox
  exact lemma5_sama3_no_const_approx hc0 hA' happrox' enc

/-- **Exact `|B|`-parameterized approximation transfer (Lemma 5, unweighted)**: any polynomial-time
`ρ(|B|)`-approximation for unweighted SA/MA 3 yields a polynomial-time `ρ(|E|)`-approximation for
unweighted Set Cover (and vice versa). -/
theorem lemma5_unweighted_sama3_ratio_transfer {ρ : ℕ → ℝ} {A : SAMA3Instance → List ℕ}
    (hA : ComputableInPolyTime A encSAMA3 (encList encNat))
    (happrox : minUnweightedSAMA3.IsApprox (fun I => ρ I.numBranches) A) :
    ∃ A' : SetSystem → List ℕ, ComputableInPolyTime A' encSetSystem (encList encNat) ∧
      minSetCover.IsApprox (fun S => ρ S.ground.length) A' := by
  refine ⟨fun S => A (setCoverToUnweightedSAMA3 S),
    hA.comp computableInPolyTime_setCoverToUnweightedSAMA3, fun S hS => ?_⟩
  have hvalid : minUnweightedSAMA3.IsValid (setCoverToUnweightedSAMA3 S) :=
    ⟨setCoverToUnweightedSAMA3_isUnweighted S, (setCoverToUnweightedSAMA3_feasible_iff S).2 hS⟩
  obtain ⟨hfeas, hcost⟩ := happrox (setCoverToUnweightedSAMA3 S) hvalid
  have hcov : S.isCoverList (A (setCoverToUnweightedSAMA3 S)) = true := by
    have h := (weightedSetCoverToSAMA3_isFeasibleList_iff S.toWeighted _).1 hfeas
    simpa [toSetSystem_toWeighted] using h
  refine ⟨hcov, ?_⟩
  have hlt : ∀ i ∈ A (setCoverToUnweightedSAMA3 S), i < S.sets.length :=
    (S.isCoverList_eq_true_iff _).1 hcov |>.1
  have hlist : hubListCost (setCoverToUnweightedSAMA3 S).hubCosts
      (A (setCoverToUnweightedSAMA3 S)) = (A (setCoverToUnweightedSAMA3 S)).length := by
    rw [setCoverToUnweightedSAMA3,
      weightedSetCoverToSAMA3_listCost_eq S.toWeighted (fun i hi => by
        simpa [SetSystem.toWeighted] using hlt i hi)]
    calc ((A (setCoverToUnweightedSAMA3 S)).map fun i =>
            (S.toWeighted.sets.getD i ⟨[], 0⟩).weight).sum
        = ((A (setCoverToUnweightedSAMA3 S)).map fun _ => 1).sum :=
            congrArg List.sum <| List.map_congr_left fun i hi => by
              rw [List.getD_eq_getElem _ _ (by simp [SetSystem.toWeighted, hlt i hi])]
              simp [SetSystem.toWeighted]
      _ = (A (setCoverToUnweightedSAMA3 S)).length := by simp
  simp only [minSetCover, minUnweightedSAMA3_cost, minUnweightedSAMA3_opt] at hcost ⊢
  rwa [hlist, setCoverToUnweightedSAMA3_numBranches, setCoverToUnweightedSAMA3_optCost_eq] at hcost

/-- **Exact `|B|`-parameterized approximation transfer (MA 1 → Weighted Set Cover)**: since
`numBranches` is preserved identically across `weightedSetCoverToSAMA3`, `sama3ToHCP2`, and
`hcp2ToHCP1`, any polynomial-time `ρ(|B|)`-approximation for MA 1 yields a polynomial-time
`ρ(|E|)`-approximation for Weighted Set Cover. -/
theorem corollary_ma1_ratio_transfer_weightedSetCover {ρ : ℕ → ℝ} {A : HCP1Instance → List ℕ}
    (hA : ComputableInPolyTime A encHCP1 (encList encNat))
    (happrox : minMA1.IsApprox (fun I => ρ I.numBranches) A) :
    ∃ A' : WeightedSetSystem → List ℕ,
      ComputableInPolyTime A' encWeightedSetSystem (encList encNat) ∧
      minWeightedSetCover.IsApprox (fun W => ρ W.ground.length) A' := by
  let toHCP1 (W : WeightedSetSystem) : HCP1Instance :=
    hcp2ToHCP1 (sama3ToHCP2 (weightedSetCoverToSAMA3 W))
  have hto : ComputableInPolyTime toHCP1 encWeightedSetSystem encHCP1 :=
    computableInPolyTime_hcp2ToHCP1.comp
      (computableInPolyTime_sama3ToHCP2.comp computableInPolyTime_weightedSetCoverToSAMA3)
  refine ⟨fun W => A (toHCP1 W), hA.comp hto, fun W hW => ?_⟩
  have hF3 : (weightedSetCoverToSAMA3 W).Feasible :=
    (weightedSetCoverToSAMA3_feasible_iff W).2 hW
  have hT2 : (sama3ToHCP2 (weightedSetCoverToSAMA3 W)).TasksInRange :=
    sama3ToHCP2_tasksInRange _
  have hF2 : (sama3ToHCP2 (weightedSetCoverToSAMA3 W)).MA2Feasible := by
    obtain ⟨C, hC⟩ := hF3
    exact ⟨C, (sama3ToHCP2_isMA2Cover_iff _ C).2 hC⟩
  have hF1 : (toHCP1 W).MA1Feasible := by
    obtain ⟨C, hC⟩ := hF2
    exact ⟨C, (hcp2ToHCP1_isMA1Cover_iff hT2 C).2 hC⟩
  obtain ⟨hfeas1, hcost1⟩ := happrox (toHCP1 W) ⟨hcp2ToHCP1_wellFormed hT2, hF1⟩
  have hfeas2 : (sama3ToHCP2 (weightedSetCoverToSAMA3 W)).isFeasibleMA2List (A (toHCP1 W)) = true :=
    (hcp2ToHCP1_isFeasibleMA1List_eq hT2 _).symm.trans hfeas1
  have hfeas3 : (weightedSetCoverToSAMA3 W).isFeasibleList (A (toHCP1 W)) = true :=
    isFeasibleSAMA3_of_ma2_sama3ToHCP2 hfeas2
  have hcov : W.toSetSystem.isCoverList (A (toHCP1 W)) = true :=
    (weightedSetCoverToSAMA3_isFeasibleList_iff W _).1 hfeas3
  have hlt : ∀ i ∈ A (toHCP1 W), i < W.sets.length := by
    intro i hi
    simpa [weightedSetCoverToSAMA3] using
      ((weightedSetCoverToSAMA3 W).isFeasibleList_eq_true_iff _).1 hfeas3 |>.1 i hi
  refine ⟨hcov, ?_⟩
  have hnb : (toHCP1 W).numBranches = W.ground.length := rfl
  have hopt : (toHCP1 W).optMA1 = W.optCoverWeight := by
    rw [hcp2ToHCP1_optMA1_eq hT2, sama3ToHCP2_optMA2_eq, weightedSetCoverToSAMA3_optCost_eq]
  have hlist : hubListCost (toHCP1 W).hubCosts (A (toHCP1 W)) =
      ((A (toHCP1 W)).map fun i => (W.sets.getD i ⟨[], 0⟩).weight).sum := by
    change hubListCost (weightedSetCoverToSAMA3 W).hubCosts (A (toHCP1 W)) = _
    exact weightedSetCoverToSAMA3_listCost_eq W hlt
  simp only [minWeightedSetCover, minMA1_cost, minMA1_opt] at hcost1 ⊢
  rwa [hnb, hopt, hlist] at hcost1

/-- **Lemma 5 (`\label{lem1}`, Lund–Yannakakis per-instance `c * log |B|` gap, unweighted)**:
transfers `Cslib.Complexity.exists_setCover_log_gap` directly to unweighted SA/MA 3 (`c_H = 1`)
with exact branch count `|B| = |E|`. -/
theorem lemma5_unweighted_sama3_log_gap {β γ : Type} [Fintype β] [Nonempty β]
    [Fintype γ] [DecidableEq γ] [Nonempty γ]
    {c : ℝ} (hc0 : 0 < c) (hc : c < 1 / (4 * Real.log 2))
    (g : Cslib.PCP.Encoded.Graph (β → γ)) (hm : 0 < g.edges.length)
    {t : ℕ} (ht : logGapThreshold c 3 g.edges.length (Fintype.card γ) ≤ t) :
    4 ≤ t ∧ ∃ G : PartitionGadget γ, G.Separates t ∧
      G.size = 2 ^ t * (t * Nat.clog 2 (2 * Fintype.card γ + 1) + 1) ∧
      let bs : List β := Finset.univ.toList
      let gs : List γ := Finset.univ.toList
      let I := setCoverToUnweightedSAMA3
        (SetCoverReduction.setSystemOf bs gs (Classical.arbitrary γ) G g)
      let k := 2 * g.edges.length
      IsUnweighted I.hubCosts ∧ I.Feasible ∧
      (1 ≤ 1 - (g.toGraph projectionEval).unsatVal →
        (I, k) ∈ (GapUnweightedSAMA3Fn fun X => c * Real.log X.numBranches).yes) ∧
      (1 - (g.toGraph projectionEval).unsatVal ≤ 1 / (t : ℝ) ^ 2 →
        (I, k) ∈ (GapUnweightedSAMA3Fn fun X => c * Real.log X.numBranches).no) := by
  obtain ⟨ht4, G, hsep, hGsize, hcov, hyes, hno⟩ :=
    exists_setCover_log_gap hc0 hc g hm ht
  refine ⟨ht4, G, hsep, hGsize, setCoverToUnweightedSAMA3_isUnweighted _,
    (setCoverToUnweightedSAMA3_feasible_iff _).2 hcov, fun h1 => ?_, fun h2 => ?_⟩
  · have h := hyes h1
    rw [mem_yes_GapSetCoverFn] at h
    rw [mem_yes_GapUnweightedSAMA3Fn, setCoverToUnweightedSAMA3_feasible_iff,
      setCoverToUnweightedSAMA3_optCost_eq]
    exact ⟨setCoverToUnweightedSAMA3_isUnweighted _, h⟩
  · have h := hno h2
    rw [mem_no_GapSetCoverFn] at h
    rw [mem_no_GapUnweightedSAMA3Fn, setCoverToUnweightedSAMA3_feasible_iff,
      setCoverToUnweightedSAMA3_optCost_eq, setCoverToUnweightedSAMA3_numBranches]
    exact ⟨setCoverToUnweightedSAMA3_isUnweighted _, h⟩

/-- **Lemma 5 (`\label{lem1}`, Lund–Yannakakis per-instance `c * log |B|` gap, weighted)**:
transfers `Cslib.Complexity.exists_weightedSetCover_log_gap` directly to weighted SA/MA 3 with
exact branch count `|B| = |E|`. -/
theorem lemma5_sama3_log_gap {β γ : Type} [Fintype β] [Nonempty β]
    [Fintype γ] [DecidableEq γ] [Nonempty γ]
    {c : ℝ} (hc0 : 0 < c) (hc : c < 1 / (4 * Real.log 2))
    (g : Cslib.PCP.Encoded.Graph (β → γ)) (hm : 0 < g.edges.length)
    {t : ℕ} (ht : logGapThreshold c 1 g.edges.length (Fintype.card γ) ≤ t) :
    4 ≤ t ∧ ∃ G : PartitionGadget γ, G.Separates t ∧
      G.size = 2 ^ t * (t * Nat.clog 2 (2 * Fintype.card γ + 1) + 1) ∧
      let bs : List β := Finset.univ.toList
      let gs : List γ := Finset.univ.toList
      let I := weightedSetCoverToSAMA3
        (SetCoverReduction.weightedSetSystemOf bs gs (Classical.arbitrary γ) G g)
      let k := 2 * g.edges.length
      I.Feasible ∧
      (1 ≤ 1 - (g.toGraph projectionEval).unsatVal →
        (I, k) ∈ (GapSAMA3Fn fun X => c * Real.log X.numBranches).yes) ∧
      (1 - (g.toGraph projectionEval).unsatVal ≤ 1 / (t : ℝ) ^ 2 →
        (I, k) ∈ (GapSAMA3Fn fun X => c * Real.log X.numBranches).no) := by
  obtain ⟨ht4, G, hsep, hGsize, hcov, hyes, hno⟩ :=
    exists_weightedSetCover_log_gap hc0 hc g hm ht
  refine ⟨ht4, G, hsep, hGsize, (weightedSetCoverToSAMA3_feasible_iff _).2 hcov,
    fun h1 => ?_, fun h2 => ?_⟩
  · have h := hyes h1
    rw [mem_yes_GapWeightedSetCoverFn] at h
    rwa [mem_yes_GapSAMA3Fn, weightedSetCoverToSAMA3_feasible_iff,
      weightedSetCoverToSAMA3_optCost_eq]
  · have h := hno h2
    rw [mem_no_GapWeightedSetCoverFn] at h
    rwa [mem_no_GapSAMA3Fn, weightedSetCoverToSAMA3_feasible_iff,
      weightedSetCoverToSAMA3_optCost_eq, weightedSetCoverToSAMA3_numBranches]

end Papers.arxiv_2503_02566
