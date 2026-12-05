module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meixuan Wang, Yinyu Ye, Zijie Zhou, "LLM
   Serving Optimization with Variable Prefill and Decode Lengths", arXiv:2508.06133 (v5),
   https://arxiv.org/abs/2508.06133. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_06133.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Sort

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# `Sorted-F` Algorithm: Phase 1 Batch Construction and Ordering

Executable and formal specification of Phase 1 of Algorithm 1 (`Sorted-F`) from Wang, Ye, and Zhou
(`arXiv:2508.06133v5`): generic Phase 1 batch decomposition `Instance.IsPhase1Decomp`, iterative
selection of batches minimizing $(F(\mathcal{X}), -|\mathcal{X}|)$ for arbitrary candidate
families (instantiated to dynamic feasibility and static peak-sum feasibility), within-batch
sorting by nondecreasing decode length $o_i$, and full partition, disjointness, optimality, and
$F$-monotonicity properties.

## Main declarations

- `Instance.instDecidableIsPeakSumFeasible`: decidability of static peak-sum batch feasibility.
- `batchSuffixUnion`, `Instance.IsPhase1Decomp`: suffix union and abstract Phase 1 decomposition
  predicate with core API (`nonempty`, `prop`, `feasible`, `existsUnique_batch`, `fMetric_mono`,
  `mem_flatMap_sort`, `flatMap_sort_nodup`).
- `batchBetter`, `bestBatchAux`, `Instance.chooseOptimalBatchFor`, `Instance.sortedFPhase1AuxFor`,
  `Instance.sortedFPhase1For`, `Instance.sortedFPhase1For_isPhase1Decomp`: generic Phase 1 batch
  selector and construction for any candidate family containing singletons.
- `Instance.chooseOptimalBatch`, `Instance.chooseOptimalBatch_isOptimal`, `Instance.sortedFPhase1`,
  `Instance.sortedFPhase1_isPhase1Decomp`, `Instance.sortedFPhase1_isOptimal`,
  `Instance.sortedFPhase1_nonempty`, `Instance.sortedFPhase1_feasible`,
  `Instance.sortedFPhase1_pairwise_disjoint`, `Instance.sortedFPhase1_union`,
  `Instance.existsUnique_batch_sortedFPhase1`, `Instance.sortedFPhase1_fMetric_mono`: dynamic
  Phase 1 batch partition and properties.
- `Instance.chooseOptimalStaticBatch`, `Instance.chooseOptimalStaticBatch_isOptimal`,
  `Instance.sortedFStaticPhase1`, `Instance.sortedFStaticPhase1_isPhase1Decomp`,
  `Instance.sortedFStaticPhase1_isOptimal`, `Instance.sortedFStaticPhase1_nonempty`,
  `Instance.sortedFStaticPhase1_peakSumFeasible`, `Instance.sortedFStaticPhase1_feasible`,
  `Instance.sortedFStaticPhase1_pairwise_disjoint`, `Instance.sortedFStaticPhase1_union`,
  `Instance.existsUnique_batch_sortedFStaticPhase1`, `Instance.sortedFStaticPhase1_fMetric_mono`:
  static peak-sum Phase 1 batch partition and properties.
- `outputLe`, `Instance.sortBatchByOutput`, `Instance.sortedFOrderFor`, `Instance.sortedFOrder`,
  `Instance.mem_sortedFOrder`, `Instance.sortedFOrder_nodup`, `Instance.sortedFStaticOrder`,
  `Instance.mem_sortedFStaticOrder`, `Instance.sortedFStaticOrder_nodup`: within-batch decode-length
  ordering and complete Phase 1 request orders $\mathcal{I}'$.

## Source correspondence

- `algorithm.tex` (`\label{sec:algorithm}`) and
  `appendalg.tex` (`\label{algorithm_1}`): Phase 1 of `Sorted-F`.
-/

public section

namespace Papers.arxiv_2508_06133

/-- Decidability of `Instance.IsPeakSumFeasible`. -/
instance Instance.instDecidableIsPeakSumFeasible (I : Instance) (X : Finset (Fin I.n)) :
    Decidable (I.IsPeakSumFeasible X) :=
  decidable_of_iff (∑ i ∈ X, ((I.req i).s + (I.req i).o) ≤ I.M) I.isPeakSumFeasible_iff.symm

/-! ### Abstract Phase 1 Decomposition -/

/-- Remaining requests from batch index `k` onward in a batch list `Bs`. -/
def batchSuffixUnion {n : ℕ} (Bs : List (Finset (Fin n))) (k : ℕ) : Finset (Fin n) :=
  (Bs.drop k).foldr (· ∪ ·) ∅

/-- Definitional unfolding of `batchSuffixUnion`. -/
lemma batchSuffixUnion_def {n : ℕ} (Bs : List (Finset (Fin n))) (k : ℕ) :
    batchSuffixUnion Bs k = (Bs.drop k).foldr (· ∪ ·) ∅ := by
  rfl

/-- Membership characterization for `batchSuffixUnion`. -/
lemma mem_batchSuffixUnion_iff {n : ℕ} (Bs : List (Finset (Fin n))) (k : ℕ) (i : Fin n) :
    i ∈ batchSuffixUnion Bs k ↔ ∃ X ∈ Bs.drop k, i ∈ X := by
  rw [batchSuffixUnion_def]
  induction Bs.drop k with
  | nil => simp
  | cons X rest ih => simp [ih]

/-- Predicate characterizing a Phase 1 batch decomposition `Bs` over a candidate family `P`:
batches are pairwise disjoint, cover `Finset.univ`, and each `Bs[k]` is `P`-optimal over
`batchSuffixUnion Bs k`. -/
def Instance.IsPhase1Decomp (I : Instance) (P : Finset (Fin I.n) → Prop)
    (Bs : List (Finset (Fin I.n))) : Prop :=
  Bs.Pairwise Disjoint ∧ batchSuffixUnion Bs 0 = Finset.univ ∧
    ∀ k (hk : k < Bs.length), I.IsOptimalBatchFor P (batchSuffixUnion Bs k) (Bs[k]'hk)

/-- Definitional unfolding of `Instance.IsPhase1Decomp`. -/
lemma Instance.isPhase1Decomp_def (I : Instance) (P : Finset (Fin I.n) → Prop)
    (Bs : List (Finset (Fin I.n))) :
    I.IsPhase1Decomp P Bs =
      (Bs.Pairwise Disjoint ∧ batchSuffixUnion Bs 0 = Finset.univ ∧
        ∀ k (hk : k < Bs.length), I.IsOptimalBatchFor P (batchSuffixUnion Bs k) (Bs[k]'hk)) := by
  rfl

/-- Every batch in a Phase 1 decomposition is nonempty. -/
theorem Instance.IsPhase1Decomp.nonempty {I : Instance} {P : Finset (Fin I.n) → Prop}
    {Bs : List (Finset (Fin I.n))} (hBs : I.IsPhase1Decomp P Bs)
    {X : Finset (Fin I.n)} (hX : X ∈ Bs) : X.Nonempty := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hX
  have hopt := hBs.2.2 k hk
  rw [Instance.isOptimalBatchFor_def] at hopt
  exact hopt.1

/-- Every batch in a `P`-Phase 1 decomposition satisfies `P`. -/
theorem Instance.IsPhase1Decomp.prop {I : Instance} {P : Finset (Fin I.n) → Prop}
    {Bs : List (Finset (Fin I.n))} (hBs : I.IsPhase1Decomp P Bs)
    {X : Finset (Fin I.n)} (hX : X ∈ Bs) : P X := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hX
  have hopt := hBs.2.2 k hk
  rw [Instance.isOptimalBatchFor_def] at hopt
  exact hopt.2.2.1

/-- If `P` implies dynamic feasibility, then every batch in a `P`-Phase 1 decomposition is
dynamically feasible. -/
theorem Instance.IsPhase1Decomp.feasible {I : Instance} {P : Finset (Fin I.n) → Prop}
    {Bs : List (Finset (Fin I.n))} (hBs : I.IsPhase1Decomp P Bs)
    (hfeas : ∀ X, P X → I.IsBatchFeasible X) {X : Finset (Fin I.n)} (hX : X ∈ Bs) :
    I.IsBatchFeasible X :=
  hfeas X (hBs.prop hX)

/-- Every request belongs to a unique batch in a Phase 1 decomposition. -/
theorem Instance.IsPhase1Decomp.existsUnique_batch {I : Instance} {P : Finset (Fin I.n) → Prop}
    {Bs : List (Finset (Fin I.n))} (hBs : I.IsPhase1Decomp P Bs) (i : Fin I.n) :
    ∃! k : Fin Bs.length, i ∈ Bs[k.1]'k.2 := by
  have hmem : i ∈ batchSuffixUnion Bs 0 := by
    rw [hBs.2.1]
    exact Finset.mem_univ i
  obtain ⟨X, hX, hiX⟩ := (mem_batchSuffixUnion_iff _ 0 i).mp hmem
  rw [List.drop_zero] at hX
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hX
  refine ⟨⟨k, hk⟩, hiX, fun j hj ↦ ?_⟩
  ext
  by_contra hne
  have hpw := List.pairwise_iff_getElem.mp hBs.1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Finset.disjoint_left.mp (hpw j.1 k j.2 hk hlt) hj hiX
  · exact Finset.disjoint_left.mp (hpw k j.1 hk j.2 hgt) hiX hj

/-- The quality metric $F(\mathcal{X}_k)$ is nondecreasing across batches of a Phase 1
decomposition. -/
theorem Instance.IsPhase1Decomp.fMetric_mono {I : Instance} {P : Finset (Fin I.n) → Prop}
    {Bs : List (Finset (Fin I.n))} (hBs : I.IsPhase1Decomp P Bs)
    {k₁ k₂ : ℕ} (h₁₂ : k₁ ≤ k₂) (hk₂ : k₂ < Bs.length) :
    I.fMetric (Bs[k₁]'(lt_of_le_of_lt h₁₂ hk₂)) ≤ I.fMetric (Bs[k₂]'hk₂) := by
  have hk₁ : k₁ < Bs.length := lt_of_le_of_lt h₁₂ hk₂
  have hopt₁ := hBs.2.2 k₁ hk₁
  have hopt₂ := hBs.2.2 k₂ hk₂
  rw [Instance.isOptimalBatchFor_def] at hopt₂
  have hsub : Bs[k₂]'hk₂ ⊆ batchSuffixUnion Bs k₁ := by
    intro x hx
    rw [mem_batchSuffixUnion_iff]
    refine ⟨Bs[k₂]'hk₂, ?_, hx⟩
    have hidx : k₂ - k₁ < (Bs.drop k₁).length := by simp; omega
    have hget : (Bs.drop k₁)[k₂ - k₁]'hidx = Bs[k₂]'hk₂ := by
      simp [Nat.add_sub_cancel' h₁₂]
    rw [← hget]
    exact List.getElem_mem hidx
  exact hopt₁.fMetric_le hsub hopt₂.1 hopt₂.2.2.1

/-! ### Generic Phase 1 Batch Selection (`Sorted-F`) -/

/-- Strict integer comparator implementing lexicographic `(F(X), -|X|)` preference. -/
def batchBetter (I : Instance) (X Y : Finset (Fin I.n)) : Bool :=
  decide (I.sumOutput X * Y.card ^ 2 < I.sumOutput Y * X.card ^ 2 ∨
    (I.sumOutput X * Y.card ^ 2 = I.sumOutput Y * X.card ^ 2 ∧ Y.card < X.card))

/-- Definitional unfolding of `batchBetter`. -/
lemma batchBetter_def (I : Instance) (X Y : Finset (Fin I.n)) :
    batchBetter I X Y =
      decide (I.sumOutput X * Y.card ^ 2 < I.sumOutput Y * X.card ^ 2 ∨
        (I.sumOutput X * Y.card ^ 2 = I.sumOutput Y * X.card ^ 2 ∧ Y.card < X.card)) := by
  rfl

private lemma batchBetter_trans {I : Instance} {X Y Z : Finset (Fin I.n)}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hZ : Z.Nonempty)
    (hXY : batchBetter I X Y = true) (hYZ : batchBetter I Y Z = true) :
    batchBetter I X Z = true := by
  simp only [batchBetter_def, decide_eq_true_eq] at hXY hYZ ⊢
  rw [← I.fMetric_lt_iff hX hY, ← I.fMetric_eq_iff hX hY] at hXY
  rw [← I.fMetric_lt_iff hY hZ, ← I.fMetric_eq_iff hY hZ] at hYZ
  rw [← I.fMetric_lt_iff hX hZ, ← I.fMetric_eq_iff hX hZ]
  rcases hXY with h1 | ⟨h1, c1⟩ <;> rcases hYZ with h2 | ⟨h2, c2⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (h2 ▸ h1)
  · exact Or.inl (h1.symm ▸ h2)
  · exact Or.inr ⟨h1.trans h2, c2.trans c1⟩

private lemma not_batchBetter_iff {I : Instance} {X Y : Finset (Fin I.n)}
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    batchBetter I Y X = false ↔
      I.fMetric X < I.fMetric Y ∨ (I.fMetric X = I.fMetric Y ∧ Y.card ≤ X.card) := by
  simp only [batchBetter_def, decide_eq_false_iff_not, not_or, not_and, not_lt]
  rw [← I.fMetric_le_iff hX hY, ← I.fMetric_eq_iff hY hX]
  constructor
  · rintro ⟨hle, hge⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, hge heq.symm⟩
  · intro h
    rcases h with hlt | ⟨heq, hcard⟩
    · exact ⟨hlt.le, fun h' ↦ absurd h'.symm (ne_of_lt hlt)⟩
    · exact ⟨heq.le, fun _ ↦ hcard⟩

/-- Linear scan returning the best candidate batch under `batchBetter`. -/
def bestBatchAux (I : Instance) :
    Finset (Fin I.n) → List (Finset (Fin I.n)) → Finset (Fin I.n)
  | cur, [] => cur
  | cur, Y :: rest =>
      if batchBetter I Y cur then bestBatchAux I Y rest else bestBatchAux I cur rest

private lemma bestBatchAux_mem {I : Instance} (cur : Finset (Fin I.n))
    (L : List (Finset (Fin I.n))) :
    bestBatchAux I cur L ∈ cur :: L := by
  induction L generalizing cur with
  | nil => simp [bestBatchAux]
  | cons Y rest ih =>
    simp only [bestBatchAux]
    split_ifs
    · exact List.mem_cons_of_mem _ (ih Y)
    · rcases List.mem_cons.mp (ih cur) with heq | hmem
      · rw [heq]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem)

private lemma bestBatchAux_le {I : Instance} (cur : Finset (Fin I.n))
    (L : List (Finset (Fin I.n)))
    (hne : ∀ Z ∈ cur :: L, Z.Nonempty) :
    ∀ Z ∈ cur :: L, batchBetter I Z (bestBatchAux I cur L) = false := by
  induction L generalizing cur with
  | nil =>
    intro Z hZ
    rw [List.mem_singleton.mp hZ]
    simp [bestBatchAux, batchBetter_def]
  | cons Y rest ih =>
    have hcur : cur.Nonempty := hne cur List.mem_cons_self
    have hY : Y.Nonempty := hne Y (List.mem_cons_of_mem _ List.mem_cons_self)
    have hne_Y : ∀ Z ∈ Y :: rest, Z.Nonempty := fun Z hZ ↦ hne Z (List.mem_cons_of_mem _ hZ)
    have hne_cur : ∀ Z ∈ cur :: rest, Z.Nonempty := fun Z hZ ↦ by
      rcases List.mem_cons.mp hZ with heq | h
      · exact heq ▸ hcur
      · exact hne Z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    simp only [bestBatchAux]
    split_ifs with hbetter
    · intro Z hZ
      rcases List.mem_cons.mp hZ with hZeq | hZ'
      · rw [hZeq]
        by_contra hcontra
        have hbt : batchBetter I cur (bestBatchAux I Y rest) = true := by
          cases hb : batchBetter I cur (bestBatchAux I Y rest) <;> simp_all
        have hres_ne : (bestBatchAux I Y rest).Nonempty := hne_Y _ (bestBatchAux_mem Y rest)
        have hYbetter : batchBetter I Y (bestBatchAux I Y rest) = true :=
          batchBetter_trans hY hcur hres_ne hbetter hbt
        have hYfalse := ih Y hne_Y Y List.mem_cons_self
        simp [hYbetter] at hYfalse
      · exact ih Y hne_Y Z hZ'
    · intro Z hZ
      rcases List.mem_cons.mp hZ with hZeq | hZ'
      · rw [hZeq]; exact ih cur hne_cur cur List.mem_cons_self
      · rcases List.mem_cons.mp hZ' with hZeq | hZ''
        · rw [hZeq]
          by_contra hcontra
          have hbt : batchBetter I Y (bestBatchAux I cur rest) = true := by
            cases hb : batchBetter I Y (bestBatchAux I cur rest) <;> simp_all
          have hres_ne : (bestBatchAux I cur rest).Nonempty := hne_cur _ (bestBatchAux_mem cur rest)
          have hcur_le : batchBetter I cur (bestBatchAux I cur rest) = false :=
            ih cur hne_cur cur List.mem_cons_self
          have hYnot : batchBetter I Y cur = false := by
            cases hb : batchBetter I Y cur <;> simp_all
          have h1 := (not_batchBetter_iff hcur hY).mp hYnot
          have h2 := (not_batchBetter_iff hres_ne hcur).mp hcur_le
          have h3 : ¬ (I.fMetric (bestBatchAux I cur rest) < I.fMetric Y ∨
              (I.fMetric (bestBatchAux I cur rest) = I.fMetric Y ∧
                Y.card ≤ (bestBatchAux I cur rest).card)) := by
            intro h
            have := (not_batchBetter_iff hres_ne hY).mpr h
            simp [hbt] at this
          apply h3
          rcases h2 with h2lt | ⟨h2eq, h2c⟩ <;> rcases h1 with h1lt | ⟨h1eq, h1c⟩
          · exact Or.inl (h2lt.trans h1lt)
          · exact Or.inl (h1eq ▸ h2lt)
          · exact Or.inl (h2eq.symm ▸ h1lt)
          · exact Or.inr ⟨h2eq.trans h1eq, h1c.trans h2c⟩
        · exact ih cur hne_cur Z (List.mem_cons_of_mem _ hZ'')

/-- Generic deterministic Phase 1 batch selector returning an optimal `P`-satisfying nonempty
subset of `R` (or `∅` if none exists). -/
noncomputable def Instance.chooseOptimalBatchFor (I : Instance)
    (P : Finset (Fin I.n) → Prop) [DecidablePred P] (R : Finset (Fin I.n)) :
    Finset (Fin I.n) :=
  let cands := (R.powerset.filter fun Y ↦ Y.Nonempty ∧ P Y).toList
  match cands with
  | [] => ∅
  | X :: rest => bestBatchAux I X rest

/-- Definitional unfolding of `Instance.chooseOptimalBatchFor`. -/
lemma Instance.chooseOptimalBatchFor_def (I : Instance)
    (P : Finset (Fin I.n) → Prop) [DecidablePred P] (R : Finset (Fin I.n)) :
    I.chooseOptimalBatchFor P R =
      match (R.powerset.filter fun Y ↦ Y.Nonempty ∧ P Y).toList with
      | [] => ∅
      | X :: rest => bestBatchAux I X rest := by
  rfl

/-- Whenever every singleton satisfies `P` and `R` is nonempty, `I.chooseOptimalBatchFor P R` is a
`P`-optimal batch over `R`. -/
theorem Instance.chooseOptimalBatchFor_isOptimal {I : Instance}
    (P : Finset (Fin I.n) → Prop) [DecidablePred P] (hsingle : ∀ i : Fin I.n, P {i})
    {R : Finset (Fin I.n)} (hR : R.Nonempty) :
    I.IsOptimalBatchFor P R (I.chooseOptimalBatchFor P R) := by
  set S := R.powerset.filter fun Y ↦ Y.Nonempty ∧ P Y
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hR
    refine ⟨{i}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.singleton_subset_iff.mpr hi), Finset.singleton_nonempty i, hsingle i⟩⟩
  rw [Instance.chooseOptimalBatchFor_def, Instance.isOptimalBatchFor_def]
  cases hc : S.toList with
  | nil =>
    exfalso
    obtain ⟨Y, hY⟩ := hSne
    have := Finset.mem_toList.mpr hY
    rw [hc] at this
    exact List.not_mem_nil this
  | cons X rest =>
    have hmem_all : ∀ Z ∈ X :: rest, Z ⊆ R ∧ Z.Nonempty ∧ P Z := by
      intro Z hZ
      have hZS : Z ∈ S := Finset.mem_toList.mp (hc ▸ hZ)
      have h1 := Finset.mem_filter.mp hZS
      exact ⟨Finset.mem_powerset.mp h1.1, h1.2.1, h1.2.2⟩
    have hres_mem : bestBatchAux I X rest ∈ X :: rest := bestBatchAux_mem X rest
    obtain ⟨hsub, hne, hP⟩ := hmem_all _ hres_mem
    refine ⟨hne, hsub, hP, fun Y hYR hYne hYP ↦ ?_⟩
    have hYS : Y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hYR, hYne, hYP⟩
    have hYlist : Y ∈ X :: rest := hc ▸ Finset.mem_toList.mpr hYS
    have hfalse := bestBatchAux_le X rest (fun Z hZ ↦ (hmem_all Z hZ).2.1) Y hYlist
    exact (not_batchBetter_iff hne hYne).mp hfalse

/-- Generic recursive Phase 1 batch construction for candidate family `P` starting from pending
set `R`. -/
noncomputable def Instance.sortedFPhase1AuxFor (I : Instance)
    (P : Finset (Fin I.n) → Prop) [DecidablePred P] (R : Finset (Fin I.n)) :
    List (Finset (Fin I.n)) :=
  if _h : (I.chooseOptimalBatchFor P R).Nonempty ∧ I.chooseOptimalBatchFor P R ⊆ R then
    let X := I.chooseOptimalBatchFor P R
    X :: I.sortedFPhase1AuxFor P (R \ X)
  else []
termination_by R.card
decreasing_by
  have hsub : I.chooseOptimalBatchFor P R ⊆ R := _h.2
  have hne : (I.chooseOptimalBatchFor P R).Nonempty := _h.1
  have hcard :
      (R \ I.chooseOptimalBatchFor P R).card + (I.chooseOptimalBatchFor P R).card = R.card :=
    Finset.card_sdiff_add_card_eq_card hsub
  have hpos : 0 < (I.chooseOptimalBatchFor P R).card := hne.card_pos
  omega

/-- Generic Phase 1 batch sequence over `Finset.univ` for candidate family `P`. -/
noncomputable def Instance.sortedFPhase1For (I : Instance)
    (P : Finset (Fin I.n) → Prop) [DecidablePred P] : List (Finset (Fin I.n)) :=
  I.sortedFPhase1AuxFor P Finset.univ

/-- Definitional unfolding of `Instance.sortedFPhase1For`. -/
lemma Instance.sortedFPhase1For_def (I : Instance)
    (P : Finset (Fin I.n) → Prop) [DecidablePred P] :
    I.sortedFPhase1For P = I.sortedFPhase1AuxFor P Finset.univ := by
  rfl

private lemma sortedFPhase1AuxFor_nonempty_eq {I : Instance}
    (P : Finset (Fin I.n) → Prop) [DecidablePred P] (hsingle : ∀ i : Fin I.n, P {i})
    {R : Finset (Fin I.n)} (hR : R.Nonempty) :
    I.sortedFPhase1AuxFor P R =
      I.chooseOptimalBatchFor P R :: I.sortedFPhase1AuxFor P (R \ I.chooseOptimalBatchFor P R) := by
  have hopt := I.chooseOptimalBatchFor_isOptimal P hsingle hR
  rw [Instance.isOptimalBatchFor_def] at hopt
  have hcond : (I.chooseOptimalBatchFor P R).Nonempty ∧ I.chooseOptimalBatchFor P R ⊆ R :=
    ⟨hopt.1, hopt.2.1⟩
  rw [Instance.sortedFPhase1AuxFor, dite_eq_left_of_eq_true (eq_true hcond)]

private lemma sortedFPhase1AuxFor_empty_eq (I : Instance)
    (P : Finset (Fin I.n) → Prop) [DecidablePred P] :
    I.sortedFPhase1AuxFor P ∅ = [] := by
  have hnot : ¬ ((I.chooseOptimalBatchFor P ∅).Nonempty ∧ I.chooseOptimalBatchFor P ∅ ⊆ ∅) := by
    rintro ⟨hne, hsub⟩
    obtain ⟨x, hx⟩ := hne
    exact Finset.notMem_empty x (hsub hx)
  rw [Instance.sortedFPhase1AuxFor, dite_eq_right_of_eq_false (eq_false hnot)]

private lemma foldr_union_sortedFPhase1AuxFor {I : Instance}
    (P : Finset (Fin I.n) → Prop) [DecidablePred P] (hsingle : ∀ i : Fin I.n, P {i})
    (R : Finset (Fin I.n)) :
    (I.sortedFPhase1AuxFor P R).foldr (· ∪ ·) ∅ = R := by
  induction hcard : R.card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases hR : R.Nonempty
    · have hopt := I.chooseOptimalBatchFor_isOptimal P hsingle hR
      rw [Instance.isOptimalBatchFor_def] at hopt
      rw [sortedFPhase1AuxFor_nonempty_eq P hsingle hR, List.foldr_cons]
      have hlt : (R \ I.chooseOptimalBatchFor P R).card < m := by
        have h1 :
            (R \ I.chooseOptimalBatchFor P R).card + (I.chooseOptimalBatchFor P R).card =
              R.card :=
          Finset.card_sdiff_add_card_eq_card hopt.2.1
        have h2 : 0 < (I.chooseOptimalBatchFor P R).card := hopt.1.card_pos
        omega
      rw [ih _ hlt (R \ I.chooseOptimalBatchFor P R) rfl]
      exact Finset.union_sdiff_of_subset hopt.2.1
    · rw [Finset.not_nonempty_iff_eq_empty.mp hR, sortedFPhase1AuxFor_empty_eq]
      rfl

private lemma pairwise_disjoint_sortedFPhase1AuxFor {I : Instance}
    (P : Finset (Fin I.n) → Prop) [DecidablePred P] (hsingle : ∀ i : Fin I.n, P {i})
    (R : Finset (Fin I.n)) :
    (I.sortedFPhase1AuxFor P R).Pairwise Disjoint := by
  induction hcard : R.card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases hR : R.Nonempty
    · have hopt := I.chooseOptimalBatchFor_isOptimal P hsingle hR
      rw [Instance.isOptimalBatchFor_def] at hopt
      rw [sortedFPhase1AuxFor_nonempty_eq P hsingle hR, List.pairwise_cons]
      have hlt : (R \ I.chooseOptimalBatchFor P R).card < m := by
        have h1 :
            (R \ I.chooseOptimalBatchFor P R).card + (I.chooseOptimalBatchFor P R).card =
              R.card :=
          Finset.card_sdiff_add_card_eq_card hopt.2.1
        have h2 : 0 < (I.chooseOptimalBatchFor P R).card := hopt.1.card_pos
        omega
      refine ⟨fun Y hY ↦ ?_, ih _ hlt (R \ I.chooseOptimalBatchFor P R) rfl⟩
      have hYsub : Y ⊆ R \ I.chooseOptimalBatchFor P R := by
        intro x hx
        rw [← foldr_union_sortedFPhase1AuxFor P hsingle (R \ I.chooseOptimalBatchFor P R)]
        have : x ∈ batchSuffixUnion (I.sortedFPhase1AuxFor P (R \ I.chooseOptimalBatchFor P R)) 0 :=
          (mem_batchSuffixUnion_iff _ 0 x).mpr ⟨Y, by simpa using hY, hx⟩
        simpa [batchSuffixUnion_def] using this
      exact Finset.disjoint_left.mpr fun x hxX hxY ↦ (Finset.mem_sdiff.mp (hYsub hxY)).2 hxX
    · rw [Finset.not_nonempty_iff_eq_empty.mp hR, sortedFPhase1AuxFor_empty_eq]
      exact List.Pairwise.nil

private lemma isOptimal_sortedFPhase1AuxFor {I : Instance}
    (P : Finset (Fin I.n) → Prop) [DecidablePred P] (hsingle : ∀ i : Fin I.n, P {i})
    (R : Finset (Fin I.n)) :
    ∀ k (hk : k < (I.sortedFPhase1AuxFor P R).length),
      I.IsOptimalBatchFor P (batchSuffixUnion (I.sortedFPhase1AuxFor P R) k)
        ((I.sortedFPhase1AuxFor P R)[k]'hk) := by
  induction hcard : R.card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    intro k hk
    by_cases hR : R.Nonempty
    · have hopt := I.chooseOptimalBatchFor_isOptimal P hsingle hR
      have hopt' := hopt
      rw [Instance.isOptimalBatchFor_def] at hopt'
      have hunf := sortedFPhase1AuxFor_nonempty_eq P hsingle hR
      simp only [hunf] at hk ⊢
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero]
        have hunion : batchSuffixUnion
            (I.chooseOptimalBatchFor P R ::
              I.sortedFPhase1AuxFor P (R \ I.chooseOptimalBatchFor P R)) 0 = R := by
          rw [batchSuffixUnion_def, List.drop_zero, List.foldr_cons,
            foldr_union_sortedFPhase1AuxFor P hsingle (R \ I.chooseOptimalBatchFor P R)]
          exact Finset.union_sdiff_of_subset hopt'.2.1
        rw [hunion]
        exact hopt
      | succ k' =>
        simp only [List.getElem_cons_succ, batchSuffixUnion_def, List.drop_succ_cons]
        have hlt : (R \ I.chooseOptimalBatchFor P R).card < m := by
          have h1 :
              (R \ I.chooseOptimalBatchFor P R).card + (I.chooseOptimalBatchFor P R).card =
                R.card :=
            Finset.card_sdiff_add_card_eq_card hopt'.2.1
          have h2 : 0 < (I.chooseOptimalBatchFor P R).card := hopt'.1.card_pos
          omega
        exact ih _ hlt (R \ I.chooseOptimalBatchFor P R) rfl k' (Nat.lt_of_succ_lt_succ hk)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hR, sortedFPhase1AuxFor_empty_eq] at hk
      simp at hk

/-- Whenever every singleton satisfies `P`, `I.sortedFPhase1For P` forms a valid `P`-Phase 1
decomposition. -/
theorem Instance.sortedFPhase1For_isPhase1Decomp {I : Instance}
    (P : Finset (Fin I.n) → Prop) [DecidablePred P] (hsingle : ∀ i : Fin I.n, P {i}) :
    I.IsPhase1Decomp P (I.sortedFPhase1For P) := by
  refine ⟨pairwise_disjoint_sortedFPhase1AuxFor P hsingle Finset.univ, ?_,
    isOptimal_sortedFPhase1AuxFor P hsingle Finset.univ⟩
  rw [batchSuffixUnion_def, List.drop_zero, Instance.sortedFPhase1For_def]
  exact foldr_union_sortedFPhase1AuxFor P hsingle Finset.univ

/-! ### Dynamic and Static Phase 1 Batch Partitions -/

/-- Deterministic Phase 1 batch selector returning an optimal feasible nonempty subset of `R`
(or `∅` if no feasible nonempty subset exists). -/
noncomputable def Instance.chooseOptimalBatch (I : Instance) (R : Finset (Fin I.n)) :
    Finset (Fin I.n) :=
  I.chooseOptimalBatchFor I.IsBatchFeasible R

/-- Definitional unfolding of `Instance.chooseOptimalBatch`. -/
lemma Instance.chooseOptimalBatch_def (I : Instance) (R : Finset (Fin I.n)) :
    I.chooseOptimalBatch R =
      match (R.powerset.filter fun Y ↦ Y.Nonempty ∧ I.IsBatchFeasible Y).toList with
      | [] => ∅
      | X :: rest => bestBatchAux I X rest := by
  rfl

/-- For any valid instance and nonempty `R`, `I.chooseOptimalBatch R` is a Phase 1 optimal batch. -/
theorem Instance.chooseOptimalBatch_isOptimal {I : Instance} (hI : I.IsValid)
    {R : Finset (Fin I.n)} (hR : R.Nonempty) :
    I.IsOptimalBatch R (I.chooseOptimalBatch R) := by
  rw [Instance.isOptimalBatch_iff_for]
  exact I.chooseOptimalBatchFor_isOptimal I.IsBatchFeasible (I.isBatchFeasible_singleton hI) hR

/-- Recursive Phase 1 batch construction of `Sorted-F` starting from pending set `R`. -/
noncomputable def Instance.sortedFPhase1Aux (I : Instance) (R : Finset (Fin I.n)) :
    List (Finset (Fin I.n)) :=
  I.sortedFPhase1AuxFor I.IsBatchFeasible R

/-- The complete Phase 1 batch sequence `[\mathcal{X}_1, \dots, \mathcal{X}_B]` of `Sorted-F`. -/
noncomputable def Instance.sortedFPhase1 (I : Instance) : List (Finset (Fin I.n)) :=
  I.sortedFPhase1For I.IsBatchFeasible

/-- Definitional unfolding of `Instance.sortedFPhase1`. -/
lemma Instance.sortedFPhase1_def (I : Instance) :
    I.sortedFPhase1 = I.sortedFPhase1Aux Finset.univ := by
  rfl

/-- For any valid instance, `I.sortedFPhase1` is a dynamic Phase 1 decomposition. -/
theorem Instance.sortedFPhase1_isPhase1Decomp {I : Instance} (hI : I.IsValid) :
    I.IsPhase1Decomp I.IsBatchFeasible I.sortedFPhase1 :=
  I.sortedFPhase1For_isPhase1Decomp I.IsBatchFeasible (I.isBatchFeasible_singleton hI)

/-- Every batch produced by `I.sortedFPhase1` is Phase 1 optimal over all requests in batches
`k, k+1, ...`. -/
theorem Instance.sortedFPhase1_isOptimal {I : Instance} (hI : I.IsValid)
    (k : ℕ) (hk : k < I.sortedFPhase1.length) :
    I.IsOptimalBatch (batchSuffixUnion I.sortedFPhase1 k) (I.sortedFPhase1[k]'hk) := by
  rw [Instance.isOptimalBatch_iff_for]
  exact (I.sortedFPhase1_isPhase1Decomp hI).2.2 k hk

/-- Every batch in `I.sortedFPhase1` is nonempty. -/
theorem Instance.sortedFPhase1_nonempty {I : Instance} (hI : I.IsValid)
    {X : Finset (Fin I.n)} (hX : X ∈ I.sortedFPhase1) : X.Nonempty :=
  (I.sortedFPhase1_isPhase1Decomp hI).nonempty hX

/-- Every batch in `I.sortedFPhase1` is dynamically feasible. -/
theorem Instance.sortedFPhase1_feasible {I : Instance} (hI : I.IsValid)
    {X : Finset (Fin I.n)} (hX : X ∈ I.sortedFPhase1) : I.IsBatchFeasible X :=
  (I.sortedFPhase1_isPhase1Decomp hI).prop hX

/-- Distinct batches in `I.sortedFPhase1` are pairwise disjoint. -/
theorem Instance.sortedFPhase1_pairwise_disjoint {I : Instance} (hI : I.IsValid) :
    I.sortedFPhase1.Pairwise Disjoint :=
  (I.sortedFPhase1_isPhase1Decomp hI).1

/-- The batches of `I.sortedFPhase1` cover all requests in `Finset.univ`. -/
theorem Instance.sortedFPhase1_union {I : Instance} (hI : I.IsValid) :
    batchSuffixUnion I.sortedFPhase1 0 = Finset.univ :=
  (I.sortedFPhase1_isPhase1Decomp hI).2.1

/-- Every request belongs to a unique batch in `I.sortedFPhase1`. -/
theorem Instance.existsUnique_batch_sortedFPhase1 {I : Instance} (hI : I.IsValid) (i : Fin I.n) :
    ∃! k : Fin I.sortedFPhase1.length, i ∈ I.sortedFPhase1[k.1]'k.2 :=
  (I.sortedFPhase1_isPhase1Decomp hI).existsUnique_batch i

/-- The quality metric $F(\mathcal{X}_k)$ is nondecreasing across Phase 1 batches. -/
theorem Instance.sortedFPhase1_fMetric_mono {I : Instance} (hI : I.IsValid)
    {k₁ k₂ : ℕ} (h₁₂ : k₁ ≤ k₂) (hk₂ : k₂ < I.sortedFPhase1.length) :
    I.fMetric (I.sortedFPhase1[k₁]'(lt_of_le_of_lt h₁₂ hk₂)) ≤
      I.fMetric (I.sortedFPhase1[k₂]'hk₂) :=
  (I.sortedFPhase1_isPhase1Decomp hI).fMetric_mono h₁₂ hk₂

/-- Static peak-sum Phase 1 batch selector returning an optimal peak-sum feasible nonempty subset
of `R` (or `∅` if none exists). -/
noncomputable def Instance.chooseOptimalStaticBatch (I : Instance) (R : Finset (Fin I.n)) :
    Finset (Fin I.n) :=
  I.chooseOptimalBatchFor I.IsPeakSumFeasible R

/-- Definitional unfolding of `Instance.chooseOptimalStaticBatch`. -/
lemma Instance.chooseOptimalStaticBatch_def (I : Instance) (R : Finset (Fin I.n)) :
    I.chooseOptimalStaticBatch R = I.chooseOptimalBatchFor I.IsPeakSumFeasible R := by
  rfl

/-- For any valid instance and nonempty `R`, `I.chooseOptimalStaticBatch R` is a static Phase 1
optimal batch. -/
theorem Instance.chooseOptimalStaticBatch_isOptimal {I : Instance} (hI : I.IsValid)
    {R : Finset (Fin I.n)} (hR : R.Nonempty) :
    I.IsOptimalStaticBatch R (I.chooseOptimalStaticBatch R) := by
  rw [Instance.isOptimalStaticBatch_def]
  exact I.chooseOptimalBatchFor_isOptimal I.IsPeakSumFeasible (I.isPeakSumFeasible_singleton hI) hR

/-- The static peak-sum Phase 1 batch sequence of `Sorted-F`. -/
noncomputable def Instance.sortedFStaticPhase1 (I : Instance) : List (Finset (Fin I.n)) :=
  I.sortedFPhase1For I.IsPeakSumFeasible

/-- Definitional unfolding of `Instance.sortedFStaticPhase1`. -/
lemma Instance.sortedFStaticPhase1_def (I : Instance) :
    I.sortedFStaticPhase1 = I.sortedFPhase1For I.IsPeakSumFeasible := by
  rfl

/-- For any valid instance, `I.sortedFStaticPhase1` is a static peak-sum Phase 1 decomposition. -/
theorem Instance.sortedFStaticPhase1_isPhase1Decomp {I : Instance} (hI : I.IsValid) :
    I.IsPhase1Decomp I.IsPeakSumFeasible I.sortedFStaticPhase1 :=
  I.sortedFPhase1For_isPhase1Decomp I.IsPeakSumFeasible (I.isPeakSumFeasible_singleton hI)

/-- Every batch produced by `I.sortedFStaticPhase1` is static Phase 1 optimal over all requests
in batches `k, k+1, ...`. -/
theorem Instance.sortedFStaticPhase1_isOptimal {I : Instance} (hI : I.IsValid)
    (k : ℕ) (hk : k < I.sortedFStaticPhase1.length) :
    I.IsOptimalStaticBatch (batchSuffixUnion I.sortedFStaticPhase1 k)
      (I.sortedFStaticPhase1[k]'hk) := by
  rw [Instance.isOptimalStaticBatch_def]
  exact (I.sortedFStaticPhase1_isPhase1Decomp hI).2.2 k hk

/-- Every batch in `I.sortedFStaticPhase1` is nonempty. -/
theorem Instance.sortedFStaticPhase1_nonempty {I : Instance} (hI : I.IsValid)
    {X : Finset (Fin I.n)} (hX : X ∈ I.sortedFStaticPhase1) : X.Nonempty :=
  (I.sortedFStaticPhase1_isPhase1Decomp hI).nonempty hX

/-- Every batch in `I.sortedFStaticPhase1` is static peak-sum feasible. -/
theorem Instance.sortedFStaticPhase1_peakSumFeasible {I : Instance} (hI : I.IsValid)
    {X : Finset (Fin I.n)} (hX : X ∈ I.sortedFStaticPhase1) : I.IsPeakSumFeasible X :=
  (I.sortedFStaticPhase1_isPhase1Decomp hI).prop hX

/-- Every batch in `I.sortedFStaticPhase1` is dynamically feasible. -/
theorem Instance.sortedFStaticPhase1_feasible {I : Instance} (hI : I.IsValid)
    {X : Finset (Fin I.n)} (hX : X ∈ I.sortedFStaticPhase1) : I.IsBatchFeasible X :=
  (I.sortedFStaticPhase1_isPhase1Decomp hI).feasible (fun _ h ↦ h.isBatchFeasible) hX

/-- Distinct batches in `I.sortedFStaticPhase1` are pairwise disjoint. -/
theorem Instance.sortedFStaticPhase1_pairwise_disjoint {I : Instance} (hI : I.IsValid) :
    I.sortedFStaticPhase1.Pairwise Disjoint :=
  (I.sortedFStaticPhase1_isPhase1Decomp hI).1

/-- The batches of `I.sortedFStaticPhase1` cover all requests in `Finset.univ`. -/
theorem Instance.sortedFStaticPhase1_union {I : Instance} (hI : I.IsValid) :
    batchSuffixUnion I.sortedFStaticPhase1 0 = Finset.univ :=
  (I.sortedFStaticPhase1_isPhase1Decomp hI).2.1

/-- Every request belongs to a unique batch in `I.sortedFStaticPhase1`. -/
theorem Instance.existsUnique_batch_sortedFStaticPhase1 {I : Instance} (hI : I.IsValid)
    (i : Fin I.n) :
    ∃! k : Fin I.sortedFStaticPhase1.length, i ∈ I.sortedFStaticPhase1[k.1]'k.2 :=
  (I.sortedFStaticPhase1_isPhase1Decomp hI).existsUnique_batch i

/-- The quality metric $F(\mathcal{X}_k)$ is nondecreasing across static Phase 1 batches. -/
theorem Instance.sortedFStaticPhase1_fMetric_mono {I : Instance} (hI : I.IsValid)
    {k₁ k₂ : ℕ} (h₁₂ : k₁ ≤ k₂) (hk₂ : k₂ < I.sortedFStaticPhase1.length) :
    I.fMetric (I.sortedFStaticPhase1[k₁]'(lt_of_le_of_lt h₁₂ hk₂)) ≤
      I.fMetric (I.sortedFStaticPhase1[k₂]'hk₂) :=
  (I.sortedFStaticPhase1_isPhase1Decomp hI).fMetric_mono h₁₂ hk₂

/-! ### Within-Batch Decode-Length Ordering -/

/-- Total order on requests by nondecreasing decode length $o_i$ with index tie-breaking. -/
def outputLe (I : Instance) (a b : Fin I.n) : Prop :=
  (I.req a).o < (I.req b).o ∨ ((I.req a).o = (I.req b).o ∧ a ≤ b)

/-- Definitional unfolding of `outputLe`. -/
lemma outputLe_def (I : Instance) (a b : Fin I.n) :
    outputLe I a b = ((I.req a).o < (I.req b).o ∨ ((I.req a).o = (I.req b).o ∧ a ≤ b)) := by
  rfl

/-- Decidability of `outputLe`. -/
instance instDecidableRelOutputLe (I : Instance) : DecidableRel (outputLe I) :=
  fun a b ↦ by
    rw [outputLe_def]
    infer_instance

/-- Totality of `outputLe`. -/
instance instStdTotalOutputLe (I : Instance) : Std.Total (outputLe I) where
  total a b := by
    rcases lt_trichotomy (I.req a).o (I.req b).o with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total a b with hab | hba
      · exact Or.inl (Or.inr ⟨heq, hab⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hba⟩)
    · exact Or.inr (Or.inl hgt)

/-- Transitivity of `outputLe`. -/
instance instIsTransOutputLe (I : Instance) : IsTrans (Fin I.n) (outputLe I) where
  trans a b c hab hbc := by
    rcases hab with h1 | ⟨h1, a1⟩ <;> rcases hbc with h2 | ⟨h2, a2⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1.symm ▸ h2)
    · exact Or.inr ⟨h1.trans h2, a1.trans a2⟩

/-- Antisymmetry of `outputLe`. -/
instance instStdAntisymmOutputLe (I : Instance) : Std.Antisymm (outputLe I) where
  antisymm a b hab hba := by
    rcases hab with h1 | ⟨h1, a1⟩ <;> rcases hba with h2 | ⟨h2, a2⟩
    · exact absurd (h1.trans h2) (lt_irrefl _)
    · exact absurd h2 (ne_of_gt h1)
    · exact absurd h1 (ne_of_gt h2)
    · exact le_antisymm a1 a2

/-- Sort the requests of a batch `X` in nondecreasing order of decode length $o_i$ (breaking ties
by request index). -/
def Instance.sortBatchByOutput (I : Instance) (X : Finset (Fin I.n)) : List (Fin I.n) :=
  X.sort (outputLe I)

/-- Definitional unfolding of `Instance.sortBatchByOutput`. -/
lemma Instance.sortBatchByOutput_def (I : Instance) (X : Finset (Fin I.n)) :
    I.sortBatchByOutput X = X.sort (outputLe I) := by
  rfl

/-- `sortBatchByOutput` contains the exact elements of `X`. -/
@[simp]
lemma Instance.mem_sortBatchByOutput (I : Instance) (X : Finset (Fin I.n)) (i : Fin I.n) :
    i ∈ I.sortBatchByOutput X ↔ i ∈ X :=
  Finset.mem_sort (outputLe I)

/-- `sortBatchByOutput` has no duplicates. -/
lemma Instance.sortBatchByOutput_nodup (I : Instance) (X : Finset (Fin I.n)) :
    (I.sortBatchByOutput X).Nodup :=
  Finset.sort_nodup X (outputLe I)

/-- `sortBatchByOutput` has length equal to `X.card`. -/
@[simp]
lemma Instance.length_sortBatchByOutput (I : Instance) (X : Finset (Fin I.n)) :
    (I.sortBatchByOutput X).length = X.card :=
  Finset.length_sort (outputLe I)

/-- `sortBatchByOutput` is ordered in nondecreasing order of decode length $o_i$. -/
lemma Instance.sortBatchByOutput_pairwise (I : Instance) (X : Finset (Fin I.n)) :
    (I.sortBatchByOutput X).Pairwise (fun a b ↦ (I.req a).o ≤ (I.req b).o) := by
  have h : (X.sort (outputLe I)).Pairwise (outputLe I) := Finset.pairwise_sort X (outputLe I)
  exact h.imp fun {a b} hab ↦ by
    rcases hab with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le

/-- Every request appears in the flattened output-sorted list of a Phase 1 decomposition. -/
theorem Instance.IsPhase1Decomp.mem_flatMap_sort {I : Instance} {P : Finset (Fin I.n) → Prop}
    {Bs : List (Finset (Fin I.n))} (hBs : I.IsPhase1Decomp P Bs) (i : Fin I.n) :
    i ∈ Bs.flatMap I.sortBatchByOutput := by
  rw [List.mem_flatMap]
  obtain ⟨⟨k, hk⟩, hi, _⟩ := hBs.existsUnique_batch i
  exact ⟨Bs[k]'hk, List.getElem_mem hk, (I.mem_sortBatchByOutput _ i).mpr hi⟩

/-- The flattened output-sorted list of a Phase 1 decomposition has no duplicates. -/
theorem Instance.IsPhase1Decomp.flatMap_sort_nodup {I : Instance} {P : Finset (Fin I.n) → Prop}
    {Bs : List (Finset (Fin I.n))} (hBs : I.IsPhase1Decomp P Bs) :
    (Bs.flatMap I.sortBatchByOutput).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun X _ ↦ I.sortBatchByOutput_nodup X, ?_⟩
  exact hBs.1.imp fun {X Y} hdisj a ha hb ↦
    Finset.disjoint_left.mp hdisj
      ((I.mem_sortBatchByOutput X a).mp ha) ((I.mem_sortBatchByOutput Y a).mp hb)

/-- Generic Phase 1 ordered request list produced from `I.sortedFPhase1For P`. -/
noncomputable def Instance.sortedFOrderFor (I : Instance)
    (P : Finset (Fin I.n) → Prop) [DecidablePred P] : List (Fin I.n) :=
  (I.sortedFPhase1For P).flatMap I.sortBatchByOutput

/-- Definitional unfolding of `Instance.sortedFOrderFor`. -/
lemma Instance.sortedFOrderFor_def (I : Instance)
    (P : Finset (Fin I.n) → Prop) [DecidablePred P] :
    I.sortedFOrderFor P = (I.sortedFPhase1For P).flatMap I.sortBatchByOutput := by
  rfl

/-- The Phase 1 ordered request list $\mathcal{I}'$ produced by `Sorted-F`. -/
noncomputable def Instance.sortedFOrder (I : Instance) : List (Fin I.n) :=
  I.sortedFOrderFor I.IsBatchFeasible

/-- Definitional unfolding of `Instance.sortedFOrder`. -/
lemma Instance.sortedFOrder_def (I : Instance) :
    I.sortedFOrder = I.sortedFPhase1.flatMap I.sortBatchByOutput := by
  rfl

/-- Every request appears in `I.sortedFOrder`. -/
theorem Instance.mem_sortedFOrder {I : Instance} (hI : I.IsValid) (i : Fin I.n) :
    i ∈ I.sortedFOrder :=
  (I.sortedFPhase1_isPhase1Decomp hI).mem_flatMap_sort i

/-- `I.sortedFOrder` has no duplicates. -/
theorem Instance.sortedFOrder_nodup {I : Instance} (hI : I.IsValid) :
    I.sortedFOrder.Nodup :=
  (I.sortedFPhase1_isPhase1Decomp hI).flatMap_sort_nodup

/-- The static peak-sum Phase 1 ordered request list produced by `Sorted-F`. -/
noncomputable def Instance.sortedFStaticOrder (I : Instance) : List (Fin I.n) :=
  I.sortedFOrderFor I.IsPeakSumFeasible

/-- Definitional unfolding of `Instance.sortedFStaticOrder`. -/
lemma Instance.sortedFStaticOrder_def (I : Instance) :
    I.sortedFStaticOrder = I.sortedFOrderFor I.IsPeakSumFeasible := by
  rfl

/-- Every request appears in `I.sortedFStaticOrder`. -/
theorem Instance.mem_sortedFStaticOrder {I : Instance} (hI : I.IsValid) (i : Fin I.n) :
    i ∈ I.sortedFStaticOrder :=
  (I.sortedFStaticPhase1_isPhase1Decomp hI).mem_flatMap_sort i

/-- `I.sortedFStaticOrder` has no duplicates. -/
theorem Instance.sortedFStaticOrder_nodup {I : Instance} (hI : I.IsValid) :
    I.sortedFStaticOrder.Nodup :=
  (I.sortedFStaticPhase1_isPhase1Decomp hI).flatMap_sort_nodup

end Papers.arxiv_2508_06133
