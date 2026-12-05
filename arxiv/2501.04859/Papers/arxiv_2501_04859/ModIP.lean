module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, "ETH-Tight FPT Algorithm
   for Makespan Minimization on Uniform Machines", arXiv:2501.04859,
   https://arxiv.org/abs/2501.04859. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_04859/README.md.
-/

public import Papers.arxiv_2501_04859.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Modulo Integer Programming Formulation (`mod-IP(a)`) and Phase I–II–III Procedure

This module formalizes Section 2 (`main.tex:253-372`) and the Pivot Existence Lemma of Section 4
(`main.tex:517-544`) of `arXiv:2501.04859`.

## Main definitions

* `Papers.arxiv_2501_04859.MultiwayPartitionInstance.partialLoad`: machine load of a partial
  assignment `z : Fin I.n → Option (Fin I.m)` during Phases I–III.
* `Papers.arxiv_2501_04859.rawModIPMatrixToPartition`: bulk `O(md)` multiplicity-level
  implementation of Phases I, II, and III (`main.tex:283-300`, `630-635`).
* `Papers.arxiv_2501_04859.rawModIPToPartition`: natural-encoding implementation turning a
  `mod-IP(a)` assignment into a feasible Multiway Partitioning assignment.

## Main results

* `Papers.arxiv_2501_04859.lemma_bundles`: Lemma `lem:bundles` (`main.tex:302-337`) — during
  Phase II there is a big machine `i ∈ B` with `load ≤ T_i - p_max ^ 2`, so any bundle fits.
* `Papers.arxiv_2501_04859.lemma_phase_three`: Lemma (`main.tex:338-345`) — during Phase III
  before all jobs are assigned, there is a big machine `i ∈ B` with `load ≤ T_i - a`.
* `Papers.arxiv_2501_04859.theorem_modIP_to_partition`: Theorem (`main.tex:363-372`) — given a
  feasible solution to `mod-IP(a)`, the Phase I–II–III procedure constructs a feasible solution to
  Multiway Partitioning.
* `Papers.arxiv_2501_04859.rawModIPMatrixToPartition_correct`: exact soundness of the bulk
  multiplicity-level Phase I–II–III algorithm (used in both natural and high-multiplicity modes).
* `Papers.arxiv_2501_04859.lemma_exists_pivot_modIP`: Lemma (`main.tex:517-544`) — every
  feasible Multiway Partitioning instance admits a pivot `a ∈ {p_1, …, p_n}` for which `mod-IP(a)`
  is feasible.
-/

public section

namespace Papers.arxiv_2501_04859

/-! ### 1. Job-Level Analysis: Lemma `lem:bundles` and Phase III Lemma -/

namespace MultiwayPartitionInstance

variable (I : MultiwayPartitionInstance)

/-- Machine load under a partial assignment `z : Fin I.n → Option (Fin I.m)` during Phases I–III. -/
def partialLoad (z : Fin I.n → Option (Fin I.m)) (i : Fin I.m) : ℕ :=
  ∑ j : Fin I.n with z j = some i, I.p j

theorem sum_partialLoad (z : Fin I.n → Option (Fin I.m)) :
    ∑ i : Fin I.m, I.partialLoad z i =
      ∑ j : Fin I.n with (z j).isSome, I.p j := by
  unfold partialLoad
  calc ∑ i : Fin I.m, ∑ j : Fin I.n with z j = some i, I.p j
      = ∑ i : Fin I.m, ∑ j : Fin I.n, if z j = some i then I.p j else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_filter]
    _ = ∑ j : Fin I.n, ∑ i : Fin I.m, if z j = some i then I.p j else 0 := Finset.sum_comm
    _ = ∑ j : Fin I.n, if (z j).isSome then I.p j else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          cases hzj : z j with
          | none => simp
          | some i₀ =>
            simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
            rw [Finset.sum_ite_eq Finset.univ i₀ (fun _ => I.p j)]
            simp
    _ = ∑ j : Fin I.n with (z j).isSome, I.p j := (Finset.sum_filter ..).symm

end MultiwayPartitionInstance

/-- **Lemma `lem:bundles` (`main.tex:302-337`)**: At any point during Phase II (when small machines
retain their exact loads `T_i`, all pivot jobs initially on big machines remain unassigned, and
`B` is nonempty), there exists a big machine `i ∈ B` with `load_i + p_max ^ 2 ≤ T_i` (equivalently
`load_i ≤ T_i - p_max ^ 2`). In particular, adding any bundle of `a` jobs of processing time
`b ≤ p_max` (total load `a * b ≤ p_max ^ 2`) to machine `i` does not exceed `T_i`. -/
theorem lemma_bundles (I : MultiwayPartitionInstance) {a : ℕ} (ha_pos : 0 < a)
    (ha_le : a ≤ I.pMax) {σ₀ : Fin I.n → Fin I.m} (hσ₀ : I.IsModIPSolution a σ₀)
    {z : Fin I.n → Option (Fin I.m)}
    (hsmall : ∀ i ∈ I.smallMachines, I.partialLoad z i = I.T i)
    (hpivot_unassigned : ∀ j : Fin I.n, I.p j = a → σ₀ j ∈ I.bigMachines → z j = none)
    (hbig_ne : I.bigMachines.Nonempty) :
    ∃ i ∈ I.bigMachines,
      I.partialLoad z i + I.pMax ^ 2 ≤ I.T i ∧
        ∀ b : ℕ, b ≤ I.pMax → I.partialLoad z i + a * b ≤ I.T i := by
  let assigned : Finset (Fin I.n) := Finset.univ.filter fun j => (z j).isSome
  let piv : Finset (Fin I.n) := Finset.univ.filter fun j => I.p j = a ∧ σ₀ j ∈ I.bigMachines
  have hdisj : Disjoint assigned piv := by
    rw [Finset.disjoint_left]
    intro j hjA hjP
    have hnone : z j = none :=
      hpivot_unassigned j (Finset.mem_filter.mp hjP).2.1 (Finset.mem_filter.mp hjP).2.2
    have hsome : (z j).isSome = true := (Finset.mem_filter.mp hjA).2
    rw [hnone] at hsome
    simp at hsome
  have hsum_le : (∑ j ∈ assigned, I.p j) + (∑ j ∈ piv, I.p j) ≤ ∑ j : Fin I.n, I.p j := by
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hpiv_sum : ∑ j ∈ piv, I.p j = a * piv.card := by
    calc ∑ j ∈ piv, I.p j = ∑ _j ∈ piv, a :=
          Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2.1
      _ = piv.card * a := by simp
      _ = a * piv.card := mul_comm _ _
  have hpiv_ge : I.pMax ^ 2 * I.bigMachines.card ≤ ∑ j ∈ piv, I.p j := by
    rw [hpiv_sum]
    calc I.pMax ^ 2 * I.bigMachines.card
        ≤ 1 * piv.card := by
          rw [one_mul, ← I.bigPivotCount_eq_card a σ₀]
          exact hσ₀.pivot_ge
      _ ≤ a * piv.card := Nat.mul_le_mul_right _ ha_pos
  have hbig_sum :
      (∑ i ∈ I.bigMachines, I.partialLoad z i) + I.pMax ^ 2 * I.bigMachines.card ≤
        ∑ i ∈ I.bigMachines, I.T i := by
    have htot1 : (∑ i ∈ I.smallMachines, I.partialLoad z i) +
        (∑ i ∈ I.bigMachines, I.partialLoad z i) = ∑ j ∈ assigned, I.p j := by
      rw [I.sum_small_add_sum_big, I.sum_partialLoad]
    have htot2 : (∑ i ∈ I.smallMachines, I.T i) + (∑ i ∈ I.bigMachines, I.T i) =
        ∑ j : Fin I.n, I.p j := by
      rw [I.sum_small_add_sum_big, ← I.hsum]
    have hs_eq : ∑ i ∈ I.smallMachines, I.partialLoad z i = ∑ i ∈ I.smallMachines, I.T i :=
      Finset.sum_congr rfl hsmall
    omega
  have hex : ∃ i ∈ I.bigMachines, I.partialLoad z i + I.pMax ^ 2 ≤ I.T i := by
    by_contra hall
    push Not at hall
    have hlt : ∑ i ∈ I.bigMachines, I.T i <
        ∑ i ∈ I.bigMachines, (I.partialLoad z i + I.pMax ^ 2) :=
      Finset.sum_lt_sum_of_nonempty hbig_ne hall
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm] at hlt
    omega
  obtain ⟨i, hiB, hi_le⟩ := hex
  refine ⟨i, hiB, hi_le, fun b hb => ?_⟩
  have hab : a * b ≤ I.pMax ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul ha_le hb
  omega

/-- **Phase III Lemma (`main.tex:338-345`)**: At any point during Phase III before all jobs have
been assigned back (small machines have exact load `T_i`, big machines have load `≡ T_i [MOD a]`,
and some job is still unassigned), there exists a big machine `i ∈ B` with `load_i + a ≤ T_i`. -/
theorem lemma_phase_three (I : MultiwayPartitionInstance) {a : ℕ}
    {z : Fin I.n → Option (Fin I.m)}
    (hsmall : ∀ i ∈ I.smallMachines, I.partialLoad z i = I.T i)
    (hbig_mod : ∀ i ∈ I.bigMachines, I.partialLoad z i ≡ I.T i [MOD a])
    (hunassigned : ∃ j : Fin I.n, z j = none) :
    ∃ i ∈ I.bigMachines, I.partialLoad z i + a ≤ I.T i := by
  obtain ⟨j₀, hj₀⟩ := hunassigned
  let assigned : Finset (Fin I.n) := Finset.univ.filter fun j => (z j).isSome
  have hj₀_not : j₀ ∉ assigned := by
    simp [assigned, hj₀]
  have hsum_lt : ∑ j ∈ assigned, I.p j < ∑ j : Fin I.n, I.p j := by
    have hadd : I.p j₀ + ∑ j ∈ assigned, I.p j = ∑ j ∈ insert j₀ assigned, I.p j :=
      (Finset.sum_insert hj₀_not).symm
    have hle : ∑ j ∈ insert j₀ assigned, I.p j ≤ ∑ j : Fin I.n, I.p j :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hp0 : 0 < I.p j₀ := I.hp j₀
    omega
  have hbig_lt : ∑ i ∈ I.bigMachines, I.partialLoad z i < ∑ i ∈ I.bigMachines, I.T i := by
    have htot1 : (∑ i ∈ I.smallMachines, I.partialLoad z i) +
        (∑ i ∈ I.bigMachines, I.partialLoad z i) = ∑ j ∈ assigned, I.p j := by
      rw [I.sum_small_add_sum_big, I.sum_partialLoad]
    have htot2 : (∑ i ∈ I.smallMachines, I.T i) + (∑ i ∈ I.bigMachines, I.T i) =
        ∑ j : Fin I.n, I.p j := by
      rw [I.sum_small_add_sum_big, ← I.hsum]
    have hs_eq : ∑ i ∈ I.smallMachines, I.partialLoad z i = ∑ i ∈ I.smallMachines, I.T i :=
      Finset.sum_congr rfl hsmall
    omega
  have hex : ∃ i ∈ I.bigMachines, I.partialLoad z i < I.T i := by
    by_contra hall
    push Not at hall
    have hge : ∑ i ∈ I.bigMachines, I.T i ≤ ∑ i ∈ I.bigMachines, I.partialLoad z i :=
      Finset.sum_le_sum hall
    omega
  obtain ⟨i, hiB, hilt⟩ := hex
  refine ⟨i, hiB, ?_⟩
  have hmod : I.partialLoad z i ≡ I.T i [MOD a] := hbig_mod i hiB
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · omega
  · have hdvd : a ∣ (I.T i - I.partialLoad z i) :=
      (Nat.modEq_iff_dvd' (Nat.le_of_lt hilt)).mp hmod
    have hpos : 0 < I.T i - I.partialLoad z i := Nat.sub_pos_of_lt hilt
    have hle : a ≤ I.T i - I.partialLoad z i := Nat.le_of_dvd hpos hdvd
    omega

/-! ### 2. Bulk `O(md)` Multiplicity-Level Phase I–II–III Procedure -/

/-- Dot product `∑_k ps[k] * row[k]` of two lists of natural numbers. -/
@[expose]
def dotNat (ps row : List ℕ) : ℕ :=
  (ps.zipWith (· * ·) row).sum

/-- Add `δ` to index `k` of a list `row` (no-op if `k ≥ row.length`). -/
@[expose]
def listAddAt (row : List ℕ) (k δ : ℕ) : List ℕ :=
  row.set k (row.getD k 0 + δ)

/-- Replace index `k` of `row` with `val` (no-op if `k ≥ row.length`). -/
@[expose]
def listSetAt (row : List ℕ) (k val : ℕ) : List ℕ :=
  row.set k val

/-- **Phase I (bulk multiplicity form, `main.tex:284-291`, `630-633`)**: on every big machine
(`T_i ≥ pMax ^ 4`), remove all jobs of pivot type `ka` and reduce every other job-type count
modulo `a = ps[ka]`; leave small machines untouched. -/
@[expose]
def rawPhase1Matrix (ps Ts : List ℕ) (pMax ka : ℕ) (mat : List (List ℕ)) : List (List ℕ) :=
  let a := ps.getD ka 1
  let thresh := pMax ^ 4
  (List.range Ts.length).map fun i =>
    let row := mat.getD i []
    if Ts.getD i 0 < thresh then row
    else
      (List.range ps.length).map fun k =>
        if k == ka then 0 else row.getD k 0 % a

/-- Total number of removed bundles of size `a` of type `k` from all big machines in Phase I. -/
@[expose]
def rawPhase1Bundles (ps Ts : List ℕ) (pMax ka : ℕ) (mat : List (List ℕ)) : List ℕ :=
  let a := ps.getD ka 1
  let thresh := pMax ^ 4
  (List.range ps.length).map fun k =>
    if k == ka then 0
    else
      ((List.range Ts.length).map fun i =>
        if Ts.getD i 0 < thresh then 0 else (mat.getD i []).getD k 0 / a).sum

/-- One type-`k` pass of **Phase II (`main.tex:293-296`, `633-634`)**: greedily place `qty` bundles
of `a` jobs of type `k` (each bundle of weight `a * ps[k]`) onto big machines without exceeding
`T_i`. -/
@[expose]
def rawPhase2OneType (ps Ts : List ℕ) (pMax a k qty : ℕ) (mat : List (List ℕ)) :
    List (List ℕ) :=
  let thresh := pMax ^ 4
  let bsz := a * ps.getD k 1
  let final :=
    (List.range Ts.length).foldl
      (fun (st : ℕ × List (List ℕ)) (i : ℕ) =>
        let rem := st.1
        let acc := st.2
        let row := mat.getD i []
        let Ti := Ts.getD i 0
        if Ti < thresh then
          (rem, acc ++ [row])
        else
          let load := dotNat ps row
          let take := min rem ((Ti - load) / bsz)
          (rem - take, acc ++ [listAddAt row k (a * take)]))
      (qty, [])
  final.2

/-- **Phase II (bulk multiplicity form)**: iterate `rawPhase2OneType` over all job types `k ≠ ka`.
-/
@[expose]
def rawPhase2Matrix (ps Ts : List ℕ) (pMax ka : ℕ) (mat : List (List ℕ)) (bundles : List ℕ) :
    List (List ℕ) :=
  let a := ps.getD ka 1
  (List.range ps.length).foldl
    (fun cur k =>
      if k == ka then cur
      else rawPhase2OneType ps Ts pMax a k (bundles.getD k 0) cur)
    mat

/-- **Phase III (bulk multiplicity form, `main.tex:298-299`, `633-634`)**: on every big machine
`i ∈ B`, assign `(T_i - load_i) / a` jobs of pivot size `a = ps[ka]` so machine `i` reaches
exact load `T_i`. -/
@[expose]
def rawPhase3Matrix (ps Ts : List ℕ) (pMax ka : ℕ) (mat : List (List ℕ)) : List (List ℕ) :=
  let a := ps.getD ka 1
  let thresh := pMax ^ 4
  (List.range Ts.length).map fun i =>
    let row := mat.getD i []
    let Ti := Ts.getD i 0
    if Ti < thresh then row
    else listSetAt row ka ((Ti - dotNat ps row) / a)

/-- Full bulk Phase I–II–III multiplicity transformation (`main.tex:283-300`, `630-635`). -/
@[expose]
def rawModIPMatrixToPartition (ps Ts : List ℕ) (pMax ka : ℕ) (mat : List (List ℕ)) :
    List (List ℕ) :=
  let m1 := rawPhase1Matrix ps Ts pMax ka mat
  let bundles := rawPhase1Bundles ps Ts pMax ka mat
  let m2 := rawPhase2Matrix ps Ts pMax ka m1 bundles
  rawPhase3Matrix ps Ts pMax ka m2

/-! ### 3. Clean `Fin`-Indexed Multiplicity Proof of Phases I–II–III -/

section FinMatrixPhases

/-- Machine load `∑ k, p k * x i k` of a `Fin`-indexed multiplicity matrix `x`. -/
def matLoad {d m : ℕ} (p : Fin d → ℕ) (x : Fin m → Fin d → ℕ) (i : Fin m) : ℕ :=
  ∑ k : Fin d, p k * x i k

/-- Explicit formula for `matLoad`. -/
theorem matLoad_eq {d m : ℕ} (p : Fin d → ℕ) (x : Fin m → Fin d → ℕ) (i : Fin m) :
    matLoad p x i = ∑ k : Fin d, p k * x i k := by rfl

/-- Multiplicity-level `mod-IP(p ka)` feasibility predicate (`main.tex:262-269`, `620`). -/
structure IsModIPMatrix {d m : ℕ} (p : Fin d → ℕ) (pMax : ℕ) (T : Fin m → ℕ)
    (ka : Fin d) (x : Fin m → Fin d → ℕ) : Prop where
  /-- Total job processing time equals total target load. -/
  total_eq : ∑ k : Fin d, p k * (∑ i : Fin m, x i k) = ∑ i : Fin m, T i
  /-- Small machines achieve exact target load. -/
  small_eq : ∀ i : Fin m, T i < pMax ^ 4 → matLoad p x i = T i
  /-- Big machines achieve target load modulo `a = p ka`. -/
  big_modEq : ∀ i : Fin m, pMax ^ 4 ≤ T i → matLoad p x i ≡ T i [MOD p ka]
  /-- Big machines hold at least `pMax ^ 2 * |B|` pivot jobs. -/
  pivot_ge :
    pMax ^ 2 * (Finset.univ.filter fun i : Fin m => pMax ^ 4 ≤ T i).card ≤
      ∑ i : Fin m with pMax ^ 4 ≤ T i, x i ka

/-- Phase I on a `Fin`-indexed multiplicity matrix. -/
@[expose]
def finPhase1 {d m : ℕ} (p : Fin d → ℕ) (pMax : ℕ) (T : Fin m → ℕ) (ka : Fin d)
    (x : Fin m → Fin d → ℕ) (i : Fin m) (k : Fin d) : ℕ :=
  if T i < pMax ^ 4 then x i k
  else if k = ka then 0
  else x i k % p ka

/-- Bundle pool `Q k` removed from big machines in Phase I. -/
@[expose]
def finPhase1Bundles {d m : ℕ} (p : Fin d → ℕ) (pMax : ℕ) (T : Fin m → ℕ) (ka : Fin d)
    (x : Fin m → Fin d → ℕ) (k : Fin d) : ℕ :=
  if k = ka then 0
  else ∑ i : Fin m with pMax ^ 4 ≤ T i, x i k / p ka

/-- One-step greedy placement of `rem` bundles of type `k` onto machines `0, …, r - 1`. -/
@[expose]
def finPhase2Pass {d m : ℕ} (p : Fin d → ℕ) (pMax : ℕ) (T : Fin m → ℕ)
    (a : ℕ) (k : Fin d) :
    ℕ → (ℕ × (Fin m → Fin d → ℕ)) → (ℕ × (Fin m → Fin d → ℕ))
  | 0, st => st
  | r + 1, st =>
    let st' := finPhase2Pass p pMax T a k r st
    if hr : r < m then
      let i : Fin m := ⟨r, hr⟩
      if T i < pMax ^ 4 then st'
      else
        let load := matLoad p st'.2 i
        let take := min st'.1 ((T i - load) / (a * p k))
        let y' : Fin m → Fin d → ℕ := fun i' k' =>
          if i' = i ∧ k' = k then st'.2 i' k' + a * take else st'.2 i' k'
        (st'.1 - take, y')
    else st'

/-- Phase II: process types `0, …, r - 1` (skipping `ka`). -/
@[expose]
def finPhase2Loop {d m : ℕ} (p : Fin d → ℕ) (pMax : ℕ) (T : Fin m → ℕ) (ka : Fin d)
    (Q : Fin d → ℕ) : ℕ → (Fin m → Fin d → ℕ) → (Fin m → Fin d → ℕ)
  | 0, y => y
  | r + 1, y =>
    let y' := finPhase2Loop p pMax T ka Q r y
    if hr : r < d then
      let k : Fin d := ⟨r, hr⟩
      if k = ka then y'
      else (finPhase2Pass p pMax T (p ka) k m (Q k, y')).2
    else y'

/-- Phase III: fill each big machine `i` with `(T i - matLoad p y i) / p ka` pivot jobs. -/
@[expose]
def finPhase3 {d m : ℕ} (p : Fin d → ℕ) (pMax : ℕ) (T : Fin m → ℕ) (ka : Fin d)
    (y : Fin m → Fin d → ℕ) (i : Fin m) (k : Fin d) : ℕ :=
  if T i < pMax ^ 4 then y i k
  else if k = ka then (T i - matLoad p y i) / p ka
  else y i k

/-- Combined Phases I–II–III on `Fin`-indexed multiplicity matrices. -/
@[expose]
def finModIPToPartitionMatrix {d m : ℕ} (p : Fin d → ℕ) (pMax : ℕ) (T : Fin m → ℕ)
    (ka : Fin d) (x : Fin m → Fin d → ℕ) : Fin m → Fin d → ℕ :=
  let y1 := finPhase1 p pMax T ka x
  let Q := finPhase1Bundles p pMax T ka x
  let y2 := finPhase2Loop p pMax T ka Q d y1
  finPhase3 p pMax T ka y2

private theorem nat_modEq_sum {α : Type*} (s : Finset α) {f g : α → ℕ} {m : ℕ}
    (h : ∀ x ∈ s, f x ≡ g x [MOD m]) :
    (∑ x ∈ s, f x) ≡ (∑ x ∈ s, g x) [MOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact Nat.ModEq.add (h a (Finset.mem_insert_self a s))
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

private theorem sum_matLoad {d m : ℕ} (p : Fin d → ℕ) (y : Fin m → Fin d → ℕ) :
    ∑ i : Fin m, matLoad p y i = ∑ k : Fin d, p k * (∑ i : Fin m, y i k) := by
  unfold matLoad
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]

private theorem finPhase1_invariants {d m : ℕ} {p : Fin d → ℕ} {pMax : ℕ} {T : Fin m → ℕ}
    {ka : Fin d} {x : Fin m → Fin d → ℕ}
    (hp_pos : ∀ k, 0 < p k) (hp_le : ∀ k, p k ≤ pMax) (hd_le : d ≤ pMax)
    (hx : IsModIPMatrix p pMax T ka x) :
    let y1 := finPhase1 p pMax T ka x
    let Q := finPhase1Bundles p pMax T ka x
    (∀ i, T i < pMax ^ 4 → matLoad p y1 i = T i) ∧
    (∀ i, pMax ^ 4 ≤ T i → matLoad p y1 i ≤ T i) ∧
    (∀ i, pMax ^ 4 ≤ T i → matLoad p y1 i ≡ T i [MOD p ka]) ∧
    (∀ i, pMax ^ 4 ≤ T i → y1 i ka = 0) ∧
    (∀ k, k ≠ ka → (∑ i : Fin m, y1 i k) + p ka * Q k = ∑ i : Fin m, x i k) ∧
    ((∑ i : Fin m, y1 i ka) + ∑ i : Fin m with pMax ^ 4 ≤ T i, x i ka =
      ∑ i : Fin m, x i ka) := by
  intro y1 Q
  have ha_pos : 0 < p ka := hp_pos ka
  have ha_le : p ka ≤ pMax := hp_le ka
  have hsmall : ∀ i, T i < pMax ^ 4 → matLoad p y1 i = T i := by
    intro i hi
    have hrow : ∀ k, y1 i k = x i k := fun k => by simp [y1, finPhase1, hi]
    have hload : matLoad p y1 i = matLoad p x i := by
      unfold matLoad
      refine Finset.sum_congr rfl fun k _ => by rw [hrow k]
    rw [hload]
    exact hx.small_eq i hi
  have hbig_le : ∀ i, pMax ^ 4 ≤ T i → matLoad p y1 i ≤ T i := by
    intro i hi
    have hnot : ¬ T i < pMax ^ 4 := Nat.not_lt.mpr hi
    have hterm : ∀ k : Fin d, p k * y1 i k ≤ pMax * pMax := by
      intro k
      by_cases hk : k = ka
      · simp [y1, finPhase1, hnot, hk]
      · have hlt : x i k % p ka < p ka := Nat.mod_lt _ ha_pos
        have hle : y1 i k ≤ pMax := by
          simp only [y1, finPhase1, hnot, ↓reduceIte, hk]
          exact Nat.le_trans (Nat.le_of_lt hlt) ha_le
        exact Nat.mul_le_mul (hp_le k) hle
    have hload_le : matLoad p y1 i ≤ d * (pMax * pMax) := by
      unfold matLoad
      calc ∑ k : Fin d, p k * y1 i k
          ≤ ∑ _k : Fin d, pMax * pMax := Finset.sum_le_sum fun k _ => hterm k
        _ = d * (pMax * pMax) := by simp
    have hpow : d * (pMax * pMax) ≤ pMax ^ 4 := by
      have hpMax_pos : 1 ≤ pMax := Nat.lt_of_lt_of_le ha_pos ha_le
      calc d * (pMax * pMax)
          ≤ pMax * (pMax * pMax) := Nat.mul_le_mul_right _ hd_le
        _ ≤ pMax * (pMax * pMax) * pMax := Nat.le_mul_of_pos_right _ hpMax_pos
        _ = pMax ^ 4 := by ring
    exact hload_le.trans (hpow.trans hi)
  have hbig_mod : ∀ i, pMax ^ 4 ≤ T i → matLoad p y1 i ≡ T i [MOD p ka] := by
    intro i hi
    have hnot : ¬ T i < pMax ^ 4 := Nat.not_lt.mpr hi
    have hmod_x : matLoad p y1 i ≡ matLoad p x i [MOD p ka] := by
      unfold matLoad
      refine nat_modEq_sum Finset.univ fun k _ => ?_
      by_cases hk : k = ka
      · subst hk
        simp only [y1, finPhase1, hnot, ↓reduceIte, mul_zero]
        exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (p k) (x i k))).symm
      · simp only [y1, finPhase1, hnot, ↓reduceIte, hk]
        exact Nat.ModEq.mul_left (p k) (Nat.mod_modEq (x i k) (p ka))
    exact hmod_x.trans (hx.big_modEq i hi)
  have hbig_piv : ∀ i, pMax ^ 4 ≤ T i → y1 i ka = 0 := by
    intro i hi
    simp [y1, finPhase1, Nat.not_lt.mpr hi]
  have hcons_ne : ∀ k, k ≠ ka → (∑ i : Fin m, y1 i k) + p ka * Q k = ∑ i : Fin m, x i k := by
    intro k hk
    have hQ : p ka * Q k = ∑ i : Fin m with pMax ^ 4 ≤ T i, p ka * (x i k / p ka) := by
      simp only [Q, finPhase1Bundles, hk, ↓reduceIte, Finset.mul_sum]
    rw [hQ]
    have hsplit : ∀ f : Fin m → ℕ,
        ∑ i : Fin m, f i =
          (∑ i : Fin m with T i < pMax ^ 4, f i) +
            (∑ i : Fin m with pMax ^ 4 ≤ T i, f i) := by
      intro f
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin m => T i < pMax ^ 4)
          (Finset.univ.filter fun i : Fin m => pMax ^ 4 ≤ T i) := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        omega
      have hunion : (Finset.univ.filter fun i : Fin m => T i < pMax ^ 4) ∪
          (Finset.univ.filter fun i : Fin m => pMax ^ 4 ≤ T i) = Finset.univ := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        omega
      rw [← Finset.sum_union hdisj, hunion]
    rw [hsplit (fun i => y1 i k), hsplit (fun i => x i k), add_assoc]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp [y1, finPhase1, (Finset.mem_filter.mp hi).2]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hbig : pMax ^ 4 ≤ T i := (Finset.mem_filter.mp hi).2
      simp only [y1, finPhase1, Nat.not_lt.mpr hbig, ↓reduceIte, hk]
      rw [add_comm]
      exact Nat.div_add_mod (x i k) (p ka)
  have hcons_ka :
      (∑ i : Fin m, y1 i ka) + ∑ i : Fin m with pMax ^ 4 ≤ T i, x i ka =
        ∑ i : Fin m, x i ka := by
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin m => T i < pMax ^ 4)
        (Finset.univ.filter fun i : Fin m => pMax ^ 4 ≤ T i) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hunion : (Finset.univ.filter fun i : Fin m => T i < pMax ^ 4) ∪
        (Finset.univ.filter fun i : Fin m => pMax ^ 4 ≤ T i) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    have hsum_y : ∑ i : Fin m, y1 i ka = ∑ i : Fin m with T i < pMax ^ 4, x i ka := by
      let S := Finset.univ.filter fun i : Fin m => T i < pMax ^ 4
      let B := Finset.univ.filter fun i : Fin m => pMax ^ 4 ≤ T i
      have hsplit_y : ∑ i : Fin m, y1 i ka = (∑ i ∈ S, y1 i ka) + ∑ i ∈ B, y1 i ka := by
        rw [← Finset.sum_union hdisj, hunion]
      have hzero : ∑ i ∈ B, y1 i ka = 0 :=
        Finset.sum_eq_zero fun i hi => hbig_piv i (Finset.mem_filter.mp hi).2
      rw [hsplit_y, hzero, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [y1, finPhase1, (Finset.mem_filter.mp hi).2]
    rw [hsum_y, ← Finset.sum_union hdisj, hunion]
  exact ⟨hsmall, hbig_le, hbig_mod, hbig_piv, hcons_ne, hcons_ka⟩

/-- Invariant for one greedy pass `finPhase2Pass` over machines `0, …, r - 1`. -/
private theorem finPhase2Pass_invariants {d m : ℕ} {p : Fin d → ℕ} {pMax : ℕ} {T : Fin m → ℕ}
    {ka k : Fin d} (hk_ne : k ≠ ka) (ha_pos : 0 < p ka) (hpk_pos : 0 < p k)
    (qty : ℕ) (y : Fin m → Fin d → ℕ)
    (hsmall : ∀ i, T i < pMax ^ 4 → matLoad p y i = T i)
    (hbig_le : ∀ i, pMax ^ 4 ≤ T i → matLoad p y i ≤ T i)
    (hbig_mod : ∀ i, pMax ^ 4 ≤ T i → matLoad p y i ≡ T i [MOD p ka])
    (hbig_piv : ∀ i, pMax ^ 4 ≤ T i → y i ka = 0) :
    ∀ r ≤ m,
      let st := finPhase2Pass p pMax T (p ka) k r (qty, y)
      st.1 ≤ qty ∧
      (∀ i, T i < pMax ^ 4 → matLoad p st.2 i = T i) ∧
      (∀ i, pMax ^ 4 ≤ T i → matLoad p st.2 i ≤ T i) ∧
      (∀ i, pMax ^ 4 ≤ T i → matLoad p st.2 i ≡ T i [MOD p ka]) ∧
      (∀ i, pMax ^ 4 ≤ T i → st.2 i ka = 0) ∧
      (∀ k', k' ≠ k → ∀ i, st.2 i k' = y i k') ∧
      ((∑ i : Fin m, st.2 i k) + p ka * st.1 = (∑ i : Fin m, y i k) + p ka * qty) ∧
      (0 < st.1 → ∀ i : Fin m, i.val < r → pMax ^ 4 ≤ T i →
        T i - matLoad p st.2 i < p ka * p k)
  | 0, _ => by
    refine ⟨le_rfl, hsmall, hbig_le, hbig_mod, hbig_piv, fun _ _ _ => rfl, rfl, ?_⟩
    intro _ i hi
    omega
  | r + 1, hr => by
    have hr_lt : r < m := Nat.lt_of_succ_le hr
    have ih := finPhase2Pass_invariants hk_ne ha_pos hpk_pos qty y hsmall hbig_le hbig_mod
      hbig_piv r (Nat.le_of_lt hr_lt)
    rcases ih with ⟨hrem_le, hsm, hble, hbmod, hbpiv, hother, hcons, hsat⟩
    set st' := finPhase2Pass p pMax T (p ka) k r (qty, y)
    have hstep_eq :
        finPhase2Pass p pMax T (p ka) k (r + 1) (qty, y) =
          let i : Fin m := ⟨r, hr_lt⟩
          if T i < pMax ^ 4 then st'
          else
            let load := matLoad p st'.2 i
            let take := min st'.1 ((T i - load) / (p ka * p k))
            (st'.1 - take, fun i' k' =>
              if i' = i ∧ k' = k then st'.2 i' k' + p ka * take else st'.2 i' k') := by
      simp [finPhase2Pass, hr_lt, st']
    rw [hstep_eq]
    set i₀ : Fin m := ⟨r, hr_lt⟩
    by_cases hTi : T i₀ < pMax ^ 4
    · simp only [hTi, ↓reduceIte]
      refine ⟨hrem_le, hsm, hble, hbmod, hbpiv, hother, hcons, fun hpos i hi_lt hi_big => ?_⟩
      have hi_ne : i.val ≠ r := by
        intro heq
        have : i = i₀ := Fin.ext heq
        subst this
        omega
      exact hsat hpos i (by omega) hi_big
    · simp only [hTi, ↓reduceIte]
      have hi₀_big : pMax ^ 4 ≤ T i₀ := Nat.le_of_not_lt hTi
      set load₀ := matLoad p st'.2 i₀
      set bsz := p ka * p k
      have hbsz_pos : 0 < bsz := Nat.mul_pos ha_pos hpk_pos
      set take := min st'.1 ((T i₀ - load₀) / bsz)
      let y' : Fin m → Fin d → ℕ := fun i' k' =>
        if i' = i₀ ∧ k' = k then st'.2 i' k' + p ka * take else st'.2 i' k'
      have hload_eq : ∀ i : Fin m,
          matLoad p y' i =
            if i = i₀ then matLoad p st'.2 i + bsz * take else matLoad p st'.2 i := by
        intro i
        unfold matLoad
        by_cases hi : i = i₀
        · simp only [hi, ↓reduceIte]
          have hterm : ∀ k' : Fin d,
              p k' * y' i₀ k' = p k' * st'.2 i₀ k' + if k' = k then bsz * take else 0 := by
            intro k'
            by_cases hk' : k' = k
            · subst hk'
              simp only [y', and_self, ↓reduceIte, mul_add, bsz]
              ring
            · simp [y', hk']
          simp_rw [hterm]
          rw [Finset.sum_add_distrib]
          simp
        · simp only [hi, ↓reduceIte]
          refine Finset.sum_congr rfl fun k' _ => ?_
          simp [y', hi]
      have htake_bound : bsz * take ≤ T i₀ - load₀ := by
        calc bsz * take ≤ bsz * ((T i₀ - load₀) / bsz) :=
              Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
          _ ≤ T i₀ - load₀ := Nat.mul_div_le _ _
      have hrem'_le : st'.1 - take ≤ qty := (Nat.sub_le _ _).trans hrem_le
      have hsm' : ∀ i, T i < pMax ^ 4 → matLoad p y' i = T i := by
        intro i hi
        have hne : i ≠ i₀ := fun heq => by subst heq; exact hTi hi
        rw [hload_eq i]
        simp only [hne, ↓reduceIte]
        exact hsm i hi
      have hble' : ∀ i, pMax ^ 4 ≤ T i → matLoad p y' i ≤ T i := by
        intro i hi
        rw [hload_eq i]
        split_ifs with heq
        · subst heq
          have hle0 : load₀ ≤ T i₀ := hble i₀ hi
          dsimp only [load₀] at htake_bound hle0
          omega
        · exact hble i hi
      have hbmod' : ∀ i, pMax ^ 4 ≤ T i → matLoad p y' i ≡ T i [MOD p ka] := by
        intro i hi
        rw [hload_eq i]
        split_ifs with heq
        · subst heq
          have hdvd : p ka ∣ bsz * take := by
            refine ⟨p k * take, ?_⟩
            dsimp only [bsz]
            ring
          have h0 : bsz * take ≡ 0 [MOD p ka] := Nat.modEq_zero_iff_dvd.mpr hdvd
          have hadd := Nat.ModEq.add (hbmod i₀ hi) h0
          simpa using hadd
        · exact hbmod i hi
      have hbpiv' : ∀ i, pMax ^ 4 ≤ T i → y' i ka = 0 := by
        intro i hi
        have hne : ¬ (i = i₀ ∧ ka = k) := fun h => hk_ne h.2.symm
        simp only [y', hne, ↓reduceIte]
        exact hbpiv i hi
      have hother' : ∀ k', k' ≠ k → ∀ i, y' i k' = y i k' := by
        intro k' hk' i
        have hne : ¬ (i = i₀ ∧ k' = k) := fun h => hk' h.2
        simp only [y', hne, ↓reduceIte]
        exact hother k' hk' i
      have hcons' : (∑ i : Fin m, y' i k) + p ka * (st'.1 - take) =
          (∑ i : Fin m, y i k) + p ka * qty := by
        have hsum_y' : ∑ i : Fin m, y' i k = (∑ i : Fin m, st'.2 i k) + p ka * take := by
          have hterm : ∀ i : Fin m,
              y' i k = st'.2 i k + if i = i₀ then p ka * take else 0 := by
            intro i
            by_cases hi : i = i₀
            · subst hi; simp [y']
            · simp [y', hi]
          simp_rw [hterm]
          rw [Finset.sum_add_distrib]
          simp
        rw [hsum_y']
        have htle : take ≤ st'.1 := Nat.min_le_left _ _
        have hmul_sub : p ka * take + p ka * (st'.1 - take) = p ka * st'.1 := by
          rw [← Nat.mul_add, Nat.add_sub_of_le htle]
        omega
      have hsat' : 0 < st'.1 - take → ∀ i : Fin m, i.val < r + 1 → pMax ^ 4 ≤ T i →
          T i - matLoad p y' i < bsz := by
        intro hpos i hi_lt hi_big
        have htake_lt : take < st'.1 := by omega
        have htake_eq : take = (T i₀ - load₀) / bsz := by
          dsimp only [take] at htake_lt ⊢
          omega
        by_cases hi : i = i₀
        · subst hi
          rw [hload_eq i₀]
          simp only [↓reduceIte]
          have hle0 : load₀ ≤ T i₀ := hble i₀ hi_big
          have hdiv_mod := Nat.div_add_mod (T i₀ - load₀) bsz
          have hmod_lt : (T i₀ - load₀) % bsz < bsz := Nat.mod_lt _ hbsz_pos
          dsimp only [load₀] at htake_eq hdiv_mod hmod_lt hle0 ⊢
          rw [htake_eq]
          omega
        · have hi_lt' : i.val < r := by
            have : i.val ≠ r := fun heq => hi (Fin.ext heq)
            omega
          rw [hload_eq i]
          simp only [hi, ↓reduceIte]
          exact hsat (Nat.lt_of_lt_of_le hpos (Nat.sub_le _ _)) i hi_lt' hi_big
      exact ⟨hrem'_le, hsm', hble', hbmod', hbpiv', hother', by simpa [y'] using hcons', hsat'⟩

private theorem finPhase2Loop_invariants {d m : ℕ} {p : Fin d → ℕ} {pMax : ℕ} {T : Fin m → ℕ}
    {ka : Fin d} {x : Fin m → Fin d → ℕ}
    (hp_pos : ∀ k, 0 < p k) (hp_le : ∀ k, p k ≤ pMax) (hd_le : d ≤ pMax)
    (hx : IsModIPMatrix p pMax T ka x) :
    let y1 := finPhase1 p pMax T ka x
    let Q := finPhase1Bundles p pMax T ka x
    ∀ r ≤ d,
      let y := finPhase2Loop p pMax T ka Q r y1
      (∀ i, T i < pMax ^ 4 → matLoad p y i = T i) ∧
      (∀ i, pMax ^ 4 ≤ T i → matLoad p y i ≤ T i) ∧
      (∀ i, pMax ^ 4 ≤ T i → matLoad p y i ≡ T i [MOD p ka]) ∧
      (∀ i, pMax ^ 4 ≤ T i → y i ka = 0) ∧
      (∀ k : Fin d, k ≠ ka → k.val < r → ∑ i : Fin m, y i k = ∑ i : Fin m, x i k) ∧
      (∀ k : Fin d, k ≠ ka → r ≤ k.val → ∀ i, y i k = y1 i k) ∧
      (∀ i, y i ka = y1 i ka) := by
  intro y1 Q
  obtain ⟨h1_sm, h1_ble, h1_bmod, h1_bpiv, h1_cons_ne, h1_cons_ka⟩ :=
    finPhase1_invariants hp_pos hp_le hd_le hx
  intro r hr
  induction r with
  | zero =>
    refine ⟨h1_sm, h1_ble, h1_bmod, h1_bpiv, fun k _ hk => by omega,
      fun _ _ _ _ => rfl, fun _ => rfl⟩
  | succ r ih =>
    have hr_lt : r < d := Nat.lt_of_succ_le hr
    obtain ⟨hsm, hble, hbmod, hbpiv, hdone, htodo, hka⟩ := ih (Nat.le_of_lt hr_lt)
    set y := finPhase2Loop p pMax T ka Q r y1
    set k₀ : Fin d := ⟨r, hr_lt⟩
    have hloop_eq :
        finPhase2Loop p pMax T ka Q (r + 1) y1 =
          if k₀ = ka then y else (finPhase2Pass p pMax T (p ka) k₀ m (Q k₀, y)).2 := by
      simp [finPhase2Loop, hr_lt, y, k₀]
    rw [hloop_eq]
    by_cases hk₀ : k₀ = ka
    · simp only [hk₀, ↓reduceIte]
      refine ⟨hsm, hble, hbmod, hbpiv, fun k hkne hklt => ?_, fun k hkne hkle => ?_, hka⟩
      · have : k.val ≠ r := fun heq => hkne (by rw [← hk₀]; exact Fin.ext heq)
        exact hdone k hkne (by omega)
      · exact htodo k hkne (by omega)
    · simp only [hk₀, ↓reduceIte]
      have hpass := finPhase2Pass_invariants hk₀ (hp_pos ka) (hp_pos k₀) (Q k₀) y
        hsm hble hbmod hbpiv m le_rfl
      rcases hpass with ⟨hrem_le', hsm', hble', hbmod', hbpiv', hother', hcons', hsat'⟩
      set st := finPhase2Pass p pMax T (p ka) k₀ m (Q k₀, y)
      have hrem_zero : st.1 = 0 := by
        by_contra hne
        have hpos : 0 < st.1 := Nat.pos_of_ne_zero hne
        have hall_small_slack : ∀ i : Fin m, pMax ^ 4 ≤ T i →
            T i - matLoad p st.2 i < pMax ^ 2 := by
          intro i hi_big
          have hlt := hsat' hpos i i.isLt hi_big
          have hab : p ka * p k₀ ≤ pMax ^ 2 := by
            rw [sq]
            exact Nat.mul_le_mul (hp_le ka) (hp_le k₀)
          omega
        -- Compare total slack on big machines with pivot lower bound (Lemma `lem:bundles`)
        have hcol_le : ∀ k : Fin d, k ≠ ka → ∑ i : Fin m, st.2 i k ≤ ∑ i : Fin m, x i k := by
          intro k hkne
          by_cases hk : k = k₀
          · rw [hk]
            have hy_eq : ∑ i : Fin m, y i k₀ = ∑ i : Fin m, y1 i k₀ :=
              Finset.sum_congr rfl fun i _ => htodo k₀ hk₀ le_rfl i
            have h1 : (∑ i : Fin m, y1 i k₀) + p ka * Q k₀ = ∑ i : Fin m, x i k₀ :=
              h1_cons_ne k₀ hk₀
            omega
          · have heq : ∑ i : Fin m, st.2 i k = ∑ i : Fin m, y i k :=
              Finset.sum_congr rfl fun i _ => hother' k hk i
            rw [heq]
            by_cases hlt : k.val < r
            · exact le_of_eq (hdone k hkne hlt)
            · have hy_eq : ∑ i : Fin m, y i k = ∑ i : Fin m, y1 i k :=
                Finset.sum_congr rfl fun i _ => htodo k hkne (Nat.le_of_not_lt hlt) i
              have h1 : (∑ i : Fin m, y1 i k) + p ka * Q k = ∑ i : Fin m, x i k :=
                h1_cons_ne k hkne
              omega
        have hka_eq : ∑ i : Fin m, st.2 i ka = ∑ i : Fin m, y1 i ka :=
          Finset.sum_congr rfl fun i _ => (hother' ka (Ne.symm hk₀) i).trans (hka i)
        have htot_le :
            (∑ i : Fin m, matLoad p st.2 i) +
              p ka * (∑ i : Fin m with pMax ^ 4 ≤ T i, x i ka) ≤
              ∑ i : Fin m, T i := by
          rw [sum_matLoad, ← hx.total_eq]
          have hsplit_st := Finset.add_sum_erase Finset.univ
            (fun k : Fin d => p k * ∑ i : Fin m, st.2 i k) (Finset.mem_univ ka)
          have hsplit_x := Finset.add_sum_erase Finset.univ
            (fun k : Fin d => p k * ∑ i : Fin m, x i k) (Finset.mem_univ ka)
          rw [← hsplit_st, ← hsplit_x]
          have hrest :
              ∑ k ∈ Finset.univ.erase ka, p k * ∑ i : Fin m, st.2 i k ≤
                ∑ k ∈ Finset.univ.erase ka, p k * ∑ i : Fin m, x i k :=
            Finset.sum_le_sum fun k hk =>
              Nat.mul_le_mul_left _ (hcol_le k (Finset.mem_erase.mp hk).1)
          have hpiv_eq :
              p ka * (∑ i : Fin m, st.2 i ka) +
                p ka * (∑ i : Fin m with pMax ^ 4 ≤ T i, x i ka) =
                p ka * (∑ i : Fin m, x i ka) := by
            rw [hka_eq, ← Nat.mul_add, h1_cons_ka]
          omega
        let B := Finset.univ.filter fun i : Fin m => pMax ^ 4 ≤ T i
        let S := Finset.univ.filter fun i : Fin m => T i < pMax ^ 4
        have hdisj : Disjoint S B := by
          rw [Finset.disjoint_left]
          intro i h1 h2
          have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp h2).2
          omega
        have hunion : S ∪ B = Finset.univ := by
          ext i
          simp only [Finset.mem_union, S, B, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          omega
        have hbig_slack_ge :
            pMax ^ 2 * B.card ≤ ∑ i ∈ B, (T i - matLoad p st.2 i) := by
          have hsm_sum : ∑ i ∈ S, matLoad p st.2 i = ∑ i ∈ S, T i :=
            Finset.sum_congr rfl fun i hi => hsm' i (Finset.mem_filter.mp hi).2
          have htot_st : ∑ i : Fin m, matLoad p st.2 i =
              (∑ i ∈ S, matLoad p st.2 i) + ∑ i ∈ B, matLoad p st.2 i := by
            rw [← hunion, Finset.sum_union hdisj]
          have htot_T : ∑ i : Fin m, T i = (∑ i ∈ S, T i) + ∑ i ∈ B, T i := by
            rw [← hunion, Finset.sum_union hdisj]
          have hdiff : ∑ i ∈ B, (T i - matLoad p st.2 i) + ∑ i ∈ B, matLoad p st.2 i =
              ∑ i ∈ B, T i := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i hi =>
              Nat.sub_add_cancel (hble' i (Finset.mem_filter.mp hi).2)
          have hpiv_bound : pMax ^ 2 * B.card ≤
              p ka * (∑ i ∈ B, x i ka) := by
            calc pMax ^ 2 * B.card
                ≤ 1 * ∑ i ∈ B, x i ka := by rw [one_mul]; exact hx.pivot_ge
              _ ≤ p ka * ∑ i ∈ B, x i ka := Nat.mul_le_mul_right _ (hp_pos ka)
          have htot_le' : (∑ i : Fin m, matLoad p st.2 i) + p ka * (∑ i ∈ B, x i ka) ≤
              ∑ i : Fin m, T i := htot_le
          omega
        rcases B.eq_empty_or_nonempty with hBe | hBne
        · have hQ0 : Q k₀ = 0 := by
            simp only [Q, finPhase1Bundles, hk₀, ↓reduceIte]
            change ∑ i ∈ B, x i k₀ / p ka = 0
            rw [hBe, Finset.sum_empty]
          have : st.1 ≤ Q k₀ := hrem_le'
          omega
        · have hbig_slack_lt : ∑ i ∈ B, (T i - matLoad p st.2 i) < pMax ^ 2 * B.card := by
            calc ∑ i ∈ B, (T i - matLoad p st.2 i)
                < ∑ _i ∈ B, pMax ^ 2 :=
                  Finset.sum_lt_sum_of_nonempty hBne fun i hi =>
                    hall_small_slack i (Finset.mem_filter.mp hi).2
              _ = B.card * pMax ^ 2 := by simp
              _ = pMax ^ 2 * B.card := mul_comm _ _
          omega
      refine ⟨hsm', hble', hbmod', hbpiv', ?_, ?_, ?_⟩
      · intro k hkne hklt
        by_cases hk : k = k₀
        · rw [hk]
          have hy_eq : ∑ i : Fin m, y i k₀ = ∑ i : Fin m, y1 i k₀ :=
            Finset.sum_congr rfl fun i _ => htodo k₀ hk₀ le_rfl i
          rw [hrem_zero, mul_zero, add_zero, hy_eq] at hcons'
          rw [hcons', h1_cons_ne k₀ hk₀]
        · have heq : ∑ i : Fin m, st.2 i k = ∑ i : Fin m, y i k :=
            Finset.sum_congr rfl fun i _ => hother' k hk i
          rw [heq]
          have hne_val : k.val ≠ r := fun hval => hk (Fin.ext hval)
          exact hdone k hkne (by omega)
      · intro k hkne hkle i
        have hk : k ≠ k₀ := fun heq => by
          have : k.val = r := congrArg Fin.val heq
          omega
        rw [hother' k hk i]
        exact htodo k hkne (by omega) i
      · intro i
        rw [hother' ka (Ne.symm hk₀) i, hka i]

/-- **Multiplicity-level Phase I–II–III Soundness (`main.tex:283-372`, `630-635`)**:
Given a multiplicity matrix `x` feasible for `mod-IP(p ka)`, `finModIPToPartitionMatrix` produces
a multiplicity matrix `z` preserving all job-type counts (`∑_i z i k = ∑_i x i k`) and achieving
every machine's exact target load (`matLoad p z i = T i`). -/
theorem finModIPToPartitionMatrix_correct {d m : ℕ} {p : Fin d → ℕ} {pMax : ℕ} {T : Fin m → ℕ}
    {ka : Fin d} {x : Fin m → Fin d → ℕ}
    (hp_pos : ∀ k, 0 < p k) (hp_le : ∀ k, p k ≤ pMax) (hd_le : d ≤ pMax)
    (hx : IsModIPMatrix p pMax T ka x) :
    let z := finModIPToPartitionMatrix p pMax T ka x
    (∀ k : Fin d, ∑ i : Fin m, z i k = ∑ i : Fin m, x i k) ∧
    (∀ i : Fin m, matLoad p z i = T i) := by
  intro z
  set y1 := finPhase1 p pMax T ka x
  set Q := finPhase1Bundles p pMax T ka x
  set y2 := finPhase2Loop p pMax T ka Q d y1
  obtain ⟨hsm, hble, hbmod, hbpiv, hdone, _, hka⟩ :=
    finPhase2Loop_invariants hp_pos hp_le hd_le hx d le_rfl
  have hload_z : ∀ i : Fin m, matLoad p z i = T i := by
    intro i
    by_cases hTi : T i < pMax ^ 4
    · have hrow : ∀ k, z i k = y2 i k := fun k => by
        simp [z, finModIPToPartitionMatrix, finPhase3, hTi, y2, y1, Q]
      have hl : matLoad p z i = matLoad p y2 i :=
        Finset.sum_congr rfl fun k _ => by rw [hrow k]
      rw [hl]
      exact hsm i hTi
    · have hi_big : pMax ^ 4 ≤ T i := Nat.le_of_not_lt hTi
      have hterm : ∀ k : Fin d,
          p k * z i k = p k * y2 i k +
            if k = ka then p ka * ((T i - matLoad p y2 i) / p ka) else 0 := by
        intro k
        by_cases hk : k = ka
        · subst hk
          have h0 : y2 i k = 0 := hbpiv i hi_big
          simp only [z, finModIPToPartitionMatrix, finPhase3, hTi, ↓reduceIte, y2, y1, Q, h0,
            mul_zero, zero_add]
        · simp [z, finModIPToPartitionMatrix, finPhase3, hTi, hk, y2, y1, Q]
      have hsum_z : matLoad p z i = matLoad p y2 i + p ka * ((T i - matLoad p y2 i) / p ka) := by
        unfold matLoad
        simp_rw [hterm]
        rw [Finset.sum_add_distrib]
        simp [matLoad]
      rw [hsum_z]
      have hdvd : p ka ∣ (T i - matLoad p y2 i) :=
        (Nat.modEq_iff_dvd' (hble i hi_big)).mp (hbmod i hi_big)
      rw [Nat.mul_div_cancel' hdvd, Nat.add_sub_of_le (hble i hi_big)]
  have hcons_ne : ∀ k : Fin d, k ≠ ka → ∑ i : Fin m, z i k = ∑ i : Fin m, x i k := by
    intro k hk
    have hrow : ∀ i, z i k = y2 i k := fun i => by
      by_cases hTi : T i < pMax ^ 4 <;>
        simp [z, finModIPToPartitionMatrix, finPhase3, hTi, hk, y2, y1, Q]
    simp_rw [hrow]
    exact hdone k hk k.isLt
  have hcons_ka : ∑ i : Fin m, z i ka = ∑ i : Fin m, x i ka := by
    have htot_z : ∑ k : Fin d, p k * (∑ i : Fin m, z i k) = ∑ i : Fin m, T i := by
      rw [← sum_matLoad]
      exact Finset.sum_congr rfl fun i _ => hload_z i
    have htot_eq : ∑ k : Fin d, p k * (∑ i : Fin m, z i k) =
        ∑ k : Fin d, p k * (∑ i : Fin m, x i k) := htot_z.trans hx.total_eq.symm
    have hsp_z := Finset.add_sum_erase Finset.univ
      (fun k : Fin d => p k * ∑ i : Fin m, z i k) (Finset.mem_univ ka)
    have hsp_x := Finset.add_sum_erase Finset.univ
      (fun k : Fin d => p k * ∑ i : Fin m, x i k) (Finset.mem_univ ka)
    have hrest :
        ∑ k ∈ Finset.univ.erase ka, p k * ∑ i : Fin m, z i k =
          ∑ k ∈ Finset.univ.erase ka, p k * ∑ i : Fin m, x i k :=
      Finset.sum_congr rfl fun k hk => by rw [hcons_ne k (Finset.mem_erase.mp hk).1]
    have hmul_eq : p ka * (∑ i : Fin m, z i ka) = p ka * (∑ i : Fin m, x i ka) := by
      omega
    exact Nat.eq_of_mul_eq_mul_left (hp_pos ka) hmul_eq
  refine ⟨fun k => ?_, hload_z⟩
  by_cases hk : k = ka
  · subst hk; exact hcons_ka
  · exact hcons_ne k hk

end FinMatrixPhases

/-! ### 4. Theorem 5 (`main.tex:363-372`) and Pivot Existence Lemma (`main.tex:517-544`) -/

/-- Distribute a finite set of jobs `S` among machines `Fin m` according to counts `cnt : Fin m → ℕ`
whose sum equals `S.card`. -/
private theorem exists_assign_with_counts {α : Type*} {m : ℕ}
    (S : Finset α) (cnt : Fin m → ℕ) (hsum : ∑ i : Fin m, cnt i = S.card) :
    ∃ f : S → Fin m, ∀ i : Fin m, (Finset.univ.filter fun j : S => f j = i).card = cnt i := by
  classical
  -- Map each element of `S` via its rank in `S.toList` into cumulative count buckets.
  let pref : ℕ → ℕ := fun r => ∑ i : Fin m with i.val < r, cnt i
  have hpref_zero : pref 0 = 0 := by simp [pref]
  have hpref_succ : ∀ r (hr : r < m), pref (r + 1) = pref r + cnt ⟨r, hr⟩ := by
    intro r hr
    unfold pref
    have hset : (Finset.univ.filter fun i : Fin m => i.val < r + 1) =
        insert ⟨r, hr⟩ (Finset.univ.filter fun i : Fin m => i.val < r) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨r, hr⟩ : Fin m) ∉ Finset.univ.filter (fun i : Fin m => i.val < r) := by
      simp
    rw [hset, Finset.sum_insert hnot, add_comm]
  have hpref_m : pref m = S.card := by
    rw [← hsum]
    unfold pref
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp
  have hpref_mono : Monotone pref := by
    intro a b hab
    unfold pref
    exact Finset.sum_le_sum_of_subset fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hab⟩
  have hbucket : ∀ t < S.card, ∃ i : Fin m, pref i.val ≤ t ∧ t < pref (i.val + 1) := by
    intro t ht
    have hex : ∃ r, t < pref r := ⟨m, hpref_m.symm ▸ ht⟩
    let r₀ := Nat.find hex
    have hr₀_gt : t < pref r₀ := Nat.find_spec hex
    have hr₀_pos : 0 < r₀ := by
      by_contra h0
      have : r₀ = 0 := by omega
      rw [this, hpref_zero] at hr₀_gt
      omega
    have hr₀_le : r₀ ≤ m := Nat.find_min' hex (hpref_m.symm ▸ ht)
    have hlt_m : r₀ - 1 < m := by omega
    have hprev_le : pref (r₀ - 1) ≤ t := by
      have hnot := Nat.find_min hex (show r₀ - 1 < r₀ by omega)
      exact Nat.le_of_not_lt hnot
    refine ⟨⟨r₀ - 1, hlt_m⟩, hprev_le, ?_⟩
    simpa [Nat.sub_add_cancel hr₀_pos] using hr₀_gt
  have hbucket_unique : ∀ t (i₁ i₂ : Fin m),
      pref i₁.val ≤ t → t < pref (i₁.val + 1) →
      pref i₂.val ≤ t → t < pref (i₂.val + 1) → i₁ = i₂ := by
    intro t i₁ i₂ h1l h1u h2l h2u
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have : pref (i₁.val + 1) ≤ pref i₂.val := hpref_mono hlt
      omega
    · have : pref (i₂.val + 1) ≤ pref i₁.val := hpref_mono hgt
      omega
  let e : S ≃ Fin S.card := S.equivFin
  choose g hgl hgu using hbucket
  refine ⟨fun j => g (e j).val (e j).isLt, fun i => ?_⟩
  have hbij : (Finset.univ.filter fun j : S => g (e j).val (e j).isLt = i).card =
      (Finset.Ico (pref i.val) (pref (i.val + 1))).card := by
    refine Finset.card_bij (fun j _ => (e j).val) ?_ ?_ ?_
    · intro j hj
      have hgi : g (e j).val (e j).isLt = i := (Finset.mem_filter.mp hj).2
      refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
      · rw [← hgi]; exact hgl _ _
      · rw [← hgi]; exact hgu _ _
    · intro j₁ _ j₂ _ hval
      exact e.injective (Fin.ext hval)
    · intro t ht
      rcases Finset.mem_Ico.mp ht with ⟨htl, htu⟩
      have ht_card : t < S.card :=
        lt_of_lt_of_le htu ((hpref_mono i.isLt).trans_eq hpref_m)
      refine ⟨e.symm ⟨t, ht_card⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simp only [Equiv.apply_symm_apply]
        exact hbucket_unique t _ i (hgl t ht_card) (hgu t ht_card) htl htu
      · simp
  rw [hbij, Nat.card_Ico, hpref_succ i.val i.isLt]
  simp only [Fin.eta]
  omega

/-- **Theorem (`main.tex:363-372`)**: Given a feasible solution `σ₀` to `mod-IP(a)` for any
pivot `a ∈ {p_1, …, p_n}`, the Phase I–II–III procedure constructs a feasible solution to
Multiway Partitioning. -/
theorem theorem_modIP_to_partition (I : MultiwayPartitionInstance) {a : ℕ}
    (ha : a ∈ I.distinctSizes) {σ₀ : Fin I.n → Fin I.m} (hσ₀ : I.IsModIPSolution a σ₀) :
    I.IsFeasible := by
  classical
  let D := I.distinctSizes
  let eD : Fin D.card ≃ D := D.equivFin.symm
  let pD : Fin D.card → ℕ := fun k => (eD k).val
  have hpD_inj : Function.Injective pD := fun k₁ k₂ h =>
    eD.injective (Subtype.ext h)
  have hpD_pos : ∀ k : Fin D.card, 0 < pD k := by
    intro k
    obtain ⟨j, hj⟩ := I.mem_distinctSizes.mp (eD k).2
    dsimp only [pD]
    rw [← hj]
    exact I.hp j
  have hpD_le : ∀ k : Fin D.card, pD k ≤ I.pMax := by
    intro k
    obtain ⟨j, hj⟩ := I.mem_distinctSizes.mp (eD k).2
    dsimp only [pD]
    rw [← hj]
    exact I.le_pMax j
  let ka : Fin D.card := eD.symm ⟨a, ha⟩
  have hpD_ka : pD ka = a := by simp [pD, ka]
  let typeOf : Fin I.n → Fin D.card := fun j =>
    eD.symm ⟨I.p j, I.mem_distinctSizes.mpr ⟨j, rfl⟩⟩
  have hpD_typeOf : ∀ j : Fin I.n, pD (typeOf j) = I.p j := by
    intro j
    simp [pD, typeOf]
  let x : Fin I.m → Fin D.card → ℕ := fun i k =>
    (Finset.univ.filter fun j : Fin I.n => σ₀ j = i ∧ typeOf j = k).card
  have hcol_sum : ∀ k : Fin D.card,
      ∑ i : Fin I.m, x i k = (Finset.univ.filter fun j : Fin I.n => typeOf j = k).card := by
    intro k
    unfold x
    have hcard : ∀ i : Fin I.m,
        (Finset.univ.filter fun j : Fin I.n => σ₀ j = i ∧ typeOf j = k).card =
          ∑ j : Fin I.n with typeOf j = k, if σ₀ j = i then 1 else 0 := by
      intro i
      rw [Finset.sum_boole, Finset.filter_filter]
      congr 1
      ext j
      simp [and_comm]
    simp_rw [hcard]
    rw [Finset.sum_comm]
    simp
  have hmatLoad_eq : ∀ i : Fin I.m, matLoad pD x i = I.load σ₀ i := by
    intro i
    rw [I.load_eq_sum σ₀ i]
    unfold matLoad
    calc ∑ k : Fin D.card, pD k * x i k
        = ∑ k : Fin D.card, ∑ j : Fin I.n with σ₀ j = i ∧ typeOf j = k, I.p j := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hconst : ∑ j : Fin I.n with σ₀ j = i ∧ typeOf j = k, I.p j =
              ∑ _j : Fin I.n with σ₀ _j = i ∧ typeOf _j = k, pD k := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [← hpD_typeOf j, (Finset.mem_filter.mp hj).2.2]
          rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ k : Fin D.card, ∑ j ∈ (Finset.univ.filter fun j => σ₀ j = i).filter
            (fun j => typeOf j = k), I.p j := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.filter_filter]
      _ = ∑ j : Fin I.n with σ₀ j = i, I.p j :=
          Finset.sum_fiberwise (Finset.univ.filter fun j => σ₀ j = i) typeOf I.p
  have hx_modIP : IsModIPMatrix pD I.pMax I.T ka x := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← sum_matLoad]
      simp_rw [hmatLoad_eq]
      rw [I.sum_load σ₀, I.hsum]
    · intro i hi
      rw [hmatLoad_eq i]
      exact hσ₀.small_eq i (I.mem_smallMachines.mpr hi)
    · intro i hi
      rw [hmatLoad_eq i, hpD_ka]
      exact hσ₀.big_modEq i (I.mem_bigMachines.mpr hi)
    · have hsum_piv : ∑ i : Fin I.m with I.pMax ^ 4 ≤ I.T i, x i ka = I.bigPivotCount a σ₀ := by
        rw [I.bigPivotCount_eq_card a σ₀, I.bigMachines_eq_filter]
        unfold x
        have h1 : ∀ i : Fin I.m,
            (Finset.univ.filter fun j : Fin I.n => σ₀ j = i ∧ typeOf j = ka).card =
              ∑ j : Fin I.n with I.p j = a, if σ₀ j = i then 1 else 0 := by
          intro i
          rw [Finset.sum_boole, Finset.filter_filter]
          congr 1
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨by rw [← hpD_typeOf j, h2, hpD_ka], h1⟩
          · rintro ⟨h1, h2⟩
            exact ⟨h2, hpD_inj (by rw [hpD_typeOf j, hpD_ka, h1])⟩
        simp_rw [h1]
        rw [Finset.sum_comm]
        have hinner : ∀ j : Fin I.n,
            (∑ i : Fin I.m with I.pMax ^ 4 ≤ I.T i, if σ₀ j = i then 1 else 0) =
              if I.pMax ^ 4 ≤ I.T (σ₀ j) then 1 else 0 := by
          intro j
          rw [Finset.sum_ite_eq]
          simp
        simp_rw [hinner]
        rw [Finset.sum_boole, Finset.filter_filter]
        simp
      rw [hsum_piv, ← I.bigMachines_eq_filter]
      exact hσ₀.pivot_ge
  let z := finModIPToPartitionMatrix pD I.pMax I.T ka x
  have hD_le : D.card ≤ I.pMax := I.card_distinctSizes ▸ I.numDistinct_le_pMax
  obtain ⟨hz_cons, hz_load⟩ :=
    finModIPToPartitionMatrix_correct hpD_pos hpD_le hD_le hx_modIP
  -- Lift multiplicity matrix `z` back to an explicit job-to-machine assignment `σ`
  have hassign_type : ∀ k : Fin D.card,
      ∃ f : {j : Fin I.n // typeOf j = k} → Fin I.m,
        ∀ i : Fin I.m,
          (Finset.univ.filter fun j : {j : Fin I.n // typeOf j = k} => f j = i).card = z i k := by
    intro k
    let Sk : Finset (Fin I.n) := Finset.univ.filter fun j => typeOf j = k
    have hsum_k : ∑ i : Fin I.m, z i k = Sk.card := by
      rw [hz_cons k, hcol_sum k]
    obtain ⟨fk, hfk⟩ := exists_assign_with_counts Sk (fun i => z i k) hsum_k
    let eSk : {j : Fin I.n // typeOf j = k} ≃ Sk :=
      Equiv.subtypeEquivRight fun j => by simp [Sk]
    refine ⟨fun j => fk (eSk j), fun i => ?_⟩
    rw [← hfk i]
    refine Finset.card_bij (fun j _ => eSk j) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · intro j₁ _ j₂ _ h
      exact eSk.injective h
    · intro j hj
      refine ⟨eSk.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eSk.apply_symm_apply j⟩
      simpa using (Finset.mem_filter.mp hj).2
  choose fk hfk using hassign_type
  let σ : Fin I.n → Fin I.m := fun j => fk (typeOf j) ⟨j, rfl⟩
  rw [I.isFeasible_iff]
  refine ⟨σ, (I.isFeasiblePartition_iff σ).mpr fun i => ?_⟩
  rw [← hz_load i, I.load_eq_sum σ i]
  unfold matLoad
  calc ∑ j : Fin I.n with σ j = i, I.p j
      = ∑ k : Fin D.card, ∑ j ∈ (Finset.univ.filter fun j => σ j = i).filter
          (fun j => typeOf j = k), I.p j :=
        (Finset.sum_fiberwise (Finset.univ.filter fun j => σ j = i) typeOf I.p).symm
    _ = ∑ k : Fin D.card, pD k * z i k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hconst : ∑ j ∈ (Finset.univ.filter fun j => σ j = i).filter
            (fun j => typeOf j = k), I.p j =
            ((Finset.univ.filter fun j => σ j = i).filter (fun j => typeOf j = k)).card * pD k := by
          calc ∑ j ∈ (Finset.univ.filter fun j => σ j = i).filter
                (fun j => typeOf j = k), I.p j
              = ∑ _j ∈ (Finset.univ.filter fun j => σ j = i).filter
                  (fun j => typeOf j = k), pD k := by
                refine Finset.sum_congr rfl fun j hj => ?_
                rw [← hpD_typeOf j, (Finset.mem_filter.mp hj).2]
            _ = _ := by simp
        rw [hconst, mul_comm]
        congr 1
        rw [← hfk k i]
        refine Finset.card_bij
          (fun j hj => (⟨j, (Finset.mem_filter.mp hj).2⟩ : {j : Fin I.n // typeOf j = k}))
          ?_ ?_ ?_
        · intro j hj
          have hσj : σ j = i := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
          have htk : typeOf j = k := (Finset.mem_filter.mp hj).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          cases htk
          exact hσj
        · intro j₁ _ j₂ _ h
          exact congrArg Subtype.val h
        · intro j hj
          have hfj : fk k j = i := (Finset.mem_filter.mp hj).2
          refine ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, j.2⟩,
            Subtype.ext rfl⟩
          change fk (typeOf j.1) ⟨j.1, rfl⟩ = i
          cases j with
          | mk jv hjv =>
            cases hjv
            exact hfj

/-- **Pivot Existence Lemma (`main.tex:517-544`)**: Given any feasible instance of Multiway
Partitioning, there exists a pivot `a ∈ {p_1, …, p_n}` such that `mod-IP(a)` is feasible. -/
theorem lemma_exists_pivot_modIP (I : MultiwayPartitionInstance) (hfeas : I.IsFeasible) :
    ∃ a ∈ I.distinctSizes, I.IsModIPFeasible a := by
  obtain ⟨σ, hσ⟩ := I.isFeasible_iff.mp hfeas
  have hσ_load : ∀ i : Fin I.m, I.load σ i = I.T i := (I.isFeasiblePartition_iff σ).mp hσ
  have hbig_jobs_ge : ∀ i ∈ I.bigMachines,
      I.pMax ^ 3 ≤ (Finset.univ.filter fun j : Fin I.n => σ j = i).card := by
    intro i hiB
    have hTi : I.pMax ^ 4 ≤ I.T i := I.mem_bigMachines.mp hiB
    have hload : I.T i ≤ I.pMax * (Finset.univ.filter fun j : Fin I.n => σ j = i).card := by
      rw [← hσ_load i, I.load_eq_sum σ i]
      calc ∑ j : Fin I.n with σ j = i, I.p j
          ≤ ∑ _j : Fin I.n with σ _j = i, I.pMax :=
            Finset.sum_le_sum fun j _ => I.le_pMax j
        _ = (Finset.univ.filter fun j : Fin I.n => σ j = i).card * I.pMax := by simp
        _ = I.pMax * _ := mul_comm _ _
    have hmul : I.pMax * I.pMax ^ 3 ≤
        I.pMax * (Finset.univ.filter fun j : Fin I.n => σ j = i).card := by
      calc I.pMax * I.pMax ^ 3 = I.pMax ^ 4 := by ring
        _ ≤ I.T i := hTi
        _ ≤ I.pMax * _ := hload
    exact Nat.le_of_mul_le_mul_left hmul I.pMax_pos
  have htot_big_jobs :
      I.pMax ^ 3 * I.bigMachines.card ≤
        (Finset.univ.filter fun j : Fin I.n => σ j ∈ I.bigMachines).card := by
    have hsum_card :
        ∑ i ∈ I.bigMachines, (Finset.univ.filter fun j : Fin I.n => σ j = i).card =
          (Finset.univ.filter fun j : Fin I.n => σ j ∈ I.bigMachines).card := by
      have h1 : ∀ i : Fin I.m,
          (Finset.univ.filter fun j : Fin I.n => σ j = i).card =
            ∑ j : Fin I.n, if σ j = i then 1 else 0 := fun i => by simp
      simp_rw [h1]
      rw [Finset.sum_comm]
      have h2 : ∀ j : Fin I.n,
          (∑ i ∈ I.bigMachines, if σ j = i then 1 else 0) =
            if σ j ∈ I.bigMachines then 1 else 0 := fun j => by
        rw [Finset.sum_ite_eq]
      simp_rw [h2]
      simp
    rw [← hsum_card]
    calc I.pMax ^ 3 * I.bigMachines.card
        = ∑ _i ∈ I.bigMachines, I.pMax ^ 3 := by simp [mul_comm]
      _ ≤ ∑ i ∈ I.bigMachines, (Finset.univ.filter fun j : Fin I.n => σ j = i).card :=
        Finset.sum_le_sum hbig_jobs_ge
  have hsum_piv :
      ∑ a ∈ I.distinctSizes, I.bigPivotCount a σ =
        (Finset.univ.filter fun j : Fin I.n => σ j ∈ I.bigMachines).card := by
    simp_rw [I.bigPivotCount_eq_card]
    have h1 : ∀ a : ℕ,
        (Finset.univ.filter fun j : Fin I.n => I.p j = a ∧ σ j ∈ I.bigMachines).card =
          ∑ j : Fin I.n with σ j ∈ I.bigMachines, if I.p j = a then 1 else 0 := by
      intro a
      rw [Finset.sum_boole, Finset.filter_filter]
      congr 1
      ext j
      simp [and_comm]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ j : Fin I.n,
        (∑ a ∈ I.distinctSizes, if I.p j = a then 1 else 0) = 1 := by
      intro j
      rw [Finset.sum_ite_eq]
      simp [I.mem_distinctSizes]
    simp_rw [h2]
    simp
  have hge_d :
      I.distinctSizes.card * (I.pMax ^ 2 * I.bigMachines.card) ≤
        ∑ a ∈ I.distinctSizes, I.bigPivotCount a σ := by
    rw [hsum_piv, I.card_distinctSizes]
    calc I.numDistinct * (I.pMax ^ 2 * I.bigMachines.card)
        ≤ I.pMax * (I.pMax ^ 2 * I.bigMachines.card) :=
          Nat.mul_le_mul_right _ I.numDistinct_le_pMax
      _ = I.pMax ^ 3 * I.bigMachines.card := by ring
      _ ≤ (Finset.univ.filter fun j : Fin I.n => σ j ∈ I.bigMachines).card := htot_big_jobs
  have hd_ne : I.distinctSizes.Nonempty :=
    Finset.card_pos.mp (I.card_distinctSizes ▸ I.numDistinct_pos)
  have hex : ∃ a ∈ I.distinctSizes, I.pMax ^ 2 * I.bigMachines.card ≤ I.bigPivotCount a σ := by
    by_contra hall
    push Not at hall
    have hlt : ∑ a ∈ I.distinctSizes, I.bigPivotCount a σ <
        ∑ _a ∈ I.distinctSizes, (I.pMax ^ 2 * I.bigMachines.card) :=
      Finset.sum_lt_sum_of_nonempty hd_ne hall
    simp only [Finset.sum_const, smul_eq_mul] at hlt
    omega
  obtain ⟨a, ha_mem, ha_piv⟩ := hex
  refine ⟨a, ha_mem, (I.isModIPFeasible_iff a).mpr ⟨σ, ?_, ?_, ha_piv⟩⟩
  · intro i _
    exact hσ_load i
  · intro i _
    rw [hσ_load i]

/-! ### 4. Public API Lemmas for Bulk Phase I–II–III Operations -/

/-- `dotNat` expressed via `List.zip` and `List.sum`. -/
theorem dotNat_eq_zip_map (ps row : List ℕ) :
    dotNat ps row = ((ps.zip row).map fun p => p.1 * p.2).sum := by
  unfold dotNat
  induction ps generalizing row with
  | nil => simp
  | cons a ps ih =>
    cases row with
    | nil => simp
    | cons b row => simp [ih row]

/-- `listSetAt` preserves list length. -/
theorem listSetAt_length (row : List ℕ) (k val : ℕ) :
    (listSetAt row k val).length = row.length := by
  simp [listSetAt]

/-- Index lookup on `listSetAt`. -/
theorem listSetAt_getElem (row : List ℕ) (k val j : ℕ) (hj : j < (listSetAt row k val).length) :
    (listSetAt row k val)[j]'hj =
      if k = j then val else row[j]'(by simpa [listSetAt] using hj) := by
  simp [listSetAt, List.getElem_set]

/-- `listSetAt` expressed as a map over `List.range row.length`. -/
theorem listSetAt_eq_map_range (row : List ℕ) (k val : ℕ) :
    listSetAt row k val =
      (List.range row.length).map fun j => if j == k then val else row.getD j 0 := by
  refine List.ext_getElem (by simp [listSetAt_length]) fun j h1 h2 => ?_
  have hj : j < row.length := by simpa using h2
  rw [listSetAt_getElem]
  simp only [List.getElem_map, List.getElem_range]
  by_cases hjk : j = k
  · subst hjk; simp
  · have hne : k ≠ j := Ne.symm hjk
    simp only [hne, ↓reduceIte, beq_eq_false_iff_ne.mpr hjk, Bool.false_eq_true,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

/-- `listAddAt` preserves list length. -/
theorem listAddAt_length (row : List ℕ) (k δ : ℕ) :
    (listAddAt row k δ).length = row.length := by
  simp [listAddAt]

theorem listAddAt_nil (k δ : ℕ) : listAddAt [] k δ = [] := by simp [listAddAt]

theorem listAddAt_cons_zero (a : ℕ) (rest : List ℕ) (δ : ℕ) :
    listAddAt (a :: rest) 0 δ = (a + δ) :: rest := by simp [listAddAt]

theorem listAddAt_cons_succ (a : ℕ) (rest : List ℕ) (k δ : ℕ) :
    listAddAt (a :: rest) (k + 1) δ = a :: listAddAt rest k δ := by simp [listAddAt]

/-- Index lookup on `listAddAt`. -/
theorem listAddAt_getElem (row : List ℕ) (k δ j : ℕ) (hj : j < (listAddAt row k δ).length) :
    (listAddAt row k δ)[j]'hj =
      if k = j then row.getD k 0 + δ else row[j]'(by simpa [listAddAt] using hj) := by
  simp [listAddAt, List.getElem_set]

/-- `listAddAt` expressed as a map over `List.range row.length`. -/
theorem listAddAt_eq_map_range (row : List ℕ) (k δ : ℕ) :
    listAddAt row k δ =
      (List.range row.length).map fun j =>
        if j == k then row.getD k 0 + δ else row.getD j 0 := by
  refine List.ext_getElem (by simp [listAddAt_length]) fun j h1 h2 => ?_
  have hj : j < row.length := by simpa using h2
  rw [listAddAt_getElem]
  simp only [List.getElem_map, List.getElem_range]
  by_cases hjk : j = k
  · subst hjk; simp
  · have hne : k ≠ j := Ne.symm hjk
    simp only [hne, ↓reduceIte, beq_eq_false_iff_ne.mpr hjk, Bool.false_eq_true,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

theorem rawPhase1Matrix_eq_map (ps Ts : List ℕ) (pMax ka : ℕ) (mat : List (List ℕ)) :
    rawPhase1Matrix ps Ts pMax ka mat =
      (List.range Ts.length).map fun i =>
        if Ts.getD i 0 < pMax ^ 4 then mat.getD i []
        else (List.range ps.length).map fun k =>
          if k == ka then 0 else (mat.getD i []).getD k 0 % ps.getD ka 1 := by rfl

theorem rawPhase1Bundles_eq_map (ps Ts : List ℕ) (pMax ka : ℕ) (mat : List (List ℕ)) :
    rawPhase1Bundles ps Ts pMax ka mat =
      (List.range ps.length).map fun k =>
        if k == ka then 0
        else ((List.range Ts.length).map fun i =>
          if Ts.getD i 0 < pMax ^ 4 then 0
          else (mat.getD i []).getD k 0 / ps.getD ka 1).sum := by rfl

theorem rawPhase2OneType_eq_foldl (ps Ts : List ℕ) (pMax a k qty : ℕ) (mat : List (List ℕ)) :
    rawPhase2OneType ps Ts pMax a k qty mat =
      ((List.range Ts.length).foldl
        (fun (st : ℕ × List (List ℕ)) (i : ℕ) =>
          let row := mat.getD i []
          let Ti := Ts.getD i 0
          if Ti < pMax ^ 4 then (st.1, st.2 ++ [row])
          else
            let take := min st.1 ((Ti - dotNat ps row) / (a * ps.getD k 1))
            (st.1 - take, st.2 ++ [listAddAt row k (a * take)]))
        (qty, [])).2 := by rfl

theorem rawPhase2Matrix_eq_foldl (ps Ts : List ℕ) (pMax ka : ℕ)
    (mat : List (List ℕ)) (bundles : List ℕ) :
    rawPhase2Matrix ps Ts pMax ka mat bundles =
      (List.range ps.length).foldl
        (fun cur k =>
          if k == ka then cur
          else rawPhase2OneType ps Ts pMax (ps.getD ka 1) k (bundles.getD k 0) cur)
        mat := by rfl

theorem rawPhase3Matrix_eq_map (ps Ts : List ℕ) (pMax ka : ℕ) (mat : List (List ℕ)) :
    rawPhase3Matrix ps Ts pMax ka mat =
      (List.range Ts.length).map fun i =>
        let row := mat.getD i []
        let Ti := Ts.getD i 0
        if Ti < pMax ^ 4 then row
        else listSetAt row ka ((Ti - dotNat ps row) / ps.getD ka 1) := by rfl

theorem rawModIPMatrixToPartition_eq_phases (ps Ts : List ℕ) (pMax ka : ℕ)
    (mat : List (List ℕ)) :
    rawModIPMatrixToPartition ps Ts pMax ka mat =
      rawPhase3Matrix ps Ts pMax ka
        (rawPhase2Matrix ps Ts pMax ka
          (rawPhase1Matrix ps Ts pMax ka mat) (rawPhase1Bundles ps Ts pMax ka mat)) := by rfl

theorem finPhase1_of_lt {d m : ℕ} (p : Fin d → ℕ) (pMax : ℕ) (T : Fin m → ℕ) (ka : Fin d)
    (x : Fin m → Fin d → ℕ) {i : Fin m} (hi : T i < pMax ^ 4) (k : Fin d) :
    finPhase1 p pMax T ka x i k = x i k := by simp [finPhase1, hi]

theorem finPhase1_of_ge {d m : ℕ} (p : Fin d → ℕ) (pMax : ℕ) (T : Fin m → ℕ) (ka : Fin d)
    (x : Fin m → Fin d → ℕ) {i : Fin m} (hi : ¬ T i < pMax ^ 4) (k : Fin d) :
    finPhase1 p pMax T ka x i k = if k = ka then 0 else x i k % p ka := by simp [finPhase1, hi]

theorem finPhase1Bundles_self {d m : ℕ} (p : Fin d → ℕ) (pMax : ℕ) (T : Fin m → ℕ) (ka : Fin d)
    (x : Fin m → Fin d → ℕ) : finPhase1Bundles p pMax T ka x ka = 0 := by simp [finPhase1Bundles]

theorem finPhase1Bundles_ne {d m : ℕ} (p : Fin d → ℕ) (pMax : ℕ) (T : Fin m → ℕ) (ka : Fin d)
    (x : Fin m → Fin d → ℕ) {k : Fin d} (hk : k ≠ ka) :
    finPhase1Bundles p pMax T ka x k = ∑ i : Fin m with pMax ^ 4 ≤ T i, x i k / p ka := by
  simp [finPhase1Bundles, hk]

theorem finPhase2Pass_succ_of_lt {d m : ℕ} (p : Fin d → ℕ) (pMax : ℕ) (T : Fin m → ℕ)
    (a : ℕ) (k : Fin d) {r : ℕ} (hr : r < m) (st : ℕ × (Fin m → Fin d → ℕ)) :
    finPhase2Pass p pMax T a k (r + 1) st =
      let st' := finPhase2Pass p pMax T a k r st
      let i : Fin m := ⟨r, hr⟩
      if T i < pMax ^ 4 then st'
      else
        let take := min st'.1 ((T i - matLoad p st'.2 i) / (a * p k))
        (st'.1 - take, fun i' k' =>
          if i' = i ∧ k' = k then st'.2 i' k' + a * take else st'.2 i' k') := by
  simp [finPhase2Pass, hr]

theorem finPhase2Loop_zero {d m : ℕ} (p : Fin d → ℕ) (pMax : ℕ) (T : Fin m → ℕ) (ka : Fin d)
    (Q : Fin d → ℕ) (y : Fin m → Fin d → ℕ) :
    finPhase2Loop p pMax T ka Q 0 y = y := by rfl

theorem finPhase2Loop_succ_of_lt {d m : ℕ} (p : Fin d → ℕ) (pMax : ℕ) (T : Fin m → ℕ)
    (ka : Fin d) (Q : Fin d → ℕ) {r : ℕ} (hr : r < d) (y : Fin m → Fin d → ℕ) :
    finPhase2Loop p pMax T ka Q (r + 1) y =
      let y' := finPhase2Loop p pMax T ka Q r y
      let k : Fin d := ⟨r, hr⟩
      if k = ka then y' else (finPhase2Pass p pMax T (p ka) k m (Q k, y')).2 := by
  simp [finPhase2Loop, hr]

theorem finPhase3_of_lt {d m : ℕ} (p : Fin d → ℕ) (pMax : ℕ) (T : Fin m → ℕ) (ka : Fin d)
    (y : Fin m → Fin d → ℕ) {i : Fin m} (hi : T i < pMax ^ 4) (k : Fin d) :
    finPhase3 p pMax T ka y i k = y i k := by simp [finPhase3, hi]

theorem finPhase3_of_ge {d m : ℕ} (p : Fin d → ℕ) (pMax : ℕ) (T : Fin m → ℕ) (ka : Fin d)
    (y : Fin m → Fin d → ℕ) {i : Fin m} (hi : ¬ T i < pMax ^ 4) (k : Fin d) :
    finPhase3 p pMax T ka y i k =
      if k = ka then (T i - matLoad p y i) / p ka else y i k := by simp [finPhase3, hi]

theorem finModIPToPartitionMatrix_eq_phases {d m : ℕ} (p : Fin d → ℕ) (pMax : ℕ) (T : Fin m → ℕ)
    (ka : Fin d) (x : Fin m → Fin d → ℕ) :
    finModIPToPartitionMatrix p pMax T ka x =
      finPhase3 p pMax T ka
        (finPhase2Loop p pMax T ka (finPhase1Bundles p pMax T ka x) d
          (finPhase1 p pMax T ka x)) := by rfl

end Papers.arxiv_2501_04859
