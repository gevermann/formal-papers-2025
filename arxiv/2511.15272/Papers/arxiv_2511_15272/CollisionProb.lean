module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilesh Vyas, Konstantin Baier, "QADR: A
   Scalable, Quantum-Resistant Protocol for Anonymous Data Reporting", arXiv:2511.15272,
   https://arxiv.org/abs/2511.15272. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2511_15272.Defs

import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# QADR Protocol: Analytical Single-Round Collision Probability Model

Formalizes the single-round combinatorial collision-probability model from Section VII.A.1 and
Appendix A.1–A.2 of *QADR: A Scalable, Quantum-Resistant Protocol for Anonymous Data Reporting* by
Nilesh Vyas and Konstantin Baier (`arXiv:2511.15272`).

## Main definitions

* `HasBlockProfile`: block-size multiplicity profile of a set partition
  `Finpartition (Finset.univ : Finset (Fin n))`.
* `partitionDenom`, `partitionWays`: combinatorial partition count
  `W_partition(n, c⃗) = n! / ∏_{k=1}^n (k!)^{c_k} c_k!` (Appendix A, Eq. (20), `main.tex:500`).
* `placementWays`: slot-placement count `W_placement(m, j) = C(m, j) · j! = m! / (m - j)!`
  (Appendix A, `main.tex:512-513`).
* `collisionStructureProbFormula`: closed-form collision-structure probability `P(c⃗)`
  (Eq. (16), `main.tex:394`; Appendix A, Eq. (21), `main.tex:518`).

## Main results

* `prob_atLeastOneCollision_eq`: single-round probability of at least one collision
  `P_{m, n} = 1 - ∏_{k=1}^{n-1} (1 - k / m)` (Eq. (15), `main.tex:387`).
* `card_finpartition_with_profile_mul`, `card_finpartition_with_profile`: exact count of
  unlabeled partitions of `Fin n` matching block profile `c⃗` (Eq. (20), `main.tex:500`).
* `placementWays_eq_descFactorial`, `placementWays_eq_factorial_div`: slot-placement identity
  (`main.tex:512-513`).
* `card_assignments_with_collisionStructure`, `prob_collisionStructure`: exact count and uniform
  probability of slot assignments `Fin n → Fin m` realizing collision structure `c⃗`
  (Eq. (16) / Eq. (21), `main.tex:394,518`).
* `prob_collisionStructure_noCollision`: specialization of Eq. (16) to `c⃗ = (n, 0, ..., 0)`
  recovering the no-collision product in Eq. (15).
-/

public section

namespace Papers.arxiv_2511_15272

open Cslib.Probability.PMF

/-! ### Single-Round Collision Probability (Eq. (15), `main.tex:387`) -/

/-- Exact count of collision-free (injective) slot assignments `Fin n → Fin m`. -/
theorem card_injective_assignments (m n : ℕ) :
    (Finset.univ.filter fun f : Fin n → Fin m ↦ Function.Injective f).card =
      m.descFactorial n := by
  let e : { f : Fin n → Fin m // Function.Injective f } ≃ (Fin n ↪ Fin m) :=
    { toFun := fun f ↦ ⟨f.1, f.2⟩
      invFun := fun g ↦ ⟨g, g.injective⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard :
      (Finset.univ.filter fun f : Fin n → Fin m ↦ Function.Injective f).card =
        Fintype.card { f : Fin n → Fin m // Function.Injective f } := by
    rw [Fintype.card_subtype]
  rw [hcard, Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

/-- Falling factorial ratio equals the birthday product `∏_{k=1}^{n-1} (1 - k / m)` for all
`n : ℕ` and `m > 0` (including `n = 0`, `n = 1`, and `n > m`). -/
theorem descFactorial_div_pow_eq_prod {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (m.descFactorial n : ℝ) / (m : ℝ) ^ n =
      ∏ k ∈ Finset.Ico 1 n, (1 - (k : ℝ) / (m : ℝ)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero =>
      simp [hm0]
    | succ n =>
      have hmem : n + 1 ∉ Finset.Ico 1 (n + 1) := by simp
      have hico : Finset.Ico 1 (n + 2) = insert (n + 1) (Finset.Ico 1 (n + 1)) := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hico, Finset.prod_insert hmem, ← ih]
      by_cases hle : n + 1 ≤ m
      · rw [Nat.descFactorial_succ, pow_succ]
        have hsub : ((m - (n + 1) : ℕ) : ℝ) = (m : ℝ) - ((n + 1 : ℕ) : ℝ) :=
          Nat.cast_sub hle
        rw [Nat.cast_mul, hsub]
        push_cast
        field_simp [hm0]
      · have hlt : m < n + 1 := Nat.lt_of_not_ge hle
        have hzero1 : m.descFactorial (n + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
        have hzero2 : m.descFactorial (n + 2) = 0 :=
          Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_of_lt hlt)
        rw [hzero1, hzero2]
        simp

/-- Helper relating `toOuterMeasure.toReal` of a uniform `PMF` on a finite type to cardinality. -/
private lemma toOuterMeasure_uniform_toReal {α : Type*} [Fintype α] [Nonempty α]
    (S : Set α) [DecidablePred (· ∈ S)] :
    ((uniformOfFintype α).toOuterMeasure S).toReal =
      ((Finset.univ.filter fun a : α ↦ a ∈ S).card : ℝ) / (Fintype.card α : ℝ) := by
  rw [PMF.toOuterMeasure_apply]
  have htsum :
      ∑' a : α, Set.indicator S (uniformOfFintype α) a =
        ∑ a ∈ Finset.univ.filter (fun a : α ↦ a ∈ S), (Fintype.card α : ENNReal)⁻¹ := by
    rw [tsum_fintype, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a ∈ S
    · simp [ha]
    · simp [ha]
  rw [htsum, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]

/-- **Single-Round Collision Probability (Eq. (15), `main.tex:387`)**: for `n` participants
choosing uniformly and independently from `m > 0` slots, the probability of no collision is
`∏_{k=1}^{n-1} (1 - k / m)` and the probability of at least one collision is
`P_{m, n} = 1 - ∏_{k=1}^{n-1} (1 - k / m)`. -/
theorem prob_atLeastOneCollision_eq (m n : ℕ) [NeZero m] :
    ((uniformOfFintype (Fin n → Fin m)).toOuterMeasure { f | Function.Injective f }).toReal =
        ∏ k ∈ Finset.Ico 1 n, (1 - (k : ℝ) / (m : ℝ)) ∧
      ((uniformOfFintype (Fin n → Fin m)).toOuterMeasure { f | ¬ Function.Injective f }).toReal =
        1 - ∏ k ∈ Finset.Ico 1 n, (1 - (k : ℝ) / (m : ℝ)) := by
  classical
  have hm : 0 < m := NeZero.pos m
  have hno :
      ((uniformOfFintype (Fin n → Fin m)).toOuterMeasure { f | Function.Injective f }).toReal =
        ∏ k ∈ Finset.Ico 1 n, (1 - (k : ℝ) / (m : ℝ)) := by
    rw [toOuterMeasure_uniform_toReal]
    have hcard : Fintype.card (Fin n → Fin m) = m ^ n := by simp
    have hfilt :
        (Finset.univ.filter fun f : Fin n → Fin m ↦ f ∈ { f | Function.Injective f }).card =
          m.descFactorial n := by
      simpa using card_injective_assignments m n
    rw [hcard, hfilt, Nat.cast_pow]
    exact descFactorial_div_pow_eq_prod hm n
  refine ⟨hno, ?_⟩
  rw [toOuterMeasure_uniform_toReal]
  have hcard : Fintype.card (Fin n → Fin m) = m ^ n := by simp
  have hdisj :
      Disjoint (Finset.univ.filter fun f : Fin n → Fin m ↦ ¬ Function.Injective f)
        (Finset.univ.filter fun f : Fin n → Fin m ↦ Function.Injective f) := by
    rw [Finset.disjoint_filter]
    intro _ _ h1 h2
    exact h1 h2
  have hunion :
      (Finset.univ.filter fun f : Fin n → Fin m ↦ ¬ Function.Injective f) ∪
        (Finset.univ.filter fun f : Fin n → Fin m ↦ Function.Injective f) = Finset.univ := by
    ext f
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em' (Function.Injective f)
  have hcompl :
      (Finset.univ.filter fun f : Fin n → Fin m ↦ ¬ Function.Injective f).card +
        (Finset.univ.filter fun f : Fin n → Fin m ↦ Function.Injective f).card = m ^ n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, hcard]
  have hpos : (0 : ℝ) < (m : ℝ) ^ n := by positivity
  have hle : m.descFactorial n ≤ m ^ n := Nat.descFactorial_le_pow m n
  have hsub :
      ((Finset.univ.filter fun f : Fin n → Fin m ↦ ¬ Function.Injective f).card : ℝ) =
        (m : ℝ) ^ n - (m.descFactorial n : ℝ) := by
    have hnat : (Finset.univ.filter fun f : Fin n → Fin m ↦ ¬ Function.Injective f).card =
        m ^ n - m.descFactorial n := by
      rw [card_injective_assignments m n] at hcompl
      omega
    rw [hnat, Nat.cast_sub hle, Nat.cast_pow]
  have hfilt :
      (Finset.univ.filter fun f : Fin n → Fin m ↦ f ∈ { f | ¬ Function.Injective f }).card =
        (Finset.univ.filter fun f : Fin n → Fin m ↦ ¬ Function.Injective f).card := rfl
  rw [hfilt, hsub, hcard, Nat.cast_pow, sub_div, div_self (ne_of_gt hpos),
    descFactorial_div_pow_eq_prod hm n]

/-! ### Partition Counting `W_partition(n, c⃗)` (Appendix A, Eq. (20), `main.tex:500`) -/

/-- A `Finpartition` of `Finset.univ : Finset (Fin n)` has block-size profile `c` if for every
`k ∈ [1, n]`, the number of blocks of cardinality `k` equals `c k`. -/
def HasBlockProfile {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (c : ℕ → ℕ) : Prop :=
  ∀ k ∈ Finset.Icc 1 n, (P.parts.filter fun B ↦ B.card = k).card = c k

/-- Characterization of `HasBlockProfile`. -/
theorem hasBlockProfile_iff {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (c : ℕ → ℕ) :
    HasBlockProfile P c ↔
      ∀ k ∈ Finset.Icc 1 n, (P.parts.filter fun B ↦ B.card = k).card = c k := by rfl

/-- Denominator `∏_{k=1}^n (k!)^{c_k} · c_k!` of the partition counting formula
(Appendix A, Eq. (20), `main.tex:500`). -/
def partitionDenom (n : ℕ) (c : ℕ → ℕ) : ℕ :=
  ∏ k ∈ Finset.Icc 1 n, (k.factorial ^ c k * (c k).factorial)

/-- `partitionDenom n c` is always strictly positive. -/
theorem partitionDenom_pos (n : ℕ) (c : ℕ → ℕ) : 0 < partitionDenom n c := by
  unfold partitionDenom
  exact Finset.prod_pos fun k _ ↦
    Nat.mul_pos (Nat.pow_pos (Nat.factorial_pos k)) (Nat.factorial_pos (c k))

/-- Number of unlabeled partitions `W_partition(n, c⃗) = n! / ∏_{k=1}^n (k!)^{c_k} c_k!`
(Appendix A, Eq. (20), `main.tex:500`). -/
def partitionWays (n : ℕ) (c : ℕ → ℕ) : ℕ :=
  n.factorial / partitionDenom n c

/-- Number of ways `W_placement(m, j) = C(m, j) · j!` to select `j` slots from `m` and assign
`j` distinct groups to them (Appendix A, `main.tex:512-513`). -/
def placementWays (m j : ℕ) : ℕ :=
  m.choose j * j.factorial

/-- `W_placement(m, j)` equals the falling factorial `P(m, j) = m.descFactorial j`. -/
theorem placementWays_eq_descFactorial (m j : ℕ) :
    placementWays m j = m.descFactorial j := by
  unfold placementWays
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]

private lemma descFactorial_mul_sub_factorial {m j : ℕ} (hj : j ≤ m) :
    m.descFactorial j * (m - j).factorial = m.factorial := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm j.factorial,
    Nat.choose_mul_factorial_mul_factorial hj]

/-- **Placement Identity (`main.tex:512-513`)**: for `j ≤ m`,
`W_placement(m, j) · (m - j)! = m!` and `W_placement(m, j) = m! / (m - j)!`. -/
theorem placementWays_eq_factorial_div {m j : ℕ} (hj : j ≤ m) :
    placementWays m j * (m - j).factorial = m.factorial ∧
      placementWays m j = m.factorial / (m - j).factorial := by
  rw [placementWays_eq_descFactorial]
  exact ⟨descFactorial_mul_sub_factorial hj, Nat.descFactorial_eq_div hj⟩

/-- The number of injections from a `j`-element type into `Fin m` is `W_placement(m, j)`. -/
theorem card_slot_embeddings {α : Type*} [Fintype α] {m j : ℕ} (hcard : Fintype.card α = j) :
    Fintype.card (α ↪ Fin m) = placementWays m j := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, hcard, placementWays_eq_descFactorial]

/-! #### Fiber Partition and Canonical Realization of Any Valid Profile -/

private lemma block_card_bounds {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    {B : Finset (Fin n)} (hB : B ∈ P.parts) : 1 ≤ B.card ∧ B.card ≤ n := by
  refine ⟨?_, ?_⟩
  · have hne : B ≠ ∅ := P.ne_bot hB
    exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  · simpa [Finset.card_fin] using Finset.card_le_univ B

private lemma card_parts_of_hasBlockProfile {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} {c : ℕ → ℕ}
    (hP : HasBlockProfile P c) :
    P.parts.card = totalOccupiedSlots n c := by
  rw [totalOccupiedSlots_eq]
  have hmaps : ∀ B ∈ P.parts, B.card ∈ Finset.Icc 1 n := fun B hB ↦
    Finset.mem_Icc.mpr (block_card_bounds P hB)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  exact Finset.sum_congr rfl fun k hk ↦ (hasBlockProfile_iff P c).mp hP k hk

/-- Canonical slot assignment realizing any list `L` of block sizes: `Fin L.sum → Fin L.length`
whose fiber over index `t` has cardinality `L[t]`. -/
private def canonicalListAssign : (L : List ℕ) → Fin L.sum → Fin L.length
  | [], i => Fin.elim0 i
  | a :: rest, i =>
    if h : i.val < a then
      ⟨0, Nat.zero_lt_succ _⟩
    else
      (canonicalListAssign rest ⟨i.val - a, by
        have hi := i.isLt
        simp only [List.sum_cons] at hi
        omega⟩).succ

private lemma card_slotFiber_canonicalListAssign :
    ∀ (L : List ℕ) (t : Fin L.length),
      slotOccupancy (canonicalListAssign L) t = L[t.val]
  | [], t => Fin.elim0 t
  | a :: rest, ⟨0, _⟩ => by
    rw [slotOccupancy_eq_card_slotFiber]
    have hset : slotFiber (canonicalListAssign (a :: rest)) ⟨0, Nat.zero_lt_succ _⟩ =
        Finset.univ.filter fun i : Fin (a :: rest).sum ↦ i.val < a := by
      ext i
      simp only [mem_slotFiber_iff, Finset.mem_filter, Finset.mem_univ, true_and]
      unfold canonicalListAssign
      split_ifs with h
      · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
      · constructor
        · intro heq
          exact absurd (congrArg Fin.val heq) (Nat.succ_ne_zero _)
        · intro hlt
          exact absurd hlt h
    rw [hset]
    let e : { i : Fin (a :: rest).sum // i.val < a } ≃ Fin a :=
      { toFun := fun i ↦ ⟨i.1.val, i.2⟩
        invFun := fun j ↦ ⟨⟨j.val, by simp only [List.sum_cons]; omega⟩, j.isLt⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hcard : (Finset.univ.filter fun i : Fin (a :: rest).sum ↦ i.val < a).card =
        Fintype.card { i : Fin (a :: rest).sum // i.val < a } := by
      rw [Fintype.card_subtype]
    rw [hcard, Fintype.card_congr e, Fintype.card_fin]
    rfl
  | a :: rest, ⟨t + 1, ht⟩ => by
    have ht' : t < rest.length := Nat.lt_of_succ_lt_succ ht
    rw [slotOccupancy_eq_card_slotFiber]
    let emb : Fin rest.sum ↪ Fin (a :: rest).sum :=
      ⟨fun r ↦ ⟨a + r.val, by simp only [List.sum_cons]; omega⟩, fun r₁ r₂ h ↦ by
        have hv : a + r₁.val = a + r₂.val := congrArg Fin.val h
        exact Fin.ext (by omega)⟩
    have hset : slotFiber (canonicalListAssign (a :: rest)) ⟨t + 1, ht⟩ =
        (slotFiber (canonicalListAssign rest) ⟨t, ht'⟩).map emb := by
      ext i
      simp only [mem_slotFiber_iff, Finset.mem_map]
      constructor
      · intro hassign
        unfold canonicalListAssign at hassign
        split_ifs at hassign with hlt
        · exact absurd (congrArg Fin.val hassign) (Nat.zero_ne_add_one t)
        · refine ⟨⟨i.val - a, by have := i.isLt; simp only [List.sum_cons] at this; omega⟩, ?_, ?_⟩
          · exact Fin.ext (Nat.succ_injective (congrArg Fin.val hassign))
          · apply Fin.ext
            change a + (i.val - a) = i.val
            omega
      · rintro ⟨r, hr, rfl⟩
        unfold canonicalListAssign
        split_ifs with hlt
        · have hval : (emb r).val = a + r.val := rfl
          omega
        · have hsub :
              (⟨(emb r).val - a, by
                have hi := (emb r).isLt
                simp only [List.sum_cons] at hi
                omega⟩ : Fin rest.sum) = r := by
            apply Fin.ext
            change a + r.val - a = r.val
            omega
          rw [hsub, hr]
          rfl
    rw [hset, Finset.card_map, ← slotOccupancy_eq_card_slotFiber,
      card_slotFiber_canonicalListAssign rest ⟨t, ht'⟩]
    rfl

/-- Partition of `Finset.univ : Finset (Fin n)` into the nonempty fibers of `f : Fin n → Fin m`. -/
private def fiberPartition {n m : ℕ} (f : Fin n → Fin m) :
    Finpartition (Finset.univ : Finset (Fin n)) where
  parts := (occupiedSlots f).image (slotFiber f)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    rw [Finset.mem_coe, Finset.mem_image] at hA hB
    obtain ⟨s₁, _, rfl⟩ := hA
    obtain ⟨s₂, _, rfl⟩ := hB
    have hne : s₁ ≠ s₂ := fun h ↦ hAB (h ▸ rfl)
    refine Finset.disjoint_left.mpr fun i hi1 hi2 ↦ ?_
    dsimp only [id] at hi1 hi2
    rw [mem_slotFiber_iff] at hi1 hi2
    exact hne (hi1.symm.trans hi2)
  sup_parts := by
    ext i
    simp only [Finset.mem_sup, Finset.mem_image, Finset.mem_univ, iff_true]
    exact ⟨slotFiber f (f i),
      ⟨f i, (mem_occupiedSlots_iff f (f i)).mpr (one_le_slotOccupancy_self f i), rfl⟩,
      (mem_slotFiber_iff f (f i) i).mpr rfl⟩
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_image, not_exists, not_and]
    intro s hs hempty
    rw [mem_occupiedSlots_iff, slotOccupancy_eq_card_slotFiber, hempty] at hs
    simp at hs

private lemma slotFiber_injOn_occupiedSlots {n m : ℕ} (f : Fin n → Fin m) :
    Set.InjOn (slotFiber f) (occupiedSlots f : Set (Fin m)) := by
  intro s₁ hs₁ s₂ _ heq
  rw [Finset.mem_coe, mem_occupiedSlots_iff, slotOccupancy_pos_iff] at hs₁
  obtain ⟨i, hi⟩ := hs₁
  have h1 : i ∈ slotFiber f s₁ := (mem_slotFiber_iff f s₁ i).mpr hi
  have h2 : i ∈ slotFiber f s₂ := heq ▸ h1
  exact hi.symm.trans ((mem_slotFiber_iff f s₂ i).mp h2)

private lemma fiberPartition_hasBlockProfile {n m : ℕ} (f : Fin n → Fin m) (c : ℕ → ℕ) :
    HasBlockProfile (fiberPartition f) c ↔ HasCollisionStructure f c := by
  rw [hasBlockProfile_iff, hasCollisionStructure_iff]
  have hcard : ∀ k ∈ Finset.Icc 1 n,
      ((fiberPartition f).parts.filter fun B ↦ B.card = k).card = collisionStructure f k := by
    intro k hk
    have hkpos : 0 < k := (Finset.mem_Icc.mp hk).1
    rw [collisionStructure_eq_card]
    have himg :
        (fiberPartition f).parts.filter (fun B ↦ B.card = k) =
          (Finset.univ.filter fun s : Fin m ↦ slotOccupancy f s = k).image (slotFiber f) := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, fiberPartition]
      constructor
      · rintro ⟨⟨s, _, rfl⟩, hBk⟩
        exact ⟨s, by rwa [slotOccupancy_eq_card_slotFiber], rfl⟩
      · rintro ⟨s, hsk, rfl⟩
        refine ⟨⟨s, ?_, rfl⟩, by rwa [← slotOccupancy_eq_card_slotFiber]⟩
        rw [mem_occupiedSlots_iff, hsk]
        exact hkpos
    rw [himg, Finset.card_image_of_injOn]
    intro s₁ hs₁ s₂ hs₂ heq
    have hs₁' : s₁ ∈ (occupiedSlots f : Set (Fin m)) := by
      rw [Finset.mem_coe, mem_occupiedSlots_iff]
      rw [Finset.mem_coe, Finset.mem_filter] at hs₁
      omega
    have hs₂' : s₂ ∈ (occupiedSlots f : Set (Fin m)) := by
      rw [Finset.mem_coe, mem_occupiedSlots_iff]
      rw [Finset.mem_coe, Finset.mem_filter] at hs₂
      omega
    exact slotFiber_injOn_occupiedSlots f hs₁' hs₂' heq
  constructor
  · intro h k hk
    rw [← hcard k hk]
    exact h k hk
  · intro h k hk
    rw [hcard k hk]
    exact h k hk

private lemma list_sum_flatMap {α : Type*} (l : List α) (g : α → List ℕ) :
    (l.flatMap g).sum = (l.map fun a ↦ (g a).sum).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma list_sum_map_toList {α : Type*} (s : Finset α) (g : α → ℕ) :
    (s.toList.map g).sum = ∑ a ∈ s, g a := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private lemma exists_finpartition_of_isValidCollisionStructure {n : ℕ} {c : ℕ → ℕ}
    (hc : IsValidCollisionStructure n c) :
    ∃ P : Finpartition (Finset.univ : Finset (Fin n)), HasBlockProfile P c := by
  let L : List ℕ := (Finset.Icc 1 n).toList.flatMap fun k ↦ List.replicate (c k) k
  have hsumL : L.sum = n := by
    dsimp only [L]
    rw [list_sum_flatMap]
    have hmap :
        ((Finset.Icc 1 n).toList.map fun k ↦ (List.replicate (c k) k).sum) =
          ((Finset.Icc 1 n).toList.map fun k ↦ k * c k) := by
      refine List.map_congr_left fun k _ ↦ ?_
      rw [List.sum_replicate, smul_eq_mul, mul_comm]
    rw [hmap, list_sum_map_toList]
    exact (isValidCollisionStructure_iff n c).mp hc
  let f₀ : Fin n → Fin L.length := fun i ↦ canonicalListAssign L (finCongr hsumL.symm i)
  refine ⟨fiberPartition f₀, (fiberPartition_hasBlockProfile f₀ c).mpr ?_⟩
  rw [hasCollisionStructure_iff]
  intro k hk
  rw [collisionStructure_eq_card]
  have hocc : ∀ t : Fin L.length, slotOccupancy f₀ t = L[t.val] := by
    intro t
    rw [slotOccupancy_eq_card_slotFiber]
    have hset : slotFiber f₀ t =
        (slotFiber (canonicalListAssign L) t).map (finCongr hsumL).toEmbedding := by
      ext i
      simp only [mem_slotFiber_iff, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · intro hi
        exact ⟨finCongr hsumL.symm i, hi, by simp⟩
      · rintro ⟨j, hj, rfl⟩
        simpa [f₀] using hj
    rw [hset, Finset.card_map, ← slotOccupancy_eq_card_slotFiber]
    exact card_slotFiber_canonicalListAssign L t
  have hfilt : (Finset.univ.filter fun t : Fin L.length ↦ slotOccupancy f₀ t = k).card =
      L.count k := by
    simp_rw [hocc]
    have hfin : (Finset.univ.filter fun t : Fin L.length ↦ L[t.val] = k).card =
        (List.filter (fun t : Fin L.length ↦ decide (L[t.val] = k))
          (List.finRange L.length)).length := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange L.length).filter _)]
      congr 1
      ext t
      simp
    rw [hfin]
    have hmapL : List.map (fun t : Fin L.length ↦ L[t.val]) (List.finRange L.length) = L := by
      rw [← List.ofFn_eq_map, List.ofFn_getElem]
    have hlen :
        (List.filter (fun t : Fin L.length ↦ decide (L[t.val] = k))
          (List.finRange L.length)).length =
        (List.filter (fun x : ℕ ↦ decide (x = k))
          (List.map (fun t : Fin L.length ↦ L[t.val]) (List.finRange L.length))).length := by
      rw [List.filter_map, List.length_map]
      rfl
    rw [hlen, hmapL, List.count_eq_countP, List.countP_eq_length_filter]
    exact congrArg List.length
      (List.filter_congr fun x _ ↦ Bool.eq_iff_iff.mpr (by simp))
  rw [hfilt]
  dsimp only [L]
  rw [List.count_flatMap]
  have hmapC :
      List.map (List.count k ∘ fun a ↦ List.replicate (c a) a) (Finset.Icc 1 n).toList =
        List.map (fun a ↦ if a = k then c a else 0) (Finset.Icc 1 n).toList := by
    refine List.map_congr_left fun a _ ↦ ?_
    dsimp only [Function.comp_def]
    rw [List.count_replicate]
    simp [beq_iff_eq]
  rw [hmapC, list_sum_map_toList, Finset.sum_ite_eq' (Finset.Icc 1 n) k c, ite_eq_left hk]

/-! #### Group Action of `Perm (Fin n)` on `Finpartition univ` and Stabilizer Cardinality -/

/-- Image of a partition `P` of `Fin n` under a permutation `σ : Equiv.Perm (Fin n)`. -/
private def mapFinpartition {n : ℕ} (σ : Equiv.Perm (Fin n))
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    Finpartition (Finset.univ : Finset (Fin n)) where
  parts := P.parts.image (Finset.map σ.toEmbedding)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    rw [Finset.mem_coe, Finset.mem_image] at hA hB
    obtain ⟨A₀, hA₀, rfl⟩ := hA
    obtain ⟨B₀, hB₀, rfl⟩ := hB
    have hne : A₀ ≠ B₀ := fun h ↦ hAB (h ▸ rfl)
    have hdisj := (Finset.supIndep_iff_pairwiseDisjoint.mp P.supIndep) hA₀ hB₀ hne
    exact (Finset.disjoint_map σ.toEmbedding).mpr hdisj
  sup_parts := by
    ext i
    simp only [Finset.mem_sup, Finset.mem_image, Finset.mem_univ, iff_true]
    have hmem : σ.symm i ∈ P.parts.sup id := by rw [P.sup_parts]; exact Finset.mem_univ _
    rw [Finset.mem_sup] at hmem
    obtain ⟨B, hB, hiB⟩ := hmem
    exact ⟨B.map σ.toEmbedding, ⟨B, hB, rfl⟩,
      Finset.mem_map.mpr ⟨σ.symm i, hiB, by simp⟩⟩
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_image, Finset.map_eq_empty, not_exists, not_and]
    intro B hB hempty
    rw [← Finset.bot_eq_empty] at hempty
    exact P.bot_notMem (hempty ▸ hB)

private lemma mapFinpartition_one {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    mapFinpartition (1 : Equiv.Perm (Fin n)) P = P := by
  ext B
  simp only [mapFinpartition, Finset.mem_image]
  constructor
  · rintro ⟨A, hA, rfl⟩
    have heq : A.map (1 : Equiv.Perm (Fin n)).toEmbedding = A := by
      ext x
      simp [Equiv.Perm.one_def]
    rwa [heq]
  · intro hB
    refine ⟨B, hB, ?_⟩
    ext x
    simp [Equiv.Perm.one_def]

private lemma mapFinpartition_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n))
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    mapFinpartition (σ * τ) P = mapFinpartition σ (mapFinpartition τ P) := by
  ext B
  simp only [mapFinpartition, Finset.mem_image]
  constructor
  · rintro ⟨A, hA, rfl⟩
    refine ⟨A.map τ.toEmbedding, ⟨A, hA, rfl⟩, ?_⟩
    rw [Finset.map_map]
    rfl
  · rintro ⟨C, ⟨A, hA, rfl⟩, rfl⟩
    refine ⟨A, hA, ?_⟩
    rw [Finset.map_map]
    rfl

private lemma mapFinpartition_hasBlockProfile {n : ℕ} (σ : Equiv.Perm (Fin n))
    (P : Finpartition (Finset.univ : Finset (Fin n))) (c : ℕ → ℕ) :
    HasBlockProfile (mapFinpartition σ P) c ↔ HasBlockProfile P c := by
  rw [hasBlockProfile_iff, hasBlockProfile_iff]
  have hcard : ∀ k ∈ Finset.Icc 1 n,
      ((mapFinpartition σ P).parts.filter fun B ↦ B.card = k).card =
        (P.parts.filter fun B ↦ B.card = k).card := by
    intro k _
    have himg :
        (mapFinpartition σ P).parts.filter (fun B ↦ B.card = k) =
          (P.parts.filter fun B ↦ B.card = k).image (Finset.map σ.toEmbedding) := by
      ext B
      simp only [mapFinpartition, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨A, hA, rfl⟩, hAk⟩
        exact ⟨A, ⟨hA, by simpa using hAk⟩, rfl⟩
      · rintro ⟨A, ⟨hA, hAk⟩, rfl⟩
        exact ⟨⟨A, hA, rfl⟩, by simpa using hAk⟩
    rw [himg, Finset.card_image_of_injective _ (Finset.map_injective σ.toEmbedding)]
  constructor
  · intro h k hk
    rw [← hcard k hk]
    exact h k hk
  · intro h k hk
    rw [hcard k hk]
    exact h k hk

/-- Canonical bijection between `Σ B : P.parts, B.1` and `Fin n` for any partition `P` of `univ`. -/
private noncomputable def sigmaPartsEquivFin {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (Σ B : P.parts, B.1) ≃ Fin n :=
  Equiv.ofBijective (fun p ↦ p.2.1)
    ⟨by
      rintro ⟨⟨B₁, hB₁⟩, ⟨i₁, hi₁⟩⟩ ⟨⟨B₂, hB₂⟩, ⟨i₂, hi₂⟩⟩ h
      dsimp only at h
      subst h
      have hBeq : B₁ = B₂ := by
        by_contra hne
        have hdisj := (Finset.supIndep_iff_pairwiseDisjoint.mp P.supIndep) hB₁ hB₂ hne
        exact Finset.disjoint_left.mp hdisj hi₁ hi₂
      subst hBeq
      rfl,
     by
      intro i
      have hmem : i ∈ P.parts.sup id := by rw [P.sup_parts]; exact Finset.mem_univ i
      rw [Finset.mem_sup] at hmem
      obtain ⟨B, hB, hiB⟩ := hmem
      exact ⟨⟨⟨B, hB⟩, ⟨i, hiB⟩⟩, rfl⟩⟩

private lemma sigmaPartsEquivFin_symm_eq {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n)))
    (B : P.parts) (x : B.1) :
    (sigmaPartsEquivFin P).symm x.1 = ⟨B, x⟩ := by
  apply (sigmaPartsEquivFin P).injective
  rw [Equiv.apply_symm_apply]
  rfl

private lemma exists_perm_mapFinpartition {n : ℕ} {c : ℕ → ℕ}
    {P₁ P₂ : Finpartition (Finset.univ : Finset (Fin n))}
    (h₁ : HasBlockProfile P₁ c) (h₂ : HasBlockProfile P₂ c) :
    ∃ σ : Equiv.Perm (Fin n), mapFinpartition σ P₁ = P₂ := by
  classical
  have hpartEquiv : ∀ k : Finset.Icc 1 n,
      Nonempty ({ B : P₁.parts // B.1.card = k.1 } ≃ { B : P₂.parts // B.1.card = k.1 }) := by
    intro k
    refine ⟨Fintype.equivOfCardEq ?_⟩
    have hc1 : Fintype.card { B : P₁.parts // B.1.card = k.1 } = c k.1 := by
      rw [Fintype.card_subtype]
      have hbij :
          (Finset.univ.filter fun B : P₁.parts ↦ B.1.card = k.1).card =
            (P₁.parts.filter fun B ↦ B.card = k.1).card := by
        refine Finset.card_nbij Subtype.val ?_ ?_ ?_
        · intro B hB
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
          exact ⟨B.2, hB⟩
        · intro _ _ _ _ h
          exact Subtype.ext h
        · intro B hB
          simp only [Finset.mem_coe, Finset.mem_filter] at hB
          refine ⟨⟨B, hB.1⟩, ?_, rfl⟩
          simp [hB.2]
      rw [hbij]
      exact (hasBlockProfile_iff P₁ c).mp h₁ k.1 k.2
    have hc2 : Fintype.card { B : P₂.parts // B.1.card = k.1 } = c k.1 := by
      rw [Fintype.card_subtype]
      have hbij :
          (Finset.univ.filter fun B : P₂.parts ↦ B.1.card = k.1).card =
            (P₂.parts.filter fun B ↦ B.card = k.1).card := by
        refine Finset.card_nbij Subtype.val ?_ ?_ ?_
        · intro B hB
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
          exact ⟨B.2, hB⟩
        · intro _ _ _ _ h
          exact Subtype.ext h
        · intro B hB
          simp only [Finset.mem_coe, Finset.mem_filter] at hB
          refine ⟨⟨B, hB.1⟩, ?_, rfl⟩
          simp [hB.2]
      rw [hbij]
      exact (hasBlockProfile_iff P₂ c).mp h₂ k.1 k.2
    rw [hc1, hc2]
  let eK : ∀ k : Finset.Icc 1 n,
      { B : P₁.parts // B.1.card = k.1 } ≃ { B : P₂.parts // B.1.card = k.1 } :=
    fun k ↦ (hpartEquiv k).some
  let decomp₁ : P₁.parts ≃ Σ k : Finset.Icc 1 n, { B : P₁.parts // B.1.card = k.1 } :=
    { toFun := fun B ↦ ⟨⟨B.1.card, Finset.mem_Icc.mpr (block_card_bounds P₁ B.2)⟩, ⟨B, rfl⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨k, ⟨B, hBk⟩⟩ ↦ by
        rcases k with ⟨k, hk⟩
        dsimp only at hBk
        subst hBk
        rfl }
  let decomp₂ : P₂.parts ≃ Σ k : Finset.Icc 1 n, { B : P₂.parts // B.1.card = k.1 } :=
    { toFun := fun B ↦ ⟨⟨B.1.card, Finset.mem_Icc.mpr (block_card_bounds P₂ B.2)⟩, ⟨B, rfl⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨k, ⟨B, hBk⟩⟩ ↦ by
        rcases k with ⟨k, hk⟩
        dsimp only at hBk
        subst hBk
        rfl }
  let eParts : P₁.parts ≃ P₂.parts :=
    decomp₁.trans ((Equiv.sigmaCongrRight eK).trans decomp₂.symm)
  have heParts_card : ∀ B : P₁.parts, (eParts B).1.card = B.1.card := by
    intro B
    exact (eK ⟨B.1.card, Finset.mem_Icc.mpr (block_card_bounds P₁ B.2)⟩ ⟨B, rfl⟩).2
  let eBlock : ∀ B : P₁.parts, B.1 ≃ (eParts B).1 := fun B ↦
    Fintype.equivOfCardEq (by simp [heParts_card B])
  let σ : Equiv.Perm (Fin n) :=
    (sigmaPartsEquivFin P₁).symm.trans
      ((Equiv.sigmaCongr eParts eBlock).trans (sigmaPartsEquivFin P₂))
  refine ⟨σ, ?_⟩
  ext A
  simp only [mapFinpartition, Finset.mem_image]
  have himg : ∀ B : P₁.parts, B.1.map σ.toEmbedding = (eParts B).1 := by
    intro B
    ext y
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hval : σ x = (eBlock B ⟨x, hx⟩).1 := by
        dsimp only [σ, Equiv.trans_apply]
        rw [sigmaPartsEquivFin_symm_eq P₁ B ⟨x, hx⟩]
        rfl
      rw [hval]
      exact (eBlock B ⟨x, hx⟩).2
    · intro hy
      let x := (eBlock B).symm ⟨y, hy⟩
      refine ⟨x.1, x.2, ?_⟩
      dsimp only [σ, Equiv.trans_apply]
      rw [sigmaPartsEquivFin_symm_eq P₁ B x]
      change (eBlock B ((eBlock B).symm ⟨y, hy⟩)).1 = y
      simp
  constructor
  · rintro ⟨B, hB, rfl⟩
    rw [himg ⟨B, hB⟩]
    exact (eParts ⟨B, hB⟩).2
  · intro hA
    refine ⟨(eParts.symm ⟨A, hA⟩).1, (eParts.symm ⟨A, hA⟩).2, ?_⟩
    rw [himg (eParts.symm ⟨A, hA⟩)]
    simp

/-- Size-preserving permutations of the parts of `P₀`. -/
private abbrev SizePerm {n : ℕ} (P₀ : Finpartition (Finset.univ : Finset (Fin n))) : Type :=
  { π : Equiv.Perm P₀.parts // ∀ B : P₀.parts, (π B).1.card = B.1.card }

private lemma card_sizePerm {n : ℕ} {c : ℕ → ℕ}
    (P₀ : Finpartition (Finset.univ : Finset (Fin n))) (hP₀ : HasBlockProfile P₀ c) :
    Nat.card (SizePerm P₀) = ∏ k ∈ Finset.Icc 1 n, (c k).factorial := by
  classical
  let eSize :
      SizePerm P₀ ≃ ∀ k : Finset.Icc 1 n, Equiv.Perm { B : P₀.parts // B.1.card = k.1 } :=
    { toFun := fun ⟨π, hπ⟩ k ↦
        { toFun := fun B ↦ ⟨π B.1, by rw [hπ B.1, B.2]⟩
          invFun := fun B ↦ ⟨π.symm B.1, by
            have h := hπ (π.symm B.1)
            simpa [B.2] using h.symm⟩
          left_inv := fun B ↦ by apply Subtype.ext; simp
          right_inv := fun B ↦ by apply Subtype.ext; simp }
      invFun := fun f ↦
        let decomp : P₀.parts ≃ Σ k : Finset.Icc 1 n, { B : P₀.parts // B.1.card = k.1 } :=
          { toFun := fun B ↦
              ⟨⟨B.1.card, Finset.mem_Icc.mpr (block_card_bounds P₀ B.2)⟩, ⟨B, rfl⟩⟩
            invFun := fun p ↦ p.2.1
            left_inv := fun _ ↦ rfl
            right_inv := fun ⟨k, ⟨B, hBk⟩⟩ ↦ by
              rcases k with ⟨k, hk⟩
              dsimp only at hBk
              subst hBk
              rfl }
        let π : Equiv.Perm P₀.parts :=
          decomp.trans ((Equiv.sigmaCongrRight f).trans decomp.symm)
        ⟨π, fun B ↦
          (f ⟨B.1.card, Finset.mem_Icc.mpr (block_card_bounds P₀ B.2)⟩ ⟨B, rfl⟩).2⟩
      left_inv := fun ⟨π, _⟩ ↦ by apply Subtype.ext; ext B; rfl
      right_inv := fun f ↦ by
        funext k
        ext ⟨B, hBk⟩
        rcases k with ⟨k, hk⟩
        dsimp only at hBk
        subst hBk
        rfl }
  rw [Nat.card_eq_fintype_card, Fintype.card_congr eSize, Fintype.card_pi]
  have hkCard : ∀ k : Finset.Icc 1 n,
      Fintype.card (Equiv.Perm { B : P₀.parts // B.1.card = k.1 }) = (c k.1).factorial := by
    intro k
    rw [Fintype.card_perm, Fintype.card_subtype]
    have hbij :
        (Finset.univ.filter fun B : P₀.parts ↦ B.1.card = k.1).card =
          (P₀.parts.filter fun B ↦ B.card = k.1).card := by
      refine Finset.card_nbij Subtype.val ?_ ?_ ?_
      · intro B hB
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
        exact ⟨B.2, hB⟩
      · intro _ _ _ _ h
        exact Subtype.ext h
      · intro B hB
        simp only [Finset.mem_coe, Finset.mem_filter] at hB
        refine ⟨⟨B, hB.1⟩, ?_, rfl⟩
        simp [hB.2]
    rw [hbij, (hasBlockProfile_iff P₀ c).mp hP₀ k.1 k.2]
  simp_rw [hkCard]
  exact Finset.prod_coe_sort (Finset.Icc 1 n) fun k ↦ (c k).factorial

private def stabToSizePerm {n : ℕ}
    (P₀ : Finpartition (Finset.univ : Finset (Fin n)))
    (s : { σ : Equiv.Perm (Fin n) // mapFinpartition σ P₀ = P₀ }) : SizePerm P₀ :=
  let σ := s.1
  let hσ := s.2
  let mapPart : P₀.parts → P₀.parts := fun B ↦
    ⟨B.1.map σ.toEmbedding, by
      have : B.1.map σ.toEmbedding ∈ (mapFinpartition σ P₀).parts :=
        Finset.mem_image.mpr ⟨B.1, B.2, rfl⟩
      rwa [hσ] at this⟩
  let mapPartInv : P₀.parts → P₀.parts := fun B ↦
    ⟨B.1.map σ⁻¹.toEmbedding, by
      have hinv : mapFinpartition σ⁻¹ P₀ = P₀ := by
        have h1 := congrArg (mapFinpartition σ⁻¹) hσ.symm
        rw [← mapFinpartition_mul, inv_mul_cancel, mapFinpartition_one] at h1
        exact h1
      have : B.1.map σ⁻¹.toEmbedding ∈ (mapFinpartition σ⁻¹ P₀).parts :=
        Finset.mem_image.mpr ⟨B.1, B.2, rfl⟩
      rwa [hinv] at this⟩
  let π : Equiv.Perm P₀.parts :=
    { toFun := mapPart
      invFun := mapPartInv
      left_inv := fun B ↦ by
        apply Subtype.ext
        ext x
        simp only [mapPart, mapPartInv, Finset.mem_map, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
          have : y = x := by
            have := congrArg (⇑σ) hxy
            simpa using this
          rwa [← this]
        · intro hx
          exact ⟨σ x, ⟨x, hx, rfl⟩, by simp⟩
      right_inv := fun B ↦ by
        apply Subtype.ext
        ext x
        simp only [mapPart, mapPartInv, Finset.mem_map, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
          have : y = x := by
            have := congrArg (⇑(σ⁻¹ : Equiv.Perm (Fin n))) hxy
            simpa using this
          rwa [← this]
        · intro hx
          exact ⟨σ⁻¹ x, ⟨x, hx, rfl⟩, by simp⟩ }
  ⟨π, fun B ↦ by simp [π, mapPart]⟩

private noncomputable def stabFiberInv {n : ℕ}
    (P₀ : Finpartition (Finset.univ : Finset (Fin n))) (π : SizePerm P₀)
    (g : ∀ B : P₀.parts, B.1 ≃ (π.1 B).1) : Equiv.Perm (Fin n) :=
  (sigmaPartsEquivFin P₀).symm.trans ((Equiv.sigmaCongr π.1 g).trans (sigmaPartsEquivFin P₀))

private lemma stabFiberInv_apply {n : ℕ}
    (P₀ : Finpartition (Finset.univ : Finset (Fin n))) (π : SizePerm P₀)
    (g : ∀ B : P₀.parts, B.1 ≃ (π.1 B).1) (B : P₀.parts) (x : B.1) :
    stabFiberInv P₀ π g x.1 = (g B x).1 := by
  dsimp only [stabFiberInv, Equiv.trans_apply]
  rw [sigmaPartsEquivFin_symm_eq P₀ B x]
  rfl

private lemma stabFiberInv_map_block {n : ℕ}
    (P₀ : Finpartition (Finset.univ : Finset (Fin n))) (π : SizePerm P₀)
    (g : ∀ B : P₀.parts, B.1 ≃ (π.1 B).1) (B : P₀.parts) :
    B.1.map (stabFiberInv P₀ π g).toEmbedding = (π.1 B).1 := by
  ext y
  simp only [Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [stabFiberInv_apply P₀ π g B ⟨x, hx⟩]
    exact (g B ⟨x, hx⟩).2
  · intro hy
    let x := (g B).symm ⟨y, hy⟩
    refine ⟨x.1, x.2, ?_⟩
    rw [stabFiberInv_apply P₀ π g B x]
    change (g B ((g B).symm ⟨y, hy⟩)).1 = y
    simp

private lemma card_stabilizer_fiber {n : ℕ}
    (P₀ : Finpartition (Finset.univ : Finset (Fin n))) (π : SizePerm P₀) :
    Nat.card { s : { σ : Equiv.Perm (Fin n) // mapFinpartition σ P₀ = P₀ } //
      stabToSizePerm P₀ s = π } = ∏ B ∈ P₀.parts, B.card.factorial := by
  classical
  let Stab := { σ : Equiv.Perm (Fin n) // mapFinpartition σ P₀ = P₀ }
  let toF : { s : Stab // stabToSizePerm P₀ s = π } → ∀ B : P₀.parts, B.1 ≃ (π.1 B).1 :=
    fun ⟨⟨σ, hσ⟩, hπ⟩ B ↦
      have hBeq : B.1.map σ.toEmbedding = (π.1 B).1 := by
        have := congrArg (fun p : SizePerm P₀ ↦ (p.1 B).1) hπ
        simpa [stabToSizePerm] using this
      { toFun := fun x ↦ ⟨σ x.1, hBeq ▸ Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨σ⁻¹ y.1, by
          have hy : y.1 ∈ B.1.map σ.toEmbedding := hBeq.symm ▸ y.2
          rw [Finset.mem_map] at hy
          obtain ⟨x, hx, hxy⟩ := hy
          have hxeq : σ⁻¹ y.1 = x := by rw [← hxy]; simp
          rwa [hxeq]⟩
        left_inv := fun x ↦ by apply Subtype.ext; simp
        right_inv := fun y ↦ by apply Subtype.ext; simp }
  let invF : (∀ B : P₀.parts, B.1 ≃ (π.1 B).1) → { s : Stab // stabToSizePerm P₀ s = π } :=
    fun g ↦
      have hσ : mapFinpartition (stabFiberInv P₀ π g) P₀ = P₀ := by
        ext A
        simp only [mapFinpartition, Finset.mem_image]
        constructor
        · rintro ⟨B, hB, rfl⟩
          rw [stabFiberInv_map_block P₀ π g ⟨B, hB⟩]
          exact (π.1 ⟨B, hB⟩).2
        · intro hA
          refine ⟨(π.1.symm ⟨A, hA⟩).1, (π.1.symm ⟨A, hA⟩).2, ?_⟩
          rw [stabFiberInv_map_block P₀ π g (π.1.symm ⟨A, hA⟩)]
          simp
      ⟨⟨stabFiberInv P₀ π g, hσ⟩, by
        apply Subtype.ext
        apply Equiv.ext
        intro B
        apply Subtype.ext
        exact stabFiberInv_map_block P₀ π g B⟩
  let eFib : { s : Stab // stabToSizePerm P₀ s = π } ≃ ∀ B : P₀.parts, B.1 ≃ (π.1 B).1 :=
    { toFun := toF
      invFun := invF
      left_inv := fun ⟨⟨σ, hσ⟩, hπ⟩ ↦ by
        apply Subtype.ext
        apply Subtype.ext
        apply Equiv.ext
        intro x
        have hmem : x ∈ P₀.parts.sup id := by rw [P₀.sup_parts]; exact Finset.mem_univ x
        rw [Finset.mem_sup] at hmem
        obtain ⟨B, hB, hxB⟩ := hmem
        exact stabFiberInv_apply P₀ π (toF ⟨⟨σ, hσ⟩, hπ⟩) ⟨B, hB⟩ ⟨x, hxB⟩
      right_inv := fun g ↦ by
        funext B
        apply Equiv.ext
        rintro ⟨x, hx⟩
        apply Subtype.ext
        exact stabFiberInv_apply P₀ π g B ⟨x, hx⟩ }
  rw [Nat.card_eq_fintype_card, Fintype.card_congr eFib, Fintype.card_pi]
  have hblockCard : ∀ B : P₀.parts, Fintype.card (B.1 ≃ (π.1 B).1) = B.1.card.factorial := by
    intro B
    have hsame : Fintype.card B.1 = Fintype.card (π.1 B).1 := by simp [π.2 B]
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl B.1) (Fintype.equivOfCardEq hsame).symm),
      Fintype.card_perm, Fintype.card_coe]
  simp_rw [hblockCard]
  exact Finset.prod_coe_sort P₀.parts fun B ↦ B.card.factorial

/-- Stabilizer of a partition `P₀` under the action of `Perm (Fin n)` has cardinality
`partitionDenom n c = ∏_{k=1}^n (k!)^{c_k} c_k!`. -/
private lemma card_stabilizer_finpartition {n : ℕ} {c : ℕ → ℕ}
    (P₀ : Finpartition (Finset.univ : Finset (Fin n))) (hP₀ : HasBlockProfile P₀ c) :
    Nat.card { σ : Equiv.Perm (Fin n) // mapFinpartition σ P₀ = P₀ } = partitionDenom n c := by
  classical
  let Stab := { σ : Equiv.Perm (Fin n) // mapFinpartition σ P₀ = P₀ }
  have hprodBlocks :
      ∏ B ∈ P₀.parts, B.card.factorial = ∏ k ∈ Finset.Icc 1 n, k.factorial ^ c k := by
    have hmaps : ∀ B ∈ P₀.parts, B.card ∈ Finset.Icc 1 n := fun B hB ↦
      Finset.mem_Icc.mpr (block_card_bounds P₀ hB)
    rw [← Finset.prod_fiberwise_of_maps_to hmaps]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hconst :
        ∏ B ∈ P₀.parts.filter (fun B ↦ B.card = k), B.card.factorial =
          ∏ _B ∈ P₀.parts.filter (fun B ↦ B.card = k), k.factorial :=
      Finset.prod_congr rfl fun B hB ↦ by rw [(Finset.mem_filter.mp hB).2]
    rw [hconst, Finset.prod_const, (hasBlockProfile_iff P₀ c).mp hP₀ k hk]
  have hsumStab : Fintype.card Stab =
      ∑ π : SizePerm P₀, (Finset.univ.filter fun s : Stab ↦ stabToSizePerm P₀ s = π).card := by
    simpa [Finset.card_univ] using Finset.card_eq_sum_card_fiberwise
      (f := stabToSizePerm P₀) (s := Finset.univ) (t := (Finset.univ : Finset (SizePerm P₀)))
      (fun _ _ ↦ Finset.mem_univ _)
  have hfib : ∀ π : SizePerm P₀,
      (Finset.univ.filter fun s : Stab ↦ stabToSizePerm P₀ s = π).card =
        ∏ k ∈ Finset.Icc 1 n, k.factorial ^ c k := by
    intro π
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, card_stabilizer_fiber P₀ π,
      hprodBlocks]
  rw [Nat.card_eq_fintype_card, hsumStab]
  simp_rw [hfib]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    card_sizePerm P₀ hP₀, mul_comm, ← Finset.prod_mul_distrib]
  rfl

/-- **Partition Counting Identity (Appendix A, Eq. (20), `main.tex:500`)**: for any valid
collision structure `c` (`∑_{k=1}^n k · c_k = n`), the number of unlabeled partitions of `Fin n`
with block-size profile `c` multiplied by `∏_{k=1}^n (k!)^{c_k} · c_k!` equals `n!`. -/
theorem card_finpartition_with_profile_mul {n : ℕ} {c : ℕ → ℕ}
    (hc : IsValidCollisionStructure n c) :
    Nat.card { P : Finpartition (Finset.univ : Finset (Fin n)) // HasBlockProfile P c } *
        partitionDenom n c = n.factorial := by
  classical
  obtain ⟨P₀, hP₀⟩ := exists_finpartition_of_isValidCollisionStructure hc
  let Profile := { P : Finpartition (Finset.univ : Finset (Fin n)) // HasBlockProfile P c }
  let orbitMap : Equiv.Perm (Fin n) → Profile := fun σ ↦
    ⟨mapFinpartition σ P₀, (mapFinpartition_hasBlockProfile σ P₀ c).mpr hP₀⟩
  have hfiberEq : ∀ P : Profile,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ orbitMap σ = P).card =
        partitionDenom n c := by
    intro P
    obtain ⟨σ₀, hσ₀⟩ := exists_perm_mapFinpartition hP₀ P.2
    let eShift :
        { σ : Equiv.Perm (Fin n) // orbitMap σ = P } ≃
          { τ : Equiv.Perm (Fin n) // mapFinpartition τ P₀ = P₀ } :=
      { toFun := fun ⟨σ, hσ⟩ ↦
          ⟨σ₀⁻¹ * σ, by
            have h1 : mapFinpartition σ P₀ = P.1 := congrArg Subtype.val hσ
            rw [mapFinpartition_mul, h1, ← hσ₀, ← mapFinpartition_mul, inv_mul_cancel,
              mapFinpartition_one]⟩
        invFun := fun ⟨τ, hτ⟩ ↦
          ⟨σ₀ * τ, by
            apply Subtype.ext
            dsimp only [orbitMap]
            rw [mapFinpartition_mul, hτ, hσ₀]⟩
        left_inv := fun ⟨σ, _⟩ ↦ by apply Subtype.ext; simp
        right_inv := fun ⟨τ, _⟩ ↦ by apply Subtype.ext; simp }
    have hcard :
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ orbitMap σ = P).card =
          Nat.card { σ : Equiv.Perm (Fin n) // orbitMap σ = P } := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hcard, Nat.card_congr eShift, card_stabilizer_finpartition P₀ hP₀]
  have htotal : Fintype.card (Equiv.Perm (Fin n)) =
      ∑ P : Profile, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ orbitMap σ = P).card := by
    simpa [Finset.card_univ] using Finset.card_eq_sum_card_fiberwise
      (f := orbitMap) (s := Finset.univ) (t := (Finset.univ : Finset Profile))
      (fun _ _ ↦ Finset.mem_univ _)
  rw [Fintype.card_perm, Fintype.card_fin] at htotal
  simp_rw [hfiberEq] at htotal
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card] at htotal
  exact htotal.symm

/-- Exact divisibility `∏_{k=1}^n (k!)^{c_k} c_k! ∣ n!` for any valid collision structure. -/
theorem partitionDenom_dvd_factorial {n : ℕ} {c : ℕ → ℕ} (hc : IsValidCollisionStructure n c) :
    partitionDenom n c ∣ n.factorial :=
  ⟨Nat.card { P : Finpartition (Finset.univ : Finset (Fin n)) // HasBlockProfile P c },
    (card_finpartition_with_profile_mul hc).symm.trans (mul_comm _ _)⟩

/-- **Exact Partition Count (Appendix A, Eq. (20), `main.tex:500`)**:
`#{P : Finpartition univ | HasBlockProfile P c} = W_partition(n, c⃗)`. -/
theorem card_finpartition_with_profile {n : ℕ} {c : ℕ → ℕ} (hc : IsValidCollisionStructure n c) :
    Nat.card { P : Finpartition (Finset.univ : Finset (Fin n)) // HasBlockProfile P c } =
      partitionWays n c := by
  unfold partitionWays
  rw [← card_finpartition_with_profile_mul hc, Nat.mul_div_cancel _ (partitionDenom_pos n c)]

/-! ### General Single-Round Collision Structure Formula (Eq. (16) & Eq. (21)) -/

/-- Closed-form probability formula `P(c⃗)` for observing collision structure `c⃗` in a single round
of `n` participants choosing uniformly from `m` slots (Eq. (16), `main.tex:394`; Appendix A,
Eq. (21), `main.tex:518`). -/
noncomputable def collisionStructureProbFormula (m n : ℕ) (c : ℕ → ℕ) : ℝ :=
  (1 / (m : ℝ) ^ n) *
    ((n.factorial : ℝ) * (m.factorial : ℝ) /
      (((m - totalOccupiedSlots n c).factorial : ℝ) *
        ∏ k ∈ Finset.Icc 1 n, ((k.factorial : ℝ) ^ c k * ((c k).factorial : ℝ))))

private noncomputable def assignFromEmb {m n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (emb : P.parts ↪ Fin m) :
    Fin n → Fin m :=
  fun i ↦ emb ((sigmaPartsEquivFin P).symm i).1

private lemma slotFiber_assignFromEmb {m n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (emb : P.parts ↪ Fin m) (B : P.parts) :
    slotFiber (assignFromEmb P emb) (emb B) = B.1 := by
  ext i
  rw [mem_slotFiber_iff]
  constructor
  · intro hfi
    have hBeq : ((sigmaPartsEquivFin P).symm i).1 = B := emb.injective hfi
    have hi : i = ((sigmaPartsEquivFin P).symm i).2.1 :=
      ((sigmaPartsEquivFin P).apply_symm_apply i).symm
    rw [hi, ← hBeq]
    exact ((sigmaPartsEquivFin P).symm i).2.2
  · intro hi
    dsimp only [assignFromEmb]
    rw [sigmaPartsEquivFin_symm_eq P B ⟨i, hi⟩]

private lemma fiberPartition_assignFromEmb {m n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (emb : P.parts ↪ Fin m) :
    fiberPartition (assignFromEmb P emb) = P := by
  ext B
  simp only [fiberPartition, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [mem_occupiedSlots_iff, slotOccupancy_pos_iff] at hs
    obtain ⟨i, rfl⟩ := hs
    let B₀ := ((sigmaPartsEquivFin P).symm i).1
    rw [show assignFromEmb P emb i = emb B₀ from rfl, slotFiber_assignFromEmb P emb B₀]
    exact B₀.2
  · intro hB
    refine ⟨emb ⟨B, hB⟩, ?_, slotFiber_assignFromEmb P emb ⟨B, hB⟩⟩
    rw [mem_occupiedSlots_iff, slotOccupancy_eq_card_slotFiber,
      slotFiber_assignFromEmb P emb ⟨B, hB⟩]
    exact (block_card_bounds P hB).1

private lemma card_assignments_with_fiberPartition (m n : ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    Nat.card { f : Fin n → Fin m // fiberPartition f = P } = placementWays m P.parts.card := by
  classical
  let toEmb : { f : Fin n → Fin m // fiberPartition f = P } → (P.parts ↪ Fin m) :=
    fun ⟨f, hf⟩ ↦
      let slotOf : P.parts → Fin m := fun B ↦
        have hne : B.1.Nonempty := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot B.2)
        f hne.choose
      have hinj : Function.Injective slotOf := by
        intro B₁ B₂ heq
        apply Subtype.ext
        have hmem₁ : B₁.1 ∈ (occupiedSlots f).image (slotFiber f) := hf ▸ B₁.2
        have hmem₂ : B₂.1 ∈ (occupiedSlots f).image (slotFiber f) := hf ▸ B₂.2
        rw [Finset.mem_image] at hmem₁ hmem₂
        obtain ⟨s₁, _, hs₁⟩ := hmem₁
        obtain ⟨s₂, _, hs₂⟩ := hmem₂
        have hne₁ : B₁.1.Nonempty := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot B₁.2)
        have hne₂ : B₂.1.Nonempty := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot B₂.2)
        have hc₁ : hne₁.choose ∈ slotFiber f s₁ := by rw [hs₁]; exact hne₁.choose_spec
        have hc₂ : hne₂.choose ∈ slotFiber f s₂ := by rw [hs₂]; exact hne₂.choose_spec
        have hs1eq : s₁ = slotOf B₁ := ((mem_slotFiber_iff f s₁ hne₁.choose).mp hc₁).symm
        have hs2eq : s₂ = slotOf B₂ := ((mem_slotFiber_iff f s₂ hne₂.choose).mp hc₂).symm
        rw [← hs₁, ← hs₂, hs1eq, hs2eq, heq]
      ⟨slotOf, hinj⟩
  let invEmb : (P.parts ↪ Fin m) → { f : Fin n → Fin m // fiberPartition f = P } :=
    fun emb ↦ ⟨assignFromEmb P emb, fiberPartition_assignFromEmb P emb⟩
  let eFib : { f : Fin n → Fin m // fiberPartition f = P } ≃ (P.parts ↪ Fin m) :=
    { toFun := toEmb
      invFun := invEmb
      left_inv := fun ⟨f, hf⟩ ↦ by
        apply Subtype.ext
        funext i
        dsimp only [invEmb, assignFromEmb, toEmb, Function.Embedding.coeFn_mk]
        let B := ((sigmaPartsEquivFin P).symm i).1
        have hiB : i ∈ B.1 := by
          have hi : i = ((sigmaPartsEquivFin P).symm i).2.1 :=
            ((sigmaPartsEquivFin P).apply_symm_apply i).symm
          rw [hi]
          exact ((sigmaPartsEquivFin P).symm i).2.2
        have hmem : B.1 ∈ (occupiedSlots f).image (slotFiber f) := hf ▸ B.2
        rw [Finset.mem_image] at hmem
        obtain ⟨s, _, hs⟩ := hmem
        have hne : B.1.Nonempty := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot B.2)
        have hchoose : hne.choose ∈ slotFiber f s := by rw [hs]; exact hne.choose_spec
        have hi' : i ∈ slotFiber f s := by rw [hs]; exact hiB
        rw [mem_slotFiber_iff] at hchoose hi'
        exact hchoose.trans hi'.symm
      right_inv := fun emb ↦ by
        apply Function.Embedding.ext
        intro B
        dsimp only [toEmb, invEmb, assignFromEmb, Function.Embedding.coeFn_mk]
        have hne : B.1.Nonempty := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot B.2)
        have hsymm :
            (sigmaPartsEquivFin P).symm hne.choose = ⟨B, ⟨hne.choose, hne.choose_spec⟩⟩ :=
          sigmaPartsEquivFin_symm_eq P B ⟨hne.choose, hne.choose_spec⟩
        change emb ((sigmaPartsEquivFin P).symm hne.choose).1 = emb B
        rw [hsymm] }
  rw [Nat.card_eq_fintype_card, Fintype.card_congr eFib]
  exact card_slot_embeddings (Fintype.card_coe P.parts)

/-- **Exact Count of Favorable Assignments (`main.tex:516`)**: the number of slot assignments
`f : Fin n → Fin m` realizing a valid collision structure `c` equals
`W_partition(n, c⃗) · W_placement(m, j)`. -/
theorem card_assignments_with_collisionStructure (m n : ℕ) {c : ℕ → ℕ}
    (hc : IsValidCollisionStructure n c) :
    Nat.card { f : Fin n → Fin m // HasCollisionStructure f c } =
      partitionWays n c * placementWays m (totalOccupiedSlots n c) := by
  classical
  let Assign := { f : Fin n → Fin m // HasCollisionStructure f c }
  let Profile := { P : Finpartition (Finset.univ : Finset (Fin n)) // HasBlockProfile P c }
  let toProfile : Assign → Profile := fun ⟨f, hf⟩ ↦
    ⟨fiberPartition f, (fiberPartition_hasBlockProfile f c).mpr hf⟩
  have hsum : Fintype.card Assign =
      ∑ P : Profile, (Finset.univ.filter fun a : Assign ↦ toProfile a = P).card := by
    simpa [Finset.card_univ] using Finset.card_eq_sum_card_fiberwise
      (f := toProfile) (s := Finset.univ) (t := (Finset.univ : Finset Profile))
      (fun _ _ ↦ Finset.mem_univ _)
  have hfib : ∀ P : Profile,
      (Finset.univ.filter fun a : Assign ↦ toProfile a = P).card =
        placementWays m (totalOccupiedSlots n c) := by
    intro P
    let eShift : { a : Assign // toProfile a = P } ≃
        { f : Fin n → Fin m // fiberPartition f = P.1 } :=
      { toFun := fun ⟨⟨f, _⟩, hP⟩ ↦ ⟨f, congrArg Subtype.val hP⟩
        invFun := fun ⟨f, hP⟩ ↦
          ⟨⟨f, (fiberPartition_hasBlockProfile f c).mp (hP.symm ▸ P.2)⟩, Subtype.ext hP⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr eShift,
      card_assignments_with_fiberPartition m n P.1, card_parts_of_hasBlockProfile P.2]
  rw [Nat.card_eq_fintype_card, hsum]
  simp_rw [hfib]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    card_finpartition_with_profile hc]

/-- **General Single-Round Collision Structure Probability (Eq. (16) & Appendix A Eq. (21),
`main.tex:394,518`)**: under uniform independent slot selection `f ← Uniform(Fin n → Fin m)`,
the exact probability of realizing collision structure `c⃗` equals
`(1 / m^n) · (n! · m!) / ((m - j)! · ∏_{k=1}^n (k!)^{c_k} c_k!)`. -/
theorem prob_collisionStructure (m n : ℕ) [NeZero m] {c : ℕ → ℕ}
    (hc : IsValidCollisionStructure n c) (hj : totalOccupiedSlots n c ≤ m) :
    ((uniformOfFintype (Fin n → Fin m)).toOuterMeasure { f | HasCollisionStructure f c }).toReal =
      collisionStructureProbFormula m n c := by
  classical
  have hm : 0 < m := NeZero.pos m
  rw [toOuterMeasure_uniform_toReal]
  have hcardAll : Fintype.card (Fin n → Fin m) = m ^ n := by simp
  have hfilt :
      (Finset.univ.filter fun f : Fin n → Fin m ↦ f ∈ { f | HasCollisionStructure f c }).card =
        partitionWays n c * placementWays m (totalOccupiedSlots n c) := by
    have h1 :
        (Finset.univ.filter fun f : Fin n → Fin m ↦ f ∈ { f | HasCollisionStructure f c }).card =
          Nat.card { f : Fin n → Fin m // HasCollisionStructure f c } := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rfl
    rw [h1, card_assignments_with_collisionStructure m n hc]
  rw [hcardAll, hfilt, Nat.cast_pow, Nat.cast_mul]
  have hpartMul : partitionWays n c * partitionDenom n c = n.factorial := by
    rw [← card_finpartition_with_profile hc]
    exact card_finpartition_with_profile_mul hc
  have hplaceMul :
      placementWays m (totalOccupiedSlots n c) * (m - totalOccupiedSlots n c).factorial =
        m.factorial :=
    (placementWays_eq_factorial_div hj).1
  have hdenomPos : (0 : ℝ) < (partitionDenom n c : ℝ) :=
    Nat.cast_pos.mpr (partitionDenom_pos n c)
  have hfactPos : (0 : ℝ) < ((m - totalOccupiedSlots n c).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpowPos : (0 : ℝ) < (m : ℝ) ^ n := by positivity
  have hdenomCast :
      (partitionDenom n c : ℝ) =
        ∏ k ∈ Finset.Icc 1 n, ((k.factorial : ℝ) ^ c k * ((c k).factorial : ℝ)) := by
    unfold partitionDenom
    push_cast
    rfl
  have hpartR : (partitionWays n c : ℝ) = (n.factorial : ℝ) / (partitionDenom n c : ℝ) := by
    have hmulR : (partitionWays n c : ℝ) * (partitionDenom n c : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast hpartMul
    exact eq_div_of_mul_eq (ne_of_gt hdenomPos) hmulR
  have hplaceR :
      (placementWays m (totalOccupiedSlots n c) : ℝ) =
        (m.factorial : ℝ) / ((m - totalOccupiedSlots n c).factorial : ℝ) := by
    have hmulR :
        (placementWays m (totalOccupiedSlots n c) : ℝ) *
            ((m - totalOccupiedSlots n c).factorial : ℝ) = (m.factorial : ℝ) := by
      exact_mod_cast hplaceMul
    exact eq_div_of_mul_eq (ne_of_gt hfactPos) hmulR
  unfold collisionStructureProbFormula
  rw [hpartR, hplaceR, ← hdenomCast]
  field_simp [ne_of_gt hdenomPos, ne_of_gt hfactPos, ne_of_gt hpowPos]

/-- Specializing Eq. (16) to the collision-free profile `c = (n, 0, ..., 0)` recovers the
no-collision probability `∏_{k=1}^{n-1} (1 - k / m)` from Eq. (15). -/
theorem prob_collisionStructure_noCollision {m n : ℕ} (hm : 0 < m) (hnm : n ≤ m) :
    collisionStructureProbFormula m n (fun k ↦ if k = 1 then n else 0) =
      ∏ k ∈ Finset.Ico 1 n, (1 - (k : ℝ) / (m : ℝ)) := by
  let c : ℕ → ℕ := fun k ↦ if k = 1 then n else 0
  have hj : totalOccupiedSlots n c = n := by
    rw [totalOccupiedSlots_eq]
    cases n with
    | zero => simp [c]
    | succ n =>
      have hmem : 1 ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos n⟩
      rw [Finset.sum_eq_single 1]
      · simp [c]
      · intro k _ hk1
        simp [c, hk1]
      · intro hnot
        exact absurd hmem hnot
  have hdenom :
      ∏ k ∈ Finset.Icc 1 n, ((k.factorial : ℝ) ^ c k * ((c k).factorial : ℝ)) =
        (n.factorial : ℝ) := by
    cases n with
    | zero => simp [c]
    | succ n =>
      have hmem : 1 ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos n⟩
      rw [Finset.prod_eq_single 1]
      · simp [c]
      · intro k _ hk1
        simp [c, hk1]
      · intro hnot
        exact absurd hmem hnot
  unfold collisionStructureProbFormula
  rw [hj, hdenom]
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hmnf : ((m - n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - n))
  have hm0 : (m : ℝ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm))
  have hdesc : (m.descFactorial n : ℝ) * ((m - n).factorial : ℝ) = (m.factorial : ℝ) := by
    exact_mod_cast descFactorial_mul_sub_factorial hnm
  rw [← descFactorial_div_pow_eq_prod hm n, ← hdesc]
  field_simp [hnf, hmnf, hm0]

/-- Formula evaluation lemma for `collisionStructureProbFormula` (for use in downstream modules). -/
theorem collisionStructureProbFormula_eq (m n : ℕ) (c : ℕ → ℕ) :
    collisionStructureProbFormula m n c =
      (1 / (m : ℝ) ^ n) *
        ((n.factorial : ℝ) * (m.factorial : ℝ) /
          (((m - totalOccupiedSlots n c).factorial : ℝ) *
            ∏ k ∈ Finset.Icc 1 n, ((k.factorial : ℝ) ^ c k * ((c k).factorial : ℝ)))) := by rfl

end Papers.arxiv_2511_15272
