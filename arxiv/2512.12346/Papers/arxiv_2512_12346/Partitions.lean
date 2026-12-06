module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Aritram Dhar, "On
   Glaisher's Partition Theorem", arXiv:2512.12346, https://arxiv.org/abs/2512.12346. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Partition Families for Glaisher's Theorem and Residue Refinements

This module formalizes the partition families $A_m(n)$, $B_m(n)$, $B_m^{(j)}(n)$, $C_m(n)$, and
$D_m(n)$ along with Euler's theorem, Glaisher's theorem, the residue decomposition of $B_m(n)$,
and basic combinatorial bounds and evaluations from George E. Andrews and Aritram Dhar,
*On Glaisher's Partition Theorem* (`arXiv:2512.12346v3`).

## Main declarations

* `glaisherA`, `glaisherB`, `glaisherA_two_eq_glaisherB_two`, `glaisherA_eq_glaisherB`: $A_m(n)$,
  $B_m(n)$, Euler's theorem, and Glaisher's theorem.
* `glaisherBModFinset`, `glaisherBMod`, `glaisherBMod_zero_mid`,
  `glaisherB_eq_sum_glaisherBMod`, `glaisherB_zero_ne_sum_glaisherBMod`,
  `not_forall_glaisherB_eq_sum_glaisherBMod`: residue refinement $B_m^{(j)}(n)$, residue
  decomposition for $n \ge 1$, and $n = 0$ boundary separation.
* `glaisherCFinset`, `glaisherC`, `glaisherC_zero`, `glaisherC_eq_zero_of_lt`: companion count
  $C_m(n)$ and small-$n$ vanishing.
* `IsSmallestPartExactPartition`, `glaisherDFinset`, `glaisherD`, `mem_glaisherDFinset`,
  `glaisherD_eq_sum_range`, `glaisherD_zero_right`, `glaisherD_one_right`: nonnegative-part
  count $D_m(n)$ and its smallest-part fiber decomposition.

## Formalization notes

* **Eq. `(1.4)` (`Andrews-Kumar-Yee_generalization_v1.tex:106`)**: `glaisherB_eq_sum_glaisherBMod`
  explicitly includes `hn : 1 ≤ n`. At $n = 0$, the empty partition of $0$ contributes $B_m(0) = 1$,
  whereas an empty partition has no largest part so every $B_m^{(j)}(0) = 0$ and the residue sum
  is $0 \ne 1$ (`glaisherB_zero_ne_sum_glaisherBMod`, `not_forall_glaisherB_eq_sum_glaisherBMod`).
* **Eq. `(1.7)` base-$q^m$ repair**: see `ErrorSeries.lean` and `README.md` for the
  Section-2-faithful base-$q^m$ expression `(q^{m(n+1)}; q^m)_\infty` and literal base-$q$
  counterexamples.
-/

public section

namespace Papers.arxiv_2512_12346

open Finset

/-! ### 1. Partition counts A_m(n) and B_m(n), Euler's theorem, and Glaisher's theorem -/

/-- `glaisherA m n` ($A_m(n)$) counts partitions of `n` in which every part repeats `< m` times. -/
def glaisherA (m n : ℕ) : ℕ := #(Nat.Partition.countRestricted n m)

/-- Definitional unfolding of `glaisherA`. -/
theorem glaisherA_def (m n : ℕ) : glaisherA m n = #(Nat.Partition.countRestricted n m) := by
  rw [glaisherA]

@[simp, grind =]
theorem glaisherA_zero_right (m : ℕ) : glaisherA m 0 = 1 := by
  have heq : Nat.Partition.countRestricted 0 m = Finset.univ := by
    ext p
    simp [Nat.Partition.countRestricted]
  rw [glaisherA_def, heq, Finset.card_univ, Fintype.card_unique]

@[simp, grind =]
theorem glaisherA_two (n : ℕ) : glaisherA 2 n = #(Nat.Partition.distincts n) := by
  rw [glaisherA_def, Nat.Partition.countRestricted_two]

/-- `glaisherB m n` ($B_m(n)$) counts partitions of `n` into parts not divisible by `m`. -/
def glaisherB (m n : ℕ) : ℕ := #(Nat.Partition.restricted n (¬ m ∣ ·))

/-- Definitional unfolding of `glaisherB`. -/
theorem glaisherB_def (m n : ℕ) : glaisherB m n = #(Nat.Partition.restricted n (¬ m ∣ ·)) := by
  rw [glaisherB]

@[simp, grind =]
theorem glaisherB_zero_right (m : ℕ) : glaisherB m 0 = 1 := by
  have heq : Nat.Partition.restricted 0 (¬ m ∣ ·) = Finset.univ := by
    ext p
    simp [Nat.Partition.restricted]
  rw [glaisherB_def, heq, Finset.card_univ, Fintype.card_unique]

@[simp, grind =]
theorem glaisherB_two (n : ℕ) : glaisherB 2 n = #(Nat.Partition.odds n) := by
  simp_rw [glaisherB_def, Nat.Partition.odds, even_iff_two_dvd]

/-- **Euler's partition theorem**: for every $n \in \mathbb{N}$, `glaisherA 2 n = glaisherB 2 n`. -/
theorem glaisherA_two_eq_glaisherB_two (n : ℕ) : glaisherA 2 n = glaisherB 2 n := by
  rw [glaisherA_two, glaisherB_two, Nat.Partition.card_odds_eq_card_distincts]

/-- **Glaisher's partition theorem**: for $m \ge 2$ and $n \in \mathbb{N}$,
`glaisherA m n = glaisherB m n`. -/
theorem glaisherA_eq_glaisherB {m : ℕ} (hm : 2 ≤ m) (n : ℕ) : glaisherA m n = glaisherB m n := by
  rw [glaisherA_def, glaisherB_def,
    Nat.Partition.card_restricted_eq_card_countRestricted n (Nat.zero_lt_of_lt hm)]

/-! ### 2. Residue refinement B_m^(j)(n) by largest part modulo m -/

/-- Finset of nonempty $m$-regular partitions of `n` with largest part congruent to `j` mod `m`. -/
def glaisherBModFinset (m j n : ℕ) : Finset n.Partition :=
  (Nat.Partition.restricted n (¬ m ∣ ·)).filter (fun p ↦ p.parts ≠ 0 ∧ p.largestPart % m = j)

/-- Definitional unfolding of `glaisherBModFinset`. -/
theorem glaisherBModFinset_def (m j n : ℕ) :
    glaisherBModFinset m j n = (Nat.Partition.restricted n (¬ m ∣ ·)).filter
      (fun p ↦ p.parts ≠ 0 ∧ p.largestPart % m = j) := by
  rw [glaisherBModFinset]

@[simp, grind =]
theorem mem_glaisherBModFinset {m j n : ℕ} {p : n.Partition} :
    p ∈ glaisherBModFinset m j n ↔
      (∀ x ∈ p.parts, ¬ m ∣ x) ∧ p.parts ≠ 0 ∧ p.largestPart % m = j := by
  simp [glaisherBModFinset_def, Nat.Partition.restricted]

@[simp, grind =]
theorem glaisherBModFinset_zero_right (m j : ℕ) : glaisherBModFinset m j 0 = ∅ := by
  ext p
  simp

/-- `glaisherBMod m j n` ($B_m^{(j)}(n)$) counts nonempty $m$-regular partitions of `n` whose
largest part is congruent to `j` modulo `m`. -/
def glaisherBMod (m j n : ℕ) : ℕ := #(glaisherBModFinset m j n)

/-- Definitional unfolding of `glaisherBMod`. -/
theorem glaisherBMod_def (m j n : ℕ) : glaisherBMod m j n = #(glaisherBModFinset m j n) := by
  rw [glaisherBMod]

@[simp, grind =]
theorem glaisherBMod_zero_right (m j : ℕ) : glaisherBMod m j 0 = 0 := by simp [glaisherBMod_def]

private theorem not_dvd_iff_mod_mem_Icc {m x : ℕ} (hm : 2 ≤ m) :
    ¬ m ∣ x ↔ x % m ∈ Finset.Icc 1 (m - 1) := by
  rw [Nat.dvd_iff_mod_eq_zero, Finset.mem_Icc]
  have hmod := Nat.mod_lt x (Nat.zero_lt_of_lt hm)
  omega

private theorem parts_ne_zero_of_pos {n : ℕ} (hn : 1 ≤ n) (p : n.Partition) : p.parts ≠ 0 := by
  intro h0
  have hsum := p.parts_sum
  rw [h0, Multiset.sum_zero] at hsum
  omega

/-- For $m \ge 2$, no nonempty $m$-regular partition has largest part congruent to $0$ mod $m$. -/
theorem glaisherBMod_zero_mid {m n : ℕ} (hm : 2 ≤ m) : glaisherBMod m 0 n = 0 := by
  rw [glaisherBMod_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_glaisherBModFinset] at hp
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0
    exact hp.2.1 (Nat.Partition.partition_zero_parts p)
  have hmem := (not_dvd_iff_mod_mem_Icc hm).mp (hp.1 _ (Nat.Partition.largestPart_mem_parts hn p))
  rw [hp.2.2, Finset.mem_Icc] at hmem
  omega

/-- For $m \ge 2$ and $n \ge 1$, partitioning `Nat.Partition.restricted n (¬ m ∣ ·)` by
`p.largestPart % m` decomposes `glaisherB m n` as $\sum_{j=1}^{m-1} B_m^{(j)}(n)$. -/
theorem glaisherB_eq_sum_glaisherBMod {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    glaisherB m n = ∑ j ∈ Finset.Icc 1 (m - 1), glaisherBMod m j n := by
  rw [glaisherB_def]
  have hmaps : ∀ p ∈ Nat.Partition.restricted n (¬ m ∣ ·),
      p.largestPart % m ∈ Finset.Icc 1 (m - 1) := fun p hp ↦
    (not_dvd_iff_mod_mem_Icc hm).mp
      ((Finset.mem_filter.mp hp).2 _ (Nat.Partition.largestPart_mem_parts hn p))
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [glaisherBMod_def, glaisherBModFinset_def]
  congr 1
  ext p
  simp [parts_ne_zero_of_pos hn p]

/-- At $n = 0$, the empty partition of `0` belongs to `glaisherB m 0` (`1`) but has no largest
part, so every `glaisherBMod m j 0` vanishes and eq. `(1.4)` fails at `n = 0`. -/
theorem glaisherB_zero_ne_sum_glaisherBMod (m : ℕ) :
    glaisherB m 0 ≠ ∑ j ∈ Finset.Icc 1 (m - 1), glaisherBMod m j 0 := by
  simp

/-- Sharpness of the `1 ≤ n` guard in `glaisherB_eq_sum_glaisherBMod`: eq. `(1.4)` does not
hold unconditionally at `n = 0`. -/
theorem not_forall_glaisherB_eq_sum_glaisherBMod :
    ¬ ∀ m : ℕ, 2 ≤ m → ∀ n : ℕ,
      glaisherB m n = ∑ j ∈ Finset.Icc 1 (m - 1), glaisherBMod m j n := by
  intro h
  exact glaisherB_zero_ne_sum_glaisherBMod 2 (h 2 le_rfl 0)

/-! ### 3. Partition count C_m(n) -/

/-- Finset of partitions of `n` whose largest part is divisible by `m` and in which every part at
most `p.largestPart / m` repeats fewer than `m` times. -/
def glaisherCFinset (m n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦
    m ∣ p.largestPart ∧ ∀ x ∈ p.parts, x ≤ p.largestPart / m → p.parts.count x < m

/-- Definitional unfolding of `glaisherCFinset`. -/
theorem glaisherCFinset_def (m n : ℕ) :
    glaisherCFinset m n = Finset.univ.filter fun p ↦
      m ∣ p.largestPart ∧ ∀ x ∈ p.parts, x ≤ p.largestPart / m → p.parts.count x < m := by
  rw [glaisherCFinset]

@[simp, grind =]
theorem mem_glaisherCFinset {m n : ℕ} {p : n.Partition} :
    p ∈ glaisherCFinset m n ↔
      m ∣ p.largestPart ∧ ∀ x ∈ p.parts, x ≤ p.largestPart / m → p.parts.count x < m := by
  simp [glaisherCFinset_def]

/-- `glaisherC m n` ($C_m(n)$) counts partitions of `n` whose largest part $m j$ is divisible by
`m` and whose parts at most $j$ repeat fewer than `m` times (with `glaisherC m 0 = 1`). -/
def glaisherC (m n : ℕ) : ℕ := #(glaisherCFinset m n)

/-- Definitional unfolding of `glaisherC`. -/
theorem glaisherC_def (m n : ℕ) : glaisherC m n = #(glaisherCFinset m n) := by
  rw [glaisherC]

@[simp, grind =]
theorem glaisherC_zero (m : ℕ) : glaisherC m 0 = 1 := by
  have heq : glaisherCFinset m 0 = Finset.univ := by
    ext p
    simp [glaisherCFinset_def]
  rw [glaisherC_def, heq, Finset.card_univ, Fintype.card_unique]

/-- For $1 \le n < m$, no partition of `n` has a positive largest part divisible by `m`. -/
theorem glaisherC_eq_zero_of_lt {m n : ℕ} (hn₀ : 1 ≤ n) (hnm : n < m) : glaisherC m n = 0 := by
  rw [glaisherC_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have hle₁ := Nat.le_of_dvd (Nat.Partition.largestPart_pos hn₀ p) (mem_glaisherCFinset.mp hp).1
  have hle₂ := Nat.Partition.largestPart_le p
  omega

/-! ### 4. Nonnegative-part partition count D_m(n) -/

/-- Predicate on `s : Multiset ℕ` stating that `s` sums to `n`, its smallest part occurs with
exact multiplicity `m`, and all strictly larger parts occur with multiplicity `< m`. -/
def IsSmallestPartExactPartition (m n : ℕ) (s : Multiset ℕ) : Prop :=
  s.sum = n ∧ ∃ a ∈ s, (∀ b ∈ s, a ≤ b) ∧ s.count a = m ∧ ∀ b ∈ s, b ≠ a → s.count b < m

/-- Definitional unfolding of `IsSmallestPartExactPartition`. -/
theorem isSmallestPartExactPartition_def (m n : ℕ) (s : Multiset ℕ) :
    IsSmallestPartExactPartition m n s ↔
      s.sum = n ∧ ∃ a ∈ s, (∀ b ∈ s, a ≤ b) ∧ s.count a = m ∧
        ∀ b ∈ s, b ≠ a → s.count b < m := by
  rw [IsSmallestPartExactPartition]

/-- Finset of nonnegative-part multisets summing to `n` in which the smallest part occurs `m`
times and every larger part repeats `< m` times (empty when `m = 0`). -/
def glaisherDFinset (m n : ℕ) : Finset (Multiset ℕ) :=
  if m = 0 then ∅
  else (Finset.range (n / m + 1)).biUnion fun a ↦
    ((Nat.Partition.countRestricted (n - m * a) m).filter
      (fun p ↦ ∀ x ∈ p.parts, a < x)).image (fun p ↦ Multiset.replicate m a + p.parts)

/-- Definitional unfolding of `glaisherDFinset`. -/
theorem glaisherDFinset_def (m n : ℕ) :
    glaisherDFinset m n = if m = 0 then ∅ else (Finset.range (n / m + 1)).biUnion fun a ↦
      ((Nat.Partition.countRestricted (n - m * a) m).filter
        (fun p ↦ ∀ x ∈ p.parts, a < x)).image (fun p ↦ Multiset.replicate m a + p.parts) := by
  rw [glaisherDFinset]

@[simp, grind =]
theorem glaisherDFinset_zero_left (n : ℕ) : glaisherDFinset 0 n = ∅ := by simp [glaisherDFinset_def]

/-- `glaisherD m n` ($D_m(n)$) counts partitions of `n` into nonnegative parts in which the
smallest part occurs exactly `m` times and every larger part repeats `< m` times. -/
def glaisherD (m n : ℕ) : ℕ := #(glaisherDFinset m n)

/-- Definitional unfolding of `glaisherD`. -/
theorem glaisherD_def (m n : ℕ) : glaisherD m n = #(glaisherDFinset m n) := by
  rw [glaisherD]

@[simp, grind =]
theorem glaisherD_zero_left (n : ℕ) : glaisherD 0 n = 0 := by simp [glaisherD_def]

/-- For $m \ge 1$, `s ∈ glaisherDFinset m n` iff `IsSmallestPartExactPartition m n s`. -/
theorem mem_glaisherDFinset {m n : ℕ} (hm : 1 ≤ m) {s : Multiset ℕ} :
    s ∈ glaisherDFinset m n ↔ IsSmallestPartExactPartition m n s := by
  have hm0 : m ≠ 0 := by omega
  simp only [glaisherDFinset_def, hm0, ↓reduceIte, isSmallestPartExactPartition_def,
    Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_filter,
    Nat.Partition.countRestricted]
  constructor
  · rintro ⟨a, ha_lt, p, ⟨⟨_, hp_cnt⟩, hp_gt⟩, rfl⟩
    have hma : m * a ≤ n := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hm).mp (Nat.lt_succ_iff.mp ha_lt)
    have ha_not : a ∉ p.parts := fun h ↦ (lt_irrefl a) (hp_gt a h)
    refine ⟨by rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum,
        Nat.add_sub_cancel' hma],
      a, Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨hm0, rfl⟩)),
      fun b hb ↦ (Multiset.mem_add.mp hb).elim
        (fun h ↦ (Multiset.mem_replicate.mp h).2.ge) (fun h ↦ (hp_gt b h).le),
      by rw [Multiset.count_add, Multiset.count_replicate_self,
          Multiset.count_eq_zero.mpr ha_not, add_zero], fun b hb hba ↦ ?_⟩
    simp only [Multiset.count_add, Multiset.count_replicate, hba.symm, ↓reduceIte, zero_add]
    exact (Multiset.mem_add.mp hb).elim
      (fun h ↦ absurd (Multiset.mem_replicate.mp h).2 hba) (hp_cnt b)
  · rintro ⟨hsum, a, _, ha_min, ha_cnt, hb_cnt⟩
    let r : Multiset ℕ := s.filter (· ≠ a)
    have hs_eq : Multiset.replicate m a + r = s := by
      ext x
      simp only [r, Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
      by_cases hxa : a = x
      · subst hxa
        simp [ha_cnt]
      · simp [hxa, Ne.symm hxa]
    have hr_gt : ∀ x ∈ r, a < x := fun x hx ↦
      lt_of_le_of_ne (ha_min x (Multiset.mem_filter.mp hx).1) (Multiset.mem_filter.mp hx).2.symm
    have hsum_split : m * a + r.sum = n := by
      have hcongr := congrArg Multiset.sum hs_eq
      rwa [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hsum] at hcongr
    have ha_range : a < n / m + 1 :=
      Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le hm).mpr (by
        rw [mul_comm]
        omega))
    let p : (n - m * a).Partition :=
      ⟨r, fun hx ↦ Nat.lt_of_le_of_lt (Nat.zero_le a) (hr_gt _ hx), by omega⟩
    refine ⟨a, ha_range, p, ⟨⟨Finset.mem_univ _, fun x hx ↦ ?_⟩, hr_gt⟩, hs_eq⟩
    obtain ⟨hxs, hne⟩ := Multiset.mem_filter.mp hx
    simpa [p, r, Multiset.count_filter, hne] using hb_cnt x hxs hne

/-- Smallest-part fiber sum decomposition of `glaisherD m n` for $m \ge 1$. -/
theorem glaisherD_eq_sum_range {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    glaisherD m n = ∑ j ∈ Finset.range (n / m + 1),
      #((Nat.Partition.countRestricted (n - m * j) m).filter (fun p ↦ ∀ x ∈ p.parts, j < x)) := by
  have hm0 : m ≠ 0 := by omega
  simp only [glaisherD_def, glaisherDFinset_def, hm0, ↓reduceIte]
  have hdisj : (Finset.range (n / m + 1) : Set ℕ).PairwiseDisjoint fun a ↦
      ((Nat.Partition.countRestricted (n - m * a) m).filter
        (fun p ↦ ∀ x ∈ p.parts, a < x)).image (fun p ↦ Multiset.replicate m a + p.parts) := by
    intro a₁ _ a₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro s hs₁ hs₂
    simp only [Finset.mem_image, Finset.mem_filter] at hs₁ hs₂
    obtain ⟨p₁, ⟨_, hp₁⟩, rfl⟩ := hs₁
    obtain ⟨p₂, ⟨_, hp₂⟩, heq⟩ := hs₂
    have hmem₁ : a₁ ∈ Multiset.replicate m a₂ + p₂.parts :=
      heq ▸ Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨hm0, rfl⟩))
    have hmem₂ : a₂ ∈ Multiset.replicate m a₁ + p₁.parts :=
      heq.symm ▸ Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨hm0, rfl⟩))
    exact hne (le_antisymm
      ((Multiset.mem_add.mp hmem₂).elim
        (fun h ↦ (Multiset.mem_replicate.mp h).2.ge) (fun h ↦ (hp₁ a₂ h).le))
      ((Multiset.mem_add.mp hmem₁).elim
        (fun h ↦ (Multiset.mem_replicate.mp h).2.ge) (fun h ↦ (hp₂ a₁ h).le)))
  rw [Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun j _ ↦
    Finset.card_image_of_injective _ fun _ _ heq ↦ Nat.Partition.ext (add_left_cancel heq)

/-- At $n = 0$ and $m \ge 1$, `glaisherD m 0 = 1`. -/
theorem glaisherD_zero_right {m : ℕ} (hm : 1 ≤ m) : glaisherD m 0 = 1 := by
  rw [glaisherD_eq_sum_range hm 0, Nat.zero_div, zero_add, Finset.range_one, Finset.sum_singleton,
    mul_zero, tsub_zero]
  have heq : (Nat.Partition.countRestricted 0 m).filter (fun p ↦ ∀ x ∈ p.parts, 0 < x) =
      Finset.univ := by
    ext p
    simp [Nat.Partition.countRestricted]
  rw [heq, Finset.card_univ, Fintype.card_unique]

/-- At $n = 1$ and $m \ge 2$, `glaisherD m 1 = 1`. -/
theorem glaisherD_one_right {m : ℕ} (hm : 2 ≤ m) : glaisherD m 1 = 1 := by
  rw [glaisherD_eq_sum_range (by omega) 1, Nat.div_eq_of_lt hm, zero_add, Finset.range_one,
    Finset.sum_singleton, mul_zero, tsub_zero]
  have heq : (Nat.Partition.countRestricted 1 m).filter (fun p ↦ ∀ x ∈ p.parts, 0 < x) =
      Finset.univ := by
    ext p
    simp only [Finset.mem_filter, Nat.Partition.countRestricted, Finset.mem_univ, true_and,
      iff_true]
    refine ⟨fun x hx ↦ ?_, fun _ hx ↦ p.parts_pos hx⟩
    rw [Nat.Partition.partition_one_parts p] at hx ⊢
    rw [Multiset.mem_singleton.mp hx, Multiset.count_singleton_self]
    omega
  rw [heq, Finset.card_univ, Fintype.card_unique]

/-! ### 5. Elementary combinatorial evaluations -/

@[simp, grind =]
theorem glaisherC_three_one : glaisherC 3 1 = 0 := glaisherC_eq_zero_of_lt le_rfl (by omega)
@[simp, grind =]
theorem glaisherD_three_one : glaisherD 3 1 = 1 := glaisherD_one_right (by omega)
@[simp, grind =]
theorem glaisherC_three_two : glaisherC 3 2 = 0 := glaisherC_eq_zero_of_lt (by omega) (by omega)
@[simp, grind =]
theorem glaisherC_four_one : glaisherC 4 1 = 0 := glaisherC_eq_zero_of_lt le_rfl (by omega)
@[simp, grind =]
theorem glaisherD_four_one : glaisherD 4 1 = 1 := glaisherD_one_right (by omega)
@[simp, grind =]
theorem glaisherC_four_two : glaisherC 4 2 = 0 := glaisherC_eq_zero_of_lt (by omega) (by omega)

@[simp, grind =]
theorem glaisherA_four_one : glaisherA 4 1 = 1 := by
  have heq : Nat.Partition.countRestricted 1 4 = Finset.univ := by
    ext p
    simp only [Nat.Partition.countRestricted, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    intro x hx
    rw [Nat.Partition.partition_one_parts p] at hx ⊢
    rw [Multiset.mem_singleton.mp hx, Multiset.count_singleton_self]
    omega
  rw [glaisherA_def, heq, Finset.card_univ, Fintype.card_unique]

@[simp, grind =]
theorem glaisherBMod_four_one_one : glaisherBMod 4 1 1 = 1 := by
  have heq : glaisherBModFinset 4 1 1 = Finset.univ := by
    ext p
    rw [mem_glaisherBModFinset, iff_true_intro (Finset.mem_univ p), iff_true]
    have hparts := Nat.Partition.partition_one_parts p
    have hmax : p.largestPart = 1 := by
      have h1 := Nat.Partition.largestPart_pos (n := 1) Nat.zero_lt_one p
      have h2 := Nat.Partition.largestPart_le p
      omega
    refine ⟨fun x hx ↦ ?_, ?_, by simp [hmax]⟩
    · rw [hparts, Multiset.mem_singleton] at hx
      subst hx
      omega
    · rw [hparts]
      simp
  rw [glaisherBMod_def, heq, Finset.card_univ, Fintype.card_unique]

@[simp, grind =]
theorem glaisherBMod_four_two_one : glaisherBMod 4 2 1 = 0 := by
  rw [glaisherBMod_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have h1 := Nat.Partition.largestPart_pos (n := 1) Nat.zero_lt_one p
  have h2 := Nat.Partition.largestPart_le p
  have hmod := (mem_glaisherBModFinset.mp hp).2.2
  omega

end Papers.arxiv_2512_12346
