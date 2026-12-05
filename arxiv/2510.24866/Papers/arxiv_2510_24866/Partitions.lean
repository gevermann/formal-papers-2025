module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Alminawi, "Covariance of
   Scattering Amplitudes from Counting Carefully", arXiv:2510.24866 (v3),
   https://arxiv.org/abs/2510.24866v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic

import Mathlib.Data.Multiset.ZeroCons

/-!
# Integer Partitions of Tree-Level Feynman Diagrams (Section 3.1)

Formalization of Section 3.1 (`counting.tex:336-433`) of Mohammad Alminawi,
*Covariance of Scattering Amplitudes from Counting Carefully*, `arXiv:2510.24866v3` (`CC BY 4.0`,
`counting.tex`).

## Main declarations

- `restrictedPartitions`, `restrictedPartitionCount`, `exactPartCount`: finsets and counts
  `p_k(n, r)` and `p_k(n)` of partitions of `n` into `k` parts of size at least `r` (resp. `1`).
- `restrictedPartitionsEquiv`, `restrictedPartitionCount_eq_exactPartCount`,
  `restrictedPartitionCount_eq_zero_of_lt`: bijective reduction `p_k(n, r) = p_k(n - k(r - 1))`
  (`counting.tex:406-408`).
- `restrictedPartitionCount_tree_eq`: tree-diagram specialization
  `p_k(n + 2k - 2, 3) = p_k(n - 2)` (`counting.tex:413-415`).
- `exactPartitionStepEquiv`, `exactPartCount_sub_two_eq`: bijective recursion
  `p_k(n - 2) = p_k(n - k - 2) + p_{k - 1}(n - 3)` (`counting.tex:418-420`).
- `partitionFour4`, `partitionFour31`, `partitionFour22`, `partitionFour211`, `partitionFour1111`,
  `exactPartCount_four_eq`, `restrictedPartitionCount_sixPoint_eq`: concrete 6-point example and
  witness partitions (`counting.tex:425-433`).
-/

public section

namespace Papers.arxiv_2510_24866

/-! ### Integer Partitions of Tree Diagrams (Section 3.1) -/

/-- The finset of partitions of `n` into `k` parts each of size at least `r`. -/
def restrictedPartitions (n k r : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦ p.parts.card = k ∧ ∀ a ∈ p.parts, r ≤ a

/-- Defining formula for `restrictedPartitions`. -/
theorem restrictedPartitions_def (n k r : ℕ) :
    restrictedPartitions n k r =
      Finset.univ.filter fun p : n.Partition ↦ p.parts.card = k ∧ ∀ a ∈ p.parts, r ≤ a := by
  rfl

/-- Membership characterization for `restrictedPartitions`. -/
@[grind =]
theorem mem_restrictedPartitions_iff {n k r : ℕ} {p : n.Partition} :
    p ∈ restrictedPartitions n k r ↔ p.parts.card = k ∧ ∀ a ∈ p.parts, r ≤ a := by
  simp [restrictedPartitions]

/-- Every partition into `k` parts automatically has all parts at least `1`. -/
theorem restrictedPartitions_one_eq (n k : ℕ) :
    restrictedPartitions n k 1 = Finset.univ.filter fun p : n.Partition ↦ p.parts.card = k := by
  ext p; simp only [mem_restrictedPartitions_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ ha ↦ p.parts_pos ha⟩⟩

/-- Number `p_k(n, r)` of partitions of `n` into `k` parts each of size at least `r`. -/
def restrictedPartitionCount (n k r : ℕ) : ℕ := (restrictedPartitions n k r).card

/-- Defining formula for `restrictedPartitionCount`. -/
theorem restrictedPartitionCount_def (n k r : ℕ) :
    restrictedPartitionCount n k r = (restrictedPartitions n k r).card := by rfl

/-- `restrictedPartitionCount` as the cardinality of a filtered finset. -/
theorem restrictedPartitionCount_eq_card (n k r : ℕ) :
    restrictedPartitionCount n k r =
      (Finset.univ.filter fun p : n.Partition ↦
        p.parts.card = k ∧ ∀ a ∈ p.parts, r ≤ a).card := by
  rfl

/-- Number `p_k(n)` of partitions of `n` into `k` positive parts. -/
def exactPartCount (n k : ℕ) : ℕ := restrictedPartitionCount n k 1

/-- Defining formula for `exactPartCount`. -/
theorem exactPartCount_def (n k : ℕ) :
    exactPartCount n k = restrictedPartitionCount n k 1 := by rfl

/-- Simplification rule reducing `restrictedPartitionCount n k 1` to `exactPartCount n k`. -/
@[simp]
theorem restrictedPartitionCount_one (n k : ℕ) :
    restrictedPartitionCount n k 1 = exactPartCount n k := by rfl

/-- `exactPartCount n k` counts all partitions of `n` with exactly `k` parts. -/
theorem exactPartCount_eq_card (n k : ℕ) :
    exactPartCount n k = (Finset.univ.filter fun p : n.Partition ↦ p.parts.card = k).card := by
  rw [exactPartCount_def, restrictedPartitionCount_def, restrictedPartitions_one_eq]

private lemma sum_map_sub_add_const {s : Multiset ℕ} {c : ℕ} (hc : ∀ a ∈ s, c ≤ a) :
    (s.map (· - c)).sum + s.card * c = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    have ha := hc a (Multiset.mem_cons_self a t)
    have hih := ih fun x hx ↦ hc x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.add_mul, one_mul]
    omega

private lemma sum_map_add_const (s : Multiset ℕ) (c : ℕ) :
    (s.map (· + c)).sum = s.sum + s.card * c := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons b t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih, Nat.add_mul, one_mul]
    omega

private lemma mul_le_sum_of_forall_le {s : Multiset ℕ} {r : ℕ} (hs : ∀ a ∈ s, r ≤ a) :
    s.card * r ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    have ha := hs a (Multiset.mem_cons_self a t)
    have hih := ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.card_cons, Multiset.sum_cons, Nat.add_mul, one_mul]; omega

private def mkRPart {n k r : ℕ} (s : Multiset ℕ) (hp : ∀ {a}, a ∈ s → 0 < a) (hs : s.sum = n)
    (hc : s.card = k) (hr : ∀ a ∈ s, r ≤ a) : ↥(restrictedPartitions n k r) :=
  ⟨⟨s, hp, hs⟩, mem_restrictedPartitions_iff.mpr ⟨hc, hr⟩⟩

/-- Bijection between partitions of `n` into `k` parts of size `≥ r` and partitions of
`n - k * (r - 1)` into `k` positive parts, given by subtracting/adding `r - 1` from each part. -/
def restrictedPartitionsEquiv (n k r : ℕ) (hr : 1 ≤ r) (hkn : k * (r - 1) ≤ n) :
    ↥(restrictedPartitions n k r) ≃ ↥(restrictedPartitions (n - k * (r - 1)) k 1) where
  toFun p :=
    have hp := mem_restrictedPartitions_iff.mp p.2
    mkRPart (p.1.parts.map (· - (r - 1)))
      (fun {b} hb ↦ by
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb; have := hp.2 a ha; omega)
      (by have hs := sum_map_sub_add_const (s := p.1.parts) (c := r - 1)
            fun a ha ↦ by have := hp.2 a ha; omega
          rw [p.1.parts_sum, hp.1] at hs; omega)
      (by simp [hp.1])
      (fun b hb ↦ by obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb; have := hp.2 a ha; omega)
  invFun q :=
    have hq := mem_restrictedPartitions_iff.mp q.2
    mkRPart (q.1.parts.map (· + (r - 1)))
      (fun {a} ha ↦ by
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha; have := q.1.parts_pos hb; omega)
      (by rw [sum_map_add_const, q.1.parts_sum, hq.1]; omega)
      (by simp [hq.1])
      (fun a ha ↦ by obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha; have := hq.2 b hb; omega)
  left_inv p := Subtype.ext <| Nat.Partition.ext <| by
    simp only [mkRPart, Multiset.map_map, Function.comp_apply]
    conv_rhs => rw [← Multiset.map_id' p.1.parts]
    exact Multiset.map_congr rfl fun a ha ↦ by
      have := (mem_restrictedPartitions_iff.mp p.2).2 a ha; omega
  right_inv _ := Subtype.ext <| Nat.Partition.ext <| by simp [mkRPart]

/-- Reduction identity for partitions with minimum part size:
`p_k(n, r) = p_k(n - k(r - 1))` when `1 ≤ r` and `k(r - 1) ≤ n`. -/
theorem restrictedPartitionCount_eq_exactPartCount (n k r : ℕ) (hr : 1 ≤ r)
    (hkn : k * (r - 1) ≤ n) :
    restrictedPartitionCount n k r = exactPartCount (n - k * (r - 1)) k := by
  rw [restrictedPartitionCount_def, exactPartCount_def, restrictedPartitionCount_def,
    ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (restrictedPartitionsEquiv n k r hr hkn)

/-- Vanishing of `p_k(n, r)` when `n < k * r`. -/
theorem restrictedPartitionCount_eq_zero_of_lt {n k r : ℕ} (hlt : n < k * r) :
    restrictedPartitionCount n k r = 0 := by
  rw [restrictedPartitionCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp; rw [mem_restrictedPartitions_iff] at hp
  have hle := mul_le_sum_of_forall_le hp.2; rw [hp.1, p.parts_sum] at hle; omega

/-- Tree diagram partition identity: partitioning `n + 2k - 2` into `k` parts of size `≥ 3`
equals partitioning `n - 2` into `k` positive parts when `n ≥ 2` and `k ≥ 1`. -/
theorem restrictedPartitionCount_tree_eq {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    restrictedPartitionCount (n + 2 * k - 2) k 3 = exactPartCount (n - 2) k := by
  have hkn : k * (3 - 1) ≤ n + 2 * k - 2 := by omega
  have heq : n + 2 * k - 2 - k * (3 - 1) = n - 2 := by omega
  rw [restrictedPartitionCount_eq_exactPartCount (n + 2 * k - 2) k 3 (by decide) hkn, heq]

/-- Bijective decomposition splitting partitions of `n - 2` into `k` parts according to whether
all parts are at least `2` (`1 ∉ p.parts`) or some part equals `1` (`1 ∈ p.parts`). -/
def exactPartitionStepEquiv (n k : ℕ) (hk : 1 ≤ k) (hn : k + 2 ≤ n) :
    ↥(restrictedPartitions (n - 2) k 1) ≃
      ↥(restrictedPartitions (n - k - 2) k 1) ⊕
        ↥(restrictedPartitions (n - 3) (k - 1) 1) where
  toFun p :=
    have hp := mem_restrictedPartitions_iff.mp p.2
    if h1 : 1 ∈ p.1.parts then
      Sum.inr <| mkRPart (p.1.parts.erase 1)
        (fun {hx} hmem ↦ p.1.parts_pos (p.1.parts.erase_subset 1 hmem))
        (by have hs := congrArg Multiset.sum (Multiset.cons_erase h1)
            simp only [Multiset.sum_cons, p.1.parts_sum] at hs; omega)
        (by rw [Multiset.card_erase_of_mem h1, hp.1, Nat.pred_eq_sub_one])
        (fun _ ha ↦ p.1.parts_pos (p.1.parts.erase_subset 1 ha))
    else
      have hpos : ∀ {b}, b ∈ p.1.parts.map (· - 1) → 1 ≤ b := fun {b} hb ↦ by
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
        have := p.1.parts_pos ha; have : a ≠ 1 := fun e ↦ h1 (e ▸ ha); omega
      Sum.inl <| mkRPart (p.1.parts.map (· - 1)) hpos
        (by have hs := sum_map_sub_add_const (s := p.1.parts) (c := 1) fun _ ha ↦ p.1.parts_pos ha
            rw [p.1.parts_sum, hp.1] at hs; omega)
        (by simp [hp.1]) (fun _ hb ↦ hpos hb)
  invFun
    | .inl q =>
      have hq := mem_restrictedPartitions_iff.mp q.2
      have hpos : ∀ {a}, a ∈ q.1.parts.map (· + 1) → 1 ≤ a := fun {a} ha ↦ by
        obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha; omega
      mkRPart (q.1.parts.map (· + 1)) hpos
        (by rw [sum_map_add_const, q.1.parts_sum, hq.1]; omega)
        (by simp [hq.1]) (fun _ ha ↦ hpos ha)
    | .inr q =>
      have hq := mem_restrictedPartitions_iff.mp q.2
      have hpos : ∀ {a}, a ∈ (1 ::ₘ q.1.parts) → 1 ≤ a := fun {a} ha ↦ by
        rcases Multiset.mem_cons.mp ha with rfl | ha' <;> [decide; exact q.1.parts_pos ha']
      mkRPart (1 ::ₘ q.1.parts) hpos
        (by simp only [Multiset.sum_cons, q.1.parts_sum]; omega)
        (by simp [hq.1]; omega) (fun _ ha ↦ hpos ha)
  left_inv p := by
    by_cases h1 : 1 ∈ p.1.parts
    · simp only [h1, ↓reduceDIte]; exact Subtype.ext (Nat.Partition.ext (Multiset.cons_erase h1))
    · simp only [h1, ↓reduceDIte]; apply Subtype.ext; apply Nat.Partition.ext
      simp only [mkRPart, Multiset.map_map, Function.comp_apply]
      conv_rhs => rw [← Multiset.map_id' p.1.parts]
      exact Multiset.map_congr rfl fun a ha ↦ by have := p.1.parts_pos ha; omega
  right_inv
    | .inl q => by
      have h1 : 1 ∉ q.1.parts.map (· + 1) := fun hm ↦ by
        obtain ⟨b, hb, heq⟩ := Multiset.mem_map.mp hm; have := q.1.parts_pos hb; omega
      simp only [mkRPart, h1, ↓reduceDIte, Sum.inl.injEq]
      exact Subtype.ext (Nat.Partition.ext (by simp))
    | .inr q => by
      have h1 : (1 : ℕ) ∈ (1 ::ₘ q.1.parts) := Multiset.mem_cons_self 1 q.1.parts
      simp only [mkRPart, h1, ↓reduceDIte, Sum.inr.injEq]
      exact Subtype.ext (Nat.Partition.ext (Multiset.erase_cons_head 1 q.1.parts))

/-- Partition recursion relation: `p_k(n - 2) = p_k(n - k - 2) + p_{k - 1}(n - 3)` for
`1 ≤ k` and `k + 2 ≤ n`. -/
theorem exactPartCount_sub_two_eq {n k : ℕ} (hk : 1 ≤ k) (hn : k + 2 ≤ n) :
    exactPartCount (n - 2) k = exactPartCount (n - k - 2) k + exactPartCount (n - 3) (k - 1) := by
  simp only [exactPartCount_def, restrictedPartitionCount_def,
    ← Fintype.card_coe, ← Fintype.card_sum]
  exact Fintype.card_congr (exactPartitionStepEquiv n k hk hn)

/-- Concrete witness partition `4 = 4` (`k = 1`). -/
def partitionFour4 : Nat.Partition 4 := Nat.Partition.indiscrete 4
/-- Concrete witness partition `4 = 3 + 1` (`k = 2`). -/
def partitionFour31 : Nat.Partition 4 := Nat.Partition.ofSums 4 {3, 1} (by decide)
/-- Concrete witness partition `4 = 2 + 2` (`k = 2`). -/
def partitionFour22 : Nat.Partition 4 := Nat.Partition.ofSums 4 {2, 2} (by decide)
/-- Concrete witness partition `4 = 2 + 1 + 1` (`k = 3`). -/
def partitionFour211 : Nat.Partition 4 := Nat.Partition.ofSums 4 {2, 1, 1} (by decide)
/-- Concrete witness partition `4 = 1 + 1 + 1 + 1` (`k = 4`). -/
def partitionFour1111 : Nat.Partition 4 := Nat.Partition.ofSums 4 {1, 1, 1, 1} (by decide)

@[simp] lemma partitionFour4_parts : partitionFour4.parts = {4} := by simp [partitionFour4]
@[simp] lemma partitionFour31_parts : partitionFour31.parts = {3, 1} := by
  simp [partitionFour31, Nat.Partition.ofSums, Multiset.filter_eq_self]
@[simp] lemma partitionFour22_parts : partitionFour22.parts = {2, 2} := by
  simp [partitionFour22, Nat.Partition.ofSums, Multiset.filter_eq_self]
@[simp] lemma partitionFour211_parts : partitionFour211.parts = {2, 1, 1} := by
  simp [partitionFour211, Nat.Partition.ofSums, Multiset.filter_eq_self]
@[simp] lemma partitionFour1111_parts : partitionFour1111.parts = {1, 1, 1, 1} := by
  simp [partitionFour1111, Nat.Partition.ofSums, Multiset.filter_eq_self]

private lemma partitionFour31_ne_partitionFour22 : partitionFour31 ≠ partitionFour22 := by
  intro h; have hm : (3 : ℕ) ∈ partitionFour31.parts := by simp
  rw [h, partitionFour22_parts] at hm; simp at hm

private lemma restrictedPartitions_four_one : restrictedPartitions 4 1 1 = {partitionFour4} := by
  ext p; rw [mem_restrictedPartitions_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hc, _⟩ ↦ ?_, by rintro rfl; simp⟩
  obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hc
  have hs := p.parts_sum; rw [ha, Multiset.sum_singleton] at hs
  exact Nat.Partition.ext (by simp [ha, hs])

private lemma restrictedPartitions_four_two :
    restrictedPartitions 4 2 1 = {partitionFour31, partitionFour22} := by
  ext p; rw [mem_restrictedPartitions_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hc, _⟩ ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hc
  have ha : 0 < a := p.parts_pos (by rw [hab]; simp)
  have hb : 0 < b := p.parts_pos (by rw [hab]; simp)
  have hs := p.parts_sum; rw [hab] at hs; simp only [Multiset.sum_pair] at hs
  rcases (by omega : (a = 3 ∧ b = 1) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 2)) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (Nat.Partition.ext (by simp [hab]))
  · exact Or.inl (Nat.Partition.ext (by rw [hab, partitionFour31_parts]; decide))
  · exact Or.inr (Nat.Partition.ext (by simp [hab]))

private lemma restrictedPartitions_four_three :
    restrictedPartitions 4 3 1 = {partitionFour211} := by
  ext p; rw [mem_restrictedPartitions_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hc, _⟩ ↦ ?_, by rintro rfl; simp⟩
  obtain ⟨a, b, c, habc⟩ := Multiset.card_eq_three.mp hc
  have ha : 0 < a := p.parts_pos (by rw [habc]; simp)
  have hb : 0 < b := p.parts_pos (by rw [habc]; simp)
  have hcp : 0 < c := p.parts_pos (by rw [habc]; simp)
  have hs := p.parts_sum; rw [habc] at hs; simp at hs
  rcases (by omega : (a = 2 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 2 ∧ c = 1) ∨
      (a = 1 ∧ b = 1 ∧ c = 2)) with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Nat.Partition.ext (by rw [habc, partitionFour211_parts])
  · exact Nat.Partition.ext (by rw [habc, partitionFour211_parts]; decide)
  · exact Nat.Partition.ext (by rw [habc, partitionFour211_parts]; decide)

private lemma restrictedPartitions_four_four :
    restrictedPartitions 4 4 1 = {partitionFour1111} := by
  ext p; rw [mem_restrictedPartitions_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hc, _⟩ ↦ ?_, by rintro rfl; simp⟩
  have hall : ∀ a ∈ p.parts, a = 1 := fun a ha ↦ by
    have h1 := p.parts_pos ha
    have hle := mul_le_sum_of_forall_le (s := p.parts.erase a) (r := 1) fun x hx ↦
      p.parts_pos (p.parts.erase_subset a hx)
    have hce : (p.parts.erase a).card = 3 := by rw [Multiset.card_erase_of_mem ha, hc]; decide
    have hse := congrArg Multiset.sum (Multiset.cons_erase ha)
    simp only [Multiset.sum_cons, p.parts_sum] at hse; omega
  have hrep := Multiset.eq_replicate_card.mpr hall; rw [hc] at hrep
  exact Nat.Partition.ext (by rw [hrep, partitionFour1111_parts]; decide)

/-- Exact 6-point partition counts (`p_1(4) = 1`, `p_2(4) = 2`, `p_3(4) = 1`, `p_4(4) = 1`). -/
theorem exactPartCount_four_eq :
    exactPartCount 4 1 = 1 ∧ exactPartCount 4 2 = 2 ∧
      exactPartCount 4 3 = 1 ∧ exactPartCount 4 4 = 1 := by
  simp only [exactPartCount_def, restrictedPartitionCount_def, restrictedPartitions_four_one,
    restrictedPartitions_four_two, restrictedPartitions_four_three,
    restrictedPartitions_four_four, Finset.card_singleton,
    Finset.card_pair partitionFour31_ne_partitionFour22, and_self]

/-- Matching minimum-part-`3` partition counts for 6-point tree diagrams (`k = 1, 2, 3, 4`). -/
theorem restrictedPartitionCount_sixPoint_eq :
    restrictedPartitionCount 6 1 3 = 1 ∧ restrictedPartitionCount 8 2 3 = 2 ∧
      restrictedPartitionCount 10 3 3 = 1 ∧ restrictedPartitionCount 12 4 3 = 1 := by
  have h4 := exactPartCount_four_eq
  exact ⟨(restrictedPartitionCount_tree_eq (n := 6) (k := 1) (by decide) (by decide)).trans h4.1,
    (restrictedPartitionCount_tree_eq (n := 6) (k := 2) (by decide) (by decide)).trans h4.2.1,
    (restrictedPartitionCount_tree_eq (n := 6) (k := 3) (by decide) (by decide)).trans h4.2.2.1,
    (restrictedPartitionCount_tree_eq (n := 6) (k := 4) (by decide) (by decide)).trans h4.2.2.2⟩

end Papers.arxiv_2510_24866
