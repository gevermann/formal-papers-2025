module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Bridoux, Christophe Crespelle, Thi
   Ha Duong Phan, Adrien Richard, "Dividing sums of cycles in the semiring of functional
   digraphs", arXiv:2504.11943, https://arxiv.org/abs/2504.11943, DOI:
   https://doi.org/10.1007/s11047-026-10065-w. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.Divisors
public import Papers.arxiv_2504_11943.CycleSum

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries on the Semiring of Sums of Cycles

Formalization of the integer-set operations, support laws, instances and partition bijections,
solution sets and solution counts, irreducibility criteria, size-lexicographic ordering, and
irreducible factorizations (including the Figure 3 non-unique factorization witness for $2C_2$)
from Sections 1 and 2 of `2026-01-07_div_R1.tex` (re-exporting
`FuncDigraph` and `CycleSum` so downstream modules can import `CycleSemiring` alone).

## Main declarations

- **Integer set operations and support laws**: `CycleSum.lcmFinset`, `CycleSum.finsetLcm`,
  `CycleSum.finsetGcd`, `CycleSum.divisorsFinset`, `CycleSum.scaleFinset`, `CycleSum.divFinset`,
  `CycleSum.DvdAll`, `CycleSum.support_mul`, `CycleSum.support_subset_divisorsFinset_mul`.
- **Instances and partition bijections**: `CycleSum.IsInstance`, `CycleSum.instanceSize`,
  `CycleSum.equivPartition`, `CycleSum.card_of_size_eq`, `CycleSum.restrictedCycles`,
  `CycleSum.restrictedCyclesEquivPartition`, `CycleSum.restrictedPartitionCount`.
- **Solutions and divisibility**: `CycleSum.solutionSet`, `CycleSum.solutions`,
  `CycleSum.mem_solutions_iff`, `CycleSum.size_eq_div_of_mem_solutions`, `CycleSum.solCount`,
  `CycleSum.dvd_iff_solutions_nonempty`.
- **Irreducibility and factorizations**: `CycleSum.irreducible_iff_of_size_ge_two`,
  `CycleSum.irreducible_cycle_iff`, `CycleSum.sizeLexLe`, `CycleSum.size_le_of_sizeLexLe`,
  `CycleSum.irreducibleFactorizations`, `CycleSum.factCount`,
  `CycleSum.factCount_cycle_two_add_cycle_two`.

## Source correspondence

- Section 1 (`lines 250-368`): irreducibility in $\mathbb{S}$
  (`CycleSum.irreducible_iff_of_size_ge_two`, `CycleSum.irreducible_cycle_iff`), factorizations
  (`CycleSum.irreducibleFactorizations`, `CycleSum.factCount`), and Figure 3 witness
  (`CycleSum.factCount_cycle_two_add_cycle_two`).
- Section 2 (`lines 392-432`): integer set operations (`lcmFinset`, `finsetLcm`, `finsetGcd`,
  `divisorsFinset`, `scaleFinset`, `divFinset`, `DvdAll`), support laws
  (`CycleSum.support_mul`; `CycleSum.support_subset_divisorsFinset_mul`), solutions
  (`CycleSum.solutions`, `CycleSum.solCount`), and partition
  bijections (`CycleSum.equivPartition`, `CycleSum.restrictedCyclesEquivPartition`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_11943

namespace CycleSum

/-! ### Section 2: Integer Set Operations and Support Laws -/

/-- Pairwise least common multiple set $I \lor J = \{i \lor j : i \in I, j \in J\}$. -/
def lcmFinset (I J : Finset ℕ) : Finset ℕ :=
  (I ×ˢ J).image fun p ↦ Nat.lcm p.1 p.2

/-- Membership in `lcmFinset I J`. -/
@[simp]
theorem mem_lcmFinset {I J : Finset ℕ} {m : ℕ} :
    m ∈ lcmFinset I J ↔ ∃ i ∈ I, ∃ j ∈ J, Nat.lcm i j = m := by
  simp only [lcmFinset, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨i, j, ⟨hi, hj⟩, h⟩ ↦ ⟨i, hi, j, hj, h⟩,
    fun ⟨i, hi, j, hj, h⟩ ↦ ⟨i, j, ⟨hi, hj⟩, h⟩⟩

/-- Commutativity of `lcmFinset`. -/
theorem lcmFinset_comm (I J : Finset ℕ) : lcmFinset I J = lcmFinset J I := by
  ext m
  simp only [mem_lcmFinset]
  exact ⟨fun ⟨i, hi, j, hj, h⟩ ↦ ⟨j, hj, i, hi, Nat.lcm_comm j i ▸ h⟩,
    fun ⟨j, hj, i, hi, h⟩ ↦ ⟨i, hi, j, hj, Nat.lcm_comm i j ▸ h⟩⟩

/-- Associativity of `lcmFinset`. -/
theorem lcmFinset_assoc (I J K : Finset ℕ) :
    lcmFinset (lcmFinset I J) K = lcmFinset I (lcmFinset J K) := by
  ext m
  simp only [mem_lcmFinset]
  constructor
  · rintro ⟨ab, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
    exact ⟨a, ha, Nat.lcm b c, ⟨b, hb, c, hc, rfl⟩, (Nat.lcm_assoc a b c).symm⟩
  · rintro ⟨a, ha, bc, ⟨b, hb, c, hc, rfl⟩, rfl⟩
    exact ⟨Nat.lcm a b, ⟨a, ha, b, hb, rfl⟩, c, hc, Nat.lcm_assoc a b c⟩

/-- Least common multiple $\bigvee I$ of a finite set of natural numbers (equal to `1` on `∅`). -/
def finsetLcm (I : Finset ℕ) : ℕ :=
  I.lcm id

/-- Every element of `I` divides `finsetLcm I`. -/
theorem dvd_finsetLcm {I : Finset ℕ} {i : ℕ} (hi : i ∈ I) : i ∣ finsetLcm I :=
  Finset.dvd_lcm hi

/-- `finsetLcm I` divides `m` iff every element of `I` divides `m`. -/
@[simp]
theorem finsetLcm_dvd_iff {I : Finset ℕ} {m : ℕ} :
    finsetLcm I ∣ m ↔ ∀ i ∈ I, i ∣ m :=
  Finset.lcm_dvd_iff

/-- `finsetLcm` of the empty set is `1`. -/
@[simp]
theorem finsetLcm_empty : finsetLcm ∅ = 1 := rfl

/-- `finsetLcm` of a singleton `{n}` is `n`. -/
@[simp]
theorem finsetLcm_singleton (n : ℕ) : finsetLcm {n} = n := by
  simp [finsetLcm]

/-- `finsetLcm I` is positive when every element of `I` is positive. -/
theorem finsetLcm_pos {I : Finset ℕ} (hI : ∀ i ∈ I, 0 < i) : 0 < finsetLcm I := by
  induction I using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    unfold finsetLcm at ih ⊢
    rw [Finset.lcm_insert]
    exact Nat.lcm_pos (hI a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hI i (Finset.mem_insert_of_mem hi))

/-- Greatest common divisor $\bigwedge I$ of a finite set of natural numbers (equal to `0` on
`∅`). -/
def finsetGcd (I : Finset ℕ) : ℕ :=
  I.gcd id

/-- `finsetGcd I` divides every element of `I`. -/
theorem finsetGcd_dvd {I : Finset ℕ} {i : ℕ} (hi : i ∈ I) : finsetGcd I ∣ i :=
  Finset.gcd_dvd hi

/-- `d` divides `finsetGcd I` iff `d` divides every element of `I`. -/
@[simp]
theorem dvd_finsetGcd_iff {I : Finset ℕ} {d : ℕ} :
    d ∣ finsetGcd I ↔ ∀ i ∈ I, d ∣ i :=
  Finset.dvd_gcd_iff

/-- `finsetGcd` of the empty set is `0`. -/
@[simp]
theorem finsetGcd_empty : finsetGcd ∅ = 0 := rfl

/-- `finsetGcd` of a singleton `{n}` is `n`. -/
@[simp]
theorem finsetGcd_singleton (n : ℕ) : finsetGcd {n} = n := by
  simp [finsetGcd]

/-- `finsetGcd I` is positive when `I` is nonempty and consists of positive integers. -/
theorem finsetGcd_pos {I : Finset ℕ} (hne : I.Nonempty) (hI : ∀ i ∈ I, 0 < i) :
    0 < finsetGcd I := by
  obtain ⟨i, hi⟩ := hne
  exact Nat.pos_of_dvd_of_pos (finsetGcd_dvd hi) (hI i hi)

/-- Set of positive divisors $\mathrm{div}(I) = \{d \ge 1 : \exists i \in I, d \mid i\}$
of elements of `I`. -/
def divisorsFinset (I : Finset ℕ) : Finset ℕ :=
  I.biUnion Nat.divisors

/-- Membership in `divisorsFinset I`. -/
@[simp]
theorem mem_divisorsFinset {I : Finset ℕ} {d : ℕ} :
    d ∈ divisorsFinset I ↔ ∃ i ∈ I, i ≠ 0 ∧ d ∣ i := by
  simp only [divisorsFinset, Finset.mem_biUnion, Nat.mem_divisors]
  exact ⟨fun ⟨i, hi, hd, hi0⟩ ↦ ⟨i, hi, hi0, hd⟩, fun ⟨i, hi, hi0, hd⟩ ↦ ⟨i, hi, hd, hi0⟩⟩

/-- A set of positive integers is contained in its divisor set `divisorsFinset I`. -/
theorem subset_divisorsFinset {I : Finset ℕ} (hI : ∀ i ∈ I, 0 < i) :
    I ⊆ divisorsFinset I := by
  intro i hi
  exact mem_divisorsFinset.mpr ⟨i, hi, (hI i hi).ne', dvd_rfl⟩

/-- Every element of `divisorsFinset I` is positive. -/
theorem pos_of_mem_divisorsFinset {I : Finset ℕ} {d : ℕ} (hd : d ∈ divisorsFinset I) :
    0 < d := by
  obtain ⟨i, _, hi0, hdi⟩ := mem_divisorsFinset.mp hd
  exact Nat.pos_of_dvd_of_pos hdi (Nat.pos_of_ne_zero hi0)

/-- Scaled integer set $k I = \{k i : i \in I\}$. -/
def scaleFinset (k : ℕ) (I : Finset ℕ) : Finset ℕ :=
  I.image (k * ·)

/-- Membership in `scaleFinset k I`. -/
@[simp]
theorem mem_scaleFinset {k : ℕ} {I : Finset ℕ} {m : ℕ} :
    m ∈ scaleFinset k I ↔ ∃ i ∈ I, k * i = m := by
  simp [scaleFinset]

/-- Quotient integer set $I / k = \{i / k : i \in I, k \mid i\}$. -/
def divFinset (I : Finset ℕ) (k : ℕ) : Finset ℕ :=
  (I.filter (k ∣ ·)).image (· / k)

/-- Membership in `divFinset I k`. -/
@[simp]
theorem mem_divFinset {I : Finset ℕ} {k m : ℕ} :
    m ∈ divFinset I k ↔ ∃ i ∈ I, k ∣ i ∧ i / k = m := by
  simp only [divFinset, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨i, ⟨hi, hki⟩, him⟩ ↦ ⟨i, hi, hki, him⟩,
    fun ⟨i, hi, hki, him⟩ ↦ ⟨i, ⟨hi, hki⟩, him⟩⟩

/-- Predicate $k \mid I$ stating that $k$ divides every element of `I`. -/
def DvdAll (k : ℕ) (I : Finset ℕ) : Prop :=
  ∀ i ∈ I, k ∣ i

/-- Unfolding equivalence for `DvdAll k I`. -/
@[simp]
theorem dvdAll_iff {k : ℕ} {I : Finset ℕ} :
    DvdAll k I ↔ ∀ i ∈ I, k ∣ i :=
  Iff.rfl

/-- `DvdAll k I` is equivalent to `k ∣ finsetGcd I`. -/
theorem dvdAll_iff_dvd_finsetGcd {k : ℕ} {I : Finset ℕ} :
    DvdAll k I ↔ k ∣ finsetGcd I :=
  dvd_finsetGcd_iff.symm

/-- Scaling `divFinset I k` by `k` recovers `I` when `DvdAll k I`. -/
theorem scaleFinset_divFinset {k : ℕ} {I : Finset ℕ} (h : DvdAll k I) :
    scaleFinset k (divFinset I k) = I := by
  ext m
  simp only [mem_scaleFinset, mem_divFinset]
  constructor
  · rintro ⟨_, ⟨i, hi, hki, rfl⟩, rfl⟩
    rwa [Nat.mul_div_cancel' hki]
  · intro hm
    exact ⟨m / k, ⟨m, hm, h m hm, rfl⟩, Nat.mul_div_cancel' (h m hm)⟩

/-- Dividing `scaleFinset k I` by `k > 0` recovers `I`. -/
theorem divFinset_scaleFinset {k : ℕ} (hk : 0 < k) (I : Finset ℕ) :
    divFinset (scaleFinset k I) k = I := by
  ext m
  simp only [mem_divFinset, mem_scaleFinset]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, _, rfl⟩
    rwa [Nat.mul_div_right i hk]
  · intro hm
    exact ⟨k * m, ⟨m, hm, rfl⟩, dvd_mul_right k m, Nat.mul_div_right m hk⟩

/-- Support of a product: $L(AB) = L(A) \lor L(B)$. -/
theorem support_mul (A B : CycleSum) :
    (A * B).support = lcmFinset A.support B.support := by
  ext l
  rw [mem_support_iff, mem_lcmFinset, coeff_mul_gcd]
  constructor
  · intro hpos
    by_contra hnone
    have hzero : (∑ a ∈ A.support, ∑ b ∈ B.support,
        if Nat.lcm a b = l then Nat.gcd a b * A.coeff a * B.coeff b else 0) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ by
        rw [ite_eq_right_iff]
        intro h
        exact False.elim (hnone ⟨a, ha, b, hb, h⟩)
    omega
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun x _ ↦ Nat.zero_le _) ha)
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun y _ ↦ Nat.zero_le _) hb)
    have ha' := pos_of_mem_support ha
    have hca := mem_support_iff.mp ha
    have hcb := mem_support_iff.mp hb
    simp [Nat.gcd_pos_of_pos_left b ha', hca, hcb]

/-- Support inclusion:
if $A \ne 0$, then $L(X) \subseteq \mathrm{div}(L(AX))$; similarly for $L(A)$ when $X \ne 0$. -/
theorem support_subset_divisorsFinset_mul {A X : CycleSum} (hA : A ≠ 0) :
    X.support ⊆ divisorsFinset (A * X).support := by
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty_iff.mp hA)
  intro x hx
  rw [mem_divisorsFinset, support_mul]
  refine ⟨Nat.lcm a x, mem_lcmFinset.mpr ⟨a, ha, x, hx, rfl⟩, ?_, Nat.dvd_lcm_right a x⟩
  exact (Nat.lcm_pos (pos_of_mem_support ha) (pos_of_mem_support hx)).ne'

/-- Left-factor support inclusion $L(A) \subseteq \mathrm{div}(L(AX))$ when $X \ne 0$. -/
theorem support_left_subset_divisorsFinset_mul {A X : CycleSum} (hX : X ≠ 0) :
    A.support ⊆ divisorsFinset (A * X).support := by
  rw [mul_comm]
  exact support_subset_divisorsFinset_mul hX

/-! ### Section 2: Instances and Partition Bijections -/

/-- A pair $(A, B)$ is a division instance if $A$ and $B$ are nonempty ($A \ne 0$ and $B \ne 0$). -/
def IsInstance (A B : CycleSum) : Prop :=
  A ≠ 0 ∧ B ≠ 0

/-- Unfolding equivalence for `IsInstance A B`. -/
@[simp]
theorem isInstance_iff {A B : CycleSum} :
    IsInstance A B ↔ A ≠ 0 ∧ B ≠ 0 :=
  Iff.rfl

/-- Target quotient size $n = |B| / |A|$ of a division instance $(A, B)$. -/
noncomputable def instanceSize (A B : CycleSum) : ℕ :=
  B.size / A.size

/-- Explicit formula for `instanceSize A B`. -/
theorem instanceSize_def (A B : CycleSum) :
    instanceSize A B = B.size / A.size :=
  rfl

/-- Multiset of cycle lengths of `A` (with multiplicity), all positive. -/
noncomputable def toMultisetNat (A : CycleSum) : Multiset ℕ :=
  Multiset.map PNat.val (Finsupp.toMultiset A.toFinsupp)

/-- Every cycle length in `toMultisetNat A` is positive. -/
theorem pos_of_mem_toMultisetNat {A : CycleSum} {l : ℕ} (hl : l ∈ A.toMultisetNat) :
    0 < l := by
  rw [toMultisetNat, Multiset.mem_map] at hl
  obtain ⟨p, _, rfl⟩ := hl
  exact p.pos

/-- The sum of `toMultisetNat A` equals `A.size`. -/
theorem sum_toMultisetNat (A : CycleSum) : A.toMultisetNat.sum = A.size := by
  have hsize : A.size = A.toFinsupp.sum fun l c ↦ (l : ℕ) * c := rfl
  rw [toMultisetNat, hsize]
  induction A.toFinsupp using Finsupp.induction with
  | zero => simp
  | single_add a c f _ _ ih =>
    rw [map_add, Multiset.map_add, Multiset.sum_add, ih, Finsupp.sum_add_index']
    · congr 1
      rw [Finsupp.toMultiset_single, Multiset.map_nsmul, Multiset.sum_nsmul,
        Multiset.map_singleton, Multiset.sum_singleton, smul_eq_mul, mul_comm,
        Finsupp.sum_single_index (by simp)]
    · intro x; simp
    · intro x b₁ b₂; rw [mul_add]

/-- Multiplicity in `toMultisetNat A` agrees with `A.coeff`. -/
theorem count_toMultisetNat (A : CycleSum) (l : ℕ) :
    Multiset.count l A.toMultisetNat = A.coeff l := by
  by_cases hl : 0 < l
  · have hc : A.coeff l = A.toFinsupp (Nat.toPNat l hl) := by simp [coeff_def, hl]
    rw [toMultisetNat, hc]
    have hval : l = (Nat.toPNat l hl : ℕ) := rfl
    conv_lhs => rw [hval]
    rw [Multiset.count_map_eq_count' PNat.val _ PNat.coe_injective, ← Multiset.toFinsupp_apply,
      Finsupp.toMultiset_toFinsupp]
  · have hl0 : l = 0 := Nat.eq_zero_of_not_pos hl
    subst hl0
    rw [coeff_zero_right, Multiset.count_eq_zero]
    intro h0
    exact Nat.lt_irrefl 0 (pos_of_mem_toMultisetNat h0)

/-- Membership in `toMultisetNat A` agrees with membership in `A.support`. -/
theorem mem_toMultisetNat_iff {A : CycleSum} {l : ℕ} :
    l ∈ A.toMultisetNat ↔ l ∈ A.support := by
  rw [← Multiset.count_pos, count_toMultisetNat, mem_support_iff]

/-- Construct a `CycleSum` from a multiset of positive natural numbers. -/
noncomputable def ofMultisetNat (m : Multiset ℕ) (hm : ∀ x ∈ m, 0 < x) : CycleSum :=
  ⟨Multiset.toFinsupp (Multiset.pmap (fun x hx ↦ Nat.toPNat x hx) m hm)⟩

private lemma pmap_toPNat_map_val (m : Multiset ℕ+) :
    Multiset.pmap (fun x hx ↦ Nat.toPNat x hx) (Multiset.map PNat.val m)
      (fun _ hx ↦ by obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp hx; exact p.pos) = m := by
  induction m using Multiset.induction_on with
  | empty => rfl
  | cons a m ih =>
    simp only [Multiset.map_cons, Multiset.pmap_cons]
    congr 1

private lemma map_val_pmap_toPNat (m : Multiset ℕ) (hm : ∀ x ∈ m, 0 < x) :
    Multiset.map PNat.val (Multiset.pmap (fun x hx ↦ Nat.toPNat x hx) m hm) = m := by
  induction m using Multiset.induction_on with
  | empty => rfl
  | cons a m ih =>
    simp only [Multiset.pmap_cons, Multiset.map_cons]
    congr 1
    exact ih _

private lemma ofMultisetNat_toMultisetNat (A : CycleSum) :
    ofMultisetNat A.toMultisetNat (fun _ hx ↦ pos_of_mem_toMultisetNat hx) = A := by
  apply CycleSum.ext
  change Multiset.toFinsupp (Multiset.pmap (fun x hx ↦ Nat.toPNat x hx)
    (Multiset.map PNat.val (Finsupp.toMultiset A.toFinsupp)) _) = A.toFinsupp
  rw [pmap_toPNat_map_val, Finsupp.toMultiset_toFinsupp]

private lemma toMultisetNat_ofMultisetNat (m : Multiset ℕ) (hm : ∀ x ∈ m, 0 < x) :
    (ofMultisetNat m hm).toMultisetNat = m := by
  change Multiset.map PNat.val (Finsupp.toMultiset (Multiset.toFinsupp _)) = m
  rw [Multiset.toFinsupp_toMultiset, map_val_pmap_toPNat]

/-- Bijection between sums of cycles of vertex count `n` and integer partitions of `n`. -/
noncomputable def equivPartition (n : ℕ) :
    {X : CycleSum // X.size = n} ≃ Nat.Partition n where
  toFun X :=
    { parts := X.1.toMultisetNat
      parts_pos := pos_of_mem_toMultisetNat
      parts_sum := (sum_toMultisetNat X.1).trans X.2 }
  invFun P :=
    ⟨ofMultisetNat P.parts (fun _ hx ↦ P.parts_pos hx), by
      rw [← sum_toMultisetNat, toMultisetNat_ofMultisetNat, P.parts_sum]⟩
  left_inv X := by exact Subtype.ext (ofMultisetNat_toMultisetNat X.1)
  right_inv P := by
    ext1
    exact toMultisetNat_ofMultisetNat P.parts _

/-- Finite set of all sums of cycles of vertex count `n`. -/
noncomputable def cyclesOfSize (n : ℕ) : Finset CycleSum :=
  (Finset.univ : Finset (Nat.Partition n)).map
    ⟨fun P ↦ ((equivPartition n).symm P).1, fun _ _ h ↦
      (equivPartition n).symm.injective (Subtype.ext h)⟩

/-- Membership in `cyclesOfSize n` is equivalent to `X.size = n`. -/
@[simp]
theorem mem_cyclesOfSize {n : ℕ} {X : CycleSum} :
    X ∈ cyclesOfSize n ↔ X.size = n := by
  rw [cyclesOfSize, Finset.mem_map]
  constructor
  · rintro ⟨P, _, rfl⟩
    exact ((equivPartition n).symm P).2
  · intro hX
    exact ⟨equivPartition n ⟨X, hX⟩, Finset.mem_univ _,
      congrArg Subtype.val ((equivPartition n).symm_apply_apply ⟨X, hX⟩)⟩

/-- Finiteness of sums of cycles of fixed vertex count `n`, with cardinality equal to the
partition number $p(n) = |\mathrm{Partition}(n)|$. -/
noncomputable instance fintypeCyclesOfSize (n : ℕ) : Fintype {X : CycleSum // X.size = n} :=
  Fintype.ofEquiv (Nat.Partition n) (equivPartition n).symm

/-- The number of sums of cycles of size `n` equals the partition number `p(n)`. -/
theorem card_of_size_eq (n : ℕ) :
    Fintype.card {X : CycleSum // X.size = n} = Fintype.card (Nat.Partition n) :=
  Fintype.card_congr (equivPartition n)

/-- Finite set of sums of cycles $X$ of vertex count `n` whose cycle lengths lie in `S`:
$\{X \in \mathbb{S} : |X| = n \text{ and } L(X) \subseteq S\}$. -/
noncomputable def restrictedCycles (n : ℕ) (S : Finset ℕ) : Finset CycleSum :=
  (cyclesOfSize n).filter fun X ↦ X.support ⊆ S

/-- Membership in `restrictedCycles n S`. -/
@[simp]
theorem mem_restrictedCycles {n : ℕ} {S : Finset ℕ} {X : CycleSum} :
    X ∈ restrictedCycles n S ↔ X.size = n ∧ X.support ⊆ S := by
  simp [restrictedCycles]

/-- Bijection between sums of cycles of size `n` with support in `S` and partitions of `n` whose
parts all belong to `S`. -/
noncomputable def restrictedCyclesEquivPartition (n : ℕ) (S : Finset ℕ) :
    {X : CycleSum // X ∈ restrictedCycles n S} ≃
      {P : Nat.Partition n // ∀ x ∈ P.parts, x ∈ S} where
  toFun X :=
    ⟨equivPartition n ⟨X.1, (mem_restrictedCycles.mp X.2).1⟩, fun x hx ↦
      (mem_restrictedCycles.mp X.2).2 (mem_toMultisetNat_iff.mp hx)⟩
  invFun P :=
    ⟨((equivPartition n).symm P.1).1, mem_restrictedCycles.mpr
      ⟨((equivPartition n).symm P.1).2, fun x hx ↦ by
        have hparts : ((equivPartition n).symm P.1).1.toMultisetNat = P.1.parts := by
          change (ofMultisetNat P.1.parts _).toMultisetNat = P.1.parts
          exact toMultisetNat_ofMultisetNat P.1.parts _
        exact P.2 x (hparts ▸ mem_toMultisetNat_iff.mpr hx)⟩⟩
  left_inv X := by
    apply Subtype.ext
    change ((equivPartition n).symm (equivPartition n ⟨X.1, (mem_restrictedCycles.mp X.2).1⟩)).1 =
      X.1
    exact congrArg Subtype.val
      ((equivPartition n).symm_apply_apply ⟨X.1, (mem_restrictedCycles.mp X.2).1⟩)
  right_inv P := by
    apply Subtype.ext
    exact (equivPartition n).apply_symm_apply P.1

/-- Number $p_S(n)$ of partitions of `n` with parts in `S`. -/
noncomputable def restrictedPartitionCount (n : ℕ) (S : Finset ℕ) : ℕ :=
  (restrictedCycles n S).card

/-- `restrictedPartitionCount n S` equals the number of partitions of `n` with parts in `S`. -/
theorem restrictedPartitionCount_eq_card_partition (n : ℕ) (S : Finset ℕ) :
    restrictedPartitionCount n S =
      ((Finset.univ : Finset (Nat.Partition n)).filter fun P ↦ ∀ x ∈ P.parts, x ∈ S).card := by
  classical
  rw [restrictedPartitionCount]
  have h1 : (restrictedCycles n S).card = Fintype.card {X : CycleSum // X ∈ restrictedCycles n S} :=
    (Fintype.card_coe (restrictedCycles n S)).symm
  have h2 : (((Finset.univ : Finset (Nat.Partition n)).filter
      fun P ↦ ∀ x ∈ P.parts, x ∈ S)).card =
      Fintype.card {P : Nat.Partition n // ∀ x ∈ P.parts, x ∈ S} := by
    rw [← Fintype.card_subtype]
  rw [h1, h2]
  exact Fintype.card_congr (restrictedCyclesEquivPartition n S)

/-! ### Section 2: Solutions and Divisibility -/

/-- Set of solutions $\{X \in \mathbb{S} : A X = B\}$ as a `Set CycleSum`. -/
def solutionSet (A B : CycleSum) : Set CycleSum :=
  {X | A * X = B}

/-- Membership in `solutionSet A B`. -/
@[simp]
theorem mem_solutionSet {A B X : CycleSum} :
    X ∈ solutionSet A B ↔ A * X = B :=
  Iff.rfl

/-- Finite set of solutions $\mathrm{sol}(A, B) = \{X \in \mathbb{S} : A X = B\}$ when $A \ne 0$
(and `∅` in the degenerate case $A = 0$, where `solutionSet 0 0 = Set.univ` is infinite). -/
noncomputable def solutions (A B : CycleSum) : Finset CycleSum :=
  if A = 0 then ∅ else (cyclesOfSize (B.size / A.size)).filter fun X ↦ A * X = B

/-- Exact characterization of `solutions A B` for $A \ne 0$. -/
@[simp]
theorem mem_solutions_iff {A B X : CycleSum} (hA : A ≠ 0) :
    X ∈ solutions A B ↔ A * X = B := by
  simp only [solutions, hA, ↓reduceIte, Finset.mem_filter, mem_cyclesOfSize]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    have hsize : A.size * X.size = B.size := by rw [← size.map_mul, h]
    have hApos : 0 < A.size := Nat.pos_of_ne_zero (mt size_eq_zero_iff.mp hA)
    rw [← hsize, Nat.mul_div_cancel_left _ hApos]

/-- For $A \ne 0$, the coercion of `solutions A B` to `Set CycleSum` is `solutionSet A B`. -/
theorem coe_solutions {A B : CycleSum} (hA : A ≠ 0) :
    (solutions A B : Set CycleSum) = solutionSet A B := by
  ext X
  simp [hA]

/-- Every solution $X$ to $A X = B$ (with $A \ne 0$) has vertex count $|X| = |B| / |A|$ and
$|A| \mid |B|$. -/
theorem size_eq_div_of_mem_solutions {A B X : CycleSum} (hA : A ≠ 0)
    (hX : X ∈ solutions A B) :
    X.size = B.size / A.size ∧ A.size ∣ B.size := by
  have hmul : A * X = B := (mem_solutions_iff hA).mp hX
  have hsize : A.size * X.size = B.size := by rw [← size.map_mul, hmul]
  have hApos : 0 < A.size := Nat.pos_of_ne_zero (mt size_eq_zero_iff.mp hA)
  exact ⟨by rw [← hsize, Nat.mul_div_cancel_left _ hApos], ⟨X.size, hsize.symm⟩⟩

/-- Every solution to $A X = B$ ($A \ne 0$) belongs to `restrictedCycles` on
$\mathrm{div}(L(B))$. -/
theorem solutions_subset_restrictedCycles {A B : CycleSum} (hA : A ≠ 0) :
    solutions A B ⊆ restrictedCycles (B.size / A.size) (divisorsFinset B.support) := by
  intro X hX
  have hmul : A * X = B := (mem_solutions_iff hA).mp hX
  rw [mem_restrictedCycles]
  refine ⟨(size_eq_div_of_mem_solutions hA hX).1, ?_⟩
  rw [← hmul]
  exact support_subset_divisorsFinset_mul hA

/-- Number $\#\mathrm{sol}(A, B)$ of solutions to $A X = B$. -/
noncomputable def solCount (A B : CycleSum) : ℕ :=
  (solutions A B).card

/-- Explicit definition of `solCount A B`. -/
theorem solCount_def (A B : CycleSum) :
    solCount A B = (solutions A B).card :=
  rfl

/-- Divisibility $A \mid B$ for $A \ne 0$ holds if and only if $\mathrm{sol}(A, B)$ is nonempty. -/
theorem dvd_iff_solutions_nonempty {A B : CycleSum} (hA : A ≠ 0) :
    A ∣ B ↔ (solutions A B).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.eq_empty_iff_forall_notMem]
  simp only [mem_solutions_iff hA, not_forall, not_not]
  exact ⟨fun ⟨C, hC⟩ ↦ ⟨C, hC.symm⟩, fun ⟨C, hC⟩ ↦ ⟨C, hC.symm⟩⟩

/-- Divisibility $A \mid B$ ($A \ne 0$) holds iff `0 < solCount A B`. -/
theorem dvd_iff_solCount_pos {A B : CycleSum} (hA : A ≠ 0) :
    A ∣ B ↔ 0 < solCount A B := by
  rw [dvd_iff_solutions_nonempty hA, solCount, Finset.card_pos]

/-! ### Section 1 & 2: Irreducibility in `CycleSum` -/

/-- For sums of cycles of size $|A| \ge 2$, `Irreducible A` is equivalent to having no
decomposition $A = B C$ with $|B| \ge 2$ and $|C| \ge 2$. -/
theorem irreducible_iff_of_size_ge_two {A : CycleSum} (hA : 2 ≤ A.size) :
    Irreducible A ↔ ¬ ∃ B C : CycleSum, A = B * C ∧ 2 ≤ B.size ∧ 2 ≤ C.size := by
  constructor
  · rintro ⟨_, hirr⟩ ⟨B, C, rfl, hB, hC⟩
    rcases hirr rfl with hBu | hCu
    · rw [isUnit_iff] at hBu; subst hBu; simp at hB
    · rw [isUnit_iff] at hCu; subst hCu; simp at hC
  · intro hno
    refine ⟨?_, fun B C hBC ↦ ?_⟩
    · rw [isUnit_iff]
      rintro rfl
      simp at hA
    · by_contra hnot
      rw [not_or, isUnit_iff, isUnit_iff] at hnot
      obtain ⟨hB1, hC1⟩ := hnot
      have hB0 : B ≠ 0 := by
        rintro rfl
        rw [zero_mul] at hBC
        subst hBC
        simp at hA
      have hC0 : C ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hBC
        subst hBC
        simp at hA
      have hBsz0 : B.size ≠ 0 := mt size_eq_zero_iff.mp hB0
      have hBsz1 : B.size ≠ 1 := mt size_eq_one_iff.mp hB1
      have hCsz0 : C.size ≠ 0 := mt size_eq_zero_iff.mp hC0
      have hCsz1 : C.size ≠ 1 := mt size_eq_one_iff.mp hC1
      exact hno ⟨B, C, hBC, by omega, by omega⟩

/-- A single cycle $C_n$ is irreducible in `CycleSum` if and only if $n$ is a prime power $p^k$
($p$ prime, $k \ge 1$). -/
theorem irreducible_cycle_iff {n : ℕ} :
    Irreducible (cycle n) ↔ IsPrimePow n := by
  constructor
  · intro hirr
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [cycle_zero] at hirr
      exact False.elim (not_irreducible_zero hirr)
    rcases eq_or_ne n 1 with rfl | hn1
    · rw [ ← one_eq_cycle_one] at hirr
      exact False.elim (hirr.not_isUnit isUnit_one)
    by_contra hnotpp
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
    let a := p ^ n.factorization p
    let b := n / a
    have ha_dvd : a ∣ n := Nat.ordProj_dvd n p
    have hab : a * b = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have hcop_pb : p.Coprime b := Nat.coprime_ordCompl hp hn0
    have hcop : a.Coprime b := hcop_pb.pow (n.factorization p) 1 |> fun h ↦ by simpa [a] using h
    have hk_pos : 0 < n.factorization p := hp.factorization_pos_of_dvd hn0 hpn
    have ha_gt1 : 1 < a := one_lt_pow₀ hp.one_lt hk_pos.ne'
    have hb_ne1 : b ≠ 1 := by
      intro hb1
      rw [hb1, mul_one] at hab
      apply hnotpp
      rw [← hab]
      exact hp.isPrimePow.pow hk_pos.ne'
    have hb_pos : 0 < b := by
      by_contra hb0
      rw [Nat.eq_zero_of_not_pos hb0, mul_zero] at hab
      exact hn0 hab.symm
    have hb_gt1 : 1 < b := by omega
    have hprod : cycle n = cycle a * cycle b := by
      rw [cycle_mul_cycle (by omega) hb_pos, hcop.gcd_eq_one, one_smul, hcop.lcm_eq_mul, hab]
    have hsz : 2 ≤ (cycle n).size := by rw [size_cycle]; omega
    rw [irreducible_iff_of_size_ge_two hsz] at hirr
    exact hirr ⟨cycle a, cycle b, hprod, by rw [size_cycle]; omega, by rw [size_cycle]; omega⟩
  · intro hpp
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, k, hp, hk, rfl⟩ := hpp
    have hn_ge2 : 2 ≤ p ^ k := by
      have := one_lt_pow₀ hp.one_lt hk.ne'
      omega
    rw [irreducible_iff_of_size_ge_two (by rw [size_cycle]; exact hn_ge2)]
    rintro ⟨B, C, hBC, hB, hC⟩
    have hB0 : B ≠ 0 := fun h ↦ by simp [h] at hB
    have hC0 : C ≠ 0 := fun h ↦ by simp [h] at hC
    have hsupp_eq : lcmFinset B.support C.support = {p ^ k} := by
      have hne : p ^ k ≠ 0 := by omega
      rw [← support_mul, ← hBC, support_cycle]
      simp only [hne, ↓reduceIte]
    have hB_dvd : ∀ b ∈ B.support, b ∣ p ^ k := by
      intro b hb
      obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty_iff.mp hC0)
      have hmem : Nat.lcm b c ∈ ({p ^ k} : Finset ℕ) := by
        rw [← hsupp_eq, mem_lcmFinset]
        exact ⟨b, hb, c, hc, rfl⟩
      rw [Finset.mem_singleton] at hmem
      exact hmem ▸ Nat.dvd_lcm_left b c
    have hC_dvd : ∀ c ∈ C.support, c ∣ p ^ k := by
      intro c hc
      obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty_iff.mp hB0)
      have hmem : Nat.lcm b c ∈ ({p ^ k} : Finset ℕ) := by
        rw [← hsupp_eq, mem_lcmFinset]
        exact ⟨b, hb, c, hc, rfl⟩
      rw [Finset.mem_singleton] at hmem
      exact hmem ▸ Nat.dvd_lcm_right b c
    have hpk_mem : p ^ k ∈ lcmFinset B.support C.support := by simp [hsupp_eq]
    obtain ⟨b₀, hb₀, c₀, hc₀, hlcm0⟩ := mem_lcmFinset.mp hpk_mem
    obtain ⟨i, hi_le, rfl⟩ := (Nat.dvd_prime_pow hp).mp (hB_dvd b₀ hb₀)
    obtain ⟨j, hj_le, rfl⟩ := (Nat.dvd_prime_pow hp).mp (hC_dvd c₀ hc₀)
    have hlcm_ij : Nat.lcm (p ^ i) (p ^ j) = p ^ max i j := by
      rcases le_total i j with hij | hji
      · rw [max_eq_right hij, Nat.lcm_eq_right (pow_dvd_pow p hij)]
      · rw [max_eq_left hji, Nat.lcm_eq_left (pow_dvd_pow p hji)]
    rw [hlcm_ij] at hlcm0
    have hmax : max i j = k := Nat.pow_right_injective hp.two_le hlcm0
    have hsz_prod : B.size * C.size = p ^ k := by
      rw [← size.map_mul, ← hBC, size_cycle]
    rcases max_choice i j with hmax_i | hmax_j
    · rw [hmax_i] at hmax
      subst hmax
      have hleB : p ^ i ≤ B.size := le_size_of_mem_support hb₀
      nlinarith
    · rw [hmax_j] at hmax
      subst hmax
      have hleC : p ^ j ≤ C.size := le_size_of_mem_support hc₀
      nlinarith

/-! ### Section 1: Size-Lexicographic Order and Irreducible Factorizations -/

/-- Sorted list of cycle lengths of `A` in nondecreasing order. -/
noncomputable def sortedParts (A : CycleSum) : List ℕ :=
  Multiset.sort A.toMultisetNat (· ≤ ·)

private lemma sortedParts_injective : Function.Injective sortedParts := by
  intro A B h
  have h' : Multiset.sort A.toMultisetNat (· ≤ ·) = Multiset.sort B.toMultisetNat (· ≤ ·) := h
  have hm : A.toMultisetNat = B.toMultisetNat := by
    rw [← Multiset.sort_eq A.toMultisetNat (· ≤ ·), ← Multiset.sort_eq B.toMultisetNat (· ≤ ·), h']
  rw [← ofMultisetNat_toMultisetNat A, ← ofMultisetNat_toMultisetNat B]
  congr 1

/-- Total linear order on `CycleSum` comparing first by vertex count `size`, then
lexicographically by `sortedParts`. -/
def sizeLexLe (A B : CycleSum) : Prop :=
  A.size < B.size ∨ (A.size = B.size ∧ sortedParts A ≤ sortedParts B)

/-- Decidability of `sizeLexLe`. -/
noncomputable instance : DecidableRel sizeLexLe := fun A B ↦ by
  unfold sizeLexLe
  infer_instance

/-- `sizeLexLe A B` implies `A.size ≤ B.size`. -/
theorem size_le_of_sizeLexLe {A B : CycleSum} (h : sizeLexLe A B) : A.size ≤ B.size := by
  rcases h with hlt | ⟨heq, _⟩ <;> omega

/-- Reflexivity of `sizeLexLe`. -/
theorem sizeLexLe_refl (A : CycleSum) : sizeLexLe A A :=
  Or.inr ⟨rfl, le_rfl⟩

/-- Antisymmetry of `sizeLexLe`. -/
theorem sizeLexLe_antisymm {A B : CycleSum} (hAB : sizeLexLe A B) (hBA : sizeLexLe B A) :
    A = B := by
  rcases hAB with hlt1 | ⟨heq1, hle1⟩
  · rcases hBA with hlt2 | ⟨heq2, _⟩ <;> omega
  · rcases hBA with hlt2 | ⟨_, hle2⟩
    · omega
    · exact sortedParts_injective (le_antisymm hle1 hle2)

/-- Transitivity of `sizeLexLe`. -/
theorem sizeLexLe_trans {A B C : CycleSum} (hAB : sizeLexLe A B) (hBC : sizeLexLe B C) :
    sizeLexLe A C := by
  rcases hAB with hlt1 | ⟨heq1, hle1⟩
  · rcases hBC with hlt2 | ⟨heq2, _⟩
    · exact Or.inl (lt_trans hlt1 hlt2)
    · exact Or.inl (heq2 ▸ hlt1)
  · rcases hBC with hlt2 | ⟨heq2, hle2⟩
    · exact Or.inl (heq1.symm ▸ hlt2)
    · exact Or.inr ⟨heq1.trans heq2, le_trans hle1 hle2⟩

/-- Totality of `sizeLexLe`. -/
theorem sizeLexLe_total (A B : CycleSum) : sizeLexLe A B ∨ sizeLexLe B A := by
  rcases lt_trichotomy A.size B.size with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases le_total (sortedParts A) (sortedParts B) with hle | hge
    · exact Or.inl (Or.inr ⟨heq, hle⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hge⟩)
  · exact Or.inr (Or.inl hgt)

/-- Finite set of irreducible elements in `CycleSum` of vertex count at most `N`. -/
noncomputable def candidateIrreducibles (N : ℕ) : Finset CycleSum :=
  (Finset.Icc 2 N).biUnion fun s ↦
    @Finset.filter _ Irreducible (Classical.decPred Irreducible) (cyclesOfSize s)

private lemma mem_candidateIrreducibles_iff {N : ℕ} {P : CycleSum} :
    P ∈ candidateIrreducibles N ↔ 2 ≤ P.size ∧ P.size ≤ N ∧ Irreducible P := by
  simp only [candidateIrreducibles, Finset.mem_biUnion, Finset.mem_Icc,
    @Finset.mem_filter _ Irreducible (Classical.decPred Irreducible), mem_cyclesOfSize]
  exact ⟨fun ⟨s, ⟨h2, hN⟩, hPs, hirr⟩ ↦ ⟨hPs ▸ h2, hPs ▸ hN, hirr⟩,
    fun ⟨h2, hN, hirr⟩ ↦ ⟨P.size, ⟨h2, hN⟩, rfl, hirr⟩⟩

private lemma two_pow_card_le_prod_size {m : Multiset CycleSum}
    (hm : ∀ P ∈ m, 2 ≤ P.size) :
    2 ^ m.card ≤ (m.map size).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
    exact Nat.mul_le_mul (hm a (Multiset.mem_cons_self a s))
      (ih fun P hP ↦ hm P (Multiset.mem_cons_of_mem hP))

private lemma multiset_size_prod (m : Multiset CycleSum) :
    m.prod.size = (m.map size).prod :=
  map_multiset_prod size m

/-- Finite set of unordered factorizations of `A` into irreducible elements of `CycleSum`,
represented as multisets of irreducibles whose product is `A`. -/
noncomputable def irreducibleFactorizations (A : CycleSum) : Finset (Multiset CycleSum) :=
  @Finset.filter _ (fun m ↦ (∀ P ∈ m, Irreducible P) ∧ m.prod = A)
    (Classical.decPred _)
    (((Finset.range (A.size + 1)).biUnion fun k ↦
      ((candidateIrreducibles A.size).sym k).image Sym.toMultiset))

/-- Membership in `irreducibleFactorizations A` for $A \ne 0$. -/
@[simp]
theorem mem_irreducibleFactorizations {A : CycleSum} {m : Multiset CycleSum}
    (hA : A ≠ 0) :
    m ∈ irreducibleFactorizations A ↔ (∀ P ∈ m, Irreducible P) ∧ m.prod = A := by
  rw [irreducibleFactorizations, @Finset.mem_filter _ _ (Classical.decPred _)]
  constructor
  · exact And.right
  · rintro ⟨hirr, hprod⟩
    refine ⟨?_, hirr, hprod⟩
    rw [Finset.mem_biUnion]
    have hge2 : ∀ P ∈ m, 2 ≤ P.size := by
      intro P hP
      have hp := hirr P hP
      have hP0 : P ≠ 0 := hp.ne_zero
      have hP1 : P ≠ 1 := fun h1 ↦ hp.not_isUnit (isUnit_iff.mpr h1)
      have hsz0 : P.size ≠ 0 := mt size_eq_zero_iff.mp hP0
      have hsz1 : P.size ≠ 1 := mt size_eq_one_iff.mp hP1
      omega
    have hprod_sz : (m.map size).prod = A.size := by
      rw [← multiset_size_prod, hprod]
    have hpow : 2 ^ m.card ≤ A.size := hprod_sz ▸ two_pow_card_le_prod_size hge2
    have hcard_lt : m.card < A.size + 1 := by
      have hlt : m.card < 2 ^ m.card := Nat.lt_two_pow_self
      omega
    refine ⟨m.card, Finset.mem_range.mpr hcard_lt, Finset.mem_image.mpr ?_⟩
    refine ⟨Sym.mk m rfl, Finset.mem_sym_iff.mpr fun P hP ↦ ?_, rfl⟩
    have hPm : P ∈ m := Sym.mem_coe.mpr hP
    rw [mem_candidateIrreducibles_iff]
    refine ⟨hge2 P hPm, ?_, hirr P hPm⟩
    have hAsz_pos : 0 < A.size := Nat.pos_of_ne_zero (mt size_eq_zero_iff.mp hA)
    have hdvd : P.size ∣ A.size := by
      rw [← hprod_sz]
      exact Multiset.dvd_prod (Multiset.mem_map_of_mem size hPm)
    exact Nat.le_of_dvd hAsz_pos hdvd

/-- Existence of an irreducible factorization for every nonzero element of `CycleSum`. -/
theorem exists_irreducibleFactorization {A : CycleSum} (hA : A ≠ 0) :
    (irreducibleFactorizations A).Nonempty := by
  have hmain : ∀ n : ℕ, ∀ B : CycleSum, B.size = n → B ≠ 0 →
      ∃ m : Multiset CycleSum, (∀ P ∈ m, Irreducible P) ∧ m.prod = B := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro B hBn hB0
      rcases eq_or_ne n 0 with rfl | hn0
      · exact False.elim (hB0 (size_eq_zero_iff.mp hBn))
      rcases eq_or_ne n 1 with rfl | hn1
      · have hB1 : B = 1 := size_eq_one_iff.mp hBn
        subst hB1
        exact ⟨0, fun _ h ↦ False.elim (Multiset.notMem_zero _ h), Multiset.prod_zero⟩
      have hge2 : 2 ≤ B.size := by omega
      by_cases hBirr : Irreducible B
      · exact ⟨{B}, fun P hP ↦ (Multiset.mem_singleton.mp hP).symm ▸ hBirr,
          Multiset.prod_singleton B⟩
      · rw [irreducible_iff_of_size_ge_two hge2, not_not] at hBirr
        obtain ⟨C, D, rfl, hC2, hD2⟩ := hBirr
        rw [size.map_mul] at hBn
        have hClt : C.size < n := by nlinarith
        have hDlt : D.size < n := by nlinarith
        have hC0 : C ≠ 0 := fun h ↦ by simp [h] at hC2
        have hD0 : D ≠ 0 := fun h ↦ by simp [h] at hD2
        obtain ⟨m₁, hm₁, hp₁⟩ := ih C.size hClt C rfl hC0
        obtain ⟨m₂, hm₂, hp₂⟩ := ih D.size hDlt D rfl hD0
        refine ⟨m₁ + m₂, fun P hP ↦ ?_, by rw [Multiset.prod_add, hp₁, hp₂]⟩
        rcases Multiset.mem_add.mp hP with h1 | h2
        · exact hm₁ P h1
        · exact hm₂ P h2
  obtain ⟨m, hm, hp⟩ := hmain A.size A rfl hA
  exact ⟨m, (mem_irreducibleFactorizations hA).mpr ⟨hm, hp⟩⟩

/-- Number $\#\mathrm{fact}(A)$ of distinct factorizations of `A` into irreducibles (up to
permutation of factors). -/
noncomputable def factCount (A : CycleSum) : ℕ :=
  (irreducibleFactorizations A).card

/-- Every nonzero sum of cycles has at least one irreducible factorization (`#fact(A) > 0`). -/
theorem factCount_pos {A : CycleSum} (hA : A ≠ 0) : 0 < factCount A :=
  Finset.card_pos.mpr (exists_irreducibleFactorization hA)

/-! ### Section 1: Figure 3 Non-Unique Factorization Witness (`2C_2`) -/

private lemma eq_one_add_one_or_cycle_two {X : CycleSum} (hX : X.size = 2) :
    X = (2 : ℕ) • cycle 1 ∨ X = cycle 2 := by
  have hsupp_le : ∀ l ∈ X.support, l = 1 ∨ l = 2 := by
    intro l hl
    have hpos := pos_of_mem_support hl
    have hle := le_size_of_mem_support hl
    omega
  by_cases h2 : 2 ∈ X.support
  · right
    have hc2_pos : 1 ≤ X.coeff 2 := mem_support_iff.mp h2
    have hsum : 2 * X.coeff 2 ≤ 2 := by
      have hle : 2 * X.coeff 2 ≤ ∑ k ∈ X.support, k * X.coeff k :=
        Finset.single_le_sum (f := fun k ↦ k * X.coeff k) (fun _ _ ↦ Nat.zero_le _) h2
      rwa [← size_def, hX] at hle
    have hc2 : X.coeff 2 = 1 := by omega
    have hsub : X.support = {2} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨h2, fun l hl ↦ ?_⟩
      by_contra hne
      have hpair : ({2, l} : Finset ℕ) ⊆ X.support := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact h2
        · rw [Finset.mem_singleton.mp hx']
          exact hl
      have hle2 : ∑ k ∈ ({2, l} : Finset ℕ), k * X.coeff k ≤ X.size := by
        rw [size_def]
        exact Finset.sum_le_sum_of_subset hpair
      rw [Finset.sum_pair (Ne.symm hne), hc2, hX] at hle2
      have hpos_l := pos_of_mem_support hl
      have hc_l := mem_support_iff.mp hl
      nlinarith
    apply ext_coeff
    intro l hl
    by_cases hl2 : l = 2
    · subst hl2; simp [hc2]
    · have hnot : l ∉ X.support := by simp [hsub, hl2]
      have hc0 : X.coeff l = 0 := by
        by_contra h0
        exact hnot (mem_support_iff.mpr (Nat.pos_of_ne_zero h0))
      rw [hc0, coeff_cycle]
      simp [hl2]
  · left
    have hX0 : X ≠ 0 := by
      rintro rfl
      simp at hX
    obtain ⟨l₀, hl₀⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty_iff.mp hX0)
    have h1 : 1 ∈ X.support := by
      rcases hsupp_le l₀ hl₀ with rfl | rfl
      · exact hl₀
      · exact False.elim (h2 hl₀)
    have hsub : X.support = {1} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨h1, fun l hl ↦ ?_⟩
      rcases hsupp_le l hl with rfl | rfl
      · rfl
      · exact False.elim (h2 hl)
    have hc1 : X.coeff 1 = 2 := by
      rw [size_def, hsub, Finset.sum_singleton, one_mul] at hX
      exact hX
    apply ext_coeff
    intro l hl
    by_cases hl1 : l = 1
    · subst hl1
      rw [hc1, coeff_nsmul, coeff_cycle_self (by decide), mul_one]
    · have hnot : l ∉ X.support := by simp [hsub, hl1]
      have hc0 : X.coeff l = 0 := by
        by_contra h0
        exact hnot (mem_support_iff.mpr (Nat.pos_of_ne_zero h0))
      rw [hc0, coeff_nsmul, coeff_cycle]
      simp [hl1]

private lemma irreducible_of_size_two {X : CycleSum} (hX : X.size = 2) :
    Irreducible X := by
  rw [irreducible_iff_of_size_ge_two (by omega)]
  rintro ⟨B, C, rfl, hB, hC⟩
  rw [size.map_mul] at hX
  nlinarith

/-- Figure 3 non-unique factorization witness: the element $2 C_2 = C_2 + C_2$ of size $4$ has
exact two irreducible factorizations, namely $(C_1 + C_1) C_2$ and $C_2 \cdot C_2$, so
`CycleSum` is not a unique factorization monoid (`factCount (cycle 2 + cycle 2) = 2`). -/
theorem irreducibleFactorizations_cycle_two_add_cycle_two :
    irreducibleFactorizations (cycle 2 + cycle 2) =
      {{(2 : ℕ) • cycle 1, cycle 2}, {cycle 2, cycle 2}} := by
  have hsz : (cycle 2 + cycle 2).size = 4 := by
    rw [size.map_add, size_cycle]
  have hne0 : cycle 2 + cycle 2 ≠ 0 := by
    intro h
    rw [h, size.map_zero] at hsz
    omega
  have hirr_two_one : Irreducible ((2 : ℕ) • cycle 1) :=
    irreducible_of_size_two (by rw [two_nsmul, size.map_add, size_cycle])
  have hirr_c2 : Irreducible (cycle 2) :=
    irreducible_of_size_two (by rw [size_cycle])
  have hprod1 : ((2 : ℕ) • cycle 1) * cycle 2 = cycle 2 + cycle 2 := by
    rw [two_nsmul, right_distrib, ← one_eq_cycle_one, one_mul]
  have hprod2 : cycle 2 * cycle 2 = cycle 2 + cycle 2 := by
    rw [cycle_mul_cycle (by decide) (by decide)]
    have hgcd : Nat.gcd 2 2 = 2 := by decide
    have hlcm : Nat.lcm 2 2 = 2 := by decide
    rw [hgcd, hlcm, two_nsmul]
  have hnot_irr_4 : ¬ Irreducible (cycle 2 + cycle 2) := by
    rw [irreducible_iff_of_size_ge_two (by omega)]
    intro h
    exact h ⟨cycle 2, cycle 2, hprod2.symm, by rw [size_cycle], by rw [size_cycle]⟩
  ext m
  rw [mem_irreducibleFactorizations hne0]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hm_irr, hm_prod⟩
    have hge2 : ∀ P ∈ m, 2 ≤ P.size := by
      intro P hP
      have hp := hm_irr P hP
      have h0 : P.size ≠ 0 := mt size_eq_zero_iff.mp hp.ne_zero
      have h1 : P.size ≠ 1 := mt size_eq_one_iff.mp (by rw [← isUnit_iff]; exact hp.not_isUnit)
      omega
    have hprod_sz : (m.map size).prod = 4 := by
      rw [← multiset_size_prod, hm_prod, hsz]
    have hpow : 2 ^ m.card ≤ 4 := hprod_sz ▸ two_pow_card_le_prod_size hge2
    have hcard_le : m.card ≤ 2 := by
      by_contra hgt
      have hge3 : 3 ≤ m.card := by omega
      have h8 : 8 ≤ 2 ^ m.card := calc
        8 = 2 ^ 3 := rfl
        _ ≤ 2 ^ m.card := Nat.pow_le_pow_right (by decide) hge3
      omega
    rcases hcard : m.card with _ | k
    · rw [Multiset.card_eq_zero] at hcard
      subst hcard
      rw [Multiset.prod_zero] at hm_prod
      have := congrArg size hm_prod.symm
      rw [hsz, size.map_one] at this
      omega
    · rcases k with _ | k
      · rw [Nat.zero_add, Multiset.card_eq_one] at hcard
        obtain ⟨P, rfl⟩ := hcard
        rw [Multiset.prod_singleton] at hm_prod
        subst hm_prod
        exact False.elim (hnot_irr_4 (hm_irr _ (Multiset.mem_singleton_self _)))
      · have hcard2 : m.card = 2 := by omega
        obtain ⟨A, B, rfl⟩ := Multiset.card_eq_two.mp hcard2
        rw [← Multiset.cons_zero, Multiset.insert_eq_cons] at hge2 hprod_sz hm_prod ⊢
        have hAsz2 : 2 ≤ A.size := hge2 A (Multiset.mem_cons_self A _)
        have hBsz2 : 2 ≤ B.size :=
          hge2 B (Multiset.mem_cons_of_mem (Multiset.mem_cons_self B 0))
        rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons,
          Multiset.prod_cons, Multiset.prod_zero, mul_one] at hprod_sz
        have hAsz : A.size = 2 := by nlinarith
        have hBsz : B.size = 2 := by nlinarith
        rw [Multiset.prod_cons, Multiset.prod_cons, Multiset.prod_zero, mul_one] at hm_prod
        rcases eq_one_add_one_or_cycle_two hAsz with rfl | rfl <;>
          rcases eq_one_add_one_or_cycle_two hBsz with rfl | rfl
        · exfalso
          have hc := congrArg (fun X : CycleSum ↦ X.coeff 2) hm_prod
          rw [two_nsmul, right_distrib, left_distrib, ← one_eq_cycle_one, one_mul] at hc
          simp [coeff_cycle] at hc
        · left
          rw [← Multiset.cons_zero, Multiset.insert_eq_cons]
        · left
          rw [← Multiset.cons_zero, ← Multiset.insert_eq_cons]
          exact Multiset.pair_comm (cycle 2) ((2 : ℕ) • cycle 1)
        · right
          rw [← Multiset.cons_zero, Multiset.insert_eq_cons]
  · rintro (rfl | rfl)
    · refine ⟨fun P hP ↦ ?_, ?_⟩
      · rw [← Multiset.cons_zero, Multiset.insert_eq_cons, Multiset.mem_cons,
          Multiset.mem_cons] at hP
        rcases hP with rfl | rfl | h0
        · exact hirr_two_one
        · exact hirr_c2
        · exact False.elim (Multiset.notMem_zero _ h0)
      · rw [← Multiset.cons_zero, Multiset.insert_eq_cons, Multiset.prod_cons,
          Multiset.prod_cons, Multiset.prod_zero, mul_one, hprod1]
    · refine ⟨fun P hP ↦ ?_, ?_⟩
      · rw [← Multiset.cons_zero, Multiset.insert_eq_cons, Multiset.mem_cons,
          Multiset.mem_cons] at hP
        rcases hP with rfl | rfl | h0
        · exact hirr_c2
        · exact hirr_c2
        · exact False.elim (Multiset.notMem_zero _ h0)
      · rw [← Multiset.cons_zero, Multiset.insert_eq_cons, Multiset.prod_cons,
          Multiset.prod_cons, Multiset.prod_zero, mul_one, hprod2]

/-- Figure 3 witness: `#fact(C_2 + C_2) = 2`. -/
theorem factCount_cycle_two_add_cycle_two :
    factCount (cycle 2 + cycle 2) = 2 := by
  rw [factCount, irreducibleFactorizations_cycle_two_add_cycle_two, Finset.card_pair]
  intro h
  have hmem : (2 : ℕ) • cycle 1 ∈ ({cycle 2, cycle 2} : Multiset CycleSum) := by
    rw [← h, ← Multiset.cons_zero, Multiset.insert_eq_cons]
    exact Multiset.mem_cons_self _ _
  rw [← Multiset.cons_zero, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_cons] at hmem
  have heq : (2 : ℕ) • cycle 1 = cycle 2 := by
    rcases hmem with h1 | h2 | h0
    · exact h1
    · exact h2
    · exact False.elim (Multiset.notMem_zero _ h0)
  have hc := congrArg (fun X : CycleSum ↦ X.coeff 1) heq
  rw [coeff_nsmul, coeff_cycle_self (by decide), coeff_cycle] at hc
  simp at hc

/-! ### Shared Support and Coefficient Helpers -/

/-- A length outside `A.support` has multiplicity `0` in `A`. -/
theorem coeff_eq_zero_of_notMem_support {A : CycleSum} {l : ℕ} (hl : l ∉ A.support) :
    A.coeff l = 0 := by
  by_contra hc
  exact hl (mem_support_iff.mpr (Nat.pos_of_ne_zero hc))

/-- A nonzero sum of cycles has nonempty support. -/
theorem nonempty_support_of_ne_zero {A : CycleSum} (hA : A ≠ 0) : A.support.Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty_iff.mp hA)

/-- Subtracting `A` from `B` keeps support inside `B.support`. -/
theorem support_tsub_subset (A B : CycleSum) : (B - A).support ⊆ B.support := by
  intro l hl
  rw [mem_support_iff, coeff_tsub] at hl
  exact mem_support_iff.mpr (by omega)

/-- Support of `cycle l` when `0 < l`. -/
theorem support_cycle_pos {l : ℕ} (hl : 0 < l) : (cycle l).support = {l} := by
  rw [support_cycle]
  simp [hl.ne']

/-- Support of `n • A` when `0 < n`. -/
theorem support_nsmul_pos {n : ℕ} (hn : 0 < n) (A : CycleSum) : (n • A).support = A.support := by
  rw [support_nsmul]
  simp [hn.ne']

/-- Every multiplicity term `l * A.coeff l` is bounded by `A.size`. -/
theorem mul_coeff_le_size (A : CycleSum) (l : ℕ) : l * A.coeff l ≤ A.size := by
  by_cases hl : l ∈ A.support
  · rw [size_def]
    exact Finset.single_le_sum (f := fun k ↦ k * A.coeff k) (fun _ _ ↦ Nat.zero_le _) hl
  · rw [coeff_eq_zero_of_notMem_support hl, mul_zero]
    exact Nat.zero_le _

/-- `c • cycle l ≤ A` whenever `c ≤ A.coeff l`. -/
theorem nsmul_cycle_le_of_le_coeff {A : CycleSum} {l c : ℕ} (hc : c ≤ A.coeff l) :
    c • cycle l ≤ A := by
  rw [le_iff_coeff]
  intro m
  rw [coeff_nsmul, coeff_cycle]
  split_ifs with h
  · rw [h.2, mul_one]
    exact hc
  · rw [mul_zero]
    exact Nat.zero_le _

end CycleSum

end Papers.arxiv_2504_11943
