module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moussa Ahmia, José L. Ramírez, Diego
   Villamizar, "Inversions in Colored Permutations, Derangements, and Involutions",
   arXiv:2505.01550, https://arxiv.org/abs/2505.01550, DOI:
   https://doi.org/10.1016/j.aam.2025.102999. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01550.ColoredLehmer
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.GenFun

/-!
# Bounded-Multiplicity Partition Decomposition of Colored Mahonian Numbers

This module formalizes Theorem `\ref{MahC}` of Section 3 of Ahmia, Ramírez, and Villamizar
(`arXiv:2505.01550`), expressing the colored Mahonian numbers $i_c(n, k)$ as a convolution of the
classical Mahonian numbers $i(n, j)$ with the bounded-part bounded-multiplicity partition count
$p_{\le n, c - 1}(k - j)$. Both the generating-function proof and the division-algorithm bijection
on colored Lehmer codes are formalized.

## Main declarations

* `Papers.arxiv_2505_01550.ColoredPerm.boundedPartitions`, `partitionCountLe`: partitions of `m`
  into parts `≤ n` each occurring `< c` times (`≤ c - 1` times for `1 ≤ c`).
* `Papers.arxiv_2505_01550.ColoredPerm.boundedPartitionsEquivTuple`: equivalence with bounded
  multiplicity tuples `Fin n → Fin c` of weighted sum `m`.
* `Papers.arxiv_2505_01550.ColoredPerm.prod_qInt_mul_eq_prod_qInt_mul_prod_qInt_pow`,
  `coeff_prod_qInt_X_pow`, `coeff_genFun_boundedPartitions`, `genFun_boundedPartitions_eq_prod`,
  `coloredMahonian_eq_sum_classicalMahonian_mul_partitionCountLe`: generating-function proof of
  Theorem `\ref{MahC}` and link with `Nat.Partition.genFun`.
* `Papers.arxiv_2505_01550.ColoredPerm.coloredLehmerDivisionEquiv`,
  `sum_coloredLehmerDivisionEquiv`, `coloredLehmerDivisionSumEquiv`,
  `coloredMahonian_eq_sum_classicalMahonian_mul_partitionCountLe_via_lehmer`: division-algorithm
  bijective proof of Theorem `\ref{MahC}` splitting $\ell_i = q_i i + r_i$.
* `Papers.arxiv_2505_01550.ColoredPerm.partitionCountLe_three_two_three`,
  `coloredMahonian_two_three_four_via_partitions`: concrete partition and convolution checks.

## Source correspondence

Section 3 (lines 367–388) of `main.tex` (`arXiv:2505.01550`):
* Lines 367–374 (`p_{\le i, j}(n)`): `boundedPartitions`, `partitionCountLe`,
  `coloredMahonian_eq_sum_classicalMahonian_mul_partitionCountLe`.
* Lines 375–385 (Generating-function proof): `prod_qInt_mul_eq_prod_qInt_mul_prod_qInt_pow`,
  `prod_qInt_X_pow_eq_sum`, `coeff_prod_qInt_X_pow`, `coeff_genFun_boundedPartitions`,
  `genFun_boundedPartitions_eq_prod`.
* Lines 386–388 (Division-algorithm proof): `coloredLehmerDivisionEquiv`,
  `sum_coloredLehmerDivisionEquiv`, `coloredLehmerDivisionSumEquiv`,
  `coloredMahonian_eq_sum_classicalMahonian_mul_partitionCountLe_via_lehmer`.

## Formalization Notes

1. **Generating-function convolution index typo (line 382):** Line 382 prints
   $\sum_{k \ge 0} \sum_{j = 0}^k i(n, k) p_{\le n, c - 1}(k - j) q^k$ with $i(n, k)$ inside
   the inner sum instead of $i(n, j)$.
-/

public section

namespace Papers.arxiv_2505_01550

namespace ColoredPerm

section BoundedPartitions

/-- Finset of partitions of `m` into parts `≤ n`, each part occurring `< c` times
(equivalently `≤ c - 1` times when `1 ≤ c`). -/
def boundedPartitions (n c m : ℕ) : Finset (Nat.Partition m) :=
  Nat.Partition.restricted m (· ≤ n) ∩ Nat.Partition.countRestricted m c

theorem boundedPartitions_def (n c m : ℕ) :
    boundedPartitions n c m =
      Nat.Partition.restricted m (· ≤ n) ∩ Nat.Partition.countRestricted m c := by rfl

@[simp, grind =] theorem mem_boundedPartitions_iff (n c m : ℕ) (p : Nat.Partition m) :
    p ∈ boundedPartitions n c m ↔
      (∀ i ∈ p.parts, i ≤ n) ∧ ∀ i ∈ p.parts, p.parts.count i < c := by
  simp [boundedPartitions_def, Nat.Partition.restricted, Nat.Partition.countRestricted]

/-- Membership equivalence in `boundedPartitions n c m` with explicit `≤ c - 1` bound for `1 ≤ c`.
-/
theorem mem_boundedPartitions_iff_le {n c m : ℕ} (hc : 1 ≤ c) (p : Nat.Partition m) :
    p ∈ boundedPartitions n c m ↔
      (∀ i ∈ p.parts, i ≤ n) ∧ ∀ i ∈ p.parts, p.parts.count i ≤ c - 1 := by
  rw [mem_boundedPartitions_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun i _ ↦ ?_
  omega

/-- Number $p_{\le n, c - 1}(m)$ of partitions of `m` into parts `≤ n` each occurring `< c`
times (`≤ c - 1` times for `1 ≤ c`). -/
def partitionCountLe (n c m : ℕ) : ℕ := (boundedPartitions n c m).card

theorem partitionCountLe_def (n c m : ℕ) :
    partitionCountLe n c m = (boundedPartitions n c m).card := by rfl

@[simp] theorem partitionCountLe_zero (n c : ℕ) : partitionCountLe n c 0 = 1 := by
  rw [partitionCountLe_def, Finset.card_eq_one]
  refine ⟨default, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun p _ ↦ Subsingleton.elim p _⟩⟩
  rw [mem_boundedPartitions_iff]
  simp [Nat.Partition.partition_zero_parts]

private lemma sum_replicate_nat (k a : ℕ) : (Multiset.replicate k a).sum = k * a := by
  induction k with
  | zero => simp
  | succ k ih => rw [Multiset.replicate_succ, Multiset.sum_cons, ih, Nat.succ_mul, add_comm]

private lemma sum_finset_sum_multiset {ι : Type*} (s : Finset ι) (f : ι → Multiset ℕ) :
    (∑ i ∈ s, f i).sum = ∑ i ∈ s, (f i).sum := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, Multiset.sum_add, ih, Finset.sum_insert hat]

private lemma count_finset_sum_replicate (n : ℕ) (q : Fin n → ℕ) (d : ℕ) :
    (∑ i : Fin n, Multiset.replicate (q i) (i.val + 1)).count d =
      if h : 1 ≤ d ∧ d ≤ n then q ⟨d - 1, by omega⟩ else 0 := by
  have hsum : (∑ i : Fin n, Multiset.replicate (q i) (i.val + 1)).count d =
      ∑ i : Fin n, (Multiset.replicate (q i) (i.val + 1)).count d :=
    map_sum (Multiset.countAddMonoidHom d)
      (fun i : Fin n ↦ Multiset.replicate (q i) (i.val + 1)) Finset.univ
  rw [hsum]
  simp only [Multiset.count_replicate]
  split_ifs with hd
  · rw [Finset.sum_eq_single ⟨d - 1, by omega⟩]
    · simp [Nat.sub_add_cancel hd.1]
    · intro i _ hi
      have hne : i.val + 1 ≠ d := fun heq ↦ hi (Fin.ext (by dsimp; omega))
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · exact Finset.sum_eq_zero fun i _ ↦ by
      have hne : i.val + 1 ≠ d := fun heq ↦ hd ⟨by omega, by omega⟩
      simp [hne]

private lemma multiset_eq_sum_replicate {n : ℕ} {s : Multiset ℕ} (hpos : ∀ d ∈ s, 0 < d)
    (hle : ∀ d ∈ s, d ≤ n) :
    s = ∑ i : Fin n, Multiset.replicate (s.count (i.val + 1)) (i.val + 1) := by
  ext d
  rw [count_finset_sum_replicate]
  split_ifs with hd
  · simp [Nat.sub_add_cancel hd.1]
  · exact Multiset.count_eq_zero.mpr fun hmem ↦ hd ⟨hpos d hmem, hle d hmem⟩

private def partitionOfTuple (n c : ℕ) (q : Fin n → Fin c) :
    Nat.Partition (∑ i : Fin n, (q i).val * (i.val + 1)) where
  parts := ∑ i : Fin n, Multiset.replicate (q i).val (i.val + 1)
  parts_pos {d} hd := by
    have hcnt := Multiset.count_pos.mpr hd
    rw [count_finset_sum_replicate] at hcnt
    by_cases h : 1 ≤ d ∧ d ≤ n
    · exact h.1
    · simp [h] at hcnt
  parts_sum := by
    rw [sum_finset_sum_multiset]
    exact Finset.sum_congr rfl fun i _ ↦ sum_replicate_nat (q i).val (i.val + 1)

private lemma partitionOfTuple_mem {n c : ℕ} (q : Fin n → Fin c) :
    partitionOfTuple n c q ∈ boundedPartitions n c (∑ i : Fin n, (q i).val * (i.val + 1)) := by
  rw [mem_boundedPartitions_iff]
  refine ⟨fun d hd ↦ ?_, fun d hd ↦ ?_⟩
  · have hcnt := Multiset.count_pos.mpr hd
    change 0 < (∑ i : Fin n, Multiset.replicate (q i).val (i.val + 1)).count d at hcnt
    rw [count_finset_sum_replicate] at hcnt
    split_ifs at hcnt with h
    · exact h.2
    · omega
  · have hcnt := Multiset.count_pos.mpr hd
    change 0 < (∑ i : Fin n, Multiset.replicate (q i).val (i.val + 1)).count d at hcnt
    change (∑ i : Fin n, Multiset.replicate (q i).val (i.val + 1)).count d < c
    rw [count_finset_sum_replicate] at hcnt ⊢
    split_ifs at hcnt ⊢ with h
    · exact (q ⟨d - 1, by omega⟩).isLt
    · omega

/-- Bijection between `boundedPartitions n c m` and bounded-multiplicity tuples `q : Fin n → Fin c`
with weighted sum $\sum_{i} q_i (i + 1) = m$ (`1 ≤ c`). -/
def boundedPartitionsEquivTuple (n c m : ℕ) (hc : 1 ≤ c) :
    boundedPartitions n c m ≃
      {q : Fin n → Fin c // ∑ i : Fin n, (q i).val * (i.val + 1) = m} where
  toFun p :=
    ⟨fun i ↦ ⟨p.1.parts.count (i.val + 1), by
      by_cases hmem : i.val + 1 ∈ p.1.parts
      · exact ((mem_boundedPartitions_iff n c m p.1).mp p.2).2 (i.val + 1) hmem
      · rw [Multiset.count_eq_zero.mpr hmem]; exact hc⟩, by
      have hle := ((mem_boundedPartitions_iff n c m p.1).mp p.2).1
      have hparts := multiset_eq_sum_replicate (fun d hd ↦ p.1.parts_pos hd) hle
      have hsum := congrArg Multiset.sum hparts
      rw [p.1.parts_sum, sum_finset_sum_multiset] at hsum
      simp_rw [sum_replicate_nat] at hsum
      exact hsum.symm⟩
  invFun q :=
    ⟨q.2 ▸ partitionOfTuple n c q.1, by
      rcases q with ⟨q, rfl⟩
      exact partitionOfTuple_mem q⟩
  left_inv p := by
    apply Subtype.ext; apply Nat.Partition.ext
    have hle := ((mem_boundedPartitions_iff n c m p.1).mp p.2).1
    have hsum : ∑ i : Fin n, p.1.parts.count (i.val + 1) * (i.val + 1) = m := by
      have hs := congrArg Multiset.sum
        (multiset_eq_sum_replicate (fun d hd ↦ p.1.parts_pos hd) hle)
      rw [p.1.parts_sum, sum_finset_sum_multiset] at hs
      simp_rw [sum_replicate_nat] at hs
      exact hs.symm
    have hcast : ∀ {a b : ℕ} (hab : a = b) (x : Nat.Partition a),
        (hab ▸ x).parts = x.parts := by rintro a _ rfl x; rfl
    rw [hcast hsum]
    exact (multiset_eq_sum_replicate (fun d hd ↦ p.1.parts_pos hd) hle).symm
  right_inv q := by
    rcases q with ⟨q, hq⟩
    apply Subtype.ext; funext i; apply Fin.ext
    have hcast : ∀ {a b : ℕ} (hab : a = b) (x : Nat.Partition a),
        (hab ▸ x).parts = x.parts := by rintro a _ rfl x; rfl
    dsimp only
    rw [hcast hq]
    change (∑ j : Fin n, Multiset.replicate (q j).val (j.val + 1)).count (i.val + 1) = (q i).val
    simp [count_finset_sum_replicate, i.isLt]

@[simp, grind =] theorem boundedPartitionsEquivTuple_apply_val (n c m : ℕ) (hc : 1 ≤ c)
    (p : boundedPartitions n c m) (i : Fin n) :
    ((boundedPartitionsEquivTuple n c m hc p).1 i).val = p.1.parts.count (i.val + 1) := by rfl

@[simp, grind =] theorem boundedPartitionsEquivTuple_symm_apply_parts (n c m : ℕ) (hc : 1 ≤ c)
    (q : {q : Fin n → Fin c // ∑ i : Fin n, (q i).val * (i.val + 1) = m}) :
    ((boundedPartitionsEquivTuple n c m hc).symm q).1.parts =
      ∑ i : Fin n, Multiset.replicate (q.1 i).val (i.val + 1) := by
  rcases q with ⟨q, rfl⟩; rfl

/-- Cardinality of `boundedPartitions n c m` expressed as weighted-sum tuples `Fin n → Fin c`. -/
theorem partitionCountLe_eq_card_filter (n c m : ℕ) (hc : 1 ≤ c) :
    partitionCountLe n c m =
      ((Finset.univ : Finset (Fin n → Fin c)).filter fun q ↦
        ∑ i : Fin n, (q i).val * (i.val + 1) = m).card := by
  rw [partitionCountLe_def]
  refine Finset.card_bij (fun p hp ↦ (boundedPartitionsEquivTuple n c m hc ⟨p, hp⟩).1) ?_ ?_ ?_
  · intro p hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (boundedPartitionsEquivTuple n c m hc ⟨p, hp⟩).2⟩
  · intro p₁ h₁ p₂ h₂ heq
    exact congrArg Subtype.val
      ((boundedPartitionsEquivTuple n c m hc).injective (Subtype.ext heq))
  · intro q hq
    let r := (boundedPartitionsEquivTuple n c m hc).symm
      ⟨q, (Finset.mem_filter.mp hq).2⟩
    exact ⟨r.1, r.2, congrArg (fun x ↦ x.1)
      ((boundedPartitionsEquivTuple n c m hc).apply_symm_apply _)⟩

end BoundedPartitions

section GeneratingFunctionProof

open scoped PowerSeries.WithPiTopology

/-- Factorization $\prod_{i=1}^n [i \cdot c]_q = [n]_q! \prod_{i=1}^n [c]_{q^i}$. -/
theorem prod_qInt_mul_eq_prod_qInt_mul_prod_qInt_pow {R : Type*} [CommSemiring R] (q : R)
    (c n : ℕ) :
    (∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt q (i * c)) =
      (∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt q i) *
        ∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt (q ^ i) c := by
  simp_rw [QAnalogue.qInt_mul, Finset.prod_mul_distrib]

/-- Expansion of $\prod_{i=1}^n [c]_{X^i}$ in `Polynomial ℕ`. -/
theorem prod_qInt_X_pow_eq_sum (c n : ℕ) :
    (∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt ((Polynomial.X : Polynomial ℕ) ^ i) c) =
      ∑ q : Fin n → Fin c,
        (Polynomial.X : Polynomial ℕ) ^ (∑ i : Fin n, (q i).val * (i.val + 1)) := by
  have hset : Finset.Icc 1 n = (Finset.range n).map (addRightEmbedding 1) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, addRightEmbedding_apply]
    exact ⟨fun ⟨h1, hn⟩ ↦ ⟨i - 1, by omega, by omega⟩, fun ⟨j, hj, hij⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [hset, Finset.prod_map]
  simp only [addRightEmbedding_apply]
  rw [← Fin.prod_univ_eq_prod_range
    (fun k ↦ QAnalogue.qInt ((Polynomial.X : Polynomial ℕ) ^ (k + 1)) c) n]
  have hIcc : ∏ i : Fin n, QAnalogue.qInt ((Polynomial.X : Polynomial ℕ) ^ (i.val + 1)) c =
      ∏ i : Fin n, ∑ j : Fin c, (Polynomial.X : Polynomial ℕ) ^ (j.val * (i.val + 1)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [QAnalogue.qInt_def, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← pow_mul, mul_comm (i.val + 1) j.val]
  rw [hIcc, Fintype.prod_sum]
  exact Finset.sum_congr rfl fun q _ ↦ (Finset.prod_pow_eq_pow_sum Finset.univ
    (fun i : Fin n ↦ (q i).val * (i.val + 1)) (Polynomial.X : Polynomial ℕ))

/-- The `X^m`-coefficient of $\prod_{i=1}^n [c]_{X^i}$ is $p_{\le n, c - 1}(m)$ for `1 ≤ c`. -/
theorem coeff_prod_qInt_X_pow (n c m : ℕ) (hc : 1 ≤ c) :
    (∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt ((Polynomial.X : Polynomial ℕ) ^ i) c).coeff m =
      partitionCountLe n c m := by
  rw [prod_qInt_X_pow_eq_sum, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow, eq_comm (a := m)]
  rw [Finset.sum_boole, Nat.cast_id, partitionCountLe_eq_card_filter n c m hc]

/-- Coefficient of `Nat.Partition.genFun` for parts `≤ n` and multiplicity `< c` equals
`partitionCountLe n c m`. -/
theorem coeff_genFun_boundedPartitions (n c m : ℕ) :
    (Nat.Partition.genFun (fun i k ↦ if i ≤ n ∧ k < c then (1 : ℕ) else 0)).coeff m =
      partitionCountLe n c m := by
  rw [Nat.Partition.coeff_genFun, partitionCountLe_def]
  have hrhs : (boundedPartitions n c m).card =
      ∑ p : Nat.Partition m, if p ∈ boundedPartitions n c m then 1 else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hrhs]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finsupp.prod, Multiset.toFinsupp_support]
  simp_rw [Multiset.toFinsupp_apply]
  split_ifs with hp
  · rw [mem_boundedPartitions_iff] at hp
    exact Finset.prod_eq_one fun i hi ↦ by
      have him : i ∈ p.parts := Multiset.mem_toFinset.mp hi
      simp [hp.1 i him, hp.2 i him]
  · rw [mem_boundedPartitions_iff, not_and_or] at hp
    rcases hp with h | h
    · push Not at h
      obtain ⟨i, him, hi⟩ := h
      exact Finset.prod_eq_zero (Multiset.mem_toFinset.mpr him) (by simp [hi.not_ge])
    · push Not at h
      obtain ⟨i, him, hi⟩ := h
      exact Finset.prod_eq_zero (Multiset.mem_toFinset.mpr him) (by simp [hi.not_gt])

/-- Infinite-product identification of `Nat.Partition.genFun` for bounded parts `≤ n` and
multiplicities `< c` (`1 ≤ c`). -/
theorem genFun_boundedPartitions_eq_prod (R : Type*) [CommSemiring R] (n c : ℕ) (hc : 1 ≤ c) :
    Nat.Partition.genFun (fun i k ↦ if i ≤ n ∧ k < c then (1 : R) else 0) =
      ∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt ((PowerSeries.X : PowerSeries R) ^ i) c := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  rw [Nat.Partition.genFun_eq_tprod]
  let f : ℕ → PowerSeries R := fun i ↦
    1 + ∑' j : ℕ, (if i + 1 ≤ n ∧ j + 1 < c then (1 : R) else 0) •
      (PowerSeries.X : PowerSeries R) ^ ((i + 1) * (j + 1))
  have hf_supp : ∀ i ∉ Finset.range n, f i = 1 := fun i hi ↦ by
    have hnot : ¬ i < n := Finset.mem_range.not.mp hi
    simp [f, hnot]
  rw [show (∏' i : ℕ, (1 + ∑' j : ℕ, (if i + 1 ≤ n ∧ j + 1 < c then (1 : R) else 0) •
      (PowerSeries.X : PowerSeries R) ^ ((i + 1) * (j + 1)))) = ∏ i ∈ Finset.range n, f i from
    tprod_eq_prod hf_supp]
  have hterm : ∀ i ∈ Finset.range n,
      f i = QAnalogue.qInt ((PowerSeries.X : PowerSeries R) ^ (i + 1)) c := fun i hi ↦ by
    have hle : i + 1 ≤ n := by rw [Finset.mem_range] at hi; omega
    dsimp only [f]
    have htsum : ∑' j : ℕ, (if i + 1 ≤ n ∧ j + 1 < c then (1 : R) else 0) •
          (PowerSeries.X : PowerSeries R) ^ ((i + 1) * (j + 1)) =
        ∑ j ∈ Finset.range (c - 1), (PowerSeries.X : PowerSeries R) ^ ((i + 1) * (j + 1)) := by
      rw [tsum_eq_sum (s := Finset.range (c - 1))]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjlt : j + 1 < c := by rw [Finset.mem_range] at hj; omega
        simp [hle, hjlt]
      · intro j hj
        have hnot : ¬ j + 1 < c := by rw [Finset.mem_range] at hj; omega
        simp [hle, hnot]
    rw [htsum, QAnalogue.qInt_def]
    obtain ⟨c', rfl⟩ := Nat.exists_eq_add_of_le' hc
    rw [Nat.add_sub_cancel, Finset.sum_range_succ', pow_zero, add_comm]
    simp only [← pow_mul]
  rw [Finset.prod_congr rfl hterm]
  have hset : Finset.Icc 1 n = (Finset.range n).map (addRightEmbedding 1) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, addRightEmbedding_apply]
    exact ⟨fun ⟨h1, hn⟩ ↦ ⟨i - 1, by omega, by omega⟩, fun ⟨j, hj, hij⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [hset, Finset.prod_map]
  simp only [addRightEmbedding_apply]

/-- Theorem `\ref{MahC}` (generating-function proof): for `1 ≤ c` and all `n k : ℕ`,
$i_c(n, k) = \sum_{j = 0}^k i(n, j) p_{\le n, c - 1}(k - j)$. -/
theorem coloredMahonian_eq_sum_classicalMahonian_mul_partitionCountLe {c : ℕ} (hc : 1 ≤ c)
    (n k : ℕ) :
    coloredMahonian c n k =
      ∑ j ∈ Finset.range (k + 1), classicalMahonian n j * partitionCountLe n c (k - j) := by
  rw [coloredMahonian_eq_coeff c n k hc, prod_qInt_mul_eq_prod_qInt_mul_prod_qInt_pow,
    Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j m ↦
        (∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt (Polynomial.X : Polynomial ℕ) i).coeff j *
        (∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt ((Polynomial.X : Polynomial ℕ) ^ i) c).coeff m) k]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← classicalMahonian_eq_coeff, coeff_prod_qInt_X_pow n c (k - j) hc]

end GeneratingFunctionProof

section DivisionAlgorithmProof

private lemma sigma_boundedPartitions_ext {n c m₁ m₂ : ℕ} (hm : m₁ = m₂)
    {p₁ : boundedPartitions n c m₁} {p₂ : boundedPartitions n c m₂}
    (hp : p₁.1.parts = p₂.1.parts) :
    (⟨m₁, p₁⟩ : Σ m : ℕ, boundedPartitions n c m) = ⟨m₂, p₂⟩ := by
  subst hm; congr 1; exact Subtype.ext (Nat.Partition.ext hp)

private lemma sigma_divisionSum_ext {n k c : ℕ} {j₁ j₂ : Fin (k + 1)} (hj : j₁ = j₂)
    {r₁ : lehmerCodeOfSum n j₁.val} {r₂ : lehmerCodeOfSum n j₂.val} (hr : r₁.1 = r₂.1)
    {p₁ : boundedPartitions n c (k - j₁.val)} {p₂ : boundedPartitions n c (k - j₂.val)}
    (hp : p₁.1.parts = p₂.1.parts) :
    (⟨j₁, (r₁, p₁)⟩ :
      Σ j : Fin (k + 1), (lehmerCodeOfSum n j.val) × (boundedPartitions n c (k - j.val))) =
    ⟨j₂, (r₂, p₂)⟩ := by
  subst hj; congr 1; exact Prod.ext (Subtype.ext hr) (Subtype.ext (Nat.Partition.ext hp))

/-- Explicit division-algorithm bijection splitting a colored Lehmer code
$\ell \in \mathcal{L}_n^{(c)}$ by $\ell_i = q_i (i + 1) + r_i$ into a classical Lehmer code
`r : LehmerCode n` and a bounded-multiplicity partition `p ∈ boundedPartitions n c m` (`1 ≤ c`). -/
def coloredLehmerDivisionEquiv (c n : ℕ) (hc : 1 ≤ c) :
    ColoredLehmerCode c n ≃ LehmerCode n × (Σ m : ℕ, boundedPartitions n c m) where
  toFun ℓ :=
    let r : LehmerCode n := ⟨fun i ↦ ℓ.1 i % (i.val + 1), fun i ↦ Nat.mod_lt _ (Nat.succ_pos _)⟩
    let q : Fin n → Fin c := fun i ↦ ⟨ℓ.1 i / (i.val + 1),
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ℓ.2 i)⟩
    let m : ℕ := ∑ i : Fin n, (q i).val * (i.val + 1)
    let p : boundedPartitions n c m := (boundedPartitionsEquivTuple n c m hc).symm ⟨q, rfl⟩
    (r, ⟨m, p⟩)
  invFun x :=
    let r := x.1
    let q := (boundedPartitionsEquivTuple n c x.2.1 hc x.2.2).1
    ⟨fun i ↦ (q i).val * (i.val + 1) + r.1 i, fun i ↦ by
      have hr : r.1 i < i.val + 1 := r.2 i
      have hq : (q i).val + 1 ≤ c := (q i).isLt
      calc (q i).val * (i.val + 1) + r.1 i
          < (q i).val * (i.val + 1) + (i.val + 1) := Nat.add_lt_add_left hr _
        _ = ((q i).val + 1) * (i.val + 1) := by ring
        _ ≤ c * (i.val + 1) := Nat.mul_le_mul_right _ hq⟩
  left_inv ℓ := Subtype.ext (funext fun i ↦ by
    dsimp only
    rw [Equiv.apply_symm_apply]
    exact Nat.div_add_mod' (ℓ.1 i) (i.val + 1))
  right_inv x := by
    rcases x with ⟨r, ⟨m, p⟩⟩
    apply Prod.ext
    · apply Subtype.ext; funext i; dsimp only
      rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (r.2 i)]
    · have hdiv : ∀ i : Fin n,
          (((boundedPartitionsEquivTuple n c m hc p).1 i).val * (i.val + 1) + r.1 i) /
            (i.val + 1) =
          ((boundedPartitionsEquivTuple n c m hc p).1 i).val := fun i ↦ by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos _),
          Nat.div_eq_of_lt (r.2 i), zero_add]
      have hm : ∑ i : Fin n,
          ((((boundedPartitionsEquivTuple n c m hc p).1 i).val * (i.val + 1) + r.1 i) /
            (i.val + 1)) * (i.val + 1) = m := by
        simp_rw [hdiv]; exact (boundedPartitionsEquivTuple n c m hc p).2
      refine sigma_boundedPartitions_ext hm ?_
      dsimp only
      rw [boundedPartitionsEquivTuple_symm_apply_parts]
      have hparts : (∑ i : Fin n, Multiset.replicate
          ((((boundedPartitionsEquivTuple n c m hc p).1 i).val * (i.val + 1) + r.1 i) /
            (i.val + 1)) (i.val + 1)) =
          ∑ i : Fin n, Multiset.replicate
            ((boundedPartitionsEquivTuple n c m hc p).1 i).val (i.val + 1) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hdiv i]
      rw [hparts, ← boundedPartitionsEquivTuple_symm_apply_parts n c m hc
        (boundedPartitionsEquivTuple n c m hc p)]
      exact congrArg (fun z : boundedPartitions n c m ↦ z.1.parts)
        ((boundedPartitionsEquivTuple n c m hc).left_inv p)

/-- The division-algorithm bijection preserves total weight:
$\sum \ell_i = \sum r_i + m$. -/
theorem sum_coloredLehmerDivisionEquiv (c n : ℕ) (hc : 1 ≤ c) (ℓ : ColoredLehmerCode c n) :
    ∑ i : Fin n, ℓ.1 i =
      ∑ i : Fin n, (coloredLehmerDivisionEquiv c n hc ℓ).1.1 i +
        (coloredLehmerDivisionEquiv c n hc ℓ).2.1 := by
  change ∑ i : Fin n, ℓ.1 i =
    ∑ i : Fin n, (ℓ.1 i % (i.val + 1)) + ∑ i : Fin n, (ℓ.1 i / (i.val + 1)) * (i.val + 1)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [add_comm, Nat.div_add_mod']

/-- Sum-filtered equivalence at weight `k` induced by `coloredLehmerDivisionEquiv`. -/
def coloredLehmerDivisionSumEquiv (c n k : ℕ) (hc : 1 ≤ c) :
    coloredLehmerCodeOfSum c n k ≃
      Σ j : Fin (k + 1), (lehmerCodeOfSum n j.val) × (boundedPartitions n c (k - j.val)) :=
  { toFun := fun ℓ ↦
      have htot : ∑ i : Fin n, ℓ.1.1 i =
          ∑ i : Fin n, (coloredLehmerDivisionEquiv c n hc ℓ.1).1.1 i +
            (coloredLehmerDivisionEquiv c n hc ℓ.1).2.1 :=
        sum_coloredLehmerDivisionEquiv c n hc ℓ.1
      have hsum : ∑ i : Fin n, ℓ.1.1 i = k := (mem_coloredLehmerCodeOfSum_iff c n k ℓ.1).mp ℓ.2
      have hle : ∑ i : Fin n, (coloredLehmerDivisionEquiv c n hc ℓ.1).1.1 i ≤ k := by omega
      let j : Fin (k + 1) :=
        ⟨∑ i : Fin n, (coloredLehmerDivisionEquiv c n hc ℓ.1).1.1 i, Nat.lt_succ_of_le hle⟩
      have hj_eq : (coloredLehmerDivisionEquiv c n hc ℓ.1).2.1 = k - j.val := by
        dsimp [j]; omega
      ⟨j, (⟨(coloredLehmerDivisionEquiv c n hc ℓ.1).1,
          (mem_lehmerCodeOfSum_iff n j.val _).mpr rfl⟩,
        hj_eq ▸ (coloredLehmerDivisionEquiv c n hc ℓ.1).2.2)⟩
    invFun := fun ⟨j, r, p⟩ ↦
      let ℓ := (coloredLehmerDivisionEquiv c n hc).symm (r.1, ⟨k - j.val, p⟩)
      have hr : ∑ i : Fin n, r.1.1 i = j.val := (mem_lehmerCodeOfSum_iff n j.val r.1).mp r.2
      have htot := sum_coloredLehmerDivisionEquiv c n hc ℓ
      have hright := (coloredLehmerDivisionEquiv c n hc).apply_symm_apply
        (r.1, ⟨k - j.val, p⟩)
      have h1 : (coloredLehmerDivisionEquiv c n hc ℓ).1 = r.1 := congrArg Prod.fst hright
      have h2 : (coloredLehmerDivisionEquiv c n hc ℓ).2.1 = k - j.val :=
        congrArg (fun z ↦ z.2.1) hright
      have hsum : ∑ i : Fin n, ℓ.1 i = k := by
        rw [htot, h1, h2, hr]; exact Nat.add_sub_cancel' (Nat.lt_succ_iff.mp j.isLt)
      ⟨ℓ, (mem_coloredLehmerCodeOfSum_iff c n k ℓ).mpr hsum⟩
    left_inv := fun ℓ ↦ by
      apply Subtype.ext
      have htot := sum_coloredLehmerDivisionEquiv c n hc ℓ.1
      have hsum : ∑ i : Fin n, ℓ.1.1 i = k := (mem_coloredLehmerCodeOfSum_iff c n k ℓ.1).mp ℓ.2
      have hj_eq : (coloredLehmerDivisionEquiv c n hc ℓ.1).2.1 =
          k - ∑ i : Fin n, (coloredLehmerDivisionEquiv c n hc ℓ.1).1.1 i := by omega
      have hcast : ∀ {a b : ℕ} (hab : a = b) (q : boundedPartitions n c a),
          (hab ▸ q).1.parts = q.1.parts := by rintro a _ rfl q; rfl
      have hsig : (⟨k - ∑ i : Fin n, (coloredLehmerDivisionEquiv c n hc ℓ.1).1.1 i,
          hj_eq ▸ (coloredLehmerDivisionEquiv c n hc ℓ.1).2.2⟩ :
          Σ m : ℕ, boundedPartitions n c m) = (coloredLehmerDivisionEquiv c n hc ℓ.1).2 :=
        sigma_boundedPartitions_ext hj_eq.symm (hcast hj_eq _)
      dsimp only
      rw [hsig]
      exact (coloredLehmerDivisionEquiv c n hc).left_inv ℓ.1
    right_inv := fun ⟨j, r, p⟩ ↦ by
      dsimp only
      have hright := (coloredLehmerDivisionEquiv c n hc).apply_symm_apply (r.1, ⟨k - j.val, p⟩)
      have h1 : (coloredLehmerDivisionEquiv c n hc
          ((coloredLehmerDivisionEquiv c n hc).symm (r.1, ⟨k - j.val, p⟩))).1 = r.1 :=
        congrArg Prod.fst hright
      have hp_eq : (coloredLehmerDivisionEquiv c n hc
          ((coloredLehmerDivisionEquiv c n hc).symm (r.1, ⟨k - j.val, p⟩))).2.2.1.parts =
          p.1.parts :=
        congrArg (fun z : LehmerCode n × (Σ m : ℕ, boundedPartitions n c m) ↦ z.2.2.1.parts)
          hright
      have hr_sum : ∑ i : Fin n, r.1.1 i = j.val := (mem_lehmerCodeOfSum_iff n j.val r.1).mp r.2
      refine sigma_divisionSum_ext (Fin.ext (by dsimp only; rw [h1, hr_sum])) h1 ?_
      have hcast : ∀ {a b : ℕ} (hab : a = b) (q : boundedPartitions n c a),
          (hab ▸ q).1.parts = q.1.parts := by rintro a _ rfl q; rfl
      rw [hcast _ _, hp_eq] }

/-- Second proof of Theorem `\ref{MahC}` directly from `coloredLehmerDivisionSumEquiv`. -/
theorem coloredMahonian_eq_sum_classicalMahonian_mul_partitionCountLe_via_lehmer {c : ℕ}
    (hc : 1 ≤ c) (n k : ℕ) :
    coloredMahonian c n k =
      ∑ j ∈ Finset.range (k + 1), classicalMahonian n j * partitionCountLe n c (k - j) := by
  rw [← card_coloredLehmerCodeOfSum, ← Fintype.card_coe (coloredLehmerCodeOfSum c n k),
    Fintype.card_congr (coloredLehmerDivisionSumEquiv c n k hc), Fintype.card_sigma,
    Fin.sum_univ_eq_sum_range (fun j ↦
      Fintype.card ((lehmerCodeOfSum n j) × (boundedPartitions n c (k - j)))) (k + 1)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, card_lehmerCodeOfSum,
    partitionCountLe_def]

end DivisionAlgorithmProof

section PartitionExamples

/-- Concrete check: $p_{\le 3, 1}(3) = 2$ (partitions `{3}` and `{2, 1}`). -/
theorem partitionCountLe_three_two_three : partitionCountLe 3 2 3 = 2 := by
  rw [partitionCountLe_eq_card_filter 3 2 3 (by omega)]
  decide

/-- Concrete check of Theorem `\ref{MahC}` for $c = 2, n = 3, k = 4$: $i_2(3, 4) = 8$. -/
theorem coloredMahonian_two_three_four_via_partitions :
    coloredMahonian 2 3 4 = 8 := by
  rw [coloredMahonian_eq_sum_classicalMahonian_mul_partitionCountLe (by omega) 3 4]
  have hp : ∀ m : ℕ, partitionCountLe 3 2 m =
      ((Finset.univ : Finset (Fin 3 → Fin 2)).filter fun q ↦
        ∑ i : Fin 3, (q i).val * (i.val + 1) = m).card := fun m ↦
    partitionCountLe_eq_card_filter 3 2 m (by omega)
  have hi : ∀ j : ℕ, classicalMahonian 3 j =
      (Finset.univ.filter fun f : (∀ i : Fin 3, Fin (i.val + 1)) ↦
        ∑ i : Fin 3, (f i).val = j).card := fun j ↦ by
    rw [← card_lehmerCodeOfSum, lehmerCodeOfSum_def]
    refine Finset.card_bij (fun ℓ _ ↦ lehmerCodeEquivPi 3 ℓ)
      (fun ℓ hℓ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [lehmerCodeEquivPi_apply] using (Finset.mem_filter.mp hℓ).2⟩)
      (fun _ _ _ _ h ↦ (lehmerCodeEquivPi 3).injective h)
      (fun f hf ↦ ⟨(lehmerCodeEquivPi 3).symm f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [lehmerCodeEquivPi_symm_apply] using (Finset.mem_filter.mp hf).2⟩,
        (lehmerCodeEquivPi 3).apply_symm_apply f⟩)
  simp_rw [hp, hi]
  decide

end PartitionExamples

end ColoredPerm

end Papers.arxiv_2505_01550
