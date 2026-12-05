module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allison Beemer, Jessalyn Bolkema, "SASH:
   Decoding Community Structure in Graphs", arXiv:2507.16583 (v1),
   https://arxiv.org/abs/2507.16583. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.AsymmetricDiscrepancy
public import Papers.arxiv_2507_16583.CommunityCode

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BAC Maximum-Likelihood Equivalence and Minimum Discrepancy Lower Bound

This module formalizes the Binary Asymmetric Channel (BAC) maximum-likelihood decoding
equivalence (`Theorem 2.3`, `Definition 2.4`, `Lemma 2.5`), exact mismatch-count formulas
between cluster-graph codewords, fiber-partition discrepancy calculations, and the general
minimum-discrepancy lower bound `min (m ^ 2) ((1 + γ_{p,q}) * m) ≤ δ_{p,q}(C_{n,m})` for
`n ≥ 2 * m` (`Theorem 3.8`) of Beemer and Bolkema (`arXiv:2507.16583v1`) under standard
Lean axioms.

## Main declarations

* `communityCode_ml_le_iff`, `communityCode_discrepancyWeight_ge_one`,
  `communityCode_discrepancyWeight_eq_one_iff`,
  `communityCode_discrepancyWeight_eq_one_iff_of_le`: Section II BAC maximum-likelihood decoding
  equivalence (`Theorem 2.3`, `Definition 2.4`, `Lemma 2.5`).
* `bacMismatchCount_zero_one_clusterGraph`, `bacMismatchCount_one_zero_clusterGraph`,
  `two_mul_bacMismatchCount_zero_one_clusterGraph`,
  `two_mul_bacMismatchCount_one_zero_clusterGraph`: exact `(0, 1)` and `(1, 0)` mismatch counts
  between upper-half adjacency encodings of cluster graphs in terms of partition intersections.
* `buildPartition`, `intervalTwoLabel`, `intervalThreeLabel`,
  `swapTwoLabel`: explicit fiber-partition constructors on `Fin n` and exact BAC discrepancies
  for interval-block shifts, splits, and swaps.
* `bacMinDiscrepancy_communityCode_ge`: general lower bound
  `min (m ^ 2) ((1 + γ_{p,q}) * m) ≤ δ_{p,q}(C_{n,m})` for `n ≥ 2 * m` (`Theorem 3.8`).

## Source correspondence

* Section II (`Theorem 2.3`, `Definition 2.4`, `Lemma 2.5`): `communityCode_ml_le_iff`,
  `communityCode_discrepancyWeight_ge_one`, `communityCode_discrepancyWeight_eq_one_iff`,
  `communityCode_discrepancyWeight_eq_one_iff_of_le`.
* Section III (`Theorem 3.8`): `bacMinDiscrepancy_communityCode_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_16583

open Finset Function InformationTheory

/-! ### Section II: BAC ML equivalence and discrepancy weight -/

/-- Maximum-likelihood decoding over the normalized BAC (`0 < p ≤ q`, `p + q < 1`) on length-`N`
graph codewords is equivalent to nearest-neighbor decoding under BAC discrepancy (`Theorem 2.3`,
`Definition 2.4`). -/
theorem communityCode_ml_le_iff {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hpq1 : p + q < 1)
    {n : ℕ} (y c₁ c₂ : Fin (n.choose 2) → ZMod 2) :
    InformationTheory.bacTransitionProb p q y c₂ ≤ InformationTheory.bacTransitionProb p q y c₁ ↔
      InformationTheory.bacDiscrepancy p q y c₁ ≤ InformationTheory.bacDiscrepancy p q y c₂ :=
  InformationTheory.bacTransitionProb_le_iff_bacDiscrepancy_le hp hpq hpq1 y c₁ c₂

/-- For `0 < p ≤ q` and `p + q < 1`, the BAC discrepancy weight satisfies `1 ≤ γ_{p,q}`
(`Lemma 2.5`). -/
theorem communityCode_discrepancyWeight_ge_one {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hpq1 : p + q < 1) : 1 ≤ InformationTheory.bacDiscrepancyWeight p q :=
  InformationTheory.one_le_bacDiscrepancyWeight hp hpq hpq1

/-- For `0 < p`, `0 < q`, and `p + q < 1`, the BAC discrepancy weight equals `1` if and only if
`p = q` (`Lemma 2.5`). -/
theorem communityCode_discrepancyWeight_eq_one_iff {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq1 : p + q < 1) : InformationTheory.bacDiscrepancyWeight p q = 1 ↔ p = q :=
  InformationTheory.bacDiscrepancyWeight_eq_one_iff hp hq hpq1

/-- For `0 < p ≤ q` and `p + q < 1`, the BAC discrepancy weight equals `1` if and only if
`p = q` (`Lemma 2.5`). -/
theorem communityCode_discrepancyWeight_eq_one_iff_of_le {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hpq1 : p + q < 1) :
    InformationTheory.bacDiscrepancyWeight p q = 1 ↔ p = q :=
  InformationTheory.bacDiscrepancyWeight_eq_one_iff hp (hp.trans_le hpq) hpq1

/-! ### Exact mismatch-count formulas between cluster graphs -/

/-- The `(0, 1)` mismatch count from `clusterGraph Q` to `clusterGraph P` counts strict
upper-triangular vertex pairs `{u, v}` (`u < v`) lying in the same part of `P` and distinct parts
of `Q`. -/
theorem bacMismatchCount_zero_one_clusterGraph {n : ℕ}
    (P Q : Finpartition (Finset.univ : Finset (Fin n))) :
    InformationTheory.bacMismatchCount 0 1 (graphUpperEquiv n (clusterGraph Q))
        (graphUpperEquiv n (clusterGraph P)) =
      #{p : UpperTriIndex n | P.part p.1.1 = P.part p.1.2 ∧ Q.part p.1.1 ≠ Q.part p.1.2} := by
  rw [InformationTheory.bacMismatchCount_def]
  refine Finset.card_bij (fun (idx : Fin (n.choose 2)) _ ↦ (upperTriEquivFin n).symm idx) ?_ ?_ ?_
  · intro idx hidx
    simp only [mem_filter, mem_univ, true_and, graphUpperEquiv_apply] at hidx ⊢
    simp only [clusterGraph_adj, ite_eq_left_iff, ite_eq_right_iff, one_ne_zero, zero_ne_one,
      imp_false, not_and, not_imp, not_not] at hidx
    exact ⟨hidx.2.2, hidx.1 hidx.2.1⟩
  · intro idx₁ _ idx₂ _ h
    exact (upperTriEquivFin n).symm.injective h
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    refine ⟨upperTriEquivFin n p, ?_, Equiv.symm_apply_apply _ p⟩
    simp only [mem_filter, mem_univ, true_and, graphUpperEquiv_apply, Equiv.symm_apply_apply]
    exact ⟨by simp [clusterGraph_adj, hp.2], by simp [clusterGraph_adj, p.2.ne, hp.1]⟩

/-- The `(1, 0)` mismatch count from `clusterGraph Q` to `clusterGraph P` counts strict
upper-triangular vertex pairs `{u, v}` (`u < v`) lying in the same part of `Q` and distinct parts
of `P`. -/
theorem bacMismatchCount_one_zero_clusterGraph {n : ℕ}
    (P Q : Finpartition (Finset.univ : Finset (Fin n))) :
    InformationTheory.bacMismatchCount 1 0 (graphUpperEquiv n (clusterGraph Q))
        (graphUpperEquiv n (clusterGraph P)) =
      #{p : UpperTriIndex n | Q.part p.1.1 = Q.part p.1.2 ∧ P.part p.1.1 ≠ P.part p.1.2} := by
  rw [InformationTheory.bacMismatchCount_comm 1 0]
  exact bacMismatchCount_zero_one_clusterGraph Q P

private lemma two_mul_card_upperTriIndex_filter {n : ℕ} (R : Fin n → Fin n → Prop)
    [DecidableRel R] (hR : ∀ u v, R u v ↔ R v u) :
    2 * #{p : UpperTriIndex n | R p.1.1 p.1.2} =
      #{uv ∈ (Finset.univ : Finset (Fin n)).offDiag | R uv.1 uv.2} := by
  let S : Finset (UpperTriIndex n) := Finset.univ.filter fun p : UpperTriIndex n ↦ R p.1.1 p.1.2
  let f₁ : UpperTriIndex n → Fin n × Fin n := fun p ↦ (p.1.1, p.1.2)
  let f₂ : UpperTriIndex n → Fin n × Fin n := fun p ↦ (p.1.2, p.1.1)
  have hf₁ : Injective f₁ := fun p q h ↦
    Subtype.ext (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  have hf₂ : Injective f₂ := fun p q h ↦
    Subtype.ext (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
  have hdisj : Disjoint (S.image f₁) (S.image f₂) := by
    rw [Finset.disjoint_left]; intro uv h1 h2; simp only [mem_image, f₁, f₂] at h1 h2
    obtain ⟨p, _, rfl⟩ := h1; obtain ⟨q, _, hq⟩ := h2
    have hlt1 : p.1.1 < p.1.2 := p.2; have hlt2 : q.1.1 < q.1.2 := q.2
    obtain ⟨hq1, hq2⟩ := Prod.mk.inj hq
    rw [hq1, hq2] at hlt2; exact lt_asymm hlt1 hlt2
  have hunion :
      S.image f₁ ∪ S.image f₂ =
        (Finset.univ : Finset (Fin n)).offDiag.filter fun uv ↦ R uv.1 uv.2 := by
    ext ⟨u, v⟩
    simp only [mem_union, mem_image, mem_filter, mem_offDiag, mem_univ, true_and, S, f₁, f₂]
    constructor
    · rintro (⟨p, hp, hpuv⟩ | ⟨p, hp, hpuv⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpuv; exact ⟨p.2.ne, hp⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpuv; exact ⟨p.2.ne', (hR _ _).1 hp⟩
    · rintro ⟨hne, huv⟩
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · exact Or.inl ⟨⟨(u, v), hlt⟩, huv, rfl⟩
      · exact (hne rfl).elim
      · exact Or.inr ⟨⟨(v, u), hgt⟩, (hR _ _).1 huv, rfl⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hf₁,
    Finset.card_image_of_injective _ hf₂, two_mul]

private lemma card_offDiag_part_eq_and_ne {n : ℕ}
    (P Q : Finpartition (Finset.univ : Finset (Fin n))) :
    #{uv ∈ (Finset.univ : Finset (Fin n)).offDiag |
        P.part uv.1 = P.part uv.2 ∧ Q.part uv.1 ≠ Q.part uv.2} =
      ∑ A ∈ P.parts, ∑ B ∈ Q.parts, (A ∩ B).card * (A.card - (A ∩ B).card) := by
  classical
  have hfilter :
      ((Finset.univ : Finset (Fin n)).offDiag.filter fun uv ↦
        P.part uv.1 = P.part uv.2 ∧ Q.part uv.1 ≠ Q.part uv.2) =
      ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter fun uv ↦
        P.part uv.1 = P.part uv.2 ∧ Q.part uv.1 ≠ Q.part uv.2 := by
    ext ⟨u, v⟩
    simp only [mem_filter, mem_offDiag, mem_product, mem_univ, true_and, and_iff_right_iff_imp]
    rintro ⟨_, hQ⟩ rfl; exact hQ rfl
  rw [hfilter, Finset.card_filter, Finset.sum_product]
  have hinner : ∀ u : Fin n,
      (∑ v : Fin n, if P.part u = P.part v ∧ Q.part u ≠ Q.part v then 1 else 0) =
        (P.part u).card - (P.part u ∩ Q.part u).card := by
    intro u; rw [← Finset.card_filter]
    have hset : (Finset.univ.filter fun v : Fin n ↦ P.part u = P.part v ∧ Q.part u ≠ Q.part v) =
        P.part u \ (P.part u ∩ Q.part u) := by
      ext v; simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_inter]
      rw [P.mem_part_iff_part_eq_part (mem_univ v) (mem_univ u),
        Q.mem_part_iff_part_eq_part (mem_univ v) (mem_univ u)]
      tauto
    rw [hset]
    have hs := Finset.card_sdiff_add_card_eq_card
      (Finset.inter_subset_left (s₁ := P.part u) (s₂ := Q.part u))
    omega
  simp_rw [hinner]
  have hpartP : (Finset.univ : Finset (Fin n)) = P.parts.biUnion id := P.biUnion_parts.symm
  conv_lhs => arg 1; rw [hpartP]
  rw [Finset.sum_biUnion (fun A hA B hB hne ↦ P.disjoint hA hB hne)]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hpartQ : A = Q.parts.biUnion fun B ↦ A ∩ B := by
    ext u; simp only [mem_biUnion, mem_inter]
    exact ⟨fun hu ↦ ⟨Q.part u, Q.part_mem.2 (mem_univ u), hu, Q.mem_part (mem_univ u)⟩,
      fun ⟨_, _, huA, _⟩ ↦ huA⟩
  conv_lhs => dsimp only [id_eq]; rw [hpartQ]
  rw [Finset.sum_biUnion (s := Q.parts) (t := fun B ↦ A ∩ B) (fun B₁ hB₁ B₂ hB₂ hne ↦
    (Q.disjoint hB₁ hB₂ hne).mono inter_subset_right inter_subset_right)]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  have hcongr : ∀ u ∈ A ∩ B,
      (P.part u).card - (P.part u ∩ Q.part u).card = A.card - (A ∩ B).card := fun u hu ↦ by
    rw [P.part_eq_of_mem hA (mem_inter.1 hu).1, Q.part_eq_of_mem hB (mem_inter.1 hu).2]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]

/-- Twice the `(0, 1)` mismatch count from `clusterGraph Q` to `clusterGraph P` equals the
intersection-matrix sum `∑ A ∈ P.parts, ∑ B ∈ Q.parts, |A ∩ B| * (|A| - |A ∩ B|)`. -/
theorem two_mul_bacMismatchCount_zero_one_clusterGraph {n : ℕ}
    (P Q : Finpartition (Finset.univ : Finset (Fin n))) :
    2 * InformationTheory.bacMismatchCount 0 1 (graphUpperEquiv n (clusterGraph Q))
        (graphUpperEquiv n (clusterGraph P)) =
      ∑ A ∈ P.parts, ∑ B ∈ Q.parts, (A ∩ B).card * (A.card - (A ∩ B).card) := by
  classical
  rw [bacMismatchCount_zero_one_clusterGraph]
  convert (two_mul_card_upperTriIndex_filter
    (fun u v : Fin n ↦ P.part u = P.part v ∧ Q.part u ≠ Q.part v)
    (fun u v ↦ by simp [eq_comm])).trans (card_offDiag_part_eq_and_ne P Q)

/-- Twice the `(1, 0)` mismatch count from `clusterGraph Q` to `clusterGraph P` equals the
intersection-matrix sum `∑ B ∈ Q.parts, ∑ A ∈ P.parts, |A ∩ B| * (|B| - |A ∩ B|)`. -/
theorem two_mul_bacMismatchCount_one_zero_clusterGraph {n : ℕ}
    (P Q : Finpartition (Finset.univ : Finset (Fin n))) :
    2 * InformationTheory.bacMismatchCount 1 0 (graphUpperEquiv n (clusterGraph Q))
        (graphUpperEquiv n (clusterGraph P)) =
      ∑ B ∈ Q.parts, ∑ A ∈ P.parts, (A ∩ B).card * (B.card - (A ∩ B).card) := by
  rw [InformationTheory.bacMismatchCount_comm 1 0,
    two_mul_bacMismatchCount_zero_one_clusterGraph Q P]
  refine Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun A _ ↦ ?_
  rw [Finset.inter_comm]

/-! ### Explicit partitions (`buildPartition`) and interval-block discrepancies -/

/-- The partition of `Finset.univ : Finset (Fin n)` into the nonempty fibers of `f : Fin n → ℕ`. -/
noncomputable def buildPartition {n : ℕ} (f : Fin n → ℕ) :
    Finpartition (Finset.univ : Finset (Fin n)) := by
  classical
  exact (Finpartition.ofSetoid (Setoid.ker f) : Finpartition (Finset.univ : Finset (Fin n)))

@[simp]
theorem buildPartition_part_eq_iff {n : ℕ} (f : Fin n → ℕ) (u v : Fin n) :
    (buildPartition f).part u = (buildPartition f).part v ↔ f u = f v := by
  classical
  unfold buildPartition
  rw [← Finpartition.mem_part_iff_part_eq_part _ (mem_univ u) (mem_univ v),
    Finpartition.mem_part_ofSetoid_iff_rel]
  exact eq_comm

theorem clusterGraph_buildPartition_adj {n : ℕ} (f : Fin n → ℕ) (u v : Fin n) :
    (clusterGraph (buildPartition f)).Adj u v ↔ u ≠ v ∧ f u = f v := by
  rw [clusterGraph_adj, buildPartition_part_eq_iff]

/-- If every fiber of `f : Fin n → ℕ` has size at least `m`, then the upper-half adjacency
encoding of `clusterGraph (buildPartition f)` belongs to `communityCode n m`. -/
theorem buildPartition_mem_communityCode {n m : ℕ} (f : Fin n → ℕ)
    (hf : ∀ u : Fin n, m ≤ #{v : Fin n | f v = f u}) :
    graphUpperEquiv n (clusterGraph (buildPartition f)) ∈ communityCode n m := by
  classical
  rw [mem_communityCode_iff, Equiv.symm_apply_apply]
  refine isClusterGraph_clusterGraph fun B hB ↦ ?_
  unfold buildPartition Finpartition.ofSetoid at hB
  rw [Finpartition.ofSetSetoid_parts, Finset.mem_image] at hB
  obtain ⟨u, _, rfl⟩ := hB
  have heq : (Finset.univ.filter fun b : Fin n ↦ (Setoid.ker f).r u b) =
      Finset.univ.filter fun v : Fin n ↦ f v = f u := by ext v; simp [Setoid.ker_def, eq_comm]
  rw [heq]; exact hf u

theorem two_mul_bacMismatchCount_zero_one_buildPartition {n : ℕ} (f g : Fin n → ℕ) :
    2 * InformationTheory.bacMismatchCount 0 1
        (graphUpperEquiv n (clusterGraph (buildPartition g)))
        (graphUpperEquiv n (clusterGraph (buildPartition f))) =
      #{uv ∈ (Finset.univ : Finset (Fin n)).offDiag | f uv.1 = f uv.2 ∧ g uv.1 ≠ g uv.2} := by
  classical
  rw [bacMismatchCount_zero_one_clusterGraph]
  have hfilt :
      ((Finset.univ : Finset (Fin n)).offDiag.filter fun uv ↦
        (buildPartition f).part uv.1 = (buildPartition f).part uv.2 ∧
          (buildPartition g).part uv.1 ≠ (buildPartition g).part uv.2) =
      ((Finset.univ : Finset (Fin n)).offDiag.filter fun uv ↦
        f uv.1 = f uv.2 ∧ g uv.1 ≠ g uv.2) := by
    ext uv
    simp [buildPartition_part_eq_iff]
  have h2 :
      2 * #{p : UpperTriIndex n |
        (buildPartition f).part p.1.1 = (buildPartition f).part p.1.2 ∧
          (buildPartition g).part p.1.1 ≠ (buildPartition g).part p.1.2} =
      #{uv ∈ (Finset.univ : Finset (Fin n)).offDiag |
        (buildPartition f).part uv.1 = (buildPartition f).part uv.2 ∧
          (buildPartition g).part uv.1 ≠ (buildPartition g).part uv.2} := by
    convert two_mul_card_upperTriIndex_filter (fun u v : Fin n ↦ f u = f v ∧ g u ≠ g v)
      (fun u v ↦ by simp [eq_comm]) using 2
    simp [buildPartition_part_eq_iff]
  exact h2.trans (congrArg Finset.card hfilt)

theorem two_mul_bacMismatchCount_one_zero_buildPartition {n : ℕ} (f g : Fin n → ℕ) :
    2 * InformationTheory.bacMismatchCount 1 0
        (graphUpperEquiv n (clusterGraph (buildPartition g)))
        (graphUpperEquiv n (clusterGraph (buildPartition f))) =
      #{uv ∈ (Finset.univ : Finset (Fin n)).offDiag | g uv.1 = g uv.2 ∧ f uv.1 ≠ f uv.2} := by
  rw [InformationTheory.bacMismatchCount_comm 1 0,
    two_mul_bacMismatchCount_zero_one_buildPartition g f]

/-- Two-interval fiber labeling `[0, a)` and `[a, n)` on `Fin n`. -/
def intervalTwoLabel (a : ℕ) {n : ℕ} (i : Fin n) : ℕ :=
  if i.1 < a then 0 else 1

/-- Three-interval fiber labeling `[0, a)`, `[a, a + b)`, and `[a + b, n)` on `Fin n`. -/
def intervalThreeLabel (a b : ℕ) {n : ℕ} (i : Fin n) : ℕ :=
  if i.1 < a then 0 else if i.1 < a + b then 1 else 2

/-- Interval labeling obtained from `[0, m)`, `[m, 2m)`, `[2m, n)` by swapping `0` and `m`. -/
def swapTwoLabel (m : ℕ) {n : ℕ} (i : Fin n) : ℕ :=
  if i.1 = m ∨ (0 < i.1 ∧ i.1 < m) then 0
  else if i.1 = 0 ∨ (m < i.1 ∧ i.1 < 2 * m) then 1
  else 2

private lemma card_fin_lt {n a : ℕ} (ha : a ≤ n) : #{i : Fin n | i.1 < a} = a := by
  have himg : (Finset.univ.filter fun i : Fin n ↦ i.1 < a) =
      Finset.univ.image (Fin.castLE ha) := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective ha), Finset.card_univ,
    Fintype.card_fin]

private lemma card_fin_Ico {n a b : ℕ} (hab : b ≤ n) (ha : a ≤ b) :
    #{i : Fin n | a ≤ i.1 ∧ i.1 < b} = b - a := by
  have hsub : (Finset.univ.filter fun i : Fin n ↦ i.1 < a) ⊆
      Finset.univ.filter fun i : Fin n ↦ i.1 < b := fun i hi ↦ by
    simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact lt_of_lt_of_le hi ha
  have hsdiff : (Finset.univ.filter fun i : Fin n ↦ a ≤ i.1 ∧ i.1 < b) =
      (Finset.univ.filter fun i : Fin n ↦ i.1 < b) \
        (Finset.univ.filter fun i : Fin n ↦ i.1 < a) := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_sdiff]; omega
  rw [hsdiff]
  have hs := Finset.card_sdiff_add_card_eq_card hsub
  rw [card_fin_lt hab, card_fin_lt (ha.trans hab)] at hs; omega

private lemma card_fin_ge {n a : ℕ} (ha : a ≤ n) : #{i : Fin n | a ≤ i.1} = n - a := by
  have heq : (Finset.univ.filter fun i : Fin n ↦ a ≤ i.1) =
      Finset.univ.filter fun i : Fin n ↦ a ≤ i.1 ∧ i.1 < n := by ext i; simp
  rw [heq, card_fin_Ico le_rfl ha]

private lemma card_offDiag_mem_or_symm {n : ℕ} (S T : Finset (Fin n)) (hST : Disjoint S T) :
    #{uv ∈ (Finset.univ : Finset (Fin n)).offDiag |
        (uv.1 ∈ S ∧ uv.2 ∈ T) ∨ (uv.1 ∈ T ∧ uv.2 ∈ S)} = 2 * (S.card * T.card) := by
  have hdisj : Disjoint (S ×ˢ T) (T ×ˢ S) := by
    rw [Finset.disjoint_left]; intro uv h1 h2; rw [mem_product] at h1 h2
    exact Finset.disjoint_left.1 hST h1.1 h2.1
  have heq :
      ((Finset.univ : Finset (Fin n)).offDiag.filter fun uv ↦
        (uv.1 ∈ S ∧ uv.2 ∈ T) ∨ (uv.1 ∈ T ∧ uv.2 ∈ S)) = (S ×ˢ T) ∪ (T ×ˢ S) := by
    ext ⟨u, v⟩; simp only [mem_filter, mem_offDiag, mem_univ, true_and, mem_union, mem_product]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ h.elim
      (fun ⟨hu, hv⟩ ↦ ⟨fun heq ↦ Finset.disjoint_left.1 hST hu (heq ▸ hv), Or.inl ⟨hu, hv⟩⟩)
      (fun ⟨hu, hv⟩ ↦ ⟨fun heq ↦ Finset.disjoint_left.1 hST hv (heq.symm ▸ hu), Or.inr ⟨hu, hv⟩⟩)⟩
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
    Nat.mul_comm T.card S.card, two_mul]

private lemma bacMismatchCount_zero_one_buildPartition_of_pair {n k : ℕ} (f g : Fin n → ℕ)
    (S T : Finset (Fin n)) (hST : Disjoint S T) (hk : S.card * T.card = k)
    (hfilt : ∀ u v : Fin n, u ≠ v → ((f u = f v ∧ g u ≠ g v) ↔
      (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S))) :
    InformationTheory.bacMismatchCount 0 1
        (graphUpperEquiv n (clusterGraph (buildPartition g)))
        (graphUpperEquiv n (clusterGraph (buildPartition f))) = k := by
  have h2 := two_mul_bacMismatchCount_zero_one_buildPartition f g
  have heq :
      ((Finset.univ : Finset (Fin n)).offDiag.filter fun uv ↦ f uv.1 = f uv.2 ∧ g uv.1 ≠ g uv.2) =
      (Finset.univ : Finset (Fin n)).offDiag.filter fun uv ↦
        (uv.1 ∈ S ∧ uv.2 ∈ T) ∨ (uv.1 ∈ T ∧ uv.2 ∈ S) :=
    Finset.filter_congr fun ⟨u, v⟩ huv ↦ hfilt u v (Finset.mem_offDiag.1 huv).2.2
  rw [heq, card_offDiag_mem_or_symm S T hST, hk] at h2; omega

theorem intervalTwoLabel_mem_communityCode {n m a : ℕ}
    (ha : m ≤ a) (hb : m ≤ n - a) (han : a ≤ n) :
    graphUpperEquiv n (clusterGraph (buildPartition (intervalTwoLabel a))) ∈
      communityCode n m := by
  refine buildPartition_mem_communityCode _ fun u ↦ ?_
  dsimp only [intervalTwoLabel]
  split_ifs with hu
  · have heq : (Finset.univ.filter fun v : Fin n ↦ (if v.1 < a then 0 else 1) = 0) =
        Finset.univ.filter fun v : Fin n ↦ v.1 < a := by ext v; simp
    rw [heq, card_fin_lt han]; exact ha
  · have heq : (Finset.univ.filter fun v : Fin n ↦ (if v.1 < a then 0 else 1) = 1) =
        Finset.univ.filter fun v : Fin n ↦ a ≤ v.1 := by ext v; simp
    rw [heq, card_fin_ge han]; exact hb

theorem intervalThreeLabel_mem_communityCode {n m a b : ℕ}
    (ha : m ≤ a) (hb : m ≤ b) (hc : a + b = n ∨ m ≤ n - (a + b)) (habn : a + b ≤ n) :
    graphUpperEquiv n (clusterGraph (buildPartition (intervalThreeLabel a b))) ∈
      communityCode n m := by
  classical
  refine buildPartition_mem_communityCode _ fun u ↦ ?_
  dsimp only [intervalThreeLabel]
  split_ifs with hu1 hu2'
  · have heq : (Finset.univ.filter fun v : Fin n ↦
        (if v.1 < a then 0 else if v.1 < a + b then 1 else 2) = 0) =
        Finset.univ.filter fun v : Fin n ↦ v.1 < a := by
      ext v; simp only [mem_filter, mem_univ, true_and]; split_ifs <;> simp_all
    rw [heq, card_fin_lt (by omega)]; exact ha
  · have heq : (Finset.univ.filter fun v : Fin n ↦
        (if v.1 < a then 0 else if v.1 < a + b then 1 else 2) = 1) =
        Finset.univ.filter fun v : Fin n ↦ a ≤ v.1 ∧ v.1 < a + b := by
      ext v; simp only [mem_filter, mem_univ, true_and]; split_ifs <;> simp_all
    rw [heq, card_fin_Ico habn (by omega), Nat.add_sub_cancel_left]; exact hb
  · have heq : (Finset.univ.filter fun v : Fin n ↦
        (if v.1 < a then 0 else if v.1 < a + b then 1 else 2) = 2) =
        Finset.univ.filter fun v : Fin n ↦ a + b ≤ v.1 := by
      ext v; simp only [mem_filter, mem_univ, true_and]; split_ifs <;> simp_all; omega
    have hlt_n : a + b < n := lt_of_le_of_lt (Nat.not_lt.1 hu2') u.2
    rw [heq, card_fin_ge habn]; omega

private lemma swapTwoLabel_eq_intervalThree_swap {n m : ℕ} (hm : 2 ≤ m) (h2m : 2 * m ≤ n)
    (v : Fin n) :
    swapTwoLabel m v =
      intervalThreeLabel m m (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨m, by omega⟩ v) := by
  classical
  let v0 : Fin n := ⟨0, by omega⟩; let vm : Fin n := ⟨m, by omega⟩
  dsimp only [swapTwoLabel, intervalThreeLabel]
  by_cases hv0 : v = v0
  · subst hv0; simp only [Equiv.swap_apply_left, v0]; split_ifs <;> simp_all; omega
  · by_cases hvm : v = vm
    · subst hvm; simp only [Equiv.swap_apply_right, vm]; split_ifs <;> simp_all; omega
    · rw [Equiv.swap_apply_of_ne_of_ne hv0 hvm]
      have hv0' : v.1 ≠ 0 := fun h ↦ hv0 (Fin.ext h)
      have hvm' : v.1 ≠ m := fun h ↦ hvm (Fin.ext h)
      split_ifs <;> omega

theorem swapTwoLabel_mem_communityCode {n m : ℕ} (hm : 2 ≤ m) (h2m : 2 * m ≤ n)
    (hc : 2 * m = n ∨ m ≤ n - 2 * m) :
    graphUpperEquiv n (clusterGraph (buildPartition (swapTwoLabel m))) ∈ communityCode n m := by
  classical
  let τ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨m, by omega⟩
  refine buildPartition_mem_communityCode _ fun u ↦ ?_
  have hfib : (Finset.univ.filter fun v : Fin n ↦ swapTwoLabel m v = swapTwoLabel m u) =
      (Finset.univ.filter fun w : Fin n ↦
        intervalThreeLabel m m w = intervalThreeLabel m m (τ u)).map τ.symm.toEmbedding := by
    ext v; simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding,
      swapTwoLabel_eq_intervalThree_swap hm h2m]
    exact ⟨fun hv ↦ ⟨τ v, hv, τ.symm_apply_apply v⟩, fun ⟨w, hw, hwv⟩ ↦ by
      rw [← hwv, τ.apply_symm_apply]; exact hw⟩
  rw [hfib, Finset.card_map]
  have h3 := intervalThreeLabel_mem_communityCode (n := n) (m := m) (a := m) (b := m)
    le_rfl le_rfl (by omega) (by omega)
  rw [mem_communityCode_iff, Equiv.symm_apply_apply, isClusterGraph_iff_isP3Free] at h3
  have hsub : (Finset.univ.filter fun w : Fin n ↦
      intervalThreeLabel m m w = intervalThreeLabel m m (τ u)) =
      Finset.univ.filter fun w : Fin n ↦
        w = τ u ∨ (clusterGraph (buildPartition (intervalThreeLabel m m))).Adj (τ u) w := by
    ext w; simp only [mem_filter, mem_univ, true_and, clusterGraph_buildPartition_adj]
    by_cases hw : w = τ u <;> simp [hw, eq_comm]
  rw [hsub]; exact h3.2 (τ u)

theorem bacDiscrepancy_intervalThree_shift {p q : ℝ} {n a b : ℕ}
    (hb : 1 ≤ b) (habn : a + b ≤ n) :
    InformationTheory.bacDiscrepancy p q
        (graphUpperEquiv n (clusterGraph (buildPartition (intervalThreeLabel (a + 1) (b - 1)))))
        (graphUpperEquiv n (clusterGraph (buildPartition (intervalThreeLabel a b)))) =
      InformationTheory.bacDiscrepancyWeight p q * (a : ℝ) + ((b - 1 : ℕ) : ℝ) := by
  classical
  have ha1b : a + 1 + (b - 1) = a + b := by omega
  have hb' : a + (b - 1) + 1 = a + b := by omega
  let va : Fin n := ⟨a, by omega⟩
  have hd01 :
      InformationTheory.bacMismatchCount 0 1
        (graphUpperEquiv n (clusterGraph (buildPartition (intervalThreeLabel (a + 1) (b - 1)))))
        (graphUpperEquiv n (clusterGraph (buildPartition (intervalThreeLabel a b)))) = b - 1 :=
    bacMismatchCount_zero_one_buildPartition_of_pair (n := n)
      (intervalThreeLabel a b) (intervalThreeLabel (a + 1) (b - 1)) {va}
      (Finset.univ.filter fun i : Fin n ↦ a + 1 ≤ i.1 ∧ i.1 < a + b)
      (by rw [Finset.disjoint_singleton_left]; simp [va])
      (by rw [Finset.card_singleton, one_mul, card_fin_Ico habn (by omega)]; omega)
      (fun u v huv ↦ by
        have hne : u.1 ≠ v.1 := Fin.val_ne_of_ne huv
        dsimp only [va]
        simp only [intervalThreeLabel, ha1b, Finset.mem_singleton, mem_filter, mem_univ, true_and,
          Fin.ext_iff]
        split_ifs <;> simp_all <;> omega)
  have hd10 :
      InformationTheory.bacMismatchCount 1 0
        (graphUpperEquiv n (clusterGraph (buildPartition (intervalThreeLabel (a + 1) (b - 1)))))
        (graphUpperEquiv n (clusterGraph (buildPartition (intervalThreeLabel a b)))) = a := by
    rw [InformationTheory.bacMismatchCount_comm 1 0]
    exact bacMismatchCount_zero_one_buildPartition_of_pair (n := n)
      (intervalThreeLabel (a + 1) (b - 1)) (intervalThreeLabel a b) {va}
      (Finset.univ.filter fun i : Fin n ↦ i.1 < a)
      (by rw [Finset.disjoint_singleton_left]; simp [va])
      (by rw [Finset.card_singleton, one_mul, card_fin_lt (by omega)])
      (fun u v huv ↦ by
        have hne : u.1 ≠ v.1 := Fin.val_ne_of_ne huv
        dsimp only [va]
        simp only [intervalThreeLabel, ha1b, Finset.mem_singleton, mem_filter, mem_univ, true_and,
          Fin.ext_iff]
        split_ifs <;> simp_all <;> omega)
  rw [InformationTheory.bacDiscrepancy_def, hd10, hd01]

theorem bacDiscrepancy_intervalTwo_shift {p q : ℝ} {n m : ℕ} (hmn : m + 1 ≤ n) :
    InformationTheory.bacDiscrepancy p q
        (graphUpperEquiv n (clusterGraph (buildPartition (intervalTwoLabel (m + 1)))))
        (graphUpperEquiv n (clusterGraph (buildPartition (intervalTwoLabel m)))) =
      ((n - m - 1 : ℕ) : ℝ) + InformationTheory.bacDiscrepancyWeight p q * (m : ℝ) := by
  classical
  let vm : Fin n := ⟨m, by omega⟩
  have hd01 :
      InformationTheory.bacMismatchCount 0 1
        (graphUpperEquiv n (clusterGraph (buildPartition (intervalTwoLabel (m + 1)))))
        (graphUpperEquiv n (clusterGraph (buildPartition (intervalTwoLabel m)))) =
      n - m - 1 :=
    bacMismatchCount_zero_one_buildPartition_of_pair (n := n)
      (intervalTwoLabel m) (intervalTwoLabel (m + 1)) {vm}
      (Finset.univ.filter fun i : Fin n ↦ m + 1 ≤ i.1)
      (by rw [Finset.disjoint_singleton_left]; simp [vm])
      (by rw [Finset.card_singleton, one_mul, card_fin_ge hmn]; omega)
      (fun u v huv ↦ by
        have hne : u.1 ≠ v.1 := Fin.val_ne_of_ne huv
        have hu2 := u.2; have hv2 := v.2
        dsimp only [vm]
        simp only [intervalTwoLabel, Finset.mem_singleton, mem_filter, mem_univ, true_and,
          Fin.ext_iff]
        split_ifs <;> simp_all <;> omega)
  have hd10 :
      InformationTheory.bacMismatchCount 1 0
        (graphUpperEquiv n (clusterGraph (buildPartition (intervalTwoLabel (m + 1)))))
        (graphUpperEquiv n (clusterGraph (buildPartition (intervalTwoLabel m)))) = m := by
    rw [InformationTheory.bacMismatchCount_comm 1 0]
    exact bacMismatchCount_zero_one_buildPartition_of_pair (n := n)
      (intervalTwoLabel (m + 1)) (intervalTwoLabel m) {vm}
      (Finset.univ.filter fun i : Fin n ↦ i.1 < m)
      (by rw [Finset.disjoint_singleton_left]; simp [vm])
      (by rw [Finset.card_singleton, one_mul, card_fin_lt (by omega)])
      (fun u v huv ↦ by
        have hne : u.1 ≠ v.1 := Fin.val_ne_of_ne huv
        have hu2 := u.2; have hv2 := v.2
        dsimp only [vm]
        simp only [intervalTwoLabel, Finset.mem_singleton, mem_filter, mem_univ, true_and,
          Fin.ext_iff]
        split_ifs <;> simp_all <;> omega)
  rw [InformationTheory.bacDiscrepancy_def, hd10, hd01, add_comm]

theorem bacDiscrepancy_intervalTwo_all {p q : ℝ} {n m : ℕ} (hmn : m ≤ n) :
    InformationTheory.bacDiscrepancy p q
        (graphUpperEquiv n (clusterGraph (buildPartition (intervalTwoLabel m))))
        (graphUpperEquiv n (clusterGraph (buildPartition (fun _ : Fin n ↦ 0)))) =
      (m : ℝ) * ((n - m : ℕ) : ℝ) := by
  classical
  have hd10 :
      InformationTheory.bacMismatchCount 1 0
        (graphUpperEquiv n (clusterGraph (buildPartition (intervalTwoLabel m))))
        (graphUpperEquiv n (clusterGraph (buildPartition (fun _ : Fin n ↦ 0)))) = 0 := by
    have h2 := two_mul_bacMismatchCount_one_zero_buildPartition (n := n)
      (fun _ : Fin n ↦ 0) (intervalTwoLabel m)
    have hemp :
        ((Finset.univ : Finset (Fin n)).offDiag.filter fun uv ↦
          intervalTwoLabel m uv.1 = intervalTwoLabel m uv.2 ∧ (0 : ℕ) ≠ (0 : ℕ)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro ⟨u, v⟩ _; simp
    rw [hemp, Finset.card_empty] at h2; omega
  have hd01 := bacMismatchCount_zero_one_buildPartition_of_pair (n := n)
    (fun _ : Fin n ↦ 0) (intervalTwoLabel m)
    (Finset.univ.filter fun i : Fin n ↦ i.1 < m)
    (Finset.univ.filter fun i : Fin n ↦ m ≤ i.1)
    (by rw [Finset.disjoint_left]; intro i h1 h2; simp only [mem_filter] at h1 h2; omega)
    (by rw [card_fin_lt hmn, card_fin_ge hmn])
    (fun u v _ ↦ by
      have hu2 := u.2; have hv2 := v.2
      simp only [intervalTwoLabel, mem_filter, mem_univ, true_and]; split_ifs <;> omega)
  rw [InformationTheory.bacDiscrepancy_def, hd10, hd01, Nat.cast_zero, mul_zero, zero_add,
    Nat.cast_mul]

theorem bacDiscrepancy_intervalThree_split {p q : ℝ} {n a b : ℕ} (habn : a + b ≤ n) :
    InformationTheory.bacDiscrepancy p q
        (graphUpperEquiv n (clusterGraph (buildPartition (intervalThreeLabel a b))))
        (graphUpperEquiv n (clusterGraph (buildPartition (intervalTwoLabel (a + b))))) =
      (a : ℝ) * (b : ℝ) := by
  classical
  have hd10 :
      InformationTheory.bacMismatchCount 1 0
        (graphUpperEquiv n (clusterGraph (buildPartition (intervalThreeLabel a b))))
        (graphUpperEquiv n (clusterGraph (buildPartition (intervalTwoLabel (a + b))))) = 0 := by
    have h2 := two_mul_bacMismatchCount_one_zero_buildPartition (n := n)
      (intervalTwoLabel (a + b)) (intervalThreeLabel a b)
    have hemp :
        ((Finset.univ : Finset (Fin n)).offDiag.filter fun uv ↦
          intervalThreeLabel a b uv.1 = intervalThreeLabel a b uv.2 ∧
            intervalTwoLabel (a + b) uv.1 ≠ intervalTwoLabel (a + b) uv.2) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro ⟨u, v⟩ _
      simp only [intervalThreeLabel, intervalTwoLabel]; split_ifs <;> simp_all <;> omega
    rw [hemp, Finset.card_empty] at h2; omega
  have hd01 := bacMismatchCount_zero_one_buildPartition_of_pair (n := n)
    (intervalTwoLabel (a + b)) (intervalThreeLabel a b)
    (Finset.univ.filter fun i : Fin n ↦ i.1 < a)
    (Finset.univ.filter fun i : Fin n ↦ a ≤ i.1 ∧ i.1 < a + b)
    (by rw [Finset.disjoint_left]; intro i h1 h2; simp only [mem_filter] at h1 h2; omega)
    (by rw [card_fin_lt (by omega), card_fin_Ico habn (by omega), Nat.add_sub_cancel_left])
    (fun u v _ ↦ by
      simp only [intervalThreeLabel, intervalTwoLabel, mem_filter, mem_univ, true_and]
      split_ifs <;> simp_all <;> omega)
  rw [InformationTheory.bacDiscrepancy_def, hd10, hd01, Nat.cast_zero, mul_zero, zero_add,
    Nat.cast_mul]

theorem bacDiscrepancy_swapTwo {p q : ℝ} {n m : ℕ} (hm : 2 ≤ m) (h2m : 2 * m ≤ n) :
    InformationTheory.bacDiscrepancy p q
        (graphUpperEquiv n (clusterGraph (buildPartition (swapTwoLabel m))))
        (graphUpperEquiv n (clusterGraph (buildPartition (intervalThreeLabel m m)))) =
      2 * ((m - 1 : ℕ) : ℝ) * (1 + InformationTheory.bacDiscrepancyWeight p q) := by
  classical
  let v0 : Fin n := ⟨0, by omega⟩; let vm : Fin n := ⟨m, by omega⟩
  have hd01 :
      InformationTheory.bacMismatchCount 0 1
        (graphUpperEquiv n (clusterGraph (buildPartition (swapTwoLabel m))))
        (graphUpperEquiv n (clusterGraph (buildPartition (intervalThreeLabel m m)))) =
      2 * (m - 1) := by
    have h2 := two_mul_bacMismatchCount_zero_one_buildPartition (n := n)
      (intervalThreeLabel m m) (swapTwoLabel m)
    let S₀ : Finset (Fin n) := {v0}
    let T₀ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 1 ≤ i.1 ∧ i.1 < m
    let S₁ : Finset (Fin n) := {vm}
    let T₁ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ m + 1 ≤ i.1 ∧ i.1 < 2 * m
    have hST₀ : Disjoint S₀ T₀ := by rw [Finset.disjoint_singleton_left]; simp [T₀, v0]
    have hST₁ : Disjoint S₁ T₁ := by rw [Finset.disjoint_singleton_left]; simp [T₁, vm]
    let E₀ := (Finset.univ : Finset (Fin n)).offDiag.filter fun uv ↦
      (uv.1 ∈ S₀ ∧ uv.2 ∈ T₀) ∨ (uv.1 ∈ T₀ ∧ uv.2 ∈ S₀)
    let E₁ := (Finset.univ : Finset (Fin n)).offDiag.filter fun uv ↦
      (uv.1 ∈ S₁ ∧ uv.2 ∈ T₁) ∨ (uv.1 ∈ T₁ ∧ uv.2 ∈ S₁)
    have hdisjE : Disjoint E₀ E₁ := by
      rw [Finset.disjoint_left]; intro ⟨u, v⟩ h0 h1
      dsimp only [E₀, E₁, S₀, T₀, S₁, T₁, v0, vm] at h0 h1
      simp only [mem_filter, Finset.mem_singleton, Fin.ext_iff] at h0 h1
      omega
    have hunionE :
        ((Finset.univ : Finset (Fin n)).offDiag.filter fun uv ↦
          intervalThreeLabel m m uv.1 = intervalThreeLabel m m uv.2 ∧
            swapTwoLabel m uv.1 ≠ swapTwoLabel m uv.2) = E₀ ∪ E₁ := by
      dsimp only [E₀, E₁, S₀, T₀, S₁, T₁, v0, vm]
      rw [← Finset.filter_or]
      refine Finset.filter_congr fun ⟨u, v⟩ _ ↦ ?_
      dsimp only [intervalThreeLabel, swapTwoLabel]
      simp only [mem_filter, mem_singleton, mem_univ, true_and, Fin.ext_iff]
      constructor
      · rintro ⟨h3, hs⟩; split_ifs at h3 hs <;> simp_all <;> omega
      · rintro (h | h) <;> split_ifs <;> simp_all <;> omega
    rw [hunionE, Finset.card_union_of_disjoint hdisjE, card_offDiag_mem_or_symm S₀ T₀ hST₀,
      card_offDiag_mem_or_symm S₁ T₁ hST₁] at h2
    dsimp only [S₀, S₁, T₀, T₁] at h2
    rw [Finset.card_singleton, Finset.card_singleton, one_mul, one_mul,
      card_fin_Ico (by omega) (by omega), card_fin_Ico h2m (by omega),
      show 2 * m - (m + 1) = m - 1 by omega] at h2
    omega
  have hd10 :
      InformationTheory.bacMismatchCount 1 0
        (graphUpperEquiv n (clusterGraph (buildPartition (swapTwoLabel m))))
        (graphUpperEquiv n (clusterGraph (buildPartition (intervalThreeLabel m m)))) =
      2 * (m - 1) := by
    have h2 := two_mul_bacMismatchCount_one_zero_buildPartition (n := n)
      (intervalThreeLabel m m) (swapTwoLabel m)
    let τ : Equiv.Perm (Fin n) := Equiv.swap v0 vm
    have hcard_eq :
        #{uv ∈ (Finset.univ : Finset (Fin n)).offDiag |
          swapTwoLabel m uv.1 = swapTwoLabel m uv.2 ∧
            intervalThreeLabel m m uv.1 ≠ intervalThreeLabel m m uv.2} =
        #{uv ∈ (Finset.univ : Finset (Fin n)).offDiag |
          intervalThreeLabel m m uv.1 = intervalThreeLabel m m uv.2 ∧
            swapTwoLabel m uv.1 ≠ swapTwoLabel m uv.2} := by
      refine Finset.card_bij (fun uv _ ↦ (τ uv.1, τ uv.2)) ?_ ?_ ?_
      · intro ⟨u, v⟩ huv
        dsimp only [τ] at *
        simp only [mem_filter, mem_offDiag, mem_univ, true_and,
          swapTwoLabel_eq_intervalThree_swap hm h2m] at huv ⊢
        exact ⟨(Equiv.swap v0 vm).injective.ne huv.1, huv.2.1,
          by simpa [v0, vm] using huv.2.2⟩
      · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
        exact Prod.ext (τ.injective (congrArg Prod.fst h)) (τ.injective (congrArg Prod.snd h))
      · intro ⟨u, v⟩ huv
        dsimp only [τ] at *
        simp only [mem_filter, mem_offDiag, mem_univ, true_and,
          swapTwoLabel_eq_intervalThree_swap hm h2m] at huv ⊢
        exact ⟨(Equiv.swap v0 vm u, Equiv.swap v0 vm v),
          ⟨(Equiv.swap v0 vm).injective.ne huv.1, by simpa [v0, vm] using huv.2.1,
            by simpa [v0, vm] using huv.2.2⟩,
          Prod.ext (by simp) (by simp)⟩
    rw [hcard_eq, ← two_mul_bacMismatchCount_zero_one_buildPartition, hd01] at h2; omega
  rw [InformationTheory.bacDiscrepancy_def, hd10, hd01]; push_cast; ring

/-! ### Arithmetic, partition, and cut-weight lemmas -/

private lemma nat_sq_le_mul {a b m : ℕ} (ha : m ≤ a) (hb : m ≤ b) : m ^ 2 ≤ a * b := by
  rw [sq]; exact Nat.mul_le_mul ha hb

private lemma nat_add_sub_one_le_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : a + b - 1 ≤ a * b := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
  calc a' + 1 + (b' + 1) - 1 = a' + b' + 1 := by omega
    _ ≤ a' + b' + 1 + a' * b' := Nat.le_add_right _ _
    _ = (a' + 1) * (b' + 1) := by ring

theorem nat_m_sub_one_le_mul_sub {k m : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m - 1) :
    m - 1 ≤ k * (m - k) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m - (k' + 1) ≠ 0)
  rw [hd', Nat.succ_mul, Nat.mul_succ]
  omega

private lemma nat_m_le_mul_sub_of_mid {k m : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m - 2) :
    m ≤ k * (m - k) := by
  have h1 : 2 * (m - k) ≤ k * (m - k) := Nat.mul_le_mul_right (m - k) hk2
  have h2 : k * 2 ≤ k * (m - k) := Nat.mul_le_mul_left k (by omega)
  omega

theorem parts_card_lt_of_lt_mul {n m k : ℕ} (hk : n < k * m)
    {P : Finpartition (Finset.univ : Finset (Fin n))} (hP : ∀ A ∈ P.parts, m ≤ A.card) :
    P.parts.card < k := by
  by_contra hge
  have hk_le : k ≤ P.parts.card := by omega
  have hsum : ∑ A ∈ P.parts, A.card = n := by simpa using P.sum_card_parts
  have hbound : k * m ≤ ∑ A ∈ P.parts, A.card := by
    calc k * m ≤ P.parts.card * m := Nat.mul_le_mul_right m hk_le
      _ = ∑ _ ∈ P.parts, m := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ A ∈ P.parts, A.card := Finset.sum_le_sum hP
  omega

theorem sum_inter_parts_eq {n : ℕ} (A : Finset (Fin n))
    (Q : Finpartition (Finset.univ : Finset (Fin n))) :
    ∑ B ∈ Q.parts, (A ∩ B).card = A.card := by
  have hpart : A = Q.parts.biUnion fun B ↦ A ∩ B := by
    ext u; simp only [mem_biUnion, mem_inter]
    exact ⟨fun hu ↦ ⟨Q.part u, Q.part_mem.2 (mem_univ u), hu, Q.mem_part (mem_univ u)⟩,
      fun ⟨_, _, huA, _⟩ ↦ huA⟩
  conv_rhs => rw [hpart]
  exact (Finset.card_biUnion fun B₁ hB₁ B₂ hB₂ hne ↦
    (Q.disjoint hB₁ hB₂ hne).mono inter_subset_right inter_subset_right).symm

theorem card_inter_pair_le {n : ℕ} {P : Finpartition (Finset.univ : Finset (Fin n))}
    {A₁ A₂ : Finset (Fin n)} (hA₁ : A₁ ∈ P.parts) (hA₂ : A₂ ∈ P.parts) (hA12 : A₁ ≠ A₂)
    (B : Finset (Fin n)) :
    (A₁ ∩ B).card + (A₂ ∩ B).card ≤ B.card := by
  have hdisj : Disjoint (A₁ ∩ B) (A₂ ∩ B) :=
    (P.disjoint hA₁ hA₂ hA12).mono inter_subset_left inter_subset_left
  rw [← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_card (Finset.union_subset inter_subset_right inter_subset_right)

theorem card_inter_pair_eq {n : ℕ} {A B₁ B₂ : Finset (Fin n)}
    (hdisj : Disjoint B₁ B₂) (hsub : A ⊆ B₁ ∪ B₂) :
    (A ∩ B₁).card + (A ∩ B₂).card = A.card := by
  have hdisj' : Disjoint (A ∩ B₁) (A ∩ B₂) := hdisj.mono inter_subset_right inter_subset_right
  have hunion : A ∩ B₁ ∪ A ∩ B₂ = A := by
    ext u; simp only [mem_union, mem_inter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hu ↦
      (mem_union.1 (hsub hu)).elim (fun h1 ↦ Or.inl ⟨hu, h1⟩) (fun h2 ↦ Or.inr ⟨hu, h2⟩)⟩
  rw [← Finset.card_union_of_disjoint hdisj', hunion]

theorem eq_of_two_parts_inter_zero {n : ℕ}
    {P Q : Finpartition (Finset.univ : Finset (Fin n))}
    {A₁ A₂ B₁ B₂ : Finset (Fin n)}
    (hPparts : P.parts = {A₁, A₂}) (hQparts : Q.parts = {B₁, B₂})
    (hA12 : A₁ ≠ A₂) (hB12 : B₁ ≠ B₂)
    (h01 : (A₁ ∩ B₁).card = 0) (h02 : (A₂ ∩ B₂).card = 0) : P = Q := by
  classical
  have hA₁ : A₁ ∈ P.parts := by simp [hPparts]
  have hA₂ : A₂ ∈ P.parts := by simp [hPparts]
  have hB₁ : B₁ ∈ Q.parts := by simp [hQparts]
  have hB₂ : B₂ ∈ Q.parts := by simp [hQparts]
  have hsub1 : A₁ ⊆ B₂ := fun u hu ↦ by
    have huQ := Q.biUnion_parts ▸ mem_univ u; rw [hQparts] at huQ
    simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, id_eq] at huQ
    rcases huQ with ⟨B, hB | hB, huB⟩
    · rw [hB] at huB
      have hpos : 0 < (A₁ ∩ B₁).card := Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨hu, huB⟩⟩
      omega
    · rw [hB] at huB; exact huB
  have hsub2 : A₂ ⊆ B₁ := fun u hu ↦ by
    have huQ := Q.biUnion_parts ▸ mem_univ u; rw [hQparts] at huQ
    simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, id_eq] at huQ
    rcases huQ with ⟨B, hB | hB, huB⟩
    · rw [hB] at huB; exact huB
    · rw [hB] at huB
      have hpos : 0 < (A₂ ∩ B₂).card := Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨hu, huB⟩⟩
      omega
  have hsub3 : B₁ ⊆ A₂ := fun u hu ↦ by
    have huP := P.biUnion_parts ▸ mem_univ u; rw [hPparts] at huP
    simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, id_eq] at huP
    rcases huP with ⟨A, hA | hA, huA⟩
    · rw [hA] at huA
      have hpos : 0 < (A₁ ∩ B₁).card := Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨huA, hu⟩⟩
      omega
    · rw [hA] at huA; exact huA
  have hsub4 : B₂ ⊆ A₁ := fun u hu ↦ by
    have huP := P.biUnion_parts ▸ mem_univ u; rw [hPparts] at huP
    simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, id_eq] at huP
    rcases huP with ⟨A, hA | hA, huA⟩
    · rw [hA] at huA; exact huA
    · rw [hA] at huA
      have hpos : 0 < (A₂ ∩ B₂).card := Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨huA, hu⟩⟩
      omega
  have _ := P.disjoint hA₁ hA₂ hA12; have _ := Q.disjoint hB₁ hB₂ hB12
  exact Finpartition.ext (by
    rw [hPparts, hQparts, Finset.Subset.antisymm hsub1 hsub4, Finset.Subset.antisymm hsub2 hsub3,
      Finset.pair_comm])

private lemma exists_refined_merge {n m : ℕ} (hm : 1 ≤ m)
    {P Q : Finpartition (Finset.univ : Finset (Fin n))}
    (hP : ∀ A ∈ P.parts, m ≤ A.card) (hQ : ∀ B ∈ Q.parts, m ≤ B.card) (hPQ : P ≠ Q)
    (hsub : ∀ A ∈ P.parts, ∀ B ∈ Q.parts, (A ∩ B).card ≠ 0 → A ⊆ B) :
    ∃ B₀ ∈ Q.parts, ∃ A₁ ∈ P.parts, ∃ A₂ ∈ P.parts, A₁ ≠ A₂ ∧ A₁ ⊆ B₀ ∧ A₂ ⊆ B₀ := by
  classical
  by_contra hno; push Not at hno
  have hQP : Q.parts ⊆ P.parts := by
    intro B hB
    obtain ⟨u, huB⟩ := Finset.card_pos.1 (lt_of_lt_of_le hm (hQ B hB))
    have hA₁sub : P.part u ⊆ B := hsub _ (P.part_mem.2 (mem_univ u)) B hB
      (Finset.card_pos.2 ⟨u, Finset.mem_inter.2 ⟨P.mem_part (mem_univ u), huB⟩⟩).ne'
    have hBeq : B = P.part u := by
      refine Finset.Subset.antisymm (fun v hvB ↦ ?_) hA₁sub
      have hA₂sub : P.part v ⊆ B := hsub _ (P.part_mem.2 (mem_univ v)) B hB
        (Finset.card_pos.2 ⟨v, Finset.mem_inter.2 ⟨P.mem_part (mem_univ v), hvB⟩⟩).ne'
      have hpart_eq : P.part u = P.part v := by
        by_contra hne
        exact hno B hB (P.part u) (P.part_mem.2 (mem_univ u))
          (P.part v) (P.part_mem.2 (mem_univ v)) hne hA₁sub hA₂sub
      rw [hpart_eq]; exact P.mem_part (mem_univ v)
    rw [hBeq]; exact P.part_mem.2 (mem_univ u)
  have hsum_eq : ∑ B ∈ Q.parts, B.card = ∑ A ∈ P.parts, A.card := by
    rw [Q.sum_card_parts, P.sum_card_parts]
  have hdiff_zero : ∑ A ∈ P.parts \ Q.parts, A.card = 0 := by
    have hs := Finset.sum_sdiff hQP (f := Finset.card); omega
  have hsdiff_emp : P.parts \ Q.parts = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro A hA
    have hle := Finset.single_le_sum (f := Finset.card) (fun _ _ ↦ Nat.zero_le _) hA
    have hAm := hP A (Finset.mem_sdiff.1 hA).1; omega
  exact hPQ (Finpartition.ext
    (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.1 hsdiff_emp) hQP))

private lemma cut_ge_two_mul_piece {n : ℕ} (A : Finset (Fin n))
    (Q : Finpartition (Finset.univ : Finset (Fin n))) {B₀ : Finset (Fin n)} (hB₀ : B₀ ∈ Q.parts) :
    2 * ((A ∩ B₀).card * (A.card - (A ∩ B₀).card)) ≤
      ∑ B ∈ Q.parts, (A ∩ B).card * (A.card - (A ∩ B).card) := by
  have hsum_card := sum_inter_parts_eq A Q
  have hsplit : ∑ B ∈ Q.parts, (A ∩ B).card =
      (A ∩ B₀).card + ∑ B ∈ Q.parts.erase B₀, (A ∩ B).card :=
    (Finset.add_sum_erase Q.parts (fun B ↦ (A ∩ B).card) hB₀).symm
  have hle_sum : ((A ∩ B₀).card) * (A.card - (A ∩ B₀).card) ≤
      ∑ B ∈ Q.parts.erase B₀, (A ∩ B).card * (A.card - (A ∩ B).card) := by
    calc (A ∩ B₀).card * (A.card - (A ∩ B₀).card)
        = ∑ B ∈ Q.parts.erase B₀, (A ∩ B).card * (A ∩ B₀).card := by
          rw [← Finset.sum_mul, Nat.mul_comm]; congr 1; omega
      _ ≤ ∑ B ∈ Q.parts.erase B₀, (A ∩ B).card * (A.card - (A ∩ B).card) := by
          refine Finset.sum_le_sum fun B hB ↦ Nat.mul_le_mul_left _ ?_
          have hsingle := Finset.single_le_sum (f := fun C ↦ (A ∩ C).card)
            (fun _ _ ↦ Nat.zero_le _) hB
          omega
  rw [← Finset.add_sum_erase Q.parts (fun B ↦ (A ∩ B).card * (A.card - (A ∩ B).card)) hB₀]
  omega

theorem mismatch_zero_one_ge_piece {n : ℕ}
    {P Q : Finpartition (Finset.univ : Finset (Fin n))}
    {A : Finset (Fin n)} (hA : A ∈ P.parts) {B : Finset (Fin n)} (hB : B ∈ Q.parts) :
    (A ∩ B).card * (A.card - (A ∩ B).card) ≤
      InformationTheory.bacMismatchCount 0 1 (graphUpperEquiv n (clusterGraph Q))
        (graphUpperEquiv n (clusterGraph P)) := by
  have h2 := two_mul_bacMismatchCount_zero_one_clusterGraph P Q
  have hcut := cut_ge_two_mul_piece A Q hB
  have hsingle := Finset.single_le_sum
    (f := fun A' ↦ ∑ B' ∈ Q.parts, (A' ∩ B').card * (A'.card - (A' ∩ B').card))
    (fun _ _ ↦ Nat.zero_le _) hA
  omega

private lemma mismatch_one_zero_ge_piece {n : ℕ}
    {P Q : Finpartition (Finset.univ : Finset (Fin n))}
    {A : Finset (Fin n)} (hA : A ∈ P.parts) {B : Finset (Fin n)} (hB : B ∈ Q.parts) :
    (A ∩ B).card * (B.card - (A ∩ B).card) ≤
      InformationTheory.bacMismatchCount 1 0 (graphUpperEquiv n (clusterGraph Q))
        (graphUpperEquiv n (clusterGraph P)) := by
  rw [InformationTheory.bacMismatchCount_comm 1 0, Finset.inter_comm]
  exact mismatch_zero_one_ge_piece hB hA

theorem mismatch_zero_one_ge_two_pieces {n : ℕ}
    {P Q : Finpartition (Finset.univ : Finset (Fin n))}
    {A₁ A₂ : Finset (Fin n)} (hA₁ : A₁ ∈ P.parts) (hA₂ : A₂ ∈ P.parts) (hA12 : A₁ ≠ A₂)
    {B₁ B₂ : Finset (Fin n)} (hB₁ : B₁ ∈ Q.parts) (hB₂ : B₂ ∈ Q.parts) :
    (A₁ ∩ B₁).card * (A₁.card - (A₁ ∩ B₁).card) +
      (A₂ ∩ B₂).card * (A₂.card - (A₂ ∩ B₂).card) ≤
        InformationTheory.bacMismatchCount 0 1 (graphUpperEquiv n (clusterGraph Q))
          (graphUpperEquiv n (clusterGraph P)) := by
  have h2 := two_mul_bacMismatchCount_zero_one_clusterGraph P Q
  have hcut₁ := cut_ge_two_mul_piece A₁ Q hB₁
  have hcut₂ := cut_ge_two_mul_piece A₂ Q hB₂
  let g : Finset (Fin n) → ℕ := fun A' ↦
    ∑ B' ∈ Q.parts, (A' ∩ B').card * (A'.card - (A' ∩ B').card)
  have hpair : g A₁ + g A₂ ≤ ∑ A' ∈ P.parts, g A' := by
    rw [← Finset.add_sum_erase P.parts g hA₁]
    have hs := Finset.single_le_sum (f := g) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_erase.2 ⟨hA12.symm, hA₂⟩)
    omega
  dsimp only [g] at hpair
  omega

theorem mismatch_one_zero_ge_two_pieces {n : ℕ}
    {P Q : Finpartition (Finset.univ : Finset (Fin n))}
    {A₁ A₂ : Finset (Fin n)} (hA₁ : A₁ ∈ P.parts) (hA₂ : A₂ ∈ P.parts)
    {B₁ B₂ : Finset (Fin n)} (hB₁ : B₁ ∈ Q.parts) (hB₂ : B₂ ∈ Q.parts) (hB12 : B₁ ≠ B₂) :
    (A₁ ∩ B₁).card * (B₁.card - (A₁ ∩ B₁).card) +
      (A₂ ∩ B₂).card * (B₂.card - (A₂ ∩ B₂).card) ≤
        InformationTheory.bacMismatchCount 1 0 (graphUpperEquiv n (clusterGraph Q))
          (graphUpperEquiv n (clusterGraph P)) := by
  rw [InformationTheory.bacMismatchCount_comm 1 0, Finset.inter_comm A₁ B₁, Finset.inter_comm A₂ B₂]
  exact mismatch_zero_one_ge_two_pieces hB₁ hB₂ hB12 hA₁ hA₂

private lemma min_le_of_two_m_and_m_sub_one {m : ℕ} {γ d10 d01 : ℝ}
    (hγ : 1 ≤ γ) (hd10 : ((m - 1 : ℕ) : ℝ) ≤ d10) (hd01 : 2 * (m : ℝ) ≤ d01) :
    min ((m : ℝ) ^ 2) ((1 + γ) * (m : ℝ)) ≤ γ * d10 + d01 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, min_self]
    positivity
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    rw [Nat.cast_sub hm1, Nat.cast_one] at hd10
    have hmul : γ * ((m : ℝ) - 1) ≤ γ * d10 := mul_le_mul_of_nonneg_left hd10 (by linarith)
    rcases le_or_gt γ (m : ℝ) with hle | hgt
    · exact (min_le_right _ _).trans (by nlinarith [hle, hm1])
    · have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hmul' : (m : ℝ) * ((m : ℝ) - 1) ≤ γ * ((m : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right (le_of_lt hgt) (by linarith)
      exact (min_le_left _ _).trans (by nlinarith)

private lemma min_le_of_m_and_m {m : ℕ} {γ d10 d01 : ℝ}
    (hγ : 1 ≤ γ) (hd10 : (m : ℝ) ≤ d10) (hd01 : (m : ℝ) ≤ d01) :
    min ((m : ℝ) ^ 2) ((1 + γ) * (m : ℝ)) ≤ γ * d10 + d01 := by
  refine (min_le_right _ _).trans ?_
  have hmul : γ * (m : ℝ) ≤ γ * d10 := mul_le_mul_of_nonneg_left hd10 (by linarith)
  linarith

private lemma min_le_of_m_add_one_and_m_sub_one {m : ℕ} {γ d10 d01 : ℝ}
    (hγ : 1 ≤ γ) (hd10 : (m : ℝ) + 1 ≤ d10) (hd01 : ((m - 1 : ℕ) : ℝ) ≤ d01) :
    min ((m : ℝ) ^ 2) ((1 + γ) * (m : ℝ)) ≤ γ * d10 + d01 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, min_self]
    positivity
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    rw [Nat.cast_sub hm1, Nat.cast_one] at hd01
    have hmul : γ * ((m : ℝ) + 1) ≤ γ * d10 := mul_le_mul_of_nonneg_left hd10 (by linarith)
    exact (min_le_right _ _).trans (by linarith)

theorem exists_other_part_inter_pos {n : ℕ}
    {Q : Finpartition (Finset.univ : Finset (Fin n))}
    {A : Finset (Fin n)} {B₀ : Finset (Fin n)} (hlt : (A ∩ B₀).card < A.card) :
    ∃ B₁ ∈ Q.parts, B₁ ≠ B₀ ∧ 1 ≤ (A ∩ B₁).card := by
  have hsdiff_ne : (A \ (A ∩ B₀)).Nonempty := by
    rw [← Finset.card_pos]
    have hs := Finset.card_sdiff_add_card_eq_card
      (Finset.inter_subset_left (s₁ := A) (s₂ := B₀))
    omega
  obtain ⟨u, hu⟩ := hsdiff_ne
  rw [Finset.mem_sdiff, Finset.mem_inter] at hu
  refine ⟨Q.part u, Q.part_mem.2 (mem_univ u), ?_, ?_⟩
  · intro heq; exact hu.2 ⟨hu.1, heq ▸ Q.mem_part (mem_univ u)⟩
  · exact Finset.card_pos.2 ⟨u, Finset.mem_inter.2 ⟨hu.1, Q.mem_part (mem_univ u)⟩⟩

/-! ### Theorem 3.8: Minimum discrepancy lower bound -/

private lemma spill_part_discrepancy {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hpq1 : p + q < 1)
    {n m : ℕ} {P Q : Finpartition (Finset.univ : Finset (Fin n))}
    (hP : ∀ A ∈ P.parts, m ≤ A.card) (hQ : ∀ B ∈ Q.parts, m ≤ B.card)
    {A₀ A₁ : Finset (Fin n)} (hA₀ : A₀ ∈ P.parts) (hA₁ : A₁ ∈ P.parts) (hA10 : A₁ ≠ A₀)
    {B₀ B₁ : Finset (Fin n)} (hB₀ : B₀ ∈ Q.parts) (hB₁ : B₁ ∈ Q.parts) (hB10 : B₁ ≠ B₀)
    (hk : m ≤ (A₀ ∩ B₀).card) (hkA₀ : (A₀ ∩ B₀).card < A₀.card)
    (hs1 : 1 ≤ (A₀ ∩ B₁).card) (ht1 : 1 ≤ (A₁ ∩ B₁).card)
    (hB₁_eqm : B₁.card = m) (hd10_m1 : m - 1 ≤ InformationTheory.bacMismatchCount 1 0
      (graphUpperEquiv n (clusterGraph Q)) (graphUpperEquiv n (clusterGraph P))) :
    min ((m : ℝ) ^ 2) ((1 + InformationTheory.bacDiscrepancyWeight p q) * (m : ℝ)) ≤
      InformationTheory.bacDiscrepancy p q (graphUpperEquiv n (clusterGraph Q))
        (graphUpperEquiv n (clusterGraph P)) := by
  set γ := InformationTheory.bacDiscrepancyWeight p q
  have hγ : 1 ≤ γ := InformationTheory.one_le_bacDiscrepancyWeight hp hpq hpq1
  set d10 := InformationTheory.bacMismatchCount 1 0 (graphUpperEquiv n (clusterGraph Q))
    (graphUpperEquiv n (clusterGraph P))
  set d01 := InformationTheory.bacMismatchCount 0 1 (graphUpperEquiv n (clusterGraph Q))
    (graphUpperEquiv n (clusterGraph P))
  rw [InformationTheory.bacDiscrepancy_def]
  change min ((m : ℝ) ^ 2) ((1 + γ) * (m : ℝ)) ≤ γ * (d10 : ℝ) + (d01 : ℝ)
  have hA₀m := hP A₀ hA₀; have hA₁m := hP A₁ hA₁; have hB₀m := hQ B₀ hB₀
  set k := (A₀ ∩ B₀).card; set s := (A₀ ∩ B₁).card; set t := (A₁ ∩ B₁).card
  have hp0 := mismatch_zero_one_ge_piece (P := P) (Q := Q) hA₀ hB₀
  change k * (A₀.card - k) ≤ d01 at hp0
  have hd01_ge_m : m ≤ d01 :=
    (show m ≤ k * (A₀.card - k) by
      calc m = m * 1 := (mul_one m).symm
        _ ≤ k * (A₀.card - k) := Nat.mul_le_mul hk (by omega)).trans hp0
  have htB₁ : s + t ≤ B₁.card := card_inter_pair_le hA₀ hA₁ hA10.symm B₁
  obtain ⟨B₂, hB₂, hB21, hu1⟩ := exists_other_part_inter_pos (Q := Q)
    (show (A₁ ∩ B₁).card < A₁.card by omega)
  by_cases hB20 : B₂ = B₀
  · subst hB20
    have hB₂_ge : k + 1 ≤ B₂.card := by
      have := card_inter_pair_le hA₀ hA₁ hA10.symm B₂; omega
    have hp1_B₂ := mismatch_one_zero_ge_piece (P := P) (Q := Q) hA₀ hB₂
    change k * (B₂.card - k) ≤ d10 at hp1_B₂
    have hd10_m : m ≤ d10 :=
      (show m ≤ k * (B₂.card - k) by
        calc m = m * 1 := (mul_one m).symm
          _ ≤ k * (B₂.card - k) := Nat.mul_le_mul hk (by omega)).trans hp1_B₂
    exact min_le_of_m_and_m hγ (by exact_mod_cast hd10_m) (by exact_mod_cast hd01_ge_m)
  · set u := (A₁ ∩ B₂).card
    have hB₂m := hQ B₂ hB₂
    have huB₂ : u ≤ B₂.card := Finset.card_le_card Finset.inter_subset_right
    by_cases huB₂_eq : u = B₂.card
    · have hA₁_ge : t + u ≤ A₁.card := by
        have := card_inter_pair_le hB₁ hB₂ hB21.symm A₁
        rw [Finset.inter_comm B₁ A₁, Finset.inter_comm B₂ A₁] at this; omega
      rw [huB₂_eq] at hA₁_ge
      have hp0_two := mismatch_zero_one_ge_two_pieces (P := P) (Q := Q)
        hA₀ hA₁ hA10.symm hB₀ hB₂
      change k * (A₀.card - k) + u * (A₁.card - u) ≤ d01 at hp0_two
      have h1 : m ≤ k * (A₀.card - k) := by
        calc m = m * 1 := (mul_one m).symm
          _ ≤ k * (A₀.card - k) := Nat.mul_le_mul hk (by omega)
      have h2' : m ≤ u * (A₁.card - u) := by
        calc m = m * 1 := (mul_one m).symm
          _ ≤ u * (A₁.card - u) := Nat.mul_le_mul (by omega) (by omega)
      exact min_le_of_two_m_and_m_sub_one hγ (by exact_mod_cast hd10_m1)
        (by exact_mod_cast (show 2 * m ≤ d01 by omega))
    · have hp1_two := mismatch_one_zero_ge_two_pieces (P := P) (Q := Q)
        hA₀ hA₁ hB₁ hB₂ hB21.symm
      change s * (B₁.card - s) + u * (B₂.card - u) ≤ d10 at hp1_two
      have hsB₁ : s ≤ B₁.card := Finset.card_le_card Finset.inter_subset_right
      have hB₁_sum : s + t ≤ B₁.card := card_inter_pair_le hA₀ hA₁ hA10.symm B₁
      have h1 : m - 1 ≤ s * (B₁.card - s) := by
        rw [hB₁_eqm]
        exact nat_m_sub_one_le_mul_sub hs1 (by omega)
      have h2' : 1 ≤ u * (B₂.card - u) := Nat.mul_pos hu1 (by omega)
      have hd10_m : m ≤ d10 := by omega
      exact min_le_of_m_and_m hγ (by exact_mod_cast hd10_m) (by exact_mod_cast hd01_ge_m)

private lemma clusterGraph_discrepancy_ge_min {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hpq1 : p + q < 1) {n m : ℕ} (hm : 1 ≤ m)
    {P Q : Finpartition (Finset.univ : Finset (Fin n))}
    (hP : ∀ A ∈ P.parts, m ≤ A.card) (hQ : ∀ B ∈ Q.parts, m ≤ B.card) (hPQ : P ≠ Q) :
    min ((m : ℝ) ^ 2) ((1 + InformationTheory.bacDiscrepancyWeight p q) * (m : ℝ)) ≤
      InformationTheory.bacDiscrepancy p q (graphUpperEquiv n (clusterGraph Q))
        (graphUpperEquiv n (clusterGraph P)) := by
  set γ := InformationTheory.bacDiscrepancyWeight p q
  have hγ : 1 ≤ γ := InformationTheory.one_le_bacDiscrepancyWeight hp hpq hpq1
  set d10 := InformationTheory.bacMismatchCount 1 0 (graphUpperEquiv n (clusterGraph Q))
    (graphUpperEquiv n (clusterGraph P))
  set d01 := InformationTheory.bacMismatchCount 0 1 (graphUpperEquiv n (clusterGraph Q))
    (graphUpperEquiv n (clusterGraph P))
  rw [InformationTheory.bacDiscrepancy_def]
  change min ((m : ℝ) ^ 2) ((1 + γ) * (m : ℝ)) ≤ γ * (d10 : ℝ) + (d01 : ℝ)
  have hd01_nonneg : (0 : ℝ) ≤ (d01 : ℝ) := Nat.cast_nonneg d01
  by_cases hd01_zero : d01 = 0
  · have h2 := two_mul_bacMismatchCount_zero_one_clusterGraph P Q
    change 2 * d01 = _ at h2
    rw [hd01_zero, mul_zero, eq_comm, Finset.sum_eq_zero_iff] at h2
    have hsub : ∀ A ∈ P.parts, ∀ B ∈ Q.parts, (A ∩ B).card ≠ 0 → A ⊆ B := by
      intro A hA B hB hne
      rcases mul_eq_zero.1 (Finset.sum_eq_zero_iff.1 (h2 A hA) B hB) with h0 | _
      · exact (hne h0).elim
      · have hle : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
        exact Finset.inter_eq_left.1 (Finset.eq_of_subset_of_card_le Finset.inter_subset_left
          (by omega))
    obtain ⟨B₀, hB₀, A₁, hA₁, A₂, hA₂, hA12, hsub1, hsub2⟩ :=
      exists_refined_merge hm hP hQ hPQ hsub
    have hdisj : Disjoint A₁ A₂ := P.disjoint hA₁ hA₂ hA12
    have hB₀_ge : A₁.card + A₂.card ≤ B₀.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset hsub1 hsub2)
    have hp1 := mismatch_one_zero_ge_piece (P := P) (Q := Q) hA₁ hB₀
    change (A₁ ∩ B₀).card * (B₀.card - (A₁ ∩ B₀).card) ≤ d10 at hp1
    rw [Finset.inter_eq_left.2 hsub1] at hp1
    have hA1m := hP A₁ hA₁; have hA2m := hP A₂ hA₂
    have hm2R : (m : ℝ) ^ 2 ≤ (d10 : ℝ) := by
      exact_mod_cast (nat_sq_le_mul hA1m (by omega)).trans hp1
    exact (min_le_left _ _).trans (by nlinarith [hγ, hm2R, hd01_nonneg])
  · have h2 := two_mul_bacMismatchCount_zero_one_clusterGraph P Q
    change 2 * d01 = _ at h2
    have hex_pos : ∃ A₀ ∈ P.parts, ∃ B₀ ∈ Q.parts,
        1 ≤ (A₀ ∩ B₀).card ∧ (A₀ ∩ B₀).card < A₀.card := by
      by_contra hno; push Not at hno
      have hzero : ∑ A ∈ P.parts, ∑ B ∈ Q.parts, (A ∩ B).card * (A.card - (A ∩ B).card) = 0 := by
        refine Finset.sum_eq_zero fun A hA ↦ Finset.sum_eq_zero fun B hB ↦ ?_
        by_cases hc : 1 ≤ (A ∩ B).card
        · have hge := hno A hA B hB hc
          have hle : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
          rw [show A.card - (A ∩ B).card = 0 by omega, mul_zero]
        · rw [show (A ∩ B).card = 0 by omega, zero_mul]
      omega
    obtain ⟨A₀, hA₀, B₀, hB₀, hk1, hkA₀⟩ := hex_pos
    set k := (A₀ ∩ B₀).card
    have hA₀m := hP A₀ hA₀; have hB₀m := hQ B₀ hB₀
    have hkB₀ : k ≤ B₀.card := Finset.card_le_card Finset.inter_subset_right
    by_cases hkm : m ≤ k
    · have hp0 := mismatch_zero_one_ge_piece (P := P) (Q := Q) hA₀ hB₀
      change k * (A₀.card - k) ≤ d01 at hp0
      have hd01_ge_m : m ≤ d01 :=
        (show m ≤ k * (A₀.card - k) by
          calc m = m * 1 := (mul_one m).symm
            _ ≤ k * (A₀.card - k) := Nat.mul_le_mul hkm (by omega)).trans hp0
      obtain ⟨B₁, hB₁, hB10, hs1⟩ := exists_other_part_inter_pos (Q := Q) hkA₀
      set s := (A₀ ∩ B₁).card
      have hB₁m := hQ B₁ hB₁
      have hsB₁ : s ≤ B₁.card := Finset.card_le_card Finset.inter_subset_right
      have hksA₀ : k + s ≤ A₀.card := by
        change (A₀ ∩ B₀).card + (A₀ ∩ B₁).card ≤ A₀.card
        rw [Finset.inter_comm A₀ B₀, Finset.inter_comm A₀ B₁]
        exact card_inter_pair_le hB₀ hB₁ hB10.symm A₀
      by_cases hsB₁_eq : s = B₁.card
      · have hm2R : (m : ℝ) ^ 2 ≤ (d01 : ℝ) := by
          exact_mod_cast (nat_sq_le_mul hkm (by omega)).trans hp0
        have hd10_nonneg : (0 : ℝ) ≤ (d10 : ℝ) := Nat.cast_nonneg d10
        exact (min_le_left _ _).trans (by nlinarith [hγ, hm2R, hd10_nonneg])
      · have hp1_B₁ := mismatch_one_zero_ge_piece (P := P) (Q := Q) hA₀ hB₁
        change s * (B₁.card - s) ≤ d10 at hp1_B₁
        have hsub1 : B₁.card - 1 ≤ s * (B₁.card - s) := by
          have := nat_add_sub_one_le_mul hs1 (show 1 ≤ B₁.card - s by omega)
          omega
        by_cases hB₁_gt : m + 1 ≤ B₁.card
        · have hd10_m : m ≤ d10 := (show m ≤ s * (B₁.card - s) by omega).trans hp1_B₁
          exact min_le_of_m_and_m hγ (by exact_mod_cast hd10_m) (by exact_mod_cast hd01_ge_m)
        · have hd10_m1 : m - 1 ≤ d10 := (show m - 1 ≤ s * (B₁.card - s) by omega).trans hp1_B₁
          obtain ⟨A₁, hA₁, hA10, ht1⟩ := exists_other_part_inter_pos (Q := P)
            (show (B₁ ∩ A₀).card < B₁.card by rw [Finset.inter_comm]; omega)
          rw [← InformationTheory.bacDiscrepancy_def]
          exact spill_part_discrepancy hp hpq hpq1 hP hQ hA₀ hA₁ hA10 hB₀ hB₁ hB10
            hkm hkA₀ hs1 (by rwa [Finset.inter_comm]) (by omega) hd10_m1
    · have hkm' : k < m := Nat.not_le.1 hkm
      have hkB₀_lt : k < B₀.card := lt_of_lt_of_le hkm' hB₀m
      have hp0 := mismatch_zero_one_ge_piece (P := P) (Q := Q) hA₀ hB₀
      change k * (A₀.card - k) ≤ d01 at hp0
      have hp1 := mismatch_one_zero_ge_piece (P := P) (Q := Q) hA₀ hB₀
      change k * (B₀.card - k) ≤ d10 at hp1
      by_cases hk_mid : 2 ≤ k ∧ k ≤ m - 2
      · have hprod := nat_m_le_mul_sub_of_mid hk_mid.1 hk_mid.2
        have hd01_m : m ≤ d01 := hprod.trans ((Nat.mul_le_mul_left k (by omega)).trans hp0)
        have hd10_m : m ≤ d10 := hprod.trans ((Nat.mul_le_mul_left k (by omega)).trans hp1)
        exact min_le_of_m_and_m hγ (by exact_mod_cast hd10_m) (by exact_mod_cast hd01_m)
      · change 1 ≤ k at hk1
        have hprod_m1 := nat_m_sub_one_le_mul_sub hk1 (Nat.le_sub_one_of_lt hkm')
        have hd01_m1 : m - 1 ≤ d01 :=
          hprod_m1.trans ((Nat.mul_le_mul_left k (Nat.sub_le_sub_right hA₀m k)).trans hp0)
        have hd10_m1 : m - 1 ≤ d10 :=
          hprod_m1.trans ((Nat.mul_le_mul_left k (Nat.sub_le_sub_right hB₀m k)).trans hp1)
        obtain ⟨A₁, hA₁, hA10, hr1⟩ := exists_other_part_inter_pos (Q := P)
          (show (B₀ ∩ A₀).card < B₀.card by rw [Finset.inter_comm]; exact hkB₀_lt)
        obtain ⟨B₁, hB₁, hB10, hs1⟩ := exists_other_part_inter_pos (Q := Q) hkA₀
        set r := (A₁ ∩ B₀).card; set s := (A₀ ∩ B₁).card
        have hr1' : 1 ≤ r := by rwa [Finset.inter_comm] at hr1
        have hA₁m := hP A₁ hA₁; have hB₁m := hQ B₁ hB₁
        have hrA₁ : r ≤ A₁.card := Finset.card_le_card Finset.inter_subset_left
        have hsB₁ : s ≤ B₁.card := Finset.card_le_card Finset.inter_subset_right
        have hkrB₀ : k + r ≤ B₀.card := card_inter_pair_le hA₀ hA₁ hA10.symm B₀
        have hksA₀ : k + s ≤ A₀.card := by
          have := card_inter_pair_le hB₀ hB₁ hB10.symm A₀
          rwa [Finset.inter_comm B₀ A₀, Finset.inter_comm B₁ A₀] at this
        by_cases hrA₁_eq : r = A₁.card
        · have hd10_m : m ≤ d10 :=
            (show m ≤ k * (B₀.card - k) by
              calc m = 1 * m := (one_mul m).symm
                _ ≤ k * (B₀.card - k) := Nat.mul_le_mul (by omega : 1 ≤ k) (by omega)).trans hp1
          by_cases hsB₁_eq : s = B₁.card
          · have hd01_m : m ≤ d01 :=
              (show m ≤ k * (A₀.card - k) by
                calc m = 1 * m := (one_mul m).symm
                  _ ≤ k * (A₀.card - k) := Nat.mul_le_mul (by omega : 1 ≤ k) (by omega)).trans hp0
            exact min_le_of_m_and_m hγ (by exact_mod_cast hd10_m) (by exact_mod_cast hd01_m)
          · have hp1_two := mismatch_one_zero_ge_two_pieces (P := P) (Q := Q)
              hA₀ hA₀ hB₀ hB₁ hB10.symm
            change k * (B₀.card - k) + s * (B₁.card - s) ≤ d10 at hp1_two
            have h1 : m ≤ k * (B₀.card - k) := by
              calc m = 1 * m := (one_mul m).symm
                _ ≤ k * (B₀.card - k) := Nat.mul_le_mul (by omega : 1 ≤ k) (by omega)
            have h2' : 1 ≤ s * (B₁.card - s) := Nat.mul_pos hs1 (by omega)
            exact min_le_of_m_add_one_and_m_sub_one hγ
              (by exact_mod_cast (show m + 1 ≤ d10 by omega)) (by exact_mod_cast hd01_m1)
        · have hp0_two := mismatch_zero_one_ge_two_pieces (P := P) (Q := Q)
            hA₀ hA₁ hA10.symm hB₀ hB₀
          change k * (A₀.card - k) + r * (A₁.card - r) ≤ d01 at hp0_two
          have h1_a : m - 1 ≤ k * (A₀.card - k) :=
            hprod_m1.trans (Nat.mul_le_mul_left k (by omega))
          have h2r : 1 ≤ r * (A₁.card - r) := Nat.mul_pos hr1' (by omega)
          have hd01_m : m ≤ d01 := by omega
          by_cases hsB₁_eq : s = B₁.card
          · by_cases hB₀_gt : m + 1 ≤ B₀.card
            · have hstep : k * (m - k) + k ≤ k * (B₀.card - k) := by
                calc k * (m - k) + k = k * (m - k + 1) := by ring
                  _ ≤ k * (B₀.card - k) := Nat.mul_le_mul_left k (by omega)
              have hd10_m : m ≤ d10 := (by omega : m ≤ k * (B₀.card - k)).trans hp1
              exact min_le_of_m_and_m hγ (by exact_mod_cast hd10_m) (by exact_mod_cast hd01_m)
            · rw [← InformationTheory.bacDiscrepancy_def]
              exact spill_part_discrepancy hp hpq hpq1 hP hQ hA₀ hA₁ hA10 hB₁ hB₀ hB10.symm
                (by omega) (by omega) hk1 hr1' (by omega) hd10_m1
          · have hp1_two := mismatch_one_zero_ge_two_pieces (P := P) (Q := Q)
              hA₀ hA₀ hB₀ hB₁ hB10.symm
            change k * (B₀.card - k) + s * (B₁.card - s) ≤ d10 at hp1_two
            have h1_b : m - 1 ≤ k * (B₀.card - k) :=
              hprod_m1.trans (Nat.mul_le_mul_left k (by omega))
            have h2s : 1 ≤ s * (B₁.card - s) := Nat.mul_pos hs1 (by omega)
            exact min_le_of_m_and_m hγ (by exact_mod_cast (show m ≤ d10 by omega))
              (by exact_mod_cast hd01_m)

theorem le_bacMinDiscrepancy_communityCode_of_partition {p q : ℝ} {n m : ℕ}
    (hnt : (communityCode n m).Nontrivial) {d : ℝ}
    (hd : ∀ P Q : Finpartition (Finset.univ : Finset (Fin n)),
      (∀ A ∈ P.parts, m ≤ A.card) → (∀ B ∈ Q.parts, m ≤ B.card) → P ≠ Q →
      d ≤ InformationTheory.bacDiscrepancy p q (graphUpperEquiv n (clusterGraph Q))
        (graphUpperEquiv n (clusterGraph P))) :
    d ≤ (communityCode n m).bacMinDiscrepancy p q := by
  refine Set.le_bacMinDiscrepancy_of_forall p q hnt fun x hx y hy hxy ↦ ?_
  rw [mem_communityCode_iff, isClusterGraph_iff] at hx hy
  obtain ⟨P, hP, hPG⟩ := hx; obtain ⟨Q, hQ, hQG⟩ := hy
  have hx' : graphUpperEquiv n (clusterGraph P) = x := by rw [hPG, Equiv.apply_symm_apply]
  have hy' : graphUpperEquiv n (clusterGraph Q) = y := by rw [hQG, Equiv.apply_symm_apply]
  rw [← hx', ← hy']
  exact hd P Q hP hQ fun heq ↦ hxy (by rw [← hx', ← hy', heq])

/-- General lower bound on the minimum BAC discrepancy of `C_{n,m}` for `n ≥ 2 * m`
(`Theorem 3.8`). -/
theorem bacMinDiscrepancy_communityCode_ge {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hpq1 : p + q < 1) {n m : ℕ} (hm : 1 ≤ m) (hn : 2 * m ≤ n) :
    min ((m : ℝ) ^ 2) ((1 + InformationTheory.bacDiscrepancyWeight p q) * (m : ℝ)) ≤
      (communityCode n m).bacMinDiscrepancy p q :=
  le_bacMinDiscrepancy_communityCode_of_partition (communityCode_nontrivial hm hn)
    fun _ _ hP hQ hPQ ↦ clusterGraph_discrepancy_ge_min hp hpq hpq1 hm hP hQ hPQ


end Papers.arxiv_2507_16583
