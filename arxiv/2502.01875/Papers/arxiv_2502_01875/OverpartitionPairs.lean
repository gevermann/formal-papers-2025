module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Mohamed El Bachraoui,
   "On a formula of the $q$-series $_{2k+4}\phi_{2k+3}$ and its applications", arXiv:2502.01875
   (v1), https://arxiv.org/abs/2502.01875. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01875.AnalyticPartitionSeries

import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Overpartitions and Overpartition Pairs (Definitions 1--2)

Formalization of Definitions 1--2 (overpartitions $\overline{p}(n)$, overpartitions into distinct
parts $\overline{p}_d(n)$, overpartition pairs $\overline{pp}(n)$, and overpartition pairs into
distinct parts $\overline{pp}_d(n)$, together with their formal and analytic generating functions)
from George E. Andrews and Mohamed El Bachraoui, *On a formula of the $q$-series
${}_{2k+4}\phi_{2k+3}$ and its applications* (`main.tex`,
arXiv:2502.01875v1, lines 162--188).

## Main declarations

* Definition 1 ($\overline{p}(n), \overline{p}_d(n)$):
  `Papers.arxiv_2502_01875.summable_norm_overpartitionCount`,
  `Papers.arxiv_2502_01875.hasSum_overpartitionCount`,
  `Papers.arxiv_2502_01875.tsum_overpartitionCount`,
  `Papers.arxiv_2502_01875.IsDistinctOverpartition`,
  `Papers.arxiv_2502_01875.distinctOverpartitions`,
  `Papers.arxiv_2502_01875.distinctOverpartitionCount`,
  `Papers.arxiv_2502_01875.distinctOverpartitionSeries`,
  `Papers.arxiv_2502_01875.distinctOverpartitionsEquiv`,
  `Papers.arxiv_2502_01875.distinctOverpartitionCount_eq_distinctBipartitionCount`,
  `Papers.arxiv_2502_01875.distinctOverpartitionSeries_eq_distinctBipartitionSeries`,
  `Papers.arxiv_2502_01875.distinctOverpartitionSeries_eq_tprod`,
  `Papers.arxiv_2502_01875.summable_norm_distinctOverpartitionCount`,
  `Papers.arxiv_2502_01875.hasSum_distinctOverpartitionCount`, and
  `Papers.arxiv_2502_01875.tsum_distinctOverpartitionCount`.
* Definition 2 ($\overline{pp}(n), \overline{pp}_d(n)$):
  `Papers.arxiv_2502_01875.IsOverpartitionPair`,
  `Papers.arxiv_2502_01875.overpartitionPairs`,
  `Papers.arxiv_2502_01875.overpartitionPairCount`,
  `Papers.arxiv_2502_01875.overpartitionPairSeries`,
  `Papers.arxiv_2502_01875.overpartitionPairSeries_eq_tprod_inv`,
  `Papers.arxiv_2502_01875.summable_norm_overpartitionPairCount`,
  `Papers.arxiv_2502_01875.hasSum_overpartitionPairCount`,
  `Papers.arxiv_2502_01875.tsum_overpartitionPairCount`,
  `Papers.arxiv_2502_01875.IsDistinctOverpartitionPair`,
  `Papers.arxiv_2502_01875.distinctOverpartitionPairs`,
  `Papers.arxiv_2502_01875.distinctOverpartitionPairCount`,
  `Papers.arxiv_2502_01875.distinctOverpartitionPairSeries`,
  `Papers.arxiv_2502_01875.distinctOverpartitionPairSeries_eq_tprod`,
  `Papers.arxiv_2502_01875.summable_norm_distinctOverpartitionPairCount`,
  `Papers.arxiv_2502_01875.hasSum_distinctOverpartitionPairCount`, and
  `Papers.arxiv_2502_01875.tsum_distinctOverpartitionPairCount`.

## Source correspondence

* `main.tex`, Section 1:
  - Definition 1 (lines 162--175): `hasSum_overpartitionCount`, `IsDistinctOverpartition`,
    `distinctOverpartitions`, `distinctOverpartitionCount`,
    `distinctOverpartitionSeries_eq_tprod`, `hasSum_distinctOverpartitionCount`.
  - Definition 2 (lines 176--188): `IsOverpartitionPair`, `overpartitionPairs`,
    `overpartitionPairCount`, `overpartitionPairSeries_eq_tprod_inv`,
    `hasSum_overpartitionPairCount`, `IsDistinctOverpartitionPair`, `distinctOverpartitionPairs`,
    `distinctOverpartitionPairCount`, `distinctOverpartitionPairSeries_eq_tprod`,
    `hasSum_distinctOverpartitionPairCount`.

## Formalization Notes

* `main.tex:186`: prints `(-q; q)_\infty^2 / (-q; q)_\infty^2 = (-q; q)_\infty^4`; the
  intermediate quotient has a sign misprint, while the product `(-q; q)_\infty^4` is proved in
  `Papers.arxiv_2502_01875.hasSum_distinctOverpartitionPairCount` (and the printed equality is
  refuted in `Papers.arxiv_2502_01875.def2_line_186_counterexample`).
-/

public section

namespace Papers.arxiv_2502_01875

open TauCeti (qPochhammerInf)
open Nat.Partition (distincts overpartitions overpartitionCount overpartitionsEquiv
  overpartitionSeries distinctBipartitions distinctBipartitionCount distinctBipartitionSeries
  IsOverpartition mem_overpartitions mem_distinctBipartitions)
open scoped PowerSeries PowerSeries.WithPiTopology

/-! ### Definition 1: Overpartitions and Overpartitions into Distinct Parts -/

section DefinitionOne

private lemma hasSum_cauchy_antidiagonal {𝕜 : Type*} [NormedCommRing 𝕜] [CompleteSpace 𝕜]
    {f g : ℕ → 𝕜} {A B : 𝕜} (hf_n : Summable fun n ↦ ‖f n‖) (hf : HasSum f A)
    (hg_n : Summable fun n ↦ ‖g n‖) (hg : HasSum g B) :
    (Summable fun n ↦ ‖∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2‖) ∧
      HasSum (fun n ↦ ∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2) (A * B) :=
  ⟨summable_norm_sum_mul_antidiagonal_of_summable_norm hf_n hg_n,
    hf.tsum_eq ▸ hg.tsum_eq ▸ (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_n hg_n
      ▸ (summable_norm_sum_mul_antidiagonal_of_summable_norm hf_n hg_n).of_norm.hasSum)⟩

private lemma hasSum_antidiagonal_natCast (c a b : ℕ → ℕ) {A B q : ℂ}
    (hc : ∀ n : ℕ, c n = ∑ kl ∈ Finset.antidiagonal n, a kl.1 * b kl.2)
    (ha_n : Summable fun n ↦ ‖(a n : ℂ) * q ^ n‖) (ha : HasSum (fun n ↦ (a n : ℂ) * q ^ n) A)
    (hb_n : Summable fun n ↦ ‖(b n : ℂ) * q ^ n‖) (hb : HasSum (fun n ↦ (b n : ℂ) * q ^ n) B) :
    (Summable fun n ↦ ‖(c n : ℂ) * q ^ n‖) ∧ HasSum (fun n ↦ (c n : ℂ) * q ^ n) (A * B) := by
  obtain ⟨hnorm, hsum⟩ := hasSum_cauchy_antidiagonal ha_n ha hb_n hb
  have heq : ∀ n : ℕ, (∑ kl ∈ Finset.antidiagonal n, ((a kl.1 : ℂ) * q ^ kl.1) *
      ((b kl.2 : ℂ) * q ^ kl.2)) = (c n : ℂ) * q ^ n := fun n ↦ by
    rw [hc n, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun kl hkl ↦ by
      rw [Nat.cast_mul, ← Finset.mem_antidiagonal.mp hkl, pow_add]; ring
  exact ⟨hnorm.congr fun n ↦ by rw [heq n], hsum.congr_fun fun n ↦ (heq n).symm⟩

private lemma hasSum_antidiagonal_sq (c a : ℕ → ℕ) {A q : ℂ}
    (hc : ∀ n : ℕ, c n = ∑ kl ∈ Finset.antidiagonal n, a kl.1 * a kl.2)
    (ha_n : Summable fun n ↦ ‖(a n : ℂ) * q ^ n‖) (ha : HasSum (fun n ↦ (a n : ℂ) * q ^ n) A) :
    (Summable fun n ↦ ‖(c n : ℂ) * q ^ n‖) ∧ HasSum (fun n ↦ (c n : ℂ) * q ^ n) (A ^ 2) :=
  sq A ▸ hasSum_antidiagonal_natCast c a a hc ha_n ha ha_n ha

private lemma overpartitionCount_hasSum_pair {q : ℂ} (hq : ‖q‖ < 1) :
    (Summable fun n : ℕ ↦ ‖(overpartitionCount n : ℂ) * q ^ n‖) ∧
      HasSum (fun n : ℕ ↦ (overpartitionCount n : ℂ) * q ^ n)
        (qPochhammerInf (-q) q * (qPochhammerInf q q)⁻¹) :=
  hasSum_antidiagonal_natCast overpartitionCount (fun k ↦ (distincts k).card)
    (fun k ↦ Fintype.card (Nat.Partition k)) Nat.Partition.overpartitionCount_eq_sum_antidiagonal
    (summable_norm_distincts_card hq) (hasSum_distincts_card hq)
    (summable_norm_partition_card hq) (hasSum_partition_card hq)

/-- Absolute summability of `(overpartitionCount n : ℂ) * q ^ n` for `‖q‖ < 1`. -/
theorem summable_norm_overpartitionCount {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(overpartitionCount n : ℂ) * q ^ n‖ :=
  (overpartitionCount_hasSum_pair hq).1

/-- Analytic generating function (`HasSum` form) for $\overline{p}(n)$ (`main.tex:167`). -/
theorem hasSum_overpartitionCount {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (overpartitionCount n : ℂ) * q ^ n)
      (qPochhammerInf (-q) q / qPochhammerInf q q) := by
  rw [div_eq_mul_inv]; exact (overpartitionCount_hasSum_pair hq).2

/-- Analytic generating function (`tsum` form) for $\overline{p}(n)$ (Definition 1). -/
theorem tsum_overpartitionCount {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (overpartitionCount n : ℂ) * q ^ n) =
      qPochhammerInf (-q) q / qPochhammerInf q q := (hasSum_overpartitionCount hq).tsum_eq

/-- Predicate characterizing overpartitions into distinct parts (`main.tex:170--171`). -/
@[expose] def IsDistinctOverpartition {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ) : Prop :=
  Nat.Partition.IsOverpartition p S ∧ (p.parts - S.val).Nodup

/-- Defining characterization of `IsDistinctOverpartition`. -/
theorem IsDistinctOverpartition_def {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ) :
    IsDistinctOverpartition p S ↔
      Nat.Partition.IsOverpartition p S ∧ (p.parts - S.val).Nodup := Iff.rfl

/-- Simp characterization of `IsDistinctOverpartition`. -/
@[simp, grind =] theorem isDistinctOverpartition_iff {n : ℕ} {p : Nat.Partition n}
    {S : Finset ℕ} : IsDistinctOverpartition p S ↔
      Nat.Partition.IsOverpartition p S ∧ (p.parts - S.val).Nodup := Iff.rfl

/-- Decidability of `IsDistinctOverpartition`. -/
instance instDecidableIsDistinctOverpartition {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ) :
    Decidable (IsDistinctOverpartition p S) :=
  inferInstanceAs (Decidable (Nat.Partition.IsOverpartition p S ∧ (p.parts - S.val).Nodup))

/-- The finite set of overpartitions of `n` into distinct parts. -/
@[expose] def distinctOverpartitions (n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (overpartitions n).filter fun x ↦ (x.1.parts - x.2.val).Nodup

/-- Defining formula for `distinctOverpartitions`. -/
theorem distinctOverpartitions_def (n : ℕ) : distinctOverpartitions n =
    (overpartitions n).filter fun x ↦ (x.1.parts - x.2.val).Nodup := rfl

/-- Membership characterization for `distinctOverpartitions`. -/
@[simp, grind =] theorem mem_distinctOverpartitions {n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ distinctOverpartitions n ↔ IsDistinctOverpartition x.1 x.2 := by
  simp [distinctOverpartitions_def, IsDistinctOverpartition_def]

/-- Counting function $\overline{p}_d(n)$ of overpartitions of `n` into distinct parts. -/
@[expose] def distinctOverpartitionCount (n : ℕ) : ℕ := (distinctOverpartitions n).card

/-- Defining formula for `distinctOverpartitionCount`. -/
theorem distinctOverpartitionCount_def (n : ℕ) :
    distinctOverpartitionCount n = (distinctOverpartitions n).card := rfl

/-- Ordinary generating series $\sum_{n \ge 0} \overline{p}_d(n) X^n$. -/
@[expose] noncomputable def distinctOverpartitionSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (distinctOverpartitionCount n : R)

/-- Defining formula for `distinctOverpartitionSeries`. -/
theorem distinctOverpartitionSeries_def (R : Type*) [Semiring R] :
    distinctOverpartitionSeries R = PowerSeries.mk fun n ↦ (distinctOverpartitionCount n : R) :=
  rfl

/-- Coefficient extraction for `distinctOverpartitionSeries`. -/
@[simp, grind =] theorem coeff_distinctOverpartitionSeries (R : Type*) [Semiring R] (n : ℕ) :
    (distinctOverpartitionSeries R).coeff n = (distinctOverpartitionCount n : R) :=
  PowerSeries.coeff_mk _ _

/-- Bijection between overpartitions of `n` into distinct parts and `distinctBipartitions n`. -/
def distinctOverpartitionsEquiv (n : ℕ) :
    {x // x ∈ distinctOverpartitions n} ≃ {y // y ∈ distinctBipartitions n} where
  toFun x := let z := overpartitionsEquiv n ⟨x.1, (Finset.mem_filter.mp x.2).1⟩
    ⟨⟨z.1, z.2.1.1, z.2.2⟩, mem_distinctBipartitions.mpr ⟨z.2.1.2, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [Nat.Partition.overpartitionsEquiv_apply_snd_snd_parts]
                             exact (mem_distinctOverpartitions.mp x.2).2⟩⟩⟩
  invFun y := have hy := mem_distinctBipartitions.mp y.2
    let x₀ := (overpartitionsEquiv n).symm ⟨y.1.1, ⟨y.1.2.1, hy.1⟩, y.1.2.2⟩
    ⟨x₀.1, mem_distinctOverpartitions.mpr ⟨mem_overpartitions.mp x₀.2, by
      dsimp only [x₀]; rw [Nat.Partition.overpartitionsEquiv_symm_apply_fst_parts,
        Nat.Partition.overpartitionsEquiv_symm_apply_snd]
      change (y.1.2.1.parts + y.1.2.2.parts - y.1.2.1.parts.toFinset.1).Nodup
      rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (Finset.mem_filter.mp hy.1).2,
        add_tsub_cancel_left]; exact (Finset.mem_filter.mp hy.2).2⟩⟩
  left_inv x := Subtype.ext <| by
    obtain ⟨x, hx⟩ := x; have hx' := (Finset.mem_filter.mp hx).1
    let z := overpartitionsEquiv n ⟨x, hx'⟩
    have hz : (⟨z.1, ⟨z.2.1.1, z.2.1.2⟩, z.2.2⟩ : Σ k : Fin (n + 1),
        {p // p ∈ distincts k.1} × Nat.Partition (n - k.1)) = z := by rcases z; rfl
    exact (congrArg (fun w ↦ ((overpartitionsEquiv n).symm w).1) hz).trans
      (congrArg Subtype.val ((overpartitionsEquiv n).symm_apply_apply ⟨x, hx'⟩))
  right_inv y := by
    obtain ⟨⟨k, d₁, d₂⟩, hy⟩ := y; exact Subtype.ext <| congrArg (fun z : Σ k : Fin (n + 1),
      {p // p ∈ distincts k.1} × Nat.Partition (n - k.1) ↦ (⟨z.1, z.2.1.1, z.2.2⟩ :
        (k : Fin (n + 1)) × Nat.Partition k.1 × Nat.Partition (n - k.1)))
      ((overpartitionsEquiv n).apply_symm_apply ⟨k, ⟨d₁, (mem_distinctBipartitions.mp hy).1⟩, d₂⟩)

/-- Equality $\overline{p}_d(n) = \overline{q}(n)$ with bipartitions into distinct parts. -/
theorem distinctOverpartitionCount_eq_distinctBipartitionCount (n : ℕ) :
    distinctOverpartitionCount n = distinctBipartitionCount n := by
  rw [distinctOverpartitionCount_def, Nat.Partition.distinctBipartitionCount_def,
    ← Fintype.card_coe, Fintype.card_congr (distinctOverpartitionsEquiv n), Fintype.card_coe]

/-- Exact evaluation $\overline{p}_d(0) = 1$. -/
@[simp] theorem distinctOverpartitionCount_zero : distinctOverpartitionCount 0 = 1 := by
  rw [distinctOverpartitionCount_eq_distinctBipartitionCount]; decide

/-- Exact evaluation $\overline{p}_d(1) = 2$. -/
@[simp] theorem distinctOverpartitionCount_one : distinctOverpartitionCount 1 = 2 := by
  rw [distinctOverpartitionCount_eq_distinctBipartitionCount]; decide

/-- Equality `distinctOverpartitionSeries R = distinctBipartitionSeries R`. -/
theorem distinctOverpartitionSeries_eq_distinctBipartitionSeries (R : Type*) [Semiring R] :
    distinctOverpartitionSeries R = distinctBipartitionSeries R := by
  ext n; rw [coeff_distinctOverpartitionSeries, Nat.Partition.coeff_distinctBipartitionSeries,
    distinctOverpartitionCount_eq_distinctBipartitionCount]

/-- Formal infinite product identity for $\overline{p}_d(n)$ (Definition 1, `main.tex:173`). -/
theorem distinctOverpartitionSeries_eq_tprod (R : Type*) [CommSemiring R] [TopologicalSpace R]
    [T2Space R] :
    distinctOverpartitionSeries R = (∏' n : ℕ, (1 + PowerSeries.X ^ (n + 1))) ^ 2 := by
  rw [distinctOverpartitionSeries_eq_distinctBipartitionSeries,
    Nat.Partition.distinctBipartitionSeries_eq_tprod]

/-- Absolute summability of `(distinctOverpartitionCount n : ℂ) * q ^ n` for `‖q‖ < 1`. -/
theorem summable_norm_distinctOverpartitionCount {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(distinctOverpartitionCount n : ℂ) * q ^ n‖ :=
  (hasSum_antidiagonal_sq distinctOverpartitionCount (fun k ↦ (distincts k).card) (fun n ↦
    (distinctOverpartitionCount_eq_distinctBipartitionCount n).trans
      (Nat.Partition.distinctBipartitionCount_eq_sum_antidiagonal n))
    (summable_norm_distincts_card hq) (hasSum_distincts_card hq)).1

/-- Analytic generating function (`HasSum` form) for $\overline{p}_d(n)$ (`main.tex:173`). -/
theorem hasSum_distinctOverpartitionCount {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (distinctOverpartitionCount n : ℂ) * q ^ n)
      (qPochhammerInf (-q) q ^ 2) :=
  (hasSum_antidiagonal_sq distinctOverpartitionCount (fun k ↦ (distincts k).card) (fun n ↦
    (distinctOverpartitionCount_eq_distinctBipartitionCount n).trans
      (Nat.Partition.distinctBipartitionCount_eq_sum_antidiagonal n))
    (summable_norm_distincts_card hq) (hasSum_distincts_card hq)).2

/-- Analytic generating function (`tsum` form) for $\overline{p}_d(n)$ (Definition 1). -/
theorem tsum_distinctOverpartitionCount {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (distinctOverpartitionCount n : ℂ) * q ^ n) = qPochhammerInf (-q) q ^ 2 :=
  (hasSum_distinctOverpartitionCount hq).tsum_eq

end DefinitionOne

/-! ### Definition 2: Overpartition Pairs and Overpartition Pairs into Distinct Parts -/

section DefinitionTwo

/-- Predicate characterizing overpartition pairs $\pi = (\lambda_1, \lambda_2)$ of `n`. -/
@[expose] def IsOverpartitionPair {n : ℕ} (x : (k : Fin (n + 1)) ×
    (Nat.Partition k.1 × Finset ℕ) × (Nat.Partition (n - k.1) × Finset ℕ)) : Prop :=
  Nat.Partition.IsOverpartition x.2.1.1 x.2.1.2 ∧ Nat.Partition.IsOverpartition x.2.2.1 x.2.2.2

/-- Defining characterization of `IsOverpartitionPair`. -/
theorem IsOverpartitionPair_def {n : ℕ} (x : (k : Fin (n + 1)) ×
    (Nat.Partition k.1 × Finset ℕ) × (Nat.Partition (n - k.1) × Finset ℕ)) :
    IsOverpartitionPair x ↔ Nat.Partition.IsOverpartition x.2.1.1 x.2.1.2 ∧
      Nat.Partition.IsOverpartition x.2.2.1 x.2.2.2 := Iff.rfl

/-- Simp characterization of `IsOverpartitionPair`. -/
@[simp, grind =] theorem isOverpartitionPair_iff {n : ℕ} {x : (k : Fin (n + 1)) ×
    (Nat.Partition k.1 × Finset ℕ) × (Nat.Partition (n - k.1) × Finset ℕ)} :
    IsOverpartitionPair x ↔ Nat.Partition.IsOverpartition x.2.1.1 x.2.1.2 ∧
      Nat.Partition.IsOverpartition x.2.2.1 x.2.2.2 := Iff.rfl

/-- Decidability of `IsOverpartitionPair`. -/
instance instDecidableIsOverpartitionPair {n : ℕ} (x : (k : Fin (n + 1)) ×
    (Nat.Partition k.1 × Finset ℕ) × (Nat.Partition (n - k.1) × Finset ℕ)) :
    Decidable (IsOverpartitionPair x) :=
  inferInstanceAs (Decidable
    (IsOverpartition x.2.1.1 x.2.1.2 ∧ IsOverpartition x.2.2.1 x.2.2.2))

/-- The finite set of all overpartition pairs of `n`. -/
@[expose] def overpartitionPairs (n : ℕ) : Finset ((k : Fin (n + 1)) ×
    (Nat.Partition k.1 × Finset ℕ) × (Nat.Partition (n - k.1) × Finset ℕ)) :=
  (Finset.univ : Finset (Fin (n + 1))).sigma fun k ↦
    overpartitions k.1 ×ˢ overpartitions (n - k.1)

/-- Defining formula for `overpartitionPairs`. -/
theorem overpartitionPairs_def (n : ℕ) : overpartitionPairs n = (Finset.univ :
    Finset (Fin (n + 1))).sigma fun k ↦ overpartitions k.1 ×ˢ overpartitions (n - k.1) := rfl

/-- Membership characterization for `overpartitionPairs`. -/
@[simp, grind =] theorem mem_overpartitionPairs {n : ℕ} {x : (k : Fin (n + 1)) ×
    (Nat.Partition k.1 × Finset ℕ) × (Nat.Partition (n - k.1) × Finset ℕ)} :
    x ∈ overpartitionPairs n ↔ IsOverpartitionPair x := by simp [overpartitionPairs_def]

/-- Counting function $\overline{pp}(n)$ of overpartition pairs of `n`. -/
@[expose] def overpartitionPairCount (n : ℕ) : ℕ := (overpartitionPairs n).card

/-- Defining formula for `overpartitionPairCount`. -/
theorem overpartitionPairCount_def (n : ℕ) :
    overpartitionPairCount n = (overpartitionPairs n).card := rfl

/-- Cauchy convolution formula for $\overline{pp}(n)$ in antidiagonal form. -/
theorem overpartitionPairCount_eq_sum_antidiagonal (n : ℕ) :
    overpartitionPairCount n =
      ∑ x ∈ Finset.antidiagonal n, overpartitionCount x.1 * overpartitionCount x.2 := by
  rw [overpartitionPairCount_def, overpartitionPairs_def, Finset.card_sigma]
  simp only [Finset.card_product, ← Nat.Partition.overpartitionCount_def,
    Fin.sum_univ_eq_sum_range (fun k ↦ overpartitionCount k * overpartitionCount (n - k)) (n + 1),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
      overpartitionCount a * overpartitionCount b)]

/-- Exact evaluation $\overline{pp}(0) = 1$. -/
@[simp] theorem overpartitionPairCount_zero : overpartitionPairCount 0 = 1 := by
  rw [overpartitionPairCount_eq_sum_antidiagonal]; simp

/-- Exact evaluation $\overline{pp}(1) = 4$. -/
@[simp] theorem overpartitionPairCount_one : overpartitionPairCount 1 = 4 := by
  rw [overpartitionPairCount_eq_sum_antidiagonal, Finset.Nat.sum_antidiagonal_succ]; simp

/-- Ordinary generating series $\sum_{n \ge 0} \overline{pp}(n) X^n$. -/
@[expose] noncomputable def overpartitionPairSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (overpartitionPairCount n : R)

/-- Defining formula for `overpartitionPairSeries`. -/
theorem overpartitionPairSeries_def (R : Type*) [Semiring R] :
    overpartitionPairSeries R = PowerSeries.mk fun n ↦ (overpartitionPairCount n : R) := rfl

/-- Coefficient extraction for `overpartitionPairSeries`. -/
@[simp, grind =] theorem coeff_overpartitionPairSeries (R : Type*) [Semiring R] (n : ℕ) :
    (overpartitionPairSeries R).coeff n = (overpartitionPairCount n : R) :=
  PowerSeries.coeff_mk _ _

/-- Cauchy convolution identity `overpartitionPairSeries R = overpartitionSeries R ^ 2`. -/
theorem overpartitionPairSeries_eq_overpartitionSeries_sq (R : Type*) [CommSemiring R] :
    overpartitionPairSeries R = overpartitionSeries R ^ 2 := by
  ext n; simp [sq, PowerSeries.coeff_mul, overpartitionPairCount_eq_sum_antidiagonal]

/-- Formal infinite product identity for $\overline{pp}(n)$ (Definition 2, `main.tex:181`). -/
theorem overpartitionPairSeries_eq_tprod_inv (K : Type*) [Field K] [TopologicalSpace K]
    [T2Space K] : overpartitionPairSeries K = (∏' n : ℕ, (1 + PowerSeries.X ^ (n + 1))) ^ 2 *
      ((∏' n : ℕ, (1 - PowerSeries.X ^ (n + 1))) ^ 2)⁻¹ := by
  rw [overpartitionPairSeries_eq_overpartitionSeries_sq,
    Nat.Partition.overpartitionSeries_eq_tprod_inv, mul_pow, PowerSeries.inv_pow]

/-- Absolute summability of `(overpartitionPairCount n : ℂ) * q ^ n` for `‖q‖ < 1`. -/
theorem summable_norm_overpartitionPairCount {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(overpartitionPairCount n : ℂ) * q ^ n‖ :=
  (hasSum_antidiagonal_sq overpartitionPairCount overpartitionCount
    overpartitionPairCount_eq_sum_antidiagonal (summable_norm_overpartitionCount hq)
    (hasSum_overpartitionCount hq)).1

/-- Analytic generating function (`HasSum` form) for $\overline{pp}(n)$ (`main.tex:181`). -/
theorem hasSum_overpartitionPairCount {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (overpartitionPairCount n : ℂ) * q ^ n)
      (qPochhammerInf (-q) q ^ 2 / qPochhammerInf q q ^ 2) := by
  simpa only [div_pow] using (hasSum_antidiagonal_sq overpartitionPairCount overpartitionCount
    overpartitionPairCount_eq_sum_antidiagonal (summable_norm_overpartitionCount hq)
    (hasSum_overpartitionCount hq)).2

/-- Analytic generating function (`tsum` form) for $\overline{pp}(n)$ (Definition 2). -/
theorem tsum_overpartitionPairCount {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (overpartitionPairCount n : ℂ) * q ^ n) =
      qPochhammerInf (-q) q ^ 2 / qPochhammerInf q q ^ 2 :=
  (hasSum_overpartitionPairCount hq).tsum_eq

/-- Predicate characterizing overpartition pairs of `n` into distinct parts
(`main.tex:183--184`). -/
@[expose] def IsDistinctOverpartitionPair {n : ℕ} (x : (k : Fin (n + 1)) ×
    (Nat.Partition k.1 × Finset ℕ) × (Nat.Partition (n - k.1) × Finset ℕ)) : Prop :=
  IsDistinctOverpartition x.2.1.1 x.2.1.2 ∧ IsDistinctOverpartition x.2.2.1 x.2.2.2

/-- Defining characterization of `IsDistinctOverpartitionPair`. -/
theorem IsDistinctOverpartitionPair_def {n : ℕ} (x : (k : Fin (n + 1)) ×
    (Nat.Partition k.1 × Finset ℕ) × (Nat.Partition (n - k.1) × Finset ℕ)) :
    IsDistinctOverpartitionPair x ↔
      IsDistinctOverpartition x.2.1.1 x.2.1.2 ∧ IsDistinctOverpartition x.2.2.1 x.2.2.2 := Iff.rfl

/-- Simp characterization of `IsDistinctOverpartitionPair`. -/
@[simp, grind =] theorem isDistinctOverpartitionPair_iff {n : ℕ} {x : (k : Fin (n + 1)) ×
    (Nat.Partition k.1 × Finset ℕ) × (Nat.Partition (n - k.1) × Finset ℕ)} :
    IsDistinctOverpartitionPair x ↔
      IsDistinctOverpartition x.2.1.1 x.2.1.2 ∧ IsDistinctOverpartition x.2.2.1 x.2.2.2 := Iff.rfl

/-- Decidability of `IsDistinctOverpartitionPair`. -/
instance instDecidableIsDistinctOverpartitionPair {n : ℕ} (x : (k : Fin (n + 1)) ×
    (Nat.Partition k.1 × Finset ℕ) × (Nat.Partition (n - k.1) × Finset ℕ)) :
    Decidable (IsDistinctOverpartitionPair x) :=
  inferInstanceAs (Decidable
    (IsDistinctOverpartition x.2.1.1 x.2.1.2 ∧ IsDistinctOverpartition x.2.2.1 x.2.2.2))

/-- The finite set of overpartition pairs of `n` into distinct parts. -/
@[expose] def distinctOverpartitionPairs (n : ℕ) : Finset ((k : Fin (n + 1)) ×
    (Nat.Partition k.1 × Finset ℕ) × (Nat.Partition (n - k.1) × Finset ℕ)) :=
  (Finset.univ : Finset (Fin (n + 1))).sigma fun k ↦
    distinctOverpartitions k.1 ×ˢ distinctOverpartitions (n - k.1)

/-- Defining formula for `distinctOverpartitionPairs`. -/
theorem distinctOverpartitionPairs_def (n : ℕ) : distinctOverpartitionPairs n =
    (Finset.univ : Finset (Fin (n + 1))).sigma fun k ↦
      distinctOverpartitions k.1 ×ˢ distinctOverpartitions (n - k.1) := rfl

/-- Membership characterization for `distinctOverpartitionPairs`. -/
@[simp, grind =] theorem mem_distinctOverpartitionPairs {n : ℕ} {x : (k : Fin (n + 1)) ×
    (Nat.Partition k.1 × Finset ℕ) × (Nat.Partition (n - k.1) × Finset ℕ)} :
    x ∈ distinctOverpartitionPairs n ↔ IsDistinctOverpartitionPair x := by
  simp [distinctOverpartitionPairs_def]

/-- Counting function $\overline{pp}_d(n)$ of overpartition pairs of `n` into distinct parts. -/
@[expose] def distinctOverpartitionPairCount (n : ℕ) : ℕ := (distinctOverpartitionPairs n).card

/-- Defining formula for `distinctOverpartitionPairCount`. -/
theorem distinctOverpartitionPairCount_def (n : ℕ) :
    distinctOverpartitionPairCount n = (distinctOverpartitionPairs n).card := rfl

/-- Cauchy convolution formula for $\overline{pp}_d(n)$ in antidiagonal form. -/
theorem distinctOverpartitionPairCount_eq_sum_antidiagonal (n : ℕ) :
    distinctOverpartitionPairCount n = ∑ x ∈ Finset.antidiagonal n,
      distinctOverpartitionCount x.1 * distinctOverpartitionCount x.2 := by
  rw [distinctOverpartitionPairCount_def, distinctOverpartitionPairs_def, Finset.card_sigma]
  simp only [Finset.card_product, ← distinctOverpartitionCount_def, Fin.sum_univ_eq_sum_range
    (fun k ↦ distinctOverpartitionCount k * distinctOverpartitionCount (n - k)) (n + 1),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
      distinctOverpartitionCount a * distinctOverpartitionCount b)]

/-- Exact evaluation $\overline{pp}_d(0) = 1$. -/
@[simp] theorem distinctOverpartitionPairCount_zero : distinctOverpartitionPairCount 0 = 1 := by
  rw [distinctOverpartitionPairCount_eq_sum_antidiagonal]; simp

/-- Exact evaluation $\overline{pp}_d(1) = 4$. -/
@[simp] theorem distinctOverpartitionPairCount_one : distinctOverpartitionPairCount 1 = 4 := by
  rw [distinctOverpartitionPairCount_eq_sum_antidiagonal, Finset.Nat.sum_antidiagonal_succ]; simp

/-- Ordinary generating series $\sum_{n \ge 0} \overline{pp}_d(n) X^n$. -/
@[expose] noncomputable def distinctOverpartitionPairSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (distinctOverpartitionPairCount n : R)

/-- Defining formula for `distinctOverpartitionPairSeries`. -/
theorem distinctOverpartitionPairSeries_def (R : Type*) [Semiring R] :
    distinctOverpartitionPairSeries R =
      PowerSeries.mk fun n ↦ (distinctOverpartitionPairCount n : R) := rfl

/-- Coefficient extraction for `distinctOverpartitionPairSeries`. -/
@[simp, grind =] theorem coeff_distinctOverpartitionPairSeries (R : Type*) [Semiring R] (n : ℕ) :
    (distinctOverpartitionPairSeries R).coeff n = (distinctOverpartitionPairCount n : R) :=
  PowerSeries.coeff_mk _ _

/-- Cauchy convolution identity
`distinctOverpartitionPairSeries R = distinctOverpartitionSeries R ^ 2`. -/
theorem distinctOverpartitionPairSeries_eq_distinctOverpartitionSeries_sq (R : Type*)
    [CommSemiring R] :
    distinctOverpartitionPairSeries R = distinctOverpartitionSeries R ^ 2 := by
  ext n; simp [sq, PowerSeries.coeff_mul, distinctOverpartitionPairCount_eq_sum_antidiagonal]

/-- Formal infinite product identity for $\overline{pp}_d(n)$ (Definition 2, `main.tex:186`). -/
theorem distinctOverpartitionPairSeries_eq_tprod (R : Type*) [CommSemiring R] [TopologicalSpace R]
    [T2Space R] :
    distinctOverpartitionPairSeries R = (∏' n : ℕ, (1 + PowerSeries.X ^ (n + 1))) ^ 4 := by
  rw [distinctOverpartitionPairSeries_eq_distinctOverpartitionSeries_sq,
    distinctOverpartitionSeries_eq_tprod, ← pow_mul]

/-- Absolute summability of `(distinctOverpartitionPairCount n : ℂ) * q ^ n` for `‖q‖ < 1`. -/
theorem summable_norm_distinctOverpartitionPairCount {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(distinctOverpartitionPairCount n : ℂ) * q ^ n‖ :=
  (hasSum_antidiagonal_sq distinctOverpartitionPairCount distinctOverpartitionCount
    distinctOverpartitionPairCount_eq_sum_antidiagonal
    (summable_norm_distinctOverpartitionCount hq) (hasSum_distinctOverpartitionCount hq)).1

/-- Analytic generating function (`HasSum` form) for $\overline{pp}_d(n)$ (`main.tex:186`,
with the intermediate-quotient sign misprint repaired). -/
theorem hasSum_distinctOverpartitionPairCount {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (distinctOverpartitionPairCount n : ℂ) * q ^ n)
      (qPochhammerInf (-q) q ^ 4) := by
  simpa only [← pow_mul] using (hasSum_antidiagonal_sq distinctOverpartitionPairCount
    distinctOverpartitionCount distinctOverpartitionPairCount_eq_sum_antidiagonal
    (summable_norm_distinctOverpartitionCount hq) (hasSum_distinctOverpartitionCount hq)).2

/-- Analytic generating function (`tsum` form) for $\overline{pp}_d(n)$ (Definition 2). -/
theorem tsum_distinctOverpartitionPairCount {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (distinctOverpartitionPairCount n : ℂ) * q ^ n) = qPochhammerInf (-q) q ^ 4 :=
  (hasSum_distinctOverpartitionPairCount hq).tsum_eq

end DefinitionTwo

end Papers.arxiv_2502_01875
