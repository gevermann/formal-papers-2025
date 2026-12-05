module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deeparnab Chakrabarty, Xi Chen,
   Simeon Ristic, C. Seshadhri, and Erik Waingarten, "Monotonicity Testing of High-Dimensional
   Distributions with Subcube Conditioning", arXiv:2502.16355 (v1),
   https://arxiv.org/abs/2502.16355v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16355.QueryTree
public import Papers.arxiv_2502_16355.HardDistributions

import PaperLib.Probability.Concentration.BoundedDifferences
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Basic.Real.Basic

/-!
# Coordinate Count Mixtures and High-Probability Count Event (`lemma:hehe`)

This module formalizes the first part of Section 3.4 (`\label{sec:indist}`, Lemma
`\label{lemma:hehe}`) of Deeparnab Chakrabarty, Xi Chen, Simeon Ristic, C. Seshadhri, and Erik
Waingarten, *Monotonicity Testing of High-Dimensional Distributions with Subcube Conditioning*
(`arXiv:2502.16355v1`), proved under standard Lean axioms.

## Main declarations

- `sampleTrueCounts`, `sampleTrueCountsFin`, `countMixPMF`, `yesCountMixPMF`, `noCountMixPMF`,
  `toProbDist_countMixPMF_eq_prod_choose_mul`,
  `tvDistPMF_sampleMix_eq_tvDistPMF_countMixPMF`,
  `tvDistPMF_sampleMix_yes_no_eq_tvDistPMF_countMixPMF`, `toProbDist_countMixPMF_prodPMF`,
  `toProbDist_yesCountMixPMF`, `toProbDist_noCountMixPMF`: coordinate true-count sufficient
  statistic, induced count mixtures $\mathcal{R}_y, \mathcal{R}_n$, exact total-variation fiber
  factorization, and coordinate product formulas.
- `exp_le_one_div_one_sub_real`: exponential upper bound `exp x ≤ 1 / (1 - x)` for `x < 1`.
- `literalGoodCountVecFinset`, `literalGoodCountVecFinset_eq_empty_of_le`,
  `prob_not_mem_literalGoodCountVecFinset_eq_one`, `literalGoodCountVecFinset_erratum_witness`:
  literal sum-to-$q$ count set from `\label{lemma:hehe}` and its emptiness/failure-probability-$1$
  counterexamples.
- `goodCountVecFinset`, `goodCountFinFinset`, `prob_not_mem_goodCountVecFinset_le`,
  `prob_compl_goodCountFinFinset_countMixPMF_le`,
  `prob_compl_goodCountFinFinset_yesCountMixPMF_le_inv_cube`,
  `prob_compl_goodCountFinFinset_noCountMixPMF_le_inv_cube`: repaired high-probability count event
  $G$ and concentration bound (Lemma `\label{lemma:hehe}`).

## Source correspondence

- `lower-bound.tex`.

## Formalization notes

- `lower-bound.tex` (lines 221--232, Lemma `\label{lemma:hehe}`): defines
  $G \subset \mathbb{Z}_{\ge 0}^n$ as "vectors $r$ that sum to $q$" satisfying
  $q/2 - q\alpha/2 - \sqrt{q}\log n \le r_i \le q/2 + q\alpha/2 + \sqrt{q}\log n$ for all
  $i \in [n]$. Because each coordinate $r_i \in \{0, \dots, q\}$ has mean $\approx q/2$, requiring
  $\sum_{i=1}^n r_i = q$ forces $G = \emptyset$ and $\Pr[\mathbf{r} \notin G] = 1$ whenever
  $n \ge 5$ and $q$ is sufficiently large (`literalGoodCountVecFinset_eq_empty_of_le`,
  `prob_not_mem_literalGoodCountVecFinset_eq_one`, `literalGoodCountVecFinset_erratum_witness`).
  Replacing the sum constraint with $r_i \le q$ restores Lemma `\label{lemma:hehe}`
  (`prob_not_mem_goodCountVecFinset_le`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Finset

namespace Papers.arxiv_2502_16355

/-! ### 1. Coordinate Count Mixtures and Exact Total-Variation Fiber Factorization -/

/-- Number of `true` entries in column `i : Fin n` across `q` hypercube samples. -/
def sampleTrueCounts {q n : ℕ} (S : Fin q → Fin n → Bool) (i : Fin n) : ℕ :=
  #(Finset.univ.filter fun k : Fin q ↦ S k i = true)

lemma sampleTrueCounts_def {q n : ℕ} (S : Fin q → Fin n → Bool) (i : Fin n) :
    sampleTrueCounts S i = #(Finset.univ.filter fun k : Fin q ↦ S k i = true) := by rfl

/-- Each coordinate true-count `sampleTrueCounts S i` is at most the sample size `q`. -/
lemma sampleTrueCounts_le {q n : ℕ} (S : Fin q → Fin n → Bool) (i : Fin n) :
    sampleTrueCounts S i ≤ q :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin q)

/-- Bounded `Fin (q + 1)` version of `sampleTrueCounts`. -/
def sampleTrueCountsFin {q n : ℕ} (S : Fin q → Fin n → Bool) (i : Fin n) : Fin (q + 1) :=
  ⟨sampleTrueCounts S i, Nat.lt_succ_of_le (sampleTrueCounts_le S i)⟩

lemma sampleTrueCountsFin_def {q n : ℕ} (S : Fin q → Fin n → Bool) (i : Fin n) :
    sampleTrueCountsFin S i =
      ⟨sampleTrueCounts S i, Nat.lt_succ_of_le (sampleTrueCounts_le S i)⟩ := by rfl

@[simp, grind =] lemma coe_sampleTrueCountsFin {q n : ℕ} (S : Fin q → Fin n → Bool) (i : Fin n) :
    (sampleTrueCountsFin S i : ℕ) = sampleTrueCounts S i := by rfl

/-- Pushforward mixture distribution of column true-count vectors under `sampleMix P q D`. -/
noncomputable def countMixPMF {ι : Type*} {n : ℕ} (P : ι → Fin n → PMF Bool) (q : ℕ)
    (D : PMF ι) : PMF (Fin n → Fin (q + 1)) :=
  (sampleMix P q D).map sampleTrueCountsFin

lemma countMixPMF_def {ι : Type*} {n : ℕ} (P : ι → Fin n → PMF Bool) (q : ℕ) (D : PMF ι) :
    countMixPMF P q D = (sampleMix P q D).map sampleTrueCountsFin := by rfl

/-- Yes-ensemble count mixture $\mathcal{R}_y$ over `Fin n → Fin (q + 1)`. -/
noncomputable def yesCountMixPMF {n ℓ : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hsℓ : s * (ℓ : ℝ) ^ 3 ≤ 1) (q : ℕ) : PMF (Fin n → Fin (q + 1)) :=
  countMixPMF (scaledBiasCoordPMF hs0 hs1 hsℓ) q (yesIdxPriorPMF n ℓ)

lemma yesCountMixPMF_def {n ℓ : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hsℓ : s * (ℓ : ℝ) ^ 3 ≤ 1) (q : ℕ) :
    yesCountMixPMF (n := n) hs0 hs1 hsℓ q =
      countMixPMF (scaledBiasCoordPMF hs0 hs1 hsℓ) q (yesIdxPriorPMF n ℓ) := by rfl

/-- No-ensemble count mixture $\mathcal{R}_n$ over `Fin n → Fin (q + 1)`. -/
noncomputable def noCountMixPMF {n ℓ : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hsℓ : s * (ℓ : ℝ) ^ 3 ≤ 1) (q : ℕ) : PMF (Fin n → Fin (q + 1)) :=
  countMixPMF (scaledBiasCoordPMF hs0 hs1 hsℓ) q (noIdxPriorPMF n ℓ)

lemma noCountMixPMF_def {n ℓ : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hsℓ : s * (ℓ : ℝ) ^ 3 ≤ 1) (q : ℕ) :
    noCountMixPMF (n := n) hs0 hs1 hsℓ q =
      countMixPMF (scaledBiasCoordPMF hs0 hs1 hsℓ) q (noIdxPriorPMF n ℓ) := by rfl

/-- Coordinate binomial likelihood `((P θ i) true)^m * ((P θ i) false)^(q - m)`. -/
noncomputable def coordBinomLik {ι : Type*} {n : ℕ} (P : ι → Fin n → PMF Bool) (q : ℕ)
    (θ : ι) (i : Fin n) (m : ℕ) : ℝ :=
  ((P θ i).toProbDist true) ^ m * ((P θ i).toProbDist false) ^ (q - m)

lemma coordBinomLik_def {ι : Type*} {n : ℕ} (P : ι → Fin n → PMF Bool) (q : ℕ)
    (θ : ι) (i : Fin n) (m : ℕ) :
    coordBinomLik P q θ i m =
      ((P θ i).toProbDist true) ^ m * ((P θ i).toProbDist false) ^ (q - m) := by rfl

private lemma toProbDist_prodPMF_sample {ι : Type*} {n q : ℕ} (P : ι → Fin n → PMF Bool)
    (θ : ι) (S : Fin q → Fin n → Bool) :
    (prodPMF (fun _ : Fin q ↦ prodPMF (P θ))).toProbDist S =
      ∏ i : Fin n, coordBinomLik P q θ i (sampleTrueCounts S i) := by
  rw [toProbDist_prodPMF, prodTypeDist_apply]
  have hrow : (∏ k : Fin q, (prodPMF (P θ)).toProbDist (S k)) =
      ∏ k : Fin q, ∏ i : Fin n, (P θ i).toProbDist (S k i) :=
    Finset.prod_congr rfl fun k _ ↦ by rw [toProbDist_prodPMF, prodTypeDist_apply]
  rw [hrow, Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin q ↦ S k i = true)]
  have ht : (∏ k ∈ Finset.univ.filter (fun k : Fin q ↦ S k i = true),
      (P θ i).toProbDist (S k i)) = ((P θ i).toProbDist true) ^ sampleTrueCounts S i := by
    calc
      (∏ k ∈ Finset.univ.filter (fun k : Fin q ↦ S k i = true), (P θ i).toProbDist (S k i))
          = ∏ _k ∈ Finset.univ.filter (fun k : Fin q ↦ S k i = true),
              (P θ i).toProbDist true :=
            Finset.prod_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
      _ = ((P θ i).toProbDist true) ^ sampleTrueCounts S i := by
          rw [Finset.prod_const, sampleTrueCounts_def]
  have hf_card : #(Finset.univ.filter (fun k : Fin q ↦ ¬ S k i = true)) =
      q - sampleTrueCounts S i := by
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin q))) (p := fun k : Fin q ↦ S k i = true)
    rw [Finset.card_univ, Fintype.card_fin, ← sampleTrueCounts_def] at hadd; omega
  have hf : (∏ k ∈ Finset.univ.filter (fun k : Fin q ↦ ¬ S k i = true),
      (P θ i).toProbDist (S k i)) =
      ((P θ i).toProbDist false) ^ (q - sampleTrueCounts S i) := by
    calc
      (∏ k ∈ Finset.univ.filter (fun k : Fin q ↦ ¬ S k i = true), (P θ i).toProbDist (S k i))
          = ∏ _k ∈ Finset.univ.filter (fun k : Fin q ↦ ¬ S k i = true),
              (P θ i).toProbDist false :=
            Finset.prod_congr rfl fun k hk ↦ by
              rw [Bool.eq_false_iff.mpr (Finset.mem_filter.mp hk).2]
      _ = ((P θ i).toProbDist false) ^ (q - sampleTrueCounts S i) := by
          rw [Finset.prod_const, hf_card]
  rw [ht, hf]; rfl

private lemma toProbDist_sampleMix_eq_fiberWeight {ι : Type*} [Fintype ι] {n q : ℕ}
    (P : ι → Fin n → PMF Bool) (D : PMF ι) (S : Fin q → Fin n → Bool) :
    (sampleMix P q D).toProbDist S =
      ∑ θ : ι, D.toProbDist θ * ∏ i : Fin n, coordBinomLik P q θ i (sampleTrueCounts S i) := by
  rw [sampleMix_def, toProbDist_bind_fintype]
  exact Finset.sum_congr rfl fun θ _ ↦ by rw [toProbDist_prodPMF_sample]

private lemma card_sampleTrueCountsFin_fiber {q n : ℕ} (c : Fin n → Fin (q + 1)) :
    #(Finset.univ.filter fun S : Fin q → Fin n → Bool ↦ sampleTrueCountsFin S = c) =
      ∏ i : Fin n, Nat.choose q (c i) := by
  let colSet : Fin n → Finset (Fin q → Bool) := fun i ↦
    Finset.univ.filter fun v : Fin q → Bool ↦ #(BooleanFunction.boolSupport v) = (c i : ℕ)
  let e : (Fin q → Fin n → Bool) ≃ (Fin n → Fin q → Bool) :=
    ⟨fun S i k ↦ S k i, fun T k i ↦ T i k, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hmap : (Finset.univ.filter fun S : Fin q → Fin n → Bool ↦ sampleTrueCountsFin S = c).map
      e.toEmbedding = Fintype.piFinset colSet := by
    ext T; simp only [colSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.coe_toEmbedding, Fintype.mem_piFinset]
    refine ⟨?_, fun hT ↦ ⟨e.symm T, ?_, e.apply_symm_apply T⟩⟩
    · rintro ⟨S, hSc, rfl⟩ i
      have hi : sampleTrueCounts S i = (c i : ℕ) :=
        congr_arg (fun f : Fin n → Fin (q + 1) ↦ (f i : ℕ)) hSc
      rw [← hi, sampleTrueCounts_def, BooleanFunction.boolSupport_def]; rfl
    · ext i
      simpa [e, sampleTrueCounts_def, BooleanFunction.boolSupport_def] using hT i
  have hcol : ∀ i : Fin n, #(colSet i) = Nat.choose q (c i) := fun i ↦ by
    let phi : (Fin q → Bool) ≃ Finset (Fin q) :=
      (BooleanFunction.boolSupportOrderIso (Fin q)).toEquiv
    have himg : (colSet i).map phi.toEmbedding = Finset.powersetCard (c i) Finset.univ := by
      ext s; simp only [colSet, phi, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv, Finset.mem_powersetCard, Finset.subset_univ]
      refine ⟨?_, fun hs ↦ ⟨phi.symm s, ?_, phi.apply_symm_apply s⟩⟩
      · rintro ⟨v, hv, rfl⟩; rw [BooleanFunction.boolSupportOrderIso_apply]; exact hv
      · rw [← BooleanFunction.boolSupportOrderIso_apply]; exact (congrArg Finset.card
          ((BooleanFunction.boolSupportOrderIso (Fin q)).apply_symm_apply s)).trans hs
    rw [← Finset.card_map phi.toEmbedding, himg, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  rw [← Finset.card_map e.toEmbedding, hmap, Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun i _ ↦ hcol i

/-- Exact multinomial-mixture point mass of `countMixPMF P q D` at any count profile `c`. -/
theorem toProbDist_countMixPMF_eq_prod_choose_mul {ι : Type*} [Fintype ι] {n q : ℕ}
    (P : ι → Fin n → PMF Bool) (D : PMF ι) (c : Fin n → Fin (q + 1)) :
    (countMixPMF P q D).toProbDist c =
      (∏ i : Fin n, (Nat.choose q (c i) : ℝ)) *
        ∑ θ : ι, D.toProbDist θ * ∏ i : Fin n, coordBinomLik P q θ i (c i) := by
  rw [countMixPMF_def, toProbDist_map_eq_sum_filter]
  have hterm : ∀ S ∈ Finset.univ.filter (fun S : Fin q → Fin n → Bool ↦ sampleTrueCountsFin S = c),
      (sampleMix P q D).toProbDist S =
        ∑ θ : ι, D.toProbDist θ * ∏ i : Fin n, coordBinomLik P q θ i (c i) := fun S hS ↦ by
    have hSc := (Finset.mem_filter.mp hS).2
    rw [toProbDist_sampleMix_eq_fiberWeight]
    refine Finset.sum_congr rfl fun θ _ ↦ congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
    rw [show sampleTrueCounts S i = (c i : ℕ) from
      congr_arg (fun f : Fin n → Fin (q + 1) ↦ (f i : ℕ)) hSc]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    card_sampleTrueCountsFin_fiber c, Nat.cast_prod]

/-- **Sufficient-statistic total-variation equality**: the total variation distance between two
product-distribution sample mixtures equals the total variation distance between their column
true-count mixtures. -/
theorem tvDistPMF_sampleMix_eq_tvDistPMF_countMixPMF {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {n q : ℕ} (P_yes : ι₁ → Fin n → PMF Bool) (D_yes : PMF ι₁)
    (P_no : ι₂ → Fin n → PMF Bool) (D_no : PMF ι₂) :
    tvDistPMF (sampleMix P_yes q D_yes) (sampleMix P_no q D_no) =
      tvDistPMF (countMixPMF P_yes q D_yes) (countMixPMF P_no q D_no) := by
  cases nonempty_fintype ι₁; cases nonempty_fintype ι₂
  rw [tvDistPMF_def, tvDistPMF_def]; congr 1
  have hfiber : ∀ c : Fin n → Fin (q + 1),
      |(countMixPMF P_yes q D_yes).toProbDist c - (countMixPMF P_no q D_no).toProbDist c| =
        ∑ S ∈ Finset.univ.filter (fun S : Fin q → Fin n → Bool ↦ sampleTrueCountsFin S = c),
          |(sampleMix P_yes q D_yes).toProbDist S - (sampleMix P_no q D_no).toProbDist S| := by
    intro c
    rw [toProbDist_countMixPMF_eq_prod_choose_mul, toProbDist_countMixPMF_eq_prod_choose_mul,
      ← mul_sub, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _),
      ← Nat.cast_prod, ← card_sampleTrueCountsFin_fiber c, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hSc := (Finset.mem_filter.mp hS).2
    have hi : ∀ i : Fin n, sampleTrueCounts S i = (c i : ℕ) := fun i ↦
      congr_arg (fun f : Fin n → Fin (q + 1) ↦ (f i : ℕ)) hSc
    rw [toProbDist_sampleMix_eq_fiberWeight, toProbDist_sampleMix_eq_fiberWeight]
    simp_rw [hi]
  symm; calc
    ∑ c : Fin n → Fin (q + 1),
        |(countMixPMF P_yes q D_yes).toProbDist c - (countMixPMF P_no q D_no).toProbDist c|
        = ∑ c : Fin n → Fin (q + 1),
            ∑ S ∈ Finset.univ.filter (fun S : Fin q → Fin n → Bool ↦ sampleTrueCountsFin S = c),
              |(sampleMix P_yes q D_yes).toProbDist S - (sampleMix P_no q D_no).toProbDist S| :=
          Finset.sum_congr rfl fun c _ ↦ hfiber c
    _ = ∑ S : Fin q → Fin n → Bool,
          |(sampleMix P_yes q D_yes).toProbDist S - (sampleMix P_no q D_no).toProbDist S| :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

theorem tvDistPMF_sampleMix_yes_no_eq_tvDistPMF_countMixPMF {n ℓ q : ℕ} {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hsℓ : s * (ℓ : ℝ) ^ 3 ≤ 1) :
    tvDistPMF (sampleMix (scaledBiasCoordPMF hs0 hs1 hsℓ) q (yesIdxPriorPMF n ℓ))
        (sampleMix (scaledBiasCoordPMF hs0 hs1 hsℓ) q (noIdxPriorPMF n ℓ)) =
      tvDistPMF (yesCountMixPMF (n := n) hs0 hs1 hsℓ q)
        (noCountMixPMF (n := n) hs0 hs1 hsℓ q) :=
  tvDistPMF_sampleMix_eq_tvDistPMF_countMixPMF _ _ _ _

/-- Coordinate product factorization of `countMixPMF` under an i.i.d. prior
`prodPMF (fun _ ↦ Q)`. -/
theorem toProbDist_countMixPMF_prodPMF {α : Type*} [Fintype α] {n q : ℕ}
    (R : α → PMF Bool) (Q : PMF α) (c : Fin n → Fin (q + 1)) :
    (countMixPMF (fun (θ : Fin n → α) i ↦ R (θ i)) q (prodPMF (fun _ : Fin n ↦ Q))).toProbDist c =
      ∏ i : Fin n, (Nat.choose q (c i) : ℝ) *
        ∑ a : α, Q.toProbDist a *
          ((R a).toProbDist true) ^ (c i : ℕ) * ((R a).toProbDist false) ^ (q - (c i : ℕ)) := by
  rw [toProbDist_countMixPMF_eq_prod_choose_mul]
  have hsum : (∑ θ : Fin n → α, (prodPMF (fun _ : Fin n ↦ Q)).toProbDist θ *
      ∏ i : Fin n, coordBinomLik (fun (θ : Fin n → α) i ↦ R (θ i)) q θ i (c i)) =
      ∏ i : Fin n, ∑ a : α, Q.toProbDist a *
        ((R a).toProbDist true) ^ (c i : ℕ) * ((R a).toProbDist false) ^ (q - (c i : ℕ)) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [toProbDist_prodPMF, prodTypeDist_apply, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by dsimp only [coordBinomLik]; ring
  rw [hsum, ← Finset.prod_mul_distrib]

/-- Exact coordinate product formula for `yesCountMixPMF`. -/
theorem toProbDist_yesCountMixPMF {n ℓ q : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hsℓ : s * (ℓ : ℝ) ^ 3 ≤ 1) (c : Fin n → Fin (q + 1)) :
    (yesCountMixPMF hs0 hs1 hsℓ q).toProbDist c =
      ∏ i : Fin n, (Nat.choose q (c i) : ℝ) *
        ∑ a : Fin (ℓ + 2), (biasYesIdxPMF ℓ).toProbDist a *
          ((1 + scaledBiasMean ℓ s a) / 2) ^ (c i : ℕ) *
            ((1 - scaledBiasMean ℓ s a) / 2) ^ (q - (c i : ℕ)) := by
  have hP : scaledBiasCoordPMF (n := n) hs0 hs1 hsℓ =
      fun θ i ↦ rademacherBitPMF (scaledBiasMean ℓ s (θ i))
        (scaledBiasMean_mem_Icc hs0 hs1 hsℓ (θ i)) :=
    funext fun θ ↦ scaledBiasCoordPMF_def hs0 hs1 hsℓ θ
  rw [yesCountMixPMF_def, yesIdxPriorPMF_def, hP,
    toProbDist_countMixPMF_prodPMF (R := fun a ↦ rademacherBitPMF (scaledBiasMean ℓ s a)
      (scaledBiasMean_mem_Icc hs0 hs1 hsℓ a)) (Q := biasYesIdxPMF ℓ)]
  refine Finset.prod_congr rfl fun i _ ↦ congrArg _ (Finset.sum_congr rfl fun a _ ↦ ?_)
  rw [toProbDist_rademacherBitPMF_true, toProbDist_rademacherBitPMF_false]

/-- Exact coordinate product formula for `noCountMixPMF`. -/
theorem toProbDist_noCountMixPMF {n ℓ q : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hsℓ : s * (ℓ : ℝ) ^ 3 ≤ 1) (c : Fin n → Fin (q + 1)) :
    (noCountMixPMF hs0 hs1 hsℓ q).toProbDist c =
      ∏ i : Fin n, (Nat.choose q (c i) : ℝ) *
        ∑ a : Fin (ℓ + 2), (biasNoIdxPMF ℓ).toProbDist a *
          ((1 + scaledBiasMean ℓ s a) / 2) ^ (c i : ℕ) *
            ((1 - scaledBiasMean ℓ s a) / 2) ^ (q - (c i : ℕ)) := by
  have hP : scaledBiasCoordPMF (n := n) hs0 hs1 hsℓ =
      fun θ i ↦ rademacherBitPMF (scaledBiasMean ℓ s (θ i))
        (scaledBiasMean_mem_Icc hs0 hs1 hsℓ (θ i)) :=
    funext fun θ ↦ scaledBiasCoordPMF_def hs0 hs1 hsℓ θ
  rw [noCountMixPMF_def, noIdxPriorPMF_def, hP,
    toProbDist_countMixPMF_prodPMF (R := fun a ↦ rademacherBitPMF (scaledBiasMean ℓ s a)
      (scaledBiasMean_mem_Icc hs0 hs1 hsℓ a)) (Q := biasNoIdxPMF ℓ)]
  refine Finset.prod_congr rfl fun i _ ↦ congrArg _ (Finset.sum_congr rfl fun a _ ↦ ?_)
  rw [toProbDist_rademacherBitPMF_true, toProbDist_rademacherBitPMF_false]

/-! ### 2. Good Count-Vector Event `G`, Literal Sum-to-`q` Discrepancy, and Lemma `lemma:hehe` -/

/-- The literal count-vector set $G \subset \mathbb{Z}_{\ge 0}^n$ printed in Lemma
`\label{lemma:hehe}` (`lower-bound.tex:222-227`), which imposes the spurious constraint
$\sum_{i=1}^n r_i = q$. -/
noncomputable def literalGoodCountVecFinset (n q : ℕ) (α : ℝ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (q + 1)).filter fun r ↦
    (∑ i : Fin n, r i) = q ∧
      ∀ i : Fin n,
        (q : ℝ) / 2 - (q : ℝ) * α / 2 - Real.sqrt q * Real.log n ≤ (r i : ℝ) ∧
          (r i : ℝ) ≤ (q : ℝ) / 2 + (q : ℝ) * α / 2 + Real.sqrt q * Real.log n

lemma literalGoodCountVecFinset_def (n q : ℕ) (α : ℝ) :
    literalGoodCountVecFinset n q α =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.range (q + 1)).filter fun r ↦
        (∑ i : Fin n, r i) = q ∧
          ∀ i : Fin n,
            (q : ℝ) / 2 - (q : ℝ) * α / 2 - Real.sqrt q * Real.log n ≤ (r i : ℝ) ∧
              (r i : ℝ) ≤ (q : ℝ) / 2 + (q : ℝ) * α / 2 + Real.sqrt q * Real.log n := by rfl

@[simp, grind =] lemma mem_literalGoodCountVecFinset_iff {n q : ℕ} {α : ℝ} {r : Fin n → ℕ} :
    r ∈ literalGoodCountVecFinset n q α ↔
      (∀ i : Fin n, r i ≤ q) ∧ (∑ i : Fin n, r i) = q ∧
        ∀ i : Fin n,
          (q : ℝ) / 2 - (q : ℝ) * α / 2 - Real.sqrt q * Real.log n ≤ (r i : ℝ) ∧
            (r i : ℝ) ≤ (q : ℝ) / 2 + (q : ℝ) * α / 2 + Real.sqrt q * Real.log n := by
  simp only [literalGoodCountVecFinset_def, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_range, Nat.lt_succ_iff]

/-- Elementary exponential upper bound `exp x ≤ 1 / (1 - x)` for `x < 1`. -/
lemma exp_le_one_div_one_sub_real {x : ℝ} (hx : x < 1) :
    Real.exp x ≤ 1 / (1 - x) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx
  rw [le_div_iff₀ h1x]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  linarith

/-- Whenever `5 ≤ n`, `1 ≤ q`, `α ≤ 1 / 10`, and `√q * log n ≤ q / 10`, the literal sum-to-`q`
set `literalGoodCountVecFinset n q α` is empty because every coordinate is at least
`(7 / 20) * q`. -/
theorem literalGoodCountVecFinset_eq_empty_of_le {n q : ℕ} {α : ℝ} (hn : 5 ≤ n) (hq : 1 ≤ q)
    (hα : α ≤ 1 / 10) (hlog : Real.sqrt q * Real.log n ≤ (q : ℝ) / 10) :
    literalGoodCountVecFinset n q α = ∅ := by
  ext r; simp only [Finset.notMem_empty, iff_false]; intro hr
  rcases mem_literalGoodCountVecFinset_iff.mp hr with ⟨_, hsum, hcoord⟩
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hn_ge : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsum_real : (∑ i : Fin n, (r i : ℝ)) = (q : ℝ) := by exact_mod_cast hsum
  have hqα : (q : ℝ) * α ≤ (q : ℝ) / 10 := by nlinarith
  have hlb : ∑ _ : Fin n, ((7 / 20 : ℝ) * (q : ℝ)) ≤ ∑ i : Fin n, (r i : ℝ) :=
    Finset.sum_le_sum fun i _ ↦ by linarith [(hcoord i).1]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_real] at hlb
  nlinarith

/-- Whenever `5 ≤ n`, `1 ≤ q`, `α ≤ 1 / 10`, and `√q * log n ≤ q / 10`, the failure
probability outside the literal sum-to-`q` set `literalGoodCountVecFinset n q α` is `1` for any
`sampleMix P q D`. -/
theorem prob_not_mem_literalGoodCountVecFinset_eq_one {ι : Type*} [Finite ι] {n q : ℕ}
    {α : ℝ} (hn : 5 ≤ n) (hq : 1 ≤ q) (hα : α ≤ 1 / 10)
    (hlog : Real.sqrt q * Real.log n ≤ (q : ℝ) / 10) (D : PMF ι)
    (P : ι → Fin n → PMF Bool) :
    (∑ S ∈ Finset.univ.filter (fun S : Fin q → Fin n → Bool ↦
        sampleTrueCounts S ∉ literalGoodCountVecFinset n q α),
      (sampleMix P q D).toProbDist S) = 1 := by
  cases nonempty_fintype ι
  have hemp := literalGoodCountVecFinset_eq_empty_of_le hn hq hα hlog
  have huniv : (Finset.univ.filter fun S : Fin q → Fin n → Bool ↦
      sampleTrueCounts S ∉ literalGoodCountVecFinset n q α) = Finset.univ := by
    rw [hemp]; ext S; simp
  rw [huniv]
  exact (sampleMix P q D).isProbDist_toProbDist.sum_eq_one

/-- **Discrepancy witness for Lemma `\label{lemma:hehe}` (`lower-bound.tex:222-223`)**: for `n = 5`,
`q = 400`, `ε = 1 / 8000`, and `α = ε * ℓ^3 / √n`, the literal sum-to-`q` count set is empty and
has failure probability `1`. -/
theorem literalGoodCountVecFinset_erratum_witness :
    let n : ℕ := 5
    let q : ℕ := 400
    let ε : ℝ := 1 / 8000
    let ℓ : ℕ := momentDegreeParam n
    let s : ℝ := ε / Real.sqrt n
    let α : ℝ := s * (ℓ : ℝ) ^ 3
    ∃ (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hsℓ : s * (ℓ : ℝ) ^ 3 ≤ 1),
      literalGoodCountVecFinset n q α = ∅ ∧
        (∑ S ∈ Finset.univ.filter (fun S : Fin q → Fin n → Bool ↦
            sampleTrueCounts S ∉ literalGoodCountVecFinset n q α),
          (sampleMix (scaledBiasCoordPMF hs0 hs1 hsℓ) q
            (yesIdxPriorPMF n ℓ)).toProbDist S) = 1 := by
  dsimp only
  have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hlog5_lt : Real.log 5 < 2 := by
    have h25 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have h5_lt : (5 : ℝ) < Real.exp 2 := by
      have hsq : (5 / 2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h25 2
      rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; linarith
    exact (Real.log_lt_log (by norm_num) h5_lt).trans_eq (Real.log_exp 2)
  have hlog5_gt : (5 / 4 : ℝ) < Real.log 5 := by
    have hq1 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 :=
      (exp_le_one_div_one_sub_real (by norm_num)).trans_eq (by norm_num)
    have h54 : Real.exp (5 / 4 : ℝ) < 5 := by
      have hp : (Real.exp (1 / 4 : ℝ)) ^ 5 ≤ (4 / 3 : ℝ) ^ 5 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hq1 5
      rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
    exact (Real.log_exp (5 / 4 : ℝ)).symm.trans_lt (Real.log_lt_log (Real.exp_pos _) h54)
  have hloglog5 : (1 / 5 : ℝ) ≤ Real.log (Real.log 5) :=
    (by norm_num : (1 / 5 : ℝ) ≤ 1 - (5 / 4 : ℝ)⁻¹).trans
      ((Real.one_sub_inv_le_log_of_pos (by norm_num)).trans
        (Real.log_le_log (by norm_num) hlog5_gt.le))
  have hℓ_le : (momentDegreeParam 5 : ℝ) ≤ 10 := by
    rw [momentDegreeParam_def]; push_cast
    refine (Nat.floor_le (div_nonneg (by linarith) (by linarith))).trans ?_
    rw [div_le_iff₀ (by linarith)]; linarith
  have hsqrt5 : (2 : ℝ) ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num)
  have hα_le : (1 / 8000 / Real.sqrt 5) * (momentDegreeParam 5 : ℝ) ^ 3 ≤ 1 / 10 := by
    have hcube : (momentDegreeParam 5 : ℝ) ^ 3 ≤ 10 ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hℓ_le 3
    have hdiv : (1 / 8000 : ℝ) / Real.sqrt 5 ≤ 1 / 16000 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    nlinarith [pow_nonneg (Nat.cast_nonneg (momentDegreeParam 5) : (0 : ℝ) ≤ _) 3]
  have hs0 : 0 ≤ (1 / 8000 : ℝ) / Real.sqrt 5 := by positivity
  have hs1 : (1 / 8000 : ℝ) / Real.sqrt 5 ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hsℓ : (1 / 8000 : ℝ) / Real.sqrt 5 * (momentDegreeParam 5 : ℝ) ^ 3 ≤ 1 :=
    hα_le.trans (by norm_num)
  have hsqrt400 : Real.sqrt (400 : ℕ) = 20 := by
    rw [show (400 : ℕ) = 20 ^ 2 by norm_num, Nat.cast_pow, Real.sqrt_sq (by norm_num)]
    norm_num
  have hemp : literalGoodCountVecFinset 5 400
      ((1 / 8000 / Real.sqrt (5 : ℕ)) * (momentDegreeParam 5 : ℝ) ^ 3) = ∅ :=
    literalGoodCountVecFinset_eq_empty_of_le (n := 5) (q := 400) le_rfl (by norm_num)
      (by simpa using hα_le) (by rw [hsqrt400]; push_cast; linarith)
  refine ⟨hs0, hs1, hsℓ, by simpa using hemp, ?_⟩
  have huniv : (Finset.univ.filter fun S : Fin 400 → Fin 5 → Bool ↦
      sampleTrueCounts S ∉ literalGoodCountVecFinset 5 400
        ((1 / 8000 / Real.sqrt (5 : ℕ)) * (momentDegreeParam 5 : ℝ) ^ 3)) = Finset.univ := by
    rw [hemp]; ext S; simp
  rw [huniv]
  exact (sampleMix (scaledBiasCoordPMF hs0 hs1 hsℓ) 400
    (yesIdxPriorPMF 5 (momentDegreeParam 5))).isProbDist_toProbDist.sum_eq_one

/-- Repaired high-probability count-vector finset $G \subset \mathbb{Z}_{\ge 0}^n$ for Lemma
`\label{lemma:hehe}`, requiring $0 \le r_i \le q$ and
$|r_i - q/2| \le q\alpha/2 + \sqrt{q}\log n$ for all $i \in \mathrm{Fin}\,n$. -/
noncomputable def goodCountVecFinset (n q : ℕ) (α : ℝ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (q + 1)).filter fun r ↦
    ∀ i : Fin n, |(r i : ℝ) - (q : ℝ) / 2| ≤ (q : ℝ) * α / 2 + Real.sqrt q * Real.log n

lemma goodCountVecFinset_def (n q : ℕ) (α : ℝ) :
    goodCountVecFinset n q α =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.range (q + 1)).filter fun r ↦
        ∀ i : Fin n, |(r i : ℝ) - (q : ℝ) / 2| ≤ (q : ℝ) * α / 2 + Real.sqrt q * Real.log n := by
  rfl

@[simp, grind =] lemma mem_goodCountVecFinset_iff {n q : ℕ} {α : ℝ} {r : Fin n → ℕ} :
    r ∈ goodCountVecFinset n q α ↔
      ∀ i : Fin n, r i ≤ q ∧
        |(r i : ℝ) - (q : ℝ) / 2| ≤ (q : ℝ) * α / 2 + Real.sqrt q * Real.log n := by
  simp only [goodCountVecFinset_def, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_range, Nat.lt_succ_iff, forall_and]

/-- Bounded `Fin (q + 1)` representation of `goodCountVecFinset n q α`. -/
noncomputable def goodCountFinFinset (n q : ℕ) (α : ℝ) : Finset (Fin n → Fin (q + 1)) :=
  Finset.univ.filter fun c ↦ (fun i ↦ (c i : ℕ)) ∈ goodCountVecFinset n q α

lemma goodCountFinFinset_def (n q : ℕ) (α : ℝ) :
    goodCountFinFinset n q α =
      Finset.univ.filter fun c ↦ (fun i ↦ (c i : ℕ)) ∈ goodCountVecFinset n q α := by rfl

@[simp, grind =] lemma mem_goodCountFinFinset_iff {n q : ℕ} {α : ℝ} {c : Fin n → Fin (q + 1)} :
    c ∈ goodCountFinFinset n q α ↔
      ∀ i : Fin n, |(c i : ℝ) - (q : ℝ) / 2| ≤ (q : ℝ) * α / 2 + Real.sqrt q * Real.log n := by
  simp only [goodCountFinFinset_def, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_goodCountVecFinset_iff]
  exact ⟨fun h i ↦ (h i).2, fun h i ↦ ⟨Nat.le_of_lt_succ (c i).2, h i⟩⟩

private lemma pi_bernoulliMeasure_real_singleton {q : ℕ} (Q : PMF Bool) (ω : Fin q → Bool) :
    (Measure.pi fun _ : Fin q ↦ ProbabilityTheory.bernoulliMeasure true false
        ⟨Q.toProbDist true, Q.isProbDist_toProbDist.mem_Icc true⟩).real {ω} =
      (prodPMF (fun _ : Fin q ↦ Q)).toProbDist ω := by
  let p : unitInterval := ⟨Q.toProbDist true, Q.isProbDist_toProbDist.mem_Icc true⟩
  have hsum1 : Q.toProbDist true + Q.toProbDist false = 1 := by
    simpa [Fintype.sum_bool] using Q.isProbDist_toProbDist.sum_eq_one
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod, toProbDist_prodPMF,
    prodTypeDist_apply]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← measureReal_def]
  cases ω k
  · have h := bernoulliMeasure_real_apply_of_notMem_of_mem (x := true) (y := false) p
      (measurableSet_singleton false) (by simp) rfl
    change (ProbabilityTheory.bernoulliMeasure true false p).real {false} = Q.toProbDist false
    rw [h]; change 1 - Q.toProbDist true = Q.toProbDist false; linarith
  · exact bernoulliMeasure_real_apply_of_mem_of_notMem (x := true) (y := false) p
      (measurableSet_singleton true) rfl (by simp)

private lemma single_coord_count_hoeffding {n q : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (Q : PMF Bool) (hQ : Q.toProbDist true ∈ Set.Icc ((1 - α) / 2) ((1 + α) / 2)) :
    (∑ ω ∈ Finset.univ.filter (fun ω : Fin q → Bool ↦
        (q : ℝ) * α / 2 + Real.sqrt q * Real.log n <
          |(#(Finset.univ.filter fun k : Fin q ↦ ω k = true) : ℝ) - (q : ℝ) / 2|),
      (prodPMF (fun _ : Fin q ↦ Q)).toProbDist ω) ≤
      2 * Real.exp (-2 * (Real.log n) ^ 2) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have hemp : Finset.univ.filter (fun ω : Fin 0 → Bool ↦
        ((0 : ℕ) : ℝ) * α / 2 + Real.sqrt (0 : ℕ) * Real.log n <
          |(#(Finset.univ.filter fun k : Fin 0 ↦ ω k = true) : ℝ) - ((0 : ℕ) : ℝ) / 2|) = ∅ := by
      ext ω; simp
    rw [hemp, Finset.sum_empty]; positivity
  · have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    let p_ui : unitInterval := ⟨Q.toProbDist true, Q.isProbDist_toProbDist.mem_Icc true⟩
    let μ : Measure (Fin q → Bool) :=
      Measure.pi fun _ : Fin q ↦ ProbabilityTheory.bernoulliMeasure true false p_ui
    let f : (Fin q → Bool) → ℝ := fun ω ↦ ∑ k : Fin q, if ω k = true then (1 : ℝ) else 0
    have hf_eq : ∀ ω : Fin q → Bool,
        f ω = (#(Finset.univ.filter fun k : Fin q ↦ ω k = true) : ℝ) := fun ω ↦ by
      dsimp only [f]; rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> norm_num
    have hbd : HasBoundedDifferences f (fun _ : Fin q ↦ (1 : ℝ)) :=
      hasBoundedDifferences_sum_coord (g := fun _ b ↦ if b = true then (1 : ℝ) else 0)
        fun _ b₁ b₂ ↦ by cases b₁ <;> cases b₂ <;> norm_num
    have hint : (∫ y, f y ∂μ) = (q : ℝ) * Q.toProbDist true := by
      rw [integral_fintype (Integrable.of_finite)]
      dsimp only [μ, p_ui]
      simp_rw [smul_eq_mul, pi_bernoulliMeasure_real_singleton]
      have hswap : (∑ ω : Fin q → Bool, (prodPMF (fun _ : Fin q ↦ Q)).toProbDist ω * f ω) =
          ∑ k : Fin q, ∑ ω : Fin q → Bool,
            (prodPMF (fun _ : Fin q ↦ Q)).toProbDist ω * (if ω k = true then (1 : ℝ) else 0) := by
        simp_rw [f, Finset.mul_sum]; exact Finset.sum_comm
      rw [hswap]
      have hk_eq : ∀ k : Fin q, (∑ ω : Fin q → Bool,
          (prodPMF (fun _ : Fin q ↦ Q)).toProbDist ω * (if ω k = true then (1 : ℝ) else 0)) =
          Q.toProbDist true := fun k ↦ by
        have hmap := toProbDist_map_eq_sum_filter (prodPMF (fun _ : Fin q ↦ Q)) (fun ω ↦ ω k) true
        rw [map_eval_prodPMF] at hmap; rw [hmap, Finset.sum_filter]
        exact Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> ring
      simp_rw [hk_eq]; simp
    let t : ℝ := Real.sqrt q * Real.log n
    have ht_nn : 0 ≤ t := by positivity
    have hmean_gap : |(q : ℝ) * Q.toProbDist true - (q : ℝ) / 2| ≤ (q : ℝ) * α / 2 := by
      rw [abs_le]; constructor <;> nlinarith [hQ.1, hQ.2]
    let B : Finset (Fin q → Bool) := Finset.univ.filter fun ω ↦
      (q : ℝ) * α / 2 + t < |f ω - (q : ℝ) / 2|
    have hsub : (B : Set (Fin q → Bool)) ⊆ {ω | t ≤ |f ω - ∫ y, f y ∂μ|} := by
      intro ω hω
      simp only [B, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hω
      simp only [Set.mem_ofPred_eq, hint]
      have htri : |f ω - (q : ℝ) / 2| ≤ |f ω - (q : ℝ) * Q.toProbDist true| +
          |(q : ℝ) * Q.toProbDist true - (q : ℝ) / 2| := abs_sub_le _ _ _
      linarith
    have htail := hbd.measureReal_abs_sub_integral_ge_le
      (fun _ : Fin q ↦ ProbabilityTheory.bernoulliMeasure true false p_ui)
      Measurable.of_discrete ht_nn
    have hsum_c : (∑ _ : Fin q, (1 : ℝ) ^ 2) = (q : ℝ) := by simp
    have hrate : -2 * t ^ 2 / (∑ _ : Fin q, (1 : ℝ) ^ 2) = -2 * (Real.log n) ^ 2 := by
      rw [hsum_c]; dsimp only [t]; rw [mul_pow, Real.sq_sqrt hq_pos.le]
      field_simp [hq_pos.ne']
    have hB_sum : (∑ ω ∈ B, (prodPMF (fun _ : Fin q ↦ Q)).toProbDist ω) =
        μ.real (B : Set (Fin q → Bool)) := by
      have hunion : (B : Set (Fin q → Bool)) = ⋃ ω ∈ B, ({ω} : Set (Fin q → Bool)) := by
        ext x; simp
      rw [hunion, measureReal_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
        (fun _ _ ↦ measurableSet_singleton _) (fun _ _ ↦ measure_ne_top _ _)]
      exact Finset.sum_congr rfl fun ω _ ↦ (pi_bernoulliMeasure_real_singleton Q ω).symm
    have hfin_eq : (Finset.univ.filter fun ω : Fin q → Bool ↦
        (q : ℝ) * α / 2 + Real.sqrt q * Real.log n <
          |(#(Finset.univ.filter fun k : Fin q ↦ ω k = true) : ℝ) - (q : ℝ) / 2|) = B := by
      ext ω; simp [B, t, hf_eq]
    rw [hfin_eq, hB_sum]
    exact (measureReal_mono hsub).trans (htail.trans_eq (by rw [hrate]))

private lemma prodPMF_sample_col_bad_sum {n q : ℕ} (P : Fin n → PMF Bool) (i : Fin n)
    (badCol : Finset (Fin q → Bool)) :
    (∑ S ∈ Finset.univ.filter (fun S : Fin q → Fin n → Bool ↦ (fun k ↦ S k i) ∈ badCol),
        (prodPMF (fun _ : Fin q ↦ prodPMF P)).toProbDist S) =
      ∑ ω ∈ badCol, (prodPMF (fun _ : Fin q ↦ P i)).toProbDist ω := by
  let Other := {j : Fin n // j ≠ i}
  let e : (Fin q → Bool) × (Fin q → Other → Bool) ≃ (Fin q → Fin n → Bool) :=
    ⟨fun p k j ↦ if h : j = i then p.1 k else p.2 k ⟨j, h⟩,
      fun S ↦ (fun k ↦ S k i, fun k j ↦ S k j.1),
      fun p ↦ Prod.ext (funext fun k ↦ by simp) (funext fun k ↦ funext fun ⟨j, hj⟩ ↦ by simp [hj]),
      fun S ↦ by ext k j; by_cases h : j = i <;> simp [h]⟩
  have hother_sum : (∑ w : Fin q → Other → Bool,
      ∏ k : Fin q, ∏ j : Other, (P j.1).toProbDist (w k j)) = 1 := by
    rw [← Fintype.prod_sum (f := fun (_ : Fin q) (row : Other → Bool) ↦
      ∏ j : Other, (P j.1).toProbDist (row j))]
    refine Finset.prod_eq_one fun _ _ ↦ ?_
    rw [← Fintype.prod_sum (f := fun (j : Other) (b : Bool) ↦ (P j.1).toProbDist b)]
    exact Finset.prod_eq_one fun j _ ↦ (P j.1).isProbDist_toProbDist.sum_eq_one
  have hprod_e : ∀ p : (Fin q → Bool) × (Fin q → Other → Bool),
      (prodPMF (fun _ : Fin q ↦ prodPMF P)).toProbDist (e p) =
        (prodPMF (fun _ : Fin q ↦ P i)).toProbDist p.1 *
          ∏ k : Fin q, ∏ j : Other, (P j.1).toProbDist (p.2 k j) := fun p ↦ by
    simp_rw [toProbDist_prodPMF, prodTypeDist_apply]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp [e]
    · rw [Finset.prod_subtype (Finset.univ.erase i) (p := fun j ↦ j ≠ i) (by simp)]
      exact Finset.prod_congr rfl fun j _ ↦ by simp [e, j.2]
  have hsum_all : (∑ S ∈ Finset.univ.filter (fun S : Fin q → Fin n → Bool ↦
        (fun k ↦ S k i) ∈ badCol), (prodPMF (fun _ : Fin q ↦ prodPMF P)).toProbDist S) =
      ∑ p : (Fin q → Bool) × (Fin q → Other → Bool),
        if p.1 ∈ badCol then (prodPMF (fun _ : Fin q ↦ prodPMF P)).toProbDist (e p) else 0 := by
    rw [Finset.sum_filter, ← e.sum_comp]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hcol : (fun k : Fin q ↦ e p k i) = p.1 := by ext k; simp [e]
    rw [hcol]
  rw [hsum_all, Fintype.sum_prod_type]
  have hrow : ∀ ω : Fin q → Bool,
      (∑ w : Fin q → Other → Bool,
        if ω ∈ badCol then (prodPMF (fun _ : Fin q ↦ prodPMF P)).toProbDist (e (ω, w)) else 0) =
      if ω ∈ badCol then (prodPMF (fun _ : Fin q ↦ P i)).toProbDist ω else 0 := fun ω ↦ by
    by_cases hω : ω ∈ badCol
    · simp only [hω, ↓reduceIte, hprod_e, ← Finset.mul_sum, hother_sum, mul_one]
    · simp [hω]
  simp_rw [hrow, ← Finset.sum_filter]; congr 1; ext ω; simp

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hun := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have hinter : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ ↦ hf x
    linarith

/-- **Lemma `\label{lemma:hehe}` (`lower-bound.tex:221-236`)**: for any product family whose
coordinate `true`-probabilities lie in `[(1 - α)/2, (1 + α)/2]`, the probability that
`sampleTrueCounts S ∉ goodCountVecFinset n q α` is at most `2 * n * exp(-2 * (log n)^2)`. -/
theorem prob_not_mem_goodCountVecFinset_le {ι : Type*} [Finite ι] {n q : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (D : PMF ι) (P : ι → Fin n → PMF Bool)
    (hP : ∀ θ ∈ D.support, ∀ i : Fin n,
      (P θ i).toProbDist true ∈ Set.Icc ((1 - α) / 2) ((1 + α) / 2)) :
    (∑ S ∈ Finset.univ.filter (fun S : Fin q → Fin n → Bool ↦
        sampleTrueCounts S ∉ goodCountVecFinset n q α),
      (sampleMix P q D).toProbDist S) ≤
      2 * (n : ℝ) * Real.exp (-2 * (Real.log n) ^ 2) := by
  cases nonempty_fintype ι
  let badAll : Finset (Fin q → Fin n → Bool) :=
    Finset.univ.filter fun S ↦ sampleTrueCounts S ∉ goodCountVecFinset n q α
  let badCoord : Fin n → Finset (Fin q → Fin n → Bool) := fun i ↦
    Finset.univ.filter fun S ↦
      (q : ℝ) * α / 2 + Real.sqrt q * Real.log n < |(sampleTrueCounts S i : ℝ) - (q : ℝ) / 2|
  have hcover : badAll ⊆ Finset.univ.biUnion badCoord := by
    intro S hS
    simp only [badAll, badCoord, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_goodCountVecFinset_iff, not_forall, not_and_or, not_le, Finset.mem_biUnion] at hS ⊢
    obtain ⟨i, hi⟩ := hS
    rcases hi with hgt | hlt
    · exact False.elim ((not_lt.mpr (sampleTrueCounts_le S i)) hgt)
    · exact ⟨i, hlt⟩
  have hcoord_le : ∀ i : Fin n,
      (∑ S ∈ badCoord i, (sampleMix P q D).toProbDist S) ≤
        2 * Real.exp (-2 * (Real.log n) ^ 2) := fun i ↦ by
    have hmix_sum : (∑ S ∈ badCoord i, (sampleMix P q D).toProbDist S) =
        ∑ θ : ι, D.toProbDist θ *
          ∑ S ∈ badCoord i, (prodPMF (fun _ : Fin q ↦ prodPMF (P θ))).toProbDist S := by
      simp_rw [sampleMix_def, toProbDist_bind_fintype, Finset.mul_sum]; exact Finset.sum_comm
    rw [hmix_sum]
    have hθ_le : ∀ θ : ι, D.toProbDist θ *
        (∑ S ∈ badCoord i, (prodPMF (fun _ : Fin q ↦ prodPMF (P θ))).toProbDist S) ≤
        D.toProbDist θ * (2 * Real.exp (-2 * (Real.log n) ^ 2)) := fun θ ↦ by
      by_cases hθ : θ ∈ D.support
      · refine mul_le_mul_of_nonneg_left ?_ (D.toProbDist_nonneg θ)
        let badCol : Finset (Fin q → Bool) := Finset.univ.filter fun ω ↦
          (q : ℝ) * α / 2 + Real.sqrt q * Real.log n <
            |(#(Finset.univ.filter fun k : Fin q ↦ ω k = true) : ℝ) - (q : ℝ) / 2|
        have hbad_eq : badCoord i =
            Finset.univ.filter (fun S : Fin q → Fin n → Bool ↦ (fun k ↦ S k i) ∈ badCol) := by
          ext S; simp [badCoord, badCol, sampleTrueCounts_def]
        rw [hbad_eq, prodPMF_sample_col_bad_sum]
        exact single_coord_count_hoeffding hn (P θ i) (hP θ hθ i)
      · rw [PMF.mem_support_iff, not_not] at hθ; simp [PMF.toProbDist_apply, hθ]
    refine (Finset.sum_le_sum fun θ _ ↦ hθ_le θ).trans_eq ?_
    rw [← Finset.sum_mul, D.isProbDist_toProbDist.sum_eq_one, one_mul]
  calc
    ∑ S ∈ badAll, (sampleMix P q D).toProbDist S
        ≤ ∑ S ∈ Finset.univ.biUnion badCoord, (sampleMix P q D).toProbDist S :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover
            fun _ _ _ ↦ (sampleMix P q D).toProbDist_nonneg _
    _ ≤ ∑ i : Fin n, ∑ S ∈ badCoord i, (sampleMix P q D).toProbDist S :=
          sum_biUnion_le_of_nonneg Finset.univ badCoord
            fun S ↦ (sampleMix P q D).toProbDist_nonneg S
    _ ≤ ∑ _ : Fin n, (2 * Real.exp (-2 * (Real.log n) ^ 2)) :=
          Finset.sum_le_sum fun i _ ↦ hcoord_le i
    _ = 2 * (n : ℝ) * Real.exp (-2 * (Real.log n) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Count-mixture form of Lemma `\label{lemma:hehe}` on `(goodCountFinFinset n q α)ᶜ`. -/
theorem prob_compl_goodCountFinFinset_countMixPMF_le {ι : Type*} [Finite ι] {n q : ℕ}
    (hn : 1 ≤ n) {α : ℝ} (D : PMF ι) (P : ι → Fin n → PMF Bool)
    (hP : ∀ θ ∈ D.support, ∀ i : Fin n,
      (P θ i).toProbDist true ∈ Set.Icc ((1 - α) / 2) ((1 + α) / 2)) :
    (∑ c ∈ (goodCountFinFinset n q α)ᶜ, (countMixPMF P q D).toProbDist c) ≤
      2 * (n : ℝ) * Real.exp (-2 * (Real.log n) ^ 2) := by
  cases nonempty_fintype ι
  have heq : (∑ c ∈ (goodCountFinFinset n q α)ᶜ, (countMixPMF P q D).toProbDist c) =
      ∑ S ∈ Finset.univ.filter (fun S : Fin q → Fin n → Bool ↦
        sampleTrueCounts S ∉ goodCountVecFinset n q α), (sampleMix P q D).toProbDist S := by
    simp_rw [countMixPMF_def, toProbDist_map_eq_sum_filter]
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext S; simp [goodCountFinFinset_def, sampleTrueCountsFin_def]
    · intro c₁ _ c₂ _ hne; change Disjoint _ _
      rw [Finset.disjoint_filter]; rintro S _ rfl h2; exact hne h2
  rw [heq]; exact prob_not_mem_goodCountVecFinset_le hn D P hP

private lemma prob_compl_goodCountFinFinset_scaledBias_le_inv_cube {n ℓ q : ℕ} (hn : 9 ≤ n)
    (hℓ : 1 ≤ ℓ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hsℓ : s * (ℓ : ℝ) ^ 3 ≤ 1)
    (Q : PMF (Fin n → Fin (ℓ + 2))) :
    (∑ c ∈ (goodCountFinFinset n q (s * (ℓ : ℝ) ^ 3))ᶜ,
        (countMixPMF (scaledBiasCoordPMF hs0 hs1 hsℓ) q Q).toProbDist c) ≤ 2 / (n : ℝ) ^ 3 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcoord := prob_compl_goodCountFinFinset_countMixPMF_le (n := n) (q := q)
    (α := s * (ℓ : ℝ) ^ 3) (by omega) Q (scaledBiasCoordPMF hs0 hs1 hsℓ)
    fun θ _ i ↦ by
      rw [scaledBiasCoordPMF_apply, toProbDist_rademacherBitPMF_true, scaledBiasMean_apply]
      have hlo : (-1 : ℝ) ≤ (biasIdxVal ℓ (θ i) : ℝ) := by
        exact_mod_cast neg_one_le_biasIdxVal ℓ (θ i)
      have hhi : (biasIdxVal ℓ (θ i) : ℝ) ≤ (ℓ : ℝ) ^ 3 := by
        exact_mod_cast biasIdxVal_le_cube ℓ (θ i)
      have h1 : (1 : ℝ) ≤ (ℓ : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hℓ)
      have hlo_cube : -((ℓ : ℝ) ^ 3) ≤ (biasIdxVal ℓ (θ i) : ℝ) := by linarith
      have hmul_lo := mul_le_mul_of_nonneg_left hlo_cube hs0
      have hmul_hi := mul_le_mul_of_nonneg_left hhi hs0
      exact ⟨by linarith, by linarith⟩
  have hlog2 : 2 ≤ Real.log (n : ℝ) := by
    have hexp2 : Real.exp 2 < (n : ℝ) := by
      have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have hn9 : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith [Real.exp_pos 1]
    exact ((Real.log_exp 2).symm.trans_lt (Real.log_lt_log (Real.exp_pos 2) hexp2)).le
  have hexp_le : Real.exp (-2 * (Real.log n) ^ 2) ≤ (n : ℝ)⁻¹ ^ 4 := by
    have hid : Real.exp (4 * (-Real.log n)) = (n : ℝ)⁻¹ ^ 4 := by
      rw [show (4 * (-Real.log n) : ℝ) = ((4 : ℕ) : ℝ) * (-Real.log n) by norm_num,
        Real.exp_nat_mul, Real.exp_neg, Real.exp_log hn_pos]
    exact (Real.exp_le_exp.mpr (by nlinarith)).trans_eq hid
  refine hcoord.trans ((mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq ?_)
  rw [inv_pow]; field_simp [hn_pos.ne']

/-- For `9 ≤ n`, `1 ≤ ℓ`, and `α = s * ℓ^3`, the mass of `(goodCountFinFinset n q α)ᶜ` under
`yesCountMixPMF` is at most `2 / n^3`. -/
theorem prob_compl_goodCountFinFinset_yesCountMixPMF_le_inv_cube {n ℓ q : ℕ} (hn : 9 ≤ n)
    (hℓ : 1 ≤ ℓ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hsℓ : s * (ℓ : ℝ) ^ 3 ≤ 1) :
    (∑ c ∈ (goodCountFinFinset n q (s * (ℓ : ℝ) ^ 3))ᶜ,
        (yesCountMixPMF hs0 hs1 hsℓ q).toProbDist c) ≤ 2 / (n : ℝ) ^ 3 :=
  prob_compl_goodCountFinFinset_scaledBias_le_inv_cube hn hℓ hs0 hs1 hsℓ (yesIdxPriorPMF n ℓ)

/-- For `9 ≤ n`, `1 ≤ ℓ`, and `α = s * ℓ^3`, the mass of `(goodCountFinFinset n q α)ᶜ` under
`noCountMixPMF` is at most `2 / n^3`. -/
theorem prob_compl_goodCountFinFinset_noCountMixPMF_le_inv_cube {n ℓ q : ℕ} (hn : 9 ≤ n)
    (hℓ : 1 ≤ ℓ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hsℓ : s * (ℓ : ℝ) ^ 3 ≤ 1) :
    (∑ c ∈ (goodCountFinFinset n q (s * (ℓ : ℝ) ^ 3))ᶜ,
        (noCountMixPMF hs0 hs1 hsℓ q).toProbDist c) ≤ 2 / (n : ℝ) ^ 3 :=
  prob_compl_goodCountFinFinset_scaledBias_le_inv_cube hn hℓ hs0 hs1 hsℓ (noIdxPriorPMF n ℓ)

end Papers.arxiv_2502_16355
