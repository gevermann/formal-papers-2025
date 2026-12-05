module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxi Li, Ellen Vitercik, Mingwei Yang,
   "Smoothed Analysis of Online Metric Matching with a Single Sample: Beyond Metric Distortion",
   arXiv:2510.20288, https://arxiv.org/abs/2510.20288. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Algebra.BigOperators.Finset.PartialSum
public import TauCeti.Probability.Distributions.PoissonBinomial.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Nat.Choose.Basic
import TauCeti.Analysis.Convex.Majorization
import TauCeti.Probability.Distributions.PoissonBinomial.Moments

/-!
# Majorization, Poisson Binomial Convex Order, and Berend–Kontorovich (`arXiv:2510.20288`)

Formalization of Section 2.1 (majorization, Proposition 12.F.1 of Marshall–Olkin–Arnold, and
mean absolute deviation comparison for Poisson binomial distributions), equation (487–492)
(bounding Poisson binomial mean absolute deviation by the square root of the mean), and
Claim `cla:binom-pro-bound` (Berend–Kontorovich 2013 lower bound on binomial mean absolute
deviation) from `arXiv:2510.20288`.

## Main definitions

* `Papers.arxiv_2510_20288.sortDesc`: descending rearrangement `p_{[1]} ≥ ⋯ ≥ p_{[n]}`.
* `Papers.arxiv_2510_20288.Majorizes`: vector majorization `p ≻ q` (`main.tex` lines 354–361).
* `Papers.arxiv_2510_20288.DiscreteConvexOn`: discrete convexity on `{0, ..., n}`.

## Main results

* `Papers.arxiv_2510_20288.poissonBinomial_convex_order`: Lemma `lemma:convex_order`
  (Proposition 12.F.1 in Marshall–Olkin–Arnold 2011).
* `Papers.arxiv_2510_20288.poissonBinomial_mad_mono`: Corollary `cor:convex-order-mean-abs-devia`.
* `Papers.arxiv_2510_20288.poissonBinomial_mad_le_sqrt_sum`: equation (487–492).
* `Papers.arxiv_2510_20288.binomial_mad_ge_std_div_sqrt_two`: Claim `cla:binom-pro-bound`
  (Berend–Kontorovich 2013).
-/

public section

namespace Papers.arxiv_2510_20288

open scoped BigOperators ENNReal NNReal unitInterval
open MeasureTheory TauCeti TauCeti.Probability ProbabilityTheory

/-! ### Descending Rearrangement and Majorization (`main.tex` lines 350–361) -/

section Majorization

variable {n : ℕ}

/-- Descending rearrangement `(p_{[1]}, ..., p_{[n]})` of a vector `p : Fin n → ℝ`. -/
noncomputable def sortDesc (p : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ p (Tuple.sort p i.rev)

lemma antitone_sortDesc (p : Fin n → ℝ) : Antitone (sortDesc p) := by
  intro i j hij
  exact Tuple.monotone_sort p (Fin.rev_le_rev.2 hij)

lemma sortDesc_eq_comp_perm (p : Fin n → ℝ) :
    ∃ τ : Equiv.Perm (Fin n), sortDesc p = p ∘ τ :=
  ⟨Fin.revPerm.trans (Tuple.sort p), rfl⟩

lemma sum_sortDesc (p : Fin n → ℝ) : ∑ i : Fin n, sortDesc p i = ∑ i : Fin n, p i := by
  obtain ⟨τ, hτ⟩ := sortDesc_eq_comp_perm p
  rw [hτ]
  exact Fintype.sum_equiv τ _ _ fun _ ↦ rfl

/-- If `p : Fin n → ℝ` is already antitone, then `sortDesc p = p`. -/
lemma sortDesc_of_antitone {p : Fin n → ℝ} (hp : Antitone p) : sortDesc p = p := by
  obtain ⟨τ, hτ⟩ := sortDesc_eq_comp_perm p
  have hanti : Antitone (p ∘ τ) := hτ ▸ antitone_sortDesc p
  have hneg : Monotone (fun i ↦ -p (τ i)) := fun i j hij ↦ neg_le_neg (hanti hij)
  have hneg_p : Monotone (fun i ↦ -p i) := fun i j hij ↦ neg_le_neg (hp hij)
  have hsort : ((fun i ↦ -p i) ∘ τ) = ((fun i ↦ -p i) ∘ (1 : Equiv.Perm (Fin n))) :=
    Tuple.unique_monotone (f := fun i ↦ -p i) hneg hneg_p
  funext i
  rw [hτ]
  have hi := congrFun hsort i
  exact neg_injective hi

/-- **Definition (Majorization)** (`main.tex` lines 354–361): `p` majorizes `q` (`p ≻ q`) if
`∑_{i=1}^k p_{[i]} ≥ ∑_{i=1}^k q_{[i]}` for all `k < n` and
`∑_{i=1}^n p_{[i]} = ∑_{i=1}^n q_{[i]}`. -/
def Majorizes (p q : Fin n → ℝ) : Prop :=
  (∀ k : ℕ, k < n → prefixSum k (sortDesc q) ≤ prefixSum k (sortDesc p)) ∧
    ∑ i : Fin n, sortDesc p i = ∑ i : Fin n, sortDesc q i

lemma majorizes_iff {p q : Fin n → ℝ} :
    Majorizes p q ↔
      (∀ k : ℕ, k < n → prefixSum k (sortDesc q) ≤ prefixSum k (sortDesc p)) ∧
        ∑ i : Fin n, sortDesc p i = ∑ i : Fin n, sortDesc q i :=
  Iff.rfl

lemma Majorizes.sum_eq {p q : Fin n → ℝ} (h : Majorizes p q) :
    ∑ i : Fin n, p i = ∑ i : Fin n, q i := by
  rw [← sum_sortDesc p, ← sum_sortDesc q]
  exact h.2

lemma Majorizes.prefixSum_le {p q : Fin n → ℝ} (h : Majorizes p q) (k : ℕ) :
    prefixSum k (sortDesc q) ≤ prefixSum k (sortDesc p) := by
  by_cases hk : k < n
  · exact h.1 k hk
  · have hge : n ≤ k := Nat.le_of_not_lt hk
    rw [prefixSum_of_le hge, prefixSum_of_le hge, h.2]

end Majorization

/-! ### Poisson Binomial Convex Order (`lemma:convex_order`, `cor:convex-order-mean-abs-devia`) -/

section PoissonBinomialOrder

/-- Discrete convexity of `f : ℕ → ℝ` on `{0, 1, ..., n}` (`main.tex` line 368). -/
def DiscreteConvexOn (n : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, k + 2 ≤ n → 2 * f (k + 1) ≤ f k + f (k + 2)

/-- `poissonBinomialMeasure` is invariant under permuting its parameter tuple. -/
lemma poissonBinomialMeasure_comp_perm {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) (τ : Equiv.Perm ι) :
    poissonBinomialMeasure (p ∘ τ) = poissonBinomialMeasure p := by
  classical
  ext s hs
  rw [poissonBinomialMeasure_apply, poissonBinomialMeasure_apply]
  refine Finset.sum_nbij (fun t : Finset ι ↦ t.map τ.toEmbedding) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    simpa [Finset.card_map] using ht
  · intro t₁ _ t₂ _ h
    exact Finset.map_injective τ.toEmbedding h
  · intro u hu
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine ⟨u.map τ.symm.toEmbedding, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_map]
      exact hu
    · ext x
      simp
  · intro t _
    congr 1
    rw [poissonBinomialWeight_def, poissonBinomialWeight_def]
    congr 1
    · rw [Finset.prod_map]
      rfl
    · have hcompl : (t.map τ.toEmbedding)ᶜ = tᶜ.map τ.toEmbedding := by
        ext x
        simp only [Finset.mem_compl, Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · intro hx
          refine ⟨τ.symm x, ?_, by simp⟩
          intro hmem
          exact hx ⟨τ.symm x, hmem, by simp⟩
        · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
          exact ha (τ.injective hab ▸ hb)
      rw [hcompl, Finset.prod_map]
      rfl

/-- Convert a real vector in `[0, 1]^n` into a `Fin n → unitInterval` parameter vector. -/
private def toUnitVec {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    Fin n → unitInterval :=
  fun i ↦ ⟨x i, hx i⟩

/-- Key two-coordinate Robin Hood transfer step for discrete-convex expectations of Poisson
binomial random variables. -/
private lemma integral_poissonBinomial_le_robinHood {n : ℕ} {f : ℕ → ℝ}
    (hf : DiscreteConvexOn n f)
    {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    {i j : Fin n} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ x i - x j) :
    ∃ hy : ∀ k, robinHood x i j δ k ∈ Set.Icc (0 : ℝ) 1,
      ∫ k, f k ∂poissonBinomialMeasure (toUnitVec x hx) ≤
        ∫ k, f k ∂poissonBinomialMeasure (toUnitVec (robinHood x i j δ) hy) := by
  classical
  have hy : ∀ k, robinHood x i j δ k ∈ Set.Icc (0 : ℝ) 1 := by
    intro k
    by_cases hij : i = j
    · subst hij; simpa [robinHood_self] using hx k
    · by_cases hki : k = i
      · subst hki
        rw [robinHood_apply_left x hij]
        exact ⟨by linarith [(hx j).1], by linarith [(hx k).2]⟩
      · by_cases hkj : k = j
        · subst hkj
          rw [robinHood_apply_right x hij]
          exact ⟨by linarith [(hx k).1], by linarith [(hx i).2]⟩
        · rw [robinHood_apply_of_ne x hki hkj]
          exact hx k
  refine ⟨hy, ?_⟩
  by_cases hij : i = j
  · subst hij
    have hEq : toUnitVec (robinHood x i i δ) hy = toUnitVec x hx := by
      ext k; simp [toUnitVec, robinHood_self]
    rw [hEq]
  -- Split the Finset sum over the remaining `n - 2` indices `R = {k | k ≠ i ∧ k ≠ j}`.
  let R : Finset (Fin n) := Finset.univ.filter fun k ↦ k ≠ i ∧ k ≠ j
  have hiR : i ∉ R := by simp [R]
  have hjR : j ∉ R := by simp [R]
  have hweight_split : ∀ (z : Fin n → ℝ) (hz : ∀ k, z k ∈ Set.Icc (0 : ℝ) 1),
      ∫ k, f k ∂poissonBinomialMeasure (toUnitVec z hz) =
        ∑ t ∈ R.powerset,
          ((∏ r ∈ t, z r) * (∏ r ∈ R \ t, (1 - z r))) *
            ((1 - z i) * (1 - z j) * f t.card +
              (z i * (1 - z j) + z j * (1 - z i)) * f (t.card + 1) +
              z i * z j * f (t.card + 2)) := by
    intro z hz
    rw [integral_poissonBinomialMeasure]
    have hfactor : ∀ s : Finset (Fin n),
        (poissonBinomialWeight (toUnitVec z hz) s : ℝ) =
          (∏ r ∈ s, z r) * ∏ r ∈ sᶜ, (1 - z r) := by
      intro s
      rw [poissonBinomialWeight_def]
      push_cast
      rfl
    simp_rw [smul_eq_mul, hfactor]
    -- Partition `Finset (Fin n)` by `s ∩ R`.
    have hpart : ∀ s : Finset (Fin n), s ∩ R ∈ R.powerset := fun s ↦
      Finset.mem_powerset.2 Finset.inter_subset_right
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun s : Finset (Fin n) ↦ s ∩ R)
      (fun s _ ↦ hpart s)]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htR : t ⊆ R := Finset.mem_powerset.1 ht
    have hti : i ∉ t := fun h ↦ hiR (htR h)
    have htj : j ∉ t := fun h ↦ hjR (htR h)
    -- The fiber over `t` consists of exactly 4 sets: `t`, `insert i t`, `insert j t`,
    -- `insert i (insert j t)`.
    have hfiber : Finset.univ.filter (fun s : Finset (Fin n) ↦ s ∩ R = t) =
        {t, insert i t, insert j t, insert i (insert j t)} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hs
        have hdecomp : ∀ x : Fin n, x ∈ s ↔ x ∈ t ∨ (x = i ∧ i ∈ s) ∨ (x = j ∧ j ∈ s) := by
          intro x
          by_cases hxi : x = i
          · subst hxi; simp [hti, hij]
          · by_cases hxj : x = j
            · subst hxj; simp [htj, Ne.symm hij]
            · have hxR : x ∈ R := by simp [R, hxi, hxj]
              have : x ∈ s ∩ R ↔ x ∈ t := by rw [hs]
              simp only [Finset.mem_inter, hxR, and_true] at this
              simp [hxi, hxj, this]
        by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
        · right; right; right; ext x; simp [hdecomp x, hi, hj]; tauto
        · right; left; ext x; simp [hdecomp x, hi, hj]; tauto
        · right; right; left; ext x; simp [hdecomp x, hi, hj]; tauto
        · left; ext x; simp [hdecomp x, hi, hj]
      · rintro (rfl | rfl | rfl | rfl)
        · ext x; simp only [Finset.mem_inter]; exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, htR hx⟩⟩
        · ext x; simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨hx, hxR⟩ ↦ hx.elim (fun h ↦ absurd (h ▸ hxR) hiR) id,
            fun hx ↦ ⟨Or.inr hx, htR hx⟩⟩
        · ext x; simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨hx, hxR⟩ ↦ hx.elim (fun h ↦ absurd (h ▸ hxR) hjR) id,
            fun hx ↦ ⟨Or.inr hx, htR hx⟩⟩
        · ext x; simp only [Finset.mem_inter, Finset.mem_insert]
          refine ⟨fun ⟨hx, hxR⟩ ↦ ?_, fun hx ↦ ⟨Or.inr (Or.inr hx), htR hx⟩⟩
          rcases hx with rfl | rfl | hx
          · exact absurd hxR hiR
          · exact absurd hxR hjR
          · exact hx
    rw [hfiber]
    have h00_10 : t ≠ insert i t := fun h ↦ hti (h ▸ Finset.mem_insert_self i t)
    have h00_01 : t ≠ insert j t := fun h ↦ htj (h ▸ Finset.mem_insert_self j t)
    have h00_11 : t ≠ insert i (insert j t) := fun h ↦ hti (h ▸ Finset.mem_insert_self i _)
    have h10_01 : insert i t ≠ insert j t := fun h ↦ by
      have : i ∈ insert j t := h ▸ Finset.mem_insert_self i t
      simp [hij, hti] at this
    have h10_11 : insert i t ≠ insert i (insert j t) := fun h ↦ by
      have : j ∈ insert i t := h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self j t)
      simp [Ne.symm hij, htj] at this
    have h01_11 : insert j t ≠ insert i (insert j t) := fun h ↦ by
      have : i ∈ insert j t := h.symm ▸ Finset.mem_insert_self i _
      simp [hij, hti] at this
    rw [Finset.sum_insert (by simp [h00_10, h00_01, h00_11]),
      Finset.sum_insert (by simp [h10_01, h10_11]),
      Finset.sum_insert (by simp [h01_11]), Finset.sum_singleton]
    have hc10 : (insert i t).card = t.card + 1 := Finset.card_insert_of_notMem hti
    have hc01 : (insert j t).card = t.card + 1 := Finset.card_insert_of_notMem htj
    have hc11 : (insert i (insert j t)).card = t.card + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hij, hti]), Finset.card_insert_of_notMem htj]
    have hi_Rt : i ∉ R \ t := fun h ↦ hiR (Finset.mem_sdiff.1 h).1
    have hj_Rt : j ∉ R \ t := fun h ↦ hjR (Finset.mem_sdiff.1 h).1
    have hcs00 : tᶜ = insert i (insert j (R \ t)) := by
      ext x; simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_sdiff, R,
        Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hxi : x = i
      · subst hxi; simp [hti]
      · by_cases hxj : x = j
        · subst hxj; simp [htj]
        · simp [hxi, hxj]
    have hcs10 : (insert i t)ᶜ = insert j (R \ t) := by
      ext x; simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_sdiff, R,
        Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hxi : x = i
      · subst hxi; simp [hij]
      · by_cases hxj : x = j
        · subst hxj; simp [htj, Ne.symm hij]
        · simp [hxi, hxj]
    have hcs01 : (insert j t)ᶜ = insert i (R \ t) := by
      ext x; simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_sdiff, R,
        Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hxi : x = i
      · subst hxi; simp [hti, hij]
      · by_cases hxj : x = j
        · subst hxj; simp [Ne.symm hij]
        · simp [hxi, hxj]
    have hcs11 : (insert i (insert j t))ᶜ = R \ t := by
      ext x; simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_sdiff, R,
        Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hxi : x = i
      · subst hxi; simp
      · by_cases hxj : x = j
        · subst hxj; simp
        · simp [hxi, hxj]
    rw [hc10, hc01, hc11, hcs00, hcs10, hcs01, hcs11]
    simp only [Finset.prod_insert hti, Finset.prod_insert htj,
      Finset.prod_insert (show i ∉ insert j t by simp [hij, hti]),
      Finset.prod_insert hi_Rt, Finset.prod_insert hj_Rt,
      Finset.prod_insert (show i ∉ insert j (R \ t) by simp [hij, hi_Rt])]
    ring
  rw [hweight_split x hx, hweight_split (robinHood x i j δ) hy]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  have htR : t ⊆ R := Finset.mem_powerset.1 ht
  have hprod_eq1 : ∏ r ∈ t, robinHood x i j δ r = ∏ r ∈ t, x r := by
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hmem := htR hr
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact robinHood_apply_of_ne x hmem.1 hmem.2 δ
  have hprod_eq2 : ∏ r ∈ R \ t, (1 - robinHood x i j δ r) = ∏ r ∈ R \ t, (1 - x r) := by
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hmem := (Finset.mem_sdiff.1 hr).1
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rw [robinHood_apply_of_ne x hmem.1 hmem.2 δ]
  rw [hprod_eq1, hprod_eq2, robinHood_apply_left x hij, robinHood_apply_right x hij]
  have hW_nonneg : 0 ≤ (∏ r ∈ t, x r) * ∏ r ∈ R \ t, (1 - x r) :=
    mul_nonneg (Finset.prod_nonneg fun r _ ↦ (hx r).1)
      (Finset.prod_nonneg fun r _ ↦ sub_nonneg.2 (hx r).2)
  have hRcard : R.card + 2 = n := by
    have hcompl : Rᶜ = {i, j} := by
      ext r
      simp only [R, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hsum := Finset.card_add_card_compl R
    rw [hcompl, Finset.card_pair hij, Fintype.card_fin] at hsum
    exact hsum
  have ht_card : t.card + 2 ≤ n := by
    have := Finset.card_le_card htR
    omega
  have hconv : 0 ≤ f t.card + f (t.card + 2) - 2 * f (t.card + 1) := by
    linarith [hf t.card ht_card]
  have hdiff :
      ((1 - (x i - δ)) * (1 - (x j + δ)) * f t.card +
          ((x i - δ) * (1 - (x j + δ)) + (x j + δ) * (1 - (x i - δ))) * f (t.card + 1) +
          (x i - δ) * (x j + δ) * f (t.card + 2)) -
        ((1 - x i) * (1 - x j) * f t.card +
          (x i * (1 - x j) + x j * (1 - x i)) * f (t.card + 1) +
          x i * x j * f (t.card + 2)) =
      δ * (x i - x j - δ) * (f t.card + f (t.card + 2) - 2 * f (t.card + 1)) := by
    ring
  have hstep : 0 ≤ δ * (x i - x j - δ) * (f t.card + f (t.card + 2) - 2 * f (t.card + 1)) :=
    mul_nonneg (mul_nonneg hδ0 (sub_nonneg.2 hδ1)) hconv
  have hinner :
      (1 - x i) * (1 - x j) * f t.card +
          (x i * (1 - x j) + x j * (1 - x i)) * f (t.card + 1) +
          x i * x j * f (t.card + 2) ≤
        (1 - (x i - δ)) * (1 - (x j + δ)) * f t.card +
          ((x i - δ) * (1 - (x j + δ)) + (x j + δ) * (1 - (x i - δ))) * f (t.card + 1) +
          (x i - δ) * (x j + δ) * f (t.card + 2) := by
    linarith
  exact mul_le_mul_of_nonneg_left hinner hW_nonneg

/-- **Lemma `lemma:convex_order`** (Proposition 12.F.1 in Marshall–Olkin–Arnold 2011,
`main.tex` lines 367–369): if `p, q ∈ [0, 1]^n` satisfy `p ≻ q`, then
`\E[f(\pb(p))] ≤ \E[f(\pb(q))]` for every discrete-convex function `f : {0, ..., n} → ℝ`. -/
theorem poissonBinomial_convex_order {n : ℕ} {p q : Fin n → unitInterval}
    (hmaj : Majorizes (fun i ↦ (p i : ℝ)) (fun i ↦ (q i : ℝ)))
    {f : ℕ → ℝ} (hf : DiscreteConvexOn n f) :
    ∫ k, f k ∂poissonBinomialMeasure p ≤ ∫ k, f k ∂poissonBinomialMeasure q := by
  let K : Set (Fin n → ℝ) :=
    {x | ∃ hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1,
      ∫ k, f k ∂poissonBinomialMeasure p ≤ ∫ k, f k ∂poissonBinomialMeasure (toUnitVec x hx)}
  have hK : ∀ x ∈ K, ∀ (i j : Fin n) (δ : ℝ), 0 ≤ δ → δ ≤ x i - x j →
      robinHood x i j δ ∈ K := by
    rintro x ⟨hx, hle⟩ i j δ hδ0 hδ1
    obtain ⟨hy, hstep⟩ := integral_poissonBinomial_le_robinHood hf hx hδ0 hδ1
    exact ⟨hy, hle.trans hstep⟩
  obtain ⟨σp, hσp⟩ := sortDesc_eq_comp_perm (fun i ↦ (p i : ℝ))
  have hp_mem : sortDesc (fun i ↦ (p i : ℝ)) ∈ K := by
    have hx : ∀ i, sortDesc (fun k ↦ (p k : ℝ)) i ∈ Set.Icc (0 : ℝ) 1 := by
      intro i
      rw [hσp]
      exact (p (σp i)).2
    refine ⟨hx, ?_⟩
    have hvec : toUnitVec (sortDesc (fun k ↦ (p k : ℝ))) hx = p ∘ σp := by
      ext i
      exact congrFun hσp i
    rw [hvec, poissonBinomialMeasure_comp_perm]
  have hq_mem : sortDesc (fun i ↦ (q i : ℝ)) ∈ K :=
    mem_of_prefixSum_le_of_sum_eq hK hp_mem (antitone_sortDesc _) hmaj.prefixSum_le hmaj.2.symm
  rcases hq_mem with ⟨hxq, hle⟩
  obtain ⟨σq, hσq⟩ := sortDesc_eq_comp_perm (fun i ↦ (q i : ℝ))
  have hvec : toUnitVec (sortDesc (fun k ↦ (q k : ℝ))) hxq = q ∘ σq := by
    ext i
    exact congrFun hσq i
  rw [hvec, poissonBinomialMeasure_comp_perm] at hle
  exact hle

/-- **Corollary `cor:convex-order-mean-abs-devia`** (`main.tex` lines 373–375):
if `p, q ∈ [0, 1]^n` satisfy `p ≻ q`, then
`\E[|\pb(p) - ∑ p_i|] ≤ \E[|\pb(q) - ∑ q_i|]`. -/
theorem poissonBinomial_mad_mono {n : ℕ} {p q : Fin n → unitInterval}
    (hmaj : Majorizes (fun i ↦ (p i : ℝ)) (fun i ↦ (q i : ℝ))) :
    ∫ k, |(k : ℝ) - ∑ i, (p i : ℝ)| ∂poissonBinomialMeasure p ≤
      ∫ k, |(k : ℝ) - ∑ i, (q i : ℝ)| ∂poissonBinomialMeasure q := by
  have hsum : ∑ i : Fin n, (p i : ℝ) = ∑ i : Fin n, (q i : ℝ) := hmaj.sum_eq
  rw [← hsum]
  refine poissonBinomial_convex_order hmaj (f := fun k ↦ |(k : ℝ) - ∑ i, (p i : ℝ)|) ?_
  intro k _
  have hlin : 2 * (((k + 1 : ℕ) : ℝ) - ∑ i, (p i : ℝ)) =
      ((k : ℝ) - ∑ i, (p i : ℝ)) + (((k + 2 : ℕ) : ℝ) - ∑ i, (p i : ℝ)) := by
    push_cast; ring
  have habs := abs_add_le ((k : ℝ) - ∑ i, (p i : ℝ)) (((k + 2 : ℕ) : ℝ) - ∑ i, (p i : ℝ))
  rw [← hlin, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at habs
  exact habs

/-- Equations (487–492) in `main.tex`: the mean absolute deviation of a Poisson binomial
distribution is bounded by its standard deviation and hence by `√(∑ p_i)`. -/
theorem poissonBinomial_mad_le_sqrt_sum {ι : Type*} [Fintype ι] (p : ι → unitInterval) :
    ∫ k, |(k : ℝ) - ∑ i, (p i : ℝ)| ∂poissonBinomialMeasure p ≤
      Real.sqrt (∑ i, (p i : ℝ)) := by
  have hsq : (∫ k, |(k : ℝ) - ∑ i, (p i : ℝ)| ∂poissonBinomialMeasure p) ^ 2 ≤
      ∑ i, (p i : ℝ) := by
    rw [integral_poissonBinomialMeasure]
    simp_rw [smul_eq_mul]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Finset ι))
      (fun s ↦ Real.sqrt (poissonBinomialWeight p s : ℝ))
      (fun s ↦ Real.sqrt (poissonBinomialWeight p s : ℝ) * |(s.card : ℝ) - ∑ i, (p i : ℝ)|)
    have hlhs : ∑ s : Finset ι,
        Real.sqrt (poissonBinomialWeight p s : ℝ) *
          (Real.sqrt (poissonBinomialWeight p s : ℝ) * |(s.card : ℝ) - ∑ i, (p i : ℝ)|) =
        ∑ s : Finset ι, (poissonBinomialWeight p s : ℝ) * |(s.card : ℝ) - ∑ i, (p i : ℝ)| := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (NNReal.coe_nonneg _)]
    have hsum1 : ∑ s : Finset ι, (Real.sqrt (poissonBinomialWeight p s : ℝ)) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (NNReal.coe_nonneg _)]
      exact_mod_cast sum_poissonBinomialWeight p
    have hsum2 : ∑ s : Finset ι,
        (Real.sqrt (poissonBinomialWeight p s : ℝ) * |(s.card : ℝ) - ∑ i, (p i : ℝ)|) ^ 2 =
        ∑ s : Finset ι, (poissonBinomialWeight p s : ℝ) * ((s.card : ℝ) - ∑ i, (p i : ℝ)) ^ 2 := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (NNReal.coe_nonneg _), sq_abs]
    rw [hlhs, hsum1, one_mul, hsum2] at hcs
    -- Relate `∑ w_s (|s| - μ)^2` to `variance = ∑ p_i (1 - p_i)`.
    have hvar : ∑ s : Finset ι,
        (poissonBinomialWeight p s : ℝ) * ((s.card : ℝ) - ∑ i, (p i : ℝ)) ^ 2 =
        ∑ i, (p i : ℝ) * (1 - (p i : ℝ)) := by
      have hvar_m := variance_id_map_cast_poissonBinomialMeasure p
      have hmean_m := integral_id_map_cast_poissonBinomialMeasure p
      rw [variance_eq_integral aemeasurable_id] at hvar_m
      simp only [id_eq] at hvar_m
      rw [hmean_m] at hvar_m
      rw [integral_map (measurable_of_countable (Nat.cast : ℕ → ℝ)).aemeasurable
        (by fun_prop)] at hvar_m
      rw [integral_poissonBinomialMeasure] at hvar_m
      simpa [smul_eq_mul] using hvar_m
    calc
      (∑ s : Finset ι, (poissonBinomialWeight p s : ℝ) * |(s.card : ℝ) - ∑ i, (p i : ℝ)|) ^ 2
        ≤ ∑ s : Finset ι,
            (poissonBinomialWeight p s : ℝ) * ((s.card : ℝ) - ∑ i, (p i : ℝ)) ^ 2 := hcs
      _ = ∑ i, (p i : ℝ) * (1 - (p i : ℝ)) := hvar
      _ ≤ ∑ i, (p i : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hp0 : 0 ≤ (p i : ℝ) := (p i).2.1
          nlinarith
  have hnonneg : 0 ≤ ∫ k, |(k : ℝ) - ∑ i, (p i : ℝ)| ∂poissonBinomialMeasure p :=
    integral_nonneg fun _ ↦ abs_nonneg _
  rw [← Real.sqrt_sq hnonneg]
  exact Real.sqrt_le_sqrt hsq

end PoissonBinomialOrder

/-! ### Berend–Kontorovich Lower Bound (`cla:binom-pro-bound`, `main.tex` lines 1026–1032) -/

section BerendKontorovich

/-- Elementary binomial telescoping identity used in De Moivre's formula for the binomial MAD. -/
private lemma binomial_prefix_sum_identity (m : ℕ) (p : ℝ) :
    ∀ k : ℕ, k ≤ m →
      ∑ j ∈ Finset.range (k + 1),
          (((m + 1 : ℕ) : ℝ) * p - (j : ℝ)) * (((m + 1).choose j : ℕ) : ℝ) *
            p ^ j * (1 - p) ^ (m + 1 - j) =
        ((m + 1 : ℕ) : ℝ) * p * (1 - p) * ((m.choose k : ℕ) : ℝ) *
          p ^ k * (1 - p) ^ (m - k) := by
  intro k hk
  induction k with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, sub_zero,
      Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero, Nat.sub_zero]
    rw [pow_succ']
    ring
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hk)]
    have hsub1 : m + 1 - (k + 1) = m - k := by omega
    have hsub2 : m - k = (m - (k + 1)) + 1 := by omega
    rw [hsub1, hsub2, pow_succ (1 - p) (m - (k + 1))]
    have habs : ((k + 1 : ℕ) : ℝ) * (((m + 1).choose (k + 1) : ℕ) : ℝ) =
        ((m + 1 : ℕ) : ℝ) * ((m.choose k : ℕ) : ℝ) := by
      have hnat := Nat.add_one_mul_choose_eq m k
      have hcast : (((m + 1) * m.choose k : ℕ) : ℝ) =
          (((m + 1).choose (k + 1) * (k + 1) : ℕ) : ℝ) := congrArg Nat.cast hnat
      push_cast at hcast ⊢
      linarith
    have hpascal : (((m + 1).choose (k + 1) : ℕ) : ℝ) =
        ((m.choose k : ℕ) : ℝ) + ((m.choose (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ m k
    rw [pow_succ p k]
    calc
      ((m + 1 : ℕ) : ℝ) * p * (1 - p) * ((m.choose k : ℕ) : ℝ) * p ^ k *
            ((1 - p) ^ (m - (k + 1)) * (1 - p)) +
          (((m + 1 : ℕ) : ℝ) * p - ((k + 1 : ℕ) : ℝ)) *
            (((m + 1).choose (k + 1) : ℕ) : ℝ) * (p ^ k * p) *
            ((1 - p) ^ (m - (k + 1)) * (1 - p))
        = ((((m + 1 : ℕ) : ℝ) * ((m.choose k : ℕ) : ℝ) * (1 - p) +
            ((m + 1 : ℕ) : ℝ) * p * (((m + 1).choose (k + 1) : ℕ) : ℝ) -
            ((k + 1 : ℕ) : ℝ) * (((m + 1).choose (k + 1) : ℕ) : ℝ))) *
            (p ^ k * p * (1 - p) ^ (m - (k + 1)) * (1 - p)) := by ring
      _ = (((m + 1 : ℕ) : ℝ) * p * ((m.choose (k + 1) : ℕ) : ℝ)) *
            (p ^ k * p * (1 - p) ^ (m - (k + 1)) * (1 - p)) := by
          rw [habs, hpascal]; ring
      _ = ((m + 1 : ℕ) : ℝ) * p * (1 - p) * ((m.choose (k + 1) : ℕ) : ℝ) *
            (p ^ k * p) * (1 - p) ^ (m - (k + 1)) := by ring

/-- De Moivre's exact formula for the mean absolute deviation of `Bin(n, p)`:
for `n = m + 1` and `k ≤ m` satisfying `k ≤ n p ≤ k + 1`,
`\E[|Bin(n, p) - n p|] = 2 n p (1 - p) C(m, k) p^k (1 - p)^{m - k}`. -/
theorem binomial_mad_eq_deMoivre {m : ℕ} {p : unitInterval} {k : ℕ}
    (hk : k ≤ m) (hlo : (k : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (p : ℝ))
    (hhi : ((m + 1 : ℕ) : ℝ) * (p : ℝ) ≤ (k : ℝ) + 1) :
    ∫ j, |(j : ℝ) - ((m + 1 : ℕ) : ℝ) * (p : ℝ)| ∂binomial (m + 1) p =
      2 * ((m + 1 : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ)) * ((m.choose k : ℕ) : ℝ) *
        (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) := by
  have hpb : binomial (m + 1) p = poissonBinomialMeasure (fun _ : Fin (m + 1) ↦ p) := by
    simp [Fintype.card_fin, poissonBinomialMeasure_const]
  have hint_sum : ∀ g : ℕ → ℝ,
      ∫ j, g j ∂binomial (m + 1) p =
        ∑ j ∈ Finset.range (m + 2),
          g j * (((m + 1).choose j : ℕ) : ℝ) * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (m + 1 - j) := by
    intro g
    rw [hpb, integral_poissonBinomialMeasure]
    have hcard_le : ∀ s : Finset (Fin (m + 1)), s.card ∈ Finset.range (m + 2) := fun s ↦
      Finset.mem_range.2 (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ s))
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun s : Finset (Fin (m + 1)) ↦ s.card)
      (fun s _ ↦ hcard_le s)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ m + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hfib : (Finset.univ.filter fun s : Finset (Fin (m + 1)) ↦ s.card = j) =
        (Finset.univ : Finset (Fin (m + 1))).powersetCard j := by
      ext s; simp [Finset.mem_powersetCard]
    rw [hfib]
    have hconst : ∀ s ∈ (Finset.univ : Finset (Fin (m + 1))).powersetCard j,
        (poissonBinomialWeight (fun _ : Fin (m + 1) ↦ p) s : ℝ) • g s.card =
          (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (m + 1 - j) * g j := by
      intro s hs
      have hsc : s.card = j := (Finset.mem_powersetCard.1 hs).2
      rw [smul_eq_mul, poissonBinomialWeight_def, hsc]
      push_cast
      rw [Finset.prod_const, Finset.prod_const, hsc]
      have hcompl : sᶜ.card = m + 1 - j := by
        have := Finset.card_add_card_compl s
        rw [Fintype.card_fin, hsc] at this
        omega
      rw [hcompl]
      simp [unitInterval.symm]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hmean : ∑ j ∈ Finset.range (m + 2),
      ((j : ℝ) - ((m + 1 : ℕ) : ℝ) * (p : ℝ)) * (((m + 1).choose j : ℕ) : ℝ) *
        (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (m + 1 - j) = 0 := by
    rw [← hint_sum (fun j ↦ (j : ℝ) - ((m + 1 : ℕ) : ℝ) * (p : ℝ))]
    rw [hpb]
    have hint1 : Integrable (fun j : ℕ ↦ (j : ℝ))
        (poissonBinomialMeasure (fun _ : Fin (m + 1) ↦ p)) :=
      integrable_poissonBinomialMeasure _ _
    rw [integral_sub hint1 (integrable_const _)]
    have hmean_pb := integral_id_map_cast_poissonBinomialMeasure (fun _ : Fin (m + 1) ↦ p)
    have hmean_pb' : ∫ a : ℕ, (a : ℝ) ∂poissonBinomialMeasure (fun _ : Fin (m + 1) ↦ p) =
        ∑ _i : Fin (m + 1), (p : ℝ) := by
      have hmap := integral_map (μ := poissonBinomialMeasure (fun _ : Fin (m + 1) ↦ p))
        (measurable_of_countable (Nat.cast : ℕ → ℝ)).aemeasurable
        (f := fun x : ℝ ↦ x) aestronglyMeasurable_id
      rw [← hmap]
      exact hmean_pb
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hmean_pb'
    rw [hmean_pb', integral_const]
    simp [Measure.real]
  rw [hint_sum]
  have hsplit : Finset.range (m + 2) =
      Finset.range (k + 1) ∪ Finset.Ico (k + 1) (m + 2) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Ico (k + 1) (m + 2)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_range] at hj1
    rw [Finset.mem_Ico] at hj2
    omega
  rw [hsplit, Finset.sum_union hdisj] at hmean ⊢
  have hlo_eq : ∑ j ∈ Finset.range (k + 1),
      |(j : ℝ) - ((m + 1 : ℕ) : ℝ) * (p : ℝ)| * (((m + 1).choose j : ℕ) : ℝ) *
        (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (m + 1 - j) =
      ∑ j ∈ Finset.range (k + 1),
        (((m + 1 : ℕ) : ℝ) * (p : ℝ) - (j : ℝ)) * (((m + 1).choose j : ℕ) : ℝ) *
          (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (m + 1 - j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [abs_of_nonpos (by linarith), neg_sub]
  have hhi_eq : ∑ j ∈ Finset.Ico (k + 1) (m + 2),
      |(j : ℝ) - ((m + 1 : ℕ) : ℝ) * (p : ℝ)| * (((m + 1).choose j : ℕ) : ℝ) *
        (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (m + 1 - j) =
      ∑ j ∈ Finset.Ico (k + 1) (m + 2),
        ((j : ℝ) - ((m + 1 : ℕ) : ℝ) * (p : ℝ)) * (((m + 1).choose j : ℕ) : ℝ) *
          (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (m + 1 - j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjge : (k : ℝ) + 1 ≤ (j : ℝ) := by
      exact_mod_cast (Finset.mem_Ico.1 hj).1
    rw [abs_of_nonneg (by linarith)]
  have hneg_lo : ∑ j ∈ Finset.range (k + 1),
      ((j : ℝ) - ((m + 1 : ℕ) : ℝ) * (p : ℝ)) * (((m + 1).choose j : ℕ) : ℝ) *
        (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (m + 1 - j) =
      -(∑ j ∈ Finset.range (k + 1),
        (((m + 1 : ℕ) : ℝ) * (p : ℝ) - (j : ℝ)) * (((m + 1).choose j : ℕ) : ℝ) *
          (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (m + 1 - j)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlo_eq, hhi_eq]
  rw [hneg_lo] at hmean
  have hpref := binomial_prefix_sum_identity m (p : ℝ) k hk
  linarith

/-- Endpoint bound for `k = 1` in Berend–Kontorovich: `(1 - 1/n)^{2n - 1} ≥ 1/8` for `n ≥ 2`. -/
private lemma one_sub_inv_pow_ge_one_eighth {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) / 8 ≤ (1 - (n : ℝ)⁻¹) ^ (2 * n - 1) := by
  by_cases h14 : n < 14
  · interval_cases n <;> norm_num
  · push Not at h14
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (14 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h14
      linarith
    have hpos : (0 : ℝ) < 1 - (n : ℝ)⁻¹ := by
      have : (14 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h14
      have hinv : (n : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      linarith
    have hinv_eq : (1 - (n : ℝ)⁻¹)⁻¹ = 1 + ((n : ℝ) - 1)⁻¹ := by
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hn1' : (n : ℝ) - 1 ≠ 0 := hn1.ne'
      field_simp
      ring
    have hpow_le : (1 + ((n : ℝ) - 1)⁻¹) ^ (2 * n - 1) ≤ 8 := by
      have h1 : 1 + ((n : ℝ) - 1)⁻¹ ≤ Real.exp (((n : ℝ) - 1)⁻¹) := by
        linarith [Real.add_one_le_exp (((n : ℝ) - 1)⁻¹)]
      have h2 : (1 + ((n : ℝ) - 1)⁻¹) ^ (2 * n - 1) ≤
          (Real.exp (((n : ℝ) - 1)⁻¹)) ^ (2 * n - 1) :=
        pow_le_pow_left₀ (by positivity) h1 _
      rw [← Real.exp_nat_mul] at h2
      have hexp_le : ((2 * n - 1 : ℕ) : ℝ) * ((n : ℝ) - 1)⁻¹ ≤ 3 * Real.log 2 := by
        have hcast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
          have : 1 ≤ 2 * n := by omega
          rw [Nat.cast_sub this]; push_cast; ring
        rw [hcast]
        have hn14 : (14 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h14
        have hfrac : (2 * (n : ℝ) - 1) * ((n : ℝ) - 1)⁻¹ ≤ 27 / 13 := by
          rw [mul_inv_le_iff₀ hn1]
          linarith
        have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
        linarith
      calc
        (1 + ((n : ℝ) - 1)⁻¹) ^ (2 * n - 1)
          ≤ Real.exp (((2 * n - 1 : ℕ) : ℝ) * ((n : ℝ) - 1)⁻¹) := h2
        _ ≤ Real.exp (3 * Real.log 2) := Real.exp_le_exp.2 hexp_le
        _ = 8 := by
            rw [show (3 : ℝ) * Real.log 2 = Real.log (2 ^ 3) by
              rw [Real.log_pow]; norm_num]
            rw [Real.exp_log (by norm_num)]
            norm_num
    rw [one_div, inv_le_comm₀ (by norm_num) (pow_pos hpos _), ← inv_pow, hinv_eq]
    exact hpow_le

/-- Stirling-based endpoint bound for `2 ≤ k ≤ n - 2` in Berend–Kontorovich. -/
private lemma berend_endpoint_ge {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    (1 : ℝ) / 8 ≤ ((k : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ)) *
      (((n.choose k : ℕ) : ℝ) * (k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k) / (n : ℝ) ^ n) ^ 2 := by
  have hk_le_n : k ≤ n := by omega
  by_cases hkeq1 : k = 1
  · subst hkeq1
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hchoose : ((n.choose 1 : ℕ) : ℝ) = (n : ℝ) := by simp
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have hbase : ((n : ℝ) - 1) / (n : ℝ) = 1 - (n : ℝ)⁻¹ := by
      field_simp
    have hpow_eq : (((1 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) / (n : ℝ)) *
        (((n.choose 1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 1 * ((n - 1 : ℕ) : ℝ) ^ (n - 1) /
          (n : ℝ) ^ n) ^ 2 =
        (1 - (n : ℝ)⁻¹) ^ (2 * n - 1) := by
      rw [hchoose, hsub, ← hbase]
      have h2n : 2 * n - 1 = 1 + 2 * (n - 1) := by omega
      rw [h2n, pow_add, pow_one, mul_comm 2 (n - 1), pow_mul]
      have hpow_n : (n : ℝ) ^ n = (n : ℝ) * (n : ℝ) ^ (n - 1) := by
        have hnm : n - 1 + 1 = n := by omega
        calc
          (n : ℝ) ^ n = (n : ℝ) ^ (n - 1 + 1) := by rw [hnm]
          _ = (n : ℝ) * (n : ℝ) ^ (n - 1) := by rw [pow_succ, mul_comm]
      rw [hpow_n]
      simp_rw [div_pow]
      simp only [Nat.cast_one, one_mul, pow_one, mul_one]
      field_simp [hn0]
    rw [hpow_eq]
    exact one_sub_inv_pow_ge_one_eighth hn
  · by_cases hkeq : k = n - 1
    · subst hkeq
      have hnk : n - (n - 1) = 1 := by omega
      have hchoose : n.choose (n - 1) = n := by
        rw [← Nat.choose_symm (by omega), hnk, Nat.choose_one_right]
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      have hbase : ((n : ℝ) - 1) / (n : ℝ) = 1 - (n : ℝ)⁻¹ := by
        field_simp
      have hpow_eq : (((n - 1 : ℕ) : ℝ) * ((n - (n - 1) : ℕ) : ℝ) / (n : ℝ)) *
          (((n.choose (n - 1) : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) ^ (n - 1) *
            ((n - (n - 1) : ℕ) : ℝ) ^ (n - (n - 1)) / (n : ℝ) ^ n) ^ 2 =
          (1 - (n : ℝ)⁻¹) ^ (2 * n - 1) := by
        rw [hnk, hchoose, hsub, ← hbase]
        have h2n : 2 * n - 1 = 1 + 2 * (n - 1) := by omega
        rw [h2n, pow_add, pow_one, mul_comm 2 (n - 1), pow_mul]
        have hpow_n : (n : ℝ) ^ n = (n : ℝ) * (n : ℝ) ^ (n - 1) := by
          have hnm : n - 1 + 1 = n := by omega
          calc
            (n : ℝ) ^ n = (n : ℝ) ^ (n - 1 + 1) := by rw [hnm]
            _ = (n : ℝ) * (n : ℝ) ^ (n - 1) := by rw [pow_succ, mul_comm]
        rw [hpow_n]
        simp_rw [div_pow]
        simp only [Nat.cast_one, mul_one, pow_one]
        field_simp [hn0]
      rw [hpow_eq]
      exact one_sub_inv_pow_ge_one_eighth hn
    · -- Interior case: `2 ≤ k` and `2 ≤ n - k`.
      have hk2 : 2 ≤ k := by omega
      have hnk2 : 2 ≤ n - k := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
        have : 0 < n - k := by omega
        positivity
      -- Express the quantity in terms of `Stirling.stirlingSeq`.
      have hfac : ∀ m : ℕ, 0 < m →
          (m.factorial : ℝ) = Stirling.stirlingSeq m * Real.sqrt (2 * m) *
            ((m : ℝ) / Real.exp 1) ^ m := by
        intro m hm
        unfold Stirling.stirlingSeq
        have hden : Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m ≠ 0 := by
          have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
          positivity
        field_simp [hden]
      have hchoose_eq : ((n.choose k : ℕ) : ℝ) =
          (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial hk_le_n
        have hcast : ((n.choose k : ℕ) : ℝ) * ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) =
            (n.factorial : ℝ) := by
          exact_mod_cast (by linarith [hnat] : n.choose k * (k.factorial * (n - k).factorial) =
            n.factorial)
        have hden : (k.factorial : ℝ) * ((n - k).factorial : ℝ) ≠ 0 := by positivity
        exact eq_div_of_mul_eq hden hcast
      have hst_n := Stirling.sqrt_pi_le_stirlingSeq (by omega : n ≠ 0)
      have hst_k : Stirling.stirlingSeq k ≤ Stirling.stirlingSeq 2 := by
        have hk' : 1 ≤ k - 1 := by omega
        have := Stirling.stirlingSeq'_antitone hk'
        simpa [Function.comp_apply, show k - 1 + 1 = k by omega] using this
      have hst_nk : Stirling.stirlingSeq (n - k) ≤ Stirling.stirlingSeq 2 := by
        have hnk' : 1 ≤ n - k - 1 := by omega
        have := Stirling.stirlingSeq'_antitone hnk'
        simpa [Function.comp_apply, show n - k - 1 + 1 = n - k by omega] using this
      have hst_k_pos : 0 < Stirling.stirlingSeq k := by
        have := Stirling.stirlingSeq'_pos (k - 1)
        simpa [show k - 1 + 1 = k by omega] using this
      have hst_nk_pos : 0 < Stirling.stirlingSeq (n - k) := by
        have := Stirling.stirlingSeq'_pos (n - k - 1)
        simpa [show n - k - 1 + 1 = n - k by omega] using this
      have hst2_eq : Stirling.stirlingSeq 2 = (Real.exp 1) ^ 2 / 4 := by
        unfold Stirling.stirlingSeq
        have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have hexp2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num
        norm_num [Nat.factorial]
        rw [hsqrt4, hexp2, div_pow]
        have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
        field_simp [he]
        ring
      have hident : ((k : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ)) *
          (((n.choose k : ℕ) : ℝ) * (k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k) /
            (n : ℝ) ^ n) ^ 2 =
          (1 / 2) * (Stirling.stirlingSeq n /
            (Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k))) ^ 2 := by
        rw [hchoose_eq, hfac n (by omega), hfac k (by omega), hfac (n - k) (by omega)]
        have hexp_eq : Real.exp 1 ^ k * Real.exp 1 ^ (n - k) = Real.exp 1 ^ n := by
          rw [← pow_add, Nat.add_sub_of_le hk_le_n]
        have hsq_n : Real.sqrt (2 * (n : ℝ)) ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt (by positivity)
        have hsq_k : Real.sqrt (2 * (k : ℝ)) ^ 2 = 2 * (k : ℝ) := Real.sq_sqrt (by positivity)
        have hsq_nk : Real.sqrt (2 * ((n - k : ℕ) : ℝ)) ^ 2 = 2 * ((n - k : ℕ) : ℝ) :=
          Real.sq_sqrt (by positivity)
        have hpow_ne : ∀ (a : ℝ) (m : ℕ), 0 < a → a ^ m ≠ 0 := fun a m ha ↦ pow_ne_zero m ha.ne'
        have h1 :
            ((Stirling.stirlingSeq n * Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) /
                ((Stirling.stirlingSeq k * Real.sqrt (2 * (k : ℝ)) *
                    ((k : ℝ) / Real.exp 1) ^ k) *
                  (Stirling.stirlingSeq (n - k) * Real.sqrt (2 * ((n - k : ℕ) : ℝ)) *
                    (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))) *
                (k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k) / (n : ℝ) ^ n) ^ 2 =
            ((Stirling.stirlingSeq n /
                (Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k))) ^ 2) *
              ((2 * (n : ℝ)) / ((2 * (k : ℝ)) * (2 * ((n - k : ℕ) : ℝ)))) := by
          simp only [div_pow, mul_pow, hsq_n, hsq_k, hsq_nk]
          have hpow_exp : ((Real.exp 1) ^ n) ^ 2 =
              ((Real.exp 1) ^ k) ^ 2 * ((Real.exp 1) ^ (n - k)) ^ 2 := by
            rw [← mul_pow, hexp_eq]
          field_simp [hpow_ne (Real.exp 1) n (Real.exp_pos 1),
            hpow_ne (Real.exp 1) k (Real.exp_pos 1),
            hpow_ne (Real.exp 1) (n - k) (Real.exp_pos 1),
            hpow_ne (n : ℝ) n hn_pos, hpow_ne (k : ℝ) k hk_pos,
            hpow_ne ((n - k : ℕ) : ℝ) (n - k) hnk_pos,
            hst_k_pos.ne', hst_nk_pos.ne', hn_pos.ne', hk_pos.ne', hnk_pos.ne']
          rw [hpow_exp]
          ring
        rw [h1]
        field_simp [hn_pos.ne', hk_pos.ne', hnk_pos.ne']
      rw [hident]
      have hratio : Real.sqrt Real.pi / (Stirling.stirlingSeq 2) ^ 2 ≤
          Stirling.stirlingSeq n / (Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k)) := by
        have hden : Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k) ≤
            (Stirling.stirlingSeq 2) ^ 2 := by
          rw [sq]
          exact mul_le_mul hst_k hst_nk hst_nk_pos.le (hst_k_pos.le.trans hst_k)
        calc
          Real.sqrt Real.pi / (Stirling.stirlingSeq 2) ^ 2
            ≤ Stirling.stirlingSeq n / (Stirling.stirlingSeq 2) ^ 2 :=
              div_le_div_of_nonneg_right hst_n (sq_nonneg _)
          _ ≤ Stirling.stirlingSeq n /
                (Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k)) :=
              div_le_div_of_nonneg_left (le_trans (Real.sqrt_nonneg _) hst_n)
                (mul_pos hst_k_pos hst_nk_pos) hden
      have hsq_ge : (Real.sqrt Real.pi / (Stirling.stirlingSeq 2) ^ 2) ^ 2 ≤
          (Stirling.stirlingSeq n / (Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hratio 2
      have hnum : (1 : ℝ) / 8 ≤
          (1 / 2) * (Real.sqrt Real.pi / (Stirling.stirlingSeq 2) ^ 2) ^ 2 := by
        rw [hst2_eq, div_pow, Real.sq_sqrt Real.pi_pos.le]
        have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
        have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
        have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
        have he4_lt : ((Real.exp 1) ^ 2 / 4) ^ 4 < 12 := by
          have h2 : (Real.exp 1) ^ 2 < 2.72 ^ 2 :=
            pow_lt_pow_left₀ (by linarith) he_pos.le (by norm_num)
          have hdiv : (Real.exp 1) ^ 2 / 4 < 1.85 := by linarith
          have h4 : ((Real.exp 1) ^ 2 / 4) ^ 4 < 1.85 ^ 4 :=
            pow_lt_pow_left₀ hdiv (by positivity) (by norm_num)
          linarith [show (1.85 : ℝ) ^ 4 < 12 by norm_num]
        rw [show (((Real.exp 1) ^ 2 / 4) ^ 2) ^ 2 = ((Real.exp 1) ^ 2 / 4) ^ 4 by ring]
        have h1 : (1 : ℝ) / 4 ≤ Real.pi / ((Real.exp 1) ^ 2 / 4) ^ 4 := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          linarith
        linarith
      linarith

/-- **Claim `cla:binom-pro-bound`** (Berend–Kontorovich 2013, `main.tex` lines 1026–1032):
For `Z ~ Bin(n, p)` with `n ≥ 2` and `p ∈ [1/n, 1 - 1/n]`,
`\E[|Z - \E Z|] ≥ \std(Z) / √2`. -/
theorem binomial_mad_ge_std_div_sqrt_two {n : ℕ} (hn : 2 ≤ n) {p : unitInterval}
    (hp_lo : (1 : ℝ) / n ≤ (p : ℝ)) (hp_hi : (p : ℝ) ≤ 1 - (1 : ℝ) / n) :
    Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) / Real.sqrt 2 ≤
      ∫ j, |(j : ℝ) - (n : ℝ) * (p : ℝ)| ∂binomial n p := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le (by positivity) hp_lo
  have h1p_pos : (0 : ℝ) < 1 - (p : ℝ) := by
    have : (0 : ℝ) < (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
    linarith
  let k : ℕ := min m ⌊((m + 1 : ℕ) : ℝ) * (p : ℝ)⌋₊
  have hk_le_m : k ≤ m := min_le_left _ _
  have hk_ge1 : 1 ≤ k := by
    refine le_min hm1 ?_
    rw [Nat.le_floor_iff (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hp_lo (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ))
    have h1 : ((m + 1 : ℕ) : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) = 1 := by
      have : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    rw [h1] at hmul
    exact_mod_cast hmul
  have hk_lo : (k : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (p : ℝ) := by
    have h1 : (k : ℝ) ≤ (⌊((m + 1 : ℕ) : ℝ) * (p : ℝ)⌋₊ : ℝ) := by
      exact_mod_cast min_le_right m _
    exact h1.trans (Nat.floor_le (by positivity))
  have hk_hi : ((m + 1 : ℕ) : ℝ) * (p : ℝ) ≤ (k : ℝ) + 1 := by
    by_cases hfl : ⌊((m + 1 : ℕ) : ℝ) * (p : ℝ)⌋₊ ≤ m
    · have hk_eq : k = ⌊((m + 1 : ℕ) : ℝ) * (p : ℝ)⌋₊ := min_eq_right hfl
      rw [hk_eq]
      exact (Nat.lt_floor_add_one _).le
    · have hk_eq : k = m := min_eq_left (Nat.le_of_not_ge hfl)
      rw [hk_eq]
      have hmul := mul_le_mul_of_nonneg_left hp_hi (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ))
      have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hrhs : ((m + 1 : ℕ) : ℝ) * (1 - 1 / ((m + 1 : ℕ) : ℝ)) = (m : ℝ) := by
        field_simp [hne]; push_cast; ring
      linarith
  rw [binomial_mad_eq_deMoivre hk_le_m hk_lo hk_hi]
  -- Reduce to squaring both sides.
  have hRHS_nonneg : 0 ≤ 2 * ((m + 1 : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ)) *
      ((m.choose k : ℕ) : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) := by
    positivity
  have hLHS_nonneg : 0 ≤ Real.sqrt (((m + 1 : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ))) / Real.sqrt 2 :=
    by positivity
  rw [← Real.sqrt_sq hLHS_nonneg, ← Real.sqrt_sq hRHS_nonneg]
  apply Real.sqrt_le_sqrt
  rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
  -- By strict concavity of `log`, `q ↦ q^{2k+1} (1-q)^{2(m-k)+1}` attains its minimum on
  -- `[k/(m+1), (k+1)/(m+1)]` at an endpoint.
  have hconc : ∀ a b : ℝ, 0 < a → 0 < b →
      ∀ u v x : ℝ, 0 < u → u < 1 → 0 < v → v < 1 → u ≤ x → x ≤ v →
        min (u ^ a * (1 - u) ^ b) (v ^ a * (1 - v) ^ b) ≤ x ^ a * (1 - x) ^ b := by
    intro a b ha hb u v x hu0 hu1 hv0 hv1 hux hxv
    by_cases huv : u = v
    · have hxu : x = u := le_antisymm (huv ▸ hxv) hux
      subst hxu; exact min_le_left _ _
    have huv_lt : u < v := lt_of_le_of_ne (hux.trans hxv) huv
    let t : ℝ := (x - u) / (v - u)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hux) (sub_pos.2 huv_lt).le
    have ht1 : t ≤ 1 := (div_le_one (sub_pos.2 huv_lt)).2 (by linarith)
    have hx_eq : x = (1 - t) * u + t * v := by
      dsimp [t]; field_simp [(sub_pos.2 huv_lt).ne']; ring
    have h1x_eq : 1 - x = (1 - t) * (1 - u) + t * (1 - v) := by linarith
    have hx0 : 0 < x := lt_of_lt_of_le hu0 hux
    have h1x0 : 0 < 1 - x := by linarith
    have hlog1 : (1 - t) * Real.log u + t * Real.log v ≤ Real.log x := by
      rw [hx_eq]
      exact strictConcaveOn_log_Ioi.concaveOn.2 hu0 hv0 (sub_nonneg.2 ht1) ht0 (by ring)
    have hlog2 : (1 - t) * Real.log (1 - u) + t * Real.log (1 - v) ≤ Real.log (1 - x) := by
      rw [h1x_eq]
      exact strictConcaveOn_log_Ioi.concaveOn.2 (sub_pos.2 hu1) (sub_pos.2 hv1)
        (sub_nonneg.2 ht1) ht0 (by ring)
    have hlog_comb :
        (1 - t) * (a * Real.log u + b * Real.log (1 - u)) +
          t * (a * Real.log v + b * Real.log (1 - v)) ≤
        a * Real.log x + b * Real.log (1 - x) := by
      nlinarith
    have hmin_log : min (a * Real.log u + b * Real.log (1 - u))
        (a * Real.log v + b * Real.log (1 - v)) ≤ a * Real.log x + b * Real.log (1 - x) := by
      have h1 := mul_le_mul_of_nonneg_left
        (min_le_left (a * Real.log u + b * Real.log (1 - u))
          (a * Real.log v + b * Real.log (1 - v))) (sub_nonneg.2 ht1)
      have h2 := mul_le_mul_of_nonneg_left
        (min_le_right (a * Real.log u + b * Real.log (1 - u))
          (a * Real.log v + b * Real.log (1 - v))) ht0
      linarith
    have hexp_eval : ∀ w : ℝ, 0 < w → w < 1 →
        Real.exp (a * Real.log w + b * Real.log (1 - w)) = w ^ a * (1 - w) ^ b := by
      intro w hw0 hw1
      rw [Real.exp_add, mul_comm a, mul_comm b, ← Real.rpow_def_of_pos hw0,
        ← Real.rpow_def_of_pos (sub_pos.2 hw1)]
    have hmon := Real.exp_le_exp.2 hmin_log
    rw [hexp_eval x hx0 (by linarith)] at hmon
    rcases le_total (a * Real.log u + b * Real.log (1 - u))
      (a * Real.log v + b * Real.log (1 - v)) with hle | hle
    · rw [min_eq_left hle, hexp_eval u hu0 hu1] at hmon
      exact le_trans (min_le_left _ _) hmon
    · rw [min_eq_right hle, hexp_eval v hv0 hv1] at hmon
      exact le_trans (min_le_right _ _) hmon
  -- Handle `k = m` directly (in which case `p = m / (m + 1)`), otherwise apply `hconc`.
  have hden_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hgoal_equiv : (1 : ℝ) / 8 ≤
      ((m + 1 : ℕ) : ℝ) * ((m.choose k : ℕ) : ℝ) ^ 2 *
        ((p : ℝ) ^ (2 * k + 1) * (1 - (p : ℝ)) ^ (2 * (m - k) + 1)) := by
    have hstep_end : ∀ j : ℕ, 1 ≤ j → j ≤ m →
        (1 : ℝ) / 8 ≤
          ((m + 1 : ℕ) : ℝ) * ((m.choose j : ℕ) : ℝ) ^ 2 *
            (((j : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (2 * j + 1) *
              (1 - (j : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (2 * (m - j) + 1)) := by
      intro j hj1 hjm
      have hbe := berend_endpoint_ge (n := m + 1) (k := j) (by omega) hj1 (by omega)
      have hchoose_rel : ((m.choose j : ℕ) : ℝ) =
          (((m + 1 - j : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * (((m + 1).choose j : ℕ) : ℝ) := by
        have hnat2 : (m + 1) * m.choose j = (m + 1 - j) * (m + 1).choose j := by
          have h1 := Nat.add_one_mul_choose_eq m (m - j)
          rw [Nat.choose_symm hjm] at h1
          have h2 : m - j + 1 = m + 1 - j := by omega
          have h3 : (m + 1).choose (m + 1 - j) = (m + 1).choose j :=
            Nat.choose_symm (by omega : j ≤ m + 1)
          rw [h2, h3] at h1
          linarith
        have hcast : ((m + 1 : ℕ) : ℝ) * ((m.choose j : ℕ) : ℝ) =
            ((m + 1 - j : ℕ) : ℝ) * (((m + 1).choose j : ℕ) : ℝ) := by exact_mod_cast hnat2
        field_simp [hden_pos.ne']
        linarith
      have h1sub : 1 - (j : ℝ) / ((m + 1 : ℕ) : ℝ) =
          ((m + 1 - j : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : j ≤ m + 1)]
        field_simp [hden_pos.ne']
      rw [h1sub, hchoose_rel]
      have hpow_eq :
          ((m + 1 : ℕ) : ℝ) *
              (((m + 1 - j : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) * (((m + 1).choose j : ℕ) : ℝ)) ^ 2 *
              (((j : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (2 * j + 1) *
                (((m + 1 - j : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (2 * (m - j) + 1)) =
            ((j : ℝ) * ((m + 1 - j : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
              ((((m + 1).choose j : ℕ) : ℝ) * (j : ℝ) ^ j *
                ((m + 1 - j : ℕ) : ℝ) ^ (m + 1 - j) / ((m + 1 : ℕ) : ℝ) ^ (m + 1)) ^ 2 := by
        have hmj : m + 1 - j = (m - j) + 1 := by omega
        simp_rw [div_pow, mul_pow, ← pow_mul]
        rw [hmj]
        have hpow_j : (j : ℝ) ^ (2 * j + 1) = (j : ℝ) * (j : ℝ) ^ (j * 2) := by
          rw [pow_succ', show j * 2 = 2 * j by omega]
        have hpow_mj : ((m - j + 1 : ℕ) : ℝ) * ((m - j + 1 : ℕ) : ℝ) ^ (2 * (m - j) + 1) =
            ((m - j + 1 : ℕ) : ℝ) ^ ((m - j + 1) * 2) := by
          rw [← pow_succ', show 2 * (m - j) + 1 + 1 = (m - j + 1) * 2 by omega]
        have hpow_n : ((m + 1 : ℕ) : ℝ) ^ ((m + 1) * 2) =
            ((m + 1 : ℕ) : ℝ) ^ (2 * j + 1) * ((m + 1 : ℕ) : ℝ) ^ (2 * (m - j) + 1) := by
          rw [← pow_add]
          congr 1
          omega
        field_simp [hden_pos.ne']
        calc
          ((m - j + 1 : ℕ) : ℝ) * (((m + 1).choose j : ℕ) : ℝ) ^ 2 * (j : ℝ) ^ (2 * j + 1) *
              ((m - j + 1 : ℕ) : ℝ) ^ (2 * (m - j) + 1) * ((m + 1 : ℕ) : ℝ) ^ ((m + 1) * 2)
            = (((m + 1).choose j : ℕ) : ℝ) ^ 2 * (j : ℝ) ^ (2 * j + 1) *
                (((m - j + 1 : ℕ) : ℝ) * ((m - j + 1 : ℕ) : ℝ) ^ (2 * (m - j) + 1)) *
                ((m + 1 : ℕ) : ℝ) ^ ((m + 1) * 2) := by ring
          _ = (((m + 1).choose j : ℕ) : ℝ) ^ 2 * ((j : ℝ) * (j : ℝ) ^ (j * 2)) *
                ((m - j + 1 : ℕ) : ℝ) ^ ((m - j + 1) * 2) *
                (((m + 1 : ℕ) : ℝ) ^ (2 * j + 1) * ((m + 1 : ℕ) : ℝ) ^ (2 * (m - j) + 1)) := by
              rw [hpow_j, hpow_mj, hpow_n]
          _ = (((m + 1).choose j : ℕ) : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ (2 * j + 1) *
                ((m + 1 : ℕ) : ℝ) ^ (2 * (m - j) + 1) * (j : ℝ) * (j : ℝ) ^ (j * 2) *
                ((m - j + 1 : ℕ) : ℝ) ^ ((m - j + 1) * 2) := by ring
      rw [hpow_eq]
      exact hbe
    by_cases hkm : k = m
    · have hp_eq : (p : ℝ) = (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        have h1 : (m : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by
          rw [div_le_iff₀ hden_pos]; rw [hkm] at hk_lo; linarith
        have h2 : (p : ℝ) ≤ (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
          have : 1 - (1 : ℝ) / ((m + 1 : ℕ) : ℝ) = (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
            field_simp [hden_pos.ne']; push_cast; ring
          linarith
        exact le_antisymm h2 h1
      rw [hkm, hp_eq]
      exact hstep_end m hm1 le_rfl
    · have hklt : k < m := lt_of_le_of_ne hk_le_m hkm
      let u : ℝ := (k : ℝ) / ((m + 1 : ℕ) : ℝ)
      let v : ℝ := ((k + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)
      have hu0 : 0 < u := by positivity
      have hu1 : u < 1 := (div_lt_one hden_pos).2 (by exact_mod_cast (by omega : k < m + 1))
      have hv0 : 0 < v := by positivity
      have hv1 : v < 1 := (div_lt_one hden_pos).2 (by exact_mod_cast (by omega : k + 1 < m + 1))
      have hup : u ≤ (p : ℝ) := (div_le_iff₀ hden_pos).2 (by linarith)
      have hpv : (p : ℝ) ≤ v := (le_div_iff₀ hden_pos).2 (by
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [hcast]; linarith)
      have hmin := hconc ((2 * k + 1 : ℕ) : ℝ) ((2 * (m - k) + 1 : ℕ) : ℝ)
        (by positivity) (by positivity) u v (p : ℝ) hu0 hu1 hv0 hv1 hup hpv
      simp_rw [Real.rpow_natCast] at hmin
      have hleft : (1 : ℝ) / 8 ≤ ((m + 1 : ℕ) : ℝ) * ((m.choose k : ℕ) : ℝ) ^ 2 *
          (u ^ (2 * k + 1) * (1 - u) ^ (2 * (m - k) + 1)) :=
        hstep_end k hk_ge1 hk_le_m
      have hright : (1 : ℝ) / 8 ≤ ((m + 1 : ℕ) : ℝ) * ((m.choose k : ℕ) : ℝ) ^ 2 *
          (v ^ (2 * k + 1) * (1 - v) ^ (2 * (m - k) + 1)) := by
        have hj1 : 1 ≤ m - k := by omega
        have hjm : m - k ≤ m := Nat.sub_le m k
        have hsym := hstep_end (m - k) hj1 hjm
        have hch : m.choose (m - k) = m.choose k := Nat.choose_symm hk_le_m
        have h1v : 1 - v = ((m - k : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
          dsimp [v]
          rw [Nat.cast_sub hk_le_m]
          field_simp [hden_pos.ne']
          push_cast; ring
        have hv_eq : v = 1 - ((m - k : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by linarith
        have hmm : m - (m - k) = k := Nat.sub_sub_self hk_le_m
        rw [hch, hmm] at hsym
        rw [h1v, hv_eq, mul_comm ((1 - _) ^ _)]
        exact hsym
      have hmin_ge : (1 : ℝ) / 8 ≤
          ((m + 1 : ℕ) : ℝ) * ((m.choose k : ℕ) : ℝ) ^ 2 *
            min (u ^ (2 * k + 1) * (1 - u) ^ (2 * (m - k) + 1))
              (v ^ (2 * k + 1) * (1 - v) ^ (2 * (m - k) + 1)) := by
        rw [mul_min_of_nonneg _ _ (by positivity)]
        exact le_min hleft hright
      exact hmin_ge.trans (mul_le_mul_of_nonneg_left hmin (by positivity))
  -- Multiply both sides by `4 * (m + 1) * p * (1 - p)` to match the squared inequality.
  have hmul := mul_le_mul_of_nonneg_left hgoal_equiv
    (show (0 : ℝ) ≤ 4 * ((m + 1 : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ)) by positivity)
  have heq_r : 4 * ((m + 1 : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ)) *
      (((m + 1 : ℕ) : ℝ) * ((m.choose k : ℕ) : ℝ) ^ 2 *
        ((p : ℝ) ^ (2 * k + 1) * (1 - (p : ℝ)) ^ (2 * (m - k) + 1))) =
      (2 * ((m + 1 : ℕ) : ℝ) * (p : ℝ) * (1 - (p : ℝ)) *
        ((m.choose k : ℕ) : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k)) ^ 2 := by
    have hp1 : (p : ℝ) ^ (2 * k + 1) = (p : ℝ) * ((p : ℝ) ^ k) ^ 2 := by
      rw [pow_succ', ← pow_mul, mul_comm k 2]
    have hp2 : (1 - (p : ℝ)) ^ (2 * (m - k) + 1) =
        (1 - (p : ℝ)) * ((1 - (p : ℝ)) ^ (m - k)) ^ 2 := by
      rw [pow_succ', ← pow_mul, mul_comm (m - k) 2]
    rw [hp1, hp2]
    ring
  linarith

end BerendKontorovich

end Papers.arxiv_2510_20288
