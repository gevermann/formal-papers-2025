module

/- Source paper attribution (adapted work):
Title: Counting records in a random, non-uniform, permutation
Authors: Boris Pittel
Source: arXiv:2501.06905 (v1), https://arxiv.org/abs/2501.06905
Copyright: Copyright (c) 2025 Boris Pittel
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original author does not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2501_06905.Model

import PaperLib.Probability.Combinatorics.SchwartzJanson
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Harmonic.Bounds
import Papers.arxiv_2501_06905.UnmarkedUpper

/-!
# Marked Records Upper Bound and Worst-Case Maximality

Exact upper bound, identity-permutation maximality, and harmonic-tail asymptotics for the expected
number of marked left-to-right maxima $\mathbb{E}[\lambda_m(X)]$ and total left-to-right maxima
$\mathbb{E}[\lambda(X)]$ (`arXiv:2501.06905v1`, Section 2):

1. A uniform permutation minimum-position identity
   `Papers.arxiv_2501_06905.uniformMeasure_real_inv_min` showing that among any nonempty subset
   `S` of marked elements, a fixed `x₀ ∈ S` lands in the earliest position under `τ⁻¹` with
   probability `(|S|)⁻¹`.
2. The relaxed marked-record event `Papers.arxiv_2501_06905.firstAmongLargerEvent xbar ℓ`
   ("value `ℓ` is marked and appears before all other marked values `≥ ℓ`"), containing
   `markedValueRecordEvent xbar ℓ`, coinciding with it when `xbar = 1`, and having exact
   probability $(1 - (1 - p)^{n - \ell}) / (n - \ell)$.
3. Exact worst-case maximality: $\mathbb{E}[\lambda_m(X)] \le \sum_{j=1}^n (1 - (1 - p)^j)/j$
   for all $\bar X, p$, equality at $\bar X = \mathrm{id}$ and for
   $\max_{\bar X} \mathbb{E}[\lambda_m(X)]$, and strict inequality for $\bar X \ne \mathrm{id}$
   when $0 < p < 1$.
4. Pittel's logarithmic bound $\sum_{j=1}^n (1 - (1 - p)^j)/j \le \log(n p e^2)$ for $n p \ge 1$
   and Corollary 1: $\max_{\bar X} \mathbb{E}[\lambda(X)] = O((1 - p)\sqrt{n/p})$.

## Main declarations

- `Papers.arxiv_2501_06905.uniformMeasure_real_inv_min`: minimum-position probability under
  `Equiv.Perm.uniformMeasure`.
- `Papers.arxiv_2501_06905.firstAmongLargerEvent`,
  `Papers.arxiv_2501_06905.firstAmongLargerEvent_def`,
  `Papers.arxiv_2501_06905.mem_firstAmongLargerEvent_iff`,
  `Papers.arxiv_2501_06905.markedValueRecordEvent_subset_firstAmongLargerEvent`,
  `Papers.arxiv_2501_06905.markedValueRecordEvent_one_eq_firstAmongLargerEvent`,
  `Papers.arxiv_2501_06905.probReal_firstAmongLargerEvent`: relaxed marked-record event and its
  exact probability.
- `Papers.arxiv_2501_06905.expectedMarkedRecords_le_sum`,
  `Papers.arxiv_2501_06905.expectedMarkedRecords_one_eq_sum`,
  `Papers.arxiv_2501_06905.maxExpectedMarkedRecords_eq_sum`,
  `Papers.arxiv_2501_06905.expectedMarkedRecords_eq_sum_iff`: worst-case bound and
  characterization of maximality.
- `Papers.arxiv_2501_06905.sum_one_sub_pow_div_le_log`,
  `Papers.arxiv_2501_06905.sum_one_sub_pow_div_isBigO`,
  `Papers.arxiv_2501_06905.maxExpectedMarkedRecords_isBigO`,
  `Papers.arxiv_2501_06905.maxExpectedMarkedRecords_isBigO_of_tendsto`,
  `Papers.arxiv_2501_06905.maxExpectedRecords_isBigO`,
  `Papers.arxiv_2501_06905.corollary1_maxExpectedRecords_isBigO`: harmonic-tail logarithmic bound,
  marked-record big-O bound, and Corollary 1.

## Source correspondence

`main.tex` (`arXiv:2501.06905v1`), Section 2:
- `\label{thm2}` (lines 312–317): `Papers.arxiv_2501_06905.expectedMarkedRecords_le_sum`,
  `Papers.arxiv_2501_06905.expectedMarkedRecords_one_eq_sum`,
  `Papers.arxiv_2501_06905.maxExpectedMarkedRecords_eq_sum`,
  `Papers.arxiv_2501_06905.expectedMarkedRecords_eq_sum_iff`.
- `\label{cor1}` (lines 395–411):
  `Papers.arxiv_2501_06905.sum_one_sub_pow_div_le_log`,
  `Papers.arxiv_2501_06905.sum_one_sub_pow_div_isBigO`,
  `Papers.arxiv_2501_06905.maxExpectedMarkedRecords_isBigO`,
  `Papers.arxiv_2501_06905.maxExpectedMarkedRecords_isBigO_of_tendsto`,
  `Papers.arxiv_2501_06905.maxExpectedRecords_isBigO`,
  `Papers.arxiv_2501_06905.corollary1_maxExpectedRecords_isBigO`.

## Formalization Notes

In `\label{thm2}`, the strict-maximality characterization
$\mathbb{E}[\lambda_m(X)] = \sum_{j=1}^n (1 - (1 - p)^j)/j \iff \bar X = \mathrm{id}$ holds for
$0 < p < 1$; at the boundary values $p = 0$ and $p = 1$, equality holds for every permutation
$\bar X$ (including $\bar X \ne \mathrm{id}$ when $n \ge 2$).
-/

@[expose] public section

namespace Papers.arxiv_2501_06905

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Finset Topology

section UniformMinPosition

private lemma swap_mem_of_mem_of_mem {M : Type*} [DecidableEq M] {S : Finset M}
    {x₀ z y : M} (hx₀ : x₀ ∈ S) (hz : z ∈ S) (hy : y ∈ S) :
    Equiv.swap x₀ z y ∈ S := by
  by_cases hy0 : y = x₀
  · simpa [hy0] using hz
  · by_cases hyz : y = z
    · simpa [hyz] using hx₀
    · simpa [Equiv.swap_apply_of_ne_of_ne hy0 hyz] using hy

/-- Under `Equiv.Perm.uniformMeasure` on a finite type `M`, for an injective map `f : M → Fin n`
and a subset `S : Finset M` with `x₀ ∈ S`, the probability that `x₀` is placed earliest among `S`
by `τ⁻¹` (with respect to `f`) equals `(#S : ℝ)⁻¹`. -/
theorem uniformMeasure_real_inv_min {M : Type*} {n : ℕ}
    {f : M → Fin n} (hf : Function.Injective f) (S : Finset M) {x₀ : M} (hx₀ : x₀ ∈ S) :
    (@Equiv.Perm.uniformMeasure M ⊤).real
        {τ : Equiv.Perm M | ∀ x ∈ S, f (τ⁻¹ x₀) ≤ f (τ⁻¹ x)} =
      (#S : ℝ)⁻¹ := by
  classical
  let _ : Finite M := Finite.of_injective f hf
  let _ : Fintype M := Fintype.ofFinite M
  let _ : MeasurableSpace (Equiv.Perm M) := ⊤
  let _ : MeasurableSingletonClass (Equiv.Perm M) := ⟨fun _ ↦ trivial⟩
  let A : M → Set (Equiv.Perm M) := fun z ↦
    {τ : Equiv.Perm M | ∀ x ∈ S, f (τ⁻¹ z) ≤ f (τ⁻¹ x)}
  have hcover : (⋃ z ∈ S, A z) = Set.univ := by
    ext τ
    simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true]
    obtain ⟨z, hzS, hzmin⟩ := Finset.exists_min_image S (fun x ↦ f (τ⁻¹ x)) ⟨x₀, hx₀⟩
    exact ⟨z, hzS, hzmin⟩
  have hdj : (S : Set M).PairwiseDisjoint A := by
    intro z₁ hz₁ z₂ hz₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro τ h1 h2
    exact hne (τ⁻¹.injective (hf (le_antisymm (h1 z₂ hz₂) (h2 z₁ hz₁))))
  have hmeas_eq (z : M) (hz : z ∈ S) :
      (Equiv.Perm.uniformMeasure M).real (A z) =
        (Equiv.Perm.uniformMeasure M).real (A x₀) := by
    have hpre : (fun τ : Equiv.Perm M ↦ Equiv.swap x₀ z * τ) ⁻¹' A z = A x₀ := by
      ext τ
      simp only [Set.mem_preimage, A, Set.mem_ofPred_eq, mul_inv_rev, Equiv.swap_inv,
        Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      refine ⟨fun h y hy ↦ ?_, fun h x hx ↦ ?_⟩
      · have h' := h (Equiv.swap x₀ z y) (swap_mem_of_mem_of_mem hx₀ hz hy)
        have hsw : Equiv.swap x₀ z (Equiv.swap x₀ z y) = y := by
          by_cases h1 : y = x₀ <;> by_cases h2 : y = z <;> simp [h1, h2]
        rwa [hsw] at h'
      · exact h (Equiv.swap x₀ z x) (swap_mem_of_mem_of_mem hx₀ hz hx)
    have hmap : (Equiv.Perm.uniformMeasure M).map (Equiv.swap x₀ z * ·) =
        Equiv.Perm.uniformMeasure M :=
      Equiv.Perm.map_mulLeft_uniformMeasure (Equiv.swap x₀ z)
    rw [← hpre, ← map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete, hmap]
  have hsum1 : (Equiv.Perm.uniformMeasure M).real Set.univ = 1 := probReal_univ
  rw [← hcover, measureReal_biUnion_finset hdj (fun _ _ ↦ MeasurableSet.of_discrete)] at hsum1
  have hsum_const : ∑ z ∈ S, (Equiv.Perm.uniformMeasure M).real (A z) =
      (#S : ℝ) * (Equiv.Perm.uniformMeasure M).real (A x₀) := by
    rw [Finset.sum_congr rfl hmeas_eq, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_const] at hsum1
  exact eq_inv_of_mul_eq_one_right hsum1

end UniformMinPosition

section FirstAmongLarger

private lemma ofSubtype_inv_apply_of_mem {n : ℕ} {M : Finset (Fin n)}
    (τ : Equiv.Perm {i : Fin n // i ∈ M}) {x : Fin n} (hx : x ∈ M) :
    (Equiv.Perm.ofSubtype τ)⁻¹ x = (τ⁻¹ ⟨x, hx⟩).1 := by
  apply (Equiv.Perm.ofSubtype τ).injective
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply,
    Equiv.Perm.ofSubtype_apply_of_mem _ (τ⁻¹ ⟨x, hx⟩).2, ← Equiv.Perm.mul_apply, mul_inv_cancel,
    Equiv.Perm.one_apply]

/-- Event that `xbar⁻¹ ℓ` is marked and `ℓ` precedes every marked element of value at least `ℓ`
in `markedPermApply xbar ω`. -/
def firstAmongLargerEvent {n : ℕ} (xbar : Equiv.Perm (Fin n)) (ℓ : Fin n) :
    Set (MarkedPerm n) :=
  {ω : MarkedPerm n |
    xbar⁻¹ ℓ ∈ ω.marked ∧
      ∀ x ∈ ω.marked, ℓ ≤ xbar x →
        (Equiv.Perm.ofSubtype ω.perm)⁻¹ (xbar⁻¹ ℓ) ≤ (Equiv.Perm.ofSubtype ω.perm)⁻¹ x}

/-- Definitional unfolding of `Papers.arxiv_2501_06905.firstAmongLargerEvent`. -/
theorem firstAmongLargerEvent_def {n : ℕ} (xbar : Equiv.Perm (Fin n)) (ℓ : Fin n) :
    firstAmongLargerEvent xbar ℓ =
      {ω : MarkedPerm n |
        xbar⁻¹ ℓ ∈ ω.marked ∧
          ∀ x ∈ ω.marked, ℓ ≤ xbar x →
            (Equiv.Perm.ofSubtype ω.perm)⁻¹ (xbar⁻¹ ℓ) ≤ (Equiv.Perm.ofSubtype ω.perm)⁻¹ x} :=
  rfl

/-- Logical characterization of membership in `Papers.arxiv_2501_06905.firstAmongLargerEvent`. -/
@[simp, grind =]
theorem mem_firstAmongLargerEvent_iff {n : ℕ} (xbar : Equiv.Perm (Fin n)) (ℓ : Fin n)
    (ω : MarkedPerm n) :
    ω ∈ firstAmongLargerEvent xbar ℓ ↔
      xbar⁻¹ ℓ ∈ ω.marked ∧
        ∀ x ∈ ω.marked, ℓ ≤ xbar x →
          (Equiv.Perm.ofSubtype ω.perm)⁻¹ (xbar⁻¹ ℓ) ≤ (Equiv.Perm.ofSubtype ω.perm)⁻¹ x :=
  Iff.rfl

/-- Being a marked left-to-right maximum with value `ℓ` implies preceding all marked elements of
value at least `ℓ`. -/
theorem markedValueRecordEvent_subset_firstAmongLargerEvent {n : ℕ}
    (xbar : Equiv.Perm (Fin n)) (ℓ : Fin n) :
    markedValueRecordEvent xbar ℓ ⊆ firstAmongLargerEvent xbar ℓ := by
  intro ω hω
  rw [mem_markedValueRecordEvent_iff] at hω
  obtain ⟨k, hkM, hkℓ, hkmax⟩ := hω
  have hinv : (Equiv.Perm.ofSubtype ω.perm)⁻¹ (xbar⁻¹ ℓ) = k := by
    rw [← hkℓ, markedPermApply_def, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
      mul_assoc, inv_mul_cancel_left, inv_mul_cancel, Equiv.Perm.one_apply]
  have hxbarM : xbar⁻¹ ℓ ∈ ω.marked := by
    rw [← markedPermApply_symm_mem_marked_iff xbar ω ℓ]
    have hkinv : (markedPermApply xbar ω)⁻¹ ℓ = k :=
      (markedPermApply xbar ω).symm_apply_eq.mpr hkℓ.symm
    rwa [hkinv]
  rw [mem_firstAmongLargerEvent_iff]
  refine ⟨hxbarM, fun x _ hℓx ↦ ?_⟩
  rw [hinv]
  by_contra hlt
  rw [not_le] at hlt
  have hmaxlt := (isLTRMax_iff (markedPermApply xbar ω) k).mp hkmax
    ((Equiv.Perm.ofSubtype ω.perm)⁻¹ x) hlt
  have happly : markedPermApply xbar ω ((Equiv.Perm.ofSubtype ω.perm)⁻¹ x) = xbar x := by
    rw [markedPermApply_def, Equiv.Perm.mul_apply]
    congr 1
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  rw [happly, hkℓ] at hmaxlt
  exact not_lt_of_ge hℓx hmaxlt

/-- When `xbar = 1`, `markedValueRecordEvent 1 ℓ` coincides with `firstAmongLargerEvent 1 ℓ`. -/
theorem markedValueRecordEvent_one_eq_firstAmongLargerEvent {n : ℕ} (ℓ : Fin n) :
    markedValueRecordEvent (1 : Equiv.Perm (Fin n)) ℓ =
      firstAmongLargerEvent (1 : Equiv.Perm (Fin n)) ℓ := by
  refine Set.Subset.antisymm (markedValueRecordEvent_subset_firstAmongLargerEvent 1 ℓ) fun ω hω ↦ ?_
  rw [mem_firstAmongLargerEvent_iff] at hω
  obtain ⟨hℓM, hfirst⟩ := hω
  simp only [inv_one, Equiv.Perm.one_apply] at hℓM hfirst
  set τ : Equiv.Perm (Fin n) := Equiv.Perm.ofSubtype ω.perm
  set k : Fin n := τ⁻¹ ℓ
  have hkM : k ∈ ω.marked := by
    change (Equiv.Perm.ofSubtype ω.perm)⁻¹ ℓ ∈ ω.marked
    rw [ofSubtype_inv_apply_of_mem ω.perm hℓM]
    exact (ω.perm⁻¹ ⟨ℓ, hℓM⟩).2
  have hk_apply : markedPermApply 1 ω k = ℓ := by
    rw [markedPermApply_def, one_mul, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  have hmarked_lt : ∀ a ∈ ω.marked, a < k → τ a < ℓ := by
    intro a haM hak
    have hτaM : τ a ∈ ω.marked := by
      dsimp only [τ]
      rw [Equiv.Perm.ofSubtype_apply_of_mem ω.perm haM]
      exact (ω.perm ⟨a, haM⟩).2
    by_contra hle
    rw [not_lt] at hle
    have hkle : k ≤ τ⁻¹ (τ a) := hfirst (τ a) hτaM hle
    rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply] at hkle
    exact not_lt_of_ge hkle hak
  have hk_le_ℓ : k ≤ ℓ := by
    by_contra hlt
    rw [not_le] at hlt
    let A : Finset (Fin n) := ω.marked ∩ Finset.Iio k
    let B : Finset (Fin n) := ω.marked ∩ Finset.Iio ℓ
    have himg : A.image τ ⊆ B := by
      intro y hy
      obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_inter, Finset.mem_Iio] at haA ⊢
      have hτaM : τ a ∈ ω.marked := by
        dsimp only [τ]
        rw [Equiv.Perm.ofSubtype_apply_of_mem ω.perm haA.1]
        exact (ω.perm ⟨a, haA.1⟩).2
      exact ⟨hτaM, hmarked_lt a haA.1 haA.2⟩
    have hcard_le : #A ≤ #B := by
      rw [← Finset.card_image_of_injective A τ.injective]
      exact Finset.card_le_card himg
    have hssub : B ⊂ A := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ ?_⟩
      · intro x hx
        rw [Finset.mem_inter, Finset.mem_Iio] at hx ⊢
        exact ⟨hx.1, hx.2.trans hlt⟩
      · have hℓA : ℓ ∈ A := Finset.mem_inter.mpr ⟨hℓM, Finset.mem_Iio.mpr hlt⟩
        rw [← heq, Finset.mem_inter, Finset.mem_Iio] at hℓA
        exact lt_irrefl ℓ hℓA.2
    exact Nat.not_lt.mpr hcard_le (Finset.card_lt_card hssub)
  rw [mem_markedValueRecordEvent_iff]
  refine ⟨k, hkM, hk_apply, (isLTRMax_iff _ _).mpr fun j hjk ↦ ?_⟩
  rw [hk_apply]
  by_cases hj : j ∈ ω.marked
  · rw [markedPermApply_of_mem 1 hj, Equiv.Perm.one_apply]
    have hτj : τ j = (ω.perm ⟨j, hj⟩).1 := Equiv.Perm.ofSubtype_apply_of_mem ω.perm hj
    rw [← hτj]
    exact hmarked_lt j hj hjk
  · rw [markedPermApply_of_notMem 1 hj, Equiv.Perm.one_apply]
    exact lt_of_lt_of_le hjk hk_le_ℓ

private lemma integral_marked_eq_sum {n : ℕ} (p : unitInterval) (g : Finset (Fin n) → ℝ) :
    ∫ ω : MarkedPerm n, g ω.marked ∂markedPermMeasure n p =
      ∑ M : Finset (Fin n), (p : ℝ) ^ #M * (1 - (p : ℝ)) ^ (n - #M) * g M := by
  rw [integral_markedPermMeasure_fibers]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  congr 1
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_coe, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_mul]

/-- Exact probability of `firstAmongLargerEvent xbar ℓ` under `markedPermMeasure n p`. -/
theorem probReal_firstAmongLargerEvent {n : ℕ} (xbar : Equiv.Perm (Fin n)) (ℓ : Fin n)
    (p : unitInterval) :
    (markedPermMeasure n p).real (firstAmongLargerEvent xbar ℓ) =
      (1 - (1 - (p : ℝ)) ^ (n - (ℓ : ℕ))) / ((n - (ℓ : ℕ) : ℕ) : ℝ) := by
  set x₀ : Fin n := xbar⁻¹ ℓ
  let T : Finset (Fin n) := Finset.univ.filter (fun x : Fin n ↦ ℓ < xbar x)
  have hx₀_notMem : x₀ ∉ T := by
    simp [T, x₀]
  have hcardT : #T + 1 = n - (ℓ : ℕ) := by
    have himg : T.image xbar = Finset.Ioi ℓ := by
      ext v
      simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Ioi]
      exact ⟨fun ⟨x, hx, hv⟩ ↦ hv ▸ hx, fun hv ↦ ⟨xbar⁻¹ v, by simpa using hv, by simp⟩⟩
    rw [← Finset.card_image_of_injective T xbar.injective, himg, Fin.card_Ioi]
    omega
  have hfiber (M : Finset (Fin n)) :
      (@Equiv.Perm.uniformMeasure {i : Fin n // i ∈ M} ⊤).real
          {τ : Equiv.Perm {i : Fin n // i ∈ M} |
            (⟨M, τ⟩ : MarkedPerm n) ∈ firstAmongLargerEvent xbar ℓ} =
        if x₀ ∈ M then ((#(T ∩ M) : ℝ) + 1)⁻¹ else 0 := by
    split_ifs with hx₀M
    · let S : Finset {i : Fin n // i ∈ M} :=
        Finset.univ.filter (fun y : {i : Fin n // i ∈ M} ↦ ℓ ≤ xbar y.1)
      have hy₀ : (⟨x₀, hx₀M⟩ : {i : Fin n // i ∈ M}) ∈ S := by
        simp [S, x₀]
      have hset :
          {τ : Equiv.Perm {i : Fin n // i ∈ M} |
              (⟨M, τ⟩ : MarkedPerm n) ∈ firstAmongLargerEvent xbar ℓ} =
            {τ : Equiv.Perm {i : Fin n // i ∈ M} |
              ∀ y ∈ S, (τ⁻¹ ⟨x₀, hx₀M⟩).1 ≤ (τ⁻¹ y).1} := by
        ext τ
        rw [Set.mem_ofPred_eq, mem_firstAmongLargerEvent_iff]
        simp only [Set.mem_ofPred_eq, S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h y hy ↦ ?_, fun h ↦ ⟨hx₀M, fun x hxM hℓx ↦ ?_⟩⟩
        · rw [← ofSubtype_inv_apply_of_mem τ hx₀M, ← ofSubtype_inv_apply_of_mem τ y.2]
          exact h.2 y.1 y.2 hy
        · have hle := h ⟨x, hxM⟩ hℓx
          rwa [← ofSubtype_inv_apply_of_mem τ hx₀M, ← ofSubtype_inv_apply_of_mem τ hxM] at hle
      have hmin := uniformMeasure_real_inv_min Subtype.val_injective S hy₀
      have hcardS : #S = #(T ∩ M) + 1 := by
        have himgS : S.image Subtype.val = insert x₀ (T ∩ M) := by
          ext x
          simp only [S, T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_inter, Subtype.exists]
          constructor
          · rintro ⟨a, haM, hℓa, rfl⟩
            rcases eq_or_lt_of_le hℓa with heq | hlt
            · left; exact (xbar.symm_apply_eq.mpr heq).symm
            · right; exact ⟨hlt, haM⟩
          · rintro (rfl | ⟨hlt, haM⟩)
            · exact ⟨x₀, hx₀M, by simp [x₀], rfl⟩
            · exact ⟨x, haM, hlt.le, rfl⟩
        have hx₀_inter : x₀ ∉ T ∩ M := fun h ↦ hx₀_notMem (Finset.mem_inter.mp h).1
        rw [← Finset.card_image_of_injective S Subtype.val_injective, himgS,
          Finset.card_insert_of_notMem hx₀_inter]
      rw [hset, hmin, hcardS, Nat.cast_add, Nat.cast_one]
    · have hempty :
          {τ : Equiv.Perm {i : Fin n // i ∈ M} |
              (⟨M, τ⟩ : MarkedPerm n) ∈ firstAmongLargerEvent xbar ℓ} = ∅ := by
        ext τ
        simp only [Set.mem_ofPred_eq, mem_firstAmongLargerEvent_iff, Set.mem_empty_iff_false,
          iff_false]
        exact fun h ↦ hx₀M h.1
      rw [hempty, measureReal_empty]
  rw [probReal_markedPermMeasure_eq_sum_uniformMeasure]
  simp_rw [hfiber]
  rw [← integral_marked_eq_sum p (fun M ↦ if x₀ ∈ M then ((#(T ∩ M) : ℝ) + 1)⁻¹ else 0)]
  have herase : ∀ M : Finset (Fin n),
      ((#(T ∩ M.erase x₀) : ℝ) + 1)⁻¹ = ((#(T ∩ M) : ℝ) + 1)⁻¹ := by
    intro M
    have heq : T ∩ M.erase x₀ = T ∩ M := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun ⟨hT, _, hM⟩ ↦ ⟨hT, hM⟩, fun ⟨hT, hM⟩ ↦ ⟨hT, fun heq ↦ hx₀_notMem (heq ▸ hT), hM⟩⟩
    rw [heq]
  rw [integral_ite_mem_of_erase p x₀ (fun M ↦ ((#(T ∩ M) : ℝ) + 1)⁻¹) herase]
  by_cases hp : 0 < (p : ℝ)
  · rw [integral_inv_add_one_of_hasLaw_binomial (hasLaw_card_inter_markedPermMeasure n p T) hp,
      hcardT, ← Nat.cast_add_one, hcardT]
    have hp0 : (p : ℝ) ≠ 0 := hp.ne'
    have hden : ((n - (ℓ : ℕ) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hp0, hden]
  · have hp0 : (p : ℝ) = 0 := le_antisymm (not_lt.mp hp) p.2.1
    rw [hp0, zero_mul, sub_zero, one_pow, sub_self, zero_div]

end FirstAmongLarger

section Theorem2

private lemma sum_fin_eq_sum_Icc {n : ℕ} (g : ℕ → ℝ) :
    ∑ ℓ : Fin n, g (n - (ℓ : ℕ)) = ∑ j ∈ Finset.Icc 1 n, g j := by
  refine Finset.sum_bij (fun (ℓ : Fin n) _ ↦ n - (ℓ : ℕ)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro ℓ _
    exact Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le n (ℓ : ℕ)⟩
  · intro ℓ₁ _ ℓ₂ _ heq
    ext
    omega
  · intro j hj
    obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj
    refine ⟨⟨n - j, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp only
    omega

/-- Upper bound on expected marked left-to-right maxima: for every `n`, every initial
permutation `xbar`, and every `p : unitInterval`,
$\mathbb{E}[\lambda_m(X)] \le \sum_{j=1}^n (1 - (1 - p)^j) / j$. -/
theorem expectedMarkedRecords_le_sum {n : ℕ} (xbar : Equiv.Perm (Fin n)) (p : unitInterval) :
    expectedMarkedRecords xbar p ≤
      ∑ j ∈ Finset.Icc 1 n, (1 - (1 - (p : ℝ)) ^ j) / (j : ℝ) := by
  rw [expectedMarkedRecords_eq_sum_values,
    ← sum_fin_eq_sum_Icc (fun j ↦ (1 - (1 - (p : ℝ)) ^ j) / (j : ℝ))]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  rw [← probReal_firstAmongLargerEvent xbar ℓ p]
  exact measureReal_mono (markedValueRecordEvent_subset_firstAmongLargerEvent xbar ℓ)
    (measure_ne_top _ _)

/-- Exact identity-permutation formula: for every `n` and `p : unitInterval`, the identity
permutation achieves $\mathbb{E}[\lambda_m(X(\mathrm{id}))] = \sum_{j=1}^n (1 - (1 - p)^j) / j$. -/
theorem expectedMarkedRecords_one_eq_sum (n : ℕ) (p : unitInterval) :
    expectedMarkedRecords (1 : Equiv.Perm (Fin n)) p =
      ∑ j ∈ Finset.Icc 1 n, (1 - (1 - (p : ℝ)) ^ j) / (j : ℝ) := by
  rw [expectedMarkedRecords_eq_sum_values,
    ← sum_fin_eq_sum_Icc (fun j ↦ (1 - (1 - (p : ℝ)) ^ j) / (j : ℝ))]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [markedValueRecordEvent_one_eq_firstAmongLargerEvent, probReal_firstAmongLargerEvent]

/-- Worst-case formula for expected marked records: for every `n` and `p : unitInterval`,
$\max_{\bar X} \mathbb{E}[\lambda_m(X)] = \sum_{j=1}^n (1 - (1 - p)^j) / j$. -/
theorem maxExpectedMarkedRecords_eq_sum (n : ℕ) (p : unitInterval) :
    maxExpectedMarkedRecords n p =
      ∑ j ∈ Finset.Icc 1 n, (1 - (1 - (p : ℝ)) ^ j) / (j : ℝ) := by
  refine le_antisymm (maxExpectedMarkedRecords_le_of_forall fun xbar ↦
    expectedMarkedRecords_le_sum xbar p) ?_
  rw [← expectedMarkedRecords_one_eq_sum n p]
  exact expectedMarkedRecords_le_maxExpectedMarkedRecords 1 p

private lemma exists_inversion_of_ne_one {n : ℕ} {xbar : Equiv.Perm (Fin n)} (hxbar : xbar ≠ 1) :
    ∃ a b : Fin n, a < b ∧ xbar b < xbar a := by
  let D : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ xbar i ≠ i)
  have hDne : D.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hxbar
    refine Equiv.Perm.ext fun i ↦ ?_
    rw [Equiv.Perm.one_apply]
    by_contra hne
    have hi : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
    rw [h] at hi
    exact Finset.notMem_empty i hi
  let a : Fin n := D.min' hDne
  have haD : a ∈ D := Finset.min'_mem D hDne
  have hxa : xbar a ≠ a := (Finset.mem_filter.mp haD).2
  have hmin : ∀ j : Fin n, j < a → xbar j = j := by
    intro j hj
    by_contra hjne
    have hjD : j ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩
    exact not_lt_of_ge (Finset.min'_le D j hjD) hj
  let b : Fin n := xbar⁻¹ a
  have hba : xbar b = a := by simp [b]
  have hab : a < b := by
    rcases lt_trichotomy a b with h | h | h
    · exact h
    · exact False.elim (hxa (by rw [h, hba]; exact h))
    · have hxb : xbar b = b := hmin b h
      exact False.elim (lt_irrefl b (h.trans_eq (hba.symm.trans hxb)))
  have hax : a < xbar a := by
    rcases lt_trichotomy a (xbar a) with h | h | h
    · exact h
    · exact False.elim (hxa h.symm)
    · have hxxa : xbar (xbar a) = xbar a := hmin (xbar a) h
      exact False.elim (hxa (xbar.injective hxxa))
  refine ⟨a, b, hab, ?_⟩
  simpa [b] using hax

/-- For `0 < (p : ℝ)` and `(p : ℝ) < 1`, if `xbar ≠ 1`, then `expectedMarkedRecords xbar p` is
strictly below $\sum_{j=1}^n (1 - (1 - p)^j) / j$. -/
theorem expectedMarkedRecords_lt_sum_of_ne_one {n : ℕ} {xbar : Equiv.Perm (Fin n)}
    (hxbar : xbar ≠ 1) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    expectedMarkedRecords xbar p <
      ∑ j ∈ Finset.Icc 1 n, (1 - (1 - (p : ℝ)) ^ j) / (j : ℝ) := by
  obtain ⟨a, b, hab, hinv⟩ := exists_inversion_of_ne_one hxbar
  let ℓ : Fin n := xbar b
  let ω₀ : MarkedPerm n := ⟨{b}, 1⟩
  have hω₀_first : ω₀ ∈ firstAmongLargerEvent xbar ℓ := by
    rw [mem_firstAmongLargerEvent_iff]
    refine ⟨by simp [ℓ, ω₀], fun x hxM _ ↦ ?_⟩
    have hxb : x = b := Finset.mem_singleton.mp hxM
    simp [ℓ, hxb]
  have hω₀_not_rec : ω₀ ∉ markedValueRecordEvent xbar ℓ := by
    rw [mem_markedValueRecordEvent_iff]
    rintro ⟨k, hkM, hkℓ, hkmax⟩
    have hkb : k = b := Finset.mem_singleton.mp hkM
    subst hkb
    have hlt := (isLTRMax_iff _ _).mp hkmax a hab
    have ha_notMem : a ∉ ω₀.marked := by
      simp [ω₀, hab.ne]
    rw [markedPermApply_of_notMem xbar ha_notMem, hkℓ] at hlt
    exact not_lt_of_ge hinv.le hlt
  have hmass : 0 < (markedPermMeasure n p).real {ω₀} := by
    rw [markedPermMeasure_real_singleton]
    have h1p : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
    have hcard : #ω₀.marked = 1 := Finset.card_singleton b
    rw [hcard]
    positivity
  have hstrict_ℓ :
      (markedPermMeasure n p).real (markedValueRecordEvent xbar ℓ) <
        (markedPermMeasure n p).real (firstAmongLargerEvent xbar ℓ) := by
    have hsub : markedValueRecordEvent xbar ℓ ∪ {ω₀} ⊆ firstAmongLargerEvent xbar ℓ :=
      Set.union_subset (markedValueRecordEvent_subset_firstAmongLargerEvent xbar ℓ)
        (Set.singleton_subset_iff.mpr hω₀_first)
    have hdj : Disjoint (markedValueRecordEvent xbar ℓ) {ω₀} :=
      Set.disjoint_singleton_right.mpr hω₀_not_rec
    calc
      (markedPermMeasure n p).real (markedValueRecordEvent xbar ℓ)
          < (markedPermMeasure n p).real (markedValueRecordEvent xbar ℓ) +
              (markedPermMeasure n p).real {ω₀} := lt_add_of_pos_right _ hmass
      _ = (markedPermMeasure n p).real (markedValueRecordEvent xbar ℓ ∪ {ω₀}) :=
            (measureReal_union hdj MeasurableSet.of_discrete).symm
      _ ≤ (markedPermMeasure n p).real (firstAmongLargerEvent xbar ℓ) :=
            measureReal_mono hsub (measure_ne_top _ _)
  rw [expectedMarkedRecords_eq_sum_values,
    ← sum_fin_eq_sum_Icc (fun j ↦ (1 - (1 - (p : ℝ)) ^ j) / (j : ℝ))]
  refine Finset.sum_lt_sum (fun ℓ' _ ↦ ?_) ⟨ℓ, Finset.mem_univ ℓ, ?_⟩
  · rw [← probReal_firstAmongLargerEvent xbar ℓ' p]
    exact measureReal_mono (markedValueRecordEvent_subset_firstAmongLargerEvent xbar ℓ')
      (measure_ne_top _ _)
  · rwa [← probReal_firstAmongLargerEvent xbar ℓ p]

/-- Interior equality characterization: for `0 < (p : ℝ)` and `(p : ℝ) < 1`,
$\mathbb{E}[\lambda_m(X(\bar X))] = \sum_{j=1}^n (1 - (1 - p)^j) / j$ if and only if
$\bar X = \mathrm{id}$. -/
theorem expectedMarkedRecords_eq_sum_iff {n : ℕ} (xbar : Equiv.Perm (Fin n))
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    expectedMarkedRecords xbar p =
        ∑ j ∈ Finset.Icc 1 n, (1 - (1 - (p : ℝ)) ^ j) / (j : ℝ) ↔
      xbar = 1 := by
  refine ⟨fun heq ↦ ?_, fun h1 ↦ h1 ▸ expectedMarkedRecords_one_eq_sum n p⟩
  by_contra hne
  exact (expectedMarkedRecords_lt_sum_of_ne_one hne hp0 hp1).ne heq

end Theorem2

section HarmonicTailAndAsymptotics

/-- Pittel's harmonic-tail logarithmic bound: for `1 ≤ n`, `0 < (p : ℝ)`, and
`1 ≤ (n : ℝ) * (p : ℝ)`,
$\sum_{j=1}^n \frac{1 - (1 - p)^j}{j} \le \log(n p e^2)$. -/
theorem sum_one_sub_pow_div_le_log {n : ℕ} (hn : 1 ≤ n) {p : unitInterval} (hp : 0 < (p : ℝ))
    (hnp : 1 ≤ (n : ℝ) * (p : ℝ)) :
    ∑ j ∈ Finset.Icc 1 n, (1 - (1 - (p : ℝ)) ^ j) / (j : ℝ) ≤
      Real.log ((n : ℝ) * (p : ℝ) * Real.exp 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog_eq : Real.log ((n : ℝ) * (p : ℝ) * Real.exp 2) =
      Real.log (n : ℝ) + Real.log (p : ℝ) + 2 := by
    rw [Real.log_mul (mul_ne_zero hn_pos.ne' hp.ne') (Real.exp_pos 2).ne',
      Real.log_mul hn_pos.ne' hp.ne', Real.log_exp]
  rw [hlog_eq]
  have hharm : (harmonic n : ℝ) ≤ 1 + Real.log (n : ℝ) := harmonic_le_one_add_log n
  have hharm_sum : (harmonic n : ℝ) = ∑ j ∈ Finset.Icc 1 n, (j : ℝ)⁻¹ := by
    rw [harmonic_eq_sum_Icc]
    simp
  by_cases hp1 : (p : ℝ) = 1
  · have hsum_harm :
        ∑ j ∈ Finset.Icc 1 n, (1 - (1 - (p : ℝ)) ^ j) / (j : ℝ) = (harmonic n : ℝ) := by
      rw [hharm_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [hp1, sub_self, zero_pow (by omega), sub_zero, one_div]
    rw [hsum_harm, hp1, Real.log_one, add_zero]
    linarith
  · have hp_lt : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 hp1
    set q : ℝ := 1 - (p : ℝ)
    have hq0 : 0 < q := sub_pos.mpr hp_lt
    have hq1 : q < 1 := sub_lt_self 1 hp
    have hqabs : |q| < 1 := by rwa [abs_of_pos hq0]
    let f : ℕ → ℝ := fun k ↦ q ^ (k + 1) / ((k : ℝ) + 1)
    have hhasSum : HasSum f (-Real.log (p : ℝ)) := by
      simpa [f, q, sub_sub_cancel] using Real.hasSum_pow_div_log_of_abs_lt_one hqabs
    have hsplit_tsum := hhasSum.summable.sum_add_tsum_nat_add n
    rw [hhasSum.tsum_eq] at hsplit_tsum
    have hpart_eq : ∑ k ∈ Finset.range n, f k = ∑ j ∈ Finset.Icc 1 n, q ^ j / (j : ℝ) := by
      refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ (fun k _ ↦ ?_)
      · intro k hk
        exact Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Finset.mem_range.mp hk⟩
      · intro k₁ _ k₂ _ heq
        omega
      · intro j hj
        obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · dsimp only [f]
        push_cast
        rfl
    have htail_le : ∑' k : ℕ, f (k + n) ≤ 1 := by
      let g : ℕ → ℝ := fun k ↦ (q ^ (n + 1) / ((n : ℝ) + 1)) * q ^ k
      have hsumm_f : Summable (fun k : ℕ ↦ f (k + n)) :=
        (summable_nat_add_iff n).mpr hhasSum.summable
      have hsumm_g : Summable g := (summable_geometric_of_lt_one hq0.le hq1).mul_left _
      have hle_pt : ∀ k : ℕ, f (k + n) ≤ g k := fun k ↦ by
        dsimp only [f, g]
        have hpow : q ^ (k + n + 1) = q ^ (n + 1) * q ^ k := by
          rw [← pow_add]
          congr 1
          omega
        have hden : (n : ℝ) + 1 ≤ ((k + n : ℕ) : ℝ) + 1 := by
          push_cast
          linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
        rw [hpow, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      have htsum_le := hsumm_f.tsum_le_tsum hle_pt hsumm_g
      have htsum_g : ∑' k : ℕ, g k = q ^ (n + 1) / (((n : ℝ) + 1) * (p : ℝ)) := by
        simp only [g, tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1]
        have h1q : 1 - q = (p : ℝ) := by dsimp only [q]; ring
        rw [h1q]
        field_simp [hp.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]
      rw [htsum_g] at htsum_le
      have hq_pow : q ^ (n + 1) ≤ 1 := pow_le_one₀ hq0.le hq1.le
      have hden_ge : 1 ≤ ((n : ℝ) + 1) * (p : ℝ) := by nlinarith [hp.le]
      exact htsum_le.trans ((div_le_one (by positivity)).mpr (hq_pow.trans hden_ge))
    have hsum_rewr :
        ∑ j ∈ Finset.Icc 1 n, (1 - q ^ j) / (j : ℝ) =
          (harmonic n : ℝ) + Real.log (p : ℝ) + ∑' k : ℕ, f (k + n) := by
      have hsub :
          ∑ j ∈ Finset.Icc 1 n, (1 - q ^ j) / (j : ℝ) =
            (∑ j ∈ Finset.Icc 1 n, (j : ℝ)⁻¹) - ∑ j ∈ Finset.Icc 1 n, q ^ j / (j : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hsub, ← hharm_sum, ← hpart_eq]
      linarith [hsplit_tsum]
    rw [hsum_rewr]
    linarith

/-- Under `n * p n ≥ c > 0` and `1 - p n ≥ c * n ^ (-1/2) * log n` eventually, the harmonic-tail
sum $\sum_{j=1}^n (1 - (1 - p_n)^j) / j$ is $O((1 - p_n)\sqrt{n / p_n})$. -/
theorem sum_one_sub_pow_div_isBigO {p : ℕ → unitInterval} {c : ℝ} (hc : 0 < c)
    (hnp : ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ) * (p n : ℝ))
    (h1p : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ) ≤ 1 - (p n : ℝ)) :
    (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, (1 - (1 - (p n : ℝ)) ^ j) / (j : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (1 - (p n : ℝ)) * Real.sqrt ((n : ℝ) / (p n : ℝ))) := by
  have hexp1_le4 : Real.exp 1 ≤ 4 := by
    have hhalf : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      rw [← inv_inv (Real.exp (1 / 2 : ℝ))]
      calc
        (Real.exp (1 / 2 : ℝ))⁻¹⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
          inv_anti₀ (by norm_num) hhalf
        _ = 2 := by norm_num
    calc
      Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
        rw [← Real.exp_add]
        norm_num
      _ ≤ 2 * 2 := mul_le_mul hexp_half hexp_half (Real.exp_pos _).le (by norm_num)
      _ = 4 := by norm_num
  refine Asymptotics.IsBigO.of_bound (3 / c) ?_
  filter_upwards [eventually_ge_atTop 4, hnp, h1p] with n hn4 hnpc h1pc
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hp_pos : 0 < (p n : ℝ) := by nlinarith
  have hp_le1 : (p n : ℝ) ≤ 1 := (p n).2.2
  have hlog4 : 1 ≤ Real.log (n : ℝ) := by
    have hexp : Real.exp 1 ≤ (n : ℝ) := by
      have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      exact hexp1_le4.trans h4
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
  have hsum_nonneg :
      0 ≤ ∑ j ∈ Finset.Icc 1 n, (1 - (1 - (p n : ℝ)) ^ j) / (j : ℝ) := by
    refine Finset.sum_nonneg fun j hj ↦ ?_
    have hq0 : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.mpr hp_le1
    have hq1 : 1 - (p n : ℝ) ≤ 1 := sub_le_self 1 hp_pos.le
    have hpow : (1 - (p n : ℝ)) ^ j ≤ 1 := pow_le_one₀ hq0 hq1
    exact div_nonneg (sub_nonneg.mpr hpow) (Nat.cast_nonneg j)
  have hsum_le_log :
      ∑ j ∈ Finset.Icc 1 n, (1 - (1 - (p n : ℝ)) ^ j) / (j : ℝ) ≤ 3 * Real.log (n : ℝ) := by
    by_cases hnp1 : 1 ≤ (n : ℝ) * (p n : ℝ)
    · have h1 := sum_one_sub_pow_div_le_log hn1 hp_pos hnp1
      have h2 : Real.log ((n : ℝ) * (p n : ℝ) * Real.exp 2) ≤
          Real.log ((n : ℝ) * 1 * Real.exp 2) := by
        refine Real.log_le_log (by positivity) ?_
        have hnp_le : (n : ℝ) * (p n : ℝ) ≤ (n : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hp_le1 hn_pos.le
        exact mul_le_mul_of_nonneg_right hnp_le (Real.exp_pos 2).le
      have h3 : Real.log ((n : ℝ) * 1 * Real.exp 2) = Real.log (n : ℝ) + 2 := by
        rw [mul_one, Real.log_mul hn_pos.ne' (Real.exp_pos 2).ne', Real.log_exp]
      linarith
    · have hterm (j : ℕ) (hj : j ∈ Finset.Icc 1 n) :
          (1 - (1 - (p n : ℝ)) ^ j) / (j : ℝ) ≤ (p n : ℝ) := by
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hanti := one_sub_pow_div_antitone_nat hp_le1 (le_refl 1) hj1
        simpa using hanti
      have hsum_le :
          ∑ j ∈ Finset.Icc 1 n, (1 - (1 - (p n : ℝ)) ^ j) / (j : ℝ) ≤ (n : ℝ) * (p n : ℝ) := by
        calc
          ∑ j ∈ Finset.Icc 1 n, (1 - (1 - (p n : ℝ)) ^ j) / (j : ℝ)
              ≤ ∑ _j ∈ Finset.Icc 1 n, (p n : ℝ) := Finset.sum_le_sum hterm
          _ = (n : ℝ) * (p n : ℝ) := by simp [Nat.card_Icc]
      linarith [not_le.mp hnp1]
  have hrhs_nonneg : 0 ≤ (1 - (p n : ℝ)) * Real.sqrt ((n : ℝ) / (p n : ℝ)) :=
    mul_nonneg (sub_nonneg.mpr hp_le1) (Real.sqrt_nonneg _)
  have hsqrt_p_pos : 0 < Real.sqrt (p n : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hsqrt_p_le1 : Real.sqrt (p n : ℝ) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hp_le1
  have hrpow_mul : (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (n : ℝ) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]
    norm_num
  have hrhs_ge : c * Real.log (n : ℝ) ≤ (1 - (p n : ℝ)) * Real.sqrt ((n : ℝ) / (p n : ℝ)) := by
    calc
      c * Real.log (n : ℝ)
          ≤ c * Real.log (n : ℝ) / Real.sqrt (p n : ℝ) :=
            (le_div_iff₀ hsqrt_p_pos).mpr
              (mul_le_of_le_one_right (by positivity) hsqrt_p_le1)
      _ = (c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ)) *
            (Real.sqrt (n : ℝ) / Real.sqrt (p n : ℝ)) := by
          calc
            c * Real.log (n : ℝ) / Real.sqrt (p n : ℝ)
                = (c * Real.log (n : ℝ) * 1) / Real.sqrt (p n : ℝ) := by ring
            _ = (c * Real.log (n : ℝ) * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (n : ℝ))) /
                  Real.sqrt (p n : ℝ) := by rw [hrpow_mul]
            _ = (c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ)) *
                  (Real.sqrt (n : ℝ) / Real.sqrt (p n : ℝ)) := by ring
      _ = (c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ)) *
            Real.sqrt ((n : ℝ) / (p n : ℝ)) := by
          rw [Real.sqrt_div hn_pos.le]
      _ ≤ (1 - (p n : ℝ)) * Real.sqrt ((n : ℝ) / (p n : ℝ)) :=
          mul_le_mul_of_nonneg_right h1pc (Real.sqrt_nonneg _)
  rw [Real.norm_of_nonneg hsum_nonneg, Real.norm_of_nonneg hrhs_nonneg]
  calc
    ∑ j ∈ Finset.Icc 1 n, (1 - (1 - (p n : ℝ)) ^ j) / (j : ℝ)
        ≤ 3 * Real.log (n : ℝ) := hsum_le_log
    _ = (3 / c) * (c * Real.log (n : ℝ)) := by field_simp [hc.ne']
    _ ≤ (3 / c) * ((1 - (p n : ℝ)) * Real.sqrt ((n : ℝ) / (p n : ℝ))) :=
        mul_le_mul_of_nonneg_left hrhs_ge (by positivity)

/-- Under `n * p n ≥ c > 0` and `1 - p n ≥ c * n ^ (-1/2) * log n` eventually,
$\max_{\bar X} \mathbb{E}[\lambda_m(X)] = O((1 - p_n)\sqrt{n / p_n})$. -/
theorem maxExpectedMarkedRecords_isBigO {p : ℕ → unitInterval} {c : ℝ} (hc : 0 < c)
    (hnp : ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ) * (p n : ℝ))
    (h1p : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ) ≤ 1 - (p n : ℝ)) :
    (fun n : ℕ ↦ maxExpectedMarkedRecords n (p n)) =O[atTop]
      (fun n : ℕ ↦ (1 - (p n : ℝ)) * Real.sqrt ((n : ℝ) / (p n : ℝ))) := by
  simpa only [maxExpectedMarkedRecords_eq_sum] using sum_one_sub_pow_div_isBigO hc hnp h1p

/-- Under `n * p n → ∞` (`p ≫ n⁻¹`) and `1 - p n ≥ c * n ^ (-1/2) * log n` eventually,
$\max_{\bar X} \mathbb{E}[\lambda_m(X)] = O((1 - p_n)\sqrt{n / p_n})$. -/
theorem maxExpectedMarkedRecords_isBigO_of_tendsto {p : ℕ → unitInterval} {c : ℝ} (hc : 0 < c)
    (hnp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop)
    (h1p : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ) ≤ 1 - (p n : ℝ)) :
    (fun n : ℕ ↦ maxExpectedMarkedRecords n (p n)) =O[atTop]
      (fun n : ℕ ↦ (1 - (p n : ℝ)) * Real.sqrt ((n : ℝ) / (p n : ℝ))) :=
  maxExpectedMarkedRecords_isBigO hc (tendsto_atTop.mp hnp c) h1p

/-- Combined asymptotic upper bound on total worst-case expected left-to-right maxima under
`c ≤ n * p n` and `1 - p n ≥ c * n ^ (-1/2) * log n` eventually. -/
theorem maxExpectedRecords_isBigO {p : ℕ → unitInterval} {c : ℝ} (hc : 0 < c)
    (hnp : ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ) * (p n : ℝ))
    (h1p : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ) ≤ 1 - (p n : ℝ)) :
    (fun n : ℕ ↦ maxExpectedRecords n (p n)) =O[atTop]
      (fun n : ℕ ↦ (1 - (p n : ℝ)) * Real.sqrt ((n : ℝ) / (p n : ℝ))) := by
  have hsum := (maxExpectedUnmarkedRecords_isBigO_of_eventually_ge p hc hnp).add
    (maxExpectedMarkedRecords_isBigO hc hnp h1p)
  refine Asymptotics.IsBigO.trans (Asymptotics.IsBigO.of_bound 1 ?_) hsum
  filter_upwards with n
  rw [one_mul, Real.norm_of_nonneg (maxExpectedRecords_nonneg n (p n)),
    Real.norm_of_nonneg (add_nonneg (maxExpectedUnmarkedRecords_nonneg n (p n))
      (maxExpectedMarkedRecords_nonneg n (p n)))]
  exact maxExpectedRecords_le_add n (p n)

/-- Asymptotic upper bound on total worst-case expected records: for $p_n \gg n^{-1}$
(`n * p n → ∞`) and $1 - p_n \ge c \, n^{-1/2} \log n$ eventually,
$\max_{\bar X} \mathbb{E}[\lambda(X)] = O((1 - p_n)\sqrt{n / p_n})$. -/
theorem corollary1_maxExpectedRecords_isBigO {p : ℕ → unitInterval} {c : ℝ} (hc : 0 < c)
    (hnp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop)
    (h1p : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (n : ℝ) ≤ 1 - (p n : ℝ)) :
    (fun n : ℕ ↦ maxExpectedRecords n (p n)) =O[atTop]
      (fun n : ℕ ↦ (1 - (p n : ℝ)) * Real.sqrt ((n : ℝ) / (p n : ℝ))) :=
  maxExpectedRecords_isBigO hc (tendsto_atTop.mp hnp c) h1p

end HarmonicTailAndAsymptotics

end Papers.arxiv_2501_06905
