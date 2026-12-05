module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Seddighin, Saeed Seddighin,
   "Improved Weighted Maximin Share Guarantees for Indivisible Chores", arXiv:2510.10698,
   https://arxiv.org/abs/2510.10698. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10698.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reductions to Sorted Chores, Entitlement-Divisible, and Normalized Instances (`arXiv:2510.10698`)

This module formalizes the two main structural reductions in Section 4 (`sec:constant`) of
`arXiv:2510.10698`:

* **Lemma `lemma:1` (`lemma_sorted_chores`)**: reducing arbitrary asymmetric chore division to the
  sorted chores (identical-orderings) setting without loss in the approximation ratio
  (restating [BarmanKrishnamurthy2017]).
* **Lemma `lemma:2` (`lemma_entitlement_divisible`)**: reducing arbitrary entitlements to the
  entitlement-divisible setting at a multiplicative factor of `2` by rounding entitlements down to
  powers of `2`.
* **Normalization (`exists_isAlphaWMMS_of_normalized`)**: combining sorted chores, sorted
  entitlements, entitlement-divisibility, and scaling costs so that `WMMS_i = w_i` for every agent.
-/

public section

namespace Papers.arxiv_2510_10698

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Lemma `lemma:1`: Reduction to the sorted chores setting -/

/-- For any finite tuple `f : Fin k → ℝ`, there exists a permutation `σ` sorting `f` in
nondecreasing order. -/
theorem exists_perm_monotone {k : ℕ} (f : Fin k → ℝ) :
    ∃ σ : Equiv.Perm (Fin k), Monotone (f ∘ σ) :=
  ⟨Tuple.sort f, Tuple.monotone_sort f⟩

/-- Given a sorted-chores valuation `V' = permuteChoresValuation V π` (where `V.weight i (π i ·)`
is nondecreasing for each agent `i`) and an `α`-`WMMS` allocation `A'` for `(w, V')`, we can
construct an `α`-`WMMS` allocation `A` for `(w, V)` by iterating through chores `0, …, m - 1` and
giving the owner of chore `j` in `A'` an unassigned chore among her `j + 1` cheapest chores. -/
theorem exists_isAlphaWMMS_of_sorted_alloc {n m : ℕ} {w : Entitlements n}
    {V : AdditiveValuation n m ℝ} {π : Fin n → Equiv.Perm (Fin m)}
    (hmono : ∀ i : Fin n, Monotone (fun j ↦ V.weight i (π i j)))
    {α : ℝ} {A' : BundleAllocation n m}
    (hA' : IsAlphaWMMS w (permuteChoresValuation V π) α A') :
    ∃ A : BundleAllocation n m, IsAlphaWMMS w V α A := by
  classical
  -- Owner of each chore `j : Fin m` in the complete allocation `A'`.
  have howner_ex : ∀ j : Fin m, ∃ i : Fin n, j ∈ A'.bundle i := hA'.isComplete
  let owner : Fin m → Fin n := fun j ↦ Classical.choose (howner_ex j)
  have howner_mem : ∀ j : Fin m, j ∈ A'.bundle (owner j) :=
    fun j ↦ Classical.choose_spec (howner_ex j)
  -- Construct an injection `φ : Fin m → Fin m` inductively on `k ≤ m` such that at step `j`,
  -- `φ j` is unused and satisfies `V.weight (owner j) (φ j) ≤ V.weight (owner j) (π (owner j) j)`.
  have hstep : ∀ (k : ℕ) (hk : k ≤ m), ∃ f : Fin k → Fin m,
      Function.Injective f ∧
        ∀ j : Fin k, V.weight (owner ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) (f j) ≤
          V.weight (owner ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)
            (π (owner ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)
              ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨Fin.elim0, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a⟩
    | succ k ih =>
      obtain ⟨f, hfinj, hfbound⟩ := ih (Nat.le_of_succ_le hk)
      let jk : Fin m := ⟨k, hk⟩
      let i : Fin n := owner jk
      let used : Finset (Fin m) := Finset.univ.image f
      let cand : Finset (Fin m) :=
        (Finset.univ.filter fun t : Fin m ↦ t.val ≤ k).image (π i)
      have hcard_used : used.card = k := by
        rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
      have hcard_cand : cand.card = k + 1 := by
        rw [Finset.card_image_of_injective _ (π i).injective]
        have hbij : (Finset.univ.filter fun t : Fin m ↦ t.val ≤ k).card = k + 1 := by
          have hsub : (Finset.univ.filter fun t : Fin m ↦ t.val ≤ k) =
              (Finset.univ : Finset (Fin (k + 1))).image
                (fun r : Fin (k + 1) ↦ (⟨r.val, Nat.lt_of_lt_of_le r.isLt hk⟩ : Fin m)) := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro ht
              exact ⟨⟨t.val, Nat.lt_succ_of_le ht⟩, rfl⟩
            · rintro ⟨r, rfl⟩
              exact Nat.lt_succ_iff.1 r.isLt
          rw [hsub, Finset.card_image_of_injective]
          · simp
          · intro a b hab
            exact Fin.ext (by simpa using congrArg Fin.val hab)
        exact hbij
      have hdiff_ne : (cand \ used).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : cand ⊆ used := Finset.sdiff_eq_empty_iff_subset.1 hemp
        have := Finset.card_le_card hsub
        omega
      obtain ⟨c, hc⟩ := hdiff_ne
      obtain ⟨hc_cand, hc_not_used⟩ := Finset.mem_sdiff.1 hc
      obtain ⟨t, ht_filt, rfl⟩ := Finset.mem_image.1 hc_cand
      have ht_le : t ≤ jk := (Finset.mem_filter.1 ht_filt).2
      let f' : Fin (k + 1) → Fin m := fun r ↦
        if hr : r.val < k then f ⟨r.val, hr⟩ else π i t
      have hf'_inj : Function.Injective f' := by
        intro a b hab
        by_cases ha : a.val < k <;> by_cases hb : b.val < k
        · simp only [f', dite_eq_left ha, dite_eq_left hb] at hab
          exact Fin.ext (by simpa using congrArg Fin.val (hfinj hab))
        · simp only [f', dite_eq_left ha, dite_eq_right hb] at hab
          exact (hc_not_used (Finset.mem_image.2 ⟨⟨a.val, ha⟩, Finset.mem_univ _, hab⟩)).elim
        · simp only [f', dite_eq_right ha, dite_eq_left hb] at hab
          exact (hc_not_used (Finset.mem_image.2 ⟨⟨b.val, hb⟩, Finset.mem_univ _, hab.symm⟩)).elim
        · exact Fin.ext (by omega)
      refine ⟨f', hf'_inj, fun r ↦ ?_⟩
      by_cases hr : r.val < k
      · simp only [f', dite_eq_left hr]
        exact hfbound ⟨r.val, hr⟩
      · have hrk : r.val = k := by omega
        have hreq : (⟨r.val, Nat.lt_of_lt_of_le r.isLt hk⟩ : Fin m) = jk := Fin.ext hrk
        simp only [f', dite_eq_right hr, hreq]
        exact hmono i ht_le
  obtain ⟨φ, hφinj, hφbound⟩ := hstep m le_rfl
  have hφbij : Function.Bijective φ := Finite.injective_iff_bijective.1 hφinj
  let e : Equiv.Perm (Fin m) := Equiv.ofBijective φ hφbij
  let A : BundleAllocation n m := permuteChoresAlloc A' e
  refine ⟨A, isAlphaWMMS_iff.2 ⟨isComplete_permuteChoresAlloc e hA'.isComplete, fun i ↦ ?_⟩⟩
  have hbundle : V.bundleVal i (A.bundle i) ≤
      (permuteChoresValuation V π).bundleVal i (A'.bundle i) := by
    simp only [A, permuteChoresAlloc_bundle, AdditiveValuation.bundleVal]
    rw [Finset.sum_image (fun x _ y _ hxy ↦ e.injective hxy)]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hown : owner j = i := A'.eq_of_mem_bundle (howner_mem j) hj
    have hb := hφbound j
    simpa only [hown, e, Equiv.ofBijective_apply, permuteChoresValuation_weight] using hb
  calc
    V.bundleVal i (A.bundle i)
        ≤ (permuteChoresValuation V π).bundleVal i (A'.bundle i) := hbundle
    _ ≤ α * wmms w (permuteChoresValuation V π) i := hA'.cost_le i
    _ = α * wmms w V i := by rw [wmms_permuteChoresValuation]

/-- Per-entitlement-vector version of Lemma `lemma:1`: if an `α`-`WMMS` assignment exists for
every sorted-chores instance with entitlements `w` and `m` chores, then an `α`-`WMMS` assignment
exists for every instance `(w, V)`. -/
theorem lemma_sorted_chores_of_entitlements {n m : ℕ} {w : Entitlements n} {α : ℝ}
    (hsorted : ∀ V' : AdditiveValuation n m ℝ, IsSortedChores V' →
      ∃ A' : BundleAllocation n m, IsAlphaWMMS w V' α A')
    (V : AdditiveValuation n m ℝ) :
    ∃ A : BundleAllocation n m, IsAlphaWMMS w V α A := by
  let π : Fin n → Equiv.Perm (Fin m) := fun i ↦ Tuple.sort (V.weight i)
  have hmono : ∀ i : Fin n, Monotone (fun j ↦ V.weight i (π i j)) :=
    fun i ↦ Tuple.monotone_sort (V.weight i)
  have hV'sorted : IsSortedChores (permuteChoresValuation V π) :=
    isSortedChores_iff.2 fun i a b hab ↦ by
      simpa [permuteChoresValuation_weight] using hmono i hab
  obtain ⟨A', hA'⟩ := hsorted (permuteChoresValuation V π) hV'sorted
  exact exists_isAlphaWMMS_of_sorted_alloc hmono hA'

/-- **Lemma `lemma:1`** ([BarmanKrishnamurthy2017], restated in `arXiv:2510.10698`): if an
`α`-`WMMS` assignment is guaranteed to exist in the sorted chores setting, then an `α`-`WMMS`
assignment exists for the general asymmetric chore division problem. -/
theorem lemma_sorted_chores {α : ℝ}
    (hsorted : ∀ {n m : ℕ} (w : Entitlements n) (V : AdditiveValuation n m ℝ),
      IsSortedChores V → ∃ A : BundleAllocation n m, IsAlphaWMMS w V α A) :
    ∀ {n m : ℕ} (w : Entitlements n) (V : AdditiveValuation n m ℝ),
      ∃ A : BundleAllocation n m, IsAlphaWMMS w V α A :=
  fun w V ↦ lemma_sorted_chores_of_entitlements (fun V' hV' ↦ hsorted w V' hV') V

/-! ### Lemma `lemma:2`: Reduction to the entitlement-divisible setting -/

/-- Every positive real number `x` lies in `[2^k, 2^(k+1))` for some integer `k`. -/
private theorem exists_zpow_two_bounds {x : ℝ} (hx : 0 < x) :
    ∃ k : ℤ, (2 : ℝ) ^ k ≤ x ∧ x < (2 : ℝ) ^ (k + 1) := by
  classical
  have hge1 : ∀ {y : ℝ}, 1 ≤ y → ∃ n : ℕ, (2 : ℝ) ^ n ≤ y ∧ y < (2 : ℝ) ^ (n + 1) := by
    intro y hy
    have hex : ∃ m : ℕ, y < (2 : ℝ) ^ m := by
      obtain ⟨m, hm⟩ := exists_nat_gt y
      refine ⟨m, hm.trans ?_⟩
      exact_mod_cast Nat.lt_two_pow_self (n := m)
    let m := Nat.find hex
    have hm_lt : y < (2 : ℝ) ^ m := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
      rw [hm0, pow_zero] at hm_lt
      linarith
    have hprev : ¬ y < (2 : ℝ) ^ (m - 1) := Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos)
    refine ⟨m - 1, not_lt.1 hprev, ?_⟩
    rwa [Nat.sub_add_cancel hm_pos]
  by_cases h1 : 1 ≤ x
  · obtain ⟨n, hn1, hn2⟩ := hge1 h1
    refine ⟨(n : ℤ), by simpa using hn1, ?_⟩
    simpa [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), pow_succ] using hn2
  · have hinv : 1 ≤ x⁻¹ := (one_le_inv₀ hx).2 (le_of_not_ge h1)
    obtain ⟨n, hn1, hn2⟩ := hge1 hinv
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    by_cases heq : (2 : ℝ) ^ n = x⁻¹
    · refine ⟨-(n : ℤ), ?_, ?_⟩
      · rw [zpow_neg, zpow_natCast, heq, inv_inv]
      · rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, zpow_natCast, heq, inv_inv]
        linarith
    · have hlt : (2 : ℝ) ^ n < x⁻¹ := lt_of_le_of_ne hn1 heq
      refine ⟨-((n + 1 : ℕ) : ℤ), ?_, ?_⟩
      · rw [zpow_neg, zpow_natCast]
        have hlt' : x < ((2 : ℝ) ^ n)⁻¹ := (lt_inv_comm₀ hx hpow_pos).2 hlt
        have hle' : ((2 : ℝ) ^ (n + 1))⁻¹ < x :=
          (inv_lt_comm₀ (by positivity) hx).2 hn2
        exact hle'.le
      · have hexp : (-((n + 1 : ℕ) : ℤ) + 1 : ℤ) = -(n : ℤ) := by omega
        rw [hexp, zpow_neg, zpow_natCast]
        exact (lt_inv_comm₀ hx hpow_pos).2 hlt

/-- Power-of-two exponent `k_i : ℤ` such that `2^(k_i) ≤ w_i < 2^(k_i + 1)`. -/
private noncomputable def twoPowExp {n : ℕ} (w : Entitlements n) (i : Fin n) : ℤ :=
  Classical.choose (exists_zpow_two_bounds (w.pos i))

private theorem twoPowExp_spec {n : ℕ} (w : Entitlements n) (i : Fin n) :
    (2 : ℝ) ^ (twoPowExp w i) ≤ w.val i ∧ w.val i < (2 : ℝ) ^ (twoPowExp w i + 1) :=
  Classical.choose_spec (exists_zpow_two_bounds (w.pos i))

private theorem half_le_twoPow {n : ℕ} (w : Entitlements n) (i : Fin n) :
    w.val i / 2 ≤ (2 : ℝ) ^ (twoPowExp w i) := by
  have h := (twoPowExp_spec w i).2
  rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)] at h
  linarith

/-- Power-of-2 rounded entitlement vector `w'_i = f(w_i) / ∑_j f(w_j)` from Lemma `lemma:2`. -/
noncomputable def roundEntitlements {n : ℕ} (w : Entitlements n) : Entitlements n where
  val i := (2 : ℝ) ^ (twoPowExp w i) / ∑ j : Fin n, (2 : ℝ) ^ (twoPowExp w j)
  pos i := by
    have hnum : (0 : ℝ) < (2 : ℝ) ^ (twoPowExp w i) := zpow_pos (by norm_num) _
    have hden : (0 : ℝ) < ∑ j : Fin n, (2 : ℝ) ^ (twoPowExp w j) :=
      Finset.sum_pos (fun j _ ↦ zpow_pos (by norm_num) _) w.univ_nonempty
    exact div_pos hnum hden
  sum_eq_one := by
    have hden : (0 : ℝ) < ∑ j : Fin n, (2 : ℝ) ^ (twoPowExp w j) :=
      Finset.sum_pos (fun j _ ↦ zpow_pos (by norm_num) _) w.univ_nonempty
    rw [← Finset.sum_div, div_self hden.ne']

/-- The rounded entitlement vector `roundEntitlements w` is entitlement-divisible (every ratio is
a power of `2`, hence a natural number). -/
theorem isDivisible_roundEntitlements {n : ℕ} (w : Entitlements n) :
    (roundEntitlements w).IsDivisible := by
  rw [Entitlements.isDivisible_iff]
  intro i j
  have hden : (0 : ℝ) < ∑ k : Fin n, (2 : ℝ) ^ (twoPowExp w k) :=
    Finset.sum_pos (fun k _ ↦ zpow_pos (by norm_num) _) w.univ_nonempty
  have hratio : ∀ a b : Fin n,
      (roundEntitlements w).val a / (roundEntitlements w).val b =
        (2 : ℝ) ^ (twoPowExp w a - twoPowExp w b) := by
    intro a b
    dsimp [roundEntitlements]
    rw [div_div_div_cancel_right₀ hden.ne', zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [hratio i j, hratio j i]
  by_cases hle : twoPowExp w j ≤ twoPowExp w i
  · have hnonneg : 0 ≤ twoPowExp w i - twoPowExp w j := sub_nonneg.2 hle
    have hnonpos : twoPowExp w j - twoPowExp w i ≤ 0 := sub_nonpos.2 hle
    have h1 : (2 : ℝ) ^ (twoPowExp w j - twoPowExp w i) ≤
        (2 : ℝ) ^ (twoPowExp w i - twoPowExp w j) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hnonpos.trans hnonneg)
    rw [max_eq_left h1]
    refine ⟨2 ^ (twoPowExp w i - twoPowExp w j).toNat, ?_⟩
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, Int.toNat_of_nonneg hnonneg]
  · have hlt : twoPowExp w i ≤ twoPowExp w j := le_of_not_ge hle
    have hnonneg : 0 ≤ twoPowExp w j - twoPowExp w i := sub_nonneg.2 hlt
    have hnonpos : twoPowExp w i - twoPowExp w j ≤ 0 := sub_nonpos.2 hlt
    have h1 : (2 : ℝ) ^ (twoPowExp w i - twoPowExp w j) ≤
        (2 : ℝ) ^ (twoPowExp w j - twoPowExp w i) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hnonpos.trans hnonneg)
    rw [max_eq_right h1]
    refine ⟨2 ^ (twoPowExp w j - twoPowExp w i).toNat, ?_⟩
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, Int.toNat_of_nonneg hnonneg]

/-- Rounding entitlements down to powers of `2` increases each agent's `WMMS` by at most a factor
of `2`. -/
theorem wmms_roundEntitlements_le {n m : ℕ} (w : Entitlements n)
    (V : AdditiveValuation n m ℝ) (i : Fin n) :
    wmms (roundEntitlements w) V i ≤ 2 * wmms w V i := by
  have hden : (0 : ℝ) < ∑ k : Fin n, (2 : ℝ) ^ (twoPowExp w k) :=
    Finset.sum_pos (fun k _ ↦ zpow_pos (by norm_num) _) w.univ_nonempty
  obtain ⟨A, hA, hAeq⟩ := exists_isComplete_wmms_eq w V i
  refine (wmms_le_of_isComplete (roundEntitlements w) V i hA).trans ?_
  rw [maxWeightedBundleCost_le_iff]
  intro j
  have hrat : (roundEntitlements w).val i / (roundEntitlements w).val j ≤
      2 * (w.val i / w.val j) := by
    dsimp [roundEntitlements]
    rw [div_div_div_cancel_right₀ hden.ne']
    have hfi : (2 : ℝ) ^ (twoPowExp w i) ≤ w.val i := (twoPowExp_spec w i).1
    have hfj : w.val j / 2 ≤ (2 : ℝ) ^ (twoPowExp w j) := half_le_twoPow w j
    have hfj_pos : (0 : ℝ) < (2 : ℝ) ^ (twoPowExp w j) := zpow_pos (by norm_num) _
    have hwj_pos : 0 < w.val j := w.pos j
    rw [div_le_iff₀ hfj_pos]
    calc
      (2 : ℝ) ^ (twoPowExp w i) ≤ w.val i := hfi
      _ = 2 * (w.val i / w.val j) * (w.val j / 2) := by field_simp
      _ ≤ 2 * (w.val i / w.val j) * (2 : ℝ) ^ (twoPowExp w j) :=
          mul_le_mul_of_nonneg_left hfj
            (mul_nonneg (by norm_num) (div_nonneg (w.nonneg i) (w.nonneg j)))
  calc
    V.bundleVal i (A.bundle j) *
        ((roundEntitlements w).val i / (roundEntitlements w).val j)
        ≤ V.bundleVal i (A.bundle j) * (2 * (w.val i / w.val j)) :=
          mul_le_mul_of_nonneg_left hrat (V.bundleVal_nonneg i _)
    _ = 2 * (V.bundleVal i (A.bundle j) * (w.val i / w.val j)) := by ring
    _ ≤ 2 * maxWeightedBundleCost w V i A :=
        mul_le_mul_of_nonneg_left (weighted_bundleVal_le_maxWeightedBundleCost w V i A j)
          (by norm_num)
    _ = 2 * wmms w V i := by rw [hAeq]

/-- Per-instance transfer from `roundEntitlements w` back to `w` (preserving `V`, hence preserving
`IsSortedChores V`). -/
theorem isAlphaWMMS_of_roundEntitlements {n m : ℕ} {w : Entitlements n}
    {V : AdditiveValuation n m ℝ} {α : ℝ} (hα : 0 ≤ α) {A : BundleAllocation n m}
    (hA : IsAlphaWMMS (roundEntitlements w) V α A) :
    IsAlphaWMMS w V (2 * α) A := by
  refine isAlphaWMMS_iff.2 ⟨hA.isComplete, fun i ↦ ?_⟩
  calc
    V.bundleVal i (A.bundle i) ≤ α * wmms (roundEntitlements w) V i := hA.cost_le i
    _ ≤ α * (2 * wmms w V i) := mul_le_mul_of_nonneg_left (wmms_roundEntitlements_le w V i) hα
    _ = 2 * α * wmms w V i := by ring

/-- **Lemma `lemma:2`** (`arXiv:2510.10698`): if an `α`-`WMMS` assignment is guaranteed to exist
in the entitlement-divisible setting, then a `2α`-`WMMS` assignment exists for the general
asymmetric chore division problem. -/
theorem lemma_entitlement_divisible {α : ℝ}
    (hdiv : ∀ {n m : ℕ} (w : Entitlements n) (V : AdditiveValuation n m ℝ),
      w.IsDivisible → ∃ A : BundleAllocation n m, IsAlphaWMMS w V α A) :
    ∀ {n m : ℕ} (w : Entitlements n) (V : AdditiveValuation n m ℝ),
      ∃ A : BundleAllocation n m, IsAlphaWMMS w V (2 * α) A := by
  have hα_ge_one : 1 ≤ α := by
    let w1 := Entitlements.uniform 1 Nat.one_pos
    have hw1_div : w1.IsDivisible := Entitlements.isDivisible_iff.2 fun i j ↦ by
      refine ⟨1, ?_⟩
      simp [w1]
    exact one_le_of_mem_achievableFactors (w := w1)
      (mem_achievableFactors_iff.2 fun m V ↦ hdiv w1 V hw1_div)
  intro n m w V
  obtain ⟨A, hA⟩ := hdiv (roundEntitlements w) V (isDivisible_roundEntitlements w)
  exact ⟨A, isAlphaWMMS_of_roundEntitlements (by linarith) hA⟩

/-! ### Combined WLOG normalization for the Layered Moving Knife algorithm -/

/-- WLOG reduction combining Lemma `lemma:1` (sorted chores), sorting entitlements, and scaling
each agent's cost function so that `WMMS_i = w_i`: if an `α`-`WMMS` assignment (`α ≥ 0`) exists
whenever `w` is sorted and divisible, `V` has sorted chores, and `∀ i, wmms w V i = w.val i`,
then a `2α`-`WMMS` assignment exists for every asymmetric chore division instance. -/
theorem exists_two_mul_isAlphaWMMS_of_normalized {α : ℝ} (hα : 0 ≤ α)
    (hnorm : ∀ {n m : ℕ} (w : Entitlements n) (V : AdditiveValuation n m ℝ),
      w.IsSorted → w.IsDivisible → IsSortedChores V → (∀ i : Fin n, wmms w V i = w.val i) →
        ∃ A : BundleAllocation n m, IsAlphaWMMS w V α A) :
    ∀ {n m : ℕ} (w : Entitlements n) (V : AdditiveValuation n m ℝ),
      ∃ A : BundleAllocation n m, IsAlphaWMMS w V (2 * α) A := by
  intro n m w V
  -- Step 1: reduce to entitlement-divisible `w₁ = roundEntitlements w` (losing factor 2).
  let w₁ := roundEntitlements w
  have hw₁_div : w₁.IsDivisible := isDivisible_roundEntitlements w
  -- Step 2: sort agents so entitlements are nondecreasing.
  obtain ⟨σ, hσ⟩ := exists_perm_monotone w₁.val
  let w₂ := w₁.relabel σ
  have hw₂_sort : w₂.IsSorted :=
    Entitlements.isSorted_iff.2 fun a b hab ↦ by
      simpa [w₂, Entitlements.relabel_val] using hσ hab
  have hw₂_div : w₂.IsDivisible :=
    Entitlements.isDivisible_iff.2 fun i j ↦ by
      simpa [w₂, Entitlements.relabel_val] using
        (Entitlements.isDivisible_iff.1 hw₁_div) (σ i) (σ j)
  let V₂ := relabelValuation V σ
  -- Step 3: reduce to sorted chores `V₃` (no factor loss).
  suffices h₂ : ∃ A₂ : BundleAllocation n m, IsAlphaWMMS w₂ V₂ α A₂ by
    obtain ⟨A₂, hA₂⟩ := h₂
    refine ⟨A₂.relabel σ.symm,
      isAlphaWMMS_of_roundEntitlements hα (isAlphaWMMS_iff.2 ⟨?_, fun i ↦ ?_⟩)⟩
    · exact (BundleAllocation.isComplete_relabel σ.symm).2 hA₂.isComplete
    · have h1 := hA₂.cost_le (σ.symm i)
      rw [relabelValuation_bundleVal, wmms_relabel] at h1
      simpa using h1
  refine lemma_sorted_chores_of_entitlements (fun V₃ hV₃_sort ↦ ?_) V₂
  -- Step 4: if any agent has `wmms = 0`, assign all chores to her; otherwise scale so `wmms = w`.
  by_cases hzero : ∃ i₀ : Fin n, wmms w₂ V₃ i₀ = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    exact exists_isAlphaWMMS_of_wmms_eq_zero hα hi₀
  · push Not at hzero
    have hpos : ∀ i : Fin n, 0 < wmms w₂ V₃ i :=
      fun i ↦ lt_of_le_of_ne (wmms_nonneg w₂ V₃ i) (Ne.symm (hzero i))
    let c : Fin n → ℝ := fun i ↦ w₂.val i / wmms w₂ V₃ i
    have hc_pos : ∀ i : Fin n, 0 < c i := fun i ↦ div_pos (w₂.pos i) (hpos i)
    have hc_nonneg : ∀ i : Fin n, 0 ≤ c i := fun i ↦ (hc_pos i).le
    let V₄ := scaleValuation V₃ c hc_nonneg
    have hV₄_sort : IsSortedChores V₄ := isSortedChores_iff.2 fun i a b hab ↦ by
      simp only [V₄, scaleValuation_weight]
      exact mul_le_mul_of_nonneg_left ((isSortedChores_iff.1 hV₃_sort) i hab) (hc_nonneg i)
    have hV₄_wmms : ∀ i : Fin n, wmms w₂ V₄ i = w₂.val i := by
      intro i
      rw [wmms_scaleValuation]
      dsimp [c]
      exact div_mul_cancel₀ (w₂.val i) (hpos i).ne'
    obtain ⟨A, hA⟩ := hnorm w₂ V₄ hw₂_sort hw₂_div hV₄_sort hV₄_wmms
    refine ⟨A, isAlphaWMMS_iff.2 ⟨hA.isComplete, fun i ↦ ?_⟩⟩
    have hb := hA.cost_le i
    rw [scaleValuation_bundleVal, wmms_scaleValuation] at hb
    exact le_of_mul_le_mul_left (by linarith) (hc_pos i)

end Papers.arxiv_2510_10698
