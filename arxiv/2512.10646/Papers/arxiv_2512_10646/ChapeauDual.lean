module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Monod, "Eigenfunctionals for
   positive operators", arXiv:2512.10646, https://arxiv.org/abs/2512.10646v5. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10646.Chapeau
public import Papers.arxiv_2512_10646.OrderIdeal
public import Papers.arxiv_2512_10646.WeakAlgDual

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Countable-Dominating-Set Chapeau Theorem for Weak-* Algebraic Duals

This module proves Lemma 2 of Monod (`arXiv:2512.10646v5`): for any
ordered real vector space `V` dominated by finite sums from a countable nonnegative set `A`, the
weak-* positive cone `WeakAlgDual.positiveCone V` is well-capped, and in particular
`WeakAlgDual.positiveCone (orderIdeal A)` is well-capped for any countable `A ⊆ V⁺`. It also
provides an infinite-dimensional non-degenerate witness on `ℕ →₀ ℝ`. All results use standard
Lean axioms.

## Main declarations

All declarations live in `Papers.arxiv_2512_10646`:

- `WeakAlgDual.isWellCapped_positiveCone_of_countable_dominating`: countable-dominating-set
  chapeau theorem for `WeakAlgDual.positiveCone V`.
- `WeakAlgDual.isWellCapped_positiveCone_orderIdeal`: Lemma 2,
  well-cappedness of the dual positive cone of `orderIdeal A` for countable `A ⊆ V⁺`.
- `WeakAlgDual.exists_nondegenerate_isWellCapped_positiveCone_orderIdeal`: non-degenerate witness
  on `ℕ →₀ ℝ`.

## References

- N. Monod, *Eigenfunctionals for positive operators*, `arXiv:2512.10646v5`,
  `eigenform_final.tex`, Section 2,
  Lemma 2 (`\label{lem:chapeau}`, lines 337–374).
-/

public section

namespace Papers.arxiv_2512_10646

open Set
open scoped ENNReal

namespace WeakAlgDual

noncomputable section

private lemma exists_pos_summable_tsum_eq_one {d : ℕ → ℝ}
    (hd_nonneg : ∀ n : ℕ, 0 ≤ d n) (hd_pos : ∃ n₀ : ℕ, 0 < d n₀) :
    ∃ t : ℕ → ℝ, (∀ n : ℕ, 0 < t n) ∧ Summable (fun n ↦ t n * d n) ∧
      ∑' n : ℕ, t n * d n = 1 := by
  obtain ⟨n₀, hn₀⟩ := hd_pos
  let w : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1) / max 1 (d n)
  have hhalf_pos : ∀ n : ℕ, 0 < (1 / 2 : ℝ) ^ (n + 1) :=
    fun n ↦ pow_pos (by norm_num) (n + 1)
  have hw_pos : ∀ n : ℕ, 0 < w n := fun n ↦
    div_pos (hhalf_pos n) (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
  have hw_nonneg : ∀ n : ℕ, 0 ≤ w n * d n :=
    fun n ↦ mul_nonneg (hw_pos n).le (hd_nonneg n)
  have hw_le : ∀ n : ℕ, w n * d n ≤ (1 / 2 : ℝ) ^ (n + 1) := fun n ↦ by
    dsimp [w]
    rw [div_mul_eq_mul_div, mul_div_assoc]
    have hden_pos : 0 < max 1 (d n) := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    have hdiv_le : d n / max 1 (d n) ≤ 1 := (div_le_one hden_pos).mpr (le_max_right 1 _)
    exact mul_le_of_le_one_right (hhalf_pos n).le hdiv_le
  have hgeom_sum : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
    simpa only [pow_succ'] using summable_geometric_two.mul_left (1 / 2 : ℝ)
  have hw_sum : Summable (fun n ↦ w n * d n) :=
    Summable.of_nonneg_of_le hw_nonneg hw_le hgeom_sum
  let S₀ : ℝ := ∑' n : ℕ, w n * d n
  have hS₀_pos : 0 < S₀ :=
    lt_of_lt_of_le (mul_pos (hw_pos n₀) hn₀) (hw_sum.le_tsum n₀ fun k _ ↦ hw_nonneg k)
  refine ⟨fun n ↦ S₀⁻¹ * w n, fun n ↦ mul_pos (inv_pos.mpr hS₀_pos) (hw_pos n), ?_, ?_⟩
  · have heq : (fun n : ℕ ↦ (S₀⁻¹ * w n) * d n) = fun n ↦ S₀⁻¹ * (w n * d n) := by
      ext n; ring
    rw [heq]
    exact hw_sum.mul_left S₀⁻¹
  · have heq : (fun n : ℕ ↦ (S₀⁻¹ * w n) * d n) = fun n ↦ S₀⁻¹ * (w n * d n) := by
      ext n; ring
    rw [heq, tsum_mul_left, inv_mul_cancel₀ hS₀_pos.ne']

section OrderedAddCommGroup

variable {V : Type*} [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V] [Module ℝ V]

/-- If an ordered vector space `V` is order-dominated by finite sums from a countable set `A` of
nonnegative elements, then the weak-* positive cone `positiveCone V` is well-capped. -/
theorem isWellCapped_positiveCone_of_countable_dominating {A : Set V}
    (hA_pos : ∀ a ∈ A, 0 ≤ a) (hA_count : A.Countable)
    (hdom : ∀ u : V, ∃ (q : ℕ) (a : Fin q → V),
      (∀ i, a i ∈ A) ∧ -∑ i, a i ≤ u ∧ u ≤ ∑ i, a i) :
    PointedCone.IsWellCapped (positiveCone V) := by
  rw [PointedCone.isWellCapped_iff]
  intro ξ₀ hξ₀
  by_cases hξ₀_zero : ξ₀ = 0
  · exact ⟨{0}, PointedCone.isChapeau_singleton_zero
      (fun η hη hneg ↦ eq_zero_of_mem_positiveCone_of_neg_mem hA_pos hdom hη hneg),
      mem_singleton_iff.mpr hξ₀_zero⟩
  obtain ⟨u₀, hu₀⟩ : ∃ u : V, ξ₀ u ≠ 0 := by
    by_contra! hall
    exact hξ₀_zero (ext hall)
  have hA_ne : A.Nonempty := by
    obtain ⟨q, a, haA, hle1, hle2⟩ := hdom u₀
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, neg_zero] at hle1 hle2
      exact absurd (congrArg ξ₀ (le_antisymm hle2 hle1) |>.trans (map_zero ξ₀)) hu₀
    · exact ⟨a ⟨0, hq⟩, haA ⟨0, hq⟩⟩
  obtain ⟨v, hv_eq⟩ := hA_count.exists_eq_range hA_ne
  have hv_mem : ∀ n : ℕ, v n ∈ A := fun n ↦ hv_eq ▸ mem_range_self n
  have hv_pos : ∀ n : ℕ, 0 ≤ v n := fun n ↦ hA_pos (v n) (hv_mem n)
  have hex_pos : ∃ n : ℕ, 0 < ξ₀ (v n) := by
    obtain ⟨q, a, haA, hle1, hle2⟩ := hdom u₀
    have habs : 0 < ∑ i, ξ₀ (a i) := by
      have hpos : 0 < |ξ₀ u₀| := abs_pos.mpr hu₀
      have hle : |ξ₀ u₀| ≤ ξ₀ (∑ i, a i) := abs_apply_le_of_mem_positiveCone hξ₀ hle1 hle2
      simpa only [map_sum] using hpos.trans_le hle
    have hex : ∃ i : Fin q, 0 < ξ₀ (a i) := by
      by_contra! hall
      exact habs.not_ge (Finset.sum_nonpos fun i _ ↦ hall i)
    obtain ⟨i, hi⟩ := hex
    have hai_range : a i ∈ range v := by rw [← hv_eq]; exact haA i
    obtain ⟨n₀, hn₀_eq⟩ := hai_range
    exact ⟨n₀, hn₀_eq ▸ hi⟩
  obtain ⟨t, ht_pos, ht_sum, ht_tsum⟩ :=
    exists_pos_summable_tsum_eq_one (fun n ↦ hξ₀ (v n) (hv_pos n)) hex_pos
  let s : WeakAlgDual V → ℝ≥0∞ := fun ξ ↦ ∑' n : ℕ, ENNReal.ofReal (t n * ξ (v n))
  let B : Set (WeakAlgDual V) := {ξ ∈ (positiveCone V : Set (WeakAlgDual V)) | s ξ ≤ 1}
  have hs_lin : ∀ ⦃ξ η : WeakAlgDual V⦄, ξ ∈ positiveCone V → η ∈ positiveCone V →
      ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b →
      s (a • ξ + b • η) = ENNReal.ofReal a * s ξ + ENNReal.ofReal b * s η := by
    intro ξ η hξ hη a b ha hb
    have hterm : ∀ n : ℕ, ENNReal.ofReal (t n * (a • ξ + b • η) (v n)) =
        ENNReal.ofReal a * ENNReal.ofReal (t n * ξ (v n)) +
          ENNReal.ofReal b * ENNReal.ofReal (t n * η (v n)) := by
      intro n
      have hξn : 0 ≤ t n * ξ (v n) := mul_nonneg (ht_pos n).le (hξ (v n) (hv_pos n))
      have hηn : 0 ≤ t n * η (v n) := mul_nonneg (ht_pos n).le (hη (v n) (hv_pos n))
      have hrew : t n * (a • ξ + b • η) (v n) = a * (t n * ξ (v n)) + b * (t n * η (v n)) := by
        simp only [add_apply, smul_apply]; ring
      rw [hrew, ENNReal.ofReal_add (mul_nonneg ha hξn) (mul_nonneg hb hηn),
        ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
    simp_rw [s, hterm, tsum_add, ENNReal.tsum_mul_left]
  have hB_closed : IsClosed B := by
    have heq : B = (positiveCone V : Set (WeakAlgDual V)) ∩
        ⋂ N : ℕ, {ξ : WeakAlgDual V | ∑ n ∈ Finset.range N, t n * ξ (v n) ≤ 1} := by
      ext ξ
      refine ⟨fun ⟨hξ, hs⟩ ↦ ⟨hξ, ?_⟩, fun ⟨hξ, hN⟩ ↦ ⟨hξ, ?_⟩⟩
      · rw [mem_iInter]
        intro N
        have hleN : ∑ n ∈ Finset.range N, ENNReal.ofReal (t n * ξ (v n)) ≤ 1 :=
          (sum_le_tsum (f := fun n ↦ ENNReal.ofReal (t n * ξ (v n))) (Finset.range N)).trans hs
        rw [← ENNReal.ofReal_sum_of_nonneg
          (fun n _ ↦ mul_nonneg (ht_pos n).le (hξ (v n) (hv_pos n))),
          ENNReal.ofReal_le_one] at hleN
        exact hleN
      · dsimp [s]
        rw [ENNReal.tsum_eq_iSup_nat, iSup_le_iff]
        intro N
        rw [← ENNReal.ofReal_sum_of_nonneg
          (fun n _ ↦ mul_nonneg (ht_pos n).le (hξ (v n) (hv_pos n))),
          ENNReal.ofReal_le_one]
        exact mem_iInter.mp hN N
    rw [heq]
    exact isClosed_positiveCone.inter <| isClosed_iInter fun N ↦
      isClosed_le (by fun_prop) continuous_const
  have hB_compact : IsCompact B := by
    refine isCompact_of_isClosed_of_forall_exists_abs_le hB_closed fun u ↦ ?_
    obtain ⟨q, a, haA, hle1, hle2⟩ := hdom u
    have hex_idx : ∀ i : Fin q, ∃ m : ℕ, v m = a i := fun i ↦ by
      rw [← mem_range, ← hv_eq]
      exact haA i
    choose m hm using hex_idx
    refine ⟨∑ i : Fin q, (t (m i))⁻¹, fun ξ ⟨hξ, hs⟩ ↦ ?_⟩
    have hcoord : ∀ i : Fin q, ξ (a i) ≤ (t (m i))⁻¹ := fun i ↦ by
      have hterm_le : ENNReal.ofReal (t (m i) * ξ (v (m i))) ≤ 1 :=
        (le_tsum (fun n ↦ ENNReal.ofReal (t n * ξ (v n))) (m i)).trans hs
      have hreal_le : t (m i) * ξ (a i) ≤ 1 := by
        rw [← hm i]
        exact ENNReal.ofReal_le_one.mp hterm_le
      have hpos_m : 0 < t (m i) := ht_pos (m i)
      calc
        ξ (a i) = (t (m i))⁻¹ * (t (m i) * ξ (a i)) := by field_simp
        _ ≤ (t (m i))⁻¹ * 1 := by gcongr
        _ = (t (m i))⁻¹ := mul_one _
    calc
      |ξ u| ≤ ξ (∑ i, a i) := abs_apply_le_of_mem_positiveCone hξ hle1 hle2
      _ = ∑ i, ξ (a i) := map_sum ξ a Finset.univ
      _ ≤ ∑ i, (t (m i))⁻¹ := Finset.sum_le_sum fun i _ ↦ hcoord i
  have hB_conv : Convex ℝ B := by
    intro ξ ⟨hξ, hsξ⟩ η ⟨hη, hsη⟩ a b ha hb hab
    refine ⟨(positiveCone V).convex hξ hη ha hb hab, ?_⟩
    rw [hs_lin hξ hη ha hb]
    calc
      ENNReal.ofReal a * s ξ + ENNReal.ofReal b * s η
        ≤ ENNReal.ofReal a * 1 + ENNReal.ofReal b * 1 := by gcongr
      _ = ENNReal.ofReal (a + b) := by
        rw [mul_one, mul_one, ← ENNReal.ofReal_add ha hb]
      _ = 1 := by rw [hab, ENNReal.ofReal_one]
  have hCB_conv : Convex ℝ ((positiveCone V : Set (WeakAlgDual V)) \ B) := by
    intro ξ ⟨hξ, hξB⟩ η ⟨hη, hηB⟩ a b ha hb hab
    have hsξ_gt : 1 < s ξ := not_le.mp fun h ↦ hξB ⟨hξ, h⟩
    have hsη_gt : 1 < s η := not_le.mp fun h ↦ hηB ⟨hη, h⟩
    refine ⟨(positiveCone V).convex hξ hη ha hb hab, fun ⟨_, hs_comb⟩ ↦ ?_⟩
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab
      subst hab
      simp only [zero_smul, one_smul, zero_add] at hs_comb
      exact hsη_gt.not_ge hs_comb
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · rw [add_zero] at hab
      subst hab
      simp only [one_smul, zero_smul, add_zero] at hs_comb
      exact hsξ_gt.not_ge hs_comb
    rw [hs_lin hξ hη ha_pos.le hb_pos.le] at hs_comb
    have ha_ne : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha_pos).ne'
    have hb_ne : ENNReal.ofReal b ≠ 0 := (ENNReal.ofReal_pos.mpr hb_pos).ne'
    have hsξ_ne_top : s ξ ≠ ⊤ := by
      intro htop
      rw [htop, ENNReal.mul_top ha_ne, top_add] at hs_comb
      exact absurd hs_comb (by simp)
    have hsη_ne_top : s η ≠ ⊤ := by
      intro htop
      rw [htop, ENNReal.mul_top hb_ne, add_top] at hs_comb
      exact absurd hs_comb (by simp)
    have hξ_toReal : 1 < (s ξ).toReal := by
      change (1 : ℝ≥0∞).toReal < (s ξ).toReal
      exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hsξ_ne_top).mpr hsξ_gt
    have hη_toReal : 1 < (s η).toReal := by
      change (1 : ℝ≥0∞).toReal < (s η).toReal
      exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hsη_ne_top).mpr hsη_gt
    have hcomb_real : a * (s ξ).toReal + b * (s η).toReal ≤ 1 := by
      have heq : ENNReal.ofReal (a * (s ξ).toReal + b * (s η).toReal) =
          ENNReal.ofReal a * s ξ + ENNReal.ofReal b * s η := by
        rw [ENNReal.ofReal_add (mul_nonneg ha_pos.le ENNReal.toReal_nonneg)
          (mul_nonneg hb_pos.le ENNReal.toReal_nonneg),
          ENNReal.ofReal_mul ha_pos.le, ENNReal.ofReal_mul hb_pos.le,
          ENNReal.ofReal_toReal hsξ_ne_top, ENNReal.ofReal_toReal hsη_ne_top]
      exact ENNReal.ofReal_le_one.mp (heq ▸ hs_comb)
    nlinarith
  have hξ₀_mem : ξ₀ ∈ B := by
    refine ⟨hξ₀, ?_⟩
    dsimp [s]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ mul_nonneg (ht_pos n).le (hξ₀ (v n) (hv_pos n))) ht_sum,
      ht_tsum, ENNReal.ofReal_one]
  exact ⟨B, PointedCone.isChapeau_iff.mpr ⟨sep_subset _ _, hB_compact, hB_conv, hCB_conv⟩, hξ₀_mem⟩

end OrderedAddCommGroup

/-- **Lemma 2** of Monod (`arXiv:2512.10646`): for any ordered real
vector space `V` and countable subset `A ⊆ V⁺`, the dual positive cone
`WeakAlgDual.positiveCone (orderIdeal A)` in the weak-* algebraic dual of `orderIdeal A` is
well-capped. -/
theorem isWellCapped_positiveCone_orderIdeal {V : Type*}
    [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V] [Module ℝ V] [PosSMulMono ℝ V]
    {A : Set V} (hA_pos : ∀ a ∈ A, 0 ≤ a) (hA_count : A.Countable) :
    PointedCone.IsWellCapped (positiveCone (orderIdeal A)) := by
  let W := orderIdeal A
  let A_W : Set W := {w : W | (w : V) ∈ A}
  have hAW_pos : ∀ a ∈ A_W, 0 ≤ a := fun a ha ↦ hA_pos (a : V) ha
  have hAW_count : A_W.Countable := hA_count.preimage Subtype.val_injective
  have hAW_dom : ∀ u : W, ∃ (q : ℕ) (a : Fin q → W),
      (∀ i, a i ∈ A_W) ∧ -∑ i, a i ≤ u ∧ u ≤ ∑ i, a i := by
    intro u
    obtain ⟨q, a, ha, h1, h2⟩ := (mem_orderIdeal_iff_exists_fin hA_pos).mp u.2
    refine ⟨q, fun i ↦ ⟨a i, mem_orderIdeal_of_mem (ha i)⟩, fun i ↦ ha i, ?_, ?_⟩
    · change ((-∑ i, (⟨a i, mem_orderIdeal_of_mem (ha i)⟩ : W) : W) : V) ≤ (u : V)
      simpa only [Submodule.coe_neg, Submodule.coe_sum] using h1
    · change (u : V) ≤ ((∑ i, (⟨a i, mem_orderIdeal_of_mem (ha i)⟩ : W) : W) : V)
      simpa only [Submodule.coe_sum] using h2
  exact isWellCapped_positiveCone_of_countable_dominating hAW_pos hAW_count hAW_dom

/-- Non-degenerate witness for Lemma 2: on the infinite-dimensional
ordered vector space `ℕ →₀ ℝ`, the countably infinite positive basis `A = {δ_n | n ∈ ℕ}`
satisfies `orderIdeal A = ⊤` and `WeakAlgDual.positiveCone (orderIdeal A)` is well-capped. -/
theorem exists_nondegenerate_isWellCapped_positiveCone_orderIdeal :
    let A : Set (ℕ →₀ ℝ) := Set.range fun n : ℕ ↦ Finsupp.single n (1 : ℝ)
    (∀ a ∈ A, 0 ≤ a) ∧ A.Countable ∧ A.Infinite ∧ orderIdeal A = ⊤ ∧
      PointedCone.IsWellCapped (positiveCone (orderIdeal A)) := by
  intro A
  have hA_pos : ∀ a ∈ A, 0 ≤ a := by
    rintro _ ⟨n, rfl⟩
    exact Finsupp.single_nonneg.mpr zero_le_one
  have hA_count : A.Countable := Set.countable_range _
  have hA_inf : A.Infinite :=
    Set.infinite_range_of_injective (Finsupp.single_left_injective one_ne_zero)
  have hA_top : orderIdeal A = ⊤ := by
    rw [eq_top_iff]
    intro f _
    let l : List (ℕ →₀ ℝ) :=
      (f.support.toList.map fun n ↦ List.replicate ⌈|f n|⌉₊ (Finsupp.single n (1 : ℝ))).flatten
    have hl_mem : ∀ a ∈ l, a ∈ A := by
      intro a ha
      dsimp only [l] at ha
      rw [List.mem_flatten] at ha
      obtain ⟨t, ht, hat⟩ := ha
      rw [List.mem_map] at ht
      obtain ⟨n, _, rfl⟩ := ht
      rw [List.mem_replicate] at hat
      exact hat.2 ▸ ⟨n, rfl⟩
    have hl_sum : l.sum = ∑ n ∈ f.support, Finsupp.single n (⌈|f n|⌉₊ : ℝ) := by
      dsimp only [l]
      rw [List.sum_flatten, List.map_map, Finset.sum_map_toList]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp [List.sum_replicate, Finsupp.smul_single]
    have h_le : ∀ m : ℕ, |f m| ≤ l.sum m := by
      intro m
      rw [hl_sum]
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
      by_cases hm : m ∈ f.support
      · rw [Finset.sum_eq_single m]
        · simp only [Finsupp.single_eq_same]
          exact Nat.le_ceil |f m|
        · intro b _ hbm
          exact Finsupp.single_eq_of_ne hbm.symm
        · intro hm'
          exact absurd hm hm'
      · have hfm : f m = 0 := Finsupp.notMem_support_iff.mp hm
        rw [hfm, abs_zero]
        refine Finset.sum_nonneg fun b _ ↦ ?_
        exact Finsupp.single_nonneg.mpr (Nat.cast_nonneg _) m
    refine (mem_orderIdeal_iff_exists_list hA_pos).mpr ⟨l, hl_mem, ?_, ?_⟩
    · intro m
      exact neg_le_of_abs_le (h_le m)
    · intro m
      exact le_of_abs_le (h_le m)
  exact ⟨hA_pos, hA_count, hA_inf, hA_top, isWellCapped_positiveCone_orderIdeal hA_pos hA_count⟩

end

end WeakAlgDual

end Papers.arxiv_2512_10646
