module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Li, Ankang Sun, Zunyu Wang, Yu Zhou,
   "Bin Packing and Covering: Pushing the Frontier on the Maximin Share Fairness",
   arXiv:2510.04425, https://arxiv.org/abs/2510.04425. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04425.CoveringOrdinalBase

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Piecewise-Linear Weight Function and Core Decomposition for `3 / 4`-OMMS

This module defines the parameterized piecewise-linear weight function `weightFn` (`W_t`) and the
five-bucket core bin-covering decomposition used in the proof of Theorem 2 (`thm:cover:ordinal`,
`arXiv:2510.04425`).

## Main definitions

* `weightFn`: continuous piecewise-linear weight function `W_t` (`0 < t ≤ 1 / 3`).
* `FivePart`, `FivePart.Valid`: five-bucket threshold partition `(U, H, M, K, L)`.
* `hmBins`, `hmDeficits`, `DeficitsCovered`: deficit-covering predicate for `H` and `M`.

## Main results

* `weightFn_mono`, `weightFn_symm`, `one_le_sum_weightFn_of_one_le_sum`: monotonicity,
  `W_t(x) + W_t(1 - x) = 1`, and superadditivity on unit-covered bins.
* `extract_covered_core`: extracts disjoint unit-covered core bins of weight `≤ 4 / 3` each and
  records residual `L_rem` extension lemmas.
-/

public section

namespace Papers.arxiv_2510_04425

section WeightFunction

/-- Continuous piecewise-linear weight function `W_t(x)` for `t ∈ (0, 1 / 3]`:
* `[0, t]`: `x / (3 t)`,
* `[t, (1 - t) / 2]`: `1 / 3`,
* `[(1 - t) / 2, (1 + t) / 2]`: `1 / 2 + (x - 1 / 2) / (3 t)`,
* `[(1 + t) / 2, 1 - t]`: `2 / 3`,
* `[1 - t, 1]`: `1 - (1 - x) / (3 t)`. -/
noncomputable def weightFn (t x : ℝ) : ℝ :=
  if x ≤ t then x / (3 * t)
  else if x ≤ (1 - t) / 2 then 1 / 3
  else if x ≤ (1 + t) / 2 then 1 / 2 + (x - 1 / 2) / (3 * t)
  else if x ≤ 1 - t then 2 / 3
  else 1 - (1 - x) / (3 * t)

theorem weightFn_one_third (x : ℝ) : weightFn (1 / 3) x = x := by
  unfold weightFn
  split_ifs <;> linarith

theorem weightFn_of_le_t {t x : ℝ} (hx : x ≤ t) : weightFn t x = x / (3 * t) := by
  unfold weightFn; exact ite_eq_left hx

theorem weightFn_of_K {t x : ℝ} (ht : 0 < t) (hx1 : t ≤ x) (hx2 : x ≤ (1 - t) / 2) :
    weightFn t x = 1 / 3 := by
  unfold weightFn
  split_ifs with h1
  · have hEq : x = t := le_antisymm h1 hx1
    rw [hEq]; field_simp
  · rfl

theorem weightFn_of_M {t x : ℝ} (ht : 0 < t) (ht3 : t ≤ 1 / 3)
    (hx1 : (1 - t) / 2 ≤ x) (hx2 : x ≤ (1 + t) / 2) :
    weightFn t x = 1 / 2 + (x - 1 / 2) / (3 * t) := by
  unfold weightFn
  split_ifs with h1 h2
  · have hEq : t = 1 / 3 := by linarith
    have hxEq : x = 1 / 3 := by linarith
    subst hEq; subst hxEq; norm_num
  · have hEq : x = (1 - t) / 2 := le_antisymm h2 hx1
    rw [hEq]; field_simp; ring
  · rfl

theorem weightFn_of_H {t x : ℝ} (ht : 0 < t) (ht3 : t ≤ 1 / 3) (hx : 1 - t ≤ x) :
    weightFn t x = 1 - (1 - x) / (3 * t) := by
  unfold weightFn
  split_ifs with h1 h2 h3 h4
  · linarith
  · linarith
  · have hEq : t = 1 / 3 := by linarith
    have hxEq : x = 2 / 3 := by linarith
    subst hEq; subst hxEq; norm_num
  · have hEq : x = 1 - t := le_antisymm h4 hx
    rw [hEq]; field_simp; ring
  · rfl

theorem weightFn_mono {t : ℝ} (ht : 0 < t) (ht3 : t ≤ 1 / 3) : Monotone (weightFn t) := by
  intro x y hxy
  have h3t : 0 < 3 * t := by linarith
  -- Multiply both sides by `3 * t > 0` to reduce to linear inequalities.
  suffices h : 3 * t * weightFn t x ≤ 3 * t * weightFn t y from le_of_mul_le_mul_left h h3t
  have hmul : ∀ z : ℝ, 3 * t * weightFn t z =
      if z ≤ t then z
      else if z ≤ (1 - t) / 2 then t
      else if z ≤ (1 + t) / 2 then 3 * t / 2 + (z - 1 / 2)
      else if z ≤ 1 - t then 2 * t
      else 3 * t - (1 - z) := by
    intro z
    unfold weightFn
    split_ifs <;> field_simp
  rw [hmul x, hmul y]
  split_ifs <;> linarith

theorem weightFn_nonneg {t x : ℝ} (ht : 0 < t) (ht3 : t ≤ 1 / 3) (hx : 0 ≤ x) :
    0 ≤ weightFn t x := by
  have h0 : weightFn t 0 = 0 := by rw [weightFn_of_le_t ht.le]; simp
  rw [← h0]
  exact weightFn_mono ht ht3 hx

theorem weightFn_le_one {t x : ℝ} (ht : 0 < t) (ht3 : t ≤ 1 / 3) (hx : x ≤ 1) :
    weightFn t x ≤ 1 := by
  have h1 : weightFn t 1 = 1 := by rw [weightFn_of_H ht ht3 (by linarith)]; simp
  rw [← h1]
  exact weightFn_mono ht ht3 hx

theorem weightFn_le_two_thirds {t x : ℝ} (ht : 0 < t) (ht3 : t ≤ 1 / 3) (hx : x ≤ 1 - t) :
    weightFn t x ≤ 2 / 3 := by
  have h1 : weightFn t (1 - t) = 2 / 3 := by
    rw [weightFn_of_H ht ht3 le_rfl]; field_simp; ring
  rw [← h1]
  exact weightFn_mono ht ht3 hx

theorem weightFn_symm {t x : ℝ} (ht : 0 < t) (ht3 : t ≤ 1 / 3) :
    weightFn t x + weightFn t (1 - x) = 1 := by
  have h3t : 0 < 3 * t := by linarith
  suffices h : 3 * t * (weightFn t x + weightFn t (1 - x)) = 3 * t * 1 from
    mul_left_cancel₀ (ne_of_gt h3t) h
  have hmul : ∀ z : ℝ, 3 * t * weightFn t z =
      if z ≤ t then z
      else if z ≤ (1 - t) / 2 then t
      else if z ≤ (1 + t) / 2 then 3 * t / 2 + (z - 1 / 2)
      else if z ≤ 1 - t then 2 * t
      else 3 * t - (1 - z) := by
    intro z; unfold weightFn; split_ifs <;> field_simp
  rw [mul_add, hmul x, hmul (1 - x)]
  split_ifs <;> linarith

/-- **Superadditivity of `W_t` on unit-covered bins**: if `B` is a bundle of items with sizes in
`[0, 1]` and total size `≥ 1`, then `∑ e ∈ B, W_t(s e) ≥ 1`. -/
theorem one_le_sum_weightFn_of_one_le_sum {m : ℕ} {t : ℝ} (ht : 0 < t) (ht3 : t ≤ 1 / 3)
    {s : Fin m → ℝ} {B : Finset (Fin m)} (hs_nonneg : ∀ e ∈ B, 0 ≤ s e)
    (hsum : 1 ≤ ∑ e ∈ B, s e) :
    1 ≤ ∑ e ∈ B, weightFn t (s e) := by
  let Big := B.filter fun e => t < s e
  let Sml := B.filter fun e => s e ≤ t
  have hdisj : Disjoint Big Sml := by
    refine Finset.disjoint_left.2 fun e h1 h2 => ?_
    linarith [(Finset.mem_filter.1 h1).2, (Finset.mem_filter.1 h2).2]
  have hunion : Big ∪ Sml = B := by
    ext e
    simp only [Big, Sml, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hlt : t < s e
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, not_lt.1 hlt⟩
  have hsplit_s : ∑ e ∈ Big, s e + ∑ e ∈ Sml, s e = ∑ e ∈ B, s e := by
    rw [← Finset.sum_union hdisj, hunion]
  have hsplit_w : ∑ e ∈ Big, weightFn t (s e) + ∑ e ∈ Sml, weightFn t (s e) =
      ∑ e ∈ B, weightFn t (s e) := by
    rw [← Finset.sum_union hdisj, hunion]
  have hSml_w : ∑ e ∈ Sml, weightFn t (s e) = (∑ e ∈ Sml, s e) / (3 * t) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun e he => weightFn_of_le_t (Finset.mem_filter.1 he).2
  have hBig_ge : ∀ e ∈ Big, (1 / 3 : ℝ) ≤ weightFn t (s e) := by
    intro e he
    have ht_w : weightFn t t = 1 / 3 := by rw [weightFn_of_le_t le_rfl]; field_simp
    rw [← ht_w]
    exact weightFn_mono ht ht3 (Finset.mem_filter.1 he).2.le
  have hSml_nonneg : 0 ≤ ∑ e ∈ Sml, s e :=
    Finset.sum_nonneg fun e he => hs_nonneg e (Finset.mem_filter.1 he).1
  have h3t : 0 < 3 * t := by linarith
  by_cases h3 : 3 ≤ Big.card
  · have hBig_sum : (1 : ℝ) ≤ ∑ e ∈ Big, weightFn t (s e) := by
      calc (1 : ℝ) ≤ (Big.card : ℝ) * (1 / 3 : ℝ) := by
            have : (3 : ℝ) ≤ (Big.card : ℝ) := Nat.cast_le.2 h3
            linarith
        _ = ∑ _e ∈ Big, (1 / 3 : ℝ) := by simp
        _ ≤ ∑ e ∈ Big, weightFn t (s e) := Finset.sum_le_sum hBig_ge
    have hSml_w_nn : 0 ≤ ∑ e ∈ Sml, weightFn t (s e) := by
      rw [hSml_w]; positivity
    linarith
  · by_cases h0 : Big.card = 0
    · rw [Finset.card_eq_zero.1 h0, Finset.sum_empty] at hsplit_s hsplit_w
      rw [← hsplit_w, zero_add, hSml_w]
      rw [one_le_div h3t]
      linarith
    · by_cases h1 : Big.card = 1
      · obtain ⟨a, haEq⟩ := Finset.card_eq_one.1 h1
        have haBig : a ∈ Big := by rw [haEq]; simp
        have ha_gt : t < s a := (Finset.mem_filter.1 haBig).2
        rw [haEq, Finset.sum_singleton] at hsplit_s hsplit_w
        have hone : 1 ≤ weightFn t (s a) + (1 - s a) / (3 * t) := by
          suffices h : 3 * t ≤ 3 * t * (weightFn t (s a) + (1 - s a) / (3 * t)) by
            exact le_of_mul_le_mul_left (by simpa using h) h3t
          unfold weightFn
          split_ifs <;> (field_simp; linarith)
        have hSge : (1 - s a) / (3 * t) ≤ (∑ e ∈ Sml, s e) / (3 * t) :=
          div_le_div_of_nonneg_right (by linarith) h3t.le
        linarith
      · have h2 : Big.card = 2 := by omega
        obtain ⟨a, b, hab, hEq⟩ := Finset.card_eq_two.1 h2
        have haBig : a ∈ Big := by rw [hEq]; simp
        have hbBig : b ∈ Big := by rw [hEq]; simp
        rw [hEq, Finset.sum_pair hab] at hsplit_s hsplit_w
        have hSml_w_nn : 0 ≤ ∑ e ∈ Sml, weightFn t (s e) := by rw [hSml_w]; positivity
        by_cases hsum_ab : 1 ≤ s a + s b
        · have hsym := weightFn_symm (x := s b) ht ht3
          have hma : weightFn t (1 - s b) ≤ weightFn t (s a) :=
            weightFn_mono ht ht3 (by linarith)
          linarith
        · by_cases ha_hi : (1 + t) / 2 < s a
          · have hwa : (2 / 3 : ℝ) ≤ weightFn t (s a) := by
              have hval : weightFn t ((1 + t) / 2) = 2 / 3 := by
                rw [weightFn_of_M ht ht3 (by linarith) le_rfl]; field_simp; ring
              rw [← hval]; exact weightFn_mono ht ht3 ha_hi.le
            linarith [hBig_ge b hbBig]
          · by_cases hb_hi : (1 + t) / 2 < s b
            · have hwb : (2 / 3 : ℝ) ≤ weightFn t (s b) := by
                have hval : weightFn t ((1 + t) / 2) = 2 / 3 := by
                  rw [weightFn_of_M ht ht3 (by linarith) le_rfl]; field_simp; ring
                rw [← hval]; exact weightFn_mono ht ht3 hb_hi.le
              linarith [hBig_ge a haBig]
            · -- Both `s a, s b ∈ (t, (1 + t) / 2]`: use `3t * W_t(x) - x ≥ 3t/2 - 1/2`.
              have hkey : ∀ x : ℝ, t < x → x ≤ (1 + t) / 2 →
                  3 * t / 2 - 1 / 2 ≤ 3 * t * weightFn t x - x := by
                intro x hx1 hx2
                unfold weightFn
                split_ifs <;> (field_simp; linarith)
              have hka := hkey (s a) (Finset.mem_filter.1 haBig).2 (not_lt.1 ha_hi)
              have hkb := hkey (s b) (Finset.mem_filter.1 hbBig).2 (not_lt.1 hb_hi)
              suffices h : 3 * t ≤ 3 * t * (∑ e ∈ B, weightFn t (s e)) from
                le_of_mul_le_mul_left (by simpa using h) h3t
              have hS3t : 3 * t * (∑ e ∈ Sml, weightFn t (s e)) = ∑ e ∈ Sml, s e := by
                rw [hSml_w]; field_simp
              rw [← hsplit_w, mul_add, mul_add, hS3t]
              linarith

end WeightFunction

/-! ### Threshold Weight Theorem and Theorem 2 (`thm:cover:ordinal`) -/

section ThresholdWeight

/-- Minimal subset lemma: if a pool `S` of items with sizes in `(0, t]` sums to at least `δ > 0`,
there exists a subset `S' ⊆ S` with `δ ≤ s(S') < δ + t`. -/
theorem exists_minimal_cover_subset {m : ℕ} {s : Fin m → ℝ} {t δ : ℝ}
    (hδ : 0 < δ) {S : Finset (Fin m)}
    (hs_pos : ∀ e ∈ S, 0 < s e) (hs_le : ∀ e ∈ S, s e ≤ t)
    (hsum : δ ≤ ∑ e ∈ S, s e) :
    ∃ S' ⊆ S, δ ≤ ∑ e ∈ S', s e ∧ ∑ e ∈ S', s e < δ + t := by
  classical
  let cands : Finset (Finset (Fin m)) := S.powerset.filter fun T => δ ≤ ∑ e ∈ T, s e
  have hcands_ne : cands.Nonempty :=
    ⟨S, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.Subset.rfl, hsum⟩⟩
  obtain ⟨S', hS'mem, hS'min⟩ := Finset.exists_min_image cands Finset.card hcands_ne
  have hS'sub : S' ⊆ S := Finset.mem_powerset.1 (Finset.mem_filter.1 hS'mem).1
  have hS'ge : δ ≤ ∑ e ∈ S', s e := (Finset.mem_filter.1 hS'mem).2
  have hS'ne : S'.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hS'ge
    linarith
  obtain ⟨e₀, he₀⟩ := hS'ne
  have herase_lt : ∑ e ∈ S'.erase e₀, s e < δ := by
    by_contra hge
    have hmem : S'.erase e₀ ∈ cands :=
      Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ((Finset.erase_subset _ _).trans hS'sub),
        not_lt.1 hge⟩
    have hle := hS'min (S'.erase e₀) hmem
    have hcard_lt : (S'.erase e₀).card < S'.card := Finset.card_erase_lt_of_mem he₀
    omega
  have hadd : ∑ e ∈ S'.erase e₀, s e + s e₀ = ∑ e ∈ S', s e := by
    rw [add_comm]; exact Finset.add_sum_erase S' s he₀
  have _ := hs_pos
  exact ⟨S', hS'sub, hS'ge, by linarith [hs_le e₀ (hS'sub he₀)]⟩

/-- Greedy packing of a small-item pool `L` (`0 < s e ≤ 1 / 3`) together with an optional seed
bundle `Q` (`s(Q) ≤ 4 / 3`): produces `k` bins covering `1` such that `s(Q ∪ L) ≤ (4 / 3) * k + 1`.
-/
theorem greedy_pack_at_one_third {m : ℕ} {s : Fin m → ℝ}
    (hs_pos : ∀ e, 0 < s e) {Q L : Finset (Fin m)} (hdisjQL : Disjoint Q L)
    (hQ_le : ∑ e ∈ Q, s e ≤ 4 / 3) (hL_le : ∀ e ∈ L, s e ≤ 1 / 3) :
    ∃ k : ℕ, CanCover 1 s (Q ∪ L) k ∧
      (∑ e ∈ Q ∪ L, s e) ≤ (4 / 3 : ℝ) * (k : ℝ) + 1 := by
  classical
  -- First prove the seedless case (`Q = ∅`) by strong induction on `L.card`.
  have hL_only : ∀ (N : ℕ) (S : Finset (Fin m)), S.card = N →
      (∀ e ∈ S, s e ≤ 1 / 3) →
      ∃ k : ℕ, CanCover 1 s S k ∧ ∑ e ∈ S, s e ≤ (4 / 3 : ℝ) * (k : ℝ) + 1 := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro S hN hS
      by_cases hlt : ∑ e ∈ S, s e < 1
      · exact ⟨0, canCover_zero 1 s S, by simp; linarith⟩
      · obtain ⟨B, hBsub, hBge, hBlt⟩ := exists_minimal_cover_subset zero_lt_one
          (fun e _ => hs_pos e) hS (not_lt.1 hlt)
        have hBne : B.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, Finset.sum_empty] at hBge; linarith
        have hcard_lt : (S \ B).card < N := by
          rw [Finset.card_sdiff_of_subset hBsub, hN]
          have := Finset.card_pos.2 hBne
          have := Finset.card_le_card hBsub
          omega
        obtain ⟨k, hkcov, hksum⟩ := ih (S \ B).card hcard_lt (S \ B) rfl
          (fun e he => hS e (Finset.sdiff_subset he))
        have hcov1 : CanCover 1 s B 1 :=
          ⟨fun _ => B, fun _ => Finset.Subset.rfl,
            fun a b hab => (hab (Subsingleton.elim a b)).elim, fun _ => hBge⟩
        have hcov : CanCover 1 s S (1 + k) := by
          have hunion : B ∪ (S \ B) = S := Finset.union_sdiff_of_subset hBsub
          rw [← hunion]
          exact canCover_union_add Finset.disjoint_sdiff hcov1 hkcov
        have hsplit : ∑ e ∈ B, s e + ∑ e ∈ S \ B, s e = ∑ e ∈ S, s e := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hBsub]
        refine ⟨1 + k, hcov, ?_⟩
        push_cast; linarith
  by_cases hQ1 : 1 ≤ ∑ e ∈ Q, s e
  · obtain ⟨k, hkcov, hksum⟩ := hL_only L.card L rfl hL_le
    have hcovQ : CanCover 1 s Q 1 :=
      ⟨fun _ => Q, fun _ => Finset.Subset.rfl, fun a b hab => (hab (Subsingleton.elim a b)).elim,
        fun _ => hQ1⟩
    refine ⟨1 + k, canCover_union_add hdisjQL hcovQ hkcov, ?_⟩
    rw [Finset.sum_union hdisjQL]; push_cast; linarith
  · by_cases hQL1 : 1 ≤ ∑ e ∈ Q, s e + ∑ e ∈ L, s e
    · have hδ : 0 < 1 - ∑ e ∈ Q, s e := by linarith
      obtain ⟨L₁, hL₁sub, hL₁ge, hL₁lt⟩ := exists_minimal_cover_subset hδ
        (fun e _ => hs_pos e) hL_le (by linarith)
      obtain ⟨k, hkcov, hksum⟩ := hL_only (L \ L₁).card (L \ L₁) rfl
        (fun e he => hL_le e (Finset.sdiff_subset he))
      have hdisj1 : Disjoint (Q ∪ L₁) (L \ L₁) :=
        Finset.disjoint_union_left.2
          ⟨hdisjQL.mono_right Finset.sdiff_subset, Finset.disjoint_sdiff⟩
      have hunion : (Q ∪ L₁) ∪ (L \ L₁) = Q ∪ L := by
        rw [Finset.union_assoc, Finset.union_sdiff_of_subset hL₁sub]
      have hcov1 : CanCover 1 s (Q ∪ L₁) 1 :=
        ⟨fun _ => Q ∪ L₁, fun _ => Finset.Subset.rfl,
          fun a b hab => (hab (Subsingleton.elim a b)).elim,
          fun _ => by rw [Finset.sum_union (hdisjQL.mono_right hL₁sub)]; linarith⟩
      refine ⟨1 + k, hunion ▸ canCover_union_add hdisj1 hcov1 hkcov, ?_⟩
      rw [← hunion, Finset.sum_union hdisj1, Finset.sum_union (hdisjQL.mono_right hL₁sub)]
      push_cast; linarith
    · refine ⟨0, canCover_zero 1 s (Q ∪ L), ?_⟩
      rw [Finset.sum_union hdisjQL]; simp; linarith

/-- A 5-bucket partition `(U, H, M, K, L)` of `A`. -/
structure FivePart (m : ℕ) where
  /-- Upper-medium items in `(1 / 2, 1 - t]`, paired greedily with one another. -/
  U : Finset (Fin m)
  /-- Heavy items in `[1 - t, 1]`, each opening a singleton bin. -/
  H : Finset (Fin m)
  /-- Medium items in `[(1 - t) / 2, 1 / 2]`, paired greedily into bins. -/
  M : Finset (Fin m)
  /-- Intermediate items in `[t, (1 - t) / 2]` available to cover bin deficits one-for-one. -/
  K : Finset (Fin m)
  /-- Light items in `(0, t]` available to cover remaining bin deficits additively. -/
  L : Finset (Fin m)

/-- Validity of a 5-bucket partition of `A` at threshold `t ∈ (0, 1 / 3]`. -/
@[expose] def FivePart.Valid {m : ℕ} (s : Fin m → ℝ) (A : Finset (Fin m)) (t : ℝ)
    (P : FivePart m) : Prop :=
  Disjoint P.U P.H ∧ Disjoint P.U P.M ∧ Disjoint P.U P.K ∧ Disjoint P.U P.L ∧
  Disjoint P.H P.M ∧ Disjoint P.H P.K ∧ Disjoint P.H P.L ∧
  Disjoint P.M P.K ∧ Disjoint P.M P.L ∧ Disjoint P.K P.L ∧
  P.U ∪ P.H ∪ P.M ∪ P.K ∪ P.L = A ∧
  (∀ e ∈ P.U, 1 / 2 < s e ∧ s e ≤ 1 - t) ∧
  (∀ e ∈ P.H, 1 - t ≤ s e ∧ s e ≤ 1) ∧
  (∀ e ∈ P.M, (1 - t) / 2 ≤ s e ∧ s e ≤ 1 / 2) ∧
  (∀ e ∈ P.K, t ≤ s e ∧ s e ≤ (1 - t) / 2) ∧
  (∀ e ∈ P.L, 0 < s e ∧ s e ≤ t)

/-- The list of `H`-singleton and `M`-pair bins in state `P`. -/
noncomputable def hmBins {m : ℕ} (s : Fin m → ℝ) (H M : Finset (Fin m)) :
    List (Finset (Fin m)) :=
  (descSort s H).map ({·}) ++ (pairList (descSort s M)).map (fun p => {p.1, p.2})

/-- The positive deficits `1 - s(B)` of incomplete bins in `hmBins s H M`. -/
noncomputable def hmDeficits {m : ℕ} (s : Fin m → ℝ) (H M : Finset (Fin m)) : List ℝ :=
  ((hmBins s H M).map fun B => 1 - ∑ e ∈ B, s e).filter fun δ => 0 < δ

/-- If every `H`-item has size `1` and every `M`-item has size `1 / 2`, then `hmDeficits s H M` is
empty. -/
theorem hmDeficits_eq_nil_of_eq_one_half {m : ℕ} {s : Fin m → ℝ} {H M : Finset (Fin m)}
    (hH : ∀ y ∈ H, s y = 1) (hM : ∀ y ∈ M, s y = 1 / 2) : hmDeficits s H M = [] := by
  classical
  rw [hmDeficits, List.eq_nil_iff_forall_not_mem]
  intro δ hδ
  obtain ⟨hmem, hpos⟩ := List.mem_filter.1 hδ
  obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hmem
  have hpos' : 0 < 1 - ∑ e ∈ B, s e := of_decide_eq_true hpos
  have hMpart := pairList_disjoint_and_partition (descSort s M) (descSort_nodup s M)
  rcases List.mem_append.1 hB with hHmem | hMmem
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hHmem
    rw [Finset.sum_singleton, hH h ((mem_descSort _ _ h).1 hh)] at hpos'
    linarith
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hMmem
    rw [Finset.sum_pair (hMpart.1 p hp),
      hM p.1 ((mem_descSort _ _ _).1 ((hMpart.2.2.2 p.1).2 (Or.inl ⟨p, hp, by simp⟩))),
      hM p.2 ((mem_descSort _ _ _).1 ((hMpart.2.2.2 p.2).2 (Or.inl ⟨p, hp, by simp⟩)))] at hpos'
    linarith

/-- Every deficit in `hmDeficits s H M` is at most `t` when `H` has sizes `≥ 1 - t` and `M` has
sizes `≥ (1 - t) / 2`. -/
theorem hmDeficits_mem_le {m : ℕ} {s : Fin m → ℝ} {H M : Finset (Fin m)} {t : ℝ}
    (hH : ∀ h ∈ H, 1 - t ≤ s h) (hM : ∀ y ∈ M, (1 - t) / 2 ≤ s y)
    {δ : ℝ} (hδ : δ ∈ hmDeficits s H M) : δ ≤ t := by
  classical
  obtain ⟨B, hB, hEq⟩ := List.mem_map.1 (List.mem_filter.1 hδ).1
  rw [← hEq]
  rcases List.mem_append.1 hB with hHmem | hMmem
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hHmem
    rw [Finset.sum_singleton]
    linarith [hH h ((mem_descSort _ _ h).1 hh)]
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hMmem
    have hMp := pairList_disjoint_and_partition (descSort s M) (descSort_nodup s M)
    rw [Finset.sum_pair (hMp.1 p hp)]
    have hp1 := hM p.1 ((mem_descSort _ _ _).1 ((hMp.2.2.2 p.1).2 (Or.inl ⟨p, hp, by simp⟩)))
    have hp2 := hM p.2 ((mem_descSort _ _ _).1 ((hMp.2.2.2 p.2).2 (Or.inl ⟨p, hp, by simp⟩)))
    linarith

/-- `DeficitsCovered s ds k L` means `min k ds.length` deficits in `ds` can be assigned to `K`-items
and the remaining deficits can be covered by pairwise disjoint subsets of `L`. -/
@[expose] def DeficitsCovered {m : ℕ} (s : Fin m → ℝ) (ds : List ℝ) (k : ℕ)
    (L : Finset (Fin m)) : Prop :=
  ∃ Kidx : Finset (Fin ds.length),
    Kidx.card = min k ds.length ∧
    ∃ f : Fin ds.length → Finset (Fin m),
      (∀ i, i ∉ Kidx → f i ⊆ L) ∧
      (∀ i, i ∈ Kidx → f i = ∅) ∧
      Pairwise (fun i j => Disjoint (f i) (f j)) ∧
      ∀ i, i ∉ Kidx → ds[i] ≤ ∑ e ∈ f i, s e

theorem deficitsCovered_of_perm {m : ℕ} {s : Fin m → ℝ} {ds₁ ds₂ : List ℝ}
    (hperm : ds₁.Perm ds₂) {k : ℕ} {L : Finset (Fin m)} :
    DeficitsCovered s ds₁ k L → DeficitsCovered s ds₂ k L := by
  classical
  -- Construct a bijection `e : Fin ds₁.length ≃ Fin ds₂.length` with `ds₂[e i] = ds₁[i]`.
  have hex_equiv : ∃ e : Fin ds₁.length ≃ Fin ds₂.length, ∀ i, ds₂[e i] = ds₁[i] := by
    induction hperm with
    | nil => exact ⟨Equiv.refl _, fun i => i.elim0⟩
    | @cons x l₁ l₂ _ ih =>
      obtain ⟨e, he⟩ := ih
      let f : Fin (x :: l₁).length → Fin (x :: l₂).length := fun i =>
        if h : i.val = 0 then ⟨0, by simp⟩
        else ⟨(e ⟨i.val - 1, by have hi : i.val < l₁.length + 1 := i.isLt; omega⟩).val + 1,
          by simp⟩
      let g : Fin (x :: l₂).length → Fin (x :: l₁).length := fun j =>
        if h : j.val = 0 then ⟨0, by simp⟩
        else ⟨(e.symm ⟨j.val - 1, by
          have hj : j.val < l₂.length + 1 := j.isLt; omega⟩).val + 1, by simp⟩
      let e' : Fin (x :: l₁).length ≃ Fin (x :: l₂).length := {
        toFun := f
        invFun := g
        left_inv := fun i => by
          rcases i with ⟨v, hv⟩
          cases v with
          | zero => simp [f, g]
          | succ v =>
            have hlt : v < l₁.length := by simp at hv; omega
            have hne : (e ⟨v, hlt⟩).val + 1 ≠ 0 := Nat.succ_ne_zero _
            simp only [f, g, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, hne]
            apply Fin.ext; dsimp
            have := e.symm_apply_apply ⟨v, hlt⟩
            exact congrArg (· + 1) (congrArg Fin.val this)
        right_inv := fun j => by
          rcases j with ⟨v, hv⟩
          cases v with
          | zero => simp [f, g]
          | succ v =>
            have hlt : v < l₂.length := by simp at hv; omega
            have hne : (e.symm ⟨v, hlt⟩).val + 1 ≠ 0 := Nat.succ_ne_zero _
            simp only [f, g, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, hne]
            apply Fin.ext; dsimp
            have := e.apply_symm_apply ⟨v, hlt⟩
            exact congrArg (· + 1) (congrArg Fin.val this)
      }
      refine ⟨e', fun i => ?_⟩
      rcases i with ⟨v, hv⟩
      cases v with
      | zero => simp [e', f]
      | succ v =>
        have hlt : v < l₁.length := by simp at hv; omega
        simpa [e', f] using he ⟨v, hlt⟩
    | @swap x y l =>
      let sw : Equiv.Perm (Fin (l.length + 2)) := Equiv.swap 0 1
      refine ⟨(finCongr (by simp)).trans (sw.trans (finCongr (by simp))), fun i => ?_⟩
      rcases i with ⟨v, hv⟩
      cases v with
      | zero => simp [sw]
      | succ v =>
        cases v with
        | zero => simp [sw]
        | succ v =>
          have h0 : (⟨v + 2, by simp at hv; omega⟩ : Fin (l.length + 2)) ≠ 0 := by
            simp [Fin.ext_iff]
          have h1 : (⟨v + 2, by simp at hv; omega⟩ : Fin (l.length + 2)) ≠ 1 := by
            simp [Fin.ext_iff]
          have hsw : sw ⟨v + 2, by simp at hv; omega⟩ = ⟨v + 2, by simp at hv; omega⟩ :=
            Equiv.swap_apply_of_ne_of_ne h0 h1
          simp [sw, hsw]
    | trans _ _ ih₁ ih₂ =>
      obtain ⟨e₁, he₁⟩ := ih₁
      obtain ⟨e₂, he₂⟩ := ih₂
      exact ⟨e₁.trans e₂, fun i => by simpa using (he₂ (e₁ i)).trans (he₁ i)⟩
  obtain ⟨e, he⟩ := hex_equiv
  rintro ⟨Kidx, hKcard, f, hfsub, hfempty, hfdisj, hfcov⟩
  refine ⟨Kidx.map e.toEmbedding, ?_, fun j => f (e.symm j), ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_map, hKcard, hperm.length_eq]
  · intro j hj
    exact hfsub (e.symm j) fun h => hj (Finset.mem_map.2 ⟨e.symm j, h, by simp⟩)
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
    simpa using hfempty i hi
  · intro a b hab
    exact hfdisj fun hEq => hab (e.symm.injective hEq)
  · intro j hj
    have hnot : e.symm j ∉ Kidx := fun h => hj (Finset.mem_map.2 ⟨e.symm j, h, by simp⟩)
    have hval := he (e.symm j)
    simp only [Equiv.apply_symm_apply] at hval
    rw [hval]
    exact hfcov (e.symm j) hnot

theorem hmDeficits_move_U_to_H {m : ℕ} {s : Fin m → ℝ} {H M : Finset (Fin m)} {x : Fin m}
    (hxH : x ∉ H) (hminH : ∀ h ∈ H, s x ≤ s h) (hx_lt : s x < 1) :
    (hmDeficits s (insert x H) M).Perm (hmDeficits s H M ++ [1 - s x]) := by
  have hmap : ((hmBins s (insert x H) M).map fun B => 1 - ∑ e ∈ B, s e) =
      ((descSort s H).map (fun e => 1 - s e) ++ [1 - s x]) ++
        ((pairList (descSort s M)).map fun p => 1 - (s p.1 + s p.2)) := by
    have hndM := pairList_disjoint_and_partition (descSort s M) (descSort_nodup s M)
    have hMmap : (((pairList (descSort s M)).map fun p => ({p.1, p.2} : Finset (Fin m))).map
        fun B => 1 - ∑ e ∈ B, s e) =
        (pairList (descSort s M)).map fun p => 1 - (s p.1 + s p.2) := by
      rw [List.map_map]
      exact List.map_congr_left fun p hp => by
        dsimp; rw [Finset.sum_pair (hndM.1 p hp)]
    have hHmap : ∀ S : Finset (Fin m), (((descSort s S).map ({·})).map fun B => 1 - ∑ e ∈ B, s e) =
        ((descSort s S).map s).map fun v => 1 - v := by
      intro S; simp [List.map_map]
    unfold hmBins
    rw [List.map_append, hHmap, map_descSort_insert_min s H hxH hminH, List.map_append,
      List.map_singleton, hMmap]
    simp [List.map_map]
  have hmap0 : ((hmBins s H M).map fun B => 1 - ∑ e ∈ B, s e) =
      (descSort s H).map (fun e => 1 - s e) ++
        ((pairList (descSort s M)).map fun p => 1 - (s p.1 + s p.2)) := by
    have hndM := pairList_disjoint_and_partition (descSort s M) (descSort_nodup s M)
    unfold hmBins
    rw [List.map_append, List.map_map, List.map_map]
    congr 1
    · exact List.map_congr_left fun _ _ => by simp
    · exact List.map_congr_left fun p hp => by dsimp; rw [Finset.sum_pair (hndM.1 p hp)]
  unfold hmDeficits
  rw [hmap, hmap0]
  have hperm_raw : (((descSort s H).map (fun e => 1 - s e) ++ [1 - s x]) ++
      ((pairList (descSort s M)).map fun p => 1 - (s p.1 + s p.2))).Perm
      (((descSort s H).map (fun e => 1 - s e) ++
      ((pairList (descSort s M)).map fun p => 1 - (s p.1 + s p.2))) ++ [1 - s x]) := by
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  have hfilt := hperm_raw.filter (fun δ => decide (0 < δ))
  simpa [List.filter_append, show (0 : ℝ) < 1 - s x by linarith] using hfilt

theorem hmDeficits_move_K_to_M_even {m : ℕ} {s : Fin m → ℝ} {H M : Finset (Fin m)}
    {x : Fin m} (hxM : x ∉ M) (hminM : ∀ y ∈ M, s x ≤ s y) (heven : M.card % 2 = 0) :
    hmDeficits s H (insert x M) = hmDeficits s H M := by
  have hMsum : ∀ S : Finset (Fin m),
      (((pairList (descSort s S)).map fun p => ({p.1, p.2} : Finset (Fin m))).map
        fun B => 1 - ∑ e ∈ B, s e) =
      (pairList ((descSort s S).map s)).map fun p => 1 - (p.1 + p.2) := by
    intro S
    have hnd := pairList_disjoint_and_partition (descSort s S) (descSort_nodup s S)
    rw [List.map_map, pairList_map, List.map_map]
    exact List.map_congr_left fun p hp => by dsimp; rw [Finset.sum_pair (hnd.1 p hp)]
  unfold hmDeficits hmBins
  rw [List.map_append, List.map_append, hMsum (insert x M), hMsum M,
    map_descSort_insert_min s M hxM hminM,
    pairList_append_singleton_of_even _ (s x) (by simp [descSort_length, heven])]

theorem hmDeficits_move_K_to_M_odd {m : ℕ} {s : Fin m → ℝ} {H M : Finset (Fin m)}
    {x m₀ : Fin m} (hxM : x ∉ M) (hminM : ∀ y ∈ M, s x ≤ s y)
    (htail : tailOpt (descSort s M) = some m₀) (hodd : M.card % 2 = 1)
    (hlt : s m₀ + s x < 1) :
    hmDeficits s H (insert x M) = hmDeficits s H M ++ [1 - (s m₀ + s x)] := by
  have hMsum : ∀ S : Finset (Fin m),
      (((pairList (descSort s S)).map fun p => ({p.1, p.2} : Finset (Fin m))).map
        fun B => 1 - ∑ e ∈ B, s e) =
      (pairList ((descSort s S).map s)).map fun p => 1 - (p.1 + p.2) := by
    intro S
    have hnd := pairList_disjoint_and_partition (descSort s S) (descSort_nodup s S)
    rw [List.map_map, pairList_map, List.map_map]
    exact List.map_congr_left fun p hp => by dsimp; rw [Finset.sum_pair (hnd.1 p hp)]
  have htail_s : tailOpt ((descSort s M).map s) = some (s m₀) := by
    rw [tailOpt_map, htail]; rfl
  obtain ⟨v₀, hv₀, hp_eq⟩ := pairList_append_singleton_of_odd ((descSort s M).map s) (s x)
    (by simp [descSort_length, hodd])
  have hv₀_eq : v₀ = s m₀ := Option.some.inj (hv₀.symm.trans htail_s)
  subst hv₀_eq
  unfold hmDeficits hmBins
  rw [List.map_append, List.map_append, hMsum (insert x M), hMsum M,
    map_descSort_insert_min s M hxM hminM, hp_eq, List.map_append, List.map_singleton,
    ← List.append_assoc, List.filter_append]
  simp [show (0 : ℝ) < 1 - (s m₀ + s x) by linarith]

/-- Pack the paired part of `U`, all full bins of `hmBins`, all `K`-covered bins, and all
`L`-covered bins (shrunk via `exists_minimal_cover_subset`), leaving a clean residual `R_rem`
consisting of `u₀?`, `m₀?`, unused `K_rem` (of size `K.card - min K.card ds.length`), and unused
`L_rem ⊆ L`. Every covered bin has weight `≤ 4 / 3`, and if `DeficitsCovered` witness `f` was
provided, `s(L_rem)` equals `s(L) - ∑_{i ∉ Kidx} s(f' i)`. -/
theorem extract_covered_core {m : ℕ} {s : Fin m → ℝ} {A : Finset (Fin m)} {t : ℝ}
    (ht : 0 < t) (ht3 : t ≤ 1 / 3) {P : FivePart m} (hP : P.Valid s A t)
    (hcov : DeficitsCovered s (hmDeficits s P.H P.M) P.K.card P.L) :
    ∃ (k_core : ℕ) (Core K_rem L_rem : Finset (Fin m)),
      let u0Set : Finset (Fin m) := (tailOpt (descSort s P.U)).elim ∅ ({·})
      let m0Set : Finset (Fin m) := (tailOpt (descSort s P.M)).elim ∅ ({·})
      let Rem := u0Set ∪ m0Set ∪ K_rem ∪ L_rem
      Disjoint Core Rem ∧ Core ∪ Rem = A ∧
      K_rem ⊆ P.K ∧ L_rem ⊆ P.L ∧
      K_rem.card = P.K.card - min P.K.card (hmDeficits s P.H P.M).length ∧
      CanCover 1 s Core k_core ∧
      (∑ e ∈ Core, weightFn t (s e)) ≤ (4 / 3 : ℝ) * (k_core : ℝ) ∧
      (∀ (d₁ : ℝ), d₁ ≤ ∑ e ∈ L_rem, s e →
        DeficitsCovered s (hmDeficits s P.H P.M ++ [d₁]) P.K.card P.L) ∧
      (P.K.card ≤ (hmDeficits s P.H P.M).length → 1 ≤ P.K.card → t ≤ ∑ e ∈ L_rem, s e →
        DeficitsCovered s (hmDeficits s P.H P.M) (P.K.card - 1) P.L) ∧
      (∀ (d₂ : ℝ),
        (∃ L₁ ⊆ L_rem, t ≤ ∑ e ∈ L₁, s e ∧ d₂ ≤ ∑ e ∈ L_rem \ L₁, s e) →
        P.K.card ≤ (hmDeficits s P.H P.M).length → 1 ≤ P.K.card →
        DeficitsCovered s (hmDeficits s P.H P.M ++ [d₂]) (P.K.card - 1) P.L) := by
  classical
  obtain ⟨hUH, hUM, hUK, hUL, hHM, hHK, hHL, hMK, hML, hKL, hunionA,
    hUbd, hHbd, hMbd, hKbd, hLbd⟩ := hP
  obtain ⟨Kidx, hKcard, f, hfsub, hfempty, hfdisj, hfcov⟩ := hcov
  -- Shrink each `f i` (`i ∉ Kidx`) to a minimal subset `f' i ⊆ f i` with `ds[i] ≤ s(f' i) < ds[i] +
  -- t`.
  let ds := hmDeficits s P.H P.M
  have hds_pos : ∀ i : Fin ds.length, 0 < ds[i] := fun i => by
    have hmem : ds[i] ∈ ds := List.getElem_mem _
    exact of_decide_eq_true (List.mem_filter.1 hmem).2
  have hex_min : ∀ i : Fin ds.length, ∃ S' : Finset (Fin m),
      S' ⊆ f i ∧ (i ∉ Kidx → ds[i] ≤ ∑ e ∈ S', s e ∧ ∑ e ∈ S', s e < ds[i] + t) ∧
      (i ∈ Kidx → S' = ∅) := by
    intro i
    by_cases hi : i ∈ Kidx
    · exact ⟨∅, Finset.empty_subset _, fun h => (h hi).elim, fun _ => rfl⟩
    · obtain ⟨S', hsub, hge, hlt⟩ := exists_minimal_cover_subset (hds_pos i)
        (fun e he => (hLbd e (hfsub i hi he)).1)
        (fun e he => (hLbd e (hfsub i hi he)).2) (hfcov i hi)
      exact ⟨S', hsub, fun _ => ⟨hge, hlt⟩, fun h => (hi h).elim⟩
  let f' : Fin ds.length → Finset (Fin m) := fun i => (hex_min i).choose
  have hf'_sub_f : ∀ i, f' i ⊆ f i := fun i => (hex_min i).choose_spec.1
  have hf'_cov : ∀ i, i ∉ Kidx → ds[i] ≤ ∑ e ∈ f' i, s e ∧ ∑ e ∈ f' i, s e < ds[i] + t :=
    fun i => (hex_min i).choose_spec.2.1
  have hf'_empty : ∀ i, i ∈ Kidx → f' i = ∅ := fun i => (hex_min i).choose_spec.2.2
  have hf'_sub_L : ∀ i, f' i ⊆ P.L := fun i => by
    by_cases hi : i ∈ Kidx
    · rw [hf'_empty i hi]; exact Finset.empty_subset _
    · exact (hf'_sub_f i).trans (hfsub i hi)
  have hf'_disj : Pairwise fun i j => Disjoint (f' i) (f' j) := fun i j hij =>
    (hfdisj hij).mono (hf'_sub_f i) (hf'_sub_f j)
  -- Pick `Kidx.card` items `K_used ⊆ P.K` matched bijectively to `Kidx`.
  have hKle : Kidx.card ≤ P.K.card := by rw [hKcard]; exact Nat.min_le_left _ _
  obtain ⟨K_used, hKused_sub, hKused_card⟩ := Finset.exists_subset_card_eq hKle
  let kEquiv : Kidx ≃ K_used :=
    Kidx.equivFin.trans ((finCongr hKused_card.symm).trans K_used.equivFin.symm)
  let K_rem : Finset (Fin m) := P.K \ K_used
  let L_used : Finset (Fin m) := Finset.univ.biUnion f'
  let L_rem : Finset (Fin m) := P.L \ L_used
  -- Now assemble all core bins cleanly!
  let uPairs := (pairList (descSort s P.U)).map fun p => ({p.1, p.2} : Finset (Fin m))
  let allHM := hmBins s P.H P.M
  let fullHM := allHM.filter fun B => decide (1 ≤ ∑ e ∈ B, s e)
  let defHM := allHM.filter fun B => decide (∑ e ∈ B, s e < 1)
  have hdef_len : defHM.length = ds.length := by
    have hEq : ds = defHM.map (fun B => 1 - ∑ e ∈ B, s e) := by
      unfold ds hmDeficits defHM allHM
      rw [List.filter_map]
      refine congrArg (List.map _) (List.filter_congr fun B _ => ?_)
      simp [sub_pos]
    rw [hEq, List.length_map]
  have hdef_val : ∀ i : Fin ds.length, ds[i] = 1 - ∑ e ∈ defHM[i.val]'(by omega), s e := by
    intro i
    have hEq : ds = defHM.map (fun B => 1 - ∑ e ∈ B, s e) := by
      unfold ds hmDeficits defHM allHM
      rw [List.filter_map]
      refine congrArg (List.map _) (List.filter_congr fun B _ => ?_)
      simp [sub_pos]
    simp [hEq]
  let defCov : Fin ds.length → Finset (Fin m) := fun i =>
    if hi : i ∈ Kidx then insert (kEquiv ⟨i, hi⟩).1 (defHM[i.val]'(by omega))
    else (defHM[i.val]'(by omega)) ∪ f' i
  -- Prove disjointness and union of `uPairs`, `fullHM`, and `defCov`.
  have hUpart := pairList_disjoint_and_partition (descSort s P.U) (descSort_nodup s P.U)
  have hMpart := pairList_disjoint_and_partition (descSort s P.M) (descSort_nodup s P.M)
  have hallHM_disj : allHM.Pairwise Disjoint := by
    unfold allHM hmBins
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact (descSort_nodup s P.H).imp fun h => Finset.disjoint_singleton.2 h
    · rw [List.pairwise_map]; exact hMpart.2.1
    · intro a ha b hb
      obtain ⟨h, hh, rfl⟩ := List.mem_map.1 ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
      refine Finset.disjoint_singleton_left.2 fun hm => ?_
      exact Finset.disjoint_left.1 hHM ((mem_descSort s P.H h).1 hh)
        ((mem_descSort s P.M h).1 ((hMpart.2.2.2 h).2 (Or.inl ⟨p, hp, hm⟩)))
  have hallHM_sub : ∀ B ∈ allHM, B ⊆ P.H ∪ P.M := by
    intro B hB
    rcases List.mem_append.1 hB with hH | hM
    · obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hH
      exact Finset.singleton_subset_iff.2 (Finset.mem_union_left _ ((mem_descSort s P.H h).1 hh))
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hM
      intro e he
      exact Finset.mem_union_right _
        ((mem_descSort s P.M e).1 ((hMpart.2.2.2 e).2 (Or.inl ⟨p, hp, he⟩)))
  have hallHM_w : ∀ B ∈ allHM,
      1 - t ≤ ∑ e ∈ B, s e ∧ ∑ e ∈ B, s e ≤ 1 ∧
      ∑ e ∈ B, weightFn t (s e) = 1 - (1 - ∑ e ∈ B, s e) / (3 * t) := by
    intro B hB
    rcases List.mem_append.1 hB with hH | hM
    · obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hH
      have hh' := hHbd h ((mem_descSort s P.H h).1 hh)
      rw [Finset.sum_singleton, Finset.sum_singleton]
      exact ⟨hh'.1, hh'.2, weightFn_of_H ht ht3 hh'.1⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hM
      have hne := hMpart.1 p hp
      have hp1 := hMbd p.1 ((mem_descSort s P.M _).1 ((hMpart.2.2.2 p.1).2 (Or.inl ⟨p, hp,
        by simp⟩)))
      have hp2 := hMbd p.2 ((mem_descSort s P.M _).1 ((hMpart.2.2.2 p.2).2 (Or.inl ⟨p, hp,
        by simp⟩)))
      rw [Finset.sum_pair hne, Finset.sum_pair hne,
        weightFn_of_M ht ht3 hp1.1 (by linarith), weightFn_of_M ht ht3 hp2.1 (by linarith)]
      refine ⟨by linarith, by linarith, ?_⟩
      field_simp; ring
  have hfull_def_disj : ∀ B ∈ fullHM, ∀ C ∈ defHM, Disjoint B C := by
    intro B hB C hC
    have hB1 := of_decide_eq_true (List.mem_filter.1 hB).2
    have hC1 := of_decide_eq_true (List.mem_filter.1 hC).2
    have hne : B ≠ C := fun h => by subst h; linarith
    have hBm : B ∈ allHM := (List.mem_filter.1 hB).1
    have hCm : C ∈ allHM := (List.mem_filter.1 hC).1
    obtain ⟨iB, hiB, rfl⟩ := List.getElem_of_mem hBm
    obtain ⟨iC, hiC, rfl⟩ := List.getElem_of_mem hCm
    rcases lt_trichotomy iB iC with hlt | rfl | hgt
    · exact (List.pairwise_iff_getElem.1 hallHM_disj) iB iC hiB hiC hlt
    · exact (hne rfl).elim
    · exact ((List.pairwise_iff_getElem.1 hallHM_disj) iC iB hiC hiB hgt).symm
  -- Fold the `uPairs`, `fullHM`, and `defCov` into one `Fin (uPairs.length + fullHM.length +
  -- ds.length)` family.
  let k_core := uPairs.length + fullHM.length + ds.length
  let coreBin : Fin k_core → Finset (Fin m) := fun j =>
    if h1 : j.val < uPairs.length then uPairs[j.val]
    else if h2 : j.val < uPairs.length + fullHM.length then fullHM[j.val - uPairs.length]'(by omega)
    else defCov ⟨j.val - (uPairs.length + fullHM.length), by omega⟩
  have hcore_disj : Pairwise fun a b => Disjoint (coreBin a) (coreBin b) := by
    have hU_sub : ∀ B ∈ uPairs, B ⊆ P.U := fun B hB => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hB
      intro e he; exact (mem_descSort s P.U e).1 ((hUpart.2.2.2 e).2 (Or.inl ⟨p, hp, he⟩))
    have hUP_disj : uPairs.Pairwise Disjoint := List.pairwise_map.2 hUpart.2.1
    have hF_disj : fullHM.Pairwise Disjoint := hallHM_disj.filter _
    have hD_disj : defHM.Pairwise Disjoint := hallHM_disj.filter _
    have hdefCov_disj : Pairwise fun i j : Fin ds.length => Disjoint (defCov i) (defCov j) := by
      intro i j hij
      have hDD : Disjoint (defHM[i.val]'(by omega)) (defHM[j.val]'(by omega)) := by
        rcases lt_trichotomy i.val j.val with hlt | hEq | hgt
        · exact (List.pairwise_iff_getElem.1 hD_disj) i.val j.val (by omega) (by omega) hlt
        · exact (hij (Fin.ext hEq)).elim
        · exact ((List.pairwise_iff_getElem.1 hD_disj) j.val i.val (by omega) (by omega) hgt).symm
      have hHM_K : Disjoint (P.H ∪ P.M) P.K := Finset.disjoint_union_left.2 ⟨hHK, hMK⟩
      have hHM_L : Disjoint (P.H ∪ P.M) P.L := Finset.disjoint_union_left.2 ⟨hHL, hML⟩
      have hiHM : defHM[i.val]'(by omega) ⊆ P.H ∪ P.M :=
        hallHM_sub _ (List.mem_filter.1 (List.getElem_mem _)).1
      have hjHM : defHM[j.val]'(by omega) ⊆ P.H ∪ P.M :=
        hallHM_sub _ (List.mem_filter.1 (List.getElem_mem _)).1
      simp only [defCov]
      split_ifs with hi hj hj'
      · have hkne : (kEquiv ⟨i, hi⟩).1 ≠ (kEquiv ⟨j, hj⟩).1 := fun h =>
          hij (congrArg Subtype.val (kEquiv.injective (Subtype.ext h)))
        refine Finset.disjoint_insert_left.2 ⟨?_, Finset.disjoint_insert_right.2 ⟨?_, hDD⟩⟩
        · intro hmem
          rcases Finset.mem_insert.1 hmem with h1 | h2
          · exact hkne h1
          · exact Finset.disjoint_left.1 hHM_K (hjHM h2) (hKused_sub (kEquiv ⟨i, hi⟩).2)
        · exact fun hmem => Finset.disjoint_left.1 hHM_K (hiHM hmem) (hKused_sub (kEquiv ⟨j, hj⟩).2)
      · refine Finset.disjoint_insert_left.2 ⟨?_, Finset.disjoint_union_right.2 ⟨hDD, ?_⟩⟩
        · intro hmem
          rcases Finset.mem_union.1 hmem with h1 | h2
          · exact Finset.disjoint_left.1 hHM_K (hjHM h1) (hKused_sub (kEquiv ⟨i, hi⟩).2)
          · exact Finset.disjoint_left.1 hKL (hKused_sub (kEquiv ⟨i, hi⟩).2) (hf'_sub_L j h2)
        · exact hHM_L.mono hiHM (hf'_sub_L j)
      · refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_insert_right.2 ⟨?_, hDD⟩,
          Finset.disjoint_insert_right.2 ⟨?_, ?_⟩⟩
        · exact fun hmem => Finset.disjoint_left.1 hHM_K (hiHM hmem) (hKused_sub (kEquiv ⟨j,
          hj'⟩).2)
        · exact fun hmem => Finset.disjoint_left.1 hKL (hKused_sub (kEquiv ⟨j,
          hj'⟩).2) (hf'_sub_L i hmem)
        · exact hHM_L.symm.mono (hf'_sub_L i) hjHM
      · exact Finset.disjoint_union_left.2
          ⟨Finset.disjoint_union_right.2 ⟨hDD, hHM_L.mono hiHM (hf'_sub_L j)⟩,
           Finset.disjoint_union_right.2 ⟨hHM_L.symm.mono (hf'_sub_L i) hjHM, hf'_disj hij⟩⟩
    have hdefCov_sub : ∀ i : Fin ds.length, defCov i ⊆ P.H ∪ P.M ∪ P.K ∪ P.L := fun i => by
      have hiHM : defHM[i.val]'(by omega) ⊆ P.H ∪ P.M :=
        hallHM_sub _ (List.mem_filter.1 (List.getElem_mem _)).1
      simp only [defCov]
      split_ifs with hi
      · exact Finset.insert_subset_iff.2
          ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (hKused_sub (kEquiv ⟨i, hi⟩).2)),
           hiHM.trans (Finset.subset_union_left.trans Finset.subset_union_left)⟩
      · exact Finset.union_subset
          (hiHM.trans (Finset.subset_union_left.trans Finset.subset_union_left))
          ((hf'_sub_L i).trans Finset.subset_union_right)
    have hU_disj_rest : Disjoint P.U (P.H ∪ P.M ∪ P.K ∪ P.L) :=
      Finset.disjoint_union_right.2
        ⟨Finset.disjoint_union_right.2 ⟨Finset.disjoint_union_right.2 ⟨hUH, hUM⟩, hUK⟩, hUL⟩
    have hHM_disj_KL : Disjoint (P.H ∪ P.M) (P.K ∪ P.L) :=
      Finset.disjoint_union_left.2
        ⟨Finset.disjoint_union_right.2 ⟨hHK, hHL⟩, Finset.disjoint_union_right.2 ⟨hMK, hML⟩⟩
    have hF_disj_DC : ∀ (B : Finset (Fin m)), B ∈ fullHM → ∀ i : Fin ds.length,
        Disjoint B (defCov i) := by
      intro B hB i
      have hBHM : B ⊆ P.H ∪ P.M := hallHM_sub B (List.mem_filter.1 hB).1
      have hBD : Disjoint B (defHM[i.val]'(by omega)) :=
        hfull_def_disj B hB _ (List.getElem_mem _)
      simp only [defCov]
      split_ifs with hi
      · exact Finset.disjoint_insert_right.2
          ⟨fun hmem => Finset.disjoint_left.1 hHM_disj_KL (hBHM hmem)
            (Finset.mem_union_left _ (hKused_sub (kEquiv ⟨i, hi⟩).2)), hBD⟩
      · exact Finset.disjoint_union_right.2
          ⟨hBD, hHM_disj_KL.mono hBHM ((hf'_sub_L i).trans Finset.subset_union_right)⟩
    intro a b hab
    simp only [coreBin]
    split_ifs with ha1 hb1 hb2 ha2 hb1' hb2'
    · rcases lt_trichotomy a.val b.val with hlt | hEq | hgt
      · exact (List.pairwise_iff_getElem.1 hUP_disj) a.val b.val ha1 hb1 hlt
      · exact (hab (Fin.ext hEq)).elim
      · exact ((List.pairwise_iff_getElem.1 hUP_disj) b.val a.val hb1 ha1 hgt).symm
    · exact hU_disj_rest.mono (hU_sub _ (List.getElem_mem _))
        ((hallHM_sub _ (List.mem_filter.1 (List.getElem_mem _)).1).trans
          (Finset.subset_union_left.trans Finset.subset_union_left))
    · exact hU_disj_rest.mono (hU_sub _ (List.getElem_mem _)) (hdefCov_sub _)
    · exact (hU_disj_rest.mono (hU_sub _ (List.getElem_mem _))
        ((hallHM_sub _ (List.mem_filter.1 (List.getElem_mem _)).1).trans
          (Finset.subset_union_left.trans Finset.subset_union_left))).symm
    · rcases lt_trichotomy (a.val - uPairs.length) (b.val - uPairs.length) with hlt | hEq | hgt
      · exact (List.pairwise_iff_getElem.1 hF_disj) _ _ (by omega) (by omega) hlt
      · exact (hab (Fin.ext (by omega))).elim
      · exact ((List.pairwise_iff_getElem.1 hF_disj) _ _ (by omega) (by omega) hgt).symm
    · exact hF_disj_DC _ (List.getElem_mem _) _
    · exact (hU_disj_rest.mono (hU_sub _ (List.getElem_mem _)) (hdefCov_sub _)).symm
    · exact (hF_disj_DC _ (List.getElem_mem _) _).symm
    · exact hdefCov_disj fun hEq => hab (Fin.ext (by
        have := congrArg Fin.val hEq; dsimp at this; omega))
  -- Verify every `coreBin j` covers `1` and has weight `≤ 4 / 3`.
  have hcore_spec : ∀ j : Fin k_core,
      1 ≤ ∑ e ∈ coreBin j, s e ∧ ∑ e ∈ coreBin j, weightFn t (s e) ≤ 4 / 3 := by
    intro j
    simp only [coreBin]
    split_ifs with h1 h2
    · obtain ⟨p, hp, hEq⟩ := List.mem_map.1 (List.getElem_mem (l := uPairs) h1)
      have hne := hUpart.1 p hp
      have hp1 := hUbd p.1 ((mem_descSort s P.U _).1 ((hUpart.2.2.2 p.1).2 (Or.inl ⟨p, hp,
        by simp⟩)))
      have hp2 := hUbd p.2 ((mem_descSort s P.U _).1 ((hUpart.2.2.2 p.2).2 (Or.inl ⟨p, hp,
        by simp⟩)))
      rw [← hEq, Finset.sum_pair hne, Finset.sum_pair hne]
      exact ⟨by linarith, by
        linarith [weightFn_le_two_thirds ht ht3 hp1.2, weightFn_le_two_thirds ht ht3 hp2.2]⟩
    · have hmemF :=
        List.getElem_mem (l := fullHM) (show j.val - uPairs.length < fullHM.length by omega)
      have hge1 := of_decide_eq_true (List.mem_filter.1 hmemF).2
      have hwm := hallHM_w _ (List.mem_filter.1 hmemF).1
      have hEq1 : ∑ e ∈ fullHM[j.val - uPairs.length]'(by omega), s e = 1 :=
        le_antisymm hwm.2.1 hge1
      refine ⟨hge1, ?_⟩
      rw [hwm.2.2, hEq1]; norm_num
    · let idx : Fin ds.length := ⟨j.val - (uPairs.length + fullHM.length), by omega⟩
      have hmemD := List.getElem_mem (l := defHM) (show idx.val < defHM.length by omega)
      have hwm := hallHM_w _ (List.mem_filter.1 hmemD).1
      have hDsub : defHM[idx.val]'(by omega) ⊆ P.H ∪ P.M :=
        hallHM_sub _ (List.mem_filter.1 hmemD).1
      have hHM_K : Disjoint (P.H ∪ P.M) P.K := Finset.disjoint_union_left.2 ⟨hHK, hMK⟩
      have hHM_L : Disjoint (P.H ∪ P.M) P.L := Finset.disjoint_union_left.2 ⟨hHL, hML⟩
      dsimp only [defCov]
      split_ifs with hi
      · let ke := (kEquiv ⟨idx, hi⟩).1
        have hke_K : ke ∈ P.K := hKused_sub (kEquiv ⟨idx, hi⟩).2
        have hke_not : ke ∉ defHM[idx.val]'(by omega) := fun h =>
          Finset.disjoint_left.1 hHM_K (hDsub h) hke_K
        rw [Finset.sum_insert hke_not, Finset.sum_insert hke_not,
          weightFn_of_K ht (hKbd ke hke_K).1 (hKbd ke hke_K).2, hwm.2.2]
        have h3t : 0 < 3 * t := by linarith
        have hdef_nn : 0 ≤ (1 - ∑ e ∈ defHM[idx.val]'(by omega), s e) / (3 * t) :=
          div_nonneg (by linarith [hwm.2.1]) h3t.le
        exact ⟨by linarith [(hKbd ke hke_K).1, hwm.1], by linarith⟩
      · have hdisjDL : Disjoint (defHM[idx.val]'(by omega)) (f' idx) :=
          hHM_L.mono hDsub (hf'_sub_L idx)
        have hfw : ∑ e ∈ f' idx, weightFn t (s e) = (∑ e ∈ f' idx, s e) / (3 * t) := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun e he => weightFn_of_le_t (hLbd e (hf'_sub_L idx he)).2
        have hcov_i := hf'_cov idx hi
        rw [hdef_val idx] at hcov_i
        rw [Finset.sum_union hdisjDL, Finset.sum_union hdisjDL, hwm.2.2, hfw]
        have h3t : 0 < 3 * t := by linarith
        have hlt_w : (∑ e ∈ f' idx, s e) / (3 * t) <
            (1 - ∑ e ∈ defHM[idx.val]'(by omega), s e + t) / (3 * t) :=
          div_lt_div_of_pos_right hcov_i.2 h3t
        have hsimp : 1 - (1 - ∑ e ∈ defHM[idx.val]'(by omega), s e) / (3 * t) +
            (1 - ∑ e ∈ defHM[idx.val]'(by omega), s e + t) / (3 * t) = 4 / 3 := by
          field_simp; ring
        exact ⟨by linarith [hcov_i.1], by linarith⟩
  let Core : Finset (Fin m) := Finset.univ.biUnion coreBin
  let u0Set : Finset (Fin m) := (tailOpt (descSort s P.U)).elim ∅ ({·})
  let m0Set : Finset (Fin m) := (tailOpt (descSort s P.M)).elim ∅ ({·})
  let Rem : Finset (Fin m) := u0Set ∪ m0Set ∪ K_rem ∪ L_rem
  -- Membership characterization of `Core` and `Rem`.
  have hmem_Core : ∀ e : Fin m, e ∈ Core ↔
      (∃ p ∈ pairList (descSort s P.U), e ∈ ({p.1, p.2} : Finset (Fin m))) ∨
      e ∈ P.H ∨
      (∃ p ∈ pairList (descSort s P.M), e ∈ ({p.1, p.2} : Finset (Fin m))) ∨
      e ∈ K_used ∨ e ∈ L_used := by
    intro e
    have hallHM_mem : (∃ B ∈ allHM, e ∈ B) ↔
        e ∈ P.H ∨ (∃ p ∈ pairList (descSort s P.M), e ∈ ({p.1, p.2} : Finset (Fin m))) := by
      constructor
      · rintro ⟨B, hB, heB⟩
        rcases List.mem_append.1 hB with h1 | h2
        · obtain ⟨h, hh, rfl⟩ := List.mem_map.1 h1
          rw [Finset.mem_singleton.1 heB]
          exact Or.inl ((mem_descSort s P.H h).1 hh)
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h2
          exact Or.inr ⟨p, hp, heB⟩
      · rintro (hh | ⟨p, hp, he⟩)
        · exact ⟨{e}, List.mem_append_left _
            (List.mem_map.2 ⟨e, (mem_descSort s P.H e).2 hh, rfl⟩), by simp⟩
        · exact ⟨{p.1, p.2}, List.mem_append_right _ (List.mem_map.2 ⟨p, hp, rfl⟩), he⟩
    have hFD_mem : (∃ B ∈ allHM, e ∈ B) ↔ (∃ B ∈ fullHM, e ∈ B) ∨ (∃ B ∈ defHM, e ∈ B) := by
      unfold fullHM defHM
      simp only [List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨B, hB, heB⟩
        by_cases h1 : 1 ≤ ∑ x ∈ B, s x
        · exact Or.inl ⟨B, ⟨hB, h1⟩, heB⟩
        · exact Or.inr ⟨B, ⟨hB, not_le.1 h1⟩, heB⟩
      · rintro (⟨B, ⟨hB, _⟩, heB⟩ | ⟨B, ⟨hB, _⟩, heB⟩) <;> exact ⟨B, hB, heB⟩
    constructor
    · intro hC
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 hC
      simp only [coreBin] at hj
      split_ifs at hj with h1 h2
      · obtain ⟨p, hp, hEq⟩ := List.mem_map.1 (List.getElem_mem (l := uPairs) h1)
        exact Or.inl ⟨p, hp, hEq ▸ hj⟩
      · rcases hallHM_mem.1 (hFD_mem.2 (Or.inl ⟨_, List.getElem_mem _, hj⟩)) with hh | hp
        · exact Or.inr (Or.inl hh)
        · exact Or.inr (Or.inr (Or.inl hp))
      · let idx : Fin ds.length := ⟨j.val - (uPairs.length + fullHM.length), by omega⟩
        dsimp only [defCov] at hj
        split_ifs at hj with hi
        · rcases Finset.mem_insert.1 hj with rfl | hD
          · exact Or.inr (Or.inr (Or.inr (Or.inl (kEquiv ⟨idx, hi⟩).2)))
          · rcases hallHM_mem.1 (hFD_mem.2 (Or.inr ⟨_, List.getElem_mem _, hD⟩)) with hh | hp
            · exact Or.inr (Or.inl hh)
            · exact Or.inr (Or.inr (Or.inl hp))
        · rcases Finset.mem_union.1 hj with hD | hL
          · rcases hallHM_mem.1 (hFD_mem.2 (Or.inr ⟨_, List.getElem_mem _, hD⟩)) with hh | hp
            · exact Or.inr (Or.inl hh)
            · exact Or.inr (Or.inr (Or.inl hp))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_biUnion.2 ⟨idx, Finset.mem_univ _,
            hL⟩))))
    · rintro (⟨p, hp, he⟩ | hh | ⟨p, hp, he⟩ | hKu | hLu)
      · have hmemU : ({p.1, p.2} : Finset (Fin m)) ∈ uPairs := List.mem_map.2 ⟨p, hp, rfl⟩
        obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem hmemU
        refine Finset.mem_biUnion.2 ⟨⟨k, by omega⟩, Finset.mem_univ _, ?_⟩
        simpa [coreBin, hk, hEq] using he
      · rcases hFD_mem.1 (hallHM_mem.2 (Or.inl hh)) with ⟨B, hB, heB⟩ | ⟨B, hB, heB⟩
        · obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem hB
          refine Finset.mem_biUnion.2 ⟨⟨uPairs.length + k, by omega⟩, Finset.mem_univ _, ?_⟩
          have hn1 : ¬ (uPairs.length + k < uPairs.length) := by omega
          have h2 : uPairs.length + k < uPairs.length + fullHM.length := by omega
          simpa [coreBin, hn1, h2, hEq] using heB
        · obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem hB
          refine Finset.mem_biUnion.2
            ⟨⟨uPairs.length + fullHM.length + k, by omega⟩, Finset.mem_univ _, ?_⟩
          have hn1 : ¬ (uPairs.length + fullHM.length + k < uPairs.length) := by omega
          have hn2 : ¬ (uPairs.length + fullHM.length + k < uPairs.length + fullHM.length) := by
            omega
          simp only [coreBin, hn1, hn2, ↓reduceDIte, defCov]
          split_ifs
          · exact Finset.mem_insert_of_mem (by simpa [hEq] using heB)
          · exact Finset.mem_union_left _ (by simpa [hEq] using heB)
      · rcases hFD_mem.1 (hallHM_mem.2 (Or.inr ⟨p, hp, he⟩)) with ⟨B, hB, heB⟩ | ⟨B, hB, heB⟩
        · obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem hB
          refine Finset.mem_biUnion.2 ⟨⟨uPairs.length + k, by omega⟩, Finset.mem_univ _, ?_⟩
          have hn1 : ¬ (uPairs.length + k < uPairs.length) := by omega
          have h2 : uPairs.length + k < uPairs.length + fullHM.length := by omega
          simpa [coreBin, hn1, h2, hEq] using heB
        · obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem hB
          refine Finset.mem_biUnion.2
            ⟨⟨uPairs.length + fullHM.length + k, by omega⟩, Finset.mem_univ _, ?_⟩
          have hn1 : ¬ (uPairs.length + fullHM.length + k < uPairs.length) := by omega
          have hn2 : ¬ (uPairs.length + fullHM.length + k < uPairs.length + fullHM.length) := by
            omega
          simp only [coreBin, hn1, hn2, ↓reduceDIte, defCov]
          split_ifs
          · exact Finset.mem_insert_of_mem (by simpa [hEq] using heB)
          · exact Finset.mem_union_left _ (by simpa [hEq] using heB)
      · let idx := (kEquiv.symm ⟨e, hKu⟩).1
        have hidx : idx ∈ Kidx := (kEquiv.symm ⟨e, hKu⟩).2
        have hidx_lt : idx.val < ds.length := idx.isLt
        refine Finset.mem_biUnion.2
          ⟨⟨uPairs.length + fullHM.length + idx.val, by omega⟩, Finset.mem_univ _, ?_⟩
        have hn1 : ¬ (uPairs.length + fullHM.length + idx.val < uPairs.length) := by omega
        have hn2 : ¬ (uPairs.length + fullHM.length + idx.val < uPairs.length + fullHM.length) := by
          omega
        simp only [coreBin, hn1, hn2, ↓reduceDIte]
        have hidxEq : (⟨uPairs.length + fullHM.length + idx.val - (uPairs.length + fullHM.length),
            by omega⟩ : Fin ds.length) = idx := Fin.ext (by dsimp; omega)
        rw [hidxEq]
        dsimp only [defCov]
        rw [dite_eq_left hidx]
        have heq : (kEquiv ⟨idx, hidx⟩).1 = e := by
          have := kEquiv.apply_symm_apply ⟨e, hKu⟩
          exact congrArg Subtype.val this
        rw [heq]; exact Finset.mem_insert_self _ _
      · obtain ⟨idx, _, hfi⟩ := Finset.mem_biUnion.1 hLu
        have hidx_lt : idx.val < ds.length := idx.isLt
        have hnot : idx ∉ Kidx := fun hi => by rw [hf'_empty idx hi] at hfi; simp at hfi
        refine Finset.mem_biUnion.2
          ⟨⟨uPairs.length + fullHM.length + idx.val, by omega⟩, Finset.mem_univ _, ?_⟩
        have hn1 : ¬ (uPairs.length + fullHM.length + idx.val < uPairs.length) := by omega
        have hn2 : ¬ (uPairs.length + fullHM.length + idx.val < uPairs.length + fullHM.length) := by
          omega
        simp only [coreBin, hn1, hn2, ↓reduceDIte]
        have hidxEq : (⟨uPairs.length + fullHM.length + idx.val - (uPairs.length + fullHM.length),
            by omega⟩ : Fin ds.length) = idx := Fin.ext (by dsimp; omega)
        rw [hidxEq]
        dsimp only [defCov]
        rw [dite_eq_right hnot]
        exact Finset.mem_union_right _ hfi
  have hu0_mem : ∀ e, e ∈ u0Set ↔ tailOpt (descSort s P.U) = some e := fun e => by
    unfold u0Set
    cases tailOpt (descSort s P.U) with
    | none => simp
    | some u => simp [eq_comm]
  have hm0_mem : ∀ e, e ∈ m0Set ↔ tailOpt (descSort s P.M) = some e := fun e => by
    unfold m0Set
    cases tailOpt (descSort s P.M) with
    | none => simp
    | some u => simp [eq_comm]
  have hdisj_CR : Disjoint Core Rem := by
    refine Finset.disjoint_left.2 fun e hC hR => ?_
    have hUsub : ∀ u, tailOpt (descSort s P.U) = some u → u ∈ P.U := fun u hu =>
      (mem_descSort s P.U u).1 (tailOpt_mem_of_some hu)
    have hMsub : ∀ u, tailOpt (descSort s P.M) = some u → u ∈ P.M := fun u hu =>
      (mem_descSort s P.M u).1 (tailOpt_mem_of_some hu)
    simp only [Rem, Finset.mem_union, hu0_mem, hm0_mem, K_rem, L_rem, Finset.mem_sdiff] at hR
    rcases (hmem_Core e).1 hC with ⟨p, hp, hpe⟩ | hh | ⟨p, hp, hpe⟩ | hKu | hLu
    · have heU : e ∈ P.U := (mem_descSort s P.U e).1 ((hUpart.2.2.2 e).2 (Or.inl ⟨p, hp, hpe⟩))
      rcases hR with ((hu | hm) | ⟨hK, _⟩) | ⟨hL, _⟩
      · exact hUpart.2.2.1 e hu p hp hpe
      · exact Finset.disjoint_left.1 hUM heU (hMsub e hm)
      · exact Finset.disjoint_left.1 hUK heU hK
      · exact Finset.disjoint_left.1 hUL heU hL
    · rcases hR with ((hu | hm) | ⟨hK, _⟩) | ⟨hL, _⟩
      · exact Finset.disjoint_left.1 hUH (hUsub e hu) hh
      · exact Finset.disjoint_left.1 hHM hh (hMsub e hm)
      · exact Finset.disjoint_left.1 hHK hh hK
      · exact Finset.disjoint_left.1 hHL hh hL
    · have heM : e ∈ P.M := (mem_descSort s P.M e).1 ((hMpart.2.2.2 e).2 (Or.inl ⟨p, hp, hpe⟩))
      rcases hR with ((hu | hm) | ⟨hK, _⟩) | ⟨hL, _⟩
      · exact Finset.disjoint_left.1 hUM (hUsub e hu) heM
      · exact hMpart.2.2.1 e hm p hp hpe
      · exact Finset.disjoint_left.1 hMK heM hK
      · exact Finset.disjoint_left.1 hML heM hL
    · have heK : e ∈ P.K := hKused_sub hKu
      rcases hR with ((hu | hm) | ⟨_, hnotKu⟩) | ⟨hL, _⟩
      · exact Finset.disjoint_left.1 hUK (hUsub e hu) heK
      · exact Finset.disjoint_left.1 hMK (hMsub e hm) heK
      · exact hnotKu hKu
      · exact Finset.disjoint_left.1 hKL heK hL
    · have heL : e ∈ P.L := by
        obtain ⟨idx, _, hfi⟩ := Finset.mem_biUnion.1 hLu
        exact hf'_sub_L idx hfi
      rcases hR with ((hu | hm) | ⟨hK, _⟩) | ⟨_, hnotLu⟩
      · exact Finset.disjoint_left.1 hUL (hUsub e hu) heL
      · exact Finset.disjoint_left.1 hML (hMsub e hm) heL
      · exact Finset.disjoint_left.1 hKL hK heL
      · exact hnotLu hLu
  have hunion_CR : Core ∪ Rem = A := by
    rw [← hunionA]
    ext e
    simp only [Finset.mem_union, hmem_Core, Rem, hu0_mem, hm0_mem, K_rem, L_rem, Finset.mem_sdiff]
    have hUiff : e ∈ P.U ↔
        (∃ p ∈ pairList (descSort s P.U), e ∈ ({p.1, p.2} : Finset (Fin m))) ∨
        tailOpt (descSort s P.U) = some e := by
      rw [← mem_descSort s P.U e]; exact hUpart.2.2.2 e
    have hMiff : e ∈ P.M ↔
        (∃ p ∈ pairList (descSort s P.M), e ∈ ({p.1, p.2} : Finset (Fin m))) ∨
        tailOpt (descSort s P.M) = some e := by
      rw [← mem_descSort s P.M e]; exact hMpart.2.2.2 e
    have hKimp : e ∈ K_used → e ∈ P.K := fun h => hKused_sub h
    have hLimp : e ∈ L_used → e ∈ P.L := fun h => by
      obtain ⟨idx, _, hfi⟩ := Finset.mem_biUnion.1 h; exact hf'_sub_L idx hfi
    constructor
    · rintro ((hUp | hh | hMp | hKu | hLu) | (((hu0 | hm0) | ⟨hK, _⟩) | ⟨hL, _⟩))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (hUiff.2 (Or.inl hUp)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hh)))
      · exact Or.inl (Or.inl (Or.inr (hMiff.2 (Or.inl hMp))))
      · exact Or.inl (Or.inr (hKimp hKu))
      · exact Or.inr (hLimp hLu)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (hUiff.2 (Or.inr hu0)))))
      · exact Or.inl (Or.inl (Or.inr (hMiff.2 (Or.inr hm0))))
      · exact Or.inl (Or.inr hK)
      · exact Or.inr hL
    · rintro ((((hU | hh) | hM) | hK) | hL)
      · rcases hUiff.1 hU with hUp | hu0
        · exact Or.inl (Or.inl hUp)
        · exact Or.inr (Or.inl (Or.inl (Or.inl hu0)))
      · exact Or.inl (Or.inr (Or.inl hh))
      · rcases hMiff.1 hM with hMp | hm0
        · exact Or.inl (Or.inr (Or.inr (Or.inl hMp)))
        · exact Or.inr (Or.inl (Or.inl (Or.inr hm0)))
      · by_cases hKu : e ∈ K_used
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hKu))))
        · exact Or.inr (Or.inl (Or.inr ⟨hK, hKu⟩))
      · by_cases hLu : e ∈ L_used
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr hLu))))
        · exact Or.inr (Or.inr ⟨hL, hLu⟩)
  refine ⟨k_core, Core, K_rem, L_rem, hdisj_CR, hunion_CR, Finset.sdiff_subset, Finset.sdiff_subset,
    by rw [Finset.card_sdiff_of_subset hKused_sub, hKused_card, hKcard],
    ⟨coreBin, fun j => Finset.subset_biUnion_of_mem coreBin (Finset.mem_univ j), hcore_disj,
      fun j => (hcore_spec j).1⟩,
    ?_, ?_, ?_, ?_⟩
  · rw [Finset.sum_biUnion (fun a _ b _ hab => hcore_disj hab)]
    calc ∑ j : Fin k_core, ∑ e ∈ coreBin j, weightFn t (s e)
        ≤ ∑ _j : Fin k_core, (4 / 3 : ℝ) := Finset.sum_le_sum fun j _ => (hcore_spec j).2
      _ = (4 / 3 : ℝ) * (k_core : ℝ) := by simp [mul_comm]
  · -- Extension 1 (Move 1): append one deficit `d₁ ≤ s(L_rem)` with same `P.K.card`.
    intro d₁ hd₁
    have hds_eq : ds.length = (hmDeficits s P.H P.M).length := rfl
    by_cases hKgt : ds.length < P.K.card
    · refine ⟨Finset.univ, by simp; omega, fun _ => ∅,
        fun _ h => (h (Finset.mem_univ _)).elim, fun _ _ => rfl,
        fun _ _ _ => Finset.disjoint_empty_left _, fun _ h => (h (Finset.mem_univ _)).elim⟩
    · let emb : Fin ds.length ↪ Fin (ds ++ [d₁]).length :=
        Fin.castLEEmb (by simp : ds.length ≤ (ds ++ [d₁]).length)
      let Kidx' : Finset (Fin (ds ++ [d₁]).length) := Kidx.map emb
      let f1 : Fin (ds ++ [d₁]).length → Finset (Fin m) := fun j =>
        if h : j.val < ds.length then f' ⟨j.val, h⟩ else L_rem
      refine ⟨Kidx', ?_, f1, ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_map, hKcard]; simp; omega
      · intro j _
        simp only [f1]; split_ifs
        · exact hf'_sub_L _
        · exact Finset.sdiff_subset
      · intro j hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
        have hlt : (emb i).val < ds.length := i.isLt
        dsimp only [f1]
        rw [dite_eq_left hlt]
        have heq : (⟨(emb i).val, hlt⟩ : Fin ds.length) = i := Fin.ext rfl
        rw [heq]
        exact hf'_empty i hi
      · intro a b hab
        dsimp only [f1]
        by_cases ha : a.val < ds.length <;> by_cases hb : b.val < ds.length
        · rw [dite_eq_left ha, dite_eq_left hb]
          exact hf'_disj fun hEq => hab (Fin.ext (congrArg (Fin.val (n := ds.length)) hEq))
        · rw [dite_eq_left ha, dite_eq_right hb]
          exact Finset.disjoint_sdiff.mono_left
            (Finset.subset_biUnion_of_mem f' (Finset.mem_univ (⟨a.val, ha⟩ : Fin ds.length)))
        · rw [dite_eq_right ha, dite_eq_left hb]
          exact Finset.disjoint_sdiff.symm.mono_right
            (Finset.subset_biUnion_of_mem f' (Finset.mem_univ (⟨b.val, hb⟩ : Fin ds.length)))
        · have ha_len := a.isLt; have hb_len := b.isLt; simp at ha_len hb_len
          exact (hab (Fin.ext (by omega))).elim
      · intro j hj
        simp only [f1]
        split_ifs with hjlt
        · have hnot : (⟨j.val, hjlt⟩ : Fin ds.length) ∉ Kidx := fun hi =>
            hj (Finset.mem_map.2 ⟨⟨j.val, hjlt⟩, hi, rfl⟩)
          have hget : (ds ++ [d₁])[j] = ds[j.val] := List.getElem_append_left hjlt
          rw [hget]
          exact (hf'_cov ⟨j.val, hjlt⟩ hnot).1
        · have hjlen := j.isLt; simp at hjlen
          have hjeq : j.val = ds.length := by omega
          have hget : (ds ++ [d₁])[j] = d₁ := by simp [hjeq]
          rw [hget]; exact hd₁
  · -- Extension 2 (Move 2a): drop one `i₀ ∈ Kidx` and cover it with `L_rem` when `t ≤ s(L_rem)`.
    intro hKle hKpos hLrem_ge
    have hds_eq : ds.length = (hmDeficits s P.H P.M).length := rfl
    have hds_le_t : ∀ i : Fin ds.length, ds[i] ≤ t := by
      intro i
      rw [hdef_val i]
      have hi_def : i.val < defHM.length := by omega
      have hwm := hallHM_w defHM[i.val] (List.mem_filter.1 (List.getElem_mem hi_def)).1
      linarith
    have hKidx_ne : Kidx.Nonempty := Finset.card_pos.1 (by rw [hKcard]; omega)
    obtain ⟨i₀, hi₀⟩ := hKidx_ne
    let Kidx' := Kidx.erase i₀
    let f1 : Fin ds.length → Finset (Fin m) := fun i => if i = i₀ then L_rem else f' i
    refine ⟨Kidx', ?_, f1, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem hi₀, hKcard]; omega
    · intro i _
      simp only [f1]; split_ifs
      · exact Finset.sdiff_subset
      · exact hf'_sub_L i
    · intro i hi
      have hne : i ≠ i₀ := (Finset.mem_erase.1 hi).1
      simp only [f1, ite_eq_right hne]
      exact hf'_empty i (Finset.mem_of_mem_erase hi)
    · intro a b hab
      simp only [f1]
      split_ifs with ha hb
      · exact (hab (ha.trans hb.symm)).elim
      · exact Finset.disjoint_sdiff.symm.mono_right
          (Finset.subset_biUnion_of_mem f' (Finset.mem_univ b))
      · exact Finset.disjoint_sdiff.mono_left
          (Finset.subset_biUnion_of_mem f' (Finset.mem_univ a))
      · exact hf'_disj hab
    · intro i hi
      simp only [f1]
      split_ifs with hEq
      · exact (hds_le_t i).trans hLrem_ge
      · have hnot : i ∉ Kidx := fun hK => hi (Finset.mem_erase.2 ⟨hEq, hK⟩)
        exact (hf'_cov i hnot).1
  · -- Extension 3 (Move 2b-ii): drop `i₀ ∈ Kidx` (covered by `L₁`) and append `d₂` (`L_rem \ L₁`).
    intro d₂ ⟨L₁, hL₁sub, hL₁ge, hL₂ge⟩ hKle hKpos
    have hds_eq : ds.length = (hmDeficits s P.H P.M).length := rfl
    have hds_le_t : ∀ i : Fin ds.length, ds[i] ≤ t := by
      intro i
      rw [hdef_val i]
      have hi_def : i.val < defHM.length := by omega
      have hwm := hallHM_w defHM[i.val] (List.mem_filter.1 (List.getElem_mem hi_def)).1
      linarith
    have hKidx_ne : Kidx.Nonempty := Finset.card_pos.1 (by rw [hKcard]; omega)
    obtain ⟨i₀, hi₀⟩ := hKidx_ne
    let emb : Fin ds.length ↪ Fin (ds ++ [d₂]).length :=
      Fin.castLEEmb (by simp : ds.length ≤ (ds ++ [d₂]).length)
    let Kidx' : Finset (Fin (ds ++ [d₂]).length) := (Kidx.erase i₀).map emb
    let f1 : Fin (ds ++ [d₂]).length → Finset (Fin m) := fun j =>
      if h : j.val < ds.length then
        if (⟨j.val, h⟩ : Fin ds.length) = i₀ then L₁ else f' ⟨j.val, h⟩
      else L_rem \ L₁
    refine ⟨Kidx', ?_, f1, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_map, Finset.card_erase_of_mem hi₀, hKcard]; simp; omega
    · intro j _
      simp only [f1]; split_ifs
      · exact hL₁sub.trans Finset.sdiff_subset
      · exact hf'_sub_L _
      · exact Finset.sdiff_subset.trans Finset.sdiff_subset
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
      have hne : i ≠ i₀ := (Finset.mem_erase.1 hi).1
      have hlt : (emb i).val < ds.length := i.isLt
      dsimp only [f1]
      rw [dite_eq_left hlt]
      have heq : (⟨(emb i).val, hlt⟩ : Fin ds.length) = i := Fin.ext rfl
      rw [heq, ite_eq_right hne]
      exact hf'_empty i (Finset.mem_of_mem_erase hi)
    · intro a b hab
      dsimp only [f1]
      by_cases ha : a.val < ds.length <;> by_cases hb : b.val < ds.length
      · rw [dite_eq_left ha, dite_eq_left hb]
        by_cases ha0 : (⟨a.val, ha⟩ : Fin ds.length) = i₀ <;>
          by_cases hb0 : (⟨b.val, hb⟩ : Fin ds.length) = i₀
        · exact (hab (Fin.ext (by
            have := congrArg (Fin.val (n := ds.length)) (ha0.trans hb0.symm); exact this))).elim
        · rw [ite_eq_left ha0, ite_eq_right hb0]
          exact Finset.disjoint_sdiff.symm.mono hL₁sub
            (Finset.subset_biUnion_of_mem f' (Finset.mem_univ (⟨b.val, hb⟩ : Fin ds.length)))
        · rw [ite_eq_right ha0, ite_eq_left hb0]
          exact Finset.disjoint_sdiff.mono
            (Finset.subset_biUnion_of_mem f' (Finset.mem_univ (⟨a.val, ha⟩ : Fin ds.length))) hL₁sub
        · rw [ite_eq_right ha0, ite_eq_right hb0]
          exact hf'_disj fun hEq => hab (Fin.ext (congrArg (Fin.val (n := ds.length)) hEq))
      · rw [dite_eq_left ha, dite_eq_right hb]
        by_cases ha0 : (⟨a.val, ha⟩ : Fin ds.length) = i₀
        · rw [ite_eq_left ha0]; exact Finset.disjoint_sdiff
        · rw [ite_eq_right ha0]
          exact Finset.disjoint_sdiff.mono
            (Finset.subset_biUnion_of_mem f' (Finset.mem_univ (⟨a.val, ha⟩ : Fin ds.length)))
            Finset.sdiff_subset
      · rw [dite_eq_right ha, dite_eq_left hb]
        by_cases hb0 : (⟨b.val, hb⟩ : Fin ds.length) = i₀
        · rw [ite_eq_left hb0]; exact Finset.disjoint_sdiff.symm
        · rw [ite_eq_right hb0]
          exact Finset.disjoint_sdiff.symm.mono Finset.sdiff_subset
            (Finset.subset_biUnion_of_mem f' (Finset.mem_univ (⟨b.val, hb⟩ : Fin ds.length)))
      · have ha_len := a.isLt; have hb_len := b.isLt; simp at ha_len hb_len
        exact (hab (Fin.ext (by omega))).elim
    · intro j hj
      simp only [f1]
      split_ifs with hjlt hj0
      · have hget : (ds ++ [d₂])[j] = ds[j.val] := List.getElem_append_left hjlt
        rw [hget]
        exact (hds_le_t ⟨j.val, hjlt⟩).trans hL₁ge
      · have hnot : (⟨j.val, hjlt⟩ : Fin ds.length) ∉ Kidx := fun hK =>
          hj (Finset.mem_map.2 ⟨⟨j.val, hjlt⟩, Finset.mem_erase.2 ⟨hj0, hK⟩, rfl⟩)
        have hget : (ds ++ [d₂])[j] = ds[j.val] := List.getElem_append_left hjlt
        rw [hget]
        exact (hf'_cov ⟨j.val, hjlt⟩ hnot).1
      · have hjlen := j.isLt; simp at hjlen
        have hjeq : j.val = ds.length := by omega
        have hget : (ds ++ [d₂])[j] = d₂ := by simp [hjeq]
        rw [hget]; exact hL₂ge

end ThresholdWeight

end Papers.arxiv_2510_04425
