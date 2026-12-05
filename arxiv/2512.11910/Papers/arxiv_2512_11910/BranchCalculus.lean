module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. L. Glasser, "Meromorphic Reduction in
   Integration", arXiv:2512.11910 (v1), https://arxiv.org/abs/2512.11910. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2512.11910/README.md.
-/

public import Papers.arxiv_2512_11910.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Branch Inverses and Change-of-Variables Calculus

Proves that for positive weights `a_k > 0` and strictly increasing poles `b_0 < ⋯ < b_{n-1}`,
Glasser's map `u(x) = x - ∑ k, a_k / (x - b_k)` has strictly positive derivative `u'(x) ≥ 1` on
each of the `n + 1` open intervals `glasserInterval n b j` and maps each interval
diffeomorphically onto `ℝ`. Defines the `n + 1` inverse branches `x_j(u)`, establishes their
derivatives `x_j'(u) = (u'(x_j(u)))⁻¹`, and derives the branch-sum integral transformation
formula (Equations (4)–(5) of `EIMT.tex`).

## Main declarations

- `Papers.«arxiv-2512.11910».hasDerivAt_glasserMap`: derivative
  `1 + ∑ k, a_k / (x - b_k)^2`.
- `Papers.«arxiv-2512.11910».glasserBranch`: the unique inverse branch `x_j : ℝ → ℝ` on
  interval `j`.
- `Papers.«arxiv-2512.11910».hasDerivAt_glasserBranch`: derivative of `glasserBranch`.
- `Papers.«arxiv-2512.11910».integral_pow_mul_comp_glasserMap_eq_sum`: branch integral sum.

## Source correspondence

- `EIMT.tex` (`arXiv:2512.11910v1`), Section 2, Equations (3)–(5).

## Source discrepancies

- Equation (5) in `EIMT.tex` prints the upper summation limit over branches as `n` rather than
  `n + 1`; `integral_pow_mul_comp_glasserMap_eq_sum` sums over all `n + 1` branches
  `j : Fin (n + 1)`.
-/

namespace Papers.arxiv_2512_11910

open MeasureTheory Set Filter Topology

public section

/-- Derivative of `glasserMap n a b` at any point `x` away from the poles `b_0, ..., b_{n-1}`. -/
theorem hasDerivAt_glasserMap (n : ℕ) (a b : Fin n → ℝ) {x : ℝ} (hx : ∀ k : Fin n, x ≠ b k) :
    HasDerivAt (glasserMap n a b) (1 + ∑ k : Fin n, a k / (x - b k) ^ 2) x := by
  have hsum : HasDerivAt (fun t : ℝ => ∑ k : Fin n, a k / (t - b k))
      (∑ k : Fin n, -(a k / (x - b k) ^ 2)) x := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hsub : HasDerivAt (fun t : ℝ => t - b k) 1 x := (hasDerivAt_id x).sub_const (b k)
    have hne : x - b k ≠ 0 := sub_ne_zero.mpr (hx k)
    have hdiv := (hasDerivAt_const x (a k)).div hsub hne
    convert hdiv using 1
    ring
  have hmain := (hasDerivAt_id x).sub hsum
  change HasDerivAt (fun t : ℝ => t - ∑ k : Fin n, a k / (t - b k)) _ x at hmain
  have hfun : (fun t : ℝ => t - ∑ k : Fin n, a k / (t - b k)) = glasserMap n a b := by
    ext t; simp [glasserMap_apply]
  rw [hfun] at hmain
  convert hmain using 1
  simp [sub_eq_add_neg]

private lemma glasserMap_deriv_ge_one (n : ℕ) {a : Fin n → ℝ} (ha : ∀ k, 0 ≤ a k)
    (b : Fin n → ℝ) (x : ℝ) :
    1 ≤ 1 + ∑ k : Fin n, a k / (x - b k) ^ 2 := by
  have hnn : 0 ≤ ∑ k : Fin n, a k / (x - b k) ^ 2 :=
    Finset.sum_nonneg fun k _ => div_nonneg (ha k) (sq_nonneg _)
  linarith

private lemma glasserMap_deriv_pos (n : ℕ) {a : Fin n → ℝ} (ha : ∀ k, 0 ≤ a k)
    (b : Fin n → ℝ) (x : ℝ) :
    0 < 1 + ∑ k : Fin n, a k / (x - b k) ^ 2 := by
  linarith [glasserMap_deriv_ge_one n ha b x]

theorem differentiableOn_glasserMap_interval {n : ℕ} (a : Fin n → ℝ) {b : Fin n → ℝ}
    (hb : StrictMono b) (j : Fin (n + 1)) :
    DifferentiableOn ℝ (glasserMap n a b) (glasserInterval n b j) := fun _x hx =>
  (hasDerivAt_glasserMap n a b
    (notMem_range_of_mem_glasserInterval hb hx)).differentiableAt.differentiableWithinAt

theorem continuousOn_glasserMap_interval {n : ℕ} (a : Fin n → ℝ) {b : Fin n → ℝ}
    (hb : StrictMono b) (j : Fin (n + 1)) :
    ContinuousOn (glasserMap n a b) (glasserInterval n b j) :=
  (differentiableOn_glasserMap_interval a hb j).continuousOn

theorem convex_glasserInterval (n : ℕ) (b : Fin n → ℝ) (j : Fin (n + 1)) :
    Convex ℝ (glasserInterval n b j) := by
  by_cases hj0 : j.val = 0
  · have hj_eq : j = 0 := Fin.ext hj0
    subst hj_eq
    by_cases hn : n = 0
    · subst hn
      rw [glasserInterval_zero_of_eq_zero]
      exact convex_univ
    · rw [glasserInterval_zero_of_pos (Nat.pos_of_ne_zero hn)]
      exact convex_Iio _
  · by_cases hjn : j.val = n
    · have hj_eq : j = Fin.last n := Fin.ext hjn
      subst hj_eq
      rw [glasserInterval_last_of_pos (Nat.pos_of_ne_zero (by omega))]
      exact convex_Ioi _
    · have hj_lt : j.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hjn
      have hj_eq : j = ⟨j.val, j.isLt⟩ := rfl
      rw [hj_eq, glasserInterval_inner b (Nat.pos_of_ne_zero hj0) hj_lt]
      exact convex_Ioo _ _

theorem strictMonoOn_glasserMap_interval {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) (j : Fin (n + 1)) :
    StrictMonoOn (glasserMap n a b) (glasserInterval n b j) := by
  refine strictMonoOn_of_deriv_pos (convex_glasserInterval n b j)
    (continuousOn_glasserMap_interval a hb j) ?_
  intro x hx
  rw [(isOpen_glasserInterval n b j).interior_eq] at hx
  have hd := hasDerivAt_glasserMap n a b (notMem_range_of_mem_glasserInterval hb hx)
  rw [hd.deriv]
  exact glasserMap_deriv_pos n (fun k => le_of_lt (ha k)) b x

private lemma exists_le_and_ge_on_interval {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) (j : Fin (n + 1)) (u : ℝ) :
    ∃ x₁ ∈ glasserInterval n b j, ∃ x₂ ∈ glasserInterval n b j,
      x₁ ≤ x₂ ∧ glasserMap n a b x₁ ≤ u ∧ u ≤ glasserMap n a b x₂ := by
  by_cases hn : n = 0
  · subst hn
    have hj_eq : j = 0 := Fin.ext (by omega)
    subst hj_eq
    refine ⟨min u 0, by rw [glasserInterval_zero_of_eq_zero]; trivial,
      max u 0, by rw [glasserInterval_zero_of_eq_zero]; trivial, min_le_max, ?_, ?_⟩
    · rw [glasserMap_zero]; exact min_le_left _ _
    · rw [glasserMap_zero]; exact le_max_left _ _
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have ha_nn : ∀ k, 0 ≤ a k := fun k => le_of_lt (ha k)
    let A : ℝ := ∑ k : Fin n, a k
    have hA_nn : 0 ≤ A := Finset.sum_nonneg fun k _ => ha_nn k
    by_cases hj0 : j.val = 0
    · have hj_eq : j = 0 := Fin.ext hj0
      subst hj_eq
      rw [glasserInterval_zero_of_pos hn_pos]
      set b₀ := b ⟨0, hn_pos⟩
      set a₀ := a ⟨0, hn_pos⟩
      have ha₀ : 0 < a₀ := ha ⟨0, hn_pos⟩
      let x₁ : ℝ := min (b₀ - 1) (u - A - 1)
      have hx₁_mem : x₁ ∈ Iio b₀ := by
        rw [mem_Iio]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hx₁_val : glasserMap n a b x₁ ≤ u := by
        rw [glasserMap_apply]
        have hsum : -∑ k : Fin n, a k / (x₁ - b k) ≤ A := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun k _ => ?_
          have hbk : b₀ ≤ b k := hb.monotone (Nat.zero_le k.val)
          have hx₁_le : x₁ ≤ b₀ - 1 := min_le_left _ _
          have hpos_den : 1 ≤ b k - x₁ := by linarith
          have hdiv : a k / (b k - x₁) ≤ a k / 1 :=
            div_le_div_of_nonneg_left (ha_nn k) zero_lt_one hpos_den
          have heq : -(a k / (x₁ - b k)) = a k / (b k - x₁) := by
            rw [← div_neg, neg_sub]
          linarith
        have hx₁_u : x₁ ≤ u - A - 1 := min_le_right _ _
        linarith
      let M : ℝ := |u| + |b₀| + 2
      have hM : 0 < M := by positivity
      let δ : ℝ := min 1 (a₀ / M)
      have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos ha₀ hM)
      let x₂ : ℝ := b₀ - δ
      have hx₂_mem : x₂ ∈ Iio b₀ := by rw [mem_Iio]; linarith
      have hx₂_val : u ≤ glasserMap n a b x₂ := by
        rw [glasserMap_apply]
        have hterm₀ : a₀ / δ ≤ -(a₀ / (x₂ - b₀)) := by
          have : -(a₀ / (x₂ - b₀)) = a₀ / (b₀ - x₂) := by rw [← div_neg, neg_sub]
          rw [this]
          have hsub : b₀ - x₂ = δ := by simp [x₂]
          rw [hsub]
        have hrest : 0 ≤ ∑ k ∈ Finset.univ.erase ⟨0, hn_pos⟩, -(a k / (x₂ - b k)) := by
          refine Finset.sum_nonneg fun k _ => ?_
          have hbk : b₀ ≤ b k := hb.monotone (Nat.zero_le k.val)
          have : -(a k / (x₂ - b k)) = a k / (b k - x₂) := by rw [← div_neg, neg_sub]
          rw [this]
          exact div_nonneg (ha_nn k) (by linarith)
        have hsplit : -∑ k : Fin n, a k / (x₂ - b k) =
            -(a₀ / (x₂ - b₀)) + ∑ k ∈ Finset.univ.erase ⟨0, hn_pos⟩, -(a k / (x₂ - b k)) := by
          rw [← Finset.sum_neg_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hn_pos⟩)]
        have hδ_le : δ ≤ a₀ / M := min_le_right _ _
        have hM_le : M ≤ a₀ / δ := (le_div_iff₀ hδ_pos).mpr (by
          have := (le_div_iff₀ hM).mp hδ_le
          linarith)
        have habs_u : u ≤ |u| := le_abs_self u
        have habs_b : -b₀ ≤ |b₀| := neg_le_abs b₀
        have hδ_one : δ ≤ 1 := min_le_left _ _
        linarith
      by_cases hle : x₁ ≤ x₂
      · exact ⟨x₁, hx₁_mem, x₂, hx₂_mem, hle, hx₁_val, hx₂_val⟩
      · push Not at hle
        have hmono := strictMonoOn_glasserMap_interval ha hb 0
        rw [glasserInterval_zero_of_pos hn_pos] at hmono
        have := hmono hx₂_mem hx₁_mem hle
        linarith
    · by_cases hjn : j.val = n
      · have hj_eq : j = Fin.last n := Fin.ext hjn
        subst hj_eq
        rw [glasserInterval_last_of_pos hn_pos]
        have hlast_idx : n - 1 < n := Nat.sub_lt hn_pos Nat.one_pos
        set bL := b ⟨n - 1, hlast_idx⟩
        set aL := a ⟨n - 1, hlast_idx⟩
        have haL : 0 < aL := ha ⟨n - 1, hlast_idx⟩
        let M : ℝ := |u| + |bL| + 2
        have hM : 0 < M := by positivity
        let δ : ℝ := min 1 (aL / M)
        have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos haL hM)
        let x₁ : ℝ := bL + δ
        have hx₁_mem : x₁ ∈ Ioi bL := by rw [mem_Ioi]; linarith
        have hx₁_val : glasserMap n a b x₁ ≤ u := by
          rw [glasserMap_apply]
          have htermL : aL / δ ≤ aL / (x₁ - bL) := by
            have : x₁ - bL = δ := by simp [x₁]
            rw [this]
          have hrest : 0 ≤ ∑ k ∈ Finset.univ.erase ⟨n - 1, hlast_idx⟩, a k / (x₁ - b k) := by
            refine Finset.sum_nonneg fun k _ => ?_
            have hbk : b k ≤ bL := hb.monotone (Nat.le_sub_one_of_lt k.isLt)
            exact div_nonneg (ha_nn k) (by linarith)
          have hsplit : ∑ k : Fin n, a k / (x₁ - b k) =
              aL / (x₁ - bL) + ∑ k ∈ Finset.univ.erase ⟨n - 1, hlast_idx⟩, a k / (x₁ - b k) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨n - 1, hlast_idx⟩)]
          have hδ_le : δ ≤ aL / M := min_le_right _ _
          have hM_le : M ≤ aL / δ := (le_div_iff₀ hδ_pos).mpr (by
            have := (le_div_iff₀ hM).mp hδ_le
            linarith)
          have habs_u : -u ≤ |u| := neg_le_abs u
          have habs_b : bL ≤ |bL| := le_abs_self bL
          have hδ_one : δ ≤ 1 := min_le_left _ _
          linarith
        let x₂ : ℝ := max (bL + 1) (u + A + 1)
        have hx₂_mem : x₂ ∈ Ioi bL := by
          rw [mem_Ioi]; exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
        have hx₂_val : u ≤ glasserMap n a b x₂ := by
          rw [glasserMap_apply]
          have hsum : ∑ k : Fin n, a k / (x₂ - b k) ≤ A := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hbk : b k ≤ bL := hb.monotone (Nat.le_sub_one_of_lt k.isLt)
            have hx₂_ge : bL + 1 ≤ x₂ := le_max_left _ _
            have hdiv : a k / (x₂ - b k) ≤ a k / 1 :=
              div_le_div_of_nonneg_left (ha_nn k) zero_lt_one (by linarith)
            linarith
          have hx₂_u : u + A + 1 ≤ x₂ := le_max_right _ _
          linarith
        by_cases hle : x₁ ≤ x₂
        · exact ⟨x₁, hx₁_mem, x₂, hx₂_mem, hle, hx₁_val, hx₂_val⟩
        · push Not at hle
          have hmono := strictMonoOn_glasserMap_interval ha hb (Fin.last n)
          rw [glasserInterval_last_of_pos hn_pos] at hmono
          have := hmono hx₂_mem hx₁_mem hle
          linarith
      · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj0
        have hj_lt : j.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hjn
        have hj_eq : j = ⟨j.val, j.isLt⟩ := rfl
        rw [glasserInterval_inner b hj_pos hj_lt]
        set L := b ⟨j.val - 1, by omega⟩
        set R := b ⟨j.val, hj_lt⟩
        have hLR : L < R := hb (Fin.mk_lt_mk.mpr (by omega))
        set aL := a ⟨j.val - 1, by omega⟩
        set aR := a ⟨j.val, hj_lt⟩
        have haL : 0 < aL := ha ⟨j.val - 1, by omega⟩
        have haR : 0 < aR := ha ⟨j.val, hj_lt⟩
        let M : ℝ := |L| + |R| + |u| + 1 + (2 / (R - L)) * A
        have hM : 0 < M := by positivity
        let δ₁ : ℝ := min ((R - L) / 2) (aL / M)
        have hδ₁_pos : 0 < δ₁ := lt_min (by linarith) (div_pos haL hM)
        let x₁ : ℝ := L + δ₁
        have hx₁_mem : x₁ ∈ Ioo L R := by
          rw [mem_Ioo]
          have : δ₁ ≤ (R - L) / 2 := min_le_left _ _
          exact ⟨by linarith, by linarith⟩
        have hx₁_val : glasserMap n a b x₁ ≤ u := by
          rw [glasserMap_apply]
          have htermL : aL / δ₁ ≤ aL / (x₁ - L) := by
            have : x₁ - L = δ₁ := by simp [x₁]
            rw [this]
          have hrest : -(2 / (R - L)) * A ≤
              ∑ k ∈ Finset.univ.erase ⟨j.val - 1, by omega⟩, a k / (x₁ - b k) := by
            have hbound : ∑ k ∈ Finset.univ.erase ⟨j.val - 1, by omega⟩, (-(2 / (R - L)) * a k) ≤
                ∑ k ∈ Finset.univ.erase ⟨j.val - 1, by omega⟩, a k / (x₁ - b k) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hne_idx : k.val ≠ j.val - 1 := fun h =>
                (Finset.mem_erase.mp hk).1 (Fin.ext h)
              by_cases hlt_k : k.val < j.val - 1
              · have hbk : b k ≤ L := hb.monotone (Fin.mk_le_mk.mpr (by omega))
                have hpos : 0 ≤ a k / (x₁ - b k) := div_nonneg (ha_nn k) (by linarith)
                have hneg : -(2 / (R - L)) * a k ≤ 0 :=
                  mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (ha_nn k)
                linarith
              · have hge_k : j.val ≤ k.val := by omega
                have hbk : R ≤ b k := hb.monotone (Fin.mk_le_mk.mpr hge_k)
                have hx₁_mid : x₁ ≤ (L + R) / 2 := by
                  have : δ₁ ≤ (R - L) / 2 := min_le_left _ _
                  linarith
                have hden : (R - L) / 2 ≤ b k - x₁ := by linarith
                have hdiv : a k / (b k - x₁) ≤ a k / ((R - L) / 2) :=
                  div_le_div_of_nonneg_left (ha_nn k) (by linarith) hden
                have heq1 : a k / (x₁ - b k) = -(a k / (b k - x₁)) := by
                  rw [← div_neg, neg_sub]
                have heq2 : a k / ((R - L) / 2) = (2 / (R - L)) * a k := by field_simp
                linarith
            have hle_A : ∑ k ∈ Finset.univ.erase ⟨j.val - 1, by omega⟩, a k ≤ A :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                (fun k _ _ => ha_nn k)
            have hfactor : ∑ k ∈ Finset.univ.erase ⟨j.val - 1, by omega⟩, (-(2 / (R - L)) * a k) =
                -(2 / (R - L)) * ∑ k ∈ Finset.univ.erase ⟨j.val - 1, by omega⟩, a k := by
              rw [← Finset.mul_sum]
            have hpos_c : 0 ≤ 2 / (R - L) := by positivity
            linarith [mul_le_mul_of_nonneg_left hle_A hpos_c]
          have hsplit : ∑ k : Fin n, a k / (x₁ - b k) =
              aL / (x₁ - L) + ∑ k ∈ Finset.univ.erase ⟨j.val - 1, by omega⟩, a k / (x₁ - b k) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨j.val - 1, by omega⟩)]
          have hδ₁_le : δ₁ ≤ aL / M := min_le_right _ _
          have hM_le : M ≤ aL / δ₁ := (le_div_iff₀ hδ₁_pos).mpr (by
            have := (le_div_iff₀ hM).mp hδ₁_le
            linarith)
          have habs_u : -u ≤ |u| := neg_le_abs u
          have habs_L : L ≤ |L| := le_abs_self L
          have hδ₁_bound : δ₁ ≤ (R - L) / 2 := min_le_left _ _
          have habs_R : R ≤ |R| := le_abs_self R
          have habs_L2 : -L ≤ |L| := neg_le_abs L
          linarith
        let δ₂ : ℝ := min ((R - L) / 2) (aR / M)
        have hδ₂_pos : 0 < δ₂ := lt_min (by linarith) (div_pos haR hM)
        let x₂ : ℝ := R - δ₂
        have hx₂_mem : x₂ ∈ Ioo L R := by
          rw [mem_Ioo]
          have : δ₂ ≤ (R - L) / 2 := min_le_left _ _
          exact ⟨by linarith, by linarith⟩
        have hx₂_val : u ≤ glasserMap n a b x₂ := by
          rw [glasserMap_apply]
          have htermR : aR / δ₂ ≤ -(aR / (x₂ - R)) := by
            have : -(aR / (x₂ - R)) = aR / (R - x₂) := by rw [← div_neg, neg_sub]
            rw [this]
            have : R - x₂ = δ₂ := by simp [x₂]
            rw [this]
          have hrest : -(2 / (R - L)) * A ≤
              ∑ k ∈ Finset.univ.erase ⟨j.val, hj_lt⟩, -(a k / (x₂ - b k)) := by
            have hbound : ∑ k ∈ Finset.univ.erase ⟨j.val, hj_lt⟩, (-(2 / (R - L)) * a k) ≤
                ∑ k ∈ Finset.univ.erase ⟨j.val, hj_lt⟩, -(a k / (x₂ - b k)) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hne_idx : k.val ≠ j.val := fun h =>
                (Finset.mem_erase.mp hk).1 (Fin.ext h)
              by_cases hgt_k : j.val < k.val
              · have hbk : R ≤ b k := hb.monotone (Fin.mk_le_mk.mpr (by omega))
                have heq : -(a k / (x₂ - b k)) = a k / (b k - x₂) := by rw [← div_neg, neg_sub]
                rw [heq]
                have hpos : 0 ≤ a k / (b k - x₂) := div_nonneg (ha_nn k) (by linarith)
                have hneg : -(2 / (R - L)) * a k ≤ 0 :=
                  mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (ha_nn k)
                linarith
              · have hle_k : k.val ≤ j.val - 1 := by omega
                have hbk : b k ≤ L := hb.monotone (Fin.mk_le_mk.mpr hle_k)
                have hx₂_mid : (L + R) / 2 ≤ x₂ := by
                  have : δ₂ ≤ (R - L) / 2 := min_le_left _ _
                  linarith
                have hden : (R - L) / 2 ≤ x₂ - b k := by linarith
                have hdiv : a k / (x₂ - b k) ≤ a k / ((R - L) / 2) :=
                  div_le_div_of_nonneg_left (ha_nn k) (by linarith) hden
                have heq2 : a k / ((R - L) / 2) = (2 / (R - L)) * a k := by field_simp
                linarith
            have hle_A : ∑ k ∈ Finset.univ.erase ⟨j.val, hj_lt⟩, a k ≤ A :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                (fun k _ _ => ha_nn k)
            have hfactor : ∑ k ∈ Finset.univ.erase ⟨j.val, hj_lt⟩, (-(2 / (R - L)) * a k) =
                -(2 / (R - L)) * ∑ k ∈ Finset.univ.erase ⟨j.val, hj_lt⟩, a k := by
              rw [← Finset.mul_sum]
            have hpos_c : 0 ≤ 2 / (R - L) := by positivity
            linarith [mul_le_mul_of_nonneg_left hle_A hpos_c]
          have hsplit : -∑ k : Fin n, a k / (x₂ - b k) =
              -(aR / (x₂ - R)) +
                ∑ k ∈ Finset.univ.erase ⟨j.val, hj_lt⟩, -(a k / (x₂ - b k)) := by
            rw [← Finset.sum_neg_distrib,
              ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨j.val, hj_lt⟩)]
          have hδ₂_le : δ₂ ≤ aR / M := min_le_right _ _
          have hM_le : M ≤ aR / δ₂ := (le_div_iff₀ hδ₂_pos).mpr (by
            have := (le_div_iff₀ hM).mp hδ₂_le
            linarith)
          have habs_u : u ≤ |u| := le_abs_self u
          have habs_L : L ≤ |L| := le_abs_self L
          have habs_R1 : R ≤ |R| := le_abs_self R
          have habs_R2 : -R ≤ |R| := neg_le_abs R
          have hδ₂_bound : δ₂ ≤ (R - L) / 2 := min_le_left _ _
          have hx₂_def : x₂ = R - δ₂ := rfl
          have hM_def : M = |L| + |R| + |u| + 1 + (2 / (R - L)) * A := rfl
          have habs_L2 : -L ≤ |L| := neg_le_abs L
          have hL_nn : 0 ≤ |L| := abs_nonneg L
          have hR_nn : 0 ≤ |R| := abs_nonneg R
          have hhalf : (R - L) / 2 ≤ |L| + |R| := by linarith
          have hrest' : -(2 / (R - L) * A) ≤
              ∑ k ∈ Finset.univ.erase ⟨j.val, hj_lt⟩, -(a k / (x₂ - b k)) := by
            linarith [neg_mul (2 / (R - L)) A, hrest]
          rw [sub_eq_add_neg]
          linarith
        by_cases hle : x₁ ≤ x₂
        · exact ⟨x₁, hx₁_mem, x₂, hx₂_mem, hle, hx₁_val, hx₂_val⟩
        · push Not at hle
          have hmono := strictMonoOn_glasserMap_interval ha hb j
          rw [glasserInterval_inner b hj_pos hj_lt] at hmono
          have := hmono hx₂_mem hx₁_mem hle
          linarith

/-- Existence and uniqueness of the inverse branch of `glasserMap n a b` on each open interval
`glasserInterval n b j` (`j : Fin (n + 1)`). -/
theorem existsUnique_glasserBranch {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) (j : Fin (n + 1)) (u : ℝ) :
    ∃! x ∈ glasserInterval n b j, glasserMap n a b x = u := by
  rcases exists_le_and_ge_on_interval ha hb j u with ⟨x₁, hx₁, x₂, hx₂, hle, hu₁, hu₂⟩
  have hsub : Icc x₁ x₂ ⊆ glasserInterval n b j :=
    (convex_glasserInterval n b j).ordConnected.out hx₁ hx₂
  have hcont : ContinuousOn (glasserMap n a b) (Icc x₁ x₂) :=
    (continuousOn_glasserMap_interval a hb j).mono hsub
  rcases intermediate_value_Icc hle hcont ⟨hu₁, hu₂⟩ with ⟨x, hx_icc, hux⟩
  refine ⟨x, ⟨hsub hx_icc, hux⟩, ?_⟩
  rintro y ⟨hy_int, huy⟩
  exact (strictMonoOn_glasserMap_interval ha hb j).injOn hy_int (hsub hx_icc) (huy.trans hux.symm)

/-- The `j`-th smooth inverse branch `x_j : ℝ → ℝ` (`j : Fin (n + 1)`) of `glasserMap n a b`
mapping `ℝ` diffeomorphically onto `glasserInterval n b j` (Section 2 of `EIMT.tex`). -/
noncomputable def glasserBranch {n : ℕ} (a b : Fin n → ℝ) (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) (j : Fin (n + 1)) (u : ℝ) : ℝ :=
  (existsUnique_glasserBranch ha hb j u).choose

theorem glasserBranch_mem_interval {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) (j : Fin (n + 1)) (u : ℝ) :
    glasserBranch a b ha hb j u ∈ glasserInterval n b j :=
  (existsUnique_glasserBranch ha hb j u).choose_spec.1.1

theorem glasserMap_glasserBranch {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) (j : Fin (n + 1)) (u : ℝ) :
    glasserMap n a b (glasserBranch a b ha hb j u) = u :=
  (existsUnique_glasserBranch ha hb j u).choose_spec.1.2

theorem glasserBranch_glasserMap {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) {j : Fin (n + 1)} {x : ℝ} (hx : x ∈ glasserInterval n b j) :
    glasserBranch a b ha hb j (glasserMap n a b x) = x :=
  ((existsUnique_glasserBranch ha hb j (glasserMap n a b x)).choose_spec.2 x ⟨hx, rfl⟩).symm

theorem strictMono_glasserBranch {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) (j : Fin (n + 1)) :
    StrictMono (glasserBranch a b ha hb j) := by
  intro u₁ u₂ hu
  by_contra hle
  push Not at hle
  have hmono := strictMonoOn_glasserMap_interval ha hb j
  have h1 := glasserBranch_mem_interval ha hb j u₁
  have h2 := glasserBranch_mem_interval ha hb j u₂
  rcases eq_or_lt_of_le hle with heq | hlt
  · have : u₁ = u₂ := by
      rw [← glasserMap_glasserBranch ha hb j u₁, ← glasserMap_glasserBranch ha hb j u₂, heq]
    linarith
  · have := hmono h2 h1 hlt
    rw [glasserMap_glasserBranch, glasserMap_glasserBranch] at this
    linarith

theorem range_glasserBranch {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) (j : Fin (n + 1)) :
    Set.range (glasserBranch a b ha hb j) = glasserInterval n b j := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact glasserBranch_mem_interval ha hb j u
  · intro hx
    exact ⟨glasserMap n a b x, glasserBranch_glasserMap ha hb hx⟩

private lemma continuous_of_strictMono_orderIso {S : Set ℝ} [OrderTopology S]
    (f : ℝ → ℝ) (hf_mem : ∀ u, f u ∈ S) (hf_mono : StrictMono f)
    (g : ℝ → ℝ) (hg_left : ∀ u, g (f u) = u) (hg_right : ∀ x ∈ S, f (g x) = x) :
    Continuous f := by
  let e : ℝ ≃o S :=
    { toFun := fun u => ⟨f u, hf_mem u⟩
      invFun := fun x => g x.1
      left_inv := hg_left
      right_inv := fun x => Subtype.ext (hg_right x.1 x.2)
      map_rel_iff' := hf_mono.le_iff_le }
  exact continuous_subtype_val.comp e.continuous

theorem continuous_glasserBranch {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) (j : Fin (n + 1)) :
    Continuous (glasserBranch a b ha hb j) := by
  have hmem := glasserBranch_mem_interval ha hb j
  have hmono := strictMono_glasserBranch ha hb j
  have hleft := glasserMap_glasserBranch ha hb j
  have hright : ∀ x ∈ glasserInterval n b j,
      glasserBranch a b ha hb j (glasserMap n a b x) = x :=
    fun _ hx => glasserBranch_glasserMap ha hb hx
  by_cases hj0 : j.val = 0
  · have hj_eq : j = 0 := Fin.ext hj0
    subst hj_eq
    by_cases hn : n = 0
    · subst hn
      have hmem' : ∀ u, glasserBranch a b ha hb 0 u ∈ (Set.univ : Set ℝ) := fun _ => trivial
      have hright' : ∀ x ∈ (Set.univ : Set ℝ),
          glasserBranch a b ha hb 0 (glasserMap 0 a b x) = x :=
        fun x _ => hright x (by rw [glasserInterval_zero_of_eq_zero]; trivial)
      exact continuous_of_strictMono_orderIso _ hmem' hmono _ hleft hright'
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      have hmem' : ∀ u, glasserBranch a b ha hb 0 u ∈ Iio (b ⟨0, hn_pos⟩) := by
        intro u; rw [← glasserInterval_zero_of_pos hn_pos]; exact hmem u
      have hright' : ∀ x ∈ Iio (b ⟨0, hn_pos⟩),
          glasserBranch a b ha hb 0 (glasserMap n a b x) = x := by
        intro x hx; rw [← glasserInterval_zero_of_pos hn_pos] at hx; exact hright x hx
      exact continuous_of_strictMono_orderIso _ hmem' hmono _ hleft hright'
  · by_cases hjn : j.val = n
    · have hj_eq : j = Fin.last n := Fin.ext hjn
      subst hj_eq
      have hn_pos : 0 < n := Nat.pos_of_ne_zero (by omega)
      have hmem' : ∀ u, glasserBranch a b ha hb (Fin.last n) u ∈
          Ioi (b ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩) := by
        intro u; rw [← glasserInterval_last_of_pos hn_pos]; exact hmem u
      have hright' : ∀ x ∈ Ioi (b ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩),
          glasserBranch a b ha hb (Fin.last n) (glasserMap n a b x) = x := by
        intro x hx; rw [← glasserInterval_last_of_pos hn_pos] at hx; exact hright x hx
      exact continuous_of_strictMono_orderIso _ hmem' hmono _ hleft hright'
    · have hj_lt : j.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hjn
      have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj0
      have hj_eq : j = ⟨j.val, j.isLt⟩ := rfl
      have hmem' : ∀ u, glasserBranch a b ha hb j u ∈
          Ioo (b ⟨j.val - 1, by omega⟩) (b ⟨j.val, hj_lt⟩) := by
        intro u; rw [← glasserInterval_inner b hj_pos hj_lt]; exact hmem u
      have hright' : ∀ x ∈ Ioo (b ⟨j.val - 1, by omega⟩) (b ⟨j.val, hj_lt⟩),
          glasserBranch a b ha hb j (glasserMap n a b x) = x := by
        intro x hx; rw [← glasserInterval_inner b hj_pos hj_lt] at hx; exact hright x hx
      exact continuous_of_strictMono_orderIso _ hmem' hmono _ hleft hright'

/-- Derivative of the `j`-th inverse branch `x_j(u)` with respect to `u`:
`x_j'(u) = (1 + ∑ k, a_k / (x_j(u) - b_k)^2)⁻¹ > 0` (Equation (5) of `EIMT.tex`). -/
theorem hasDerivAt_glasserBranch {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) (j : Fin (n + 1)) (u : ℝ) :
    HasDerivAt (glasserBranch a b ha hb j)
      ((1 + ∑ k : Fin n, a k / (glasserBranch a b ha hb j u - b k) ^ 2)⁻¹) u := by
  set x := glasserBranch a b ha hb j u
  have hx_mem : x ∈ glasserInterval n b j := glasserBranch_mem_interval ha hb j u
  have hd_u : HasDerivAt (glasserMap n a b)
      (1 + ∑ k : Fin n, a k / (x - b k) ^ 2) x :=
    hasDerivAt_glasserMap n a b (notMem_range_of_mem_glasserInterval hb hx_mem)
  have hd_ne : 1 + ∑ k : Fin n, a k / (x - b k) ^ 2 ≠ 0 :=
    ne_of_gt (glasserMap_deriv_pos n (fun k => le_of_lt (ha k)) b x)
  have hcont : ContinuousAt (glasserBranch a b ha hb j) u :=
    (continuous_glasserBranch ha hb j).continuousAt
  have hinv : ∀ᶠ y in 𝓝 u, glasserMap n a b (glasserBranch a b ha hb j y) = y :=
    Filter.Eventually.of_forall fun y => glasserMap_glasserBranch ha hb j y
  exact hd_u.of_local_left_inverse hcont hd_ne hinv

theorem deriv_glasserBranch_pos {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) (j : Fin (n + 1)) (u : ℝ) :
    0 < deriv (glasserBranch a b ha hb j) u := by
  rw [(hasDerivAt_glasserBranch ha hb j u).deriv]
  exact inv_pos.mpr (glasserMap_deriv_pos n (fun k => le_of_lt (ha k)) b _)

/-- Almost-everywhere partition of `ℝ` into the `n + 1` open branch intervals
`glasserInterval n b j`. -/
theorem aeEq_iUnion_glasserInterval {n : ℕ} {b : Fin n → ℝ} (hb : StrictMono b) :
    (⋃ j : Fin (n + 1), glasserInterval n b j) =ᵐ[volume] Set.univ := by
  rw [iUnion_glasserInterval hb]
  have hzero : volume (Set.range b) = 0 := (Set.finite_range b).measure_zero volume
  exact Filter.eventuallyEqSet_univ.mpr (by rw [mem_ae_iff]; simpa using hzero)

private lemma integrableOn_biUnion_glasserInterval {n : ℕ} (b : Fin n → ℝ) (g : ℝ → ℝ)
    (s : Finset (Fin (n + 1))) :
    IntegrableOn g (⋃ j ∈ s, glasserInterval n b j) ↔
      ∀ j ∈ s, IntegrableOn g (glasserInterval n b j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, integrableOn_union, ih]
    simp

/-- Integrability on `ℝ` is equivalent to `IntegrableOn` on every open branch interval
`glasserInterval n b j`. -/
theorem integrable_iff_integrableOn_glasserInterval {n : ℕ} {b : Fin n → ℝ} (hb : StrictMono b)
    (g : ℝ → ℝ) :
    Integrable g ↔ ∀ j : Fin (n + 1), IntegrableOn g (glasserInterval n b j) := by
  rw [← integrableOn_univ, ← integrableOn_congr_set_ae (aeEq_iUnion_glasserInterval hb)]
  have huniv : (⋃ j : Fin (n + 1), glasserInterval n b j) =
      ⋃ j ∈ (Finset.univ : Finset (Fin (n + 1))), glasserInterval n b j := by simp
  rw [huniv, integrableOn_biUnion_glasserInterval]
  simp

private lemma setIntegral_biUnion_glasserInterval {n : ℕ} {b : Fin n → ℝ} (hb : StrictMono b)
    {g : ℝ → ℝ} (hg : Integrable g) (s : Finset (Fin (n + 1))) :
    ∫ x in ⋃ j ∈ s, glasserInterval n b j, g x =
      ∑ j ∈ s, ∫ x in glasserInterval n b j, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hdisj : Disjoint (glasserInterval n b a) (⋃ j ∈ s, glasserInterval n b j) := by
      rw [Set.disjoint_iUnion_right]
      intro j
      rw [Set.disjoint_iUnion_right]
      intro hj
      exact pairwise_disjoint_glasserInterval hb (ne_of_mem_of_not_mem hj ha).symm
    have hmeas : MeasurableSet (⋃ j ∈ s, glasserInterval n b j) :=
      Finset.measurableSet_biUnion s fun j _ => measurableSet_glasserInterval n b j
    rw [setIntegral_union hdisj hmeas hg.integrableOn hg.integrableOn, ih]

/-- Decomposition of a Lebesgue integral on `ℝ` into the sum of integrals over the `n + 1` branch
intervals (Equation (4) of `EIMT.tex`). -/
theorem integral_eq_sum_glasserInterval {n : ℕ} {b : Fin n → ℝ} (hb : StrictMono b)
    {g : ℝ → ℝ} (hg : Integrable g) :
    ∫ x : ℝ, g x = ∑ j : Fin (n + 1), ∫ x in glasserInterval n b j, g x := by
  rw [← setIntegral_univ, ← setIntegral_congr_set (aeEq_iUnion_glasserInterval hb)]
  have huniv : (⋃ j : Fin (n + 1), glasserInterval n b j) =
      ⋃ j ∈ (Finset.univ : Finset (Fin (n + 1))), glasserInterval n b j := by simp
  rw [huniv, setIntegral_biUnion_glasserInterval hb hg]

/-- Change-of-variables formula on the `j`-th branch interval:
`∫ x in glasserInterval n b j, g x = ∫ u, deriv x_j u * g (x_j u)`. -/
theorem setIntegral_glasserInterval_eq {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) (j : Fin (n + 1)) (g : ℝ → ℝ) :
    ∫ x in glasserInterval n b j, g x =
      ∫ u : ℝ, deriv (glasserBranch a b ha hb j) u * g (glasserBranch a b ha hb j u) := by
  have hrange : glasserBranch a b ha hb j '' Set.univ = glasserInterval n b j := by
    rw [image_univ, range_glasserBranch]
  rw [← hrange]
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn
    MeasurableSet.univ
    (fun u _ => (hasDerivAt_glasserBranch ha hb j u).hasDerivWithinAt)
    ((strictMono_glasserBranch ha hb j).monotone.monotoneOn Set.univ)
    g
  simp only [setIntegral_univ, smul_eq_mul, (hasDerivAt_glasserBranch ha hb j _).deriv] at h ⊢
  exact h

/-- Integrability criterion on the `j`-th branch interval under branch change of variables. -/
theorem integrableOn_glasserInterval_iff {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) (j : Fin (n + 1)) (g : ℝ → ℝ) :
    IntegrableOn g (glasserInterval n b j) ↔
      Integrable (fun u : ℝ =>
        deriv (glasserBranch a b ha hb j) u * g (glasserBranch a b ha hb j u)) := by
  have hrange : glasserBranch a b ha hb j '' Set.univ = glasserInterval n b j := by
    rw [image_univ, range_glasserBranch]
  rw [← hrange]
  have h := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    MeasurableSet.univ
    (fun u _ => (hasDerivAt_glasserBranch ha hb j u).hasDerivWithinAt)
    ((strictMono_glasserBranch ha hb j).monotone.monotoneOn Set.univ)
    g
  simp only [integrableOn_univ, smul_eq_mul, (hasDerivAt_glasserBranch ha hb j _).deriv] at h ⊢
  exact h

private lemma integrable_finset_sum_fun {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun u : ℝ => ∑ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun u : ℝ => ∑ i ∈ insert a s, f i u) =
        fun u : ℝ => f a u + ∑ i ∈ s, f i u := by
      ext u; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    ∫ u : ℝ, ∑ i ∈ s, f i u = ∑ i ∈ s, ∫ u : ℝ, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun u : ℝ => ∑ i ∈ insert a s, f i u) =
        fun u : ℝ => f a u + ∑ i ∈ s, f i u := by
      ext u; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fun s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Branch-sum reduction for `∫ x, x^m * F (u(x))` (Equation (5) of `EIMT.tex`, corrected to sum
over all `n + 1` inverse branches). -/
theorem integral_pow_mul_comp_glasserMap_eq_sum {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) (m : ℕ) {F : ℝ → ℝ}
    (hF : Integrable (fun x : ℝ => x ^ m * F (glasserMap n a b x))) :
    ∫ x : ℝ, x ^ m * F (glasserMap n a b x) =
      ∫ u : ℝ,
        (∑ j : Fin (n + 1),
          (glasserBranch a b ha hb j u) ^ m * deriv (glasserBranch a b ha hb j) u) * F u := by
  rw [integral_eq_sum_glasserInterval hb hF]
  have hterm : ∀ j : Fin (n + 1),
      (∫ x in glasserInterval n b j, x ^ m * F (glasserMap n a b x)) =
        ∫ u : ℝ,
          ((glasserBranch a b ha hb j u) ^ m * deriv (glasserBranch a b ha hb j) u) * F u := by
    intro j
    rw [setIntegral_glasserInterval_eq ha hb j]
    congr 1 with u
    rw [glasserMap_glasserBranch]
    ring
  simp_rw [hterm]
  have hint : ∀ j : Fin (n + 1), Integrable (fun u : ℝ =>
      ((glasserBranch a b ha hb j u) ^ m * deriv (glasserBranch a b ha hb j) u) * F u) := by
    intro j
    have hj := (integrableOn_glasserInterval_iff ha hb j
      (fun x : ℝ => x ^ m * F (glasserMap n a b x))).mp hF.integrableOn
    refine hj.congr (Filter.Eventually.of_forall fun u => ?_)
    simp only [glasserMap_glasserBranch]
    ring
  rw [← integral_finset_sum_fun Finset.univ _ (fun j _ => hint j)]
  congr 1 with u
  rw [Finset.sum_mul]

end

end Papers.arxiv_2512_11910
