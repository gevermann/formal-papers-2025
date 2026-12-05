module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Dimitris
   Fotakis, Panagiotis Patsilinakos, Michalis Xefteris, "Polynomial Time Learning-Augmented
   Algorithms for NP-hard Permutation Problems", arXiv:2502.00841,
   https://arxiv.org/abs/2502.00841. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00841.Defs
public import Papers.arxiv_2502_00841.BravermanMosselPrep
public import Papers.arxiv_2502_00841.QueryModel
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-Resampling MWU Noisy Binary Search

This module implements a zero-resampling multiplicative-weights (MWU) noisy binary search
(`mwuSearchProg`) for inserting an element `x` into a sequence of `R` separated blocks
`C : Fin R → Fin (2 * T) → Fin n`.

Even when one block `i₀` is ambiguous (containing elements on both sides of `x` in the hidden
ordering), `mwuSearchProg` makes at most `2 * T` distinct queries in `{x} × image C` and outputs
a gap `g ∈ {i₀, i₀ + 1}` except with probability at most
`4 * Real.sqrt (R + 1) * (1 - ε ^ 2 / 8) ^ (T / 4 - 1)`, proved unconditionally via a two-sided
Hellinger stopped-potential supermartingale.

## Main definitions

- `Papers.arxiv_2502_00841.mwuSearchProg`: zero-resampling MWU noisy binary search returning a
  gap index `g ≤ R`.

## Main results

- `Papers.arxiv_2502_00841.mwuSearchProg_maxQueries_le`: `mwuSearchProg` makes at most `2 * T`
  queries on every execution path.
- `Papers.arxiv_2502_00841.mwuSearchProg_queriesIn`: every query accesses `{x} × image C`.
- `Papers.arxiv_2502_00841.mwuSearchProg_fail_prob_le`: unconditional exponential failure-rate
  bound `≤ 4 * √(R + 1) * (1 - ε² / 8) ^ (T / 4 - 1)`.
-/

public section

namespace Papers.arxiv_2502_00841

open MeasureTheory ProbabilityTheory Finset

/-! ### Quantiles and Multiplicative Weight Updates -/

private def totalWeight {R : ℕ} (w : Fin (R + 1) → ℝ) : ℝ :=
  ∑ g : Fin (R + 1), w g

private def prefixWeight {R : ℕ} (w : Fin (R + 1) → ℝ) (j : ℕ) : ℝ :=
  ∑ g : Fin (R + 1) with g.val ≤ j, w g

private def suffixWeight {R : ℕ} (w : Fin (R + 1) → ℝ) (j : ℕ) : ℝ :=
  ∑ g : Fin (R + 1) with j < g.val, w g

private theorem prefixWeight_add_suffixWeight {R : ℕ} (w : Fin (R + 1) → ℝ) (j : ℕ) :
    prefixWeight w j + suffixWeight w j = totalWeight w := by
  unfold prefixWeight suffixWeight totalWeight
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun g : Fin (R + 1) ↦ g.val ≤ j)]
  congr 2
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]

private theorem prefixWeight_last {R : ℕ} (w : Fin (R + 1) → ℝ) :
    prefixWeight w R = totalWeight w := by
  unfold prefixWeight totalWeight
  congr 1
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  omega

private theorem totalWeight_pos {R : ℕ} {w : Fin (R + 1) → ℝ} (hw : ∀ g, 0 < w g) :
    0 < totalWeight w :=
  Finset.sum_pos (fun g _ ↦ hw g) ⟨⟨0, Nat.succ_pos R⟩, Finset.mem_univ _⟩

private noncomputable def quantileGap {R : ℕ} (w : Fin (R + 1) → ℝ) (θ : ℝ) : Fin (R + 1) :=
  let S := (Finset.univ : Finset (Fin (R + 1))).filter fun g ↦
    θ * totalWeight w ≤ prefixWeight w g.val
  if h : S.Nonempty then S.min' h else ⟨R, Nat.lt_succ_self R⟩

private theorem quantileGap_ge {R : ℕ} {w : Fin (R + 1) → ℝ} (hw : ∀ g, 0 < w g)
    {θ : ℝ} (hθ : θ ≤ 1) :
    θ * totalWeight w ≤ prefixWeight w (quantileGap w θ).val := by
  have hW : 0 < totalWeight w := totalWeight_pos hw
  have hlast : (⟨R, Nat.lt_succ_self R⟩ : Fin (R + 1)) ∈
      (Finset.univ : Finset (Fin (R + 1))).filter
        (fun g ↦ θ * totalWeight w ≤ prefixWeight w g.val) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, prefixWeight_last]
    nlinarith
  have hne : ((Finset.univ : Finset (Fin (R + 1))).filter
      fun g ↦ θ * totalWeight w ≤ prefixWeight w g.val).Nonempty := ⟨_, hlast⟩
  unfold quantileGap
  simp only [hne, ↓reduceDIte]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2

private theorem quantileGap_le_of_ge {R : ℕ} {w : Fin (R + 1) → ℝ} {θ : ℝ} {g : Fin (R + 1)}
    (hg : θ * totalWeight w ≤ prefixWeight w g.val) :
    (quantileGap w θ).val ≤ g.val := by
  have hmem : g ∈ (Finset.univ : Finset (Fin (R + 1))).filter
      fun x ↦ θ * totalWeight w ≤ prefixWeight w x.val :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg⟩
  have hne : ((Finset.univ : Finset (Fin (R + 1))).filter
      fun x ↦ θ * totalWeight w ≤ prefixWeight w x.val).Nonempty := ⟨g, hmem⟩
  unfold quantileGap
  simp only [hne, ↓reduceDIte]
  exact Finset.min'_le _ g hmem

private theorem prefixWeight_pred_lt_of_quantileGap {R : ℕ} {w : Fin (R + 1) → ℝ} {θ : ℝ}
    (hpos : 0 < (quantileGap w θ).val) :
    prefixWeight w ((quantileGap w θ).val - 1) < θ * totalWeight w := by
  by_contra hge
  push Not at hge
  have hle := quantileGap_le_of_ge (g := ⟨(quantileGap w θ).val - 1, by omega⟩) hge
  dsimp only at hle
  omega

private noncomputable def leftBlockIdx {R : ℕ} (hR : 0 < R) (w : Fin (R + 1) → ℝ) : Fin R :=
  ⟨min (quantileGap w (1 / 8)).val (R - 1), by omega⟩

private noncomputable def rightBlockIdx {R : ℕ} (hR : 0 < R) (w : Fin (R + 1) → ℝ) : Fin R :=
  ⟨(quantileGap w (7 / 8)).val - 1, by have := (quantileGap w (7 / 8)).isLt; omega⟩

private def mwuUpdate {R : ℕ} (ε : ℝ) (j : Fin R) (b : ℤ) (w : Fin (R + 1) → ℝ) :
    Fin (R + 1) → ℝ :=
  if b = 1 then
    fun g ↦ (if j.val < g.val then 1 + ε else 1 - ε) * w g
  else
    fun g ↦ (if g.val ≤ j.val then 1 + ε else 1 - ε) * w g

private theorem mwuUpdate_pos {R : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (j : Fin R) (b : ℤ) {w : Fin (R + 1) → ℝ} (hw : ∀ g, 0 < w g) :
    ∀ g, 0 < mwuUpdate ε j b w g := by
  intro g
  unfold mwuUpdate
  split_ifs <;> dsimp only <;> split_ifs <;> nlinarith [hw g]

private theorem mwuUpdate_comm {R : ℕ} (ε : ℝ) (j₁ j₂ : Fin R) (b₁ b₂ : ℤ)
    (w : Fin (R + 1) → ℝ) :
    mwuUpdate ε j₂ b₂ (mwuUpdate ε j₁ b₁ w) = mwuUpdate ε j₁ b₁ (mwuUpdate ε j₂ b₂ w) := by
  funext g
  unfold mwuUpdate
  split_ifs <;> ring

/-! ### Two-Sided Hellinger Potential and Exact One-Step Contraction -/

private noncomputable def phiL {R : ℕ} (g₀ : Fin (R + 1)) (w : Fin (R + 1) → ℝ) : ℝ :=
  Real.sqrt ((∑ g : Fin (R + 1) with g < g₀, w g) / w g₀)

private noncomputable def phiR {R : ℕ} (g₁ : Fin (R + 1)) (w : Fin (R + 1) → ℝ) : ℝ :=
  Real.sqrt ((∑ g : Fin (R + 1) with g₁ < g, w g) / w g₁)

private theorem sqrt_one_add_le {z : ℝ} (hz : -1 ≤ z) : Real.sqrt (1 + z) ≤ 1 + z / 2 := by
  have h1 : 0 ≤ 1 + z / 2 := by linarith
  rw [Real.sqrt_le_iff]
  exact ⟨h1, by nlinarith [sq_nonneg z]⟩

private theorem phiL_update_eq_of_ge {R : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {g₀ : Fin (R + 1)} {j : Fin R} (hge : g₀.val ≤ j.val) (b : ℤ)
    (w : Fin (R + 1) → ℝ) :
    phiL g₀ (mwuUpdate ε j b w) = phiL g₀ w := by
  unfold phiL mwuUpdate
  congr 1
  by_cases hb : b = 1
  · simp only [hb, ↓reduceIte]
    have hnot₀ : ¬j.val < g₀.val := by omega
    have hnum : (∑ g : Fin (R + 1) with g < g₀, (if j.val < g.val then 1 + ε else 1 - ε) * w g) =
        (1 - ε) * ∑ g : Fin (R + 1) with g < g₀, w g := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      have hlt : g.val < g₀.val := (Finset.mem_filter.mp hg).2
      have hnot : ¬j.val < g.val := by omega
      simp [hnot]
    rw [hnum]
    simp only [hnot₀, ↓reduceIte]
    exact mul_div_mul_left _ _ (by linarith)
  · simp only [hb, ↓reduceIte]
    have hnum : (∑ g : Fin (R + 1) with g < g₀, (if g.val ≤ j.val then 1 + ε else 1 - ε) * w g) =
        (1 + ε) * ∑ g : Fin (R + 1) with g < g₀, w g := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      have hlt : g.val < g₀.val := (Finset.mem_filter.mp hg).2
      have hle : g.val ≤ j.val := by omega
      simp [hle]
    rw [hnum]
    simp only [hge, ↓reduceIte]
    exact mul_div_mul_left _ _ (by linarith)

private theorem phiR_update_eq_of_lt {R : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {g₁ : Fin (R + 1)} {j : Fin R} (hlt : j.val < g₁.val) (b : ℤ)
    (w : Fin (R + 1) → ℝ) :
    phiR g₁ (mwuUpdate ε j b w) = phiR g₁ w := by
  unfold phiR mwuUpdate
  congr 1
  by_cases hb : b = 1
  · simp only [hb, ↓reduceIte]
    have hnum : (∑ g : Fin (R + 1) with g₁ < g, (if j.val < g.val then 1 + ε else 1 - ε) * w g) =
        (1 + ε) * ∑ g : Fin (R + 1) with g₁ < g, w g := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      have hgt : g₁.val < g.val := (Finset.mem_filter.mp hg).2
      have hjg : j.val < g.val := by omega
      simp [hjg]
    rw [hnum]
    simp only [hlt, ↓reduceIte]
    exact mul_div_mul_left _ _ (by linarith)
  · simp only [hb, ↓reduceIte]
    have hnot₁ : ¬g₁.val ≤ j.val := by omega
    have hnum : (∑ g : Fin (R + 1) with g₁ < g, (if g.val ≤ j.val then 1 + ε else 1 - ε) * w g) =
        (1 - ε) * ∑ g : Fin (R + 1) with g₁ < g, w g := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      have hgt : g₁.val < g.val := (Finset.mem_filter.mp hg).2
      have hnot : ¬g.val ≤ j.val := by omega
      simp [hnot]
    rw [hnum]
    simp only [hnot₁, ↓reduceIte]
    exact mul_div_mul_left _ _ (by linarith)

private theorem hellinger_linear_contraction {ε p θ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hp : 1 / 2 + ε ≤ p) (hp1 : p ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    p * Real.sqrt (1 - θ * (2 * ε / (1 + ε))) +
      (1 - p) * Real.sqrt (1 + θ * (2 * ε / (1 - ε))) ≤ 1 - θ * ε ^ 2 := by
  have h1p : 0 < 1 + ε := by linarith
  have h1m : 0 < 1 - ε := by linarith
  have hfrac1 : 2 * ε / (1 + ε) ≤ 1 := by rw [div_le_one h1p]; linarith
  have hz1 : -1 ≤ -(θ * (2 * ε / (1 + ε))) := by
    have : θ * (2 * ε / (1 + ε)) ≤ 1 * 1 :=
      mul_le_mul hθ1 hfrac1 (by positivity) (by norm_num)
    linarith
  have hz2 : -1 ≤ θ * (2 * ε / (1 - ε)) := by
    have : 0 ≤ θ * (2 * ε / (1 - ε)) := by positivity
    linarith
  have hs1 : Real.sqrt (1 - θ * (2 * ε / (1 + ε))) ≤ 1 - θ * ε / (1 + ε) := by
    have h := sqrt_one_add_le hz1
    have heq1 : 1 + -(θ * (2 * ε / (1 + ε))) = 1 - θ * (2 * ε / (1 + ε)) := by ring
    have heq2 : 1 + -(θ * (2 * ε / (1 + ε))) / 2 = 1 - θ * ε / (1 + ε) := by ring
    rwa [heq1, heq2] at h
  have hs2 : Real.sqrt (1 + θ * (2 * ε / (1 - ε))) ≤ 1 + θ * ε / (1 - ε) := by
    have h := sqrt_one_add_le hz2
    have heq2 : 1 + θ * (2 * ε / (1 - ε)) / 2 = 1 + θ * ε / (1 - ε) := by ring
    rwa [heq2] at h
  have hp0 : 0 ≤ p := by linarith
  have h1mp0 : 0 ≤ 1 - p := by linarith
  have hlin : p * Real.sqrt (1 - θ * (2 * ε / (1 + ε))) +
        (1 - p) * Real.sqrt (1 + θ * (2 * ε / (1 - ε))) ≤
      1 + θ * ε * ((1 - p) / (1 - ε) - p / (1 + ε)) := by
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hs1 hp0)
      (mul_le_mul_of_nonneg_left hs2 h1mp0)
    have hrhs : p * (1 - θ * ε / (1 + ε)) + (1 - p) * (1 + θ * ε / (1 - ε)) =
        1 + θ * ε * ((1 - p) / (1 - ε) - p / (1 + ε)) := by ring
    linarith
  have hbias : (1 - p) / (1 - ε) - p / (1 + ε) ≤ -ε / (1 - ε ^ 2) := by
    have h1 : (1 - p) / (1 - ε) ≤ (1 / 2 - ε) / (1 - ε) :=
      div_le_div_of_nonneg_right (by linarith) h1m.le
    have h2 : (1 / 2 + ε) / (1 + ε) ≤ p / (1 + ε) :=
      div_le_div_of_nonneg_right hp h1p.le
    have h3 : (1 / 2 - ε) / (1 - ε) - (1 / 2 + ε) / (1 + ε) = -ε / (1 - ε ^ 2) := by
      have hne : 1 - ε ^ 2 ≠ 0 := by nlinarith
      field_simp
      ring
    linarith
  have hneg : -ε / (1 - ε ^ 2) ≤ -ε := by
    have hden : 0 < 1 - ε ^ 2 := by nlinarith
    rw [div_le_iff₀ hden]
    nlinarith
  have hstep : θ * ε * ((1 - p) / (1 - ε) - p / (1 + ε)) ≤ -θ * ε ^ 2 := by
    have hte : 0 ≤ θ * ε := by positivity
    calc θ * ε * ((1 - p) / (1 - ε) - p / (1 + ε))
        ≤ θ * ε * (-ε) := mul_le_mul_of_nonneg_left (hbias.trans hneg) hte
      _ = -θ * ε ^ 2 := by ring
  linarith

private theorem phiL_update_exp_le {R : ℕ} {ε p c : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hp : 1 / 2 + ε ≤ p) (hp1 : p ≤ 1) {g₀ : Fin (R + 1)} {j : Fin R} (hlt : j.val < g₀.val)
    {w : Fin (R + 1) → ℝ} (hw : ∀ g, 0 < w g)
    (hfrac : c * (∑ g : Fin (R + 1) with g < g₀, w g) ≤ prefixWeight w j.val) :
    p * phiL g₀ (mwuUpdate ε j 1 w) + (1 - p) * phiL g₀ (mwuUpdate ε j (-1) w) ≤
      (1 - c * ε ^ 2) * phiL g₀ w := by
  let B := ∑ g : Fin (R + 1) with g < g₀, w g
  let B₁ := prefixWeight w j.val
  let B₂ := ∑ g : Fin (R + 1) with j.val < g.val ∧ g < g₀, w g
  have hunion : (Finset.univ.filter fun g : Fin (R + 1) ↦ g < g₀) =
      (Finset.univ.filter fun g : Fin (R + 1) ↦ g.val ≤ j.val) ∪
      (Finset.univ.filter fun g : Fin (R + 1) ↦ j.val < g.val ∧ g < g₀) := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    change g.val < g₀.val ↔ g.val ≤ j.val ∨ j.val < g.val ∧ g.val < g₀.val
    omega
  have hdisj : Disjoint (Finset.univ.filter fun g : Fin (R + 1) ↦ g.val ≤ j.val)
      (Finset.univ.filter fun g : Fin (R + 1) ↦ j.val < g.val ∧ g < g₀) := by
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg1 hg2
    omega
  have hBsplit : B = B₁ + B₂ := by
    change (∑ g ∈ Finset.univ.filter fun g : Fin (R + 1) ↦ g < g₀, w g) = _
    rw [hunion, Finset.sum_union hdisj]; rfl
  have hB₁_nn : 0 ≤ B₁ := Finset.sum_nonneg fun g _ ↦ (hw g).le
  have hB₂_nn : 0 ≤ B₂ := Finset.sum_nonneg fun g _ ↦ (hw g).le
  have hB_nn : 0 ≤ B := by linarith
  have hwg₀ : 0 < w g₀ := hw g₀
  by_cases hB0 : B = 0
  · have hphi0 : phiL g₀ w = 0 := by simp [phiL, B, hB0]
    have hempty : (Finset.univ.filter fun g : Fin (R + 1) ↦ g < g₀) = ∅ := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hltg
      have hpos : 0 < B := Finset.sum_pos' (fun x _ ↦ (hw x).le)
        ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hltg⟩, hw g⟩
      linarith
    have hphi_upd : ∀ b, phiL g₀ (mwuUpdate ε j b w) = 0 := fun b ↦ by simp [phiL, hempty]
    rw [hphi_upd 1, hphi_upd (-1), hphi0]; ring_nf; rfl
  · have hBpos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
    let θ := B₁ / B
    have hθ0 : 0 ≤ θ := by positivity
    have hθ1 : θ ≤ 1 := by rw [div_le_one hBpos]; linarith
    have hcθ : c ≤ θ := by rw [le_div_iff₀ hBpos]; exact hfrac
    have h1p : 0 < 1 + ε := by linarith
    have h1m : 0 < 1 - ε := by linarith
    have hB₂_eq : B₂ = B - B₁ := by linarith
    have hupd1 : phiL g₀ (mwuUpdate ε j 1 w) =
        Real.sqrt (1 - θ * (2 * ε / (1 + ε))) * phiL g₀ w := by
      unfold phiL
      rw [← Real.sqrt_mul (by
        have hfr : 2 * ε / (1 + ε) ≤ 1 := by rw [div_le_one h1p]; linarith
        have : θ * (2 * ε / (1 + ε)) ≤ 1 * 1 := mul_le_mul hθ1 hfr (by positivity) (by norm_num)
        linarith)]
      congr 1
      have hnum : (∑ g : Fin (R + 1) with g < g₀, mwuUpdate ε j 1 w g) =
          (1 - ε) * B₁ + (1 + ε) * B₂ := by
        rw [hunion, Finset.sum_union hdisj]
        congr 1
        · dsimp only [B₁, prefixWeight]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g hg ↦ ?_
          have hle : g.val ≤ j.val := (Finset.mem_filter.mp hg).2
          have hnot : ¬j.val < g.val := by omega
          simp [mwuUpdate, hnot]
        · dsimp only [B₂]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g hg ↦ ?_
          have hjg : j.val < g.val := (Finset.mem_filter.mp hg).2.1
          simp [mwuUpdate, hjg]
      have hden : mwuUpdate ε j 1 w g₀ = (1 + ε) * w g₀ := by simp [mwuUpdate, hlt]
      rw [hnum, hden]
      change ((1 - ε) * B₁ + (1 + ε) * B₂) / ((1 + ε) * w g₀) =
        (1 - (B₁ / B) * (2 * ε / (1 + ε))) * (B / w g₀)
      rw [hB₂_eq]; field_simp; ring
    have hupd2 : phiL g₀ (mwuUpdate ε j (-1) w) =
        Real.sqrt (1 + θ * (2 * ε / (1 - ε))) * phiL g₀ w := by
      unfold phiL
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      have hnum : (∑ g : Fin (R + 1) with g < g₀, mwuUpdate ε j (-1) w g) =
          (1 + ε) * B₁ + (1 - ε) * B₂ := by
        rw [hunion, Finset.sum_union hdisj]
        congr 1
        · dsimp only [B₁, prefixWeight]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g hg ↦ ?_
          have hle : g.val ≤ j.val := (Finset.mem_filter.mp hg).2
          simp [mwuUpdate, hle]
        · dsimp only [B₂]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g hg ↦ ?_
          have hjg : j.val < g.val := (Finset.mem_filter.mp hg).2.1
          have hnot : ¬g.val ≤ j.val := by omega
          simp [mwuUpdate, hnot]
      have hden : mwuUpdate ε j (-1) w g₀ = (1 - ε) * w g₀ := by
        have hnot : ¬g₀.val ≤ j.val := by omega
        simp [mwuUpdate, hnot]
      rw [hnum, hden]
      change ((1 + ε) * B₁ + (1 - ε) * B₂) / ((1 - ε) * w g₀) =
        (1 + (B₁ / B) * (2 * ε / (1 - ε))) * (B / w g₀)
      rw [hB₂_eq]; field_simp; ring
    rw [hupd1, hupd2]
    have hcontr := hellinger_linear_contraction hε0 hε1 hp hp1 hθ0 hθ1
    have hstep : 1 - θ * ε ^ 2 ≤ 1 - c * ε ^ 2 := by nlinarith
    have hrew : p * (Real.sqrt (1 - θ * (2 * ε / (1 + ε))) * phiL g₀ w) +
          (1 - p) * (Real.sqrt (1 + θ * (2 * ε / (1 - ε))) * phiL g₀ w) =
        (p * Real.sqrt (1 - θ * (2 * ε / (1 + ε))) +
          (1 - p) * Real.sqrt (1 + θ * (2 * ε / (1 - ε)))) * phiL g₀ w := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right (hcontr.trans hstep) (Real.sqrt_nonneg _)

private theorem phiR_update_exp_le {R : ℕ} {ε pLeft c : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hp : 1 / 2 + ε ≤ pLeft) (hp1 : pLeft ≤ 1) {g₁ : Fin (R + 1)} {j : Fin R} (hge : g₁.val ≤ j.val)
    {w : Fin (R + 1) → ℝ} (hw : ∀ g, 0 < w g)
    (hfrac : c * (∑ g : Fin (R + 1) with g₁ < g, w g) ≤ suffixWeight w j.val) :
    (1 - pLeft) * phiR g₁ (mwuUpdate ε j 1 w) + pLeft * phiR g₁ (mwuUpdate ε j (-1) w) ≤
      (1 - c * ε ^ 2) * phiR g₁ w := by
  let B := ∑ g : Fin (R + 1) with g₁ < g, w g
  let B₁ := suffixWeight w j.val
  let B₂ := ∑ g : Fin (R + 1) with g₁ < g ∧ g.val ≤ j.val, w g
  have hunion : (Finset.univ.filter fun g : Fin (R + 1) ↦ g₁ < g) =
      (Finset.univ.filter fun g : Fin (R + 1) ↦ j.val < g.val) ∪
      (Finset.univ.filter fun g : Fin (R + 1) ↦ g₁ < g ∧ g.val ≤ j.val) := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    change g₁.val < g.val ↔ j.val < g.val ∨ g₁.val < g.val ∧ g.val ≤ j.val
    omega
  have hdisj : Disjoint (Finset.univ.filter fun g : Fin (R + 1) ↦ j.val < g.val)
      (Finset.univ.filter fun g : Fin (R + 1) ↦ g₁ < g ∧ g.val ≤ j.val) := by
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg1 hg2
    omega
  have hBsplit : B = B₁ + B₂ := by
    change (∑ g ∈ Finset.univ.filter fun g : Fin (R + 1) ↦ g₁ < g, w g) = _
    rw [hunion, Finset.sum_union hdisj]; rfl
  have hB₁_nn : 0 ≤ B₁ := Finset.sum_nonneg fun g _ ↦ (hw g).le
  have hB₂_nn : 0 ≤ B₂ := Finset.sum_nonneg fun g _ ↦ (hw g).le
  have hB_nn : 0 ≤ B := by linarith
  have hwg₁ : 0 < w g₁ := hw g₁
  by_cases hB0 : B = 0
  · have hphi0 : phiR g₁ w = 0 := by simp [phiR, B, hB0]
    have hempty : (Finset.univ.filter fun g : Fin (R + 1) ↦ g₁ < g) = ∅ := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hgtg
      have hpos : 0 < B := Finset.sum_pos' (fun x _ ↦ (hw x).le)
        ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgtg⟩, hw g⟩
      linarith
    have hphi_upd : ∀ b, phiR g₁ (mwuUpdate ε j b w) = 0 := fun b ↦ by simp [phiR, hempty]
    rw [hphi_upd 1, hphi_upd (-1), hphi0]; ring_nf; rfl
  · have hBpos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
    let θ := B₁ / B
    have hθ0 : 0 ≤ θ := by positivity
    have hθ1 : θ ≤ 1 := by rw [div_le_one hBpos]; linarith
    have hcθ : c ≤ θ := by rw [le_div_iff₀ hBpos]; exact hfrac
    have h1p : 0 < 1 + ε := by linarith
    have h1m : 0 < 1 - ε := by linarith
    have hB₂_eq : B₂ = B - B₁ := by linarith
    have hupd_neg : phiR g₁ (mwuUpdate ε j (-1) w) =
        Real.sqrt (1 - θ * (2 * ε / (1 + ε))) * phiR g₁ w := by
      unfold phiR
      rw [← Real.sqrt_mul (by
        have hfr : 2 * ε / (1 + ε) ≤ 1 := by rw [div_le_one h1p]; linarith
        have : θ * (2 * ε / (1 + ε)) ≤ 1 * 1 := mul_le_mul hθ1 hfr (by positivity) (by norm_num)
        linarith)]
      congr 1
      have hnum : (∑ g : Fin (R + 1) with g₁ < g, mwuUpdate ε j (-1) w g) =
          (1 - ε) * B₁ + (1 + ε) * B₂ := by
        rw [hunion, Finset.sum_union hdisj]
        congr 1
        · dsimp only [B₁, suffixWeight]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g hg ↦ ?_
          have hgt : j.val < g.val := (Finset.mem_filter.mp hg).2
          have hnot : ¬g.val ≤ j.val := by omega
          simp [mwuUpdate, hnot]
        · dsimp only [B₂]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g hg ↦ ?_
          have hle : g.val ≤ j.val := (Finset.mem_filter.mp hg).2.2
          simp [mwuUpdate, hle]
      have hden : mwuUpdate ε j (-1) w g₁ = (1 + ε) * w g₁ := by simp [mwuUpdate, hge]
      rw [hnum, hden]
      change ((1 - ε) * B₁ + (1 + ε) * B₂) / ((1 + ε) * w g₁) =
        (1 - (B₁ / B) * (2 * ε / (1 + ε))) * (B / w g₁)
      rw [hB₂_eq]; field_simp; ring
    have hupd_pos : phiR g₁ (mwuUpdate ε j 1 w) =
        Real.sqrt (1 + θ * (2 * ε / (1 - ε))) * phiR g₁ w := by
      unfold phiR
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      have hnum : (∑ g : Fin (R + 1) with g₁ < g, mwuUpdate ε j 1 w g) =
          (1 + ε) * B₁ + (1 - ε) * B₂ := by
        rw [hunion, Finset.sum_union hdisj]
        congr 1
        · dsimp only [B₁, suffixWeight]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g hg ↦ ?_
          have hgt : j.val < g.val := (Finset.mem_filter.mp hg).2
          simp [mwuUpdate, hgt]
        · dsimp only [B₂]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g hg ↦ ?_
          have hle : g.val ≤ j.val := (Finset.mem_filter.mp hg).2.2
          have hnot : ¬j.val < g.val := by omega
          simp [mwuUpdate, hnot]
      have hden : mwuUpdate ε j 1 w g₁ = (1 - ε) * w g₁ := by
        have hnot : ¬j.val < g₁.val := by omega
        simp [mwuUpdate, hnot]
      rw [hnum, hden]
      change ((1 + ε) * B₁ + (1 - ε) * B₂) / ((1 - ε) * w g₁) =
        (1 + (B₁ / B) * (2 * ε / (1 - ε))) * (B / w g₁)
      rw [hB₂_eq]; field_simp; ring
    rw [hupd_pos, hupd_neg]
    have hcontr := hellinger_linear_contraction hε0 hε1 hp hp1 hθ0 hθ1
    have hstep : 1 - θ * ε ^ 2 ≤ 1 - c * ε ^ 2 := by nlinarith
    have hrew : (1 - pLeft) * (Real.sqrt (1 + θ * (2 * ε / (1 - ε))) * phiR g₁ w) +
          pLeft * (Real.sqrt (1 - θ * (2 * ε / (1 + ε))) * phiR g₁ w) =
        (pLeft * Real.sqrt (1 - θ * (2 * ε / (1 + ε))) +
          (1 - pLeft) * Real.sqrt (1 + θ * (2 * ε / (1 - ε)))) * phiR g₁ w := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right (hcontr.trans hstep) (Real.sqrt_nonneg _)

/-! ### Zero-Resampling MWU Algorithm (`mwuSearchProg`) -/

private structure MwuState (R : ℕ) where
  w : Fin (R + 1) → ℝ
  meds : List ℕ

private noncomputable def mwuLoop {n R T : ℕ} (hR : 0 < R) (ε : ℝ) (x : Fin n)
    (C : Fin R → Fin (2 * T) → Fin n) : (t : ℕ) → t ≤ T → QueryProg n (MwuState R)
  | 0, _ => .ret ⟨fun _ ↦ 1, []⟩
  | t + 1, ht =>
    (mwuLoop hR ε x C t (Nat.le_of_succ_le ht)).bind fun st ↦
      let med := (quantileGap st.w (1 / 2)).val
      let j₁ := leftBlockIdx hR st.w
      let j₃ := rightBlockIdx hR st.w
      .query (C j₁ ⟨t, by omega⟩) x fun b₁ ↦
        .query (C j₃ ⟨T + t, by omega⟩) x fun b₂ ↦
          .ret ⟨mwuUpdate ε j₃ b₂ (mwuUpdate ε j₁ b₁ st.w), med :: st.meds⟩

/-- **Zero-resampling MWU noisy binary search (`QueryProg`)**: locates `x` among `R` separated
blocks `C : Fin R → Fin (2 * T) → Fin n` in at most `2 * T` queries, returning a gap index
`g ∈ {0, ..., R}`. -/
noncomputable def mwuSearchProg {n R T : ℕ} (ε : ℝ) (x : Fin n)
    (C : Fin R → Fin (2 * T) → Fin n) : QueryProg n ℕ :=
  if hR : 0 < R then
    (mwuLoop hR ε x C T le_rfl).map fun st ↦ listMedian st.meds
  else .ret 0

/-- When `R = 0`, `mwuSearchProg` makes zero queries and returns `0`. -/
theorem mwuSearchProg_run_of_not_pos {n R T : ℕ} (hR : ¬0 < R) (ε : ℝ) (x : Fin n)
    (C : Fin R → Fin (2 * T) → Fin n) (q : QueryMatrix n) :
    (mwuSearchProg ε x C).run q = 0 := by
  unfold mwuSearchProg
  simp [hR]

/-- `mwuSearchProg` makes at most `2 * T` pairwise queries on every execution path. -/
theorem mwuSearchProg_maxQueries_le {n R T : ℕ} (ε : ℝ) (x : Fin n)
    (C : Fin R → Fin (2 * T) → Fin n) :
    (mwuSearchProg ε x C).maxQueries ≤ 2 * T := by
  unfold mwuSearchProg
  split_ifs with hR
  · rw [QueryProg.maxQueries_map]
    suffices ∀ (t : ℕ) (ht : t ≤ T), (mwuLoop hR ε x C t ht).maxQueries ≤ 2 * t from this T le_rfl
    intro t
    induction t with
    | zero => intro _; simp [mwuLoop]
    | succ t ih =>
      intro ht
      unfold mwuLoop
      have hprev := ih (Nat.le_of_succ_le ht)
      refine (QueryProg.maxQueries_bind_le _ _ (B := 2) fun st ↦ ?_).trans (by omega)
      simp only [QueryProg.maxQueries_query, QueryProg.maxQueries_ret, max_self]
      omega
  · simp

/-- Every query issued by `mwuSearchProg` involves `x` and an element of `C`. -/
theorem mwuSearchProg_queriesIn {n R T : ℕ} (ε : ℝ) (x : Fin n)
    (C : Fin R → Fin (2 * T) → Fin n) {S : Finset (UpperPair n)}
    (hC : ∀ (j : Fin R) (s : Fin (2 * T)), ∃ h : C j s ≠ x, QueryProg.pairOf (C j s) x h ∈ S) :
    QueryProg.QueriesIn S (mwuSearchProg ε x C) := by
  unfold mwuSearchProg
  split_ifs with hR
  · apply QueryProg.QueriesIn.map
    suffices ∀ (t : ℕ) (ht : t ≤ T), QueryProg.QueriesIn S (mwuLoop hR ε x C t ht) from
      this T le_rfl
    intro t
    induction t with
    | zero => intro _; exact QueryProg.queriesIn_ret _ _
    | succ t ih =>
      intro ht
      unfold mwuLoop
      exact (ih (Nat.le_of_succ_le ht)).bind fun st ↦
        QueryProg.queriesIn_query (hC _ ⟨t, by omega⟩) fun _ ↦
          QueryProg.queriesIn_query (hC _ ⟨T + t, by omega⟩) fun _ ↦
            QueryProg.queriesIn_ret _ _
  · exact QueryProg.queriesIn_ret _ _

/-! ### Stopped-Potential Supermartingale Analysis of `mwuLoop` -/

private def mwuPrefixPairs {n R T : ℕ} (x : Fin n) (C : Fin R → Fin (2 * T) → Fin n)
    (hCne : ∀ j s, C j s ≠ x) (t : ℕ) : Finset (UpperPair n) :=
  ((Finset.univ : Finset (Fin R × Fin (2 * T))).filter
      fun p ↦ p.2.val < t ∨ (T ≤ p.2.val ∧ p.2.val < T + t)).image
    fun p ↦ QueryProg.pairOf (C p.1 p.2) x (hCne p.1 p.2)

private noncomputable def mwuReplay {R : ℕ} (hR : 0 < R) (ε : ℝ) (g₀ g₁ : Fin (R + 1)) :
    (t : ℕ) → (Fin t → Bool × Bool) → MwuState R × ℕ × ℕ
  | 0, _ => (⟨fun _ ↦ 1, []⟩, 0, 0)
  | t + 1, hist =>
    let (st, nL, nR) := mwuReplay hR ε g₀ g₁ t (fun s ↦ hist s.castSucc)
    let b1Bool := (hist (Fin.last t)).1
    let b2Bool := (hist (Fin.last t)).2
    let b₁ : ℤ := if b1Bool then 1 else -1
    let b₂ : ℤ := if b2Bool then 1 else -1
    let med := (quantileGap st.w (1 / 2)).val
    let j₁ := leftBlockIdx hR st.w
    let j₃ := rightBlockIdx hR st.w
    let w₂ := mwuUpdate ε j₃ b₂ (mwuUpdate ε j₁ b₁ st.w)
    let incL : ℕ := if totalWeight st.w / 4 < ∑ g : Fin (R + 1) with g < g₀, st.w g then 1 else 0
    let incR : ℕ := if totalWeight st.w / 4 < ∑ g : Fin (R + 1) with g₁ < g, st.w g then 1 else 0
    (⟨w₂, med :: st.meds⟩, nL + incL, nR + incR)

private theorem mwuReplay_pos {R : ℕ} (hR : 0 < R) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (g₀ g₁ : Fin (R + 1)) :
    ∀ (t : ℕ) (hist : Fin t → Bool × Bool) (g : Fin (R + 1)),
      0 < (mwuReplay hR ε g₀ g₁ t hist).1.w g := by
  intro t
  induction t with
  | zero => intro _ _; simp [mwuReplay]
  | succ t ih =>
    intro hist g
    unfold mwuReplay
    dsimp only
    exact mwuUpdate_pos hε0 hε1 _ _ (mwuUpdate_pos hε0 hε1 _ _ (ih (fun s ↦ hist s.castSucc))) g

private noncomputable def mwuHistProg {n R T : ℕ} (hR : 0 < R) (ε : ℝ) (x : Fin n)
    (C : Fin R → Fin (2 * T) → Fin n) : (t : ℕ) → t ≤ T → QueryProg n (Fin t → Bool × Bool)
  | 0, _ => .ret Fin.elim0
  | t + 1, ht =>
    (mwuHistProg hR ε x C t (Nat.le_of_succ_le ht)).bind fun hist ↦
      let st := (mwuReplay hR ε ⟨0, Nat.succ_pos R⟩ ⟨0, Nat.succ_pos R⟩ t hist).1
      let j₁ := leftBlockIdx hR st.w
      let j₃ := rightBlockIdx hR st.w
      .query (C j₁ ⟨t, by omega⟩) x fun b₁ ↦
        .query (C j₃ ⟨T + t, by omega⟩) x fun b₂ ↦
          .ret (Fin.snoc (α := fun _ ↦ Bool × Bool) hist (decide (b₁ = 1), decide (b₂ = 1)))

private theorem mwuReplay_state_indep_g {R : ℕ} (hR : 0 < R) (ε : ℝ)
    (g₀ g₁ g₀' g₁' : Fin (R + 1)) :
    ∀ (t : ℕ) (hist : Fin t → Bool × Bool),
      (mwuReplay hR ε g₀ g₁ t hist).1 = (mwuReplay hR ε g₀' g₁' t hist).1 := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro hist
    unfold mwuReplay
    dsimp only
    rw [ih (fun s ↦ hist s.castSucc)]

private theorem mwuReplay_run_eq_mwuLoop {n R T : ℕ} (hR : 0 < R) (ε : ℝ) (x : Fin n)
    (C : Fin R → Fin (2 * T) → Fin n) (hCne : ∀ j s, C j s ≠ x)
    (g₀ g₁ : Fin (R + 1)) (q : QueryMatrix n) :
    ∀ (t : ℕ) (ht : t ≤ T),
      (mwuReplay hR ε g₀ g₁ t ((mwuHistProg hR ε x C t ht).run q)).1 =
        (mwuLoop hR ε x C t ht).run q := by
  intro t
  induction t with
  | zero => intro _; simp [mwuReplay, mwuLoop]
  | succ t ih =>
    intro ht
    have hprev := ih (Nat.le_of_succ_le ht)
    unfold mwuLoop mwuHistProg
    simp only [QueryProg.run_bind, QueryProg.run_query, QueryProg.run_ret]
    unfold mwuReplay
    dsimp only
    set h0 : Fin t → Bool × Bool := (mwuHistProg hR ε x C t (Nat.le_of_succ_le ht)).run q
    set st₀ : MwuState R := (mwuReplay hR ε ⟨0, Nat.succ_pos R⟩ ⟨0, Nat.succ_pos R⟩ t h0).1
    have hst_eq : st₀ = (mwuLoop hR ε x C t (Nat.le_of_succ_le ht)).run q := by
      dsimp only [st₀]
      rw [mwuReplay_state_indep_g hR ε _ _ g₀ g₁, hprev]
    have hsnoc_init : (fun s : Fin t ↦ Fin.snoc (α := fun _ ↦ Bool × Bool) h0
        (decide (q.val (C (leftBlockIdx hR st₀.w) ⟨t, by omega⟩) x = 1),
         decide (q.val (C (rightBlockIdx hR st₀.w) ⟨T + t, by omega⟩) x = 1)) s.castSucc) =
        h0 := by
      funext s; simp [Fin.snoc_castSucc]
    have hsnoc_last : Fin.snoc (α := fun _ ↦ Bool × Bool) h0
        (decide (q.val (C (leftBlockIdx hR st₀.w) ⟨t, by omega⟩) x = 1),
         decide (q.val (C (rightBlockIdx hR st₀.w) ⟨T + t, by omega⟩) x = 1)) (Fin.last t) =
        (decide (q.val (C (leftBlockIdx hR st₀.w) ⟨t, by omega⟩) x = 1),
         decide (q.val (C (rightBlockIdx hR st₀.w) ⟨T + t, by omega⟩) x = 1)) := by
      simp [Fin.snoc_last]
    rw [hsnoc_init, hsnoc_last, hprev]
    have hpm : ∀ (j : Fin R) (s : Fin (2 * T)),
        (if decide (q.val (C j s) x = 1) = true then (1 : ℤ) else -1) = q.val (C j s) x := by
      intro j s
      rcases q.pm_one (C j s) x (hCne j s) with h1 | h1 <;> simp [h1]
    simp only [hst_eq, hpm]

private theorem mwuHistProg_queriesIn {n R T : ℕ} (hR : 0 < R) (ε : ℝ) (x : Fin n)
    (C : Fin R → Fin (2 * T) → Fin n) (hCne : ∀ j s, C j s ≠ x) :
    ∀ (t : ℕ) (ht : t ≤ T),
      QueryProg.QueriesIn (mwuPrefixPairs x C hCne t) (mwuHistProg hR ε x C t ht) := by
  intro t
  induction t with
  | zero => intro _; exact QueryProg.queriesIn_ret _ _
  | succ t ih =>
    intro ht
    unfold mwuHistProg
    have hsub : mwuPrefixPairs x C hCne t ⊆ mwuPrefixPairs x C hCne (t + 1) := by
      intro r hr
      simp only [mwuPrefixPairs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at hr ⊢
      obtain ⟨p, hp, rfl⟩ := hr
      exact ⟨p, by omega, rfl⟩
    refine ((ih (Nat.le_of_succ_le ht)).mono hsub).bind fun hist ↦ ?_
    refine QueryProg.queriesIn_query ⟨hCne _ _, ?_⟩ fun _ ↦
      QueryProg.queriesIn_query ⟨hCne _ _, ?_⟩ fun _ ↦ QueryProg.queriesIn_ret _ _
    · simp only [mwuPrefixPairs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(_, ⟨t, by omega⟩), Or.inl (Nat.lt_succ_self t), rfl⟩
    · simp only [mwuPrefixPairs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(_, ⟨T + t, by omega⟩),
        Or.inr ⟨Nat.le_add_right T t, Nat.add_lt_add_left (Nat.lt_succ_self t) T⟩, rfl⟩

private noncomputable def stoppedPotL {R : ℕ} (ε : ℝ) (g₀ : Fin (R + 1)) (K : ℕ)
    (w : Fin (R + 1) → ℝ) (nL : ℕ) : ℝ :=
  let lam := (1 - ε ^ 2 / 8)⁻¹
  if K ≤ nL then lam ^ (K - 1) / 2 else lam ^ nL * phiL g₀ w

private noncomputable def stoppedPotR {R : ℕ} (ε : ℝ) (g₁ : Fin (R + 1)) (K : ℕ)
    (w : Fin (R + 1) → ℝ) (nR : ℕ) : ℝ :=
  let lam := (1 - ε ^ 2 / 8)⁻¹
  if K ≤ nR then lam ^ (K - 1) / 2 else lam ^ nR * phiR g₁ w

private theorem stoppedPotL_nonneg {R : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (g₀ : Fin (R + 1)) (K : ℕ) (w : Fin (R + 1) → ℝ) (nL : ℕ) :
    0 ≤ stoppedPotL ε g₀ K w nL := by
  unfold stoppedPotL
  have h1 : 0 < 1 - ε ^ 2 / 8 := by nlinarith
  have hlam : 0 ≤ (1 - ε ^ 2 / 8)⁻¹ := by positivity
  split_ifs
  · positivity
  · exact mul_nonneg (pow_nonneg hlam _) (Real.sqrt_nonneg _)

private theorem stoppedPotR_nonneg {R : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (g₁ : Fin (R + 1)) (K : ℕ) (w : Fin (R + 1) → ℝ) (nR : ℕ) :
    0 ≤ stoppedPotR ε g₁ K w nR := by
  unfold stoppedPotR
  have h1 : 0 < 1 - ε ^ 2 / 8 := by nlinarith
  have hlam : 0 ≤ (1 - ε ^ 2 / 8)⁻¹ := by positivity
  split_ifs
  · positivity
  · exact mul_nonneg (pow_nonneg hlam _) (Real.sqrt_nonneg _)

private theorem stoppedPotL_one_step {R : ℕ} (hR : 0 < R) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {g₀ : Fin (R + 1)} {K : ℕ} (hK : 1 ≤ K) {w : Fin (R + 1) → ℝ} (hw : ∀ g, 0 < w g) (nL : ℕ)
    {p1 p2 : ℝ} (hp1_0 : 0 ≤ p1) (hp1_1 : p1 ≤ 1) (hp2_1 : p2 ≤ 1)
    (hp1_bias : (leftBlockIdx hR w).val < g₀.val → 1 / 2 + ε ≤ p1)
    (hp2_bias : (rightBlockIdx hR w).val < g₀.val → 1 / 2 + ε ≤ p2) :
    let j₁ := leftBlockIdx hR w
    let j₃ := rightBlockIdx hR w
    let incL : ℕ := if totalWeight w / 4 < ∑ g : Fin (R + 1) with g < g₀, w g then 1 else 0
    let w1T := mwuUpdate ε j₁ 1 w
    let w1F := mwuUpdate ε j₁ (-1) w
    p1 * (p2 * stoppedPotL ε g₀ K (mwuUpdate ε j₃ 1 w1T) (nL + incL) +
          (1 - p2) * stoppedPotL ε g₀ K (mwuUpdate ε j₃ (-1) w1T) (nL + incL)) +
    (1 - p1) * (p2 * stoppedPotL ε g₀ K (mwuUpdate ε j₃ 1 w1F) (nL + incL) +
          (1 - p2) * stoppedPotL ε g₀ K (mwuUpdate ε j₃ (-1) w1F) (nL + incL)) ≤
      stoppedPotL ε g₀ K w nL := by
  intro j₁ j₃ incL w1T w1F
  have h1m : 0 < 1 - ε ^ 2 / 8 := by nlinarith
  let lam := (1 - ε ^ 2 / 8)⁻¹
  have hlam_pos : 0 < lam := by positivity
  by_cases hstop : K ≤ nL
  · have hstop' : K ≤ nL + incL := by omega
    simp only [stoppedPotL, hstop, hstop', ↓reduceIte]
    ring_nf; rfl
  by_cases hhit : K ≤ nL + incL
  · have hinc_le : incL ≤ 1 := by dsimp only [incL]; split_ifs <;> omega
    have hinc1 : incL = 1 := by omega
    have hnL_eq : nL = K - 1 := by omega
    have hheavy : totalWeight w / 4 < ∑ g : Fin (R + 1) with g < g₀, w g := by
      by_contra hle; simp [incL, hle] at hinc1
    have hwg₀_le : w g₀ ≤ totalWeight w :=
      Finset.single_le_sum (fun g _ ↦ (hw g).le) (Finset.mem_univ g₀)
    have hphi_ge : (1 / 2 : ℝ) ≤ phiL g₀ w := by
      unfold phiL
      have hdiv : (1 / 4 : ℝ) ≤ (∑ g : Fin (R + 1) with g < g₀, w g) / w g₀ := by
        rw [div_le_div_iff₀ (by norm_num) (hw g₀)]
        linarith
      calc (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
            rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ ≤ Real.sqrt ((∑ g : Fin (R + 1) with g < g₀, w g) / w g₀) := Real.sqrt_le_sqrt hdiv
    simp only [stoppedPotL, hhit, hstop, ↓reduceIte]
    rw [hnL_eq]
    have hrew : p1 * (p2 * (lam ^ (K - 1) / 2) + (1 - p2) * (lam ^ (K - 1) / 2)) +
        (1 - p1) * (p2 * (lam ^ (K - 1) / 2) + (1 - p2) * (lam ^ (K - 1) / 2)) =
        lam ^ (K - 1) * (1 / 2) := by ring
    change p1 * (p2 * (lam ^ (K - 1) / 2) + (1 - p2) * (lam ^ (K - 1) / 2)) +
        (1 - p1) * (p2 * (lam ^ (K - 1) / 2) + (1 - p2) * (lam ^ (K - 1) / 2)) ≤
        lam ^ (K - 1) * phiL g₀ w
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hphi_ge (pow_nonneg hlam_pos.le _)
  · simp only [stoppedPotL, hhit, hstop, ↓reduceIte]
    have hstep2 : ∀ (w₁ : Fin (R + 1) → ℝ), (∀ g, 0 < w₁ g) →
        p2 * phiL g₀ (mwuUpdate ε j₃ 1 w₁) +
          (1 - p2) * phiL g₀ (mwuUpdate ε j₃ (-1) w₁) ≤ phiL g₀ w₁ := by
      intro w₁ hw₁
      by_cases hlt : j₃.val < g₀.val
      · have h1 := phiL_update_exp_le hε0 hε1 (hp2_bias hlt) hp2_1 hlt hw₁
          (c := 0) (by rw [zero_mul]; exact Finset.sum_nonneg fun g _ ↦ (hw₁ g).le)
        simpa using h1
      · have hge : g₀.val ≤ j₃.val := by omega
        rw [phiL_update_eq_of_ge hε0 hε1 hge 1 w₁, phiL_update_eq_of_ge hε0 hε1 hge (-1) w₁]
        linarith
    have h2T := hstep2 w1T (mwuUpdate_pos hε0 hε1 _ _ hw)
    have h2F := hstep2 w1F (mwuUpdate_pos hε0 hε1 _ _ hw)
    have hcomb2 :
        p1 * (p2 * (lam ^ (nL + incL) * phiL g₀ (mwuUpdate ε j₃ 1 w1T)) +
              (1 - p2) * (lam ^ (nL + incL) * phiL g₀ (mwuUpdate ε j₃ (-1) w1T))) +
        (1 - p1) * (p2 * (lam ^ (nL + incL) * phiL g₀ (mwuUpdate ε j₃ 1 w1F)) +
              (1 - p2) * (lam ^ (nL + incL) * phiL g₀ (mwuUpdate ε j₃ (-1) w1F))) ≤
        lam ^ (nL + incL) * (p1 * phiL g₀ w1T + (1 - p1) * phiL g₀ w1F) := by
      have hlam_nn : 0 ≤ lam ^ (nL + incL) := pow_nonneg hlam_pos.le _
      have hrew :
          p1 * (p2 * (lam ^ (nL + incL) * phiL g₀ (mwuUpdate ε j₃ 1 w1T)) +
                (1 - p2) * (lam ^ (nL + incL) * phiL g₀ (mwuUpdate ε j₃ (-1) w1T))) +
          (1 - p1) * (p2 * (lam ^ (nL + incL) * phiL g₀ (mwuUpdate ε j₃ 1 w1F)) +
                (1 - p2) * (lam ^ (nL + incL) * phiL g₀ (mwuUpdate ε j₃ (-1) w1F))) =
          lam ^ (nL + incL) *
            (p1 * (p2 * phiL g₀ (mwuUpdate ε j₃ 1 w1T) +
                (1 - p2) * phiL g₀ (mwuUpdate ε j₃ (-1) w1T)) +
             (1 - p1) * (p2 * phiL g₀ (mwuUpdate ε j₃ 1 w1F) +
                (1 - p2) * phiL g₀ (mwuUpdate ε j₃ (-1) w1F))) := by ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_left ?_ hlam_nn
      exact add_le_add (mul_le_mul_of_nonneg_left h2T hp1_0)
        (mul_le_mul_of_nonneg_left h2F (show 0 ≤ 1 - p1 by linarith))
    refine hcomb2.trans ?_
    by_cases hheavy : totalWeight w / 4 < ∑ g : Fin (R + 1) with g < g₀, w g
    · have hinc1 : incL = 1 := by simp [incL, hheavy]
      have hg₀_pos : 0 < g₀.val := by
        by_contra h0
        have hempty : (Finset.univ.filter fun g : Fin (R + 1) ↦ g < g₀) = ∅ := by
          ext g
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          change ¬g.val < g₀.val; omega
        simp only [hempty, Finset.sum_empty] at hheavy
        linarith [totalWeight_pos hw]
      have hq1_le : (quantileGap w (1 / 8)).val ≤ g₀.val - 1 := by
        refine quantileGap_le_of_ge (g := ⟨g₀.val - 1, by omega⟩) ?_
        have heq : prefixWeight w (g₀.val - 1) = ∑ g : Fin (R + 1) with g < g₀, w g := by
          unfold prefixWeight
          congr 1; ext g
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          change g.val ≤ g₀.val - 1 ↔ g.val < g₀.val
          omega
        rw [heq]
        linarith [totalWeight_pos hw]
      have hj₁_eq : j₁.val = (quantileGap w (1 / 8)).val := by
        have hg₀_leR : g₀.val ≤ R := by have := g₀.isLt; omega
        dsimp only [j₁, leftBlockIdx]; omega
      have hj₁_lt : j₁.val < g₀.val := by omega
      have hB_le_W : (∑ g : Fin (R + 1) with g < g₀, w g) ≤ totalWeight w :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun g _ _ ↦ (hw g).le)
      have hfrac : (1 / 8 : ℝ) * (∑ g : Fin (R + 1) with g < g₀, w g) ≤ prefixWeight w j₁.val := by
        rw [hj₁_eq]
        have hq := quantileGap_ge hw (θ := 1 / 8) (by norm_num)
        linarith
      have hdrop := phiL_update_exp_le hε0 hε1 (hp1_bias hj₁_lt) hp1_1 hj₁_lt hw hfrac
      rw [hinc1, pow_succ]
      calc lam ^ nL * lam * (p1 * phiL g₀ w1T + (1 - p1) * phiL g₀ w1F)
          ≤ lam ^ nL * lam * ((1 - 1 / 8 * ε ^ 2) * phiL g₀ w) :=
            mul_le_mul_of_nonneg_left hdrop (by positivity)
        _ = lam ^ nL * phiL g₀ w := by
            have hinv : lam * (1 - 1 / 8 * ε ^ 2) = 1 := by
              dsimp only [lam]
              rw [show (1 : ℝ) - 1 / 8 * ε ^ 2 = 1 - ε ^ 2 / 8 by ring, inv_mul_cancel₀ h1m.ne']
            calc lam ^ nL * lam * ((1 - 1 / 8 * ε ^ 2) * phiL g₀ w)
                = lam ^ nL * (lam * (1 - 1 / 8 * ε ^ 2)) * phiL g₀ w := by ring
              _ = lam ^ nL * phiL g₀ w := by rw [hinv, mul_one]
    · have hinc0 : incL = 0 := by simp [incL, hheavy]
      rw [hinc0, add_zero]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hlam_pos.le _)
      by_cases hj₁_lt : j₁.val < g₀.val
      · have h1 := phiL_update_exp_le hε0 hε1 (hp1_bias hj₁_lt) hp1_1 hj₁_lt hw
          (c := 0) (by rw [zero_mul]; exact Finset.sum_nonneg fun g _ ↦ (hw g).le)
        simpa using h1
      · have hge : g₀.val ≤ j₁.val := by omega
        rw [phiL_update_eq_of_ge hε0 hε1 hge 1 w, phiL_update_eq_of_ge hε0 hε1 hge (-1) w]
        linarith

private theorem stoppedPotR_one_step {R : ℕ} (hR : 0 < R) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {g₁ : Fin (R + 1)} {K : ℕ} (hK : 1 ≤ K) {w : Fin (R + 1) → ℝ} (hw : ∀ g, 0 < w g) (nR : ℕ)
    {p1 p2 : ℝ} (hp1_0 : 0 ≤ p1) (hp2_0 : 0 ≤ p2) (hp2_1 : p2 ≤ 1)
    (hp1_bias : g₁.val ≤ (leftBlockIdx hR w).val → 1 / 2 + ε ≤ 1 - p1)
    (hp2_bias : g₁.val ≤ (rightBlockIdx hR w).val → 1 / 2 + ε ≤ 1 - p2) :
    let j₁ := leftBlockIdx hR w
    let j₃ := rightBlockIdx hR w
    let incR : ℕ := if totalWeight w / 4 < ∑ g : Fin (R + 1) with g₁ < g, w g then 1 else 0
    let w1T := mwuUpdate ε j₁ 1 w
    let w1F := mwuUpdate ε j₁ (-1) w
    p1 * (p2 * stoppedPotR ε g₁ K (mwuUpdate ε j₃ 1 w1T) (nR + incR) +
          (1 - p2) * stoppedPotR ε g₁ K (mwuUpdate ε j₃ (-1) w1T) (nR + incR)) +
    (1 - p1) * (p2 * stoppedPotR ε g₁ K (mwuUpdate ε j₃ 1 w1F) (nR + incR) +
          (1 - p2) * stoppedPotR ε g₁ K (mwuUpdate ε j₃ (-1) w1F) (nR + incR)) ≤
      stoppedPotR ε g₁ K w nR := by
  intro j₁ j₃ incR w1T w1F
  have h1m : 0 < 1 - ε ^ 2 / 8 := by nlinarith
  let lam := (1 - ε ^ 2 / 8)⁻¹
  have hlam_pos : 0 < lam := by positivity
  by_cases hstop : K ≤ nR
  · have hstop' : K ≤ nR + incR := by omega
    simp only [stoppedPotR, hstop, hstop', ↓reduceIte]
    ring_nf; rfl
  by_cases hhit : K ≤ nR + incR
  · have hinc_le : incR ≤ 1 := by dsimp only [incR]; split_ifs <;> omega
    have hinc1 : incR = 1 := by omega
    have hnR_eq : nR = K - 1 := by omega
    have hheavy : totalWeight w / 4 < ∑ g : Fin (R + 1) with g₁ < g, w g := by
      by_contra hle; simp [incR, hle] at hinc1
    have hwg₁_le : w g₁ ≤ totalWeight w :=
      Finset.single_le_sum (fun g _ ↦ (hw g).le) (Finset.mem_univ g₁)
    have hphi_ge : (1 / 2 : ℝ) ≤ phiR g₁ w := by
      unfold phiR
      have hdiv : (1 / 4 : ℝ) ≤ (∑ g : Fin (R + 1) with g₁ < g, w g) / w g₁ := by
        rw [div_le_div_iff₀ (by norm_num) (hw g₁)]
        linarith
      calc (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
            rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ ≤ Real.sqrt ((∑ g : Fin (R + 1) with g₁ < g, w g) / w g₁) := Real.sqrt_le_sqrt hdiv
    simp only [stoppedPotR, hhit, hstop, ↓reduceIte]
    rw [hnR_eq]
    have hrew : p1 * (p2 * (lam ^ (K - 1) / 2) + (1 - p2) * (lam ^ (K - 1) / 2)) +
        (1 - p1) * (p2 * (lam ^ (K - 1) / 2) + (1 - p2) * (lam ^ (K - 1) / 2)) =
        lam ^ (K - 1) * (1 / 2) := by ring
    change p1 * (p2 * (lam ^ (K - 1) / 2) + (1 - p2) * (lam ^ (K - 1) / 2)) +
        (1 - p1) * (p2 * (lam ^ (K - 1) / 2) + (1 - p2) * (lam ^ (K - 1) / 2)) ≤
        lam ^ (K - 1) * phiR g₁ w
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hphi_ge (pow_nonneg hlam_pos.le _)
  · simp only [stoppedPotR, hhit, hstop, ↓reduceIte]
    let w3T := mwuUpdate ε j₃ 1 w
    let w3F := mwuUpdate ε j₃ (-1) w
    rw [mwuUpdate_comm ε j₁ j₃ 1 1 w, mwuUpdate_comm ε j₁ j₃ 1 (-1) w,
      mwuUpdate_comm ε j₁ j₃ (-1) 1 w, mwuUpdate_comm ε j₁ j₃ (-1) (-1) w]
    have hstep1 : ∀ (w₃ : Fin (R + 1) → ℝ), (∀ g, 0 < w₃ g) →
        p1 * phiR g₁ (mwuUpdate ε j₁ 1 w₃) +
          (1 - p1) * phiR g₁ (mwuUpdate ε j₁ (-1) w₃) ≤ phiR g₁ w₃ := by
      intro w₃ hw₃
      by_cases hge : g₁.val ≤ j₁.val
      · have h1 := phiR_update_exp_le hε0 hε1 (hp1_bias hge) (by linarith) hge hw₃
          (c := 0) (by rw [zero_mul]; exact Finset.sum_nonneg fun g _ ↦ (hw₃ g).le)
        rw [show 1 - (1 - p1) = p1 by ring] at h1
        simpa using h1
      · have hlt : j₁.val < g₁.val := by omega
        rw [phiR_update_eq_of_lt hε0 hε1 hlt 1 w₃, phiR_update_eq_of_lt hε0 hε1 hlt (-1) w₃]
        linarith
    have h1T := hstep1 w3T (mwuUpdate_pos hε0 hε1 _ _ hw)
    have h1F := hstep1 w3F (mwuUpdate_pos hε0 hε1 _ _ hw)
    have hcomb1 :
        p1 * (p2 * (lam ^ (nR + incR) * phiR g₁ (mwuUpdate ε j₁ 1 w3T)) +
              (1 - p2) * (lam ^ (nR + incR) * phiR g₁ (mwuUpdate ε j₁ 1 w3F))) +
        (1 - p1) * (p2 * (lam ^ (nR + incR) * phiR g₁ (mwuUpdate ε j₁ (-1) w3T)) +
              (1 - p2) * (lam ^ (nR + incR) * phiR g₁ (mwuUpdate ε j₁ (-1) w3F))) ≤
        lam ^ (nR + incR) * (p2 * phiR g₁ w3T + (1 - p2) * phiR g₁ w3F) := by
      have hlam_nn : 0 ≤ lam ^ (nR + incR) := pow_nonneg hlam_pos.le _
      have hrew :
          p1 * (p2 * (lam ^ (nR + incR) * phiR g₁ (mwuUpdate ε j₁ 1 w3T)) +
                (1 - p2) * (lam ^ (nR + incR) * phiR g₁ (mwuUpdate ε j₁ 1 w3F))) +
          (1 - p1) * (p2 * (lam ^ (nR + incR) * phiR g₁ (mwuUpdate ε j₁ (-1) w3T)) +
                (1 - p2) * (lam ^ (nR + incR) * phiR g₁ (mwuUpdate ε j₁ (-1) w3F))) =
          lam ^ (nR + incR) *
            (p2 * (p1 * phiR g₁ (mwuUpdate ε j₁ 1 w3T) +
                (1 - p1) * phiR g₁ (mwuUpdate ε j₁ (-1) w3T)) +
             (1 - p2) * (p1 * phiR g₁ (mwuUpdate ε j₁ 1 w3F) +
                (1 - p1) * phiR g₁ (mwuUpdate ε j₁ (-1) w3F))) := by ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_left ?_ hlam_nn
      exact add_le_add (mul_le_mul_of_nonneg_left h1T hp2_0)
        (mul_le_mul_of_nonneg_left h1F (show 0 ≤ 1 - p2 by linarith))
    refine hcomb1.trans ?_
    by_cases hheavy : totalWeight w / 4 < ∑ g : Fin (R + 1) with g₁ < g, w g
    · have hinc1 : incR = 1 := by simp [incR, hheavy]
      have hq3_gt : g₁.val < (quantileGap w (7 / 8)).val := by
        by_contra hle
        push Not at hle
        have hge_q := quantileGap_ge hw (θ := 7 / 8) (by norm_num)
        have hmono : prefixWeight w (quantileGap w (7 / 8)).val ≤ prefixWeight w g₁.val := by
          unfold prefixWeight
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun g hg ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_univ g, (Finset.mem_filter.mp hg).2.trans hle⟩)
            (fun g _ _ ↦ (hw g).le)
        have hsplit := prefixWeight_add_suffixWeight w g₁.val
        have hsuf_eq : suffixWeight w g₁.val = ∑ g : Fin (R + 1) with g₁ < g, w g := rfl
        linarith [totalWeight_pos hw]
      have hj₃_ge : g₁.val ≤ j₃.val := by dsimp only [j₃, rightBlockIdx]; omega
      have hlt_pred := prefixWeight_pred_lt_of_quantileGap (w := w) (θ := 7 / 8) (by omega)
      have hsuf_gt : totalWeight w / 8 < suffixWeight w j₃.val := by
        have hsplit := prefixWeight_add_suffixWeight w ((quantileGap w (7 / 8)).val - 1)
        change totalWeight w / 8 < suffixWeight w ((quantileGap w (7 / 8)).val - 1)
        linarith
      have hB_le_W : (∑ g : Fin (R + 1) with g₁ < g, w g) ≤ totalWeight w :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun g _ _ ↦ (hw g).le)
      have hfrac : (1 / 8 : ℝ) * (∑ g : Fin (R + 1) with g₁ < g, w g) ≤ suffixWeight w j₃.val := by
        linarith
      have hdrop := phiR_update_exp_le hε0 hε1 (hp2_bias hj₃_ge) (by linarith) hj₃_ge hw hfrac
      rw [show 1 - (1 - p2) = p2 by ring] at hdrop
      rw [hinc1, pow_succ]
      calc lam ^ nR * lam * (p2 * phiR g₁ w3T + (1 - p2) * phiR g₁ w3F)
          ≤ lam ^ nR * lam * ((1 - 1 / 8 * ε ^ 2) * phiR g₁ w) :=
            mul_le_mul_of_nonneg_left hdrop (by positivity)
        _ = lam ^ nR * phiR g₁ w := by
            have hinv : lam * (1 - 1 / 8 * ε ^ 2) = 1 := by
              dsimp only [lam]
              rw [show (1 : ℝ) - 1 / 8 * ε ^ 2 = 1 - ε ^ 2 / 8 by ring, inv_mul_cancel₀ h1m.ne']
            calc lam ^ nR * lam * ((1 - 1 / 8 * ε ^ 2) * phiR g₁ w)
                = lam ^ nR * (lam * (1 - 1 / 8 * ε ^ 2)) * phiR g₁ w := by ring
              _ = lam ^ nR * phiR g₁ w := by rw [hinv, mul_one]
    · have hinc0 : incR = 0 := by simp [incR, hheavy]
      rw [hinc0, add_zero]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hlam_pos.le _)
      by_cases hj₃_ge : g₁.val ≤ j₃.val
      · have h1 := phiR_update_exp_le hε0 hε1 (hp2_bias hj₃_ge) (by linarith) hj₃_ge hw
          (c := 0) (by rw [zero_mul]; exact Finset.sum_nonneg fun g _ ↦ (hw g).le)
        rw [show 1 - (1 - p2) = p2 by ring] at h1
        simpa using h1
      · have hlt : j₃.val < g₁.val := by omega
        rw [phiR_update_eq_of_lt hε0 hε1 hlt 1 w, phiR_update_eq_of_lt hε0 hε1 hlt (-1) w]
        linarith

private theorem mwu_expected_stoppedPot_le {Ω : Type*} [MeasurableSpace Ω] {n R T : ℕ}
    (hR : 0 < R) {μ : Measure Ω} {σStar : Equiv.Perm (Fin n)} {ε : ℝ} {q : Ω → QueryMatrix n}
    (hmodel : IsNoisyPredictionModel μ σStar ε q)
    {x : Fin n} {C : Fin R → Fin (2 * T) → Fin n}
    (hCne : ∀ j s, C j s ≠ x)
    (hCinj : Function.Injective (Function.uncurry C))
    {g₀ g₁ : Fin (R + 1)}
    (hLeft : ∀ (j : Fin R) (s : Fin (2 * T)), j.val < g₀.val →
      1 / 2 + ε ≤ μ.real {ω | (q ω).val (C j s) x = 1})
    (hRight : ∀ (j : Fin R) (s : Fin (2 * T)), g₁.val ≤ j.val →
      1 / 2 + ε ≤ μ.real {ω | (q ω).val (C j s) x = -1})
    {K : ℕ} (hK : 1 ≤ K) :
    ∀ (t : ℕ) (ht : t ≤ T),
      (∑ hist : Fin t → Bool × Bool,
        μ.real {ω | (mwuHistProg hR ε x C t ht).run (q ω) = hist} *
          stoppedPotL ε g₀ K (mwuReplay hR ε g₀ g₁ t hist).1.w
            (mwuReplay hR ε g₀ g₁ t hist).2.1) ≤ Real.sqrt (R + 1) ∧
      (∑ hist : Fin t → Bool × Bool,
        μ.real {ω | (mwuHistProg hR ε x C t ht).run (q ω) = hist} *
          stoppedPotR ε g₁ K (mwuReplay hR ε g₀ g₁ t hist).1.w
            (mwuReplay hR ε g₀ g₁ t hist).2.2) ≤ Real.sqrt (R + 1) := by
  have : IsProbabilityMeasure μ := hmodel.isProb
  have hprob_le1 : ∀ s : Set Ω, μ.real s ≤ 1 := fun s ↦
    (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ
  have hsplit_prob : ∀ (t : ℕ) (ht : t + 1 ≤ T) (hist : Fin t → Bool × Bool) (b1 b2 : Bool),
      let st := (mwuReplay hR ε g₀ g₁ t hist).1
      let j₁ := leftBlockIdx hR st.w
      let j₃ := rightBlockIdx hR st.w
      let p1 := μ.real {ω | (q ω).val (C j₁ ⟨t, by omega⟩) x = 1}
      let p2 := μ.real {ω | (q ω).val (C j₃ ⟨T + t, by omega⟩) x = 1}
      μ.real {ω | (mwuHistProg hR ε x C (t + 1) ht).run (q ω) =
          Fin.snoc (α := fun _ ↦ Bool × Bool) hist (b1, b2)} =
        μ.real {ω | (mwuHistProg hR ε x C t (Nat.le_of_succ_le ht)).run (q ω) = hist} *
          ((if b1 then p1 else 1 - p1) * (if b2 then p2 else 1 - p2)) := by
    intro t ht hist b1 b2 st j₁ j₃ p1 p2
    have hst_indep : (mwuReplay hR ε ⟨0, Nat.succ_pos R⟩ ⟨0, Nat.succ_pos R⟩ t hist).1 = st :=
      mwuReplay_state_indep_g hR ε _ _ g₀ g₁ t hist
    have hpair_disj : ∀ (j : Fin R) (s : Fin (2 * T)),
        (s.val = t ∨ s.val = T + t) →
        QueryProg.pairOf (C j s) x (hCne j s) ∉ mwuPrefixPairs x C hCne t := by
      intro j s hs hmem
      simp only [mwuPrefixPairs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at hmem
      obtain ⟨⟨j', s'⟩, hs', heq⟩ := hmem
      dsimp only at hs' heq
      have hCeq : C j' s' = C j s := by
        rw [QueryProg.pairOf_eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1
        · exact absurd h1 (hCne j' s')
      have hs_eq : s' = s := congrArg Prod.snd (@hCinj (j', s') (j, s) hCeq)
      rw [hs_eq] at hs'
      omega
    let r₁ : UpperPair n := QueryProg.pairOf (C j₁ ⟨t, by omega⟩) x (hCne j₁ ⟨t, by omega⟩)
    let r₂ : UpperPair n := QueryProg.pairOf (C j₃ ⟨T + t, by omega⟩) x (hCne j₃ ⟨T + t, by omega⟩)
    have hr12 : r₁ ≠ r₂ := by
      intro heq
      dsimp only [r₁, r₂] at heq
      rw [QueryProg.pairOf_eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · have h2 := congrArg (fun p : Fin R × Fin (2 * T) ↦ p.2.val)
          (@hCinj (j₁, ⟨t, by omega⟩) (j₃, ⟨T + t, by omega⟩) h1)
        dsimp only at h2; omega
      · exact hCne j₁ ⟨t, by omega⟩ h1
    let Hprog := mwuHistProg hR ε x C t (Nat.le_of_succ_le ht)
    let Q1prog : QueryProg n Bool := .query (C j₁ ⟨t, by omega⟩) x fun z ↦ .ret (decide (z = 1))
    let Q2prog : QueryProg n Bool := .query (C j₃ ⟨T + t, by omega⟩) x fun z ↦ .ret (decide (z = 1))
    have hH_in : QueryProg.QueriesIn (mwuPrefixPairs x C hCne t) Hprog :=
      mwuHistProg_queriesIn hR ε x C hCne t (Nat.le_of_succ_le ht)
    have hQ1_in : QueryProg.QueriesIn {r₁} Q1prog :=
      QueryProg.queriesIn_query ⟨hCne _ _, Finset.mem_singleton_self r₁⟩ fun _ ↦
        QueryProg.queriesIn_ret _ _
    have hQ2_in : QueryProg.QueriesIn {r₂} Q2prog :=
      QueryProg.queriesIn_query ⟨hCne _ _, Finset.mem_singleton_self r₂⟩ fun _ ↦
        QueryProg.queriesIn_ret _ _
    let HQ1prog : QueryProg n ((Fin t → Bool × Bool) × Bool) :=
      Hprog.bind fun h ↦ Q1prog.map fun b ↦ (h, b)
    have hHQ1_in : QueryProg.QueriesIn (mwuPrefixPairs x C hCne t ∪ {r₁}) HQ1prog :=
      (hH_in.mono Finset.subset_union_left).bind fun _ ↦
        (hQ1_in.mono Finset.subset_union_right).map _
    have hdisj1 : Disjoint (mwuPrefixPairs x C hCne t) {r₁} :=
      Finset.disjoint_singleton_right.mpr (hpair_disj j₁ ⟨t, by omega⟩ (Or.inl rfl))
    have hdisj2 : Disjoint (mwuPrefixPairs x C hCne t ∪ {r₁}) {r₂} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_union, Finset.mem_singleton, not_or]
      exact ⟨hpair_disj j₃ ⟨T + t, by omega⟩ (Or.inr rfl), hr12.symm⟩
    have hind1 := QueryProg.indepFun_of_disjoint hmodel hdisj1 hH_in hQ1_in
    have hind2 := QueryProg.indepFun_of_disjoint hmodel hdisj2 hHQ1_in hQ2_in
    have hset_eq : {ω | (mwuHistProg hR ε x C (t + 1) ht).run (q ω) =
          Fin.snoc (α := fun _ ↦ Bool × Bool) hist (b1, b2)} =
        {ω | HQ1prog.run (q ω) = (hist, b1)} ∩ {ω | Q2prog.run (q ω) = b2} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, HQ1prog, Q1prog, Q2prog, QueryProg.run_bind,
        QueryProg.run_map, QueryProg.run_query, QueryProg.run_ret, Prod.mk.injEq]
      unfold mwuHistProg
      simp only [QueryProg.run_bind, QueryProg.run_query, QueryProg.run_ret]
      constructor
      · intro heq
        have hinit : Hprog.run (q ω) = hist := by
          funext s
          have hs := congrFun heq s.castSucc
          simpa only [Fin.snoc_castSucc] using hs
        have hlast := congrFun heq (Fin.last t)
        simp only [Fin.snoc_last, Prod.mk.injEq] at hlast
        change decide ((q ω).val (C (leftBlockIdx hR
              (mwuReplay hR ε ⟨0, Nat.succ_pos R⟩ ⟨0, Nat.succ_pos R⟩ t (Hprog.run (q ω))).1.w)
              ⟨t, by omega⟩) x = 1) = b1 ∧
            decide ((q ω).val (C (rightBlockIdx hR
              (mwuReplay hR ε ⟨0, Nat.succ_pos R⟩ ⟨0, Nat.succ_pos R⟩ t (Hprog.run (q ω))).1.w)
              ⟨T + t, by omega⟩) x = 1) = b2 at hlast
        rw [hinit, hst_indep] at hlast
        exact ⟨⟨hinit, hlast.1⟩, hlast.2⟩
      · rintro ⟨⟨hinit, hb1⟩, hb2⟩
        have hinit' : (mwuHistProg hR ε x C t (Nat.le_of_succ_le ht)).run (q ω) = hist := hinit
        rw [hinit', hst_indep, hb1, hb2]
    have hset_eq1 : {ω | HQ1prog.run (q ω) = (hist, b1)} =
        {ω | Hprog.run (q ω) = hist} ∩ {ω | Q1prog.run (q ω) = b1} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, HQ1prog, QueryProg.run_bind,
        QueryProg.run_map, Prod.mk.injEq]
    rw [hset_eq]
    have hmul2 : μ.real ({ω | HQ1prog.run (q ω) = (hist, b1)} ∩ {ω | Q2prog.run (q ω) = b2}) =
        μ.real {ω | HQ1prog.run (q ω) = (hist, b1)} * μ.real {ω | Q2prog.run (q ω) = b2} := by
      have h1 := hind2.measure_inter_preimage_eq_mul {(hist, b1)} {b2} .of_discrete .of_discrete
      simpa only [Measure.real, Set.preimage_singleton, ENNReal.toReal_mul] using
        congrArg ENNReal.toReal h1
    have hmul1 : μ.real ({ω | Hprog.run (q ω) = hist} ∩ {ω | Q1prog.run (q ω) = b1}) =
        μ.real {ω | Hprog.run (q ω) = hist} * μ.real {ω | Q1prog.run (q ω) = b1} := by
      have h1 := hind1.measure_inter_preimage_eq_mul {hist} {b1} .of_discrete .of_discrete
      simpa only [Measure.real, Set.preimage_singleton, ENNReal.toReal_mul] using
        congrArg ENNReal.toReal h1
    rw [hmul2, hset_eq1, hmul1, mul_assoc]
    congr 2
    · cases b1
      · simp only [Bool.false_eq_true, ↓reduceIte, Q1prog, QueryProg.run_query, QueryProg.run_ret,
          decide_eq_false_iff_not]
        have hm : MeasurableSet {ω | (q ω).val (C j₁ ⟨t, by omega⟩) x = 1} :=
          (hmodel.measurable_entry _ _) (measurableSet_singleton 1)
        exact probReal_compl_eq_one_sub hm
      · simp [Q1prog, QueryProg.run_query, QueryProg.run_ret, p1]
    · cases b2
      · simp only [Bool.false_eq_true, ↓reduceIte, Q2prog, QueryProg.run_query, QueryProg.run_ret,
          decide_eq_false_iff_not]
        have hm : MeasurableSet {ω | (q ω).val (C j₃ ⟨T + t, by omega⟩) x = 1} :=
          (hmodel.measurable_entry _ _) (measurableSet_singleton 1)
        exact probReal_compl_eq_one_sub hm
      · simp [Q2prog, QueryProg.run_query, QueryProg.run_ret, p2]
  intro t
  induction t with
  | zero =>
    intro ht
    have hcard0 : (Finset.univ : Finset (Fin 0 → Bool × Bool)) = {Fin.elim0} := by
      ext h; simp [eq_iff_true_of_subsingleton]
    have hprob0 : μ.real {ω | (mwuHistProg hR ε x C 0 ht).run (q ω) = Fin.elim0} = 1 := by
      have : {ω | (mwuHistProg hR ε x C 0 ht).run (q ω) = Fin.elim0} = Set.univ := by
        ext ω; simp [mwuHistProg]
      rw [this, probReal_univ]
    have h0K : ¬K ≤ 0 := by omega
    rw [hcard0, Finset.sum_singleton, Finset.sum_singleton, hprob0, one_mul, one_mul]
    simp only [mwuReplay, stoppedPotL, stoppedPotR, h0K, ↓reduceIte, pow_zero, one_mul, phiL, phiR,
      div_one]
    constructor
    · refine Real.sqrt_le_sqrt ?_
      have hcard : ((Finset.univ : Finset (Fin (R + 1))).filter fun g ↦ g < g₀).card ≤ R + 1 :=
        (Finset.card_filter_le _ _).trans (by simp)
      simpa using (show (((Finset.univ.filter fun g : Fin (R + 1) ↦ g < g₀).card : ℕ) : ℝ) ≤
        (R : ℝ) + 1 by exact_mod_cast hcard)
    · refine Real.sqrt_le_sqrt ?_
      have hcard : ((Finset.univ : Finset (Fin (R + 1))).filter fun g ↦ g₁ < g).card ≤ R + 1 :=
        (Finset.card_filter_le _ _).trans (by simp)
      simpa using (show (((Finset.univ.filter fun g : Fin (R + 1) ↦ g₁ < g).card : ℕ) : ℝ) ≤
        (R : ℝ) + 1 by exact_mod_cast hcard)
  | succ t ih =>
    intro ht
    obtain ⟨ihL, ihR⟩ := ih (Nat.le_of_succ_le ht)
    let eSnoc : (Fin t → Bool × Bool) × (Bool × Bool) ≃ (Fin (t + 1) → Bool × Bool) :=
      { toFun := fun p ↦ Fin.snoc (α := fun _ ↦ Bool × Bool) p.1 p.2
        invFun := fun h ↦ (fun s ↦ h s.castSucc, h (Fin.last t))
        left_inv := fun ⟨h, b⟩ ↦
          Prod.ext (funext fun s ↦ by simp [Fin.snoc_castSucc]) (by simp [Fin.snoc_last])
        right_inv := fun h ↦ by
          funext s
          refine Fin.lastCases ?_ ?_ s
          · simp [Fin.snoc_last]
          · intro i; simp [Fin.snoc_castSucc] }
    have hprob_right : ∀ (j : Fin R) (s : Fin (2 * T)), g₁.val ≤ j.val →
        1 / 2 + ε ≤ 1 - μ.real {ω | (q ω).val (C j s) x = 1} := by
      intro j s hge
      have hcomp : {ω | (q ω).val (C j s) x = -1} = {ω | (q ω).val (C j s) x = 1}ᶜ := by
        ext ω; exact ((q ω).val_ne_one_iff (hCne j s)).symm
      have hm : MeasurableSet {ω | (q ω).val (C j s) x = 1} :=
        (hmodel.measurable_entry _ _) (measurableSet_singleton 1)
      rw [← probReal_compl_eq_one_sub hm, ← hcomp]
      exact hRight j s hge
    have hrep : ∀ (hist : Fin t → Bool × Bool) (b1 b2 : Bool),
        let st := (mwuReplay hR ε g₀ g₁ t hist).1
        let nL := (mwuReplay hR ε g₀ g₁ t hist).2.1
        let nR := (mwuReplay hR ε g₀ g₁ t hist).2.2
        (mwuReplay hR ε g₀ g₁ (t + 1)
            (Fin.snoc (α := fun _ ↦ Bool × Bool) hist (b1, b2))).1.w =
          mwuUpdate ε (rightBlockIdx hR st.w) (if b2 then 1 else -1)
            (mwuUpdate ε (leftBlockIdx hR st.w) (if b1 then 1 else -1) st.w) ∧
        (mwuReplay hR ε g₀ g₁ (t + 1)
            (Fin.snoc (α := fun _ ↦ Bool × Bool) hist (b1, b2))).2.1 =
          nL + (if totalWeight st.w / 4 < ∑ g : Fin (R + 1) with g < g₀, st.w g then 1 else 0) ∧
        (mwuReplay hR ε g₀ g₁ (t + 1)
            (Fin.snoc (α := fun _ ↦ Bool × Bool) hist (b1, b2))).2.2 =
          nR + (if totalWeight st.w / 4 < ∑ g : Fin (R + 1) with g₁ < g, st.w g then 1 else 0) := by
      intro hist b1 b2
      rw [mwuReplay]
      simp [Fin.snoc_last]
    constructor
    · rw [← Equiv.sum_comp eSnoc, Fintype.sum_prod_type]
      refine (Finset.sum_le_sum fun hist _ ↦ ?_).trans ihL
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, eSnoc, Equiv.coe_fn_mk]
      have h1 := hsplit_prob t ht hist true true
      have h2 := hsplit_prob t ht hist true false
      have h3 := hsplit_prob t ht hist false true
      have h4 := hsplit_prob t ht hist false false
      simp only [↓reduceIte, Bool.false_eq_true] at h1 h2 h3 h4
      rw [h1, h2, h3, h4]
      set st := (mwuReplay hR ε g₀ g₁ t hist).1
      set nL := (mwuReplay hR ε g₀ g₁ t hist).2.1
      have hw : ∀ g, 0 < st.w g := mwuReplay_pos hR hmodel.eps_pos hmodel.eps_lt_half g₀ g₁ t hist
      have hstep := stoppedPotL_one_step hR hmodel.eps_pos hmodel.eps_lt_half hK hw nL
        (p1 := μ.real {ω | (q ω).val (C (leftBlockIdx hR st.w) ⟨t, by omega⟩) x = 1})
        (p2 := μ.real {ω | (q ω).val (C (rightBlockIdx hR st.w) ⟨T + t, by omega⟩) x = 1})
        measureReal_nonneg (hprob_le1 _) (hprob_le1 _)
        (fun hlt ↦ hLeft _ _ hlt) (fun hlt ↦ hLeft _ _ hlt)
      dsimp only at hstep
      simp only [(hrep hist true true).1, (hrep hist true true).2.1,
        (hrep hist true false).1, (hrep hist true false).2.1,
        (hrep hist false true).1, (hrep hist false true).2.1,
        (hrep hist false false).1, (hrep hist false false).2.1,
        ↓reduceIte, Bool.false_eq_true]
      have hmul := mul_le_mul_of_nonneg_left hstep (measureReal_nonneg (μ := μ)
        (s := {ω | (mwuHistProg hR ε x C t (Nat.le_of_succ_le ht)).run (q ω) = hist}))
      linarith
    · rw [← Equiv.sum_comp eSnoc, Fintype.sum_prod_type]
      refine (Finset.sum_le_sum fun hist _ ↦ ?_).trans ihR
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, eSnoc, Equiv.coe_fn_mk]
      have h1 := hsplit_prob t ht hist true true
      have h2 := hsplit_prob t ht hist true false
      have h3 := hsplit_prob t ht hist false true
      have h4 := hsplit_prob t ht hist false false
      simp only [↓reduceIte, Bool.false_eq_true] at h1 h2 h3 h4
      rw [h1, h2, h3, h4]
      set st := (mwuReplay hR ε g₀ g₁ t hist).1
      set nR := (mwuReplay hR ε g₀ g₁ t hist).2.2
      have hw : ∀ g, 0 < st.w g := mwuReplay_pos hR hmodel.eps_pos hmodel.eps_lt_half g₀ g₁ t hist
      have hstep := stoppedPotR_one_step hR hmodel.eps_pos hmodel.eps_lt_half hK hw nR
        (p1 := μ.real {ω | (q ω).val (C (leftBlockIdx hR st.w) ⟨t, by omega⟩) x = 1})
        (p2 := μ.real {ω | (q ω).val (C (rightBlockIdx hR st.w) ⟨T + t, by omega⟩) x = 1})
        measureReal_nonneg measureReal_nonneg (hprob_le1 _)
        (fun hge ↦ hprob_right _ _ hge) (fun hge ↦ hprob_right _ _ hge)
      dsimp only at hstep
      simp only [(hrep hist true true).1, (hrep hist true true).2.2,
        (hrep hist true false).1, (hrep hist true false).2.2,
        (hrep hist false true).1, (hrep hist false true).2.2,
        (hrep hist false false).1, (hrep hist false false).2.2,
        ↓reduceIte, Bool.false_eq_true]
      have hmul := mul_le_mul_of_nonneg_left hstep (measureReal_nonneg (μ := μ)
        (s := {ω | (mwuHistProg hR ε x C t (Nat.le_of_succ_le ht)).run (q ω) = hist}))
      linarith

private theorem mwuReplay_good_meds_count {R : ℕ} (hR : 0 < R) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (g₀ g₁ : Fin (R + 1)) :
    ∀ (t : ℕ) (hist : Fin t → Bool × Bool),
      (mwuReplay hR ε g₀ g₁ t hist).1.meds.length = t ∧
      t ≤ ((mwuReplay hR ε g₀ g₁ t hist).1.meds.filter
            fun m ↦ decide (g₀.val ≤ m ∧ m ≤ g₁.val)).length +
          (mwuReplay hR ε g₀ g₁ t hist).2.1 + (mwuReplay hR ε g₀ g₁ t hist).2.2 := by
  intro t
  induction t with
  | zero => intro _; simp [mwuReplay]
  | succ t ih =>
    intro hist
    obtain ⟨hlen, hcnt⟩ := ih (fun s ↦ hist s.castSucc)
    have hw_raw := mwuReplay_pos hR hε0 hε1 g₀ g₁ t (fun s ↦ hist s.castSucc)
    rcases hrec : mwuReplay hR ε g₀ g₁ t (fun s ↦ hist s.castSucc) with ⟨st, nL, nR⟩
    rw [hrec] at hlen hcnt hw_raw
    dsimp only at hlen hcnt hw_raw
    rw [mwuReplay]
    simp only [hrec]
    have hWpos : 0 < totalWeight st.w := totalWeight_pos hw_raw
    refine ⟨by simp [hlen], ?_⟩
    by_cases hL : totalWeight st.w / 4 < ∑ g : Fin (R + 1) with g < g₀, st.w g
    · simp only [hL, ↓reduceIte, List.filter_cons]
      split_ifs <;> try rw [List.length_cons]
      all_goals omega
    · by_cases hR' : totalWeight st.w / 4 < ∑ g : Fin (R + 1) with g₁ < g, st.w g
      · simp only [hL, hR', ↓reduceIte, List.filter_cons]
        split_ifs <;> try rw [List.length_cons]
        all_goals omega
      · push Not at hL hR'
        have hmed_ge : g₀.val ≤ (quantileGap st.w (1 / 2)).val := by
          by_contra hlt
          push Not at hlt
          have hge := quantileGap_ge hw_raw (θ := 1 / 2) (by norm_num)
          have hsub : (Finset.univ.filter fun g : Fin (R + 1) ↦
                g.val ≤ (quantileGap st.w (1 / 2)).val) ⊆
              (Finset.univ.filter fun g : Fin (R + 1) ↦ g < g₀) := by
            intro g hg
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
            change g.val < g₀.val; omega
          have hle : prefixWeight st.w (quantileGap st.w (1 / 2)).val ≤
              ∑ g : Fin (R + 1) with g < g₀, st.w g :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun g _ _ ↦ (hw_raw g).le
          linarith
        have hmed_le : (quantileGap st.w (1 / 2)).val ≤ g₁.val := by
          refine quantileGap_le_of_ge (g := g₁) ?_
          have hsplit := prefixWeight_add_suffixWeight st.w g₁.val
          have hsuf : suffixWeight st.w g₁.val = ∑ g : Fin (R + 1) with g₁ < g, st.w g := rfl
          linarith
        have hdec : decide (g₀.val ≤ (quantileGap st.w (1 / 2)).val ∧
            (quantileGap st.w (1 / 2)).val ≤ g₁.val) = true :=
          decide_eq_true ⟨hmed_ge, hmed_le⟩
        simp only [List.filter_cons, hdec, ↓reduceIte, List.length_cons]
        omega

private theorem markov_stopped_tail {ι : Type*} [Fintype ι] {ε M : ℝ} {K : ℕ}
    (h1m : 0 < 1 - ε ^ 2 / 8) {p z : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hz : ∀ i, 0 ≤ z i)
    (Bad : Finset ι)
    (hge : ∀ i ∈ Bad, ((1 - ε ^ 2 / 8)⁻¹) ^ (K - 1) / 2 ≤ z i)
    (hExp : ∑ i : ι, p i * z i ≤ M) :
    ∑ i ∈ Bad, p i ≤ 2 * M * (1 - ε ^ 2 / 8) ^ (K - 1) := by
  let lam := (1 - ε ^ 2 / 8)⁻¹
  have h1 : (lam ^ (K - 1) / 2) * ∑ i ∈ Bad, p i ≤ M := by
    rw [Finset.mul_sum]
    calc ∑ i ∈ Bad, (lam ^ (K - 1) / 2) * p i
        ≤ ∑ i ∈ Bad, p i * z i := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (hge i hi) (hp i)
      _ ≤ ∑ i : ι, p i * z i := Finset.sum_le_univ_sum_of_nonneg fun i ↦ mul_nonneg (hp i) (hz i)
      _ ≤ M := hExp
  have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * (1 - ε ^ 2 / 8) ^ (K - 1) by
    positivity)
  have hne : (1 - ε ^ 2 / 8) ^ (K - 1) ≠ 0 := pow_ne_zero _ h1m.ne'
  have hcancel : 2 * (1 - ε ^ 2 / 8) ^ (K - 1) * (lam ^ (K - 1) / 2) = 1 := by
    calc 2 * (1 - ε ^ 2 / 8) ^ (K - 1) * (lam ^ (K - 1) / 2)
        = (1 - ε ^ 2 / 8) ^ (K - 1) * ((1 - ε ^ 2 / 8) ^ (K - 1))⁻¹ * (2 / 2) := by
          dsimp only [lam]; rw [inv_pow]; ring
      _ = 1 := by rw [mul_inv_cancel₀ hne]; norm_num
  calc ∑ i ∈ Bad, p i
      = (2 * (1 - ε ^ 2 / 8) ^ (K - 1) * (lam ^ (K - 1) / 2)) * ∑ i ∈ Bad, p i := by
        rw [hcancel, one_mul]
    _ = 2 * (1 - ε ^ 2 / 8) ^ (K - 1) * ((lam ^ (K - 1) / 2) * ∑ i ∈ Bad, p i) := by ring
    _ ≤ 2 * (1 - ε ^ 2 / 8) ^ (K - 1) * M := hmul
    _ = 2 * M * (1 - ε ^ 2 / 8) ^ (K - 1) := by ring

/-- **Main guarantee for zero-resampling MWU noisy binary search**:
for `R ≥ 1`, `T ≥ 8`, distinct block entries `C : Fin R → Fin (2 * T) → Fin n` disjoint from `x`,
and target bracket `[g₀, g₁]` (blocks `< g₀` strictly left of `x`, blocks `≥ g₁` strictly right
of `x`, and at most one ambiguous block in between when `g₁ = g₀ + 1`), `mwuSearchProg` outputs
a gap in `[g₀, g₁]` except with probability at most
`4 * Real.sqrt (R + 1) * (1 - ε ^ 2 / 8) ^ (T / 4 - 1)`. -/
theorem mwuSearchProg_fail_prob_le {Ω : Type*} [MeasurableSpace Ω] {n R T : ℕ}
    (hR : 0 < R) (hT : 8 ≤ T)
    {μ : Measure Ω} {σStar : Equiv.Perm (Fin n)} {ε : ℝ} {q : Ω → QueryMatrix n}
    (hmodel : IsNoisyPredictionModel μ σStar ε q)
    {x : Fin n} {C : Fin R → Fin (2 * T) → Fin n}
    (hCne : ∀ j s, C j s ≠ x)
    (hCinj : Function.Injective (Function.uncurry C))
    {g₀ g₁ : Fin (R + 1)}
    (hLeft : ∀ (j : Fin R) (s : Fin (2 * T)), j.val < g₀.val →
      1 / 2 + ε ≤ μ.real {ω | (q ω).val (C j s) x = 1})
    (hRight : ∀ (j : Fin R) (s : Fin (2 * T)), g₁.val ≤ j.val →
      1 / 2 + ε ≤ μ.real {ω | (q ω).val (C j s) x = -1}) :
    μ.real {ω | ¬(g₀.val ≤ (mwuSearchProg ε x C).run (q ω) ∧
        (mwuSearchProg ε x C).run (q ω) ≤ g₁.val)} ≤
      4 * Real.sqrt (R + 1) * (1 - ε ^ 2 / 8) ^ (T / 4 - 1) := by
  have : IsProbabilityMeasure μ := hmodel.isProb
  let K := T / 4
  have hK : 2 ≤ K := by omega
  have h1m : 0 < 1 - ε ^ 2 / 8 := by have := hmodel.eps_lt_half; have := hmodel.eps_pos; nlinarith
  obtain ⟨hExpL, hExpR⟩ :=
    mwu_expected_stoppedPot_le hR hmodel hCne hCinj hLeft hRight (K := K) (by omega) T le_rfl
  let BadL : Finset (Fin T → Bool × Bool) :=
    Finset.univ.filter fun hist ↦ K ≤ (mwuReplay hR ε g₀ g₁ T hist).2.1
  let BadR : Finset (Fin T → Bool × Bool) :=
    Finset.univ.filter fun hist ↦ K ≤ (mwuReplay hR ε g₀ g₁ T hist).2.2
  have hBadL_le : ∑ hist ∈ BadL,
      μ.real {ω | (mwuHistProg hR ε x C T le_rfl).run (q ω) = hist} ≤
      2 * Real.sqrt (R + 1) * (1 - ε ^ 2 / 8) ^ (K - 1) :=
    markov_stopped_tail h1m (fun _ ↦ measureReal_nonneg)
      (fun _ ↦ stoppedPotL_nonneg hmodel.eps_pos hmodel.eps_lt_half _ _ _ _) BadL
      (fun hist hhist ↦ by
        have hge : K ≤ (mwuReplay hR ε g₀ g₁ T hist).2.1 := (Finset.mem_filter.mp hhist).2
        simp only [stoppedPotL, hge, ↓reduceIte, le_rfl]) hExpL
  have hBadR_le : ∑ hist ∈ BadR,
      μ.real {ω | (mwuHistProg hR ε x C T le_rfl).run (q ω) = hist} ≤
      2 * Real.sqrt (R + 1) * (1 - ε ^ 2 / 8) ^ (K - 1) :=
    markov_stopped_tail h1m (fun _ ↦ measureReal_nonneg)
      (fun _ ↦ stoppedPotR_nonneg hmodel.eps_pos hmodel.eps_lt_half _ _ _ _) BadR
      (fun hist hhist ↦ by
        have hge : K ≤ (mwuReplay hR ε g₀ g₁ T hist).2.2 := (Finset.mem_filter.mp hhist).2
        simp only [stoppedPotR, hge, ↓reduceIte, le_rfl]) hExpR
  have hsub : {ω | ¬(g₀.val ≤ (mwuSearchProg ε x C).run (q ω) ∧
        (mwuSearchProg ε x C).run (q ω) ≤ g₁.val)} ⊆
      (⋃ hist ∈ BadL, {ω | (mwuHistProg hR ε x C T le_rfl).run (q ω) = hist}) ∪
      (⋃ hist ∈ BadR, {ω | (mwuHistProg hR ε x C T le_rfl).run (q ω) = hist}) := by
    intro ω hω
    by_contra hgood
    rw [Set.mem_union, not_or] at hgood
    set hist := (mwuHistProg hR ε x C T le_rfl).run (q ω)
    have hnotL : ¬K ≤ (mwuReplay hR ε g₀ g₁ T hist).2.1 := fun hge ↦
      hgood.1 (Set.mem_iUnion₂.mpr ⟨hist, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩, rfl⟩)
    have hnotR : ¬K ≤ (mwuReplay hR ε g₀ g₁ T hist).2.2 := fun hge ↦
      hgood.2 (Set.mem_iUnion₂.mpr ⟨hist, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩, rfl⟩)
    obtain ⟨hlen, hcnt⟩ :=
      mwuReplay_good_meds_count hR hmodel.eps_pos hmodel.eps_lt_half g₀ g₁ T hist
    have hmaj : (mwuReplay hR ε g₀ g₁ T hist).1.meds.length / 2 <
        ((mwuReplay hR ε g₀ g₁ T hist).1.meds.filter
          fun m ↦ decide (g₀.val ≤ m ∧ m ≤ g₁.val)).length := by omega
    have hmed := listMedian_mem_Icc (by omega) hmaj
    have hrun_eq : (mwuSearchProg ε x C).run (q ω) =
        listMedian (mwuReplay hR ε g₀ g₁ T hist).1.meds := by
      unfold mwuSearchProg
      simp only [hR, ↓reduceDIte, QueryProg.run_map]
      rw [mwuReplay_run_eq_mwuLoop hR ε x C hCne g₀ g₁ (q ω) T le_rfl]
    rw [← hrun_eq] at hmed
    exact hω hmed
  calc μ.real {ω | ¬(g₀.val ≤ (mwuSearchProg ε x C).run (q ω) ∧
          (mwuSearchProg ε x C).run (q ω) ≤ g₁.val)}
      ≤ μ.real ((⋃ hist ∈ BadL, {ω | (mwuHistProg hR ε x C T le_rfl).run (q ω) = hist}) ∪
          (⋃ hist ∈ BadR, {ω | (mwuHistProg hR ε x C T le_rfl).run (q ω) = hist})) :=
        measureReal_mono hsub
    _ ≤ μ.real (⋃ hist ∈ BadL, {ω | (mwuHistProg hR ε x C T le_rfl).run (q ω) = hist}) +
        μ.real (⋃ hist ∈ BadR, {ω | (mwuHistProg hR ε x C T le_rfl).run (q ω) = hist}) :=
        measureReal_union_le _ _
    _ ≤ (∑ hist ∈ BadL, μ.real {ω | (mwuHistProg hR ε x C T le_rfl).run (q ω) = hist}) +
        (∑ hist ∈ BadR, μ.real {ω | (mwuHistProg hR ε x C T le_rfl).run (q ω) = hist}) :=
        add_le_add (measureReal_biUnion_finset_le BadL _) (measureReal_biUnion_finset_le BadR _)
    _ ≤ 2 * Real.sqrt (R + 1) * (1 - ε ^ 2 / 8) ^ (K - 1) +
        2 * Real.sqrt (R + 1) * (1 - ε ^ 2 / 8) ^ (K - 1) := add_le_add hBadL_le hBadR_le
    _ = 4 * Real.sqrt (R + 1) * (1 - ε ^ 2 / 8) ^ (T / 4 - 1) := by ring

end Papers.arxiv_2502_00841
